module

public import TauCeti.AlgebraicTopology.Disk.LinearIsometry
public import TauCeti.Topology.Homotopy.Isotopy.Alexander

import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Topology.Algebra.OrthogonalGroup
import TauCeti.Topology.Homotopy.LinearIsometryEquiv

/-!
# Orthogonal Symmetries, Antipodal Maps, and Alexander Isotopies of Euclidean Disks

This module develops the orthogonal action on Euclidean disk-boundary pairs `(D^n, ∂D^n)`, the
antipodal involution on `D^n` and `∂D^n` with its fixed-point dichotomy, the complete determinant
classification of homotopies between orthogonal maps on boundary spheres and disk-boundary pairs,
the parity criterion for homotopy of the antipodal map to the identity, and Alexander's
boundary-fixing ambient isotopy on `TopCat.disk n`.

## Main declarations

- `LinearIsometryEquiv.diskBoundaryPairMap`, `LinearIsometryEquiv.diskBoundaryPairIso`: functorial
  self-map and self-isomorphism of `TauCeti.diskBoundaryPair n` induced by a linear isometry
  equivalence of `EuclideanSpace ℝ (Fin n)`.
- `TauCeti.diskNeg`, `TauCeti.diskBoundaryPairNeg`, `TauCeti.diskBoundaryPairNegIso`: the antipodal
  involution `x ↦ -x` on `TopCat.disk n` and on `TauCeti.diskBoundaryPair n`.
- `TauCeti.isFixedPt_diskNeg_iff`, `TauCeti.not_isFixedPt_diskBoundaryNeg`,
  `TauCeti.diskNeg_disk_one_witness`: the antipodal map on `TopCat.disk n` fixes exclusively
  `TauCeti.diskCenter n`, `TauCeti.diskBoundaryNeg n` is fixed-point-free, and concrete witnesses
  exhibit both behaviours on the nontrivial 1-disk `TopCat.disk 1` and its boundary.
- `TauCeti.TopCat.diskBoundaryPairMapHomotopyId`: explicit `TopPair.Homotopy` from
  `g.diskBoundaryPairMap` to `𝟙 (TauCeti.diskBoundaryPair n)` when `det g = 1`.
- `TauCeti.TopCat.homotopic_diskBoundaryMap_id_iff`,
  `TauCeti.TopCat.topPairHomotopic_diskBoundaryPairMap_id_iff`,
  `TauCeti.TopCat.homotopic_diskBoundaryMap_iff`,
  `TauCeti.TopCat.topPairHomotopic_diskBoundaryPairMap_iff`: full `iff` determinant classification
  of homotopies between orthogonal maps on `TopCat.diskBoundary n` and `TauCeti.diskBoundaryPair n`,
  with negative reflection witness `TauCeti.swapEuclideanFinTwo` on `EuclideanSpace ℝ (Fin 2)`.
- `TauCeti.det_neg_euclideanSpace_fin`, `TauCeti.TopCat.homotopic_diskBoundaryNeg_id_iff`,
  `TauCeti.TopCat.topPairHomotopic_diskBoundaryPairNeg_id_iff`: determinant `(-1) ^ n` of negation
  on `EuclideanSpace ℝ (Fin n)` and even-dimension `iff` characterization of antipodal homotopy to
  the identity, accompanied by positive and negative witnesses (`n = 2` versus `n = 1` and `n = 3`).
- `TauCeti.TopCat.diskClosedBallHomeomorph`, `TauCeti.TopCat.diskExtendHomeomorph`,
  `TauCeti.TopCat.diskAlexanderIsotopy`, `TauCeti.TopCat.homotopicRel_id_of_fix_diskBoundary`,
  `TauCeti.TopCat.diskAlexanderIsotopy_disk_one_witness`: closed-ball conjugation, global identity
  extension on `EuclideanSpace ℝ (Fin n)`, Alexander dilation ambient isotopy `t • f̂(t⁻¹ • x)`,
  boundary-relative homotopy to the identity for any homeomorphism of `TopCat.disk n` fixing
  `TopCat.diskBoundaryInclusion n` pointwise, and an active non-identity witness on `TopCat.disk 1`.
-/

public section

noncomputable section

open CategoryTheory Metric MonoidalCategory Set unitInterval

universe u

namespace LinearIsometryEquiv

section PairAction

variable {n : ℕ} (g g' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

/-- The morphism of topological pairs `(D^n, ∂D^n) ⟶ (D^n, ∂D^n)` induced by a linear isometry
equivalence `g` of `EuclideanSpace ℝ (Fin n)`. -/
def diskBoundaryPairMap :
    TauCeti.diskBoundaryPair.{u} n ⟶ TauCeti.diskBoundaryPair.{u} n :=
  TopPair.ofHom g.diskMap g.diskBoundaryMap g.diskBoundaryMap_comp_diskBoundaryInclusion

/-- Explicit definition of `LinearIsometryEquiv.diskBoundaryPairMap` via `TopPair.ofHom`. -/
theorem diskBoundaryPairMap_def :
    g.diskBoundaryPairMap.{u} =
      TopPair.ofHom g.diskMap g.diskBoundaryMap g.diskBoundaryMap_comp_diskBoundaryInclusion :=
  (rfl)

/-- The ambient disk component of `g.diskBoundaryPairMap` is `g.diskMap`. -/
@[simp]
theorem diskBoundaryPairMap_fst :
    TopPair.Hom.fst g.diskBoundaryPairMap.{u} = g.diskMap :=
  (rfl)

/-- The boundary sphere component of `g.diskBoundaryPairMap` is `g.diskBoundaryMap`. -/
@[simp]
theorem diskBoundaryPairMap_snd :
    TopPair.Hom.snd g.diskBoundaryPairMap.{u} = g.diskBoundaryMap :=
  (rfl)

/-- The identity linear isometry equivalence induces the identity pair morphism on `(D^n, ∂D^n)`. -/
@[simp]
theorem diskBoundaryPairMap_refl :
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).diskBoundaryPairMap.{u} =
      𝟙 (TauCeti.diskBoundaryPair.{u} n) := by
  ext : 2 <;> simp

/-- `LinearIsometryEquiv.diskBoundaryPairMap` preserves composition (`g.trans g'`). -/
@[simp]
theorem diskBoundaryPairMap_trans :
    (g.trans g').diskBoundaryPairMap.{u} =
      g.diskBoundaryPairMap.{u} ≫ g'.diskBoundaryPairMap.{u} := by
  ext : 2 <;> simp

/-- The isomorphism of topological pairs `(D^n, ∂D^n) ≅ (D^n, ∂D^n)` induced by a linear isometry
equivalence `g` of `EuclideanSpace ℝ (Fin n)`, with inverse induced by `g.symm`. -/
def diskBoundaryPairIso :
    TauCeti.diskBoundaryPair.{u} n ≅ TauCeti.diskBoundaryPair.{u} n where
  hom := g.diskBoundaryPairMap
  inv := g.symm.diskBoundaryPairMap
  hom_inv_id := by
    rw [← diskBoundaryPairMap_trans, self_trans_symm, diskBoundaryPairMap_refl]
  inv_hom_id := by
    rw [← diskBoundaryPairMap_trans, symm_trans_self, diskBoundaryPairMap_refl]

/-- Explicit definition of `LinearIsometryEquiv.diskBoundaryPairIso`. -/
theorem diskBoundaryPairIso_def :
    g.diskBoundaryPairIso.{u} =
      { hom := g.diskBoundaryPairMap
        inv := g.symm.diskBoundaryPairMap
        hom_inv_id := by
          rw [← diskBoundaryPairMap_trans, self_trans_symm, diskBoundaryPairMap_refl]
        inv_hom_id := by
          rw [← diskBoundaryPairMap_trans, symm_trans_self, diskBoundaryPairMap_refl] } :=
  (rfl)

/-- The forward morphism of `g.diskBoundaryPairIso` is `g.diskBoundaryPairMap`. -/
@[simp]
theorem diskBoundaryPairIso_hom :
    g.diskBoundaryPairIso.{u}.hom = g.diskBoundaryPairMap.{u} :=
  (rfl)

/-- The inverse morphism of `g.diskBoundaryPairIso` is `g.symm.diskBoundaryPairMap`. -/
@[simp]
theorem diskBoundaryPairIso_inv :
    g.diskBoundaryPairIso.{u}.inv = g.symm.diskBoundaryPairMap.{u} :=
  (rfl)

/-- The identity linear isometry equivalence induces `Iso.refl` on `TauCeti.diskBoundaryPair n`. -/
@[simp]
theorem diskBoundaryPairIso_refl :
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).diskBoundaryPairIso.{u} =
      Iso.refl (TauCeti.diskBoundaryPair.{u} n) :=
  Iso.ext (diskBoundaryPairMap_refl.trans (Iso.refl_hom _).symm)

/-- Inverting `g` inverts the induced pair isomorphism `g.diskBoundaryPairIso`. -/
@[simp]
theorem diskBoundaryPairIso_symm :
    g.symm.diskBoundaryPairIso.{u} = g.diskBoundaryPairIso.{u}.symm :=
  Iso.ext rfl

/-- `LinearIsometryEquiv.diskBoundaryPairIso` sends `g.trans g'` to isomorphism composition. -/
@[simp]
theorem diskBoundaryPairIso_trans :
    (g.trans g').diskBoundaryPairIso.{u} =
      g.diskBoundaryPairIso.{u} ≪≫ g'.diskBoundaryPairIso.{u} :=
  Iso.ext (diskBoundaryPairMap_trans g g')

end PairAction

end LinearIsometryEquiv

namespace TauCeti

section Antipodal

/-- The antipodal map `x ↦ -x` of the closed Euclidean disk `TopCat.disk n`. -/
def diskNeg (n : ℕ) : TopCat.disk.{u} n ⟶ TopCat.disk.{u} n :=
  TopCat.ofHom ⟨fun x ↦ ULift.up (-x.down), by fun_prop⟩

/-- Explicit definition of `TauCeti.diskNeg`. -/
theorem diskNeg_def (n : ℕ) :
    diskNeg.{u} n = TopCat.ofHom ⟨fun x ↦ ULift.up (-x.down), by fun_prop⟩ :=
  (rfl)

/-- `TauCeti.diskNeg n` negates the underlying point in the closed unit ball. -/
@[simp, grind =]
theorem diskNeg_apply_down {n : ℕ} (x : TopCat.disk.{u} n) :
    (diskNeg.{u} n x).down = -x.down :=
  (rfl)

/-- `TauCeti.diskNeg n` is a pointwise involution on `TopCat.disk n`. -/
@[simp]
theorem diskNeg_diskNeg_apply {n : ℕ} (x : TopCat.disk.{u} n) :
    diskNeg.{u} n (diskNeg.{u} n x) = x :=
  ULift.ext (neg_neg x.down)

/-- Composing `TauCeti.diskNeg n` with itself yields the identity morphism on `TopCat.disk n`. -/
@[simp]
theorem diskNeg_comp_diskNeg {n : ℕ} :
    diskNeg.{u} n ≫ diskNeg.{u} n = 𝟙 _ := by
  ext x
  exact diskNeg_diskNeg_apply x

/-- The disk self-map induced by `LinearIsometryEquiv.neg` equals `TauCeti.diskNeg n`. -/
@[simp]
theorem diskMap_neg {n : ℕ} :
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).diskMap = diskNeg.{u} n := by
  ext x
  exact ULift.ext (Subtype.ext (by simp))

/-- The boundary inclusion intertwines `TauCeti.diskBoundaryNeg` and `TauCeti.diskNeg`. -/
@[reassoc (attr := simp)]
theorem diskBoundaryNeg_comp_diskBoundaryInclusion {n : ℕ} :
    diskBoundaryNeg.{u} n ≫ TopCat.diskBoundaryInclusion.{u} n =
      TopCat.diskBoundaryInclusion.{u} n ≫ diskNeg.{u} n := by
  rw [← LinearIsometryEquiv.diskBoundaryMap_neg, ← diskMap_neg]
  exact LinearIsometryEquiv.diskBoundaryMap_comp_diskBoundaryInclusion _

/-- The antipodal map `TauCeti.diskNeg n` fixes the disk center `TauCeti.diskCenter n`. -/
@[simp]
theorem diskNeg_diskCenter (n : ℕ) :
    diskNeg.{u} n (diskCenter.{u} n) = diskCenter.{u} n := by
  apply ULift.ext
  apply Subtype.ext
  simp

/-- Composing `TauCeti.diskBoundaryNeg n` with itself yields the identity on
`TopCat.diskBoundary n`. -/
@[simp]
theorem diskBoundaryNeg_comp_diskBoundaryNeg {n : ℕ} :
    diskBoundaryNeg.{u} n ≫ diskBoundaryNeg.{u} n = 𝟙 _ := by
  ext s
  exact diskBoundaryNeg_diskBoundaryNeg_apply s

/-- A point of `TopCat.disk n` is fixed by the antipodal map `TauCeti.diskNeg` if and only if it is
the center `TauCeti.diskCenter n`. -/
@[simp, grind =]
theorem isFixedPt_diskNeg_iff {n : ℕ} (z : TopCat.disk.{u} n) :
    Function.IsFixedPt (diskNeg.{u} n) z ↔ z = diskCenter.{u} n := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Function.IsFixedPt, diskNeg_diskCenter]⟩
  have h1 : (-z.down : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) = z.down := by
    simpa [Function.IsFixedPt] using congrArg ULift.down h
  have h2 : -(z.down : EuclideanSpace ℝ (Fin n)) = (z.down : EuclideanSpace ℝ (Fin n)) :=
    congrArg Subtype.val h1
  have hz0 : (z.down : EuclideanSpace ℝ (Fin n)) = 0 := by
    ext i
    have hi := congrFun (congrArg WithLp.ofLp h2) i
    simp only [WithLp.ofLp_neg, Pi.neg_apply] at hi
    rw [WithLp.ofLp_zero, Pi.zero_apply]
    linarith
  exact ULift.ext (Subtype.ext (hz0.trans (coe_diskCenter_down n).symm))

/-- The antipodal map `TauCeti.diskBoundaryNeg` on the boundary sphere `TopCat.diskBoundary n` has
no fixed points. -/
theorem not_isFixedPt_diskBoundaryNeg {n : ℕ} (s : TopCat.diskBoundary.{u} n) :
    ¬ Function.IsFixedPt (diskBoundaryNeg.{u} n) s := by
  intro h
  have hinc : Function.IsFixedPt (diskNeg.{u} n) (TopCat.diskBoundaryInclusion.{u} n s) := by
    rw [Function.IsFixedPt]
    exact (ConcreteCategory.congr_hom diskBoundaryNeg_comp_diskBoundaryInclusion s).symm.trans
      (congrArg (TopCat.diskBoundaryInclusion.{u} n) h)
  rw [isFixedPt_diskNeg_iff] at hinc
  exact diskCenter_notMem_range_diskBoundaryInclusion n ⟨s, hinc⟩

/-- Non-vacuity and non-tautology witness on the nontrivial 1-disk `TopCat.disk 1` and its boundary
`TopCat.diskBoundary 1`: `TauCeti.diskNeg 1` fixes `TauCeti.diskCenter 1` and moves a boundary
image point, while `TauCeti.diskBoundaryNeg 1` moves a point of `TopCat.diskBoundary 1`. -/
theorem diskNeg_disk_one_witness :
    Nontrivial (TopCat.disk.{u} 1) ∧
      Function.IsFixedPt (diskNeg.{u} 1) (diskCenter.{u} 1) ∧
      (∃ z : TopCat.disk.{u} 1, ¬ Function.IsFixedPt (diskNeg.{u} 1) z) ∧
      (∃ s : TopCat.diskBoundary.{u} 1, ¬ Function.IsFixedPt (diskBoundaryNeg.{u} 1) s) := by
  let s₀ : TopCat.diskBoundary.{u} 1 := ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne : TopCat.diskBoundaryInclusion.{u} 1 s₀ ≠ diskCenter.{u} 1 := fun h ↦
    diskCenter_notMem_range_diskBoundaryInclusion 1 ⟨s₀, h⟩
  refine ⟨⟨⟨TopCat.diskBoundaryInclusion.{u} 1 s₀, diskCenter.{u} 1, hne⟩⟩,
    (isFixedPt_diskNeg_iff _).2 rfl,
    ⟨TopCat.diskBoundaryInclusion.{u} 1 s₀, by rwa [isFixedPt_diskNeg_iff]⟩,
    ⟨s₀, not_isFixedPt_diskBoundaryNeg s₀⟩⟩

/-- The antipodal involution `(D^n, ∂D^n) ⟶ (D^n, ∂D^n)` of the standard disk-boundary pair. -/
def diskBoundaryPairNeg (n : ℕ) : diskBoundaryPair.{u} n ⟶ diskBoundaryPair.{u} n :=
  TopPair.ofHom (diskNeg.{u} n) (diskBoundaryNeg.{u} n)
    diskBoundaryNeg_comp_diskBoundaryInclusion

/-- Explicit definition of `TauCeti.diskBoundaryPairNeg`. -/
theorem diskBoundaryPairNeg_def (n : ℕ) :
    diskBoundaryPairNeg.{u} n =
      TopPair.ofHom (diskNeg.{u} n) (diskBoundaryNeg.{u} n)
        diskBoundaryNeg_comp_diskBoundaryInclusion :=
  (rfl)

/-- The ambient disk component of `TauCeti.diskBoundaryPairNeg n` is `TauCeti.diskNeg n`. -/
@[simp]
theorem diskBoundaryPairNeg_fst (n : ℕ) :
    TopPair.Hom.fst (diskBoundaryPairNeg.{u} n) = diskNeg.{u} n :=
  (rfl)

/-- The boundary sphere component of `TauCeti.diskBoundaryPairNeg n` is
`TauCeti.diskBoundaryNeg n`. -/
@[simp]
theorem diskBoundaryPairNeg_snd (n : ℕ) :
    TopPair.Hom.snd (diskBoundaryPairNeg.{u} n) = diskBoundaryNeg.{u} n :=
  (rfl)

/-- The pair morphism induced by `LinearIsometryEquiv.neg` equals `TauCeti.diskBoundaryPairNeg n`.
-/
@[simp]
theorem diskBoundaryPairMap_neg {n : ℕ} :
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).diskBoundaryPairMap.{u} =
      diskBoundaryPairNeg.{u} n := by
  ext : 2 <;> simp

/-- Composing `TauCeti.diskBoundaryPairNeg n` with itself yields the identity pair morphism. -/
@[simp]
theorem diskBoundaryPairNeg_comp_self {n : ℕ} :
    diskBoundaryPairNeg.{u} n ≫ diskBoundaryPairNeg.{u} n = 𝟙 (diskBoundaryPair.{u} n) := by
  ext : 2
  · exact ConcreteCategory.congr_hom diskBoundaryNeg_comp_diskBoundaryNeg _
  · exact ConcreteCategory.congr_hom diskNeg_comp_diskNeg _

/-- The antipodal self-isomorphism `(D^n, ∂D^n) ≅ (D^n, ∂D^n)` of the standard disk-boundary
pair. -/
def diskBoundaryPairNegIso (n : ℕ) : diskBoundaryPair.{u} n ≅ diskBoundaryPair.{u} n where
  hom := diskBoundaryPairNeg.{u} n
  inv := diskBoundaryPairNeg.{u} n
  hom_inv_id := diskBoundaryPairNeg_comp_self
  inv_hom_id := diskBoundaryPairNeg_comp_self

/-- Explicit definition of `TauCeti.diskBoundaryPairNegIso`. -/
theorem diskBoundaryPairNegIso_def (n : ℕ) :
    diskBoundaryPairNegIso.{u} n =
      { hom := diskBoundaryPairNeg.{u} n
        inv := diskBoundaryPairNeg.{u} n
        hom_inv_id := diskBoundaryPairNeg_comp_self
        inv_hom_id := diskBoundaryPairNeg_comp_self } :=
  (rfl)

/-- The forward morphism of `TauCeti.diskBoundaryPairNegIso n` is `TauCeti.diskBoundaryPairNeg n`.
-/
@[simp]
theorem diskBoundaryPairNegIso_hom (n : ℕ) :
    (diskBoundaryPairNegIso.{u} n).hom = diskBoundaryPairNeg.{u} n :=
  (rfl)

/-- The inverse morphism of `TauCeti.diskBoundaryPairNegIso n` is `TauCeti.diskBoundaryPairNeg n`.
-/
@[simp]
theorem diskBoundaryPairNegIso_inv (n : ℕ) :
    (diskBoundaryPairNegIso.{u} n).inv = diskBoundaryPairNeg.{u} n :=
  (rfl)

/-- The antipodal pair isomorphism `TauCeti.diskBoundaryPairNegIso n` is its own inverse. -/
@[simp]
theorem diskBoundaryPairNegIso_symm (n : ℕ) :
    (diskBoundaryPairNegIso.{u} n).symm = diskBoundaryPairNegIso.{u} n :=
  Iso.ext rfl

/-- The pair isomorphism induced by `LinearIsometryEquiv.neg` equals
`TauCeti.diskBoundaryPairNegIso n`. -/
@[simp]
theorem diskBoundaryPairIso_neg (n : ℕ) :
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).diskBoundaryPairIso.{u} =
      diskBoundaryPairNegIso.{u} n :=
  Iso.ext diskBoundaryPairMap_neg

/-- Negation on `EuclideanSpace ℝ (Fin n)` has determinant `(-1) ^ n`. -/
theorem det_neg_euclideanSpace_fin (n : ℕ) :
    LinearMap.det (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toLinearMap =
      (-1 : ℝ) ^ n := by
  have hneg : (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toLinearMap =
      (-1 : ℝ) • LinearMap.id := by
    ext x
    simp
  rw [hneg, LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id, mul_one]

/-- The coordinate-swapping linear isometry equivalence `(x₀, x₁) ↦ (x₁, x₀)` of
`EuclideanSpace ℝ (Fin 2)`. -/
def swapEuclideanFinTwo : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

/-- Explicit definition of `TauCeti.swapEuclideanFinTwo` via `LinearIsometryEquiv.piLpCongrLeft`. -/
theorem swapEuclideanFinTwo_def :
    swapEuclideanFinTwo = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1) :=
  (rfl)

/-- Coordinate evaluation of `TauCeti.swapEuclideanFinTwo` swaps indices `0` and `1`. -/
@[simp, grind =]
theorem swapEuclideanFinTwo_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    swapEuclideanFinTwo v i = v (Equiv.swap (0 : Fin 2) 1 i) := (rfl)

/-- `TauCeti.swapEuclideanFinTwo` is a pointwise involution on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem swapEuclideanFinTwo_swapEuclideanFinTwo (v : EuclideanSpace ℝ (Fin 2)) :
    swapEuclideanFinTwo (swapEuclideanFinTwo v) = v := by ext i; simp

/-- `TauCeti.swapEuclideanFinTwo` is its own inverse. -/
@[simp]
theorem swapEuclideanFinTwo_symm : swapEuclideanFinTwo.symm = swapEuclideanFinTwo :=
  LinearIsometryEquiv.ext fun v ↦
    swapEuclideanFinTwo.symm_apply_eq.2 (swapEuclideanFinTwo_swapEuclideanFinTwo v).symm

/-- The coordinate-swapping reflection on `EuclideanSpace ℝ (Fin 2)` has determinant `-1`. -/
theorem det_swapEuclideanFinTwo :
    LinearMap.det swapEuclideanFinTwo.toLinearMap = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb : b.det (b ∘ Equiv.swap (0 : Fin 2) 1) = -1 := by
    rw [b.det.map_perm, b.det_self, Equiv.Perm.sign_swap (by decide)]
    norm_num
  have hmap : swapEuclideanFinTwo.toLinearMap ∘ b = b ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    fin_cases i <;>
    · ext j
      fin_cases j <;> simp [b]
  have hdet := b.det_comp swapEuclideanFinTwo.toLinearMap b
  rw [b.det_self, mul_one, hmap, hb] at hdet
  exact hdet.symm

end Antipodal

end TauCeti

namespace TauCeti.TopCat

section OrthogonalHomotopy

private lemma det_eq_one_or_neg_one_linearIsometryEquiv {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det g.toLinearMap = 1 ∨ LinearMap.det g.toLinearMap = -1 := by
  obtain ⟨A, rfl⟩ := _root_.Matrix.UnitaryGroup.toLinearIsometryEquiv.surjective g
  have hdet : LinearMap.det (_root_.Matrix.UnitaryGroup.toLinearIsometryEquiv A).toLinearMap =
      (A : _root_.Matrix (Fin n) (Fin n) ℝ).det :=
    _root_.Matrix.UnitaryGroup.det_toLinearIsometryEquiv A
  rw [hdet]
  exact det_eq_one_or_neg_one_of_mem_orthogonalGroup A.property

private def diskPathHomotopy {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (γ : I → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hγ : Continuous fun t ↦ ((γ t).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (h0 : γ 0 = g) (h1 : γ 1 = .refl ℝ _) :
    TopCat.Homotopy g.diskMap.{u} (𝟙 (TopCat.disk.{u} n)) :=
  linearIsometryEquivPathHomotopy.{u} (S := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (fun t _ hx ↦ by simpa using hx) hγ
    (f₀ := (LinearIsometryEquiv.diskMap.{u} g).hom) (f₁ := ContinuousMap.id _)
    (fun w ↦ (LinearIsometryEquiv.coe_diskMap_apply_down g w).trans (by rw [h0]))
    (fun w ↦ by simp [h1])

private lemma coe_diskPathHomotopy_apply_down {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (γ : I → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hγ : Continuous fun t ↦ ((γ t).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (h0 : γ 0 = g) (h1 : γ 1 = .refl ℝ _) (t : I) (w : TopCat.disk.{u} n) :
    ((diskPathHomotopy.{u} γ hγ h0 h1 (t, w)).down : EuclideanSpace ℝ (Fin n)) =
      γ t w.down :=
  coe_linearIsometryEquivPathHomotopy_apply_down _ _ _ _ (t, w)

private def diskBoundaryPathHomotopy {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (γ : I → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hγ : Continuous fun t ↦ ((γ t).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (h0 : γ 0 = g) (h1 : γ 1 = .refl ℝ _) :
    TopCat.Homotopy g.diskBoundaryMap.{u} (𝟙 (TopCat.diskBoundary.{u} n)) :=
  linearIsometryEquivPathHomotopy.{u} (S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (fun t _ hx ↦ by simpa using hx) hγ
    (f₀ := (LinearIsometryEquiv.diskBoundaryMap.{u} g).hom) (f₁ := ContinuousMap.id _)
    (fun s ↦ (LinearIsometryEquiv.coe_diskBoundaryMap_apply_down g s).trans (by rw [h0]))
    (fun s ↦ by simp [h1])

private lemma coe_diskBoundaryPathHomotopy_apply_down {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (γ : I → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hγ : Continuous fun t ↦ ((γ t).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (h0 : γ 0 = g) (h1 : γ 1 = .refl ℝ _) (t : I) (s : TopCat.diskBoundary.{u} n) :
    ((diskBoundaryPathHomotopy.{u} γ hγ h0 h1 (t, s)).down : EuclideanSpace ℝ (Fin n)) =
      γ t s.down :=
  coe_linearIsometryEquivPathHomotopy_apply_down _ _ _ _ (t, s)

private lemma diskPathHomotopy_w {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (γ : I → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hγ : Continuous fun t ↦ ((γ t).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (h0 : γ 0 = g) (h1 : γ 1 = .refl ℝ _) :
    TopCat.diskBoundaryInclusion.{u} n ▷ TopCat.I ≫ (diskPathHomotopy.{u} γ hγ h0 h1).h =
      (diskBoundaryPathHomotopy.{u} γ hγ h0 h1).h ≫ TopCat.diskBoundaryInclusion.{u} n := by
  ext p
  rw [TopCat.comp_app, TopCat.Homotopy.h_hom_apply, TopCat.whiskerRight_apply,
    TopCat.comp_app, TopCat.Homotopy.h_hom_apply]
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_diskPathHomotopy_apply_down, coe_diskBoundaryInclusion_apply_down,
    coe_diskBoundaryInclusion_apply_down, coe_diskBoundaryPathHomotopy_apply_down]

private def pairPathHomotopyAux {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (γ : I → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hγ : Continuous fun t ↦ ((γ t).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (h0 : γ 0 = g) (h1 : γ 1 = .refl ℝ _) :
    TopPair.Homotopy g.diskBoundaryPairMap.{u} (𝟙 (diskBoundaryPair.{u} n)) where
  fst := diskPathHomotopy.{u} γ hγ h0 h1
  snd := diskBoundaryPathHomotopy.{u} γ hγ h0 h1
  w := diskPathHomotopy_w γ hγ h0 h1

/-- Explicit homotopy of topological pairs from `g.diskBoundaryPairMap` to the identity of
`TauCeti.diskBoundaryPair n` when `det g = 1`, traced along a shared path in the special orthogonal
group on both the closed unit ball and the unit sphere. -/
def diskBoundaryPairMapHomotopyId {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hg : LinearMap.det g.toLinearMap = 1) :
    TopPair.Homotopy g.diskBoundaryPairMap.{u} (𝟙 (diskBoundaryPair.{u} n)) :=
  let hpath := exists_path_linearIsometryEquiv_of_det_eq (g' := .refl ℝ _) <|
    hg.trans LinearMap.det_id.symm
  pairPathHomotopyAux hpath.choose hpath.choose_spec.1 hpath.choose_spec.2.1 hpath.choose_spec.2.2

/-- The boundary map `g.diskBoundaryMap` of a linear isometry equivalence `g` of
`EuclideanSpace ℝ (Fin n)` is homotopic to the identity of `TopCat.diskBoundary n` if and only if
`det g = 1`. -/
theorem homotopic_diskBoundaryMap_id_iff {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (g.diskBoundaryMap.{u}).hom.Homotopic (ContinuousMap.id _) ↔
      LinearMap.det g.toLinearMap = 1 := by
  refine ⟨fun h ↦ ?_, homotopic_diskBoundaryMap_id_of_det_eq_one⟩
  cases n with
  | zero =>
    have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := by infer_instance
    have hg : g.toLinearMap = LinearMap.id := Subsingleton.elim _ _
    rw [hg, LinearMap.det_id]
  | succ m =>
    obtain ⟨H⟩ := h
    let H₀ : TopCat.Homotopy (LinearIsometryEquiv.diskBoundaryMap.{0} g)
        (𝟙 (TopCat.sphere.{0} m)) :=
      { toFun p := ULift.up (H (p.1, ULift.up p.2.down)).down
        continuous_toFun := continuous_uliftUp.comp <| continuous_uliftDown.comp <|
          H.continuous.comp (continuous_fst.prodMk (continuous_uliftUp.comp
            (continuous_uliftDown.comp continuous_snd)))
        map_zero_left x := ULift.ext <| Subtype.ext <| by
          have h0 := congrArg (fun z : TopCat.diskBoundary.{u} (m + 1) ↦
              (z.down : EuclideanSpace ℝ (Fin (m + 1)))) (H.apply_zero (ULift.up x.down))
          exact h0.trans ((LinearIsometryEquiv.coe_diskBoundaryMap_apply_down g
            (ULift.up x.down)).trans
            (LinearIsometryEquiv.coe_diskBoundaryMap_apply_down g x).symm)
        map_one_left x := ULift.ext <|
          congrArg (fun z : TopCat.diskBoundary.{u} (m + 1) ↦ z.down)
            (H.apply_one (ULift.up x.down)) }
    let R := ModuleCat.of.{0} ℤ ℤ
    have hH : (reducedSingularHomologyFunctor R m).map
          (LinearIsometryEquiv.diskBoundaryMap.{0} g) =
        (reducedSingularHomologyFunctor R m).map (𝟙 (TopCat.sphere.{0} m)) :=
      reducedSingularHomologyFunctor_map_eq_of_homotopy R H₀ m
    rw [reducedSingularHomologyFunctor_map_diskBoundaryMap R g,
      CategoryTheory.Functor.map_id] at hH
    let e := reducedSingularHomologyTopCatSphereIso.{0} R m
    rcases det_eq_one_or_neg_one_linearIsometryEquiv g with hd | hd
    · exact hd
    · have hs : (SignType.sign (LinearMap.det g.toLinearMap) : ℤ) = -1 := by
        rw [hd]
        norm_num
      rw [hs, neg_one_smul] at hH
      have hneg : (-𝟙 ((reducedSingularHomologyFunctor R m).obj
          (TopCat.diskBoundary.{0} (m + 1)))) = -𝟙 ((reducedSingularHomologyFunctor R m).obj
          (TopCat.sphere.{0} m)) := rfl
      rw [hneg] at hH
      have hsign := congrArg (fun φ ↦ (e.inv ≫ φ ≫ e.hom).hom (1 : ℤ)) hH
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp,
        Iso.inv_hom_id, ModuleCat.hom_neg, ModuleCat.hom_id, LinearMap.neg_apply,
        LinearMap.id_apply] at hsign
      norm_num at hsign

/-- The pair map `g.diskBoundaryPairMap` of a linear isometry equivalence `g` of
`EuclideanSpace ℝ (Fin n)` is homotopic through maps of pairs to the identity of
`TauCeti.diskBoundaryPair n` if and only if `det g = 1`. -/
theorem topPairHomotopic_diskBoundaryPairMap_id_iff {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    TopPair.Homotopic g.diskBoundaryPairMap.{u} (𝟙 (diskBoundaryPair.{u} n)) ↔
      LinearMap.det g.toLinearMap = 1 :=
  ⟨fun ⟨H⟩ ↦ (homotopic_diskBoundaryMap_id_iff g).mp ⟨H.snd⟩,
    fun hg ↦ ⟨diskBoundaryPairMapHomotopyId hg⟩⟩

private lemma det_trans_symm_eq_one_iff {n : ℕ}
    (g g' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det (g.trans g'.symm).toLinearMap = 1 ↔
      LinearMap.det g.toLinearMap = LinearMap.det g'.toLinearMap := by
  have hcomp : (g.trans g'.symm).toLinearMap = g'.symm.toLinearMap ∘ₗ g.toLinearMap := rfl
  have hsymm : g'.symm.toLinearMap ∘ₗ g'.toLinearMap = LinearMap.id :=
    LinearMap.ext g'.symm_apply_apply
  have hdet_symm := congrArg LinearMap.det hsymm
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet_symm
  rw [hcomp, LinearMap.det_comp]
  rcases det_eq_one_or_neg_one_linearIsometryEquiv g with hg | hg <;>
    rcases det_eq_one_or_neg_one_linearIsometryEquiv g' with hg' | hg' <;>
    rw [hg] <;> rw [hg'] at hdet_symm ⊢ <;> constructor <;> intro h <;> linarith

/-- Two linear isometry equivalences `g` and `g'` of `EuclideanSpace ℝ (Fin n)` induce homotopic
maps on the boundary sphere `TopCat.diskBoundary n` if and only if `det g = det g'`. -/
theorem homotopic_diskBoundaryMap_iff {n : ℕ}
    (g g' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (g.diskBoundaryMap.{u}).hom.Homotopic (g'.diskBoundaryMap.{u}).hom ↔
      LinearMap.det g.toLinearMap = LinearMap.det g'.toLinearMap := by
  rw [← det_trans_symm_eq_one_iff, ← homotopic_diskBoundaryMap_id_iff.{u}]
  constructor
  · intro h
    have hcomp := ContinuousMap.Homotopic.comp
      (ContinuousMap.Homotopic.refl (g'.symm.diskBoundaryMap.{u}).hom) h
    have hleft : (g'.symm.diskBoundaryMap.{u}).hom.comp (g.diskBoundaryMap.{u}).hom =
        ((g.trans g'.symm).diskBoundaryMap.{u}).hom := by
      rw [LinearIsometryEquiv.diskBoundaryMap_trans, TopCat.hom_comp]
    have hright : (g'.symm.diskBoundaryMap.{u}).hom.comp (g'.diskBoundaryMap.{u}).hom =
        ContinuousMap.id _ := by
      rw [← TopCat.hom_comp, ← LinearIsometryEquiv.diskBoundaryMap_trans,
        LinearIsometryEquiv.self_trans_symm, LinearIsometryEquiv.diskBoundaryMap_refl,
        TopCat.hom_id]
    rwa [hleft, hright] at hcomp
  · intro h
    have hcomp := ContinuousMap.Homotopic.comp
      (ContinuousMap.Homotopic.refl (g'.diskBoundaryMap.{u}).hom) h
    have hleft : (g'.diskBoundaryMap.{u}).hom.comp ((g.trans g'.symm).diskBoundaryMap.{u}).hom =
        (g.diskBoundaryMap.{u}).hom := by
      rw [← TopCat.hom_comp, ← LinearIsometryEquiv.diskBoundaryMap_trans,
        ← LinearIsometryEquiv.trans_assoc, LinearIsometryEquiv.symm_trans_self,
        LinearIsometryEquiv.trans_refl]
    have hright : (g'.diskBoundaryMap.{u}).hom.comp (ContinuousMap.id _) =
        (g'.diskBoundaryMap.{u}).hom := ContinuousMap.comp_id _
    rwa [hleft, hright] at hcomp

/-- Two linear isometry equivalences `g` and `g'` of `EuclideanSpace ℝ (Fin n)` induce homotopic
morphisms of topological pairs on `TauCeti.diskBoundaryPair n` if and only if `det g = det g'`. -/
theorem topPairHomotopic_diskBoundaryPairMap_iff {n : ℕ}
    (g g' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    TopPair.Homotopic g.diskBoundaryPairMap.{u} g'.diskBoundaryPairMap.{u} ↔
      LinearMap.det g.toLinearMap = LinearMap.det g'.toLinearMap := by
  refine ⟨fun ⟨H⟩ ↦ (homotopic_diskBoundaryMap_iff.{u} g g').mp ⟨H.snd⟩, fun h ↦ ?_⟩
  obtain ⟨H⟩ := (topPairHomotopic_diskBoundaryPairMap_id_iff.{u} (g.trans g'.symm)).mpr
    ((det_trans_symm_eq_one_iff g g').mpr h)
  have H' := (TopPair.Homotopy.refl g'.diskBoundaryPairMap.{u}).comp H
  have hleft : (g.trans g'.symm).diskBoundaryPairMap.{u} ≫ g'.diskBoundaryPairMap.{u} =
      g.diskBoundaryPairMap.{u} := by
    rw [← LinearIsometryEquiv.diskBoundaryPairMap_trans,
      ← LinearIsometryEquiv.trans_assoc, LinearIsometryEquiv.symm_trans_self,
      LinearIsometryEquiv.trans_refl]
  have hright : 𝟙 (diskBoundaryPair.{u} n) ≫ g'.diskBoundaryPairMap.{u} =
      g'.diskBoundaryPairMap.{u} := Category.id_comp _
  rw [hleft, hright] at H'
  exact ⟨H'⟩

/-- The antipodal map `TauCeti.diskBoundaryNeg n` on the boundary sphere `TopCat.diskBoundary n`
is homotopic to the identity if and only if `n` is even. -/
theorem homotopic_diskBoundaryNeg_id_iff {n : ℕ} :
    (TauCeti.diskBoundaryNeg.{u} n).hom.Homotopic (ContinuousMap.id _) ↔ Even n := by
  rw [← LinearIsometryEquiv.diskBoundaryMap_neg, homotopic_diskBoundaryMap_id_iff,
    det_neg_euclideanSpace_fin, neg_one_pow_eq_one_iff_even (by norm_num)]

/-- The antipodal map `TauCeti.diskBoundaryPairNeg n` on the disk-boundary pair
`TauCeti.diskBoundaryPair n` is homotopic through maps of pairs to the identity if and only if `n`
is even. -/
theorem topPairHomotopic_diskBoundaryPairNeg_id_iff {n : ℕ} :
    TopPair.Homotopic (diskBoundaryPairNeg.{u} n) (𝟙 (TauCeti.diskBoundaryPair.{u} n)) ↔
      Even n := by
  rw [← diskBoundaryPairMap_neg, topPairHomotopic_diskBoundaryPairMap_id_iff,
    det_neg_euclideanSpace_fin, neg_one_pow_eq_one_iff_even (by norm_num)]

end OrthogonalHomotopy

section Witnesses

/-- Positive parity witness (`n = 2`): on the boundary circle `∂D² = S¹`, the antipodal map is
homotopic to the identity (via half-turn rotation in `SO(2)`). -/
theorem homotopic_diskBoundaryNeg_two_id :
    (TauCeti.diskBoundaryNeg.{u} 2).hom.Homotopic (ContinuousMap.id _) :=
  homotopic_diskBoundaryNeg_id_iff.mpr ⟨1, rfl⟩

/-- Positive pair-homotopy witness (`n = 2`): on `(D², ∂D²)`, the antipodal map is homotopic
through maps of pairs to the identity. -/
theorem topPairHomotopic_diskBoundaryPairNeg_two_id :
    TopPair.Homotopic (diskBoundaryPairNeg.{u} 2) (𝟙 (TauCeti.diskBoundaryPair.{u} 2)) :=
  topPairHomotopic_diskBoundaryPairNeg_id_iff.mpr ⟨1, rfl⟩

/-- Negative parity witness (`n = 1`): on `∂D¹ = S⁰`, the antipodal swap is not homotopic to the
identity. -/
theorem not_homotopic_diskBoundaryNeg_one_id :
    ¬ (TauCeti.diskBoundaryNeg.{u} 1).hom.Homotopic (ContinuousMap.id _) := by
  rw [homotopic_diskBoundaryNeg_id_iff]
  decide

/-- Negative parity witness (`n = 3`): on the 2-sphere `∂D³ = S²`, the antipodal map is not
homotopic to the identity. -/
theorem not_homotopic_diskBoundaryNeg_three_id :
    ¬ (TauCeti.diskBoundaryNeg.{u} 3).hom.Homotopic (ContinuousMap.id _) := by
  rw [homotopic_diskBoundaryNeg_id_iff]
  decide

/-- Negative pair-homotopy witness (`n = 3`): on `(D³, ∂D³)`, the antipodal map is not homotopic
through maps of pairs to the identity. -/
theorem not_topPairHomotopic_diskBoundaryPairNeg_three_id :
    ¬ TopPair.Homotopic (diskBoundaryPairNeg.{u} 3) (𝟙 (TauCeti.diskBoundaryPair.{u} 3)) := by
  rw [topPairHomotopic_diskBoundaryPairNeg_id_iff]
  decide

/-- Negative reflection witness (`n = 2`): the coordinate-swapping reflection `(x₀, x₁) ↦ (x₁, x₀)`
on `EuclideanSpace ℝ (Fin 2)` induces a map on `∂D²` that is not homotopic to the identity. -/
theorem not_homotopic_diskBoundaryMap_swapEuclideanFinTwo_id :
    ¬ (swapEuclideanFinTwo.diskBoundaryMap.{u}).hom.Homotopic (ContinuousMap.id _) := by
  rw [homotopic_diskBoundaryMap_id_iff, det_swapEuclideanFinTwo]
  norm_num

/-- Negative pair reflection witness (`n = 2`): the coordinate-swapping reflection on
`EuclideanSpace ℝ (Fin 2)` induces a morphism on `(D², ∂D²)` that is not homotopic through maps of
pairs to the identity. -/
theorem not_topPairHomotopic_diskBoundaryPairMap_swapEuclideanFinTwo_id :
    ¬ TopPair.Homotopic swapEuclideanFinTwo.diskBoundaryPairMap.{u}
        (𝟙 (TauCeti.diskBoundaryPair.{u} 2)) := by
  rw [topPairHomotopic_diskBoundaryPairMap_id_iff, det_swapEuclideanFinTwo]
  norm_num

end Witnesses

section Alexander

/-- Conjugate a self-homeomorphism of `TopCat.disk n` across `Homeomorph.ulift` to a
self-homeomorphism of `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
def diskClosedBallHomeomorph {n : ℕ} (f : TopCat.disk.{u} n ≃ₜ TopCat.disk.{u} n) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (Homeomorph.ulift.{u}).symm.trans (f.trans Homeomorph.ulift.{u})

/-- Explicit definition of `TauCeti.TopCat.diskClosedBallHomeomorph`. -/
theorem diskClosedBallHomeomorph_def {n : ℕ} (f : TopCat.disk.{u} n ≃ₜ TopCat.disk.{u} n) :
    diskClosedBallHomeomorph f =
      (Homeomorph.ulift.{u}).symm.trans (f.trans Homeomorph.ulift.{u}) := (rfl)

/-- Forward evaluation of `TauCeti.TopCat.diskClosedBallHomeomorph f` on `closedBall 0 1`. -/
@[simp, grind =]
theorem diskClosedBallHomeomorph_apply {n : ℕ} (f : TopCat.disk.{u} n ≃ₜ TopCat.disk.{u} n)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    diskClosedBallHomeomorph f x = (f (ULift.up x)).down := (rfl)

/-- Inverse evaluation of `TauCeti.TopCat.diskClosedBallHomeomorph f` on `closedBall 0 1`. -/
@[simp, grind =]
theorem diskClosedBallHomeomorph_symm_apply {n : ℕ} (f : TopCat.disk.{u} n ≃ₜ TopCat.disk.{u} n)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (diskClosedBallHomeomorph f).symm x = (f.symm (ULift.up x)).down := (rfl)

/-- `TauCeti.TopCat.diskClosedBallHomeomorph` sends the identity homeomorphism to `Homeomorph.refl`.
-/
@[simp]
theorem diskClosedBallHomeomorph_refl (n : ℕ) :
    diskClosedBallHomeomorph (Homeomorph.refl (TopCat.disk.{u} n)) =
      Homeomorph.refl (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  Homeomorph.ext fun _ ↦ rfl

/-- `TauCeti.TopCat.diskClosedBallHomeomorph` preserves homeomorphism composition `f.trans g`. -/
@[simp]
theorem diskClosedBallHomeomorph_trans {n : ℕ} (f g : TopCat.disk.{u} n ≃ₜ TopCat.disk.{u} n) :
    diskClosedBallHomeomorph (f.trans g) =
      (diskClosedBallHomeomorph f).trans (diskClosedBallHomeomorph g) :=
  Homeomorph.ext fun _ ↦ rfl

/-- `TauCeti.TopCat.diskClosedBallHomeomorph` commutes with homeomorphism inversion `f.symm`. -/
@[simp]
theorem diskClosedBallHomeomorph_symm {n : ℕ} (f : TopCat.disk.{u} n ≃ₜ TopCat.disk.{u} n) :
    diskClosedBallHomeomorph f.symm = (diskClosedBallHomeomorph f).symm :=
  Homeomorph.ext fun _ ↦ rfl

/-- If `f` fixes `TopCat.diskBoundaryInclusion n` pointwise, then
`TauCeti.TopCat.diskClosedBallHomeomorph f` fixes every unit-norm point in the closed unit ball. -/
theorem diskClosedBallHomeomorph_fix_sphere {n : ℕ} (f : TopCat.disk.{u} n ≃ₜ TopCat.disk.{u} n)
    (hf : ∀ s : TopCat.diskBoundary.{u} n,
      f (TopCat.diskBoundaryInclusion.{u} n s) = TopCat.diskBoundaryInclusion.{u} n s)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1) :
    diskClosedBallHomeomorph f x = x := by
  let s : TopCat.diskBoundary.{u} n := ULift.up ⟨x.val, mem_sphere_zero_iff_norm.2 hx⟩
  have hs : TopCat.diskBoundaryInclusion.{u} n s = ULift.up x :=
    ULift.ext (Subtype.ext (coe_diskBoundaryInclusion_apply_down n s))
  rw [diskClosedBallHomeomorph_apply, ← hs, hf s, hs]

section BoundaryFixing

variable {n : ℕ} (f : TopCat.disk.{u} n ≃ₜ TopCat.disk.{u} n)
  (hf : ∀ s : TopCat.diskBoundary.{u} n,
    f (TopCat.diskBoundaryInclusion.{u} n s) = TopCat.diskBoundaryInclusion.{u} n s)

/-- Identity extension of a boundary-fixing self-homeomorphism `f` of `TopCat.disk n` to a global
homeomorphism of `EuclideanSpace ℝ (Fin n)`, agreeing with `f` on the closed unit ball and equal to
the identity outside the open unit ball. -/
def diskExtendHomeomorph : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (diskClosedBallHomeomorph f).extendClosedBall (diskClosedBallHomeomorph_fix_sphere f hf)

/-- Explicit definition of `TauCeti.TopCat.diskExtendHomeomorph` via
`Homeomorph.extendClosedBall`. -/
theorem diskExtendHomeomorph_def :
    diskExtendHomeomorph f hf =
      (diskClosedBallHomeomorph f).extendClosedBall (diskClosedBallHomeomorph_fix_sphere f hf) :=
  (rfl)

/-- On vectors coming from `TopCat.disk n`, `TauCeti.TopCat.diskExtendHomeomorph` agrees with `f`.
-/
@[simp, grind =]
theorem diskExtendHomeomorph_coe_down (z : TopCat.disk.{u} n) :
    diskExtendHomeomorph f hf z.down.val = (f z).down.val := by
  rw [diskExtendHomeomorph_def, Homeomorph.extendClosedBall_coe, diskClosedBallHomeomorph_apply]
  rfl

/-- On the closed unit ball (`‖x‖ ≤ 1`), `TauCeti.TopCat.diskExtendHomeomorph` agrees with `f`. -/
theorem diskExtendHomeomorph_apply_of_norm_le {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    diskExtendHomeomorph f hf x = (f (ULift.up ⟨x, mem_closedBall_zero_iff.2 hx⟩)).down.val :=
  diskExtendHomeomorph_coe_down f hf (ULift.up ⟨x, mem_closedBall_zero_iff.2 hx⟩)

/-- Outside the open unit ball (`1 ≤ ‖x‖`), `TauCeti.TopCat.diskExtendHomeomorph` acts as the
identity. -/
theorem diskExtendHomeomorph_of_one_le {x : EuclideanSpace ℝ (Fin n)} (hx : 1 ≤ ‖x‖) :
    diskExtendHomeomorph f hf x = x :=
  (diskClosedBallHomeomorph f).extendClosedBall_of_one_le
    (diskClosedBallHomeomorph_fix_sphere f hf) hx

/-- The inverse of `TauCeti.TopCat.diskExtendHomeomorph f hf` is the identity extension of `f.symm`.
-/
@[simp]
theorem symm_diskExtendHomeomorph :
    (diskExtendHomeomorph f hf).symm =
      diskExtendHomeomorph f.symm (fun s ↦ f.symm_apply_eq.2 (hf s).symm) := by
  refine Homeomorph.ext fun x ↦ ?_
  by_cases hx : ‖x‖ ≤ 1
  · let z : TopCat.disk.{u} n := ULift.up ⟨x, mem_closedBall_zero_iff.2 hx⟩
    change (diskExtendHomeomorph f hf).symm z.down.val = diskExtendHomeomorph f.symm _ z.down.val
    rw [diskExtendHomeomorph_coe_down, Homeomorph.symm_apply_eq,
      diskExtendHomeomorph_coe_down, f.apply_symm_apply]
  · have hx' : 1 ≤ ‖x‖ := le_of_not_ge hx
    rw [diskExtendHomeomorph_of_one_le _ _ hx', Homeomorph.symm_apply_eq,
      diskExtendHomeomorph_of_one_le _ _ hx']

/-- `TauCeti.TopCat.diskExtendHomeomorph f hf` preserves membership in the closed unit ball
`‖x‖ ≤ 1`. -/
@[simp]
theorem norm_diskExtendHomeomorph_le_one_iff (x : EuclideanSpace ℝ (Fin n)) :
    ‖diskExtendHomeomorph f hf x‖ ≤ 1 ↔ ‖x‖ ≤ 1 :=
  (diskClosedBallHomeomorph f).norm_extendClosedBall_le_one_iff
    (diskClosedBallHomeomorph_fix_sphere f hf) x

/-- **Alexander ambient isotopy on the Euclidean disk.** Any self-homeomorphism `f` of
`TopCat.disk n` fixing every point of the boundary sphere `TopCat.diskBoundaryInclusion n` is
joined from the identity by an ambient isotopy of `TopCat.disk n` that fixes the boundary sphere at
all times, transported from `Homeomorph.alexanderIsotopyClosedBall` across `Homeomorph.ulift`. -/
def diskAlexanderIsotopy : TauCeti.AmbientIsotopy (TopCat.disk.{u} n) where
  toFun p := ULift.up <|
    ((diskClosedBallHomeomorph f).alexanderIsotopyClosedBall
      (diskClosedBallHomeomorph_fix_sphere f hf)).toContinuousMap (p.1, p.2.down)
  continuous_toFun := continuous_uliftUp.comp <|
    ((diskClosedBallHomeomorph f).alexanderIsotopyClosedBall
      (diskClosedBallHomeomorph_fix_sphere f hf)).continuous.comp
      (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
  isHomeomorph_total' := by
    let Φ := (diskClosedBallHomeomorph f).alexanderIsotopyClosedBall
      (diskClosedBallHomeomorph_fix_sphere f hf)
    let H : (I × TopCat.disk.{u} n) ≃ₜ (I × TopCat.disk.{u} n) :=
      { toFun p := (p.1, ULift.up (Φ.toContinuousMap (p.1, p.2.down)))
        invFun p := (p.1, ULift.up (Φ.symm.toContinuousMap (p.1, p.2.down)))
        left_inv p := Prod.ext rfl (ULift.ext (Φ.symm_apply_apply_slice p.1 p.2.down))
        right_inv p := Prod.ext rfl (ULift.ext (Φ.apply_symm_apply_slice p.1 p.2.down))
        continuous_toFun := continuous_fst.prodMk <| continuous_uliftUp.comp <|
          Φ.continuous.comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
        continuous_invFun := continuous_fst.prodMk <| continuous_uliftUp.comp <|
          Φ.symm.continuous.comp
            (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)) }
    exact H.isHomeomorph
  map_zero_left' z := ULift.ext <|
    ((diskClosedBallHomeomorph f).alexanderIsotopyClosedBall
      (diskClosedBallHomeomorph_fix_sphere f hf)).map_zero_left z.down

/-- Pointwise characterization of `TauCeti.TopCat.diskAlexanderIsotopy` via
`Homeomorph.alexanderIsotopyClosedBall` and `TauCeti.TopCat.diskClosedBallHomeomorph`. -/
theorem diskAlexanderIsotopy_def (t : I) (z : TopCat.disk.{u} n) :
    (diskAlexanderIsotopy f hf).toContinuousMap (t, z) =
      ULift.up (((diskClosedBallHomeomorph f).alexanderIsotopyClosedBall
        (diskClosedBallHomeomorph_fix_sphere f hf)).toContinuousMap (t, z.down)) :=
  (rfl)

/-- For positive times (`t ≠ 0`), `TauCeti.TopCat.diskAlexanderIsotopy` acts by the rescaled
identity-extended homeomorphism `t • diskExtendHomeomorph f hf (t⁻¹ • x)`. -/
theorem coe_diskAlexanderIsotopy_apply_of_ne_zero {t : I} (ht : t ≠ 0) (z : TopCat.disk.{u} n) :
    ((diskAlexanderIsotopy f hf).toContinuousMap (t, z)).down.val =
      (t : ℝ) • diskExtendHomeomorph f hf ((t : ℝ)⁻¹ • z.down.val) := by
  rw [diskAlexanderIsotopy_def, ULift.down_up, Homeomorph.coe_alexanderIsotopyClosedBall_apply,
    Homeomorph.alexanderIsotopy_apply_of_ne_zero _ _ _ ht, ← diskExtendHomeomorph_def]

/-- Full piecewise dilation formula for `TauCeti.TopCat.diskAlexanderIsotopy` in
`EuclideanSpace ℝ (Fin n)`: at `t = 0` it is the identity, and for `t ≠ 0` it is
`t • diskExtendHomeomorph f hf (t⁻¹ • x)`. -/
theorem coe_diskAlexanderIsotopy_apply (t : I) (z : TopCat.disk.{u} n) :
    ((diskAlexanderIsotopy f hf).toContinuousMap (t, z)).down.val =
      if t = 0 then z.down.val
      else (t : ℝ) • diskExtendHomeomorph f hf ((t : ℝ)⁻¹ • z.down.val) := by
  by_cases ht : t = 0
  · subst ht
    simp
  · rw [ite_eq_right ht, coe_diskAlexanderIsotopy_apply_of_ne_zero f hf ht]

/-- Inside the shrinking disk of radius `t`, `TauCeti.TopCat.diskAlexanderIsotopy` sends any point
`w` with `w.down.1 = t • z.down.1` to `t • (f z).down.1`. -/
theorem coe_diskAlexanderIsotopy_smul (t : I) (w z : TopCat.disk.{u} n)
    (hw : w.down.val = (t : ℝ) • z.down.val) :
    ((diskAlexanderIsotopy f hf).toContinuousMap (t, w)).down.val = (t : ℝ) • (f z).down.val := by
  have hw' : w.down = ⟨(t : ℝ) • z.down.val, hw ▸ w.down.property⟩ := Subtype.ext hw
  rw [diskAlexanderIsotopy_def, ULift.down_up, hw',
    Homeomorph.coe_alexanderIsotopyClosedBall_smul, diskClosedBallHomeomorph_apply]
  rfl

/-- At time `t = 1`, `TauCeti.TopCat.diskAlexanderIsotopy f hf` evaluates to `f`. -/
@[simp]
theorem diskAlexanderIsotopy_one (z : TopCat.disk.{u} n) :
    (diskAlexanderIsotopy f hf).toContinuousMap (1, z) = f z := by
  refine ULift.ext ?_
  rw [diskAlexanderIsotopy_def, ULift.down_up, ← AmbientIsotopy.final_apply,
    Homeomorph.alexanderIsotopyClosedBall_final, diskClosedBallHomeomorph_apply]
  rfl

/-- The time-`1` continuous map of `TauCeti.TopCat.diskAlexanderIsotopy` is `f`. -/
theorem diskAlexanderIsotopy_final (z : TopCat.disk.{u} n) :
    (diskAlexanderIsotopy f hf).final z = f z := by
  rw [AmbientIsotopy.final_apply, diskAlexanderIsotopy_one]

/-- At time `t`, `TauCeti.TopCat.diskAlexanderIsotopy` fixes every point of `TopCat.disk n` of norm
at least `t`. -/
theorem diskAlexanderIsotopy_apply_of_le_norm (t : I) {z : TopCat.disk.{u} n}
    (hz : (t : ℝ) ≤ ‖z.down.val‖) :
    (diskAlexanderIsotopy f hf).toContinuousMap (t, z) = z :=
  ULift.ext <| (diskClosedBallHomeomorph f).alexanderIsotopyClosedBall_apply_of_le_norm
    (diskClosedBallHomeomorph_fix_sphere f hf) t z.down hz

/-- At every time `t : I`, `TauCeti.TopCat.diskAlexanderIsotopy f hf` fixes every boundary point
`TopCat.diskBoundaryInclusion n s`. -/
@[simp]
theorem diskAlexanderIsotopy_diskBoundaryInclusion (t : I) (s : TopCat.diskBoundary.{u} n) :
    (diskAlexanderIsotopy f hf).toContinuousMap (t, TopCat.diskBoundaryInclusion.{u} n s) =
      TopCat.diskBoundaryInclusion.{u} n s :=
  diskAlexanderIsotopy_apply_of_le_norm f hf t
    (t.property.2.trans_eq (norm_diskBoundaryInclusion s).symm)

end BoundaryFixing

/-- Extending the identity homeomorphism of `TopCat.disk n` yields the identity homeomorphism of
`EuclideanSpace ℝ (Fin n)`. -/
@[simp]
theorem diskExtendHomeomorph_refl (n : ℕ) :
    diskExtendHomeomorph (Homeomorph.refl (TopCat.disk.{u} n)) (fun _ ↦ rfl) =
      Homeomorph.refl (EuclideanSpace ℝ (Fin n)) := by
  have hr : ∀ s : TopCat.diskBoundary.{u} n,
      (Homeomorph.refl (TopCat.disk.{u} n)) (TopCat.diskBoundaryInclusion.{u} n s) =
        TopCat.diskBoundaryInclusion.{u} n s := fun _ ↦ rfl
  refine Homeomorph.ext fun x ↦ ?_
  by_cases hx : ‖x‖ ≤ 1
  · rw [diskExtendHomeomorph_apply_of_norm_le (Homeomorph.refl (TopCat.disk.{u} n)) hr hx]
    rfl
  · exact diskExtendHomeomorph_of_one_le (Homeomorph.refl (TopCat.disk.{u} n)) hr (le_of_not_ge hx)

/-- Every self-homeomorphism `f` of `TopCat.disk n` fixing the boundary sphere pointwise is
homotopic to the identity relative to `Set.range (TopCat.diskBoundaryInclusion n)`. -/
theorem homotopicRel_id_of_fix_diskBoundary {n : ℕ} (f : TopCat.disk.{u} n ≃ₜ TopCat.disk.{u} n)
    (hf : ∀ s : TopCat.diskBoundary.{u} n,
      f (TopCat.diskBoundaryInclusion.{u} n s) = TopCat.diskBoundaryInclusion.{u} n s) :
    (ContinuousMap.id (TopCat.disk.{u} n)).HomotopicRel
      f.toContinuousMap
      (range (TopCat.diskBoundaryInclusion.{u} n)) := by
  refine ⟨{
    toFun := (diskAlexanderIsotopy f hf).toContinuousMap
    map_zero_left := (diskAlexanderIsotopy f hf).map_zero_left
    map_one_left := fun z ↦ (AmbientIsotopy.final_apply _ z).symm.trans
      (diskAlexanderIsotopy_final f hf z)
    prop' := fun t z hz ↦ ?_ }⟩
  obtain ⟨s, rfl⟩ := hz
  exact diskAlexanderIsotopy_diskBoundaryInclusion f hf t s

private def unitIntervalSqHomeomorph : I ≃ₜ I where
  toFun t := ⟨(t : ℝ) ^ 2, sq_nonneg _, by nlinarith [t.property.1, t.property.2]⟩
  invFun t := ⟨Real.sqrt (t : ℝ), Real.sqrt_nonneg _, Real.sqrt_le_one.2 t.property.2⟩
  left_inv t := Subtype.ext (Real.sqrt_sq t.property.1)
  right_inv t := Subtype.ext (Real.sq_sqrt t.property.1)
  continuous_toFun := (continuous_subtypeVal.pow 2).subtype_mk _
  continuous_invFun := (Real.continuous_sqrt.comp continuous_subtypeVal).subtype_mk _

/-- Active non-identity witness on the nontrivial 1-disk `TopCat.disk 1`: conjugating the
squaring homeomorphism `t ↦ t ^ 2` of the unit interval across `TauCeti.diskHomeomorphCube 1`
produces a non-identity self-homeomorphism `f` of `TopCat.disk 1` fixing
`TopCat.diskBoundaryInclusion 1` pointwise, which by
`TauCeti.TopCat.homotopicRel_id_of_fix_diskBoundary` is homotopic to the identity relative to
the boundary sphere. -/
theorem diskAlexanderIsotopy_disk_one_witness :
    Nontrivial (TopCat.disk.{u} 1) ∧
      ∃ f : TopCat.disk.{u} 1 ≃ₜ TopCat.disk.{u} 1,
        f ≠ Homeomorph.refl (TopCat.disk.{u} 1) ∧
        (∀ s : TopCat.diskBoundary.{u} 1,
          f (TopCat.diskBoundaryInclusion.{u} 1 s) = TopCat.diskBoundaryInclusion.{u} 1 s) ∧
        (ContinuousMap.id (TopCat.disk.{u} 1)).HomotopicRel
          f.toContinuousMap
          (range (TopCat.diskBoundaryInclusion.{u} 1)) := by
  let hCube : (Fin 1 → I) ≃ₜ (Fin 1 → I) := Homeomorph.piCongrRight fun _ ↦ unitIntervalSqHomeomorph
  let f : TopCat.disk.{u} 1 ≃ₜ TopCat.disk.{u} 1 :=
    (diskHomeomorphCube.{u} 1).trans (hCube.trans (diskHomeomorphCube.{u} 1).symm)
  have hf : ∀ s : TopCat.diskBoundary.{u} 1,
      f (TopCat.diskBoundaryInclusion.{u} 1 s) = TopCat.diskBoundaryInclusion.{u} 1 s := by
    intro s
    obtain ⟨i, hi⟩ :=
      (diskHomeomorphCube_mem_boundary_iff (TopCat.diskBoundaryInclusion.{u} 1 s)).2 ⟨s, rfl⟩
    have hfix : hCube (diskHomeomorphCube.{u} 1 (TopCat.diskBoundaryInclusion.{u} 1 s)) =
        diskHomeomorphCube.{u} 1 (TopCat.diskBoundaryInclusion.{u} 1 s) := by
      funext j
      have hj : j = i := Subsingleton.elim j i
      subst hj
      rcases hi with h0 | h1
      · exact Subtype.ext (by simp [hCube, unitIntervalSqHomeomorph, h0])
      · exact Subtype.ext (by simp [hCube, unitIntervalSqHomeomorph, h1])
    change (diskHomeomorphCube.{u} 1).symm
      (hCube (diskHomeomorphCube.{u} 1 (TopCat.diskBoundaryInclusion.{u} 1 s))) = _
    rw [hfix, Homeomorph.symm_apply_apply]
  have hne : f ≠ Homeomorph.refl (TopCat.disk.{u} 1) := by
    intro heq
    let p : Fin 1 → I := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    have hp := congrArg (fun g : TopCat.disk.{u} 1 ≃ₜ TopCat.disk.{u} 1 ↦
      ((diskHomeomorphCube.{u} 1 (g ((diskHomeomorphCube.{u} 1).symm p)) 0 : I) : ℝ)) heq
    simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, Homeomorph.refl_apply,
      Homeomorph.piCongrRight_apply, f, hCube, unitIntervalSqHomeomorph, p] at hp
    norm_num at hp
  exact ⟨diskNeg_disk_one_witness.1, f, hne, hf, homotopicRel_id_of_fix_diskBoundary f hf⟩

end Alexander

end TauCeti.TopCat

end
