module

public import PaperLib.Topology.SurfaceMappingClass.RegularPolygon
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Analysis.Complex.Fuchsian.FundamentalPolygon
public import TauCeti.Analysis.Complex.Fuchsian.Polygon.EulerCharacteristic
public import TauCeti.Analysis.Complex.Fuchsian.ProperAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Manifold
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Presentation
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.GroupTheory.SurfaceGroup.Basic
public import TauCeti.Topology.Algebra.ConstMulAction

import PaperLib.AlgebraicTopology.Singular.CoveringVolume.LocalTransfer
import PaperLib.AlgebraicTopology.Singular.CoveringVolume.Multiplicity
import PaperLib.AlgebraicTopology.Singular.CoveringVolume.Pullback
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Cover
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.CycleOrder
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Elliptic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.HorodiscChart
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Vertex.Stabilizer
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-!
# Explicit Hyperbolic Realizations of Closed Orientable Surfaces of Genus `g ≥ 2`

For every integer `g ≥ 2`, this file constructs an explicit closed, path-connected, homologically
oriented complex `1`-manifold (real `2`-manifold) `HyperbolicSurface hg` of genus `g` as the
hyperbolic quotient `Γ_g \ ℍ` of the upper half-plane by a cocompact, torsion-free Fuchsian
surface group `Γ_g = hyperbolicSurfaceGroup hg ≤ PSL(2, ℝ)` isomorphic to the closed orientable
surface group `TauCeti.SurfaceGroup.Orientable g 0`.

The construction builds directly on the regular hyperbolic `n`-gon (`regularPolygon`) from
`PaperLib.Topology.SurfaceMappingClass.RegularPolygon`:

1. **Commutator side pairing** (`commutatorPair`, `regularSurfacePolygon`,
   `regularSurfaceSidePairing`): on the regular hyperbolic `4g`-gon (all interior angles
   `π / (2g)`), we pair sides in blocks of four (`4k ↔ 4k + 2`, `4k + 1 ↔ 4k + 3`). There are no
   self-paired sides, all `4g` vertices form a single vertex cycle of angle sum `2π` (so every
   cycle transformation is trivial), and Poincaré's relator quotient is canonically isomorphic to
   `TauCeti.SurfaceGroup.Orientable g 0`.
2. **Cocompact torsion-free Fuchsian surface group** (`hyperbolicSurfaceGroup`): Poincaré's
   polygon theorem (`disjoint_smul_interior_carrier_of_isParabolic`,
   `locallyFinite_smul_carrier_of_isParabolic`, `relatorQuotientTo_bijective`) shows that the
   side-pairing maps generate a discrete, cofinite, freely acting Fuchsian group
   `Γ_g ≃* TauCeti.SurfaceGroup.Orientable g 0` of hyperbolic covolume `4π (g - 1)`.
3. **Closed oriented hyperbolic surface** (`HyperbolicSurface hg`): the orbit space `Γ_g \ ℍ` is a
   compact, Hausdorff, path-connected, second-countable complex `1`-manifold (real `2`-manifold)
   of finite CW type with:
   - a canonical homological orientation pushed down from `ℍ` via orientation preservation of
     Möbius transformations (`nonempty_homologicalOrientation_hyperbolicSurface`);
   - fundamental group `FundamentalGroup (HyperbolicSurface hg) x₀ ≃* Orientable g 0` at every
     basepoint `x₀` (`hyperbolicSurfaceFundamentalGroupMulEquiv`);
   - Euler characteristic `eulerChar (HyperbolicSurface hg) = 2 - 2g`
     (`eulerChar_hyperbolicSurface`);
   - rational homological genus `surfaceGenus (HyperbolicSurface hg) = g`
     (`surfaceGenus_hyperbolicSurface`).

## Main declarations

- `TauCeti.UpperHalfPlane.commutatorPair`, `TauCeti.UpperHalfPlane.regularSurfacePolygon`,
  `TauCeti.UpperHalfPlane.regularSurfaceSidePairing`,
  `TauCeti.UpperHalfPlane.regularSurfaceRelatorQuotientMulEquiv`
- `TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup`,
  `TauCeti.UpperHalfPlane.instDiscreteTopologyHyperbolicSurfaceGroup`,
  `TauCeti.UpperHalfPlane.instIsCancelSMulHyperbolicSurfaceGroup`,
  `TauCeti.UpperHalfPlane.covolume_hyperbolicSurfaceGroup`,
  `TauCeti.UpperHalfPlane.hyperbolicSurfaceGroupMulEquiv`
- `TauCeti.UpperHalfPlane.HyperbolicSurface`,
  `TauCeti.UpperHalfPlane.instCompactSpaceHyperbolicSurface`,
  `TauCeti.UpperHalfPlane.instPathConnectedSpaceHyperbolicSurface`,
  `TauCeti.UpperHalfPlane.instFiniteCWTypeHyperbolicSurface`,
  `TauCeti.UpperHalfPlane.nonempty_homologicalOrientation_hyperbolicSurface`,
  `TauCeti.UpperHalfPlane.hyperbolicSurfaceFundamentalGroupMulEquiv`,
  `TauCeti.UpperHalfPlane.eulerChar_hyperbolicSurface`,
  `TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface`,
  `TauCeti.UpperHalfPlane.exists_closedOrientedHyperbolicSurface`
-/

public section

noncomputable section

open MeasureTheory MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real Manifold ContDiff

namespace TauCeti.UpperHalfPlane

/-! ### 1. Commutator Side Pairing on the Regular `4g`-Gon (`g ≥ 2`) -/

section CommutatorSidePairing

/-- The fixed-point-free involution on `Fin (4 * g)` pairing sides in blocks of four:
`4k ↔ 4k + 2` and `4k + 1 ↔ 4k + 3`. -/
def commutatorPair (g : ℕ) (i : Fin (4 * g)) : Fin (4 * g) :=
  ⟨4 * (i.val / 4) + (i.val % 4 + 2) % 4, by omega⟩

/-- Definitional formula for `commutatorPair`. -/
theorem commutatorPair_def (g : ℕ) (i : Fin (4 * g)) :
    commutatorPair g i = ⟨4 * (i.val / 4) + (i.val % 4 + 2) % 4, by omega⟩ := by
  rfl

/-- `commutatorPair g` is an involution. -/
@[simp]
theorem commutatorPair_commutatorPair (g : ℕ) (i : Fin (4 * g)) :
    commutatorPair g (commutatorPair g i) = i := by
  ext; simp only [commutatorPair]; omega

/-- `commutatorPair g` has no fixed points (no self-paired sides). -/
theorem commutatorPair_ne_self (g : ℕ) (i : Fin (4 * g)) :
    commutatorPair g i ≠ i := by
  intro h; have hval := congrArg Fin.val h; simp only [commutatorPair] at hval; omega

/-- The permutation `Equiv.Perm (Fin (4 * g))` induced by `commutatorPair g`. -/
def commutatorPairPerm (g : ℕ) : Equiv.Perm (Fin (4 * g)) where
  toFun := commutatorPair g
  invFun := commutatorPair g
  left_inv := commutatorPair_commutatorPair g
  right_inv := commutatorPair_commutatorPair g

/-- Evaluation of `commutatorPairPerm g`. -/
@[simp]
theorem commutatorPairPerm_apply (g : ℕ) (i : Fin (4 * g)) :
    commutatorPairPerm g i = commutatorPair g i := by
  rfl

/-- The regular hyperbolic `4g`-gon for `g ≥ 2`, with all interior angles equal to `π / (2g)`. -/
def regularSurfacePolygon {g : ℕ} [NeZero g] (hg : 2 ≤ g) : CompactConvexPolygon (4 * g) :=
  regularPolygon (n := 4 * g) (by omega)

/-- Definitional unfolding of `regularSurfacePolygon`. -/
theorem regularSurfacePolygon_def {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    regularSurfacePolygon hg = regularPolygon (n := 4 * g) (by omega) := by
  rfl

/-- The standard commutator-product side pairing on the regular `4g`-gon (`g ≥ 2`). -/
def regularSurfaceSidePairing {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    (regularSurfacePolygon hg).toConvexPolygon.SidePairing := by
  set P := regularSurfacePolygon hg with hPdef
  let f : Fin (4 * g) → PSL(2, ℝ) := fun i ↦
    geodesicBetween (P.vertex (commutatorPair g i + 1)) (P.vertex (commutatorPair g i)) *
      (geodesicBetween (P.vertex i) (P.vertex (i + 1)))⁻¹
  have hf_v (i : Fin (4 * g)) : f i • P.vertex i = P.vertex (commutatorPair g i + 1) := by
    rw [show f i = geodesicBetween (P.vertex (commutatorPair g i + 1))
        (P.vertex (commutatorPair g i)) *
        (geodesicBetween (P.vertex i) (P.vertex (i + 1)))⁻¹ from rfl,
      mul_smul, inv_geodesicBetween_smul_left,
      ← geodesicLine_zero (geodesicBetween (P.vertex (commutatorPair g i + 1))
        (P.vertex (commutatorPair g i))),
      geodesicLine_geodesicBetween_zero]
  have hf_v1 (i : Fin (4 * g)) : f i • P.vertex (i + 1) = P.vertex (commutatorPair g i) := by
    have hdist : dist (P.vertex i) (P.vertex (i + 1)) =
        dist (P.vertex (commutatorPair g i + 1)) (P.vertex (commutatorPair g i)) := by
      rw [dist_comm (P.vertex (commutatorPair g i + 1)), hPdef, regularSurfacePolygon_def]
      exact (regularPolygon_dist_side _ i).trans (regularPolygon_dist_side _ _).symm
    rw [show f i = geodesicBetween (P.vertex (commutatorPair g i + 1))
        (P.vertex (commutatorPair g i)) *
        (geodesicBetween (P.vertex i) (P.vertex (i + 1)))⁻¹ from rfl,
      mul_smul, inv_geodesicBetween_smul_right, hdist, smul_geodesicLine, mul_one,
      geodesicLine_geodesicBetween_dist]
  exact
    { pair := commutatorPairPerm g
      pair_pair := commutatorPair_commutatorPair g
      map := f
      map_pair := fun i ↦ by
        refine eq_inv_of_mul_eq_one_left ?_
        refine Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self
          (z := P.vertex i) (w := P.vertex (i + 1)) ?_ ?_ (P.vertex_ne_vertex_add_one i).symm
        · rw [mul_smul, hf_v, commutatorPairPerm_apply, hf_v1, commutatorPair_commutatorPair]
        · rw [mul_smul, hf_v1, commutatorPairPerm_apply, hf_v, commutatorPair_commutatorPair]
      map_smul_vertex := fun i ↦ by
        simpa only [CompactConvexPolygon.vertex_toConvexPolygon, Sum.smul_inl,
          commutatorPairPerm_apply] using congrArg Sum.inl (hf_v i)
      map_smul_vertex_add_one := fun i ↦ by
        simpa only [CompactConvexPolygon.vertex_toConvexPolygon, Sum.smul_inl,
          commutatorPairPerm_apply] using congrArg Sum.inl (hf_v1 i) }

/-- The pairing permutation of `regularSurfaceSidePairing hg` is `commutatorPairPerm g`. -/
@[simp]
theorem regularSurfaceSidePairing_pair {g : ℕ} [NeZero g] (hg : 2 ≤ g) (i : Fin (4 * g)) :
    (regularSurfaceSidePairing hg).pair i = commutatorPair g i := by
  rfl

/-- `regularSurfaceSidePairing hg` has no self-paired sides. -/
theorem regularSurfaceSidePairing_pair_ne_self {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (i : Fin (4 * g)) : (regularSurfaceSidePairing hg).pair i ≠ i := by
  rw [regularSurfaceSidePairing_pair]
  exact commutatorPair_ne_self g i

private def commutatorStep (g : ℕ) [NeZero g] (m : ℕ) : Fin (4 * g) :=
  ⟨4 * ((m / 4) % g) + (4 - m % 4) % 4, by
    have : (m / 4) % g < g := Nat.mod_lt _ (NeZero.pos g)
    omega⟩

private theorem regularSurfaceSidePairing_next_iterate_zero {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (m : ℕ) :
    (regularSurfaceSidePairing hg).next^[m] 0 = commutatorStep g m := by
  induction m with
  | zero => ext; simp [commutatorStep]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ConvexPolygon.SidePairing.next_apply,
      regularSurfaceSidePairing_pair]
    ext
    have h1 : (1 : Fin (4 * g)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < 4 * g)]
    simp only [commutatorPair, commutatorStep, Fin.val_add, h1]
    have hqlt : (m / 4) % g < g := Nat.mod_lt _ (NeZero.pos g)
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have hd : (m + 1) / 4 = m / 4 := by omega
      have hr : (m + 1) % 4 = 1 := by omega
      rw [hd, hr, h]
      have hlt : 4 * ((4 * ((m / 4) % g) + 0) / 4) +
          ((4 * ((m / 4) % g) + 0) % 4 + 2) % 4 + 1 < 4 * g := by omega
      rw [show (4 - 0) % 4 = 0 by omega, Nat.mod_eq_of_lt hlt]
      omega
    · have hd : (m + 1) / 4 = m / 4 := by omega
      have hr : (m + 1) % 4 = 2 := by omega
      rw [hd, hr, h]
      have hlt : 4 * ((4 * ((m / 4) % g) + 3) / 4) +
          ((4 * ((m / 4) % g) + 3) % 4 + 2) % 4 + 1 < 4 * g := by omega
      rw [show (4 - 1) % 4 = 3 by omega, Nat.mod_eq_of_lt hlt]
      omega
    · have hd : (m + 1) / 4 = m / 4 := by omega
      have hr : (m + 1) % 4 = 3 := by omega
      rw [hd, hr, h]
      have hlt : 4 * ((4 * ((m / 4) % g) + 2) / 4) +
          ((4 * ((m / 4) % g) + 2) % 4 + 2) % 4 + 1 < 4 * g := by omega
      rw [show (4 - 2) % 4 = 2 by omega, Nat.mod_eq_of_lt hlt]
      omega
    · have hd : (m + 1) / 4 = m / 4 + 1 := by omega
      have hr : (m + 1) % 4 = 0 := by omega
      rw [hd, hr, h]
      have hlhs : 4 * ((4 * ((m / 4) % g) + (4 - 3) % 4) / 4) +
          ((4 * ((m / 4) % g) + (4 - 3) % 4) % 4 + 2) % 4 + 1 =
          4 * ((m / 4) % g + 1) := by omega
      rw [hlhs, show (4 - 0) % 4 = 0 by omega, add_zero, Nat.mul_mod_mul_left, Nat.add_mod,
        Nat.mod_mod, ← Nat.add_mod]

/-- Every vertex of the regular `4g`-gon lies in the single vertex cycle of `0`. -/
theorem regularSurfaceSidePairing_mem_cycle_zero {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (j : Fin (4 * g)) : j ∈ (regularSurfaceSidePairing hg).cycle 0 := by
  rw [ConvexPolygon.SidePairing.mem_cycle_iff]
  refine ⟨4 * (j.val / 4) + (4 - j.val % 4) % 4, ?_⟩
  rw [regularSurfaceSidePairing_next_iterate_zero hg]
  ext
  simp only [commutatorStep]
  have hdiv : (4 * (j.val / 4) + (4 - j.val % 4) % 4) / 4 = j.val / 4 := by omega
  rw [hdiv, Nat.mod_eq_of_lt (show j.val / 4 < g by omega)]
  omega

/-- Every vertex cycle of `regularSurfaceSidePairing hg` equals `Finset.univ`. -/
theorem regularSurfaceSidePairing_cycle_eq_univ {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (j : Fin (4 * g)) : (regularSurfaceSidePairing hg).cycle j = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true]
  exact (regularSurfaceSidePairing hg).mem_cycle_trans
    ((regularSurfaceSidePairing hg).mem_cycle_comm.1
      (regularSurfaceSidePairing_mem_cycle_zero hg j))
    (regularSurfaceSidePairing_mem_cycle_zero hg i)

/-- Every vertex cycle of `regularSurfaceSidePairing hg` has length `4 * g`. -/
theorem regularSurfaceSidePairing_cycleLength {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (j : Fin (4 * g)) : (regularSurfaceSidePairing hg).cycleLength j = 4 * g := by
  rw [← (regularSurfaceSidePairing hg).card_cycle j,
    regularSurfaceSidePairing_cycle_eq_univ hg j, Finset.card_univ, Fintype.card_fin]

/-- Every vertex cycle of `regularSurfaceSidePairing hg` has angle sum `2π`. -/
theorem regularSurfaceSidePairing_cycleAngleSum {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (j : Fin (4 * g)) : (regularSurfaceSidePairing hg).cycleAngleSum j = 2 * π := by
  rw [ConvexPolygon.SidePairing.cycleAngleSum_def, regularSurfaceSidePairing_cycle_eq_univ hg j]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (4 * g))),
      (regularSurfacePolygon hg).toConvexPolygon.interiorAngle i = 2 * π / (4 * g : ℕ) :=
    fun i _ ↦ by
      rw [CompactConvexPolygon.interiorAngle_toConvexPolygon, regularSurfacePolygon_def]
      exact regularPolygon_interiorAngle _ i
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_div_cancel₀ (2 * π) (by positivity)

/-- Every vertex cycle transformation of `regularSurfaceSidePairing hg` has order `1`. -/
theorem regularSurfaceSidePairing_orderOf_cycleMap {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (j : Fin (4 * g)) : orderOf ((regularSurfaceSidePairing hg).cycleMap j) = 1 :=
  (regularSurfaceSidePairing hg).orderOf_cycleMap_of_cycleAngleSum
    (j := j) (z := (regularSurfacePolygon hg).vertex j)
    (CompactConvexPolygon.vertex_toConvexPolygon _ j) (t := 1) (by
      rw [regularSurfaceSidePairing_cycleAngleSum hg j, Nat.cast_one, div_one])

/-- Every vertex cycle transformation of `regularSurfaceSidePairing hg` is the identity. -/
theorem regularSurfaceSidePairing_cycleMap_eq_one {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (j : Fin (4 * g)) : (regularSurfaceSidePairing hg).cycleMap j = 1 :=
  orderOf_eq_one_iff.1 (regularSurfaceSidePairing_orderOf_cycleMap hg j)

private theorem regularSurfaceSidePairing_next_block {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    {k : ℕ} (hk : k < g) :
    (regularSurfaceSidePairing hg).next^[4 * k] 0 = ⟨4 * k, by omega⟩ ∧
    (regularSurfaceSidePairing hg).next^[4 * k + 1] 0 = ⟨4 * k + 3, by omega⟩ ∧
    (regularSurfaceSidePairing hg).next^[4 * k + 2] 0 = ⟨4 * k + 2, by omega⟩ ∧
    (regularSurfaceSidePairing hg).next^[4 * k + 3] 0 = ⟨4 * k + 1, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [regularSurfaceSidePairing_next_iterate_zero hg]; ext; simp only [commutatorStep]
    rw [show 4 * k / 4 = k by omega, Nat.mod_eq_of_lt hk]; omega
  · rw [regularSurfaceSidePairing_next_iterate_zero hg]; ext; simp only [commutatorStep]
    rw [show (4 * k + 1) / 4 = k by omega, Nat.mod_eq_of_lt hk]; omega
  · rw [regularSurfaceSidePairing_next_iterate_zero hg]; ext; simp only [commutatorStep]
    rw [show (4 * k + 2) / 4 = k by omega, Nat.mod_eq_of_lt hk]; omega
  · rw [regularSurfaceSidePairing_next_iterate_zero hg]; ext; simp only [commutatorStep]
    rw [show (4 * k + 3) / 4 = k by omega, Nat.mod_eq_of_lt hk]; omega

private theorem regularSurfaceSidePairing_partialCycleWord_four_mul {g : ℕ} [NeZero g]
    (hg : 2 ≤ g) (k : ℕ) (hk : k ≤ g) :
    (regularSurfaceSidePairing hg).partialCycleWord 0 (4 * k) =
      (List.ofFn fun i : Fin k ↦
        FreeGroup.of ⟨4 * (k - (i.val + 1)) + 1, by omega⟩ *
        FreeGroup.of ⟨4 * (k - (i.val + 1)) + 2, by omega⟩ *
        FreeGroup.of ⟨4 * (k - (i.val + 1)) + 3, by omega⟩ *
        FreeGroup.of ⟨4 * (k - (i.val + 1)), by omega⟩).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := regularSurfaceSidePairing_next_block hg (k := k) (by omega)
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega,
      ConvexPolygon.SidePairing.partialCycleWord_succ,
      ConvexPolygon.SidePairing.partialCycleWord_succ,
      ConvexPolygon.SidePairing.partialCycleWord_succ,
      ConvexPolygon.SidePairing.partialCycleWord_succ,
      ih (by omega), List.ofFn_succ, List.prod_cons]
    have h4k3 : 4 * k + 1 + 1 + 1 = 4 * k + 3 := by omega
    have h4k2 : 4 * k + 1 + 1 = 4 * k + 2 := by omega
    rw [h4k3, h4k2, h3, h2, h1, h0]
    simp only [Fin.val_zero, zero_add, Fin.val_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
      mul_assoc]

private theorem regularSurfaceSidePairing_cycleWord_zero {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    (regularSurfaceSidePairing hg).cycleWord 0 =
      (List.ofFn fun i : Fin g ↦
        FreeGroup.of ⟨4 * (Fin.rev i).val + 1, by omega⟩ *
        FreeGroup.of ⟨4 * (Fin.rev i).val + 2, by omega⟩ *
        FreeGroup.of ⟨4 * (Fin.rev i).val + 3, by omega⟩ *
        FreeGroup.of ⟨4 * (Fin.rev i).val, by omega⟩).prod := by
  rw [ConvexPolygon.SidePairing.cycleWord_def, regularSurfaceSidePairing_cycleLength hg 0,
    regularSurfaceSidePairing_partialCycleWord_four_mul hg g le_rfl]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
  have hrev : (Fin.rev i).val = g - (i.val + 1) := Fin.val_rev i
  simp only [hrev]

/-- **Presentation isomorphism**: Poincaré's relator quotient of `regularSurfaceSidePairing hg` is
canonically isomorphic to the closed orientable surface group
`TauCeti.SurfaceGroup.Orientable g 0`. -/
def regularSurfaceRelatorQuotientMulEquiv {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    (regularSurfaceSidePairing hg).RelatorQuotient ≃* TauCeti.SurfaceGroup.Orientable g 0 := by
  set σ := regularSurfaceSidePairing hg
  let toGen : Fin (4 * g) → TauCeti.SurfaceGroup.Orientable g 0 := fun j ↦
    let i : Fin g := Fin.rev ⟨j.val / 4, by omega⟩
    match j.val % 4 with
    | 0 => TauCeti.SurfaceGroup.Orientable.b g 0 i
    | 1 => (TauCeti.SurfaceGroup.Orientable.a g 0 i)⁻¹
    | 2 => (TauCeti.SurfaceGroup.Orientable.b g 0 i)⁻¹
    | _ => TauCeti.SurfaceGroup.Orientable.a g 0 i
  have htoGen_0 (i : Fin g) :
      toGen ⟨4 * (Fin.rev i).val, by omega⟩ = TauCeti.SurfaceGroup.Orientable.b g 0 i := by
    have hq : (⟨(4 * (Fin.rev i).val) / 4, by omega⟩ : Fin g) = Fin.rev i := by ext; dsimp; omega
    have hm : (4 * (Fin.rev i).val) % 4 = 0 := by omega
    simp only [toGen, hq, hm, Fin.rev_rev]
  have htoGen_1 (i : Fin g) :
      toGen ⟨4 * (Fin.rev i).val + 1, by omega⟩ = (TauCeti.SurfaceGroup.Orientable.a g 0 i)⁻¹ := by
    have hq : (⟨(4 * (Fin.rev i).val + 1) / 4, by omega⟩ : Fin g) = Fin.rev i := by
      ext; dsimp; omega
    have hm : (4 * (Fin.rev i).val + 1) % 4 = 1 := by omega
    simp only [toGen, hq, hm, Fin.rev_rev]
  have htoGen_2 (i : Fin g) :
      toGen ⟨4 * (Fin.rev i).val + 2, by omega⟩ = (TauCeti.SurfaceGroup.Orientable.b g 0 i)⁻¹ := by
    have hq : (⟨(4 * (Fin.rev i).val + 2) / 4, by omega⟩ : Fin g) = Fin.rev i := by
      ext; dsimp; omega
    have hm : (4 * (Fin.rev i).val + 2) % 4 = 2 := by omega
    simp only [toGen, hq, hm, Fin.rev_rev]
  have htoGen_3 (i : Fin g) :
      toGen ⟨4 * (Fin.rev i).val + 3, by omega⟩ = TauCeti.SurfaceGroup.Orientable.a g 0 i := by
    have hq : (⟨(4 * (Fin.rev i).val + 3) / 4, by omega⟩ : Fin g) = Fin.rev i := by
      ext; dsimp; omega
    have hm : (4 * (Fin.rev i).val + 3) % 4 = 3 := by omega
    simp only [toGen, hq, hm, Fin.rev_rev]
  have hto_rel : ∀ w ∈ σ.relators, FreeGroup.lift toGen w = 1 := by
    intro w hw
    rw [ConvexPolygon.SidePairing.mem_relators_iff] at hw
    rcases hw with ⟨j, rfl⟩ | ⟨j, _, _, rfl⟩
    · rw [ConvexPolygon.SidePairing.sideRelator_def, map_mul, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, regularSurfaceSidePairing_pair, commutatorPair_def]
      simp only [toGen]
      have hq : (4 * (j.val / 4) + (j.val % 4 + 2) % 4) / 4 = j.val / 4 := by omega
      have hrem : (4 * (j.val / 4) + (j.val % 4 + 2) % 4) % 4 = (j.val % 4 + 2) % 4 := by omega
      simp only [hq, hrem]
      have hmod : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
      rcases hmod with h | h | h | h <;> simp [h]
    · rw [regularSurfaceSidePairing_orderOf_cycleMap hg j, pow_one]
      obtain ⟨c, hc⟩ :=
        σ.isConj_cycleWord_of_mem_cycle (regularSurfaceSidePairing_mem_cycle_zero hg j)
      have hzero : FreeGroup.lift toGen (σ.cycleWord 0) = 1 := by
        rw [regularSurfaceSidePairing_cycleWord_zero hg, map_list_prod, List.map_ofFn]
        have hcomp : (FreeGroup.lift toGen ∘ fun i : Fin g ↦
            FreeGroup.of ⟨4 * (Fin.rev i).val + 1, by omega⟩ *
            FreeGroup.of ⟨4 * (Fin.rev i).val + 2, by omega⟩ *
            FreeGroup.of ⟨4 * (Fin.rev i).val + 3, by omega⟩ *
            FreeGroup.of ⟨4 * (Fin.rev i).val, by omega⟩) =
            (fun i : Fin g ↦
              (TauCeti.SurfaceGroup.Orientable.a g 0 i)⁻¹ *
              (TauCeti.SurfaceGroup.Orientable.b g 0 i)⁻¹ *
              TauCeti.SurfaceGroup.Orientable.a g 0 i *
              TauCeti.SurfaceGroup.Orientable.b g 0 i) := by
          funext i
          simp only [Function.comp_apply, map_mul, FreeGroup.lift_apply_of,
            htoGen_0 i, htoGen_1 i, htoGen_2 i, htoGen_3 i]
        rw [hcomp]
        have hrel := TauCeti.SurfaceGroup.Orientable.orientableWord_a_b_peripheral g 0
        rw [TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one] at hrel
        exact hrel
      have hconj := congrArg (FreeGroup.lift toGen) hc.eq
      rw [map_mul, map_mul, hzero, mul_one] at hconj
      exact mul_right_cancel (hconj.symm.trans (one_mul _).symm)
  let φ : σ.RelatorQuotient →* TauCeti.SurfaceGroup.Orientable g 0 :=
    PresentedGroup.toGroup hto_rel
  let x : Fin (4 * g) → σ.RelatorQuotient := PresentedGroup.of
  have hx_inv (j : Fin (4 * g)) : x (commutatorPair g j) = (x j)⁻¹ := by
    have h := σ.relatorQuotient_sideRelator j
    rw [ConvexPolygon.SidePairing.sideRelator_def, map_mul, regularSurfaceSidePairing_pair] at h
    exact eq_inv_of_mul_eq_one_left h
  let α : Fin g → σ.RelatorQuotient := fun i ↦ x ⟨4 * (Fin.rev i).val + 3, by omega⟩
  let β : Fin g → σ.RelatorQuotient := fun i ↦ x ⟨4 * (Fin.rev i).val, by omega⟩
  have hword : TauCeti.SurfaceGroup.orientableWord α β Fin.elim0 = 1 := by
    rw [TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
    have hcyc1 : PresentedGroup.mk σ.relators (σ.cycleWord 0) = 1 := by
      have h := σ.relatorQuotient_cycleWord_pow (j := 0)
        (z := (regularSurfacePolygon hg).vertex 0)
        (CompactConvexPolygon.vertex_toConvexPolygon _ 0)
      rwa [regularSurfaceSidePairing_orderOf_cycleMap hg 0, pow_one] at h
    rw [regularSurfaceSidePairing_cycleWord_zero hg, map_list_prod, List.map_ofFn] at hcyc1
    have hterm : (fun i : Fin g ↦ (α i)⁻¹ * (β i)⁻¹ * α i * β i) =
        (PresentedGroup.mk σ.relators ∘ fun i : Fin g ↦
          FreeGroup.of ⟨4 * (Fin.rev i).val + 1, by omega⟩ *
          FreeGroup.of ⟨4 * (Fin.rev i).val + 2, by omega⟩ *
          FreeGroup.of ⟨4 * (Fin.rev i).val + 3, by omega⟩ *
          FreeGroup.of ⟨4 * (Fin.rev i).val, by omega⟩) := by
      funext i
      have ha1 : (α i)⁻¹ = x ⟨4 * (Fin.rev i).val + 1, by omega⟩ := by
        rw [← hx_inv ⟨4 * (Fin.rev i).val + 3, by omega⟩]
        congr 1; ext; simp only [commutatorPair]; omega
      have hb2 : (β i)⁻¹ = x ⟨4 * (Fin.rev i).val + 2, by omega⟩ := by
        rw [← hx_inv ⟨4 * (Fin.rev i).val, by omega⟩]
        congr 1; ext; simp only [commutatorPair]; omega
      rw [ha1, hb2]
      simp only [Function.comp_apply, map_mul, α, β, x, PresentedGroup.of]
    rw [hterm]
    exact hcyc1
  let ψ : TauCeti.SurfaceGroup.Orientable g 0 →* σ.RelatorQuotient :=
    TauCeti.SurfaceGroup.Orientable.lift α β Fin.elim0 hword
  have hleft : ψ.comp φ = MonoidHom.id _ := by
    refine PresentedGroup.ext fun j ↦ ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ, PresentedGroup.toGroup.of]
    have hmod : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · simp only [toGen, h, ψ, TauCeti.SurfaceGroup.Orientable.lift_b, β, Fin.rev_rev]
      congr 1; ext; dsimp; omega
    · simp only [toGen, h, map_inv, ψ, TauCeti.SurfaceGroup.Orientable.lift_a, α, Fin.rev_rev]
      rw [← hx_inv ⟨4 * (j.val / 4) + 3, by omega⟩]
      congr 1; ext; simp only [commutatorPair]; omega
    · simp only [toGen, h, map_inv, ψ, TauCeti.SurfaceGroup.Orientable.lift_b, β, Fin.rev_rev]
      rw [← hx_inv ⟨4 * (j.val / 4), by omega⟩]
      congr 1; ext; simp only [commutatorPair]; omega
    · simp only [toGen, h, ψ, TauCeti.SurfaceGroup.Orientable.lift_a, α, Fin.rev_rev]
      congr 1; ext; dsimp; omega
  have hright : φ.comp ψ = MonoidHom.id _ := by
    refine TauCeti.SurfaceGroup.Orientable.hom_ext
      (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ Fin.elim0 j)
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ψ,
        TauCeti.SurfaceGroup.Orientable.lift_a, α, x, φ, PresentedGroup.toGroup.of, htoGen_3 i]
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ψ,
        TauCeti.SurfaceGroup.Orientable.lift_b, β, x, φ, PresentedGroup.toGroup.of, htoGen_0 i]
  exact
    { toFun := φ
      invFun := ψ
      left_inv := fun z ↦ DFunLike.congr_fun hleft z
      right_inv := fun z ↦ DFunLike.congr_fun hright z
      map_mul' := φ.map_mul }

end CommutatorSidePairing

/-! ### 2. The Cocompact Torsion-Free Fuchsian Surface Group `Γ_g ≤ PSL(2, ℝ)` -/

section FuchsianSurfaceGroup

/-- The cocompact torsion-free Fuchsian surface group `Γ_g ≤ PSL(2, ℝ)` (`g ≥ 2`) generated by
the commutator side-pairing transformations of the regular hyperbolic `4g`-gon. -/
def hyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g) : Subgroup PSL(2, ℝ) :=
  have : NeZero g := ⟨by omega⟩
  Subgroup.closure (Set.range (regularSurfaceSidePairing hg).map)

/-- Definitional unfolding of `hyperbolicSurfaceGroup`. -/
theorem hyperbolicSurfaceGroup_def {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    hyperbolicSurfaceGroup hg =
      Subgroup.closure (Set.range (regularSurfaceSidePairing hg).map) := by
  rfl

/-- Every side-pairing map of `regularSurfaceSidePairing hg` lies in `hyperbolicSurfaceGroup hg`. -/
theorem regularSurfaceSidePairing_map_mem {g : ℕ} [NeZero g] (hg : 2 ≤ g) (i : Fin (4 * g)) :
    (regularSurfaceSidePairing hg).map i ∈ hyperbolicSurfaceGroup hg :=
  Subgroup.subset_closure (Set.mem_range_self i)

private theorem regularSurfaceSidePairing_angleCondition {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (j : Fin (4 * g)) (z : ℍ) (_ : (regularSurfacePolygon hg).toConvexPolygon.vertex j = .inl z) :
    (orderOf ((regularSurfaceSidePairing hg).cycleMap j) : ℝ) *
      (regularSurfaceSidePairing hg).cycleAngleSum j = 2 * π := by
  rw [regularSurfaceSidePairing_orderOf_cycleMap hg j,
    regularSurfaceSidePairing_cycleAngleSum hg j, Nat.cast_one, one_mul]

private theorem regularSurfaceSidePairing_noIdeal {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (j : Fin (4 * g)) (ξ : OnePoint ℝ)
    (h : (regularSurfacePolygon hg).toConvexPolygon.vertex j = .inr ξ) :
    Matrix.ProjectiveSpecialLinearGroup.IsParabolic
      ((regularSurfaceSidePairing hg).cycleMap j) := by
  simp at h

/-- Distinct translates of the interior of `regularSurfacePolygon hg` by `hyperbolicSurfaceGroup hg`
are pairwise disjoint (Poincaré's polygon theorem). -/
theorem disjoint_smul_interior_regularSurfacePolygon {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (γ : hyperbolicSurfaceGroup hg) (hγ : γ ≠ 1) :
    Disjoint ((γ : PSL(2, ℝ)) • interior (regularSurfacePolygon hg).toConvexPolygon.carrier)
      (interior (regularSurfacePolygon hg).toConvexPolygon.carrier) :=
  (regularSurfaceSidePairing hg).disjoint_smul_interior_carrier_of_isParabolic
    (regularSurfaceSidePairing_angleCondition hg) (regularSurfaceSidePairing_noIdeal hg) γ hγ

/-- The translates of `regularSurfacePolygon hg` by `hyperbolicSurfaceGroup hg` form a locally
finite family (Poincaré's polygon theorem). -/
theorem locallyFinite_smul_regularSurfacePolygon {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    LocallyFinite fun γ : hyperbolicSurfaceGroup hg ↦
      (γ : PSL(2, ℝ)) • (regularSurfacePolygon hg).toConvexPolygon.carrier :=
  (regularSurfaceSidePairing hg).locallyFinite_smul_carrier_of_isParabolic
    (regularSurfaceSidePairing_angleCondition hg) (regularSurfaceSidePairing_noIdeal hg)

/-- The translates of `regularSurfacePolygon hg` by `hyperbolicSurfaceGroup hg` cover `ℍ`. -/
theorem iUnion_smul_regularSurfacePolygon_eq_univ {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    ⋃ γ : hyperbolicSurfaceGroup hg,
      (γ : PSL(2, ℝ)) • (regularSurfacePolygon hg).toConvexPolygon.carrier = univ :=
  (regularSurfaceSidePairing hg).iUnion_smul_carrier_eq_univ
    (regularSurfaceSidePairing_map_mem hg) (locallyFinite_smul_regularSurfacePolygon hg)

/-- `hyperbolicSurfaceGroup hg` is a discrete subgroup of `PSL(2, ℝ)`. -/
instance instDiscreteTopologyHyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g) :
    DiscreteTopology (hyperbolicSurfaceGroup hg) := by
  have : NeZero g := ⟨by omega⟩
  exact TauCeti.discreteTopology_of_locallyFinite_smul (fun _ ↦ by fun_prop)
    ((regularSurfacePolygon hg).toConvexPolygon.nonempty_interior_carrier.mono interior_subset)
    (locallyFinite_smul_regularSurfacePolygon hg)

/-- `hyperbolicSurfaceGroup hg` acts freely on the upper half-plane `ℍ`. -/
instance instIsCancelSMulHyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g) :
    IsCancelSMul (hyperbolicSurfaceGroup hg) ℍ := by
  have : NeZero g := ⟨by omega⟩
  refine ⟨fun {γ₁ γ₂ z} h ↦ ?_⟩
  have hstab : γ₂⁻¹ * γ₁ ∈ stabilizer (hyperbolicSurfaceGroup hg) z := by
    rw [mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
  have hbot : stabilizer (hyperbolicSurfaceGroup hg) z = ⊥ := by
    by_contra hne
    obtain ⟨w, hworb, ⟨i, hi⟩ | ⟨i, -, -, -, hpair, -, -⟩⟩ :=
      (regularSurfaceSidePairing hg).exists_vertex_or_self_paired_side_of_stabilizer_ne_bot
        (regularSurfaceSidePairing_map_mem hg)
        (iUnion_smul_regularSurfacePolygon_eq_univ hg)
        (disjoint_smul_interior_regularSurfacePolygon hg) hne
    · have hwbot : stabilizer (hyperbolicSurfaceGroup hg) w = ⊥ :=
        ((regularSurfaceSidePairing hg).stabilizer_eq_bot_iff_cycleMap_eq_one hi
          (regularSurfaceSidePairing_map_mem hg)
          (disjoint_smul_interior_regularSurfacePolygon hg)).2
          (regularSurfaceSidePairing_cycleMap_eq_one hg i)
      obtain ⟨δ, hδ⟩ := MulAction.mem_orbit_iff.1 hworb
      apply hne
      rw [← hδ, stabilizer_smul_eq_stabilizer_map_conj] at hwbot
      have hmap := congrArg (Subgroup.map (MulAut.conj δ⁻¹).toMonoidHom) hwbot
      have hcomp :
          (MulAut.conj δ⁻¹).toMonoidHom.comp (MulAut.conj δ).toMonoidHom = MonoidHom.id _ := by
        ext x; simp [mul_assoc]
      rw [Subgroup.map_map, hcomp, Subgroup.map_id, Subgroup.map_bot] at hmap
      exact hmap
    · exact regularSurfaceSidePairing_pair_ne_self hg i hpair
  rw [hbot, Subgroup.mem_bot] at hstab
  exact (inv_mul_eq_one.1 hstab).symm

/-- `hyperbolicSurfaceGroup hg` is a cofinite Fuchsian group. -/
theorem hyperbolicSurfaceGroup_isCofinite {g : ℕ} (hg : 2 ≤ g) :
    (hyperbolicSurfaceGroup hg).IsCofinite := by
  have : NeZero g := ⟨by omega⟩
  exact (regularSurfaceSidePairing hg).isCofinite
    (regularSurfaceSidePairing_map_mem hg)
    (locallyFinite_smul_regularSurfacePolygon hg)
    (disjoint_smul_interior_regularSurfacePolygon hg)

/-- **Gauss–Bonnet covolume**: the hyperbolic area of `Γ_g \ ℍ` is `4π (g - 1)`. -/
theorem covolume_hyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g) :
    covolume (hyperbolicSurfaceGroup hg) ℍ = ENNReal.ofReal (4 * π * ((g : ℝ) - 1)) := by
  have : NeZero g := ⟨by omega⟩
  rw [(regularSurfaceSidePairing hg).covolume_eq
    (regularSurfaceSidePairing_map_mem hg)
    (locallyFinite_smul_regularSurfacePolygon hg)
    (disjoint_smul_interior_regularSurfacePolygon hg)]
  have hsum : ∑ i : Fin (4 * g), (regularSurfacePolygon hg).toConvexPolygon.interiorAngle i =
      2 * π := by
    have hterm : ∀ i : Fin (4 * g),
        (regularSurfacePolygon hg).toConvexPolygon.interiorAngle i = 2 * π / (4 * g : ℕ) :=
      fun i ↦ by
        rw [CompactConvexPolygon.interiorAngle_toConvexPolygon, regularSurfacePolygon_def]
        exact regularPolygon_interiorAngle _ i
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ (2 * π) (by positivity)]
  rw [hsum]
  congr 1
  push_cast
  ring

/-- **Poincaré group isomorphism**: `hyperbolicSurfaceGroup hg` is isomorphic to the closed
orientable surface group `TauCeti.SurfaceGroup.Orientable g 0`. -/
def hyperbolicSurfaceGroupMulEquiv {g : ℕ} (hg : 2 ≤ g) :
    hyperbolicSurfaceGroup hg ≃* TauCeti.SurfaceGroup.Orientable g 0 := by
  have : NeZero g := ⟨by omega⟩
  exact (MulEquiv.ofBijective _ ((regularSurfaceSidePairing hg).relatorQuotientTo_bijective
    (regularSurfaceSidePairing_map_mem hg)
    (locallyFinite_smul_regularSurfacePolygon hg)
    (disjoint_smul_interior_regularSurfacePolygon hg))).symm.trans
    (regularSurfaceRelatorQuotientMulEquiv hg)

end FuchsianSurfaceGroup

/-! ### 3. The Closed Oriented Hyperbolic Surface `Σ_g = Γ_g \ ℍ` -/

section HyperbolicSurfaceSection

/-- **The closed oriented hyperbolic surface of genus `g ≥ 2`**, realized as the orbit space
`Γ_g \ ℍ` of the upper half-plane modulo the cocompact torsion-free Fuchsian surface group
`hyperbolicSurfaceGroup hg`. -/
abbrev HyperbolicSurface {g : ℕ} (hg : 2 ≤ g) : Type :=
  MulAction.orbitRel.Quotient (hyperbolicSurfaceGroup hg) ℍ

/-- Explicit homeomorphism `ℍ ≃ₜ ℂ` sending `x + i y ↦ x + i log y`. -/
private def upperHalfPlaneHomeomorphComplex : ℍ ≃ₜ ℂ where
  toFun z := ⟨z.re, Real.log z.im⟩
  invFun w := UpperHalfPlane.mk ⟨w.re, Real.exp w.im⟩ (Real.exp_pos w.im)
  left_inv z := UpperHalfPlane.ext (Complex.ext rfl (Real.exp_log z.im_pos))
  right_inv w := Complex.ext rfl (Real.log_exp w.im)
  continuous_toFun := by
    have hre : Continuous fun z : ℍ ↦ z.re :=
      Complex.continuous_re.comp UpperHalfPlane.continuous_coe
    have him : Continuous fun z : ℍ ↦ Real.log z.im :=
      continuous_iff_continuousAt.2 fun z ↦
        (Real.continuousAt_log z.im_pos.ne').comp
          (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).continuousAt
    exact Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)
  continuous_invFun := by
    have h : Continuous fun w : ℂ ↦ (⟨w.re, Real.exp w.im⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (Complex.continuous_re.prodMk (Real.continuous_exp.comp Complex.continuous_im))
    exact UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.2 h

private theorem simplyConnectedSpace_upperHalfPlane : SimplyConnectedSpace ℍ :=
  upperHalfPlaneHomeomorphComplex.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance

private theorem pathConnectedSpace_upperHalfPlane : PathConnectedSpace ℍ :=
  upperHalfPlaneHomeomorphComplex.symm.surjective.pathConnectedSpace
    upperHalfPlaneHomeomorphComplex.symm.continuous

/-- `HyperbolicSurface hg` is compact, being the continuous image of the compact fundamental
`4g`-gon `regularSurfacePolygon hg`. -/
instance instCompactSpaceHyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    CompactSpace (HyperbolicSurface hg) := by
  have : NeZero g := ⟨by omega⟩
  refine ⟨?_⟩
  have himg : Quotient.mk (MulAction.orbitRel (hyperbolicSurfaceGroup hg) ℍ) ''
      (regularSurfacePolygon hg).toConvexPolygon.carrier = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 ((iUnion_smul_regularSurfacePolygon_eq_univ hg) ▸ mem_univ z)
    obtain ⟨w, hw, hwz⟩ := mem_smul_set.1 hγ
    refine ⟨w, hw, Quotient.sound ?_⟩
    exact ⟨γ⁻¹, by
      change γ⁻¹ • z = w
      rw [Subgroup.smul_def, ← hwz, ← mul_smul, Subgroup.coe_inv, inv_mul_cancel, one_smul]⟩
  rw [← himg, CompactConvexPolygon.carrier_toConvexPolygon]
  exact ((regularSurfacePolygon hg).isCompact_carrier).image continuous_quotient_mk'

/-- `HyperbolicSurface hg` is path-connected. -/
instance instPathConnectedSpaceHyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    PathConnectedSpace (HyperbolicSurface hg) := by
  have := pathConnectedSpace_upperHalfPlane
  exact Quotient.mk_surjective.pathConnectedSpace continuous_quotient_mk'

/-- `HyperbolicSurface hg` is second-countable. -/
instance instSecondCountableTopologyHyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    SecondCountableTopology (HyperbolicSurface hg) :=
  ContinuousConstSMul.secondCountableTopology

/-- `HyperbolicSurface hg` has finite CW type. -/
instance instFiniteCWTypeHyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    TauCeti.FiniteCWType (HyperbolicSurface hg) := by
  have : NeZero g := ⟨by omega⟩
  exact (regularSurfaceSidePairing hg).finiteCWType_orbitRel_quotient
    (regularSurfaceSidePairing_map_mem hg)
    (locallyFinite_smul_regularSurfacePolygon hg)
    (disjoint_smul_interior_regularSurfacePolygon hg)

/-- The determinant of the `ℝ`-linear map `w ↦ w * c` on `ℂ` is `Complex.normSq c`. -/
private theorem det_toSpanSingleton_restrictScalars (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = Complex.normSq c := by
  let L : ℂ →ₗ[ℝ] ℂ := ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap
  change LinearMap.det L = Complex.normSq c
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [L, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.normSq_apply]

/-- Every Möbius transformation `q ∈ PSL(2, ℝ)` preserves the homological orientation of `ℍ`
pulled back from `ℂ`. -/
private theorem comap_smul_homologicalOrientation_upperHalfPlane
    (oℂ : TauCeti.HomologicalOrientation ℂ ℂ 2) (q : PSL(2, ℝ)) :
    (oℂ.comap UpperHalfPlane.isOpenEmbedding_coe).comap (Homeomorph.smul q).isOpenEmbedding =
      oℂ.comap UpperHalfPlane.isOpenEmbedding_coe := by
  have : ConnectedSpace ℍ := pathConnectedSpace_upperHalfPlane.connectedSpace
  set oℍ : TauCeti.HomologicalOrientation ℍ ℂ 2 := oℂ.comap UpperHalfPlane.isOpenEmbedding_coe
  rcases oℍ.eq_or_eq_neg Complex.finrank_real_complex
      (oℍ.comap (Homeomorph.smul q).isOpenEmbedding) with h | h
  · exact h
  · exfalso
    -- Compare the action on local homology at `I` through the open inclusion `ℍ ↪ ℂ`.
    let U : Set ℂ := UpperHalfPlane.ofComplex.source
    have hUo : IsOpen U := UpperHalfPlane.ofComplex.open_source
    have hU_eq : U = Set.range ((↑) : ℍ → ℂ) := by
      simp [U, UpperHalfPlane.ofComplex,
        IsOpenEmbedding.toOpenPartialHomeomorph_target]
    have hIU : (UpperHalfPlane.I : ℂ) ∈ U := hU_eq ▸ ⟨UpperHalfPlane.I, rfl⟩
    let f : ℂ → ℂ := fun w ↦ ((q • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
    let c : ℂ := Matrix.ProjectiveSpecialLinearGroup.smulDeriv q UpperHalfPlane.I
    let f' : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ
    have hf : HasFDerivAt f f' (UpperHalfPlane.I : ℂ) :=
      (Matrix.ProjectiveSpecialLinearGroup.hasStrictDerivAt_coe_smul q
        UpperHalfPlane.I).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hdet_pos : 0 < f'.det := by
      rw [det_toSpanSingleton_restrictScalars]
      exact Complex.normSq_pos.2 (Matrix.ProjectiveSpecialLinearGroup.smulDeriv_ne_zero q _)
    have hfU : ContinuousOn f U :=
      UpperHalfPlane.continuous_coe.comp_continuousOn
        ((continuous_const_smul q).comp_continuousOn UpperHalfPlane.ofComplex.continuousOn)
    have hcoe_ofComplex {w : ℂ} (hw : w ∈ U) : ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w := by
      obtain ⟨z, rfl⟩ := hU_eq ▸ hw
      exact congrArg ((↑) : ℍ → ℂ) (UpperHalfPlane.ofComplex_apply z)
    have hfx : ∀ w ∈ U, f w = f (UpperHalfPlane.I : ℂ) → w = (UpperHalfPlane.I : ℂ) := by
      intro w hw hfw
      have hqeq : q • UpperHalfPlane.ofComplex w = q • UpperHalfPlane.I := by
        apply UpperHalfPlane.isOpenEmbedding_coe.injective
        simpa only [f, UpperHalfPlane.ofComplex_apply UpperHalfPlane.I] using hfw
      have hofw : UpperHalfPlane.ofComplex w = UpperHalfPlane.I := MulAction.injective q hqeq
      rw [← hcoe_ofComplex hw, hofw]
    -- On `H₂(U, U \ {I}; ℤ)`, `U.domRestrict f` equals `(+1) • (translation by f I - I)`.
    have hjac := TauCeti.localHomologyMap_domRestrict_eq_sign_det_smul_of_hasFDerivAt
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (hUo.mem_nhds hIU) hfU hf hdet_pos.ne' hfx 2
    rw [sign_pos hdet_pos, SignType.coe_one, one_zsmul] at hjac
    have hτ := oℂ.localIndex_addRight Complex.finrank_real_complex
      (f (UpperHalfPlane.I : ℂ) - (UpperHalfPlane.I : ℂ)) (UpperHalfPlane.I : ℂ)
    rw [oℂ.localIndex_eq_iff oℂ Complex.finrank_real_complex _
      (y := f (UpperHalfPlane.I : ℂ)) (add_sub_cancel _ _) hUo hIU
      (fun z _ hfz ↦ by
        have hfz' : z + (f (UpperHalfPlane.I : ℂ) - (UpperHalfPlane.I : ℂ)) =
            f (UpperHalfPlane.I : ℂ) := hfz
        linear_combination hfz')] at hτ
    have eτ : ContinuousMap.restrict U
        (ContinuousMap.addRight (f (UpperHalfPlane.I : ℂ) - (UpperHalfPlane.I : ℂ))) =
        ⟨fun y : U ↦ f (UpperHalfPlane.I : ℂ) + (y - (UpperHalfPlane.I : ℂ)), by fun_prop⟩ :=
      ContinuousMap.ext fun y ↦ by
        simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_addRight, ContinuousMap.coe_mk]
        abel
    simp only [eτ, one_smul] at hτ
    have hpos_val :
        TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (⟨U.domRestrict f, hfU.domRestrict⟩ : C(U, ℂ))
          (S := {⟨UpperHalfPlane.I, hIU⟩}) (T := {f (UpperHalfPlane.I : ℂ)})
          (fun y hy ↦ Subtype.ext (hfx y y.property hy)) 2
          ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨UpperHalfPlane.I, hIU⟩ 2).symm
            (oℂ (UpperHalfPlane.I : ℂ))).val =
          (oℂ (f (UpperHalfPlane.I : ℂ))).val := by
      have happ := congrArg (fun m ↦ m
        ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨UpperHalfPlane.I, hIU⟩ 2).symm
          (oℂ (UpperHalfPlane.I : ℂ))).val) hjac
      exact happ.trans hτ
    -- On the other hand, `U.domRestrict f` factors as the open embedding
    -- `(↑) ∘ (q • ·) ∘ (U.domRestrict ofComplex)`.
    have h1 : IsOpenEmbedding (U.domRestrict UpperHalfPlane.ofComplex) :=
      UpperHalfPlane.ofComplex.isOpenEmbedding_restrict
    have hcomp_open : IsOpenEmbedding (U.domRestrict f) :=
      UpperHalfPlane.isOpenEmbedding_coe.comp ((Homeomorph.smul q).isOpenEmbedding.comp h1)
    have hdom_val :
        TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (⟨U.domRestrict f, hfU.domRestrict⟩ : C(U, ℂ))
          (S := {⟨UpperHalfPlane.I, hIU⟩}) (T := {f (UpperHalfPlane.I : ℂ)})
          (fun y hy ↦ Subtype.ext (hfx y y.property hy)) 2
          ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨UpperHalfPlane.I, hIU⟩ 2).symm
            (oℂ (UpperHalfPlane.I : ℂ))).val =
          -(oℂ (f (UpperHalfPlane.I : ℂ))).val := by
      have : Nonempty U := ⟨⟨UpperHalfPlane.I, hIU⟩⟩
      have : ChartedSpace ℂ U := hUo.isOpenEmbedding_subtypeVal.singletonChartedSpace
      have hsub_eq : ((↑) : ℍ → ℂ) ∘ (U.domRestrict UpperHalfPlane.ofComplex) =
          (Subtype.val : U → ℂ) := by
        funext ⟨w, hw⟩; exact hcoe_ofComplex hw
      have ho_neg : oℂ.comap hUo.isOpenEmbedding_subtypeVal = -(oℂ.comap hcomp_open) := by
        have hstep1 : oℂ.comap hUo.isOpenEmbedding_subtypeVal = oℍ.comap h1 := by
          rw [show oℍ = oℂ.comap UpperHalfPlane.isOpenEmbedding_coe from rfl,
            TauCeti.HomologicalOrientation.comap_comap]
          exact TauCeti.HomologicalOrientation.comap_congr oℂ _ _ hsub_eq.symm
        have hstep2 :
            oℂ.comap hcomp_open = (oℍ.comap (Homeomorph.smul q).isOpenEmbedding).comap h1 := by
          rw [TauCeti.HomologicalOrientation.comap_comap (o := oℍ),
            show oℍ = oℂ.comap UpperHalfPlane.isOpenEmbedding_coe from rfl,
            TauCeti.HomologicalOrientation.comap_comap (o := oℂ)]
          exact TauCeti.HomologicalOrientation.comap_congr oℂ _ _ rfl
        rw [hstep1, hstep2, h, TauCeti.HomologicalOrientation.comap_neg, neg_neg]
      have hloc_eq :
          (hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨UpperHalfPlane.I, hIU⟩ 2).symm
            (oℂ (UpperHalfPlane.I : ℂ)) =
          -(hcomp_open.localOrientationEquiv ⟨UpperHalfPlane.I, hIU⟩ 2).symm
            (oℂ (U.domRestrict f ⟨UpperHalfPlane.I, hIU⟩)) := by
        have hx := DFunLike.congr_fun ho_neg ⟨UpperHalfPlane.I, hIU⟩
        simpa only [TauCeti.HomologicalOrientation.comap_apply,
          TauCeti.HomologicalOrientation.neg_apply] using hx
      rw [hloc_eq, TauCeti.LocalOrientation.coe_neg, map_neg]
      exact congrArg Neg.neg
        (hcomp_open.localHomologyMap_localOrientationEquiv_symm ⟨UpperHalfPlane.I, hIU⟩ _ _)
    have hcontra : (oℂ (f (UpperHalfPlane.I : ℂ))).val = -(oℂ (f (UpperHalfPlane.I : ℂ))).val :=
      hpos_val.symm.trans hdom_val
    have hne := oℂ.zsmul_left_injective Complex.finrank_real_complex (f (UpperHalfPlane.I : ℂ))
      (show (1 : ℤ) • (oℂ (f (UpperHalfPlane.I : ℂ))).val =
        (-1 : ℤ) • (oℂ (f (UpperHalfPlane.I : ℂ))).val by
          rw [one_zsmul, neg_one_zsmul]; exact hcontra)
    omega

/-- **Existence of a homological orientation on `HyperbolicSurface hg`**, descended along the
universal covering map `ℍ → Γ_g \ ℍ` from the complex orientation of `ℍ`. -/
theorem nonempty_homologicalOrientation_hyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    Nonempty (TauCeti.HomologicalOrientation (HyperbolicSurface hg) ℂ 2) := by
  obtain ⟨oℂ⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := ℂ) (E := ℂ) Complex.finrank_real_complex
  let oℍ : TauCeti.HomologicalOrientation ℍ ℂ 2 := oℂ.comap UpperHalfPlane.isOpenEmbedding_coe
  let Γ := hyperbolicSurfaceGroup hg
  let S := HyperbolicSurface hg
  let q : ℍ → S := Quotient.mk (MulAction.orbitRel Γ ℍ)
  have hqc : IsQuotientCoveringMap q Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hq_cov : IsCoveringMap q := hqc.isCoveringMap
  let y₀ : S → ℍ := fun x ↦ (Quotient.mk_surjective x).choose
  have hy₀ : ∀ x : S, q (y₀ x) = x := fun x ↦ (Quotient.mk_surjective x).choose_spec
  let φ : S → OpenPartialHomeomorph ℍ S := fun x ↦ (hq_cov.isLocalHomeomorph (y₀ x)).choose
  have hφy : ∀ x : S, y₀ x ∈ (φ x).source :=
    fun x ↦ (hq_cov.isLocalHomeomorph (y₀ x)).choose_spec.1
  have hφq : ∀ x : S, q = φ x := fun x ↦ (hq_cov.isLocalHomeomorph (y₀ x)).choose_spec.2
  let Vo : S → TopologicalSpace.Opens S := fun x ↦ ⟨(φ x).target, (φ x).open_target⟩
  have hxV (x : S) : x ∈ Vo x := by
    have hmem : (φ x) (y₀ x) ∈ (φ x).target := (φ x).map_source (hφy x)
    rwa [(congrFun (hφq x) (y₀ x)).symm.trans (hy₀ x)] at hmem
  let secFun (x : S) : Vo x → ℍ := fun v ↦ (φ x).symm v.val
  have hq_sec (x : S) (v : Vo x) : q (secFun x v) = v.val :=
    (congrFun (hφq x) (secFun x v)).trans ((φ x).right_inv v.property)
  have hsec_open (x : S) : IsOpenEmbedding (secFun x) :=
    (φ x).symm.isOpenEmbedding_restrict
  let oV (x : S) : TauCeti.HomologicalOrientation (Vo x) ℂ 2 := oℍ.comap (hsec_open x)
  let loc (x : S) : TauCeti.LocalOrientation S x 2 :=
    (Vo x).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxV x⟩ 2 (oV x ⟨x, hxV x⟩)
  have hoverlap (a b z : S) (hza : z ∈ Vo a) (hzb : z ∈ Vo b) :
      (Vo a).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hza⟩ 2 (oV a ⟨z, hza⟩) =
      (Vo b).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzb⟩ 2
          (oV b ⟨z, hzb⟩) := by
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    let Cset : Set S := connectedComponentIn ((Vo a : Set S) ∩ (Vo b : Set S)) z
    have hCopen : IsOpen Cset := IsOpen.connectedComponentIn ((Vo a).is_open'.inter (Vo b).is_open')
    have hzC : z ∈ Cset := mem_connectedComponentIn ⟨hza, hzb⟩
    have hCsub : Cset ⊆ (Vo a : Set S) ∩ (Vo b : Set S) := connectedComponentIn_subset _ _
    let CO : TopologicalSpace.Opens S := ⟨Cset, hCopen⟩
    have hCO_conn : ConnectedSpace CO := by
      have h1 : IsPreconnected Cset := isPreconnected_connectedComponentIn
      have heq : (Subtype.val : CO → S) '' univ = Cset := by ext w; simp [CO]
      have hpre : IsPreconnected (univ : Set CO) :=
        (Topology.IsInducing.subtypeVal.isPreconnected_image (s := (univ : Set CO))).1
          (heq.symm ▸ h1)
      exact @ConnectedSpace.mk CO _ ⟨hpre⟩ ⟨⟨z, hzC⟩⟩
    let ia : CO ≤ Vo a := fun w hw ↦ (hCsub hw).1
    let ib : CO ≤ Vo b := fun w hw ↦ (hCsub hw).2
    have hia_open : IsOpenEmbedding (TopologicalSpace.Opens.inclusion ia) :=
      IsOpenEmbedding.inclusion ia (isOpen_induced_iff.2 ⟨Cset, hCopen, by ext w; simp [CO]⟩)
    have hib_open : IsOpenEmbedding (TopologicalSpace.Opens.inclusion ib) :=
      IsOpenEmbedding.inclusion ib (isOpen_induced_iff.2 ⟨Cset, hCopen, by ext w; simp [CO]⟩)
    have hqeq : q (secFun b ⟨z, hzb⟩) = q (secFun a ⟨z, hza⟩) :=
      (hq_sec b ⟨z, hzb⟩).trans (hq_sec a ⟨z, hza⟩).symm
    obtain ⟨γ, hγ⟩ := Quotient.exact hqeq
    have hsec_eq :
        (secFun b) ∘ TopologicalSpace.Opens.inclusion ib =
          (Homeomorph.smul (γ : PSL(2, ℝ))) ∘ (secFun a) ∘
            TopologicalSpace.Opens.inclusion ia := by
      refine hq_cov.eq_of_comp_eq
        ((hsec_open b).continuous.comp hib_open.continuous)
        ((Homeomorph.smul (γ : PSL(2, ℝ))).continuous.comp
          ((hsec_open a).continuous.comp hia_open.continuous))
        (funext fun w ↦ ?_) (a := ⟨z, hzC⟩) ?_
      · simp only [Function.comp_apply, Homeomorph.smul_apply, ← Subgroup.smul_def]
        exact (hq_sec b _).trans ((hq_sec a _).symm.trans (Quotient.sound ⟨γ⁻¹, by
          change γ⁻¹ • (γ • secFun a (TopologicalSpace.Opens.inclusion ia w)) =
            secFun a (TopologicalSpace.Opens.inclusion ia w)
          simp⟩))
      · simpa only [Function.comp_apply, Homeomorph.smul_apply, ← Subgroup.smul_def] using hγ.symm
    have hoCO_eq : (oV b).comap hib_open = (oV a).comap hia_open := by
      change (oℍ.comap (hsec_open b)).comap hib_open = (oℍ.comap (hsec_open a)).comap hia_open
      rw [TauCeti.HomologicalOrientation.comap_comap (o := oℍ),
        TauCeti.HomologicalOrientation.comap_comap (o := oℍ)]
      have htr : oℍ.comap ((Homeomorph.smul (γ : PSL(2, ℝ))).isOpenEmbedding.comp
          ((hsec_open a).comp hia_open)) = oℍ.comap ((hsec_open a).comp hia_open) := by
        rw [← TauCeti.HomologicalOrientation.comap_comap (o := oℍ)
            (hj' := (Homeomorph.smul (γ : PSL(2, ℝ))).isOpenEmbedding)]
        exact congrArg (fun o ↦ o.comap ((hsec_open a).comp hia_open))
          (comap_smul_homologicalOrientation_upperHalfPlane oℂ (γ : PSL(2, ℝ)))
      exact (TauCeti.HomologicalOrientation.comap_congr oℍ _ _ hsec_eq).trans htr
    have hpush (x₀ : S) (hz₀ : z ∈ Vo x₀) (ix : CO ≤ Vo x₀)
        (hix : IsOpenEmbedding (TopologicalSpace.Opens.inclusion ix)) :
        (Vo x₀).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz₀⟩ 2
            (oV x₀ ⟨z, hz₀⟩) =
          hCopen.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzC⟩ 2
            ((oV x₀).comap hix ⟨z, hzC⟩) := by
      have hemb : (Vo x₀).is_open'.isOpenEmbedding_subtypeVal.comp hix =
          hCopen.isOpenEmbedding_subtypeVal := Subsingleton.elim _ _
      rw [← hemb, ← IsOpenEmbedding.localOrientationEquiv_trans hix
        (Vo x₀).is_open'.isOpenEmbedding_subtypeVal, Equiv.trans_apply,
        TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply]
    rw [hpush a hza ia hia_open, hpush b hzb ib hib_open, DFunLike.congr_fun hoCO_eq ⟨z, hzC⟩]
  exact ⟨TauCeti.HomologicalOrientation.ofOpenCover Vo (fun x ↦ ⟨x, hxV x⟩) loc oV fun x y ↦
    hoverlap y.val x y.val (hxV y.val) y.property⟩

/-- **Fundamental group isomorphism**: at every basepoint `x₀`, the fundamental group of
`HyperbolicSurface hg` is isomorphic to `TauCeti.SurfaceGroup.Orientable g 0`. -/
def hyperbolicSurfaceFundamentalGroupMulEquiv {g : ℕ} (hg : 2 ≤ g)
    (x₀ : HyperbolicSurface hg) :
    FundamentalGroup (HyperbolicSurface hg) x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0 := by
  have := simplyConnectedSpace_upperHalfPlane
  let hqc : IsQuotientCoveringMap
      (Quotient.mk (MulAction.orbitRel (hyperbolicSurfaceGroup hg) ℍ))
      (hyperbolicSurfaceGroup hg) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  let y : ℍ := (Quotient.mk_surjective x₀).choose
  have hy : Quotient.mk (MulAction.orbitRel (hyperbolicSurfaceGroup hg) ℍ) y = x₀ :=
    (Quotient.mk_surjective x₀).choose_spec
  let opInv : (hyperbolicSurfaceGroup hg)ᵐᵒᵖ ≃* hyperbolicSurfaceGroup hg :=
    { toFun := fun a ↦ a.unop⁻¹
      invFun := fun a ↦ MulOpposite.op a⁻¹
      left_inv := fun a ↦ by simp
      right_inv := fun a ↦ by simp
      map_mul' := fun a b ↦ by simp [mul_inv_rev] }
  exact ((hqc.fundamentalGroupEquiv ⟨y, hy⟩).trans opInv).trans (hyperbolicSurfaceGroupMulEquiv hg)

/-- **Euler characteristic of `HyperbolicSurface hg`**: `χ(Σ_g) = 2 - 2g`. -/
theorem eulerChar_hyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    TauCeti.eulerChar (HyperbolicSurface hg) = 2 - 2 * (g : ℤ) := by
  have : NeZero g := ⟨by omega⟩
  set σ := regularSurfaceSidePairing hg
  have hχ := σ.eulerChar_orbitRel_quotient
    (regularSurfaceSidePairing_map_mem hg)
    (locallyFinite_smul_regularSurfacePolygon hg)
    (disjoint_smul_interior_regularSurfacePolygon hg)
  have hV : Nat.card σ.FiniteVertexCycle = 1 := by
    have hsub : Subsingleton σ.FiniteVertexCycle := by
      refine ⟨fun a b ↦ ?_⟩
      induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
      exact Quotient.sound ((σ.mem_cycle_iff_sameCycle a.val b.val).1 (σ.mem_cycle_trans
        (σ.mem_cycle_comm.1 (regularSurfaceSidePairing_mem_cycle_zero hg a.val))
        (regularSurfaceSidePairing_mem_cycle_zero hg b.val)))
    have hne : Nonempty σ.FiniteVertexCycle :=
      ⟨Quotient.mk'' ⟨0, by simp [CompactConvexPolygon.vertex_toConvexPolygon]⟩⟩
    exact Nat.card_unique
  have hk : Nat.card {i : Fin (4 * g) // σ.pair i = i} = 0 := by
    have : IsEmpty {i : Fin (4 * g) // σ.pair i = i} :=
      ⟨fun ⟨i, hi⟩ ↦ regularSurfaceSidePairing_pair_ne_self hg i hi⟩
    simp
  have hE : Nat.card σ.SideRepresentative = 2 * g := by
    have h2 := σ.two_mul_natCard_sideRepresentative
    rw [hk, add_zero] at h2
    omega
  rw [hχ, hV, hk, hE]
  push_cast
  ring

/-- **Surface genus of `HyperbolicSurface hg`**: `surfaceGenus Σ_g = g`. -/
theorem surfaceGenus_hyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    TauCeti.surfaceGenus (HyperbolicSurface hg) = g := by
  obtain ⟨o⟩ := nonempty_homologicalOrientation_hyperbolicSurface hg
  have hχ := o.eulerChar_eq_two_sub_finrank_singularHomology_one Complex.finrank_real_complex
  rw [eulerChar_hyperbolicSurface hg] at hχ
  rw [TauCeti.surfaceGenus_def]
  omega

/-- **Existence of closed oriented hyperbolic surfaces for all genera `g ≥ 2`**: for every `g ≥ 2`,
there exists a compact, Hausdorff, path-connected, second-countable complex `1`-manifold (hence
closed topological `2`-manifold modelled on `ℂ`) of finite CW type carrying a homological
orientation, with `surfaceGenus S = g`, `eulerChar S = 2 - 2g`, and fundamental group isomorphic to
`TauCeti.SurfaceGroup.Orientable g 0` at every basepoint. -/
theorem exists_closedOrientedHyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : PathConnectedSpace S) (_ : SecondCountableTopology S) (_ : ChartedSpace ℂ S)
      (_ : IsManifold 𝓘(ℂ) ∞ S) (_ : TauCeti.FiniteCWType S),
      Nonempty (TauCeti.HomologicalOrientation S ℂ 2) ∧
      TauCeti.surfaceGenus S = g ∧
      TauCeti.eulerChar S = 2 - 2 * (g : ℤ) ∧
      ∀ x₀ : S, Nonempty (FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :=
  ⟨HyperbolicSurface hg, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    nonempty_homologicalOrientation_hyperbolicSurface hg,
    surfaceGenus_hyperbolicSurface hg,
    eulerChar_hyperbolicSurface hg,
    fun x₀ ↦ ⟨hyperbolicSurfaceFundamentalGroupMulEquiv hg x₀⟩⟩

end HyperbolicSurfaceSection

end TauCeti.UpperHalfPlane
