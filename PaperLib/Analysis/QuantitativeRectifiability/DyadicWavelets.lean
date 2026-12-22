module

public import PaperLib.Analysis.QuantitativeRectifiability.ChristCubes
public import PaperLib.Analysis.QuantitativeRectifiability.RieszNewtonianKernel
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.QuantitativeRectifiability.RieszSchur
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Base-2 David–Semmes Dyadic Lattices, Thin-Boundary Cylinders, and Wavelet Square-Sum Bounds

This module develops three reusable harmonic-analytic and geometric measure-theoretic components for
quantitative rectifiability on Euclidean spaces:

1. **Base-2 David–Semmes dyadic cube lattices**: `MeasureTheory.twoScale`,
   `MeasureTheory.DavidSemmesLattice`, `MeasureTheory.DavidSemmesLattice.Cube`, and the
   unconditional existence theorem `MeasureTheory.exists_davidSemmesLattice` on any closed subset
   $E \subseteq \mathbb{R}^m$ via 4-stuttering of Christ dyadic cube trees, together with
   Ahlfors–David regular measure properties (`measure_inter_eq_zero`, `measure_pos`,
   `measure_bounds`, `sum_measure_descendants_level`).
2. **Thin-boundary cylinder radii**: `MeasureTheory.exists_thinBoundaryCylinderRadius` via the 1D
   Vitali covering theorem on horizontal radial pushforward measures, with specializations to
   upper-growth (`MeasureTheory.HasUpperGrowth.exists_thinBoundaryCylinderRadius`) and
   codimension-one Ahlfors–David regular
   (`MeasureTheory.IsADRMeasureWith.exists_thinBoundaryCylinderRadius`) measures.
3. **Discrete dyadic wavelet square-sum estimate**: `MeasureTheory.waveletSquareSumConst` and
   `MeasureTheory.sum_inner_wavelet_sq_le` proved via pointwise support/Lipschitz bounds,
   off-diagonal Gram-matrix correlation decay (`MeasureTheory.abs_integral_wavelet_mul_le`),
   bounded ball-overlap packing, and Schur's test on `DavidSemmesLattice.Cube`.

## Main declarations

* `MeasureTheory.twoScale`, `MeasureTheory.twoScale_def`, `MeasureTheory.twoScale_zero`,
  `MeasureTheory.twoScale_pos`, `MeasureTheory.twoScale_succ`, `MeasureTheory.twoScale_add`,
  `MeasureTheory.twoScale_sub_nat`, `MeasureTheory.twoScale_anti`
* `MeasureTheory.DavidSemmesLattice`, `MeasureTheory.DavidSemmesLattice.Cube`,
  `MeasureTheory.exists_davidSemmesLattice`
* `MeasureTheory.IsADRegularMeasureOn`,
  `MeasureTheory.DavidSemmesLattice.Cube.measure_inter_eq_zero`,
  `MeasureTheory.DavidSemmesLattice.Cube.measure_pos`,
  `MeasureTheory.DavidSemmesLattice.Cube.measure_bounds`,
  `MeasureTheory.DavidSemmesLattice.Cube.sum_measure_descendants_level`
* `MeasureTheory.exists_thinBoundaryCylinderRadius`,
  `MeasureTheory.HasUpperGrowth.exists_thinBoundaryCylinderRadius`,
  `MeasureTheory.IsADRMeasureWith.exists_thinBoundaryCylinderRadius`
* `MeasureTheory.waveletSquareSumConst`, `MeasureTheory.abs_integral_wavelet_mul_le`,
  `MeasureTheory.tsum_abs_integral_wavelet_mul_le`, `MeasureTheory.sum_inner_wavelet_sq_le`

## References

* Xavier Tolsa, *Riesz transforms and the BAUPP and BWGL criteria for uniform rectifiability*,
  arXiv:2509.26547 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Base-2 Dyadic Scale and David–Semmes Dyadic Lattices -/

section BaseTwoScale
/-- Base-2 dyadic scale $2^{-k}$ for $k \in \mathbb{Z}$. -/
noncomputable def twoScale (k : ℤ) : ℝ := (2 : ℝ) ^ (-k)

theorem twoScale_def (k : ℤ) : twoScale k = (2 : ℝ) ^ (-k) := rfl
@[simp] theorem twoScale_zero : twoScale 0 = 1 := by simp [twoScale]
@[simp] theorem twoScale_pos (k : ℤ) : 0 < twoScale k := zpow_pos zero_lt_two _
@[simp] theorem twoScale_nonneg (k : ℤ) : 0 ≤ twoScale k := (twoScale_pos k).le
@[simp] theorem twoScale_ne_zero (k : ℤ) : twoScale k ≠ 0 := (twoScale_pos k).ne'
@[simp] theorem twoScale_succ (k : ℤ) : twoScale (k + 1) = twoScale k / 2 := by
  rw [twoScale_def, twoScale_def, neg_add, zpow_add₀ two_ne_zero, zpow_neg_one, div_eq_mul_inv]
theorem twoScale_add (j k : ℤ) : twoScale (j + k) = twoScale j * twoScale k := by
  rw [twoScale_def, twoScale_def, twoScale_def, neg_add, zpow_add₀ two_ne_zero]
@[simp] theorem twoScale_sub_nat (k : ℤ) (n : ℕ) :
    twoScale (k - (n : ℕ)) = twoScale k * (2 : ℝ) ^ n := by
  rw [twoScale_def, twoScale_def, sub_eq_add_neg, neg_add, neg_neg, zpow_add₀ two_ne_zero,
    zpow_natCast]
@[simp] theorem twoScale_add_nat (k : ℤ) (n : ℕ) :
    twoScale (k + (n : ℕ)) = twoScale k / (2 : ℝ) ^ n := by
  rw [twoScale_def, twoScale_def, neg_add, zpow_add₀ two_ne_zero, div_eq_mul_inv,
    ← zpow_natCast, ← zpow_neg]
theorem twoScale_neg (k : ℤ) : twoScale (-k) = (2 : ℝ) ^ k := by rw [twoScale_def, neg_neg]
theorem twoScale_sub (j k : ℤ) : twoScale (j - k) = twoScale j / twoScale k := by
  rw [twoScale_def, twoScale_def, twoScale_def, neg_sub, sub_eq_add_neg, zpow_add₀ two_ne_zero,
    div_eq_mul_inv, ← zpow_neg, neg_neg, mul_comm]
@[simp] theorem twoScale_anti {j k : ℤ} (hjk : j ≤ k) : twoScale k ≤ twoScale j :=
  zpow_le_zpow_right₀ one_le_two (neg_le_neg hjk)
theorem twoScale_strictAnti {j k : ℤ} (hjk : j < k) : twoScale k < twoScale j :=
  zpow_lt_zpow_right₀ one_lt_two (neg_lt_neg hjk)
end BaseTwoScale

section DavidSemmesLatticeDef
/-- Base-2 David–Semmes dyadic cube lattice $\mathcal{D} = \bigcup_{k \in \mathbb{Z}}
\mathcal{D}_k$ on a subset $E \subseteq \mathbb{R}^m$. -/
structure DavidSemmesLattice (m : ℕ) (E : Set (EuclideanSpace ℝ (Fin m))) where
  /-- Level-$k$ net of cube centers. -/
  net : ℤ → Set (EuclideanSpace ℝ (Fin m))
  /-- Every level-$k$ net is contained in $E$. -/
  net_subset : ∀ k, net k ⊆ E
  /-- Level-$k$ net points are $(1 / 256) \cdot 2^{-k}$-separated. -/
  net_separated : ∀ k x y, x ∈ net k → y ∈ net k → x ≠ y → (1 / 256 : ℝ) * twoScale k ≤ dist x y
  /-- Dyadic cube $Q(k, x)$ at level $k$ centered at $x$. -/
  cube : ℤ → EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))
  /-- Every dyadic cube is closed. -/
  isClosed_cube : ∀ k x, IsClosed (cube k x)
  /-- Every dyadic cube is a subset of $E$. -/
  cube_subset_set : ∀ k x, cube k x ⊆ E
  /-- Every dyadic cube at level $k$ is contained in $B(x, 2^{-k} / 16)$. -/
  cube_subset_ball : ∀ k x, cube k x ⊆ Metric.ball x (twoScale k / 16)
  /-- Every $E$-ball $E \cap B(x, 2^{-k} / 1024)$ around $x \in \mathrm{net}\; k$ is contained in
  the cube $Q(k, x)$. -/
  ball_inter_subset_cube : ∀ k x, x ∈ net k →
    E ∩ Metric.ball x ((1 / 1024 : ℝ) * twoScale k) ⊆ cube k x
  /-- Inner balls $B(x, 2^{-k} / 1024)$ of distinct level-$k$ cubes are disjoint from the other
  cubes at level $k$. -/
  ball_disjoint_cube_of_ne : ∀ k x x', x ∈ net k → x' ∈ net k → x ≠ x' →
    Disjoint (Metric.ball x ((1 / 1024 : ℝ) * twoScale k)) (cube k x')
  /-- Level-$k$ cubes cover $E$. -/
  iUnion_cube_eq : ∀ k, (⋃ x ∈ net k, cube k x) = E
  /-- Parent map from level $k + 1$ to level $k$. -/
  parent : ℤ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  /-- Parent of a level-$(k+1)$ net point lies in the level-$k$ net. -/
  parent_mem : ∀ k x, x ∈ net (k + 1) → parent k x ∈ net k
  /-- Every level-$(k+1)$ cube is contained in its parent cube at level $k$. -/
  cube_subset_parent : ∀ k x, x ∈ net (k + 1) → cube (k + 1) x ⊆ cube k (parent k x)
  /-- Every level-$k$ cube equals the union of its level-$(k+1)$ child cubes. -/
  cube_eq_biUnion_children : ∀ k x, x ∈ net k →
    cube k x = ⋃ y ∈ {y ∈ net (k + 1) | parent k y = x}, cube (k + 1) y
  /-- Every level-$k$ net is countable. -/
  countable_net : ∀ k, (net k).Countable
  /-- Every level-$k$ net has finite intersection with every open ball. -/
  finite_net_inter_ball : ∀ k p r, (net k ∩ Metric.ball p r).Finite

namespace DavidSemmesLattice

section Hierarchy
variable {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))} {D : DavidSemmesLattice m E}

/-- Iterated parent map from generation $k + j$ up to generation $k$. -/
def anc (D : DavidSemmesLattice m E) (k : ℤ) :
    ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  | 0, x => x
  | j + 1, x => D.anc k j (D.parent (k + j) x)

@[simp] theorem anc_zero (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) : D.anc k 0 x = x := rfl
theorem anc_succ (k : ℤ) (j : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    D.anc k (j + 1) x = D.anc k j (D.parent (k + j) x) := rfl

theorem anc_mem {k : ℤ} {j : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ D.net (k + j)) :
    D.anc k j x ∈ D.net k := by induction j generalizing x with
  | zero => simpa using hx
  | succ j ih => exact ih (D.parent_mem _ x (by rwa [show (k + j) + 1 = k + (j + 1 : ℕ) by omega]))

theorem anc_add (k : ℤ) (a b : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    D.anc k (a + b) x = D.anc k a (D.anc (k + a) b x) := by induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, anc_succ, ih, anc_succ, show k + (a + b : ℕ) = (k + a) + b by omega]

theorem cube_subset_anc {k : ℤ} {j : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ D.net (k + j)) :
    D.cube (k + j) x ⊆ D.cube k (D.anc k j x) := by induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hx' : x ∈ D.net ((k + j) + 1) := by rwa [show (k + j) + 1 = k + (j + 1 : ℕ) by omega]
    rw [show k + (j + 1 : ℕ) = (k + j) + 1 by omega]
    exact (D.cube_subset_parent (k + j) x hx').trans (ih (D.parent_mem (k + j) x hx'))

theorem cube_eq_biUnion_desc (D : DavidSemmesLattice m E) {k : ℤ} (j : ℕ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ D.net k) :
    D.cube k x = ⋃ z ∈ {z ∈ D.net (k + j) | D.anc k j z = x}, D.cube (k + j) z := by
  induction j with
  | zero =>
    ext y; simp only [Nat.cast_zero, add_zero, anc_zero, mem_sep_iff, mem_iUnion, exists_prop]
    exact ⟨fun hy ↦ ⟨x, ⟨hx, rfl⟩, hy⟩, fun ⟨z, ⟨_, hzx⟩, hy⟩ ↦ hzx ▸ hy⟩
  | succ j ih =>
    rw [ih]; ext y; simp only [mem_iUnion, mem_sep_iff, exists_prop]; refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨hw, hanc⟩, hyw⟩; rw [D.cube_eq_biUnion_children (k + j) w hw] at hyw
      simp only [mem_iUnion, mem_sep_iff, exists_prop] at hyw
      obtain ⟨z, ⟨hz, hpar⟩, hyz⟩ := hyw; have hlev : k + (j + 1 : ℕ) = (k + j) + 1 := by omega
      exact ⟨z, ⟨hlev ▸ hz, by rw [anc_succ, hpar, hanc]⟩, hlev ▸ hyz⟩
    · rintro ⟨z, ⟨hz, hanc⟩, hyz⟩; have hlev : (k + j) + 1 = k + (j + 1 : ℕ) := by omega
      refine ⟨D.parent (k + j) z, ⟨D.parent_mem (k + j) z (hlev ▸ hz),
        by simpa [anc_succ] using hanc⟩, ?_⟩
      rw [D.cube_eq_biUnion_children (k + j) _ (D.parent_mem (k + j) z (hlev ▸ hz))]
      exact mem_iUnion₂.mpr ⟨z, ⟨hlev ▸ hz, rfl⟩, hlev ▸ hyz⟩

theorem center_mem_cube {k : ℤ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ D.net k) :
    x ∈ D.cube k x := D.ball_inter_subset_cube k x hx
    ⟨D.net_subset k hx, Metric.mem_ball_self (mul_pos (by norm_num) (twoScale_pos k))⟩

theorem measurableSet_set (D : DavidSemmesLattice m E) : MeasurableSet E := by
  rw [← D.iUnion_cube_eq 0]
  exact MeasurableSet.biUnion (D.countable_net 0) fun x _ ↦ (D.isClosed_cube 0 x).measurableSet

/-- Same-level exterior union of `D.cube k x`. -/
def cubeExt (D : DavidSemmesLattice m E) (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) := ⋃ x' ∈ D.net k \ {x}, D.cube k x'

/-- Relative boundary strip of `D.cube k x` at relative width `t`. -/
def cubeBdry (D : DavidSemmesLattice m E) (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {y ∈ D.cube k x | ∃ w ∈ D.cubeExt k x, dist y w < t * twoScale k}

theorem measurableSet_cube (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) :
    MeasurableSet (D.cube k x) := (D.isClosed_cube k x).measurableSet

theorem measurableSet_cubeBdry (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    MeasurableSet (D.cubeBdry k x t) := by
  rw [show D.cubeBdry k x t = D.cube k x ∩ ⋃ w ∈ D.cubeExt k x, Metric.ball w (t * twoScale k)
    from by ext y; simp [cubeBdry, mem_iUnion]]
  exact (D.measurableSet_cube k x).inter (isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet
end Hierarchy

/-! ### Bundled Cubes `DavidSemmesLattice.Cube` -/

/-- A dyadic cube in a base-2 David–Semmes lattice `D`, indexed by its integer generation and
center in `D.net`. -/
def Cube {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))} (D : DavidSemmesLattice m E) : Type _ :=
  Σ k : ℤ, {x // x ∈ D.net k}

namespace Cube
variable {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))} {D : DavidSemmesLattice m E}

instance : Countable D.Cube :=
  have (k : ℤ) : Countable {x // x ∈ D.net k} := (D.countable_net k).to_subtype
  instCountableSigma

/-- Integer generation index $k \in \mathbb{Z}$ of the dyadic cube $Q$. -/
def level (Q : D.Cube) : ℤ := Q.1
/-- Distinguished net center point $x_Q \in E$ of the dyadic cube $Q$. -/
def center (Q : D.Cube) : EuclideanSpace ℝ (Fin m) := Q.2.val
theorem center_mem (Q : D.Cube) : Q.center ∈ D.net Q.level := Q.2.property
theorem center_mem_set (Q : D.Cube) : Q.center ∈ E := D.net_subset Q.level Q.center_mem
/-- Dyadic side length $\ell(Q) = 2^{-k}$ of the cube $Q$ at generation $k$. -/
noncomputable def sideLength (Q : D.Cube) : ℝ := twoScale Q.level
@[simp] theorem sideLength_pos (Q : D.Cube) : 0 < Q.sideLength := twoScale_pos Q.level
@[simp] theorem sideLength_nonneg (Q : D.Cube) : 0 ≤ Q.sideLength := (Q.sideLength_pos).le
@[simp] theorem sideLength_ne_zero (Q : D.Cube) : Q.sideLength ≠ 0 := (Q.sideLength_pos).ne'
/-- Underlying closed subset $Q \subseteq E$ realized by the dyadic cube $Q$. -/
def carrier (Q : D.Cube) : Set (EuclideanSpace ℝ (Fin m)) := D.cube Q.level Q.center
/-- Concentric open ball $B_Q = B(x_Q, 2 \ell(Q))$ associated with the dyadic cube $Q$. -/
noncomputable def ball (Q : D.Cube) : Set (EuclideanSpace ℝ (Fin m)) :=
  Metric.ball Q.center (2 * Q.sideLength)

@[ext] theorem ext {Q₁ Q₂ : D.Cube} (hk : Q₁.level = Q₂.level) (hx : Q₁.center = Q₂.center) :
    Q₁ = Q₂ := by
  rcases Q₁ with ⟨k₁, ⟨x₁, _⟩⟩; rcases Q₂ with ⟨k₂, ⟨x₂, _⟩⟩
  dsimp only [level, center] at hk hx; subst hk hx; rfl

theorem isClosed_carrier (Q : D.Cube) : IsClosed Q.carrier := D.isClosed_cube Q.level Q.center
theorem measurableSet_carrier (Q : D.Cube) : MeasurableSet Q.carrier :=
  Q.isClosed_carrier.measurableSet
theorem carrier_subset_set (Q : D.Cube) : Q.carrier ⊆ E := D.cube_subset_set Q.level Q.center
theorem carrier_subset_ball_div_sixteen (Q : D.Cube) :
    Q.carrier ⊆ Metric.ball Q.center (Q.sideLength / 16) := D.cube_subset_ball Q.level Q.center
theorem carrier_subset_ball (Q : D.Cube) : Q.carrier ⊆ Q.ball :=
  Q.carrier_subset_ball_div_sixteen.trans (Metric.ball_subset_ball (by linarith [Q.sideLength_pos]))
theorem center_mem_carrier (Q : D.Cube) : Q.center ∈ Q.carrier := D.center_mem_cube Q.center_mem
theorem ball_inter_subset_carrier (Q : D.Cube) :
    E ∩ Metric.ball Q.center ((1 / 1024 : ℝ) * Q.sideLength) ⊆ Q.carrier :=
  D.ball_inter_subset_cube Q.level Q.center Q.center_mem

/-- Iterated ancestor cube $Q^{(j)}$ at generation $\mathrm{level}(Q) - j$. -/
def ancestor (Q : D.Cube) (j : ℕ) : D.Cube := ⟨Q.level - j, ⟨D.anc (Q.level - j) j Q.center,
    D.anc_mem (by rw [sub_add_cancel]; exact Q.center_mem)⟩⟩

@[simp] theorem ancestor_level (Q : D.Cube) (j : ℕ) : (Q.ancestor j).level = Q.level - j := rfl
@[simp] theorem ancestor_center (Q : D.Cube) (j : ℕ) :
    (Q.ancestor j).center = D.anc (Q.level - j) j Q.center := rfl
@[simp] theorem ancestor_zero (Q : D.Cube) : Q.ancestor 0 = Q := ext (by simp) (by simp)

theorem carrier_subset_ancestor (Q : D.Cube) (j : ℕ) : Q.carrier ⊆ (Q.ancestor j).carrier := by
  simpa [carrier] using D.cube_subset_anc (k := Q.level - j) (j := j) (x := Q.center)
    (by rw [sub_add_cancel]; exact Q.center_mem)

theorem ancestor_add (Q : D.Cube) (a b : ℕ) : (Q.ancestor a).ancestor b = Q.ancestor (a + b) := by
  refine ext (by simp; omega) ?_; simp only [ancestor_center, ancestor_level]
  have h := D.anc_add (Q.level - (a + b : ℕ)) b a Q.center
  rw [show Q.level - ((a + b : ℕ) : ℤ) + (b : ℤ) = Q.level - (a : ℤ) by omega, add_comm b a] at h
  rw [show Q.level - (a : ℤ) - (b : ℤ) = Q.level - ((a + b : ℕ) : ℤ) by omega]; exact h.symm

/-- Descendant relation $Q \in \mathcal{D}(R)$ on `D.Cube`. -/
def IsDescendantOf (Q R : D.Cube) : Prop := ∃ j : ℕ, Q.ancestor j = R

theorem isDescendantOf_iff {Q R : D.Cube} : Q.IsDescendantOf R ↔
      ∃ j : ℕ, Q.level = R.level + j ∧ D.anc R.level j Q.center = R.center := by
  refine ⟨by rintro ⟨j, rfl⟩; exact ⟨j, by simp, by simp⟩, by
    rintro ⟨j, hlev, hanc⟩; have hsub : Q.level - (j : ℤ) = R.level := by omega
    exact ⟨j, ext (by simp [hsub]) (by simp [hsub, hanc])⟩⟩

theorem isDescendantOf_refl (Q : D.Cube) : Q.IsDescendantOf Q := ⟨0, Q.ancestor_zero⟩
theorem isDescendantOf_trans {P Q R : D.Cube} (hPQ : P.IsDescendantOf Q)
    (hQR : Q.IsDescendantOf R) : P.IsDescendantOf R := by
  obtain ⟨a, rfl⟩ := hPQ; obtain ⟨b, rfl⟩ := hQR; exact ⟨a + b, (P.ancestor_add a b).symm⟩
theorem carrier_subset_of_isDescendantOf {Q R : D.Cube} (hQR : Q.IsDescendantOf R) :
    Q.carrier ⊆ R.carrier := by obtain ⟨j, rfl⟩ := hQR; exact Q.carrier_subset_ancestor j
end Cube

end DavidSemmesLattice

/-! ### ADR Measure Properties on `DavidSemmesLattice` -/

/-- A Borel measure $\mu$ on $\mathbb{R}^m$ is $(d, C)$-Ahlfors–David regular on
$E \subseteq \mathbb{R}^m$ if $C > 0$, $\mu(E^c) = 0$, and
$C^{-1} r^d \le \mu(B(x, r)) \le C r^d$ for all $x \in E$ and $0 < r \le \mathrm{diam}(E)$. -/
def IsADRegularMeasureOn {m : ℕ} (d : ℕ) (C : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    (E : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  0 < C ∧ μ Eᶜ = 0 ∧ ∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
      ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μ (Metric.ball x r) ∧
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d)

section ADRegularMeasureOnAPI
variable {m d : ℕ} {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
  {E : Set (EuclideanSpace ℝ (Fin m))}

@[simp, grind =] theorem isADRegularMeasureOn_iff : IsADRegularMeasureOn d C μ E ↔
    0 < C ∧ μ Eᶜ = 0 ∧ ∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
      ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μ (Metric.ball x r) ∧
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d) := Iff.rfl

theorem IsADRegularMeasureOn.C_pos (h : IsADRegularMeasureOn d C μ E) : 0 < C := h.1
theorem IsADRegularMeasureOn.measure_compl (h : IsADRegularMeasureOn d C μ E) : μ Eᶜ = 0 := h.2.1
theorem IsADRegularMeasureOn.le_ball (h : IsADRegularMeasureOn d C μ E)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ E) {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal r ≤ Metric.ediam E) :
    ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μ (Metric.ball x r) := (h.2.2 x hx r hr hdiam).1
theorem IsADRegularMeasureOn.ball_le (h : IsADRegularMeasureOn d C μ E)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ E) {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal r ≤ Metric.ediam E) :
    μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d) := (h.2.2 x hx r hr hdiam).2

theorem IsADRegularMeasureOn.measure_inter_ball_eq (h : IsADRegularMeasureOn d C μ E)
    (hEm : MeasurableSet E) (x : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    μ (E ∩ Metric.ball x r) = μ (Metric.ball x r) := by
  have hunion : E ∩ Metric.ball x r ∪ Metric.ball x r \ E = Metric.ball x r := by
    ext y; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
  have hdisj : Disjoint (E ∩ Metric.ball x r) (Metric.ball x r \ E) :=
    disjoint_left.mpr fun _ ⟨hyE, _⟩ ⟨_, hynE⟩ ↦ hynE hyE
  have hnull : μ (Metric.ball x r \ E) = 0 :=
    measure_mono_null (fun _ ⟨_, hynE⟩ ↦ hynE) h.measure_compl
  conv_rhs => rw [← hunion]
  rw [measure_union hdisj (measurableSet_ball.diff hEm), hnull, add_zero]
end ADRegularMeasureOnAPI

/-- Restricting $\mathcal{H}^d$ to a $(d, C)$-ADR set yields a $(d, C)$-ADR measure on $E$. -/
theorem IsADRegularSetWith.isADRegularMeasureOn_restrict {m d : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E) :
    IsADRegularMeasureOn d C (μH[d].restrict E) E := by
  refine ⟨hE.pos_constant, ?_, fun x hx r hr hdiam ↦ ?_⟩
  · rw [Measure.restrict_apply hE.isClosed.measurableSet.compl, compl_inter_self, measure_empty]
  · rw [Measure.restrict_apply measurableSet_ball, inter_comm]
    exact ⟨hE.lower_bound hx hr hdiam, hE.upper_bound hx hr hdiam⟩

/-- Every global $(n, C)$-ADR measure `IsADRMeasureWith n C μ E` is $(n, C)$-ADR on $E$. -/
theorem IsADRMeasureWith.isADRegularMeasureOn {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsADRMeasureWith n C μ E) :
    IsADRegularMeasureOn n C μ E :=
  ⟨hμ.C_pos, hμ.measure_compl, fun _x hx _r hr _ ↦ ⟨hμ.le_ball hx hr, hμ.ball_le hx hr⟩⟩

private lemma exists_maximal_separated_net_ds {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin m))) {r : ℝ} (hr : 0 < r) :
    ∃ X ⊆ E, (∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ dist x y) ∧ ∀ y ∈ E, ∃ x ∈ X, dist y x < r := by
  obtain ⟨X, ⟨hXE, hX⟩, hmax⟩ := zorn_subset
    {X | X ⊆ E ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ dist x y} fun c hc hch ↦
    ⟨⋃₀ c, ⟨sUnion_subset fun _ h ↦ (hc h).1, fun x ⟨_, h1, hx⟩ y ⟨_, h2, hy⟩ ↦
      (hch.total h1 h2).elim (fun h ↦ (hc h2).2 x (h hx) y hy)
        (fun h ↦ (hc h1).2 x hx y (h hy))⟩, fun _ ↦ subset_sUnion_of_mem⟩
  refine ⟨X, hXE, hX, fun y hy ↦ by_contra fun h ↦ ?_⟩; push Not at h
  have hsub := hmax ⟨insert_subset hy hXE, ?_⟩ (subset_insert y X)
  · linarith [h y (hsub (mem_insert y X)), dist_self y]
  · rintro a (rfl | ha) b (rfl | hb) hne
    exacts [(hne rfl).elim, h b hb, dist_comm b a ▸ h a ha, hX a ha b hb hne]

private lemma sum_measure_inter_ball_le_ds {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hEm : MeasurableSet E) {S : Finset (EuclideanSpace ℝ (Fin m))} {r : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * r ≤ dist x y)
    (hsub : ∀ x ∈ S, E ∩ Metric.ball x r ⊆ U) : ∑ x ∈ S, μ (E ∩ Metric.ball x r) ≤ μ U := by
  rw [← measure_biUnion_finset (fun x hx y hy hne ↦ disjoint_left.mpr fun z hz1 hz2 ↦ by
    linarith [dist_triangle_left x y z, mem_ball.mp hz1.2, mem_ball.mp hz2.2, hsep x hx y hy hne])
    fun _ _ ↦ hEm.inter measurableSet_ball]
  exact measure_mono (iUnion₂_subset hsub)

namespace DavidSemmesLattice

private lemma exists_boundary_scale {m d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} {E : Set (EuclideanSpace ℝ (Fin m))}
    (D : DavidSemmesLattice m E) (hμ : IsADRegularMeasureOn d C μ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ (k : ℤ) (x : EuclideanSpace ℝ (Fin m)), x ∈ D.net k →
        ENNReal.ofReal (twoScale k) ≤ Metric.ediam E →
        μ (D.cubeBdry k x τ) ≤ ENNReal.ofReal ε * μ (D.cube k x) := by
  have hC := hμ.C_pos; have hEm := D.measurableSet_set
  let K : ℝ := C ^ 2 * (4096 : ℝ) ^ d; have hK : 0 < K := by positivity
  let q : ℝ := K / (1 + K); have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε hq1
  refine ⟨((8192 : ℝ)⁻¹) ^ r, by positivity, pow_le_one₀ (by norm_num) (by norm_num),
    fun k x hx hscale ↦ ?_⟩
  have hpow (j : ℕ) : μ (D.cubeBdry k x (((8192 : ℝ)⁻¹) ^ j)) ≤
      ENNReal.ofReal (q ^ j) * μ (D.cube k x) := by induction j with
    | zero => simpa using measure_mono (s := D.cubeBdry k x 1) fun _ h ↦ h.1
    | succ j ih =>
      set n_step : ℕ := 13 * j + 1
      set s : ℝ := twoScale (k + n_step) with hs_def; have hs : 0 < s := twoScale_pos _
      have h8192 : (2 : ℝ) ^ (13 * j + 1) = 2 * (8192 : ℝ) ^ j := by
        rw [pow_succ', pow_mul]; norm_num
      have hwB : ((8192 : ℝ)⁻¹) ^ j * twoScale k = 2 * s := by
        rw [hs_def, twoScale_add_nat, h8192, inv_pow]; field_simp [two_ne_zero]
      have hwA : ((8192 : ℝ)⁻¹) ^ (j + 1) * twoScale k = s / 4096 := by
        rw [pow_succ', mul_assoc, hwB]; ring
      let A := D.cubeBdry k x (((8192 : ℝ)⁻¹) ^ (j + 1))
      let B := D.cubeBdry k x (((8192 : ℝ)⁻¹) ^ j)
      let Zs :=
        {z ∈ D.net (k + n_step) | D.anc k n_step z = x ∧ (D.cube (k + n_step) z ∩ A).Nonempty}
      have hZf : Zs.Finite :=
        (D.finite_net_inter_ball (k + n_step) x (s / 16 + twoScale k / 16)).subset
          fun z ⟨_, _, y, hyz, hyA⟩ ↦ ⟨‹_›, Metric.mem_ball.mpr <| by
            linarith [dist_triangle z y x, dist_comm y z,
              Metric.mem_ball.mp (D.cube_subset_ball (k + n_step) z hyz),
              Metric.mem_ball.mp (D.cube_subset_ball k x hyA.1)]⟩
      obtain ⟨Z', hZ'sub, hZ'sep, hZ'cov⟩ := exists_maximal_separated_net_ds Zs hs
      have hZ'f := hZf.subset hZ'sub; let F := hZ'f.toFinset
      have hFm {z} (hz : z ∈ F) := hZ'f.mem_toFinset.mp hz
      have h2s_le : 2 * s ≤ twoScale k := by
        rw [hs_def, twoScale_add_nat, h8192, mul_div_assoc', div_le_iff₀ (by positivity)]
        have h1 : (1 : ℝ) ≤ (8192 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith [twoScale_pos k]
      have h2s_diam : ENNReal.ofReal (2 * s) ≤ Metric.ediam E :=
        (ENNReal.ofReal_le_ofReal h2s_le).trans hscale
      have hsd : μ A ≤ ENNReal.ofReal K * μ (B \ A) := by
        refine (measure_mono ?_).trans
          ((measure_biUnion_finset_le F fun z ↦ E ∩ Metric.ball z (2 * s)).trans ?_)
        · intro y hy
          obtain ⟨z₀, ⟨hzn, ha⟩, hyz⟩ := mem_iUnion₂.mp (D.cube_eq_biUnion_desc n_step hx ▸ hy.1)
          obtain ⟨z, hz', _⟩ := hZ'cov z₀ ⟨hzn, ha, y, hyz, hy⟩
          exact mem_iUnion₂.mpr ⟨z, hZ'f.mem_toFinset.mpr hz', D.cube_subset_set k x hy.1,
            Metric.mem_ball.mpr <| by
              linarith [dist_triangle y z₀ z, Metric.mem_ball.mp (D.cube_subset_ball _ z₀ hyz)]⟩
        · refine (Finset.sum_le_sum (g := fun z ↦
              ENNReal.ofReal K * μ (E ∩ Metric.ball z (s / 2048))) fun z hz ↦ ?_).trans ?_
          · have hzE := D.net_subset _ (hZ'sub (hFm hz)).1
            rw [hμ.measure_inter_ball_eq hEm z (2 * s), hμ.measure_inter_ball_eq hEm z (s / 2048)]
            refine (hμ.ball_le hzE (by positivity) h2s_diam).trans ?_
            rw [show C * (2 * s) ^ d = K * (C⁻¹ * (s / 2048) ^ d) by
              dsimp [K]; rw [mul_mul_mul_comm, ← mul_pow,
                show (4096 : ℝ) * (s / 2048) = 2 * s by ring, sq, mul_inv_cancel_right₀ hC.ne'],
              ENNReal.ofReal_mul hK.le]
            gcongr; exact hμ.le_ball hzE (by positivity)
              ((ENNReal.ofReal_le_ofReal (by linarith)).trans h2s_diam)
          · rw [← Finset.mul_sum]; gcongr; refine sum_measure_inter_ball_le_ds hEm
              (fun z₁ h1 z₂ h2 hne ↦ by linarith [hZ'sep z₁ (hFm h1) z₂ (hFm h2) hne])
              fun z hz y ⟨hyE, hyb⟩ ↦ ?_
            obtain ⟨hzn, ha, y₀, hy₀, _, w₀, hw₀, _⟩ := hZ'sub (hFm hz)
            have hyc := D.ball_inter_subset_cube (k + n_step) z hzn
              ⟨hyE, Metric.ball_subset_ball (by linarith) hyb⟩
            refine ⟨⟨ha ▸ D.cube_subset_anc hzn hyc, w₀, hw₀, by
              linarith [dist_triangle y z w₀, dist_triangle_left z w₀ y₀,
                Metric.mem_ball.mp (D.cube_subset_ball _ z hyc),
                Metric.mem_ball.mp (D.cube_subset_ball _ z hy₀)]⟩,
              fun ⟨_, w, hw, _⟩ ↦ ?_⟩
            obtain ⟨x', ⟨hx', hne⟩, hwx'⟩ := mem_iUnion₂.mp hw
            obtain ⟨z', ⟨hz', hza⟩, hwz'⟩ :=
              mem_iUnion₂.mp (D.cube_eq_biUnion_desc n_step hx' ▸ hwx')
            have hzz' : z ≠ z' := fun h1 ↦ hne (show x' = x by rw [← hza, ← h1, ha])
            have hw_ball : w ∈ Metric.ball z ((1 / 1024 : ℝ) * twoScale (k + n_step)) :=
              Metric.mem_ball.mpr <| by
                have h1 : dist w y < s / 4096 := by rw [dist_comm]; linarith
                linarith [dist_triangle w y z, Metric.mem_ball.mp hyb]
            exact Set.disjoint_left.mp
              (D.ball_disjoint_cube_of_ne (k + n_step) z z' hzn hz' hzz') hw_ball hwz'
      have hadd : μ (B \ A) + μ A = μ B := by
        rw [← measure_union disjoint_sdiff_self_left (D.measurableSet_cubeBdry k x _),
          sdiff_union_of_subset (show A ⊆ B from fun _ h ↦
            ⟨h.1, let ⟨w, hw, hd⟩ := h.2; ⟨w, hw, by linarith⟩⟩)]
      refine (?_ : μ A ≤ ENNReal.ofReal q * μ B).trans <| by
        rw [pow_succ', ENNReal.ofReal_mul hq0, mul_assoc]; gcongr
      rw [← ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (1 + K))
        (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (by linarith), show (1 + K) * q = K by dsimp [q]; field_simp,
        ENNReal.ofReal_add zero_le_one hK.le, ENNReal.ofReal_one, add_mul, one_mul, ← hadd, mul_add]
      gcongr
  exact (hpow r).trans (by gcongr)

namespace Cube

variable {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))} {D : DavidSemmesLattice m E}

/-- For any $(d, C)$-ADR measure $\mu$ on $E$, distinct cubes at the same generation have
$\mu$-null intersection. -/
theorem measure_inter_eq_zero {d : ℕ} {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (hμ : IsADRegularMeasureOn d C μ E) {Q₁ Q₂ : D.Cube}
    (hlev : Q₁.level = Q₂.level) (hne : Q₁ ≠ Q₂) : μ (Q₁.carrier ∩ Q₂.carrier) = 0 := by
  have hC := hμ.C_pos; set k : ℤ := Q₁.level
  have hne_c : Q₁.center ≠ Q₂.center := fun h ↦ hne (ext hlev h)
  have h2_eq : Q₂.carrier = D.cube k Q₂.center := by rw [carrier, hlev]
  change μ (D.cube k Q₁.center ∩ Q₂.carrier) = 0; rw [h2_eq]
  have hx₂ : Q₂.center ∈ D.net k := hlev ▸ Q₂.center_mem
  by_cases hdiam0 : Metric.ediam E = 0
  · exact (hne_c (edist_le_zero.mp
      ((Metric.edist_le_ediam_of_mem Q₁.center_mem_set Q₂.center_mem_set).trans_eq hdiam0))).elim
  · obtain ⟨n_ref, hn_ref⟩ :
        ∃ n_ref : ℕ, ENNReal.ofReal (twoScale (k + n_ref)) ≤ Metric.ediam E := by
      by_cases htop : Metric.ediam E = ⊤
      · exact ⟨0, by simp [htop]⟩
      · have hD : 0 < (Metric.ediam E).toReal := ENNReal.toReal_pos hdiam0 htop
        obtain ⟨n_ref, hn_ref⟩ :=
          exists_pow_lt_of_lt_one (div_pos hD (twoScale_pos k)) (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨n_ref, (ENNReal.ofReal_le_ofReal (by
          rw [twoScale_add_nat, div_eq_mul_inv, mul_comm, ← one_div, ← one_div_pow]
          exact ((lt_div_iff₀ (twoScale_pos k)).mp hn_ref).le)).trans_eq
            (ENNReal.ofReal_toReal htop)⟩
    rw [show D.cube k Q₁.center ∩ D.cube k Q₂.center =
        ⋃ y₁ ∈ {y ∈ D.net (k + n_ref) | D.anc k n_ref y = Q₁.center},
          ⋃ y₂ ∈ {y ∈ D.net (k + n_ref) | D.anc k n_ref y = Q₂.center},
            D.cube (k + n_ref) y₁ ∩ D.cube (k + n_ref) y₂ from by
      rw [D.cube_eq_biUnion_desc n_ref Q₁.center_mem, D.cube_eq_biUnion_desc n_ref hx₂]
      ext z; simp only [mem_inter_iff, mem_iUnion, exists_prop]; tauto]
    refine (measure_biUnion_null_iff ((D.countable_net _).mono (sep_subset _ _))).mpr
      fun y₁ ⟨hy₁, ha₁⟩ ↦
        (measure_biUnion_null_iff ((D.countable_net _).mono (sep_subset _ _))).mpr
          fun y₂ ⟨hy₂, ha₂⟩ ↦ ?_
    have hyne : y₁ ≠ y₂ := fun h ↦ hne_c (by rw [← ha₁, h, ha₂])
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]; have hts : 0 < twoScale (k + n_ref) := twoScale_pos _
    have hcube_le : μ (D.cube (k + n_ref) y₁) ≤
        ENNReal.ofReal (C * (twoScale (k + n_ref) / 16) ^ d) := by
      refine (measure_mono (subset_inter (D.cube_subset_set _ y₁)
        (D.cube_subset_ball _ y₁))).trans ?_
      rw [hμ.measure_inter_ball_eq D.measurableSet_set y₁ _]
      exact hμ.ball_le (D.net_subset _ hy₁) (by positivity)
        ((ENNReal.ofReal_le_ofReal (by linarith)).trans hn_ref)
    set M : ℝ := C * (twoScale (k + n_ref) / 16) ^ d + 1; have hM : 0 < M := by positivity
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    obtain ⟨τ, _, _, hbd⟩ := D.exists_boundary_scale hμ (div_pos hε_pos hM)
    rw [← ENNReal.ofReal_coe_nnreal, ← div_mul_cancel₀ (ε : ℝ) hM.ne',
      ENNReal.ofReal_mul (div_pos hε_pos hM).le]
    refine (measure_mono ?_).trans ((hbd (k + n_ref) y₁ hy₁ hn_ref).trans ?_)
    · exact fun z ⟨hz₁, hz₂⟩ ↦ ⟨hz₁, z, mem_iUnion₂.mpr ⟨y₂, ⟨hy₂, hyne.symm⟩, hz₂⟩,
        by rw [dist_self]; positivity⟩
    · gcongr; exact hcube_le.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- Every cube in a David–Semmes lattice on a positive-diameter set has strictly positive
$(d, C)$-ADR measure. -/
theorem measure_pos {d : ℕ} {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (hμ : IsADRegularMeasureOn d C μ E) (hdiam : 0 < Metric.ediam E) (Q : D.Cube) :
    0 < μ Q.carrier := by
  have hC := hμ.C_pos; have hQ := Q.sideLength_pos
  obtain ⟨r₀, hr₀_pos, hr₀_le⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ (1 / 1024 : ℝ) * Q.sideLength ∧
      ENNReal.ofReal r₀ ≤ Metric.ediam E := by
    by_cases htop : Metric.ediam E = ⊤
    · exact ⟨(1 / 1024 : ℝ) * Q.sideLength, by positivity, le_rfl, by simp [htop]⟩
    · have hD : 0 < (Metric.ediam E).toReal := ENNReal.toReal_pos hdiam.ne' htop
      exact ⟨min ((1 / 1024 : ℝ) * Q.sideLength) ((Metric.ediam E).toReal / 2),
        lt_min (by positivity) (half_pos hD), min_le_left _ _,
        (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (half_le_self hD.le))).trans_eq
          (ENNReal.ofReal_toReal htop)⟩
  refine (ENNReal.ofReal_pos.mpr (by positivity : 0 < C⁻¹ * r₀ ^ d)).trans_le
    ((hμ.le_ball Q.center_mem_set hr₀_pos hr₀_le.2).trans ?_)
  rw [← hμ.measure_inter_ball_eq D.measurableSet_set Q.center r₀]
  exact measure_mono ((inter_subset_inter_right E (Metric.ball_subset_ball hr₀_le.1)).trans
    Q.ball_inter_subset_carrier)

/-- Every cube in a David–Semmes lattice has strictly positive measure under any global
`IsADRMeasureWith n C μ E`. -/
theorem measure_pos_of_isADRMeasureWith {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} {D : DavidSemmesLattice (n + 1) E}
    (hμ : IsADRMeasureWith n C μ E) (Q : D.Cube) : 0 < μ Q.carrier := by
  have hC := hμ.C_pos; have hQ := Q.sideLength_pos; refine (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < C⁻¹ * ((1 / 1024 : ℝ) * Q.sideLength) ^ n)).trans_le
      ((hμ.le_ball Q.center_mem_set (by positivity)).trans ?_)
  rw [← hμ.isADRegularMeasureOn.measure_inter_ball_eq D.measurableSet_set Q.center
    ((1 / 1024 : ℝ) * Q.sideLength)]
  exact measure_mono Q.ball_inter_subset_carrier

/-- Two-sided $(d, C)$-ADR measure bounds for every cube $Q$ with
$2 \ell(Q) \le \mathrm{diam}(E)$. -/
theorem measure_bounds {d : ℕ} {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (hμ : IsADRegularMeasureOn d C μ E) (Q : D.Cube)
    (hscale : ENNReal.ofReal (2 * Q.sideLength) ≤ Metric.ediam E) :
    ENNReal.ofReal (C⁻¹ * (1 / 1024 : ℝ) ^ d * Q.sideLength ^ d) ≤ μ Q.carrier ∧
      μ Q.carrier ≤ ENNReal.ofReal (C * (2 : ℝ) ^ d * Q.sideLength ^ d) := by
  have hC := hμ.C_pos; have hQ := Q.sideLength_pos
  have hlo_scale : ENNReal.ofReal ((1 / 1024 : ℝ) * Q.sideLength) ≤ Metric.ediam E :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hscale
  refine ⟨?_, ?_⟩
  · rw [show C⁻¹ * (1 / 1024 : ℝ) ^ d * Q.sideLength ^ d =
        C⁻¹ * ((1 / 1024 : ℝ) * Q.sideLength) ^ d by rw [mul_pow]; ring]
    refine (hμ.le_ball Q.center_mem_set (by positivity) hlo_scale).trans ?_
    rw [← hμ.measure_inter_ball_eq D.measurableSet_set Q.center ((1 / 1024 : ℝ) * Q.sideLength)]
    exact measure_mono Q.ball_inter_subset_carrier
  · rw [show C * (2 : ℝ) ^ d * Q.sideLength ^ d = C * (2 * Q.sideLength) ^ d by rw [mul_pow]; ring]
    exact (measure_mono Q.carrier_subset_ball).trans
      (hμ.ball_le Q.center_mem_set (by positivity) hscale)

/-- Exact measure partition across level-$(R.\mathrm{level} + j)$ descendants of a cube $R$. -/
theorem sum_measure_descendants_level {d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureOn d C μ E)
    (R : D.Cube) (j : ℕ) :
    (∑' Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q.level = R.level + j}, μ Q.val.carrier) =
      μ R.carrier := by classical
  let S : Set (EuclideanSpace ℝ (Fin m)) :=
    {z ∈ D.net (R.level + j) | D.anc R.level j z = R.center}
  have hS_fin : S.Finite := (D.finite_net_inter_ball (R.level + j) R.center _).subset
    fun z ⟨hz_net, hz_anc⟩ ↦ ⟨hz_net, D.cube_subset_ball R.level R.center
      (hz_anc ▸ D.cube_subset_anc hz_net (D.center_mem_cube hz_net))⟩
  let F : Finset (EuclideanSpace ℝ (Fin m)) := hS_fin.toFinset
  have hF_mem {z : EuclideanSpace ℝ (Fin m)} :
      z ∈ F ↔ z ∈ D.net (R.level + j) ∧ D.anc R.level j z = R.center := hS_fin.mem_toFinset
  let e : {Q : D.Cube // Q.IsDescendantOf R ∧ Q.level = R.level + j} ≃ {z // z ∈ F} :=
    { toFun := fun Q ↦ ⟨Q.val.center, hF_mem.mpr ⟨by
        have hQm := Q.val.center_mem; rwa [Q.property.2] at hQm, by
        obtain ⟨j', _, hanc⟩ := isDescendantOf_iff.mp Q.property.1; have hj : j' = j := by omega
        subst hj; exact hanc⟩⟩
      invFun := fun z ↦ ⟨⟨R.level + j, ⟨z.val, (hF_mem.mp z.property).1⟩⟩,
        isDescendantOf_iff.mpr ⟨j, rfl, (hF_mem.mp z.property).2⟩, rfl⟩
      left_inv := fun Q ↦ Subtype.ext (ext Q.property.2.symm rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  calc ∑' Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q.level = R.level + j}, μ Q.val.carrier
      = ∑' z : {z // z ∈ F}, μ (D.cube (R.level + j) z.val) :=
          (e.symm.tsum_eq (fun Q ↦ μ Q.val.carrier)).symm
    _ = ∑ z ∈ F, μ (D.cube (R.level + j) z) := by
          rw [tsum_fintype, Finset.sum_coe_sort F (fun z ↦ μ (D.cube (R.level + j) z))]
    _ = μ (⋃ z ∈ F, D.cube (R.level + j) z) := by
          refine (measure_biUnion_finset₀ ?_ fun z _ ↦
            (D.measurableSet_cube (R.level + j) z).nullMeasurableSet).symm
          exact fun z₁ hz₁ z₂ hz₂ hne ↦ measure_inter_eq_zero hμ
            (Q₁ := ⟨R.level + j, ⟨z₁, (hF_mem.mp hz₁).1⟩⟩)
            (Q₂ := ⟨R.level + j, ⟨z₂, (hF_mem.mp hz₂).1⟩⟩) rfl (fun h ↦ hne (congrArg center h))
    _ = μ R.carrier := by
          congr 1; rw [carrier, D.cube_eq_biUnion_desc j R.center_mem]
          ext y; simp only [mem_iUnion, mem_sep_iff, exists_prop, hF_mem]

end Cube

section CubeMeasureWrappers
variable {m d : ℕ} {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
  {E : Set (EuclideanSpace ℝ (Fin m))}

theorem measure_cube_inter_eq_zero (D : DavidSemmesLattice m E)
    (hμ : IsADRegularMeasureOn d C μ E) {Q₁ Q₂ : D.Cube}
    (hlev : Q₁.level = Q₂.level) (hne : Q₁ ≠ Q₂) :
    μ (Q₁.carrier ∩ Q₂.carrier) = 0 := Cube.measure_inter_eq_zero hμ hlev hne

theorem measure_cube_pos (D : DavidSemmesLattice m E) (hμ : IsADRegularMeasureOn d C μ E)
    (hdiam : 0 < Metric.ediam E) (Q : D.Cube) : 0 < μ Q.carrier := Cube.measure_pos hμ hdiam Q

theorem measure_cube_bounds (D : DavidSemmesLattice m E) (hμ : IsADRegularMeasureOn d C μ E)
    (Q : D.Cube) (hscale : ENNReal.ofReal (2 * Q.sideLength) ≤ Metric.ediam E) :
    ENNReal.ofReal (C⁻¹ * (1 / 1024 : ℝ) ^ d * Q.sideLength ^ d) ≤ μ Q.carrier ∧
      μ Q.carrier ≤ ENNReal.ofReal (C * (2 : ℝ) ^ d * Q.sideLength ^ d) :=
  Cube.measure_bounds hμ Q hscale

theorem sum_measure_descendants_level (D : DavidSemmesLattice m E)
    (hμ : IsADRegularMeasureOn d C μ E) (R : D.Cube) (j : ℕ) :
    (∑' Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q.level = R.level + j}, μ Q.val.carrier) =
      μ R.carrier := Cube.sum_measure_descendants_level hμ R j
end CubeMeasureWrappers

end DavidSemmesLattice

/-! ### Existence of Base-2 David–Semmes Dyadic Lattices via 4-Stuttering -/

private lemma four_stutter_bounds (j : ℤ) :
    (1 / 256 : ℝ) * twoScale j ≤ christScale (j / 4 + 2) ∧
      2 * christScale (j / 4 + 2) ≤ twoScale j / 16 ∧
      (1 / 1024 : ℝ) * twoScale j ≤ christScale (j / 4 + 2) / 4 := by
  set k : ℤ := j / 4; set r : ℤ := j % 4; have hj : 4 * k + r = j := Int.mul_ediv_add_emod j 4
  have hr0 : 0 ≤ r := Int.emod_nonneg j (by norm_num)
  have hr4 : r < 4 := Int.emod_lt_of_pos j (by norm_num)
  rw [christScale_eq_two_zpow, twoScale_def]; refine ⟨?_, ?_, ?_⟩
  · rw [show (1 / 256 : ℝ) = (2 : ℝ) ^ (-(8 : ℤ)) by norm_num, ← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  · rw [show (2 : ℝ) * (2 : ℝ) ^ (-(4 * (k + 2))) =
        (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(4 * (k + 2))) by norm_num,
      ← zpow_add₀ two_ne_zero, div_eq_mul_inv,
      show (16 : ℝ)⁻¹ = (2 : ℝ) ^ (-(4 : ℤ)) by norm_num, ← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  · rw [show (1 / 1024 : ℝ) = (2 : ℝ) ^ (-(10 : ℤ)) by norm_num, ← zpow_add₀ two_ne_zero,
      div_eq_mul_inv, show (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-(2 : ℤ)) by norm_num, ← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by omega)

private lemma ediv_four_succ_lt {j : ℤ} (hr : j % 4 < 3) : (j + 1) / 4 = j / 4 := by
  set k : ℤ := j / 4; set r : ℤ := j % 4; have hj : 4 * k + r = j := Int.mul_ediv_add_emod j 4
  have hr0 : 0 ≤ r := Int.emod_nonneg j (by norm_num)
  rw [← hj, show 4 * k + r + 1 = (r + 1) + 4 * k by ring, Int.add_mul_ediv_left _ _ (by norm_num),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

private lemma ediv_four_succ_eq_three {j : ℤ} (hr : ¬ j % 4 < 3) : (j + 1) / 4 = j / 4 + 1 := by
  set k : ℤ := j / 4; set r : ℤ := j % 4; have hj : 4 * k + r = j := Int.mul_ediv_add_emod j 4
  have hr4 : r < 4 := Int.emod_lt_of_pos j (by norm_num)
  rw [← hj, show 4 * k + r + 1 = 4 * (k + 1) by omega, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Every closed subset $E \subseteq \mathbb{R}^m$ admits a base-2 David–Semmes dyadic cube lattice
`DavidSemmesLattice m E`, constructed by 4-stuttering a Christ dyadic cube tree. -/
theorem exists_davidSemmesLattice {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : IsClosed E) : Nonempty (DavidSemmesLattice m E) := by
  obtain ⟨T⟩ := exists_dyadicCubeTree E
  refine ⟨{
    net := fun j ↦ T.net (j / 4 + 2), net_subset := fun j ↦ T.net_subset (j / 4 + 2)
    net_separated := fun j x y hx hy hne ↦
      (four_stutter_bounds j).1.trans (T.net_separated (j / 4 + 2) x y hx hy hne)
    cube := fun j x ↦ T.cube (j / 4 + 2) x, isClosed_cube := fun _ _ ↦ isClosed_closure
    cube_subset_set := fun j x ↦ T.cube_subset_set hE (j / 4 + 2) x
    cube_subset_ball := fun j x ↦
      (T.cube_subset_ball (j / 4 + 2) x).trans (Metric.ball_subset_ball (four_stutter_bounds j).2.1)
    ball_inter_subset_cube := fun j x hx ↦
      (inter_subset_inter_right E (Metric.ball_subset_ball (four_stutter_bounds j).2.2)).trans
        (T.ball_inter_subset_cube hE hx)
    ball_disjoint_cube_of_ne := fun j x x' hx hx' hne ↦ disjoint_left.mpr fun w hwb hwc ↦
      T.not_mem_cubeExt_of_dist_lt hx
        (Metric.mem_ball.mp (Metric.ball_subset_ball (four_stutter_bounds j).2.2 hwb))
        (mem_iUnion₂.mpr ⟨x', ⟨hx', hne.symm⟩, hwc⟩)
    iUnion_cube_eq := fun j ↦ T.iUnion_cube_eq hE (j / 4 + 2)
    parent := fun j x ↦ if j % 4 < 3 then x else T.parent (j / 4 + 2) x
    parent_mem := fun j x hx ↦ by
      by_cases hr : j % 4 < 3
      · simp only [hr, ↓reduceIte]; rwa [ediv_four_succ_lt hr] at hx
      · simp only [hr, ↓reduceIte]; rw [ediv_four_succ_eq_three hr, add_right_comm] at hx
        exact T.parent_mem (j / 4 + 2) x hx
    cube_subset_parent := fun j x hx ↦ by
      by_cases hr : j % 4 < 3
      · simp only [hr, ↓reduceIte, ediv_four_succ_lt hr, Subset.rfl]
      · simp only [hr, ↓reduceIte]; rw [ediv_four_succ_eq_three hr, add_right_comm] at hx ⊢
        rw [T.cube_eq_biUnion_desc 1 (T.parent_mem (j / 4 + 2) x hx)]
        exact subset_biUnion_of_mem
          ⟨hx, by rw [DyadicCubeTree.anc_succ, DyadicCubeTree.anc_zero, Nat.cast_zero, add_zero]⟩
    cube_eq_biUnion_children := fun j x hx ↦ by
      by_cases hr : j % 4 < 3
      · simp only [hr, ↓reduceIte, ediv_four_succ_lt hr]; ext y
        simp only [mem_iUnion, mem_sep_iff, exists_prop]
        exact ⟨fun hy ↦ ⟨x, ⟨hx, rfl⟩, hy⟩, fun ⟨z, ⟨_, hzx⟩, hy⟩ ↦ hzx ▸ hy⟩
      · simp only [hr, ↓reduceIte, ediv_four_succ_eq_three hr]
        rw [show j / 4 + 1 + 2 = j / 4 + 2 + (1 : ℕ) by omega, T.cube_eq_biUnion_desc 1 hx]
        simp only [DyadicCubeTree.anc_succ, DyadicCubeTree.anc_zero, Nat.cast_zero, add_zero]
    countable_net := fun j ↦ T.countable_net (j / 4 + 2)
    finite_net_inter_ball := fun j p r ↦ T.finite_net_inter_ball (j / 4 + 2) p r }⟩

end DavidSemmesLatticeDef

/-! ### Section 2: Thin-Boundary Cylinder Radius via 1D Vitali Covering -/

section ThinBoundaryCylinder
/-- For any finite Borel measure $\mu_0$ on $\mathbb{R}^{n+1}$ with
$\mu_0(\mathbb{R}^{n+1}) \le M_{\mathrm{tot}}$, center $x_0$, and scale $\ell > 0$, there exists
a horizontal radius $r \in [\frac{5}{8}\ell, \frac{7}{8}\ell]$ such that every $s$-annular
shell around radius $r$ satisfies
$$\mu_0\bigl(\{y \in \mathbb{R}^{n+1} :
  |\lVert y_{\mathrm{init}} - (x_0)_{\mathrm{init}} \rVert - r| \le s\}\bigr) \le
  \frac{200 \, M_{\mathrm{tot}}}{\ell} \, s \qquad (\forall s > 0).$$ -/
theorem exists_thinBoundaryCylinderRadius {n : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} {M_tot : ℝ}
    (hμ₀ : μ₀ Set.univ ≤ ENNReal.ofReal M_tot)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ r ∈ Set.Icc ((5 / 8 : ℝ) * ℓ) ((7 / 8 : ℝ) * ℓ),
      ∀ s : ℝ, 0 < s → μ₀ {y | |dist y.initCoords x₀.initCoords - r| ≤ s} ≤
          ENNReal.ofReal (200 * M_tot / ℓ * s) := by classical
  by_cases hM : M_tot ≤ 0
  · refine ⟨(3 / 4 : ℝ) * ℓ, ⟨by linarith, by linarith⟩, fun s _ ↦ ?_⟩
    rw [measure_mono_null (subset_univ _)
      (le_antisymm (hμ₀.trans_eq (ENNReal.ofReal_of_nonpos hM)) zero_le)]; exact zero_le
  · push Not at hM; by_contra hcon; push Not at hcon
    let I : Set ℝ := Set.Icc ((5 / 8 : ℝ) * ℓ) ((7 / 8 : ℝ) * ℓ)
    have hcon' : ∀ r : ℝ, ∃ s : ℝ, r ∈ I → 0 < s ∧ ENNReal.ofReal (200 * M_tot / ℓ * s) <
        μ₀ {y | |dist y.initCoords x₀.initCoords - r| ≤ s} := fun r ↦
      if hr : r ∈ I then let ⟨s, hs1, hs2⟩ := hcon r hr; ⟨s, fun _ ↦ ⟨hs1, hs2⟩⟩
      else ⟨1, fun h ↦ (hr h).elim⟩
    choose s hs_spec using hcon'
    let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ dist y.initCoords x₀.initCoords
    have hf_meas : Measurable f :=
      (EuclideanSpace.lipschitzWith_initCoords.continuous.dist continuous_const).measurable
    let ν : Measure ℝ := Measure.map f μ₀
    have hν_univ : ν Set.univ ≤ ENNReal.ofReal M_tot := by
      rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ]; exact hμ₀
    let rad : ℝ → ℝ := fun r ↦ 2 * s r
    have hrad_pos : ∀ r ∈ I, 0 < rad r := fun r hr ↦ by dsimp [rad]; linarith [(hs_spec r hr).1]
    have hν_gt : ∀ r ∈ I,
        ENNReal.ofReal ((100 * M_tot / ℓ) * rad r) < ν (Metric.ball r (rad r)) := by
      intro r hr; obtain ⟨_, hgt_r⟩ := hs_spec r hr
      rw [show (100 * M_tot / ℓ) * rad r = 200 * M_tot / ℓ * s r by dsimp [rad]; ring]
      refine hgt_r.trans_le ?_; rw [Measure.map_apply hf_meas measurableSet_ball]
      exact measure_mono fun y (hy : |f y - r| ≤ s r) ↦ by
        rw [mem_preimage, Metric.mem_ball, Real.dist_eq]; dsimp [rad]; linarith
    have hrad_le : ∀ r ∈ I, rad r ≤ ℓ := fun r hr ↦ by
      have hreal : (100 * M_tot / ℓ) * rad r < M_tot := (ENNReal.ofReal_lt_ofReal_iff hM).mp
        ((hν_gt r hr).trans_le ((measure_mono (subset_univ _)).trans hν_univ))
      have hdiv : rad r < M_tot / (100 * M_tot / ℓ) := (lt_div_iff₀' (by positivity)).mpr hreal
      rw [show M_tot / (100 * M_tot / ℓ) = ℓ / 100 by field_simp [hM.ne', hℓ.ne']] at hdiv; linarith
    obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball I id rad ℓ hrad_le 5 (by norm_num)
    simp only [id_eq] at hu_disj hu_cov
    have hu_cnt : u.Countable := by
      have hex : ∀ r : u, ∃ q : ℚ, (q : ℝ) ∈ Metric.ball (r : ℝ) (rad r) := fun r ↦
        Rat.denseRange_cast.exists_mem_open isOpen_ball
          ⟨r.val, Metric.mem_ball_self (hrad_pos r.val (hu_sub r.property))⟩
      let q : u → ℚ := fun r ↦ Classical.choose (hex r)
      have hq : ∀ r : u, (q r : ℝ) ∈ Metric.ball (r : ℝ) (rad r) :=
        fun r ↦ Classical.choose_spec (hex r)
      exact countable_coe_iff.mp (Function.Injective.countable (f := q)
        fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hqq ↦ by_contra fun hne ↦
          Set.disjoint_left.mp (hu_disj hr₁ hr₂ (fun h ↦ hne (Subtype.ext h)))
            (hq ⟨r₁, hr₁⟩) (hqq ▸ hq ⟨r₂, hr₂⟩))
    have hsum_ν : ∑' r : u, ν (Metric.ball (r : ℝ) (rad r)) ≤ ENNReal.ofReal M_tot := by
      rw [← measure_biUnion hu_cnt hu_disj (fun _ _ ↦ measurableSet_ball)]
      exact (measure_mono (subset_univ _)).trans hν_univ
    have hvol_I : ENNReal.ofReal (ℓ / 4) ≤ volume (⋃ r ∈ u, Metric.ball r (5 * rad r)) := by
      rw [← show volume I = ENNReal.ofReal (ℓ / 4) by rw [Real.volume_Icc]; congr 1; ring]
      exact measure_mono fun a ha ↦ let ⟨b, hb, hsub⟩ := hu_cov a ha
        mem_iUnion₂.mpr ⟨b, hb, hsub (Metric.mem_ball_self (hrad_pos a ha))⟩
    have hvol_sum : volume (⋃ r ∈ u, Metric.ball r (5 * rad r)) ≤
        ENNReal.ofReal (ℓ / (10 * M_tot)) * ∑' r : u, ν (Metric.ball (r : ℝ) (rad r)) := by
      refine (measure_biUnion_le volume hu_cnt (fun r ↦ Metric.ball r (5 * rad r))).trans ?_
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun r ↦ ?_; rw [Real.volume_ball]
      have hterm : ENNReal.ofReal (2 * (5 * rad r.val)) ≤
          ENNReal.ofReal (ℓ / (10 * M_tot)) * ENNReal.ofReal ((100 * M_tot / ℓ) * rad r.val) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); field_simp [hM.ne', hℓ.ne']; ring
      exact hterm.trans (mul_le_mul_right (hν_gt r.val (hu_sub r.property)).le _)
    have hcontr : ENNReal.ofReal (ℓ / 4) ≤ ENNReal.ofReal (ℓ / 10) :=
      (hvol_I.trans hvol_sum).trans ((mul_le_mul_right hsum_ν _).trans_eq
        (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hM.ne']))
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcontr]

/-- Corollary of `exists_thinBoundaryCylinderRadius` stated on `Set.Icc (ℓ / 2) ℓ`. -/
theorem exists_thinBoundaryCylinderRadius_Icc {n : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} {M_tot : ℝ}
    (hμ₀ : μ₀ Set.univ ≤ ENNReal.ofReal M_tot)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ r ∈ Set.Icc (ℓ / 2) ℓ,
      ∀ s : ℝ, 0 < s → μ₀ {y | |dist y.initCoords x₀.initCoords - r| ≤ s} ≤
          ENNReal.ofReal (200 * M_tot / ℓ * s) :=
  let ⟨r, hr, hbd⟩ := exists_thinBoundaryCylinderRadius hμ₀ x₀ hℓ
  ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, hbd⟩

/-- Thin-boundary cylinder radius on `closedBall x₀ (3 * ℓ)` for any measure with $n$-dimensional
upper growth `HasUpperGrowth n A μ`. -/
theorem HasUpperGrowth.exists_thinBoundaryCylinderRadius {n : ℕ} {A : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ r ∈ Set.Icc ((5 / 8 : ℝ) * ℓ) ((7 / 8 : ℝ) * ℓ),
      ∀ s : ℝ, 0 < s → μ (Metric.closedBall x₀ (3 * ℓ) ∩
            {y | |dist y.initCoords x₀.initCoords - r| ≤ s}) ≤
          ENNReal.ofReal (200 * A * (4 * ℓ) ^ n / ℓ * s) := by
  have hμ₀ : (μ.restrict (Metric.closedBall x₀ (3 * ℓ))) Set.univ ≤
      ENNReal.ofReal (A * (4 * ℓ) ^ n) := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Metric.closedBall_subset_ball (by linarith))).trans
      (hμ.2 x₀ (4 * ℓ) (by positivity))
  obtain ⟨r, hrI, hr_bd⟩ := MeasureTheory.exists_thinBoundaryCylinderRadius hμ₀ x₀ hℓ
  refine ⟨r, hrI, fun s hs ↦ ?_⟩
  have hmeas : MeasurableSet
      {y : EuclideanSpace ℝ (Fin (n + 1)) | |dist y.initCoords x₀.initCoords - r| ≤ s} :=
    measurableSet_le (continuous_abs.comp
      ((EuclideanSpace.lipschitzWith_initCoords.continuous.dist continuous_const).sub
        continuous_const)).measurable measurable_const
  have hle := hr_bd s hs; rw [Measure.restrict_apply hmeas, inter_comm] at hle
  exact hle.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

/-- Thin-boundary cylinder radius on `closedBall x₀ (3 * ℓ)` for any codimension-one
$(n, C)$-Ahlfors–David regular measure `IsADRMeasureWith n C μ E`. -/
theorem IsADRMeasureWith.exists_thinBoundaryCylinderRadius {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsADRMeasureWith n C μ E)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ r ∈ Set.Icc ((5 / 8 : ℝ) * ℓ) ((7 / 8 : ℝ) * ℓ),
      ∀ s : ℝ, 0 < s → μ (Metric.closedBall x₀ (3 * ℓ) ∩
            {y | |dist y.initCoords x₀.initCoords - r| ≤ s}) ≤
          ENNReal.ofReal (200 * C * (8 * ℓ) ^ n / ℓ * s) := by
  obtain ⟨r, hrI, hr_bd⟩ := hμ.hasUpperGrowth.exists_thinBoundaryCylinderRadius x₀ hℓ
  refine ⟨r, hrI, fun s hs ↦ (hr_bd s hs).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))⟩
  rw [show 200 * (2 ^ n * C) * (4 * ℓ) ^ n / ℓ * s =
      200 * C * (2 ^ n * (4 * ℓ) ^ n) / ℓ * s by ring,
    ← mul_pow, show 2 * (4 * ℓ) = 8 * ℓ by ring]
end ThinBoundaryCylinder

/-! ### Section 3: Discrete Dyadic Wavelet Square-Sum Estimate -/

section WaveletSquareSum
/-- Explicit Schur-test constant in `MeasureTheory.sum_inner_wavelet_sq_le`. -/
noncomputable def waveletSquareSumConst (n : ℕ) (A C₂ C₃ : ℝ) : ℝ :=
  2 * A * C₂ ^ (n + 2) * C₃ ^ 2 *
    (2 * (3 : ℝ) ^ n * (512 * C₂ + 1) ^ (n + 1) + (1024 * C₂ + 1) ^ (n + 1))

theorem waveletSquareSumConst_def (n : ℕ) (A C₂ C₃ : ℝ) : waveletSquareSumConst n A C₂ C₃ =
      2 * A * C₂ ^ (n + 2) * C₃ ^ 2 *
        (2 * (3 : ℝ) ^ n * (512 * C₂ + 1) ^ (n + 1) + (1024 * C₂ + 1) ^ (n + 1)) := rfl
theorem waveletSquareSumConst_nonneg (n : ℕ) {A C₂ C₃ : ℝ} (hA : 0 ≤ A) (hC₂ : 0 ≤ C₂) :
    0 ≤ waveletSquareSumConst n A C₂ C₃ := by unfold waveletSquareSumConst; positivity
theorem waveletSquareSumConst_pos (n : ℕ) {A C₂ C₃ : ℝ}
    (hA : 0 < A) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) :
    0 < waveletSquareSumConst n A C₂ C₃ := by unfold waveletSquareSumConst; positivity

private lemma integrable_ball_indicator_const {n : ℕ} {A : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    (c : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) (M : ℝ) :
    Integrable ((Metric.ball c r).indicator (fun _ ↦ M)) μ := by
  have hA := hμ.1
  have : IsFiniteMeasure (μ.restrict (Metric.ball c r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hμ.2 c r hr).trans_lt ENNReal.ofReal_lt_top⟩
  exact (integrable_indicator_iff measurableSet_ball).mpr (integrable_const M)

private lemma abs_wavelet_le {n : ℕ} {C₂ C₃ : ℝ} (hC₂ : 1 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} {D : DavidSemmesLattice (n + 1) E}
    {ψ : D.Cube → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hsupp : ∀ Q x, ψ Q x ≠ 0 → x ∈ Metric.ball Q.center (C₂ * Q.sideLength))
    (hlip : ∀ Q, LipschitzWith (Real.toNNReal (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1))) (ψ Q))
    (Q : D.Cube) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    |ψ Q x| ≤ 2 * C₂ * C₃ * Q.sideLength ^ (-(n : ℝ) / 2) := by
  set ℓ : ℝ := Q.sideLength; have hℓ : 0 < ℓ := Q.sideLength_pos
  have hL_nn : 0 ≤ C₃ * ℓ ^ (-(n : ℝ) / 2 - 1) := by positivity
  by_cases hx : x ∈ Metric.ball Q.center (C₂ * ℓ)
  · let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    let y : EuclideanSpace ℝ (Fin (n + 1)) := Q.center + (C₂ * ℓ) • e₀
    have hy_dist : dist y Q.center = C₂ * ℓ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one,
        Real.norm_of_nonneg (by positivity)]
    have hψy : ψ Q y = 0 :=
      by_contra fun h ↦ (by rw [Metric.mem_ball, not_lt, hy_dist] : y ∉ _) (hsupp Q y h)
    have hxy : dist x y ≤ 2 * C₂ * ℓ := by
      linarith [dist_triangle x Q.center y, Metric.mem_ball.mp hx,
        show dist Q.center y = C₂ * ℓ by rw [dist_comm, hy_dist]]
    have hlip_xy := (hlip Q).dist_le_mul x y
    rw [Real.dist_eq, hψy, sub_zero, Real.coe_toNNReal _ hL_nn] at hlip_xy
    have hpow : ℓ ^ (-(n : ℝ) / 2 - 1) * ℓ = ℓ ^ (-(n : ℝ) / 2) := by
      rw [show ℓ ^ (-(n : ℝ) / 2 - 1) * ℓ = ℓ ^ (-(n : ℝ) / 2 - 1) * ℓ ^ (1 : ℝ)
        by rw [Real.rpow_one], ← Real.rpow_add hℓ]; congr 1; ring
    exact (hlip_xy.trans (mul_le_mul_of_nonneg_left hxy hL_nn)).trans_eq (by rw [← hpow]; ring)
  · rw [show ψ Q x = 0 from by_contra fun h ↦ hx (hsupp Q x h), abs_zero]; positivity

private lemma wavelet_memLp_and_integrable {n : ℕ} {A C₂ C₃ : ℝ} (hC₂ : 1 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} {D : DavidSemmesLattice (n + 1) E}
    {ψ : D.Cube → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hsupp : ∀ Q x, ψ Q x ≠ 0 → x ∈ Metric.ball Q.center (C₂ * Q.sideLength))
    (hlip : ∀ Q, LipschitzWith (Real.toNNReal (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1))) (ψ Q))
    (Q : D.Cube) : MemLp (ψ Q) 2 μ ∧ Integrable (ψ Q) μ := by
  have hQ := Q.sideLength_pos; set B_Q := Metric.ball Q.center (C₂ * Q.sideLength)
  set M_Q : ℝ := 2 * C₂ * C₃ * Q.sideLength ^ (-(n : ℝ) / 2)
  have hmeas : AEStronglyMeasurable (ψ Q) μ := (hlip Q).continuous.aestronglyMeasurable
  have hr : 0 < C₂ * Q.sideLength := by positivity
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr ?_,
    (integrable_ball_indicator_const hμ Q.center hr M_Q).mono' hmeas (ae_of_all _ fun x ↦ ?_)⟩
  · refine (integrable_ball_indicator_const hμ Q.center hr (M_Q ^ 2)).mono'
      (hmeas.pow 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    by_cases hx : x ∈ B_Q
    · rw [Set.indicator_of_mem hx]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_wavelet_le hC₂ hC₃ hsupp hlip Q x) 2
    · rw [Set.indicator_of_notMem hx, show ψ Q x = 0 from by_contra fun h ↦ hx (hsupp Q x h),
        abs_zero, zero_pow two_ne_zero]
  · rw [Real.norm_eq_abs]; by_cases hx : x ∈ B_Q
    · rw [Set.indicator_of_mem hx]; exact abs_wavelet_le hC₂ hC₃ hsupp hlip Q x
    · rw [Set.indicator_of_notMem hx,
        show ψ Q x = 0 from by_contra fun h ↦ hx (hsupp Q x h), abs_zero]

private lemma abs_integral_wavelet_mul_le_measureReal {n : ℕ} {A C₂ C₃ : ℝ}
    (hC₂ : 1 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} {D : DavidSemmesLattice (n + 1) E}
    {ψ : D.Cube → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hsupp : ∀ Q x, ψ Q x ≠ 0 → x ∈ Metric.ball Q.center (C₂ * Q.sideLength))
    (hcancel : ∀ Q, ∫ x, ψ Q x ∂μ = 0)
    (hlip : ∀ Q, LipschitzWith (Real.toNNReal (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1))) (ψ Q))
    {Q P : D.Cube} (hQP : Q.sideLength ≤ P.sideLength) :
    |∫ x, ψ Q x * ψ P x ∂μ| ≤ if dist Q.center P.center < 2 * C₂ * P.sideLength then
        2 * C₂ ^ 2 * C₃ ^ 2 * P.sideLength ^ (-(n : ℝ) / 2 - 1) *
          Q.sideLength ^ (1 - (n : ℝ) / 2) * μ.real (Metric.ball Q.center (C₂ * Q.sideLength))
      else 0 := by
  have hQ := Q.sideLength_pos; have hP := P.sideLength_pos
  set q : ℝ := Q.sideLength; set p : ℝ := P.sideLength
  by_cases hdist : dist Q.center P.center < 2 * C₂ * p
  · simp only [hdist, ↓reduceIte]
    obtain ⟨hQm2, hQi⟩ := wavelet_memLp_and_integrable hC₂ hC₃ hμ hsupp hlip Q
    obtain ⟨hPm2, _⟩ := wavelet_memLp_and_integrable hC₂ hC₃ hμ hsupp hlip P
    have hmul_int : Integrable (fun x ↦ ψ P x * ψ Q x) μ := hPm2.integrable_mul hQm2
    have hc_int : Integrable (fun x ↦ ψ P Q.center * ψ Q x) μ := hQi.const_mul (ψ P Q.center)
    have heq : ∫ x, ψ Q x * ψ P x ∂μ = ∫ x, (ψ P x - ψ P Q.center) * ψ Q x ∂μ := by
      rw [show ∫ x, ψ Q x * ψ P x ∂μ = ∫ x, ψ P x * ψ Q x ∂μ - ψ P Q.center * ∫ x, ψ Q x ∂μ
        from by simp_rw [mul_comm]; rw [hcancel Q, mul_zero, sub_zero],
        ← integral_const_mul, ← integral_sub hmul_int hc_int]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [heq]; set B_Q := Metric.ball Q.center (C₂ * q)
    set M : ℝ := 2 * C₂ ^ 2 * C₃ ^ 2 * p ^ (-(n : ℝ) / 2 - 1) * q ^ (1 - (n : ℝ) / 2)
    have hdiff_int : Integrable (fun x ↦ (ψ P x - ψ P Q.center) * ψ Q x) μ := by
      rw [show (fun x ↦ (ψ P x - ψ P Q.center) * ψ Q x) =
        fun x ↦ ψ P x * ψ Q x - ψ P Q.center * ψ Q x by ext x; ring]; exact hmul_int.sub hc_int
    have hpt : ∀ x, ‖(ψ P x - ψ P Q.center) * ψ Q x‖ ≤ B_Q.indicator (fun _ ↦ M) x := by
      intro x; rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ B_Q
      · rw [Set.indicator_of_mem hx]
        have hLP_nn : 0 ≤ C₃ * p ^ (-(n : ℝ) / 2 - 1) := by positivity
        have h1 : |ψ P x - ψ P Q.center| ≤ C₃ * p ^ (-(n : ℝ) / 2 - 1) * (C₂ * q) := by
          have h := (hlip P).dist_le_mul x Q.center
          rw [Real.dist_eq, Real.coe_toNNReal _ hLP_nn] at h
          exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hx).le hLP_nn)
        have hqpow : q * q ^ (-(n : ℝ) / 2) = q ^ (1 - (n : ℝ) / 2) := by
          conv_lhs => arg 1; rw [← Real.rpow_one q]
          rw [← Real.rpow_add hQ]; congr 1; ring
        exact (mul_le_mul h1 (abs_wavelet_le hC₂ hC₃ hsupp hlip Q x) (abs_nonneg _)
          (by positivity)).trans_eq (by dsimp [M]; rw [← hqpow]; ring)
      · rw [Set.indicator_of_notMem hx, show ψ Q x = 0 from by_contra fun h ↦ hx (hsupp Q x h),
          abs_zero, mul_zero]
    have hr : 0 < C₂ * q := by positivity
    calc |∫ x, (ψ P x - ψ P Q.center) * ψ Q x ∂μ|
        = ‖∫ x, (ψ P x - ψ P Q.center) * ψ Q x ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖(ψ P x - ψ P Q.center) * ψ Q x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, B_Q.indicator (fun _ ↦ M) x ∂μ :=
          integral_mono hdiff_int.norm (integrable_ball_indicator_const hμ Q.center hr M) hpt
      _ = M * μ.real B_Q := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
  · simp only [hdist, ↓reduceIte]; push Not at hdist
    have h0 : ∀ x, ψ Q x * ψ P x = 0 := fun x ↦ by
      by_cases hxQ : x ∈ Metric.ball Q.center (C₂ * q)
      · have hxP : x ∉ Metric.ball P.center (C₂ * p) := fun hxP ↦ by
          have h1 : dist Q.center x < C₂ * q := dist_comm x Q.center ▸ Metric.mem_ball.mp hxQ
          have h3 : C₂ * q ≤ C₂ * p := mul_le_mul_of_nonneg_left hQP (by positivity)
          linarith [dist_triangle Q.center x P.center, Metric.mem_ball.mp hxP]
        rw [show ψ P x = 0 from by_contra fun h ↦ hxP (hsupp P x h), mul_zero]
      · rw [show ψ Q x = 0 from by_contra fun h ↦ hxQ (hsupp Q x h), zero_mul]
    simp_rw [h0, integral_zero, abs_zero, le_rfl]

/-- Off-diagonal Gram-matrix decay for zero-mean, ball-supported Lipschitz wavelets: if
`Q.sideLength ≤ P.sideLength`, then `|∫ x, ψ Q x * ψ P x ∂μ|` vanishes when
`2 * C₂ * P.sideLength ≤ dist Q.center P.center` and is bounded by
`2 * A * C₂ ^ (n + 2) * C₃ ^ 2 * (Q.sideLength / P.sideLength) ^ ((n : ℝ) / 2 + 1)`
otherwise. -/
theorem abs_integral_wavelet_mul_le {n : ℕ} {A C₂ C₃ : ℝ} (hC₂ : 1 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} {D : DavidSemmesLattice (n + 1) E}
    {ψ : D.Cube → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hsupp : ∀ Q x, ψ Q x ≠ 0 → x ∈ Metric.ball Q.center (C₂ * Q.sideLength))
    (hcancel : ∀ Q, ∫ x, ψ Q x ∂μ = 0)
    (hlip : ∀ Q, LipschitzWith (Real.toNNReal (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1))) (ψ Q))
    {Q P : D.Cube} (hQP : Q.sideLength ≤ P.sideLength) :
    |∫ x, ψ Q x * ψ P x ∂μ| ≤ if dist Q.center P.center < 2 * C₂ * P.sideLength then
        2 * A * C₂ ^ (n + 2) * C₃ ^ 2 * (Q.sideLength / P.sideLength) ^ ((n : ℝ) / 2 + 1)
      else 0 := by
  have hA := hμ.1; have hQ := Q.sideLength_pos; have hP := P.sideLength_pos
  set q : ℝ := Q.sideLength; set p : ℝ := P.sideLength
  have hbase := abs_integral_wavelet_mul_le_measureReal hC₂ hC₃ hμ hsupp hcancel hlip hQP
  by_cases hdist : dist Q.center P.center < 2 * C₂ * p
  · have hdist' : dist Q.center P.center < 2 * C₂ * P.sideLength := hdist
    simp only [hdist, ↓reduceIte]; simp only [hdist', ↓reduceIte] at hbase
    have hμB : μ.real (Metric.ball Q.center (C₂ * q)) ≤ A * (C₂ * q) ^ n := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ A * (C₂ * q) ^ n)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hμ.2 Q.center (C₂ * q) (by positivity))
    refine hbase.trans ((mul_le_mul_of_nonneg_left hμB (by positivity)).trans_eq ?_)
    have hqpow : q ^ (1 - (n : ℝ) / 2) * q ^ (n : ℝ) = q ^ ((n : ℝ) / 2 + 1) := by
      rw [← Real.rpow_add hQ]; congr 1; ring
    have hdiv : (q / p) ^ ((n : ℝ) / 2 + 1) = p ^ (-(n : ℝ) / 2 - 1) * q ^ ((n : ℝ) / 2 + 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow hQ.le (by positivity), Real.inv_rpow hP.le,
        ← Real.rpow_neg hP.le, mul_comm]; congr 2; ring
    rw [mul_pow, ← Real.rpow_natCast q n]
    calc 2 * C₂ ^ 2 * C₃ ^ 2 * p ^ (-(n : ℝ) / 2 - 1) * q ^ (1 - (n : ℝ) / 2) *
          (A * (C₂ ^ n * q ^ (n : ℝ)))
        = 2 * A * (C₂ ^ 2 * C₂ ^ n) * C₃ ^ 2 *
            (p ^ (-(n : ℝ) / 2 - 1) * (q ^ (1 - (n : ℝ) / 2) * q ^ (n : ℝ))) := by ring
      _ = 2 * A * C₂ ^ (n + 2) * C₃ ^ 2 * (q / p) ^ ((n : ℝ) / 2 + 1) := by
          rw [← pow_add, add_comm 2 n, hqpow, hdiv]
  · have hdist' : ¬ dist Q.center P.center < 2 * C₂ * P.sideLength := hdist
    simp only [hdist, ↓reduceIte]; simp only [hdist', ↓reduceIte] at hbase; exact hbase

private lemma sum_measureReal_ball_le {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (F : Finset (EuclideanSpace ℝ (Fin (n + 1))))
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ dist x y)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hUm : MeasurableSet U) (hUfin : μ U ≠ ⊤)
    (hsub : ∀ x ∈ F, Metric.ball x r ⊆ U) :
    ∑ x ∈ F, μ.real (Metric.ball x r) ≤ ((2 * r + δ) / δ) ^ (n + 1) * μ.real U := by classical
  set N_ov : ℝ := ((2 * r + δ) / δ) ^ (n + 1); have hNov_nn : 0 ≤ N_ov := by positivity
  have hpt : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      ∑ x ∈ F, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ≤
        U.indicator (fun _ ↦ ENNReal.ofReal N_ov) y := by
    intro y; by_cases hyU : y ∈ U
    · rw [Set.indicator_of_mem hyU]
      have hsum_ind : ∑ x ∈ F, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) y =
          ((F.filter fun x ↦ y ∈ Metric.ball x r).card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hx : y ∈ Metric.ball x r <;> simp [hx]
      rw [hsum_ind, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (card_le_of_separated_subset_closedBall (x := y) hr hδ
        (fun x hx ↦ by
          rw [Metric.mem_closedBall, dist_comm]
          exact (Metric.mem_ball.mp (Finset.mem_filter.mp hx).2).le)
        (fun x hx z hz hxz ↦ hsep x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1 hxz))
    · rw [Set.indicator_of_notMem hyU]; exact Finset.sum_nonpos fun x hx ↦ by
        simp [show y ∉ Metric.ball x r from fun h ↦ hyU (hsub x hx h)]
  have hlin : ∑ x ∈ F, μ (Metric.ball x r) ≤ ENNReal.ofReal N_ov * μ U := by
    calc ∑ x ∈ F, μ (Metric.ball x r)
        = ∑ x ∈ F, ∫⁻ y, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂μ :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [lintegral_indicator measurableSet_ball, setLIntegral_one]
      _ = ∫⁻ y, ∑ x ∈ F, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂μ :=
            (lintegral_finsetSum' F fun _ _ ↦
              (measurable_const.indicator measurableSet_ball).aemeasurable).symm
      _ ≤ ∫⁻ y, U.indicator (fun _ ↦ ENNReal.ofReal N_ov) y ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal N_ov * μ U := by rw [lintegral_indicator hUm, setLIntegral_const]
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUfin) hlin
  rw [ENNReal.toReal_sum (fun x hx ↦ ((measure_mono (hsub x hx)).trans_lt hUfin.lt_top).ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hNov_nn] at hreal; exact hreal

private lemma sum_geometric_half_le (M : ℕ) : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k ≤ 2 :=
  (Summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans_eq
    (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)

private noncomputable def levelBallFinset {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (D : DavidSemmesLattice m E) (l : ℤ) (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Finset (EuclideanSpace ℝ (Fin m)) := (D.finite_net_inter_ball l c r).toFinset

private lemma mem_levelBallFinset {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} {l : ℤ} {c : EuclideanSpace ℝ (Fin m)} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin m)} : x ∈ levelBallFinset D l c r ↔ x ∈ D.net l ∧ dist x c < r :=
  (D.finite_net_inter_ball l c r).mem_toFinset

private noncomputable def levelBallSum {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (D : DavidSemmesLattice m E) (l : ℤ) (c : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (g : D.Cube → ℝ) : ℝ :=
  ∑ x ∈ (levelBallFinset D l c r).attach, g ⟨l, ⟨x.val, (mem_levelBallFinset.mp x.property).1⟩⟩

private lemma sum_cube_filter_le_sigma {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (D : DavidSemmesLattice m E) (c : EuclideanSpace ℝ (Fin m)) (K : Finset D.Cube)
    (P_pred : D.Cube → Prop) [DecidablePred P_pred]
    (idx : D.Cube → ℕ) (lvl : ℕ → ℤ) (rad : ℕ → ℝ)
    (hidx_lvl : ∀ P ∈ K, P_pred P → P.level = lvl (idx P))
    (g : D.Cube → ℝ) (hg_nn : ∀ P, 0 ≤ g P)
    (hg_zero : ∀ P ∈ K, P_pred P → ¬ dist P.center c < rad (idx P) → g P = 0) :
    ∑ P ∈ K.filter P_pred, g P ≤ ∑ k ∈ Finset.range (((K.filter P_pred).image idx).sup id + 1),
        levelBallSum D (lvl k) c (rad k) g := by classical
  let K0 := K.filter P_pred; let M : ℕ := (K0.image idx).sup id + 1
  let K' := K0.filter (fun P ↦ P.center ∈ levelBallFinset D (lvl (idx P)) c (rad (idx P)))
  have hK_eq : ∑ P ∈ K0, g P = ∑ P ∈ K', g P := by
    refine (Finset.sum_filter_of_ne fun P hP hgne ↦ ?_).symm
    obtain ⟨hPK, hPp⟩ := Finset.mem_filter.mp hP
    exact mem_levelBallFinset.mpr ⟨(hidx_lvl P hPK hPp) ▸ P.center_mem,
      by_contra fun hd ↦ hgne (hg_zero P hPK hPp hd)⟩
  let T := (Finset.range M).sigma (fun k ↦ levelBallFinset D (lvl k) c (rad k))
  let φ : D.Cube → Σ k : ℕ, EuclideanSpace ℝ (Fin m) := fun P ↦ ⟨idx P, P.center⟩
  let G : (Σ k : ℕ, EuclideanSpace ℝ (Fin m)) → ℝ := fun p ↦
    if h : p.2 ∈ levelBallFinset D (lvl p.1) c (rad p.1) then
      g ⟨lvl p.1, ⟨p.2, (mem_levelBallFinset.mp h).1⟩⟩
    else 0
  have hG_nn : ∀ p, 0 ≤ G p := fun p ↦ by
    by_cases h : p.2 ∈ levelBallFinset D (lvl p.1) c (rad p.1)
    · dsimp [G]; rw [dite_eq_left h]; exact hg_nn _
    · dsimp [G]; rw [dite_eq_right h]
  have hφ_maps : Finset.image φ K' ⊆ T := Finset.image_subset_iff.mpr fun P hP ↦ by
    have hP1 := Finset.mem_filter.mp hP; exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hP1.1))), hP1.2⟩
  have hφ_inj : Set.InjOn φ (K' : Set D.Cube) := fun P₁ hP₁ P₂ hP₂ h_eq ↦ by
    have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hP₁).1
    have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hP₂).1
    exact DavidSemmesLattice.Cube.ext ((hidx_lvl P₁ h1.1 h1.2).trans
      ((congrArg lvl (congrArg Sigma.fst h_eq)).trans (hidx_lvl P₂ h2.1 h2.2).symm))
      (eq_of_heq (Sigma.ext_iff.mp h_eq).2)
  have hφ_eq : ∀ P ∈ K', G (φ P) = g P := fun P hP ↦ by
    have hP1 := Finset.mem_filter.mp hP; have h1 := Finset.mem_filter.mp hP1.1
    have hP_eq : (⟨lvl (idx P), ⟨P.center, (mem_levelBallFinset.mp hP1.2).1⟩⟩ : D.Cube) = P :=
      DavidSemmesLattice.Cube.ext (hidx_lvl P h1.1 h1.2).symm rfl
    dsimp [G, φ]; rw [dite_eq_left hP1.2, hP_eq]
  calc ∑ P ∈ K0, g P = ∑ P ∈ K', g P := hK_eq
    _ ≤ ∑ p ∈ T, G p := Finset.sum_le_sum_of_injOn φ hφ_inj hφ_maps
          (fun P hP ↦ (hφ_eq P hP).ge) (fun p _ _ ↦ hG_nn p)
    _ = ∑ k ∈ Finset.range M, ∑ x ∈ levelBallFinset D (lvl k) c (rad k), G ⟨k, x⟩ :=
        Finset.sum_sigma (Finset.range M) _ G
    _ = ∑ k ∈ Finset.range M, levelBallSum D (lvl k) c (rad k) g := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_attach (levelBallFinset D (lvl k) c (rad k)) (fun x ↦ G ⟨k, x⟩)]
        exact Finset.sum_congr rfl fun x _ ↦ dite_eq_left x.property

private lemma rpow_wavelet_scale_hi {n : ℕ} {q l : ℝ} (hq : 0 < q) (hl : 0 < l) :
    q ^ (-(n : ℝ) / 2 - 1) * l ^ (1 - (n : ℝ) / 2) * (l / q) ^ ((n : ℝ) / 2) =
      q ^ (-(n : ℝ) - 1) * l := by
  rw [div_eq_mul_inv l q, Real.mul_rpow hl.le (by positivity), Real.inv_rpow hq.le,
    ← Real.rpow_neg hq.le, show q ^ (-(n : ℝ) / 2 - 1) * l ^ (1 - (n : ℝ) / 2) *
        (l ^ ((n : ℝ) / 2) * q ^ (-((n : ℝ) / 2))) =
      (q ^ (-(n : ℝ) / 2 - 1) * q ^ (-((n : ℝ) / 2))) *
        (l ^ (1 - (n : ℝ) / 2) * l ^ ((n : ℝ) / 2)) by ring,
    ← Real.rpow_add hq, ← Real.rpow_add hl, show (-(n : ℝ) / 2 - 1 + -((n : ℝ) / 2)) =
      -(n : ℝ) - 1 by ring, show (1 - (n : ℝ) / 2 + (n : ℝ) / 2) = 1 by ring, Real.rpow_one]

private lemma rpow_wavelet_scale_lo {n k : ℕ} {q l : ℝ} (hq : 0 < q)
    (hl_eq : l = q * (2 : ℝ) ^ (k + 1)) :
    (q / l) ^ ((n : ℝ) / 2 + 1) * (l / q) ^ ((n : ℝ) / 2) = (1 / 2 : ℝ) ^ (k + 1) := by
  have hdiv1 : q / l = (1 / 2 : ℝ) ^ (k + 1) := by
    rw [hl_eq, div_mul_eq_div_div, div_self hq.ne', one_div, ← inv_pow, ← one_div]
  have hdiv2 : l / q = (2 : ℝ) ^ (k + 1) := by rw [hl_eq, mul_div_cancel_left₀ _ hq.ne']
  rw [hdiv1, hdiv2, Real.rpow_add (by positivity), Real.rpow_one,
    show ((1 / 2 : ℝ) ^ (k + 1)) ^ ((n : ℝ) / 2) * (1 / 2 : ℝ) ^ (k + 1) *
        ((2 : ℝ) ^ (k + 1)) ^ ((n : ℝ) / 2) =
      (((1 / 2 : ℝ) ^ (k + 1)) ^ ((n : ℝ) / 2) * ((2 : ℝ) ^ (k + 1)) ^ ((n : ℝ) / 2)) *
        (1 / 2 : ℝ) ^ (k + 1) by ring, ← Real.mul_rpow (by positivity) (by positivity),
    show (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 by rw [← mul_pow]; norm_num,
    Real.one_rpow, one_mul]

private lemma abs_integral_wavelet_mul_measureReal_uncond {n : ℕ} {A C₂ C₃ : ℝ}
    (hC₂ : 1 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} {D : DavidSemmesLattice (n + 1) E}
    {ψ : D.Cube → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hsupp : ∀ Q x, ψ Q x ≠ 0 → x ∈ Metric.ball Q.center (C₂ * Q.sideLength))
    (hcancel : ∀ Q, ∫ x, ψ Q x ∂μ = 0)
    (hlip : ∀ Q, LipschitzWith (Real.toNNReal (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1))) (ψ Q))
    {Q P : D.Cube} (hQP : Q.sideLength ≤ P.sideLength) :
    |∫ x, ψ Q x * ψ P x ∂μ| ≤
      2 * C₂ ^ 2 * C₃ ^ 2 * P.sideLength ^ (-(n : ℝ) / 2 - 1) * Q.sideLength ^ (1 - (n : ℝ) / 2) *
        μ.real (Metric.ball Q.center (C₂ * Q.sideLength)) := by
  have hbase := abs_integral_wavelet_mul_le_measureReal hC₂ hC₃ hμ hsupp hcancel hlip hQP
  have hQ := Q.sideLength_pos; have hP := P.sideLength_pos
  by_cases hd : dist Q.center P.center < 2 * C₂ * P.sideLength
  · rwa [ite_eq_left hd] at hbase
  · rw [ite_eq_right hd] at hbase; exact hbase.trans (by positivity)

private lemma abs_integral_wavelet_mul_uncond {n : ℕ} {A C₂ C₃ : ℝ}
    (hC₂ : 1 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} {D : DavidSemmesLattice (n + 1) E}
    {ψ : D.Cube → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hsupp : ∀ Q x, ψ Q x ≠ 0 → x ∈ Metric.ball Q.center (C₂ * Q.sideLength))
    (hcancel : ∀ Q, ∫ x, ψ Q x ∂μ = 0)
    (hlip : ∀ Q, LipschitzWith (Real.toNNReal (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1))) (ψ Q))
    {Q P : D.Cube} (hQP : Q.sideLength ≤ P.sideLength) :
    |∫ x, ψ Q x * ψ P x ∂μ| ≤
      2 * A * C₂ ^ (n + 2) * C₃ ^ 2 * (Q.sideLength / P.sideLength) ^ ((n : ℝ) / 2 + 1) := by
  have hbase := abs_integral_wavelet_mul_le hC₂ hC₃ hμ hsupp hcancel hlip hQP
  have hA := hμ.1; have hQ := Q.sideLength_pos; have hP := P.sideLength_pos
  by_cases hd : dist Q.center P.center < 2 * C₂ * P.sideLength
  · rwa [ite_eq_left hd] at hbase
  · rw [ite_eq_right hd] at hbase; exact hbase.trans (by positivity)

/-- Schur row-sum bound for the wavelet Gram matrix over any finite cube family `K : Finset D.Cube`
with scale weight `w(P) = P.sideLength ^ (n / 2)`. -/
theorem sum_abs_integral_wavelet_mul_le {n : ℕ} {A C₂ C₃ : ℝ} (hC₂ : 1 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} {D : DavidSemmesLattice (n + 1) E}
    {ψ : D.Cube → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hsupp : ∀ Q x, ψ Q x ≠ 0 → x ∈ Metric.ball Q.center (C₂ * Q.sideLength))
    (hcancel : ∀ Q, ∫ x, ψ Q x ∂μ = 0)
    (hlip : ∀ Q, LipschitzWith (Real.toNNReal (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1))) (ψ Q))
    (Q : D.Cube) (K : Finset D.Cube) :
    ∑ P ∈ K, |∫ x, ψ Q x * ψ P x ∂μ| * (P.sideLength / Q.sideLength) ^ ((n : ℝ) / 2) ≤
      waveletSquareSumConst n A C₂ C₃ := by classical
  have hA := hμ.1; have hQ := Q.sideLength_pos; set q : ℝ := Q.sideLength with hq_def
  let g : D.Cube → ℝ := fun P ↦ |∫ x, ψ Q x * ψ P x ∂μ| * (P.sideLength / q) ^ ((n : ℝ) / 2)
  have hg_nn : ∀ P, 0 ≤ g P := fun P ↦ mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (div_nonneg P.sideLength_nonneg Q.sideLength_nonneg) _)
  set C_hi : ℝ := 2 * A * C₂ ^ (n + 2) * C₃ ^ 2 * (3 : ℝ) ^ n * (512 * C₂ + 1) ^ (n + 1)
  have hhi_le : ∑ P ∈ K.filter (fun P ↦ Q.level ≤ P.level), g P ≤ 2 * C_hi := by
    have hsig := sum_cube_filter_le_sigma D Q.center K (fun P ↦ Q.level ≤ P.level)
      (fun P ↦ (P.level - Q.level).toNat) (fun k ↦ Q.level + k)
      (fun _ ↦ 2 * C₂ * q) (fun P _ hlev ↦ by omega) g hg_nn fun P _ hlev hnot ↦ by
        have hint0 := abs_integral_wavelet_mul_le hC₂ hC₃ hμ hsupp hcancel hlip (twoScale_anti hlev)
        rw [ite_eq_right (fun hd ↦ (hnot hd).elim)] at hint0
        have hint_eq0 : |∫ x, ψ Q x * ψ P x ∂μ| = 0 := by
          simpa only [mul_comm] using le_antisymm hint0 (abs_nonneg _)
        rw [show g P = |∫ x, ψ Q x * ψ P x ∂μ| * (P.sideLength / q) ^ ((n : ℝ) / 2) from rfl,
          hint_eq0, zero_mul]
    have hlevel_le : ∀ k : ℕ,
        levelBallSum D (Q.level + k) Q.center (2 * C₂ * q) g ≤ C_hi * (1 / 2 : ℝ) ^ k := fun k ↦ by
      set F_k := levelBallFinset D (Q.level + k) Q.center (2 * C₂ * q)
      set ℓ_k : ℝ := twoScale (Q.level + k); have hℓk_pos : 0 < ℓ_k := twoScale_pos _
      have hℓk_eq : ℓ_k = q * (1 / 2 : ℝ) ^ k := by
        rw [show ℓ_k = twoScale (Q.level + k) from rfl, twoScale_add_nat,
          show q = twoScale Q.level from rfl, div_eq_mul_inv, ← inv_pow, ← one_div]
      have hℓk_le : ℓ_k ≤ q := twoScale_anti (by omega)
      have hterm : ∀ x ∈ F_k.attach, g ⟨Q.level +
          k, ⟨x.val, (mem_levelBallFinset.mp x.property).1⟩⟩ ≤
          (2 * C₂ ^ 2 * C₃ ^ 2 * q ^ (-(n : ℝ) - 1) * ℓ_k) *
            μ.real (Metric.ball x.val (C₂ * ℓ_k)) := fun x _ ↦ by
        let P : D.Cube := ⟨Q.level + k, ⟨x.val, (mem_levelBallFinset.mp x.property).1⟩⟩
        have hP_side : P.sideLength = ℓ_k := rfl; have hP_ctr : P.center = x.val := rfl
        have habs := abs_integral_wavelet_mul_measureReal_uncond hC₂ hC₃ hμ hsupp hcancel hlip
          (hP_side ▸ hℓk_le)
        change |∫ y, ψ Q y * ψ P y ∂μ| * (P.sideLength / q) ^ ((n : ℝ) / 2) ≤ _
        rw [show |∫ y, ψ Q y * ψ P y ∂μ| = |∫ y, ψ P y * ψ Q y ∂μ| by simp_rw [mul_comm]]
        rw [hP_side] at habs ⊢; rw [hP_ctr] at habs
        refine (mul_le_mul_of_nonneg_right habs (by positivity)).trans_eq ?_
        rw [show 2 * C₂ ^ 2 * C₃ ^ 2 * q ^ (-(n : ℝ) / 2 - 1) * ℓ_k ^ (1 - (n : ℝ) / 2) *
              μ.real (Metric.ball x.val (C₂ * ℓ_k)) * (ℓ_k / q) ^ ((n : ℝ) / 2) =
            2 * C₂ ^ 2 * C₃ ^ 2 * (q ^ (-(n : ℝ) / 2 - 1) * ℓ_k ^ (1 - (n : ℝ) / 2) *
              (ℓ_k / q) ^ ((n : ℝ) / 2)) * μ.real (Metric.ball x.val (C₂ * ℓ_k)) by ring,
          rpow_wavelet_scale_hi hQ hℓk_pos]; ring
      have hUfin : μ (Metric.ball Q.center (3 * C₂ * q)) ≠ ⊤ :=
        ((hμ.2 Q.center (3 * C₂ * q) (by positivity)).trans_lt ENNReal.ofReal_lt_top).ne
      have hov := sum_measureReal_ball_le F_k (by positivity : 0 < C₂ * ℓ_k)
        (mul_pos (by norm_num) hℓk_pos) (fun x hx y hy hxy ↦ D.net_separated (Q.level + k) x y
          (mem_levelBallFinset.mp hx).1 (mem_levelBallFinset.mp hy).1 hxy)
        measurableSet_ball hUfin fun x hx y hy ↦ Metric.mem_ball.mpr <| by
          have h3 : C₂ * ℓ_k ≤ C₂ * q := mul_le_mul_of_nonneg_left hℓk_le (by positivity)
          have hx2 := (mem_levelBallFinset.mp hx).2
          linarith [dist_triangle y x Q.center, Metric.mem_ball.mp hy]
      have hμU : μ.real (Metric.ball Q.center (3 * C₂ * q)) ≤ A * (3 * C₂ * q) ^ n := by
        rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ A * (3 * C₂ * q) ^ n)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hμ.2 Q.center (3 * C₂ * q) (by positivity))
      rw [show (2 * (C₂ * ℓ_k) + (1 / 256 : ℝ) * ℓ_k) / ((1 / 256 : ℝ) * ℓ_k) =
        512 * C₂ + 1 by field_simp [hℓk_pos.ne']; ring] at hov
      have hq_cancel : q ^ (-(n : ℝ) - 1) * ℓ_k * q ^ n = (1 / 2 : ℝ) ^ k := by
        rw [hℓk_eq, ← Real.rpow_natCast q n,
          show q ^ (-(n : ℝ) - 1) * (q * (1 / 2 : ℝ) ^ k) * q ^ (n : ℝ) =
            (q ^ (-(n : ℝ) - 1) * q ^ (1 : ℝ) * q ^ (n : ℝ)) * (1 / 2 : ℝ) ^ k
            by rw [Real.rpow_one]; ring, ← Real.rpow_add hQ, ← Real.rpow_add hQ,
          show (-(n : ℝ) - 1 + 1 + (n : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_attach F_k (fun x ↦ _ * μ.real (Metric.ball x (C₂ * ℓ_k))), ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left
        (hov.trans (mul_le_mul_of_nonneg_left hμU (by positivity))) (by positivity)).trans_eq ?_
      rw [mul_pow, mul_pow, show (2 * C₂ ^ 2 * C₃ ^ 2 * q ^ (-(n : ℝ) - 1) * ℓ_k) *
          ((512 * C₂ + 1) ^ (n + 1) * (A * ((3 : ℝ) ^ n * C₂ ^ n * q ^ n))) =
        2 * A * (C₂ ^ 2 * C₂ ^ n) * C₃ ^ 2 * (3 : ℝ) ^ n * (512 * C₂ + 1) ^ (n + 1) *
          (q ^ (-(n : ℝ) - 1) * ℓ_k * q ^ n) by ring, ← pow_add, add_comm 2 n, hq_cancel]
    refine hsig.trans ((Finset.sum_le_sum fun k _ ↦ hlevel_le k).trans ?_)
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (sum_geometric_half_le _) (by positivity)
  set C_lo : ℝ := 2 * A * C₂ ^ (n + 2) * C₃ ^ 2 * (1024 * C₂ + 1) ^ (n + 1)
  have hlo_le : ∑ P ∈ K.filter (fun P ↦ ¬ Q.level ≤ P.level), g P ≤ C_lo := by
    have hsig := sum_cube_filter_le_sigma D Q.center K (fun P ↦ ¬ Q.level ≤ P.level)
      (fun P ↦ (Q.level - P.level - 1).toNat) (fun k ↦ Q.level - (k + 1 : ℕ))
      (fun k ↦ 2 * C₂ * twoScale (Q.level - (k + 1 : ℕ)))
      (fun P _ hnot_le ↦ by omega) g hg_nn fun P _ hnot_le hnot_ball ↦ by
        have hlt : P.level < Q.level := lt_of_not_ge hnot_le
        have hnot_ball' : ¬ dist Q.center P.center < 2 * C₂ * P.sideLength := fun hd ↦ hnot_ball <|
          by rw [dist_comm, show Q.level - (((Q.level - P.level - 1).toNat + 1 : ℕ) : ℤ) =
              P.level by omega]; exact hd
        have hint0 :=
          abs_integral_wavelet_mul_le hC₂ hC₃ hμ hsupp hcancel hlip (twoScale_anti hlt.le)
        rw [ite_eq_right hnot_ball'] at hint0
        rw [show g P = |∫ x, ψ Q x * ψ P x ∂μ| * (P.sideLength / q) ^ ((n : ℝ) / 2) from rfl,
          le_antisymm hint0 (abs_nonneg _), zero_mul]
    have hlevel_le : ∀ k : ℕ, levelBallSum D (Q.level - (k + 1 : ℕ)) Q.center
        (2 * C₂ * twoScale (Q.level - (k + 1 : ℕ))) g ≤ C_lo * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
      set l_k : ℤ := Q.level - (k + 1 : ℕ); set ℓ_k : ℝ := twoScale l_k
      set F_k := levelBallFinset D l_k Q.center (2 * C₂ * ℓ_k)
      have hℓk_pos : 0 < ℓ_k := twoScale_pos _
      have hℓk_eq : ℓ_k = q * (2 : ℝ) ^ (k + 1) := by
        rw [show ℓ_k = twoScale l_k from rfl, twoScale_sub_nat, show q = twoScale Q.level from rfl]
      have hterm : ∀ x ∈ F_k.attach, g ⟨l_k, ⟨x.val, (mem_levelBallFinset.mp x.property).1⟩⟩ ≤
          2 * A * C₂ ^ (n + 2) * C₃ ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := fun x _ ↦ by
        let P : D.Cube := ⟨l_k, ⟨x.val, (mem_levelBallFinset.mp x.property).1⟩⟩
        have hP_side : P.sideLength = ℓ_k := rfl; have hP_lev : P.level = l_k := rfl
        have habs := abs_integral_wavelet_mul_uncond hC₂ hC₃ hμ hsupp hcancel hlip
          (twoScale_anti (by omega : P.level ≤ Q.level))
        change |∫ y, ψ Q y * ψ P y ∂μ| * (P.sideLength / q) ^ ((n : ℝ) / 2) ≤ _
        rw [hP_side] at habs ⊢
        exact (mul_le_mul_of_nonneg_right habs (by positivity)).trans_eq
          (by rw [mul_assoc, rpow_wavelet_scale_lo hQ hℓk_eq])
      have hcard : ((F_k).card : ℝ) ≤ (1024 * C₂ + 1) ^ (n + 1) := by
        have h := card_le_of_separated_subset_closedBall (x := Q.center)
          (by positivity : 0 < 2 * C₂ * ℓ_k) (mul_pos (by norm_num) hℓk_pos)
          (fun x hx ↦ Metric.mem_closedBall.mpr (mem_levelBallFinset.mp hx).2.le)
          (fun x hx y hy hxy ↦ D.net_separated l_k x y
            (mem_levelBallFinset.mp hx).1 (mem_levelBallFinset.mp hy).1 hxy)
        refine h.trans_eq ?_; congr 1; field_simp [hℓk_pos.ne']; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
    refine hsig.trans ((Finset.sum_le_sum fun k _ ↦ hlevel_le k).trans ?_)
    let M_lo : ℕ := ((K.filter (fun P ↦ ¬ Q.level ≤ P.level)).image
      (fun P ↦ (Q.level - P.level - 1).toNat)).sup id + 1
    rw [show ∑ k ∈ Finset.range M_lo, C_lo * (1 / 2 : ℝ) ^ (k + 1) =
        C_lo * (1 / 2 : ℝ) * ∑ k ∈ Finset.range M_lo, (1 / 2 : ℝ) ^ k from by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ']; ring]
    exact (mul_le_mul_of_nonneg_left (sum_geometric_half_le _) (by positivity)).trans_eq (by ring)
  calc ∑ P ∈ K, g P = ∑ P ∈ K.filter (fun P ↦ Q.level ≤ P.level), g P +
          ∑ P ∈ K.filter (fun P ↦ ¬ Q.level ≤ P.level), g P :=
          (Finset.sum_filter_add_sum_filter_not K (fun P ↦ Q.level ≤ P.level) g).symm
    _ ≤ 2 * C_hi + C_lo := add_le_add hhi_le hlo_le
    _ = waveletSquareSumConst n A C₂ C₃ := by dsimp [C_hi, C_lo, waveletSquareSumConst]; ring

/-- Infinite-series Schur row-sum bound for the wavelet Gram matrix across all `P : D.Cube`. -/
theorem tsum_abs_integral_wavelet_mul_le {n : ℕ} {A C₂ C₃ : ℝ} (hC₂ : 1 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} {D : DavidSemmesLattice (n + 1) E}
    {ψ : D.Cube → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hsupp : ∀ Q x, ψ Q x ≠ 0 → x ∈ Metric.ball Q.center (C₂ * Q.sideLength))
    (hcancel : ∀ Q, ∫ x, ψ Q x ∂μ = 0)
    (hlip : ∀ Q, LipschitzWith (Real.toNNReal (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1))) (ψ Q))
    (Q : D.Cube) :
    ∑' P : D.Cube, |∫ x, ψ Q x * ψ P x ∂μ| * (P.sideLength / Q.sideLength) ^ ((n : ℝ) / 2) ≤
      waveletSquareSumConst n A C₂ C₃ := Real.tsum_le_of_sum_le (fun P ↦ mul_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (div_nonneg P.sideLength_nonneg Q.sideLength_nonneg) _))
    (sum_abs_integral_wavelet_mul_le hC₂ hC₃ hμ hsupp hcancel hlip Q)

/-- Discrete dyadic wavelet square-sum estimate: for any zero-mean, ball-supported,
scale-normalized Lipschitz wavelet family `ψ` on a base-2 David–Semmes lattice `D` and any
`f ∈ L²(μ)` where `μ` has $n$-dimensional upper growth `A`,
$$\sum_{Q \in \mathcal{D}} \left(\int f(x)\,\psi_Q(x)\,d\mu(x)\right)^2
  \le C_w(n, A, C_2, C_3) \int f(x)^2\,d\mu(x).$$ -/
theorem sum_inner_wavelet_sq_le {n : ℕ} {A C₂ C₃ : ℝ} (hC₂ : 1 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} {D : DavidSemmesLattice (n + 1) E}
    {ψ : D.Cube → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hsupp : ∀ Q x, ψ Q x ≠ 0 → x ∈ Metric.ball Q.center (C₂ * Q.sideLength))
    (hcancel : ∀ Q, ∫ x, ψ Q x ∂μ = 0)
    (hlip : ∀ Q, LipschitzWith (Real.toNNReal (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1))) (ψ Q))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : MemLp f 2 μ) :
    ∑' Q : D.Cube, (∫ x, f x * ψ Q x ∂μ) ^ 2 ≤
      waveletSquareSumConst n A C₂ C₃ * ∫ x, f x ^ 2 ∂μ := by
  have hA := hμ.1
  have hCw_nn : 0 ≤ waveletSquareSumConst n A C₂ C₃ :=
    waveletSquareSumConst_nonneg n hA.le (by positivity)
  refine Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun F ↦ ?_
  let a := fun Q : D.Cube ↦ ∫ x, f x * ψ Q x ∂μ
  let w := fun Q : D.Cube ↦ Q.sideLength ^ ((n : ℝ) / 2)
  have hw_pos : ∀ Q : D.Cube, 0 < w Q := fun Q ↦ Real.rpow_pos_of_pos Q.sideLength_pos _
  set S : ℝ := ∑ Q ∈ F, a Q ^ 2
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ S) with hS0 | hS_pos
  · change (∑ Q ∈ F, a Q ^ 2) ≤ _
    rw [← hS0]; exact mul_nonneg hCw_nn (integral_nonneg fun _ ↦ sq_nonneg _)
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ ∑ Q ∈ F, a Q * ψ Q x
  have hψ2 : ∀ Q : D.Cube, MemLp (ψ Q) 2 μ := fun Q ↦
    (wavelet_memLp_and_integrable hC₂ hC₃ hμ hsupp hlip Q).1
  have hg_mem2 : MemLp g 2 μ := by
    have hsum := memLp_finsetSum F fun Q _ ↦ (hψ2 Q).const_mul (a Q)
    simpa only [g, Finset.sum_apply] using hsum
  have hfg_eq : ∫ x, f x * g x ∂μ = S := by
    have hmul_sum : (fun x ↦ f x * g x) = fun x ↦ ∑ Q ∈ F, a Q * (f x * ψ Q x) := by
      ext x; dsimp [g]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Q _ ↦ by ring
    have hint : ∀ Q ∈ F, Integrable (fun x ↦ a Q * (f x * ψ Q x)) μ := fun Q _ ↦
      (hf.integrable_mul (hψ2 Q)).const_mul (a Q)
    rw [hmul_sum, integral_finsetSum F hint]
    exact Finset.sum_congr rfl fun Q _ ↦ by rw [integral_const_mul, sq]
  have hcs : S ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) :=
    hfg_eq ▸ integral_mul_sq_le_mul hf hg_mem2
  have hg2_expand : ∫ x, g x ^ 2 ∂μ = ∑ Q ∈ F, ∑ P ∈ F, (a Q * a P) * ∫ x, ψ Q x * ψ P x ∂μ := by
    have hint_pair : ∀ Q ∈ F, ∀ P ∈ F, Integrable (fun x ↦ (a Q * a P) * (ψ Q x * ψ P x)) μ :=
      fun Q _ P _ ↦ ((hψ2 Q).integrable_mul (hψ2 P)).const_mul (a Q * a P)
    rw [show (fun x ↦ g x ^ 2) = fun x ↦ ∑ Q ∈ F, ∑ P ∈ F, (a Q * a P) * (ψ Q x * ψ P x) by
        ext x; simp only [g, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun P _ ↦ by ring,
      integral_finsetSum F fun Q hQ ↦ integrable_finsetSum F (hint_pair Q hQ)]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_; rw [integral_finsetSum F (hint_pair Q hQ)]
    exact Finset.sum_congr rfl fun P _ ↦ integral_const_mul _ _
  let G : D.Cube → D.Cube → ℝ := fun Q P ↦ |∫ x, ψ Q x * ψ P x ∂μ|
  have hamgm : ∀ Q P : D.Cube,
      |a Q| * |a P| ≤ (1 / 2 : ℝ) * (a Q ^ 2 * (w P / w Q) + a P ^ 2 * (w Q / w P)) := by
    intro Q P; have hwQ := hw_pos Q; have hwP := hw_pos P
    have huv2 := two_mul_le_add_sq (|a Q| * Real.sqrt (w P / w Q)) (|a P| * Real.sqrt (w Q / w P))
    have hsqrt : Real.sqrt (w P / w Q) * Real.sqrt (w Q / w P) = 1 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hwQ.ne', div_self hwP.ne',
        Real.sqrt_one]
    rw [mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)] at huv2
    linarith [show 2 * (|a Q| * Real.sqrt (w P / w Q) * (|a P| * Real.sqrt (w Q / w P))) =
        2 * (|a Q| * |a P|) by rw [show 2 * (|a Q| * Real.sqrt (w P / w Q) *
      (|a P| * Real.sqrt (w Q / w P))) = 2 * (|a Q| * |a P|) *
        (Real.sqrt (w P / w Q) * Real.sqrt (w Q / w P)) by ring, hsqrt, mul_one]]
  have hg2_le : ∫ x, g x ^ 2 ∂μ ≤ waveletSquareSumConst n A C₂ C₃ * S := by
    calc ∫ x, g x ^ 2 ∂μ = ∑ Q ∈ F, ∑ P ∈ F, (a Q * a P) * ∫ x, ψ Q x * ψ P x ∂μ := hg2_expand
      _ ≤ ∑ Q ∈ F, ∑ P ∈ F,
            (1 / 2 : ℝ) * (a Q ^ 2 * (w P / w Q) + a P ^ 2 * (w Q / w P)) * G Q P :=
          Finset.sum_le_sum fun Q _ ↦ Finset.sum_le_sum fun P _ ↦
            (by rw [← abs_mul, ← abs_mul]; exact le_abs_self _ :
              (a Q * a P) * ∫ x, ψ Q x * ψ P x ∂μ ≤ |a Q| * |a P| * G Q P).trans
              (mul_le_mul_of_nonneg_right (hamgm Q P) (abs_nonneg _))
      _ = (1 / 2 : ℝ) * ∑ Q ∈ F, ∑ P ∈ F, a Q ^ 2 * (G Q P * (w P / w Q)) +
            (1 / 2 : ℝ) * ∑ Q ∈ F, ∑ P ∈ F, a P ^ 2 * (G Q P * (w Q / w P)) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun P _ ↦ by ring
      _ = ∑ Q ∈ F, a Q ^ 2 * ∑ P ∈ F, G Q P * (w P / w Q) := by
          rw [show ∑ Q ∈ F, ∑ P ∈ F, a P ^ 2 * (G Q P * (w Q / w P)) =
              ∑ Q ∈ F, ∑ P ∈ F, a Q ^ 2 * (G Q P * (w P / w Q)) from by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun Q _ ↦
              Finset.sum_congr rfl fun P _ ↦ by simp_rw [G, mul_comm],
            show ∀ X : ℝ, (1 / 2 : ℝ) * X + (1 / 2 : ℝ) * X = X from fun X ↦ by ring]
          exact Finset.sum_congr rfl fun Q _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ Q ∈ F, a Q ^ 2 * waveletSquareSumConst n A C₂ C₃ := by
          refine Finset.sum_le_sum fun Q _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hw_div : ∀ P : D.Cube, w P / w Q = (P.sideLength / Q.sideLength) ^ ((n : ℝ) / 2) :=
            fun P ↦ (Real.div_rpow P.sideLength_nonneg Q.sideLength_nonneg _).symm
          simp_rw [G, hw_div]
          exact sum_abs_integral_wavelet_mul_le hC₂ hC₃ hμ hsupp hcancel hlip Q F
      _ = waveletSquareSumConst n A C₂ C₃ * S := by rw [← Finset.sum_mul, mul_comm]
  have hS_sq : S ^ 2 ≤ (waveletSquareSumConst n A C₂ C₃ * ∫ x, f x ^ 2 ∂μ) * S :=
    (hcs.trans (mul_le_mul_of_nonneg_left hg2_le (integral_nonneg fun _ ↦ sq_nonneg _))).trans_eq
      (by ring)
  change (∑ Q ∈ F, a Q ^ 2) ≤ _; exact le_of_mul_le_mul_right (by simpa [sq, S] using hS_sq) hS_pos
end WaveletSquareSum
end MeasureTheory
