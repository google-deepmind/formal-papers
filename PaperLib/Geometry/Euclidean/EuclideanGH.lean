/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Euclidean Gromov–Hausdorff Distance and Mémoli's Projection-Reflection Inequality

This module develops the Euclidean Hausdorff distance `euclideanHausdorffEDist` and
`euclideanHausdorffDist` between subsets of $\mathbb{R}^n$ up to ambient Euclidean isometries,
establishes its extended pseudometric properties and comparison with correspondence and
Gromov–Hausdorff distances, and proves Mémoli's quadratic-root upper bound via inductive
orthogonal projection and Householder reflection in finite-dimensional real inner product spaces.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `EuclideanGeometry.euclideanHausdorffEDist`, `EuclideanGeometry.euclideanHausdorffDist`:
  extended $[0, \infty]$-valued and real Euclidean Hausdorff distances
  $d_{\mathcal{H}}^{\mathrm{Eucl}}(X, Y) = \inf_{T \in \mathrm{Isom}(\mathbb{R}^n)}
  d_{\mathcal{H}}(X, T(Y))$.
- `EuclideanGeometry.memoliConst`: explicit dimension-dependent constant $C_n = 3 \cdot 9^n - 1$ in
  Mémoli's Euclidean–Gromov–Hausdorff comparison inequality.
- `EuclideanGeometry.planarAxisSegment`: coordinate axis segment $\{t e_i \mid t \in [0, L]\}$ in
  `EuclideanSpace ℝ (Fin 2)`.

## Main results

- `EuclideanGeometry.euclideanHausdorffEDist_self`,
  `EuclideanGeometry.euclideanHausdorffEDist_comm`,
  `EuclideanGeometry.euclideanHausdorffEDist_triangle`,
  `EuclideanGeometry.euclideanHausdorffEDist_closure_left`,
  `EuclideanGeometry.euclideanHausdorffEDist_closure_right`,
  `EuclideanGeometry.euclideanHausdorffEDist_closure`,
  `EuclideanGeometry.euclideanHausdorffEDist_ne_top_of_isBounded`,
  `EuclideanGeometry.euclideanHausdorffEDist_lt_iff`: extended pseudometric axioms, closure
  invariance, bounded finiteness, and strict upper-bound characterization.
- `EuclideanGeometry.euclideanHausdorffDist_nonneg`,
  `EuclideanGeometry.euclideanHausdorffDist_self`,
  `EuclideanGeometry.euclideanHausdorffDist_comm`: basic properties of the real-valued distance.
- `EuclideanGeometry.correspondenceEGHDist_le_euclideanHausdorffEDist`,
  `EuclideanGeometry.ghDist_le_euclideanHausdorffDist`: lower bounds by the correspondence
  and Gromov–Hausdorff distances.
- `EuclideanGeometry.memoliConst_pos`,
  `EuclideanGeometry.euclideanHausdorffEDist_le_memoli_of_isBounded`,
  `EuclideanGeometry.euclideanHausdorffDist_le_memoli_of_isBounded`,
  `EuclideanGeometry.ghDist_le_euclideanHausdorffDist_and_le_memoli_of_isCompact`:
  Mémoli's quantitative comparison inequality in $\mathbb{R}^n$ with explicit dimension-dependent
  constant $C_n = 3 \cdot 9^n - 1$.
- `EuclideanGeometry.mem_planarAxisSegment_iff`,
  `EuclideanGeometry.euclideanHausdorffEDist_planarAxisSegment_zero_one_unit_rot`,
  `EuclideanGeometry.euclideanHausdorffDist_planarAxisSegment_zero_one_unit_rot`,
  `EuclideanGeometry.euclideanHausdorffDist_planarAxisSegment_zero_one_two_pos`:
  concrete segment witnesses in `EuclideanSpace ℝ (Fin 2)`.

## References

- Dmitri Burago, Yuri Burago, and Sergei Ivanov, *A Course in Metric Geometry*, Graduate Studies
  in Mathematics, vol. 33, American Mathematical Society, 2001, `doi:10.1090/gsm/033`.
- Facundo Mémoli, "Some Properties of Gromov–Hausdorff Distances", *Discrete & Computational
  Geometry* **48** (2012), 416–440, `doi:10.1007/s00454-012-9406-8`.
- Isaac J. Schoenberg, "Remarks to Maurice Fréchet's article `Sur la définition axiomatique d'une
  classe d'espace distances vectoriellement applicable sur l'espace de Hilbert`", *Annals of
  Mathematics* **36** (1935), 724–732, `doi:10.2307/1968654`.
- Csaba D. Tóth, Joseph O'Rourke, and Jacob E. Goodman (eds.), *Handbook of Discrete and
  Computational Geometry*, 2nd ed., Chapman and Hall/CRC, 2004,
  `doi:10.1201/9781420035315`.
* I. N. Mikhailov, A. A. Tuzhilin, *When the Gromov-Hausdorff distance between
  finite-dimensional space and its subset is finite?*, arXiv:2411.13539 (2024) (source licensed
  under CC0 1.0).

## Tags

Euclidean Hausdorff distance, Gromov-Hausdorff distance, Mémoli inequality, Householder reflection,
orthogonal projection
-/

public section

open Filter Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace EuclideanGeometry

/-! ### Euclidean Hausdorff Distance -/

section EuclideanHausdorff

/-- Extended Euclidean Hausdorff distance in `[0, ∞]` between subsets `X, Y` of
`EuclideanSpace ℝ (Fin n)`, defined as the infimum of `Metric.hausdorffEDist X (T '' Y)` over
all ambient isometric equivalences `T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def euclideanHausdorffEDist {n : ℕ}
    (X Y : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n), Metric.hausdorffEDist X (T '' Y)

/-- Equational unfolding of `EuclideanGeometry.euclideanHausdorffEDist`. -/
theorem euclideanHausdorffEDist_def {n : ℕ} (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanHausdorffEDist X Y =
      ⨅ T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
        Metric.hausdorffEDist X (T '' Y) :=
  rfl

/-- Real-valued Euclidean Hausdorff distance between subsets `X, Y` of
`EuclideanSpace ℝ (Fin n)`, obtained by projecting `euclideanHausdorffEDist X Y` via `.toReal`. -/
@[expose] noncomputable def euclideanHausdorffDist {n : ℕ}
    (X Y : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (euclideanHausdorffEDist X Y).toReal

/-- Equational unfolding of `EuclideanGeometry.euclideanHausdorffDist`. -/
theorem euclideanHausdorffDist_def {n : ℕ} (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanHausdorffDist X Y = (euclideanHausdorffEDist X Y).toReal :=
  rfl

/-- The extended Euclidean Hausdorff distance from a set to itself vanishes. -/
@[simp]
theorem euclideanHausdorffEDist_self {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanHausdorffEDist X X = 0 := by
  rw [euclideanHausdorffEDist_def, ← nonpos_iff_eq_zero]
  have hrefl : IsometryEquiv.refl (EuclideanSpace ℝ (Fin n)) '' X = X := by
    ext x
    exact ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  exact (iInf_le _ (IsometryEquiv.refl (EuclideanSpace ℝ (Fin n)))).trans_eq
    (by rw [hrefl, Metric.hausdorffEDist_self])

private lemma euclideanHausdorffEDist_comm_le {n : ℕ}
    (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanHausdorffEDist Y X ≤ euclideanHausdorffEDist X Y := by
  rw [euclideanHausdorffEDist_def, euclideanHausdorffEDist_def]
  refine le_iInf fun T ↦ (iInf_le _ T.symm).trans_eq ?_
  have him : T '' (T.symm '' X) = X := by ext x; simp
  rw [Metric.hausdorffEDist_comm, ← Metric.hausdorffEDist_image T.isometry, him]

/-- Symmetry of `EuclideanGeometry.euclideanHausdorffEDist`. -/
theorem euclideanHausdorffEDist_comm {n : ℕ} (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanHausdorffEDist X Y = euclideanHausdorffEDist Y X :=
  le_antisymm (euclideanHausdorffEDist_comm_le Y X) (euclideanHausdorffEDist_comm_le X Y)

/-- Triangle inequality for `EuclideanGeometry.euclideanHausdorffEDist`. -/
theorem euclideanHausdorffEDist_triangle {n : ℕ}
    (X Y Z : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanHausdorffEDist X Z ≤ euclideanHausdorffEDist X Y + euclideanHausdorffEDist Y Z := by
  rw [euclideanHausdorffEDist_def, euclideanHausdorffEDist_def, euclideanHausdorffEDist_def,
    ENNReal.iInf_add]
  refine le_iInf fun T₁ ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun T₂ ↦ (iInf_le _ (T₂.trans T₁)).trans ?_
  have him : (T₂.trans T₁) '' Z = T₁ '' (T₂ '' Z) := by ext z; simp [IsometryEquiv.trans_apply]
  rw [him]
  exact Metric.hausdorffEDist_triangle.trans_eq
    (congrArg (Metric.hausdorffEDist X (T₁ '' Y) + ·) (Metric.hausdorffEDist_image T₁.isometry))

/-- Replacing the left argument by its closure preserves `euclideanHausdorffEDist`. -/
@[simp]
theorem euclideanHausdorffEDist_closure_left {n : ℕ}
    (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanHausdorffEDist (closure X) Y = euclideanHausdorffEDist X Y :=
  iInf_congr fun _ ↦ Metric.hausdorffEDist_closure_left

/-- Replacing the right argument by its closure preserves `euclideanHausdorffEDist`. -/
@[simp]
theorem euclideanHausdorffEDist_closure_right {n : ℕ}
    (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanHausdorffEDist X (closure Y) = euclideanHausdorffEDist X Y := by
  rw [euclideanHausdorffEDist_comm, euclideanHausdorffEDist_closure_left,
    euclideanHausdorffEDist_comm]

/-- Replacing both sets by their closures preserves `euclideanHausdorffEDist`. -/
theorem euclideanHausdorffEDist_closure {n : ℕ}
    (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanHausdorffEDist (closure X) (closure Y) = euclideanHausdorffEDist X Y := by
  simp

/-- Nonempty bounded subsets of `EuclideanSpace ℝ (Fin n)` have finite
`euclideanHausdorffEDist`. -/
theorem euclideanHausdorffEDist_ne_top_of_isBounded {n : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hbX : Bornology.IsBounded X) (hbY : Bornology.IsBounded Y) :
    euclideanHausdorffEDist X Y ≠ ⊤ := by
  have hrefl : IsometryEquiv.refl (EuclideanSpace ℝ (Fin n)) '' Y = Y := by
    ext y
    exact ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hy ↦ ⟨y, hy, rfl⟩⟩
  refine ne_top_of_le_ne_top (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hX hY hbX hbY) ?_
  exact (iInf_le _ (IsometryEquiv.refl (EuclideanSpace ℝ (Fin n)))).trans_eq (by rw [hrefl])

/-- Strict upper-bound characterization of `EuclideanGeometry.euclideanHausdorffEDist`:
`euclideanHausdorffEDist X Y < r` holds if and only if some isometric equivalence `T` brings
`T '' Y` within Hausdorff extended distance strictly less than `r` of `X`. -/
@[grind =]
theorem euclideanHausdorffEDist_lt_iff {n : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ≥0∞} :
    euclideanHausdorffEDist X Y < r ↔
      ∃ T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
        Metric.hausdorffEDist X (T '' Y) < r := by
  rw [euclideanHausdorffEDist_def, iInf_lt_iff]

/-- The real Euclidean Hausdorff distance is nonnegative. -/
theorem euclideanHausdorffDist_nonneg {n : ℕ} (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ euclideanHausdorffDist X Y :=
  ENNReal.toReal_nonneg

/-- The real Euclidean Hausdorff distance from a set to itself is zero. -/
@[simp]
theorem euclideanHausdorffDist_self {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanHausdorffDist X X = 0 := by
  simp [euclideanHausdorffDist_def]

/-- Symmetry of `EuclideanGeometry.euclideanHausdorffDist`. -/
theorem euclideanHausdorffDist_comm {n : ℕ} (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanHausdorffDist X Y = euclideanHausdorffDist Y X := by
  simp [euclideanHausdorffDist_def, euclideanHausdorffEDist_comm]

/-- For arbitrary subsets `X, Y` of `EuclideanSpace ℝ (Fin n)`, the extended correspondence
Gromov–Hausdorff distance between the subspaces `X` and `Y` is at most
`euclideanHausdorffEDist X Y`. -/
theorem correspondenceEGHDist_le_euclideanHausdorffEDist {n : ℕ}
    (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.correspondenceEGHDist X Y ≤ euclideanHausdorffEDist X Y := by
  rw [euclideanHausdorffEDist_def]
  refine le_iInf fun T ↦ ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  have hdr : Metric.hausdorffEDist X (T '' Y) <
      Metric.hausdorffEDist X (T '' Y) + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right hfin.ne (ENNReal.coe_pos.mpr hε).ne'
  set r : ℝ≥0 := (Metric.hausdorffEDist X (T '' Y)).toNNReal + ε
  have hr_pos : 0 < (r : ℝ) := by
    change 0 < (Metric.hausdorffEDist X (T '' Y)).toNNReal.toReal + (ε : ℝ)
    positivity
  have hr_coe : (r : ℝ≥0∞) = Metric.hausdorffEDist X (T '' Y) + (ε : ℝ≥0∞) := by
    simp [r, ENNReal.coe_toNNReal hfin.ne]
  rw [← hr_coe] at hdr ⊢
  let R : Set (X × Y) := {p | edist (p.1 : EuclideanSpace ℝ (Fin n)) (T p.2) < r}
  -- Step 1: Pairs at distance `< r` form a correspondence with `edistortion R ≤ 2 * r`.
  have hR_corr : Metric.IsCorrespondence R := by
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, hxz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt x.property hdr
      exact ⟨⟨y, hy⟩, hxz⟩
    · have hdr' : Metric.hausdorffEDist (T '' Y) X < r := by rwa [Metric.hausdorffEDist_comm]
      obtain ⟨x, hx, hyx⟩ :=
        Metric.exists_edist_lt_of_hausdorffEDist_lt (Set.mem_image_of_mem T y.property) hdr'
      refine ⟨⟨x, hx⟩, ?_⟩
      change edist x (T y) < r
      rwa [edist_comm]
  have hR_edist : Metric.edistortion R ≤ 2 * (r : ℝ≥0∞) := by
    rw [Metric.edistortion_le_iff]
    rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy'
    have h1 : dist (x : EuclideanSpace ℝ (Fin n)) (T y) < r := by
      have hed : edist (x : EuclideanSpace ℝ (Fin n)) (T y) < ENNReal.ofReal (r : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal]; exact hxy
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr_pos] at hed
    have h2 : dist (x' : EuclideanSpace ℝ (Fin n)) (T y') < r := by
      have hed : edist (x' : EuclideanSpace ℝ (Fin n)) (T y') < ENNReal.ofReal (r : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal]; exact hxy'
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr_pos] at hed
    have habs : |dist x x' - dist y y'| ≤ 2 * (r : ℝ) := by
      rw [Subtype.dist_eq, Subtype.dist_eq, ← T.isometry.dist_eq y y', abs_sub_le_iff]
      exact ⟨by linarith [dist_triangle4 (x : EuclideanSpace ℝ (Fin n)) (T y) (T y') x',
          dist_comm (T y') (x' : EuclideanSpace ℝ (Fin n))],
        by linarith [dist_triangle4 (T y) (x : EuclideanSpace ℝ (Fin n)) x' (T y'),
          dist_comm (T y) (x : EuclideanSpace ℝ (Fin n))]⟩
    calc
      edist (dist (x, y).1 (x', y').1) (dist (x, y).2 (x', y').2)
        = ENNReal.ofReal |dist x x' - dist y y'| := by rw [edist_dist, Real.dist_eq]
      _ ≤ ENNReal.ofReal (2 * (r : ℝ)) := ENNReal.ofReal_le_ofReal habs
      _ = 2 * (r : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  -- Step 2: Conclude by halving the correspondence distortion bound.
  rw [Metric.correspondenceEGHDist_def]
  calc
    (⨅ (S : Set (X × Y)) (_ : Metric.IsCorrespondence S), Metric.edistortion S) / 2
      ≤ (2 * (r : ℝ≥0∞)) / 2 := ENNReal.div_le_div_right ((iInf₂_le R hR_corr).trans hR_edist) 2
    _ = r := by rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

/-- For nonempty compact subsets `X, Y` of `EuclideanSpace ℝ (Fin n)`, the Gromov–Hausdorff
distance `GromovHausdorff.ghDist X Y` is at most `euclideanHausdorffDist X Y`. -/
theorem ghDist_le_euclideanHausdorffDist {n : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))}
    [Nonempty X] [CompactSpace X] [Nonempty Y] [CompactSpace Y] :
    GromovHausdorff.ghDist X Y ≤ euclideanHausdorffDist X Y := by
  have hX : X.Nonempty := Set.nonempty_coe_sort.mp ‹_›
  have hY : Y.Nonempty := Set.nonempty_coe_sort.mp ‹_›
  have hbX : Bornology.IsBounded X := (isCompact_iff_compactSpace.mpr ‹_›).isBounded
  have hbY : Bornology.IsBounded Y := (isCompact_iff_compactSpace.mpr ‹_›).isBounded
  have hfin : euclideanHausdorffEDist X Y ≠ ⊤ :=
    euclideanHausdorffEDist_ne_top_of_isBounded hX hY hbX hbY
  have hle : ENNReal.ofReal (GromovHausdorff.ghDist X Y) ≤ euclideanHausdorffEDist X Y := by
    rw [← GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist X Y]
    exact correspondenceEGHDist_le_euclideanHausdorffEDist X Y
  rw [euclideanHausdorffDist_def]
  exact (ENNReal.toReal_ofReal dist_nonneg).symm.trans_le (ENNReal.toReal_mono hfin hle)

end EuclideanHausdorff

/-! ### Mémoli's Projection-Reflection Inequality -/

section MemoliInequality

/-- Explicit dimension-dependent constant $C_n = 3 \cdot 9^n - 1$ in Mémoli's comparison
inequality between Euclidean Hausdorff distance and Gromov–Hausdorff distance in $\mathbb{R}^n$. -/
@[expose] noncomputable def memoliConst (n : ℕ) : ℝ :=
  3 * (9 : ℝ) ^ n - 1

/-- Equational unfolding of `EuclideanGeometry.memoliConst`. -/
theorem memoliConst_def (n : ℕ) : memoliConst n = 3 * (9 : ℝ) ^ n - 1 :=
  rfl

/-- `memoliConst n` is strictly positive for every dimension `n : ℕ`. -/
theorem memoliConst_pos (n : ℕ) : 0 < memoliConst n := by
  have h1 : (1 : ℝ) ≤ (9 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  rw [memoliConst_def]
  linarith

private noncomputable def memoliIndConst : ℕ → ℝ
  | 0 => 1
  | k + 1 => 9 * memoliIndConst k + 4

private lemma one_le_memoliIndConst : ∀ k : ℕ, 1 ≤ memoliIndConst k
  | 0 => le_rfl
  | k + 1 => by
    have hk := one_le_memoliIndConst k
    change 1 ≤ 9 * memoliIndConst k + 4
    linarith

private lemma two_mul_memoliIndConst : ∀ k : ℕ, 2 * memoliIndConst k = memoliConst k
  | 0 => by change 2 * (1 : ℝ) = 3 * (9 : ℝ) ^ 0 - 1; norm_num
  | k + 1 => by
    have hk := two_mul_memoliIndConst k
    rw [memoliConst_def] at hk ⊢
    change 2 * (9 * memoliIndConst k + 4) = 3 * (9 : ℝ) ^ (k + 1) - 1
    rw [pow_succ']
    linarith

private lemma memoli_refl_small_radius {E : Type*} [NormedAddCommGroup E]
    (R' : Set (E × E)) (h0 : (0, 0) ∈ R') {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ R', ∀ q ∈ R', |‖p.1 - q.1‖ ^ 2 - ‖p.2 - q.2‖ ^ 2| ≤ η)
    (hpX : ∀ p ∈ R', ‖p.1‖ ≤ 2 * Real.sqrt η) :
    ∀ p ∈ R', ‖p.1 - p.2‖ ≤ 5 * Real.sqrt η := by
  intro p hp
  have h0p : |‖p.1‖ ^ 2 - ‖p.2‖ ^ 2| ≤ η := by
    simpa only [sub_zero] using hdist p hp (0, 0) h0
  have hy_le : ‖p.2‖ ≤ 3 * Real.sqrt η := by
    have h1 : ‖p.1‖ ^ 2 ≤ (2 * Real.sqrt η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hpX p hp) 2
    have h2 : (2 * Real.sqrt η) ^ 2 = 4 * η := by rw [mul_pow, Real.sq_sqrt hη]; ring
    have h4 : ‖p.2‖ ^ 2 ≤ (3 * Real.sqrt η) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hη]
      linarith [(abs_sub_le_iff.mp h0p).2]
    nlinarith [norm_nonneg p.2, Real.sqrt_nonneg η]
  exact (norm_sub_le p.1 p.2).trans (by linarith [hpX p hp])

private lemma memoli_inner_align_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R' : Set (E × E)} (h0 : (0, 0) ∈ R') {x₁ y₁ : E} (hxy₁ : (x₁, y₁) ∈ R')
    (hx₁_pos : 0 < ‖x₁‖) {r η : ℝ} (hη : 0 ≤ η) (hr_pos : 0 < r) (hx₁_gt : (3 / 4 : ℝ) * r < ‖x₁‖)
    (hdist : ∀ p ∈ R', ∀ q ∈ R', |‖p.1 - q.1‖ ^ 2 - ‖p.2 - q.2‖ ^ 2| ≤ η)
    (U : E ≃ₗᵢ[ℝ] E) (e : E) (he_norm : ‖e‖ = 1) (hx₁_eq : ‖x₁‖ • e = x₁)
    (hUy₁ : U y₁ = ‖y₁‖ • e) (hUy_bound : ∀ p ∈ R', ‖U p.2‖ ≤ 2 * r) :
    ∀ p ∈ R', |⟪p.1 - U p.2, e⟫_ℝ| ≤ (20 / 3 : ℝ) * (η / r) := by
  intro p hp
  have h01 : |‖x₁‖ ^ 2 - ‖y₁‖ ^ 2| ≤ η := by
    simpa only [sub_zero] using hdist (x₁, y₁) hxy₁ (0, 0) h0
  have hpol : |⟪p.1, x₁⟫_ℝ - ⟪U p.2, U y₁⟫_ℝ| ≤ (3 / 2 : ℝ) * η := by
    have h1 : |‖p.1‖ ^ 2 - ‖p.2‖ ^ 2| ≤ η := by
      simpa only [sub_zero] using hdist p hp (0, 0) h0
    have h2 : |‖p.1 - x₁‖ ^ 2 - ‖p.2 - y₁‖ ^ 2| ≤ η := hdist p hp (x₁, y₁) hxy₁
    have hid1 : 2 * ⟪p.1, x₁⟫_ℝ = ‖p.1‖ ^ 2 + ‖x₁‖ ^ 2 - ‖p.1 - x₁‖ ^ 2 := by
      linarith [norm_sub_sq_real p.1 x₁]
    have hid2 : 2 * ⟪U p.2, U y₁⟫_ℝ = ‖p.2‖ ^ 2 + ‖y₁‖ ^ 2 - ‖p.2 - y₁‖ ^ 2 := by
      have hns := norm_sub_sq_real (U p.2) (U y₁)
      rw [← map_sub U, U.norm_map, U.norm_map, U.norm_map] at hns
      linarith
    have hdiff : 2 * |⟪p.1, x₁⟫_ℝ - ⟪U p.2, U y₁⟫_ℝ| ≤ 3 * η := by
      rw [show 2 * |⟪p.1, x₁⟫_ℝ - ⟪U p.2, U y₁⟫_ℝ| =
          |(‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) + (‖x₁‖ ^ 2 - ‖y₁‖ ^ 2) -
            (‖p.1 - x₁‖ ^ 2 - ‖p.2 - y₁‖ ^ 2)| by
        rw [show (2 : ℝ) = |(2 : ℝ)| by norm_num, ← abs_mul, mul_sub, hid1, hid2]; ring_nf]
      exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
    linarith
  have hnorm_diff : |‖x₁‖ - ‖y₁‖| ≤ η / ‖x₁‖ := by
    rw [le_div_iff₀ hx₁_pos]
    calc
      |‖x₁‖ - ‖y₁‖| * ‖x₁‖ ≤ |‖x₁‖ - ‖y₁‖| * |‖x₁‖ + ‖y₁‖| := by
        rw [abs_of_nonneg (add_nonneg hx₁_pos.le (norm_nonneg y₁))]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg y₁)) (abs_nonneg _)
      _ = |‖x₁‖ ^ 2 - ‖y₁‖ ^ 2| := by
        rw [← abs_mul, show (‖x₁‖ - ‖y₁‖) * (‖x₁‖ + ‖y₁‖) = ‖x₁‖ ^ 2 - ‖y₁‖ ^ 2 by ring]
      _ ≤ η := h01
  have hid : ‖x₁‖ * ⟪p.1 - U p.2, e⟫_ℝ =
      (⟪p.1, x₁⟫_ℝ - ⟪U p.2, U y₁⟫_ℝ) + (‖y₁‖ - ‖x₁‖) * ⟪U p.2, e⟫_ℝ := by
    have hsub_e : ‖x₁‖ • e = U y₁ + (‖x₁‖ - ‖y₁‖) • e := by
      rw [hUy₁, ← add_smul, add_sub_cancel]
    rw [inner_sub_left, mul_sub, ← inner_smul_right, hx₁_eq, ← inner_smul_right,
      hsub_e, inner_add_right, inner_smul_right]
    ring
  have hUy_e : |⟪U p.2, e⟫_ℝ| ≤ (8 / 3 : ℝ) * ‖x₁‖ := by
    have hcs := abs_real_inner_le_norm (U p.2) e
    rw [he_norm, mul_one] at hcs
    linarith [hUy_bound p hp]
  have hmul_le : ‖x₁‖ * |⟪p.1 - U p.2, e⟫_ℝ| ≤ 5 * η := by
    have hprod : |(‖y₁‖ - ‖x₁‖) * ⟪U p.2, e⟫_ℝ| ≤ (η / ‖x₁‖) * ((8 / 3 : ℝ) * ‖x₁‖) := by
      rw [abs_mul, abs_sub_comm ‖y₁‖ ‖x₁‖]
      exact mul_le_mul hnorm_diff hUy_e (abs_nonneg _) (div_nonneg hη hx₁_pos.le)
    have hval : (η / ‖x₁‖) * ((8 / 3 : ℝ) * ‖x₁‖) = (8 / 3 : ℝ) * η := by
      field_simp [hx₁_pos.ne']
    have habs_id : ‖x₁‖ * |⟪p.1 - U p.2, e⟫_ℝ| =
        |(⟪p.1, x₁⟫_ℝ - ⟪U p.2, U y₁⟫_ℝ) + (‖y₁‖ - ‖x₁‖) * ⟪U p.2, e⟫_ℝ| := by
      rw [← hid, abs_mul, abs_of_pos hx₁_pos]
    linarith [habs_id, abs_add_le (⟪p.1, x₁⟫_ℝ - ⟪U p.2, U y₁⟫_ℝ)
      ((‖y₁‖ - ‖x₁‖) * ⟪U p.2, e⟫_ℝ), hpol, hprod, hval]
  have h34_le : (3 / 4 : ℝ) * r * |⟪p.1 - U p.2, e⟫_ℝ| ≤ 5 * η :=
    (mul_le_mul_of_nonneg_right hx₁_gt.le (abs_nonneg _)).trans hmul_le
  rw [show (20 / 3 : ℝ) * (η / r) = (5 * η) / ((3 / 4 : ℝ) * r) by
    field_simp [hr_pos.ne']; ring]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith [h34_le])

private lemma memoli_proj_distortion_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E)
    {X' Y' : Set E} {R' : Set (E × E)} (hsub : R' ⊆ X' ×ˢ Y') (hXW : ∀ x ∈ X', x ∈ W)
    (hYW : ∀ y ∈ Y', y ∈ W) {r η : ℝ} (hη : 0 ≤ η) (hr_pos : 0 < r)
    (hnorm_le_r : ∀ x ∈ X', ‖x‖ ≤ r)
    (hdist : ∀ p ∈ R', ∀ q ∈ R', |‖p.1 - q.1‖ ^ 2 - ‖p.2 - q.2‖ ^ 2| ≤ η)
    (U : E ≃ₗᵢ[ℝ] E) (hUW : ∀ w ∈ W, U w ∈ W) (e : E) (he_mem : e ∈ W) (he_norm : ‖e‖ = 1)
    (hUy_bound : ∀ p ∈ R', ‖U p.2‖ ≤ 2 * r)
    (hinner_e : ∀ p ∈ R', |⟪p.1 - U p.2, e⟫_ℝ| ≤ (20 / 3 : ℝ) * (η / r)) :
    let P : E →L[ℝ] E := (W ⊓ (ℝ ∙ e)ᗮ).starProjection
    (∀ z ∈ W, P z = z - ⟪z, e⟫_ℝ • e) ∧
    (∀ p ∈ R', ∀ q ∈ R', |‖P p.1 - P q.1‖ ^ 2 - ‖P (U p.2) - P (U q.2)‖ ^ 2| ≤ 81 * η) := by
  let W' : Submodule ℝ E := W ⊓ (ℝ ∙ e)ᗮ
  let P : E →L[ℝ] E := W'.starProjection
  have hP_sub : ∀ z ∈ W, P z = z - ⟪z, e⟫_ℝ • e := fun z hz ↦ by
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ fun w hw ↦ ?_
    · rw [Submodule.mem_inf]
      refine ⟨W.sub_mem hz (W.smul_mem _ he_mem), ?_⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
        conj_trivial, real_inner_self_eq_norm_sq, he_norm]
      ring
    · rw [sub_sub_cancel, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Submodule.mem_inf.mp hw).2,
        mul_zero]
  have hP_norm_sq : ∀ z ∈ W, ‖P z‖ ^ 2 = ‖z‖ ^ 2 - ⟪z, e⟫_ℝ ^ 2 := fun z hz ↦ by
    have horth : ⟪P z, ⟪z, e⟫_ℝ • e⟫_ℝ = 0 := by
      rw [inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (W'.starProjection_apply_mem z).2,
        mul_zero]
    have hpyth := norm_add_sq_real (P z) (⟪z, e⟫_ℝ • e)
    have hdecomp : P z + ⟪z, e⟫_ℝ • e = z := by rw [hP_sub z hz, sub_add_cancel]
    rw [hdecomp, horth, norm_smul, Real.norm_eq_abs, he_norm, mul_one, sq_abs] at hpyth
    linarith
  refine ⟨hP_sub, fun p hp q hq ↦ ?_⟩
  have hxpq : p.1 - q.1 ∈ W := W.sub_mem (hXW p.1 (hsub hp).1) (hXW q.1 (hsub hq).1)
  have hypq : U p.2 - U q.2 ∈ W :=
    W.sub_mem (hUW p.2 (hYW p.2 (hsub hp).2)) (hUW q.2 (hYW q.2 (hsub hq).2))
  have hPx : ‖P p.1 - P q.1‖ ^ 2 = ‖p.1 - q.1‖ ^ 2 - ⟪p.1 - q.1, e⟫_ℝ ^ 2 := by
    rw [← map_sub P]; exact hP_norm_sq _ hxpq
  have hPy : ‖P (U p.2) - P (U q.2)‖ ^ 2 = ‖p.2 - q.2‖ ^ 2 - ⟪U p.2 - U q.2, e⟫_ℝ ^ 2 := by
    rw [← map_sub P, hP_norm_sq _ hypq, ← map_sub U, U.norm_map]
  have hdiff_e : |⟪p.1 - q.1, e⟫_ℝ - ⟪U p.2 - U q.2, e⟫_ℝ| ≤ (40 / 3 : ℝ) * (η / r) := by
    rw [← inner_sub_left, show (p.1 - q.1) - (U p.2 - U q.2) =
        (p.1 - U p.2) - (q.1 - U q.2) by abel, inner_sub_left]
    exact (abs_sub _ _).trans (by linarith [hinner_e p hp, hinner_e q hq])
  have hsum_e : |⟪p.1 - q.1, e⟫_ℝ + ⟪U p.2 - U q.2, e⟫_ℝ| ≤ 6 * r := by
    have ha : |⟪p.1 - q.1, e⟫_ℝ| ≤ 2 * r := by
      have hcs := abs_real_inner_le_norm (p.1 - q.1) e
      rw [he_norm, mul_one] at hcs
      linarith [hcs, norm_sub_le p.1 q.1, hnorm_le_r p.1 (hsub hp).1, hnorm_le_r q.1 (hsub hq).1]
    have hb : |⟪U p.2 - U q.2, e⟫_ℝ| ≤ 4 * r := by
      have hcs := abs_real_inner_le_norm (U p.2 - U q.2) e
      rw [he_norm, mul_one] at hcs
      linarith [hcs, norm_sub_le (U p.2) (U q.2), hUy_bound p hp, hUy_bound q hq]
    exact (abs_add_le _ _).trans (by linarith)
  have hsq_e : |⟪p.1 - q.1, e⟫_ℝ ^ 2 - ⟪U p.2 - U q.2, e⟫_ℝ ^ 2| ≤ 80 * η := by
    rw [show ⟪p.1 - q.1, e⟫_ℝ ^ 2 - ⟪U p.2 - U q.2, e⟫_ℝ ^ 2 =
        (⟪p.1 - q.1, e⟫_ℝ - ⟪U p.2 - U q.2, e⟫_ℝ) *
          (⟪p.1 - q.1, e⟫_ℝ + ⟪U p.2 - U q.2, e⟫_ℝ) by ring, abs_mul]
    calc
      |⟪p.1 - q.1, e⟫_ℝ - ⟪U p.2 - U q.2, e⟫_ℝ| *
          |⟪p.1 - q.1, e⟫_ℝ + ⟪U p.2 - U q.2, e⟫_ℝ|
        ≤ ((40 / 3 : ℝ) * (η / r)) * (6 * r) :=
          mul_le_mul hdiff_e hsum_e (abs_nonneg _) (by positivity)
      _ = 80 * η := by field_simp [hr_pos.ne']; ring
  rw [hPx, hPy, show (‖p.1 - q.1‖ ^ 2 - ⟪p.1 - q.1, e⟫_ℝ ^ 2) -
      (‖p.2 - q.2‖ ^ 2 - ⟪U p.2 - U q.2, e⟫_ℝ ^ 2) =
      (‖p.1 - q.1‖ ^ 2 - ‖p.2 - q.2‖ ^ 2) -
        (⟪p.1 - q.1, e⟫_ℝ ^ 2 - ⟪U p.2 - U q.2, e⟫_ℝ ^ 2) by ring]
  exact (abs_sub _ _).trans (by linarith [hdist p hp q hq, hsq_e])

private lemma memoli_induction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∀ (k : ℕ) (W : Submodule ℝ E), Module.finrank ℝ W ≤ k →
      ∀ (X' Y' : Set E) (R' : Set (E × E)),
        (0, 0) ∈ R' →
        (∀ x ∈ X', ∃ y ∈ Y', (x, y) ∈ R') →
        (∀ y ∈ Y', ∃ x ∈ X', (x, y) ∈ R') →
        R' ⊆ X' ×ˢ Y' →
        Bornology.IsBounded X' →
        (∀ x ∈ X', x ∈ W) →
        (∀ y ∈ Y', y ∈ W) →
        ∀ {η : ℝ}, 0 ≤ η →
        (∀ p ∈ R', ∀ q ∈ R', |‖p.1 - q.1‖ ^ 2 - ‖p.2 - q.2‖ ^ 2| ≤ η) →
        ∃ Q : E ≃ₗᵢ[ℝ] E,
          (∀ v ∈ Wᗮ, Q v = v) ∧
          ∀ p ∈ R', ‖p.1 - Q p.2‖ ≤ memoliIndConst k * Real.sqrt η := by
  intro k
  induction k with
  | zero =>
    intro W hk X' Y' R' _ _ _ hsub _ hXW hYW η _ _
    have hW0 : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    refine ⟨LinearIsometryEquiv.refl ℝ E, fun _ _ ↦ rfl, fun p hp ↦ ?_⟩
    have hx0 : p.1 = 0 := (Submodule.mem_bot ℝ).mp (hW0 ▸ hXW p.1 (hsub hp).1)
    have hy0 : p.2 = 0 := (Submodule.mem_bot ℝ).mp (hW0 ▸ hYW p.2 (hsub hp).2)
    rw [hx0, hy0]
    simp only [LinearIsometryEquiv.coe_refl, id_eq, sub_self, norm_zero]
    exact mul_nonneg (by linarith [one_le_memoliIndConst 0]) (Real.sqrt_nonneg η)
  | succ k ih =>
    intro W hk X' Y' R' h0 hL hR hsub hbX hXW hYW η hη hdist
    -- Step 1: Compute the bounding norm radius r = sup ‖x‖ and handle small radius r ≤ 2√η.
    let r : ℝ := sSup (norm '' X')
    have h0X : (0 : E) ∈ X' := (hsub h0).1
    have hne_norm : (norm '' X').Nonempty := ⟨0, ⟨0, h0X, norm_zero⟩⟩
    have hbdd_norm : BddAbove (norm '' X') := by
      obtain ⟨M, hM⟩ := hbX.subset_closedBall (0 : E)
      refine ⟨M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using hM hx
    have hnorm_le_r : ∀ x ∈ X', ‖x‖ ≤ r := fun x hx ↦ le_csSup hbdd_norm ⟨x, hx, rfl⟩
    have h4η : Real.sqrt (4 * η) = 2 * Real.sqrt η := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    by_cases hr : r ≤ Real.sqrt (4 * η)
    · refine ⟨LinearIsometryEquiv.refl ℝ E, fun _ _ ↦ rfl, fun p hp ↦ ?_⟩
      have hsub_le := memoli_refl_small_radius R' h0 hη hdist
        (fun q hq ↦ (hnorm_le_r q.1 (hsub hq).1).trans (hr.trans_eq h4η)) p hp
      have hk1 : (5 : ℝ) ≤ memoliIndConst (k + 1) := by
        change (5 : ℝ) ≤ 9 * memoliIndConst k + 4
        linarith [one_le_memoliIndConst k]
      exact hsub_le.trans (mul_le_mul_of_nonneg_right hk1 (Real.sqrt_nonneg η))
    · -- Step 2: Select a large anchor pair (x₁, y₁) ∈ R' and construct Householder reflection U.
      rw [not_le] at hr
      have hr_pos : 0 < r := lt_of_le_of_lt (Real.sqrt_nonneg _) hr
      have hr_sq : 4 * η < r ^ 2 := by
        have hsq := pow_lt_pow_left₀ hr (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hex : ∃ x₁ ∈ X', (3 / 4 : ℝ) * r < ‖x₁‖ := by
        by_contra hno
        push Not at hno
        have hle : r ≤ (3 / 4 : ℝ) * r :=
          csSup_le hne_norm (by rintro _ ⟨x, hx, rfl⟩; exact hno x hx)
        linarith
      obtain ⟨x₁, hx₁X, hx₁_gt⟩ := hex
      have hx₁_pos : 0 < ‖x₁‖ := by linarith
      obtain ⟨y₁, hy₁Y, hxy₁⟩ := hL x₁ hx₁X
      have h01 : |‖x₁‖ ^ 2 - ‖y₁‖ ^ 2| ≤ η := by
        simpa only [sub_zero] using hdist (x₁, y₁) hxy₁ (0, 0) h0
      have hy₁_pos : 0 < ‖y₁‖ := by
        have hy₁_sq : (5 / 16 : ℝ) * r ^ 2 < ‖y₁‖ ^ 2 := by
          have h916 : (9 / 16 : ℝ) * r ^ 2 < ‖x₁‖ ^ 2 := by nlinarith
          linarith [(abs_sub_le_iff.mp h01).1]
        by_contra hle
        have hy0 : ‖y₁‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg y₁)
        rw [hy0] at hy₁_sq
        nlinarith [sq_pos_of_pos hr_pos]
      let e : E := (‖x₁‖⁻¹) • x₁
      let u : E := (‖y₁‖⁻¹) • y₁
      have he_mem : e ∈ W := W.smul_mem _ (hXW x₁ hx₁X)
      have hu_mem : u ∈ W := W.smul_mem _ (hYW y₁ hy₁Y)
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx₁_pos, inv_mul_cancel₀ hx₁_pos.ne']
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy₁_pos, inv_mul_cancel₀ hy₁_pos.ne']
      have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; exact one_ne_zero)
      have hx₁_eq : ‖x₁‖ • e = x₁ := by
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hx₁_pos.ne', one_smul]
      have hy₁_eq : ‖y₁‖ • u = y₁ := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hy₁_pos.ne', one_smul]
      let U : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (u - e))ᗮ.reflection
      have hUu : U u = e := Submodule.reflection_sub (by rw [hu_norm, he_norm])
      have hUy₁ : U y₁ = ‖y₁‖ • e := by
        calc
          U y₁ = U (‖y₁‖ • u) := by rw [hy₁_eq]
          _ = ‖y₁‖ • U u := map_smul U _ _
          _ = ‖y₁‖ • e := by rw [hUu]
      have hU_orth : ∀ v ∈ Wᗮ, U v = v := fun v hv ↦
        Submodule.reflection_mem_subspace_eq_self
          (Submodule.orthogonal_le
            ((Submodule.span_singleton_le_iff_mem (u - e) W).mpr (W.sub_mem hu_mem he_mem)) hv)
      have hUW : ∀ w ∈ W, U w ∈ W := fun w hw ↦ by
        rw [← W.orthogonal_orthogonal]
        intro v hv
        rw [← hU_orth v hv, U.inner_map_map]
        exact Submodule.inner_left_of_mem_orthogonal hw hv
      -- Step 3: Bound the coordinate mismatch along e via polarization and Cauchy–Schwarz.
      have hUy_bound : ∀ p ∈ R', ‖U p.2‖ ≤ 2 * r := fun p hp ↦ by
        have hx_sq : ‖p.1‖ ^ 2 ≤ r ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_r p.1 (hsub hp).1) 2
        have h0p : |‖p.1‖ ^ 2 - ‖p.2‖ ^ 2| ≤ η := by
          simpa only [sub_zero] using hdist p hp (0, 0) h0
        have hp2_sq : ‖p.2‖ ^ 2 ≤ (2 * r) ^ 2 := by
          nlinarith [(abs_sub_le_iff.mp h0p).2, hr_pos.le]
        rw [U.norm_map]
        nlinarith [norm_nonneg p.2, hr_pos.le]
      have hinner_e : ∀ p ∈ R', |⟪p.1 - U p.2, e⟫_ℝ| ≤ (20 / 3 : ℝ) * (η / r) :=
        memoli_inner_align_bound h0 hxy₁ hx₁_pos hη hr_pos hx₁_gt hdist U e he_norm hx₁_eq
          hUy₁ hUy_bound
      -- Step 4: Project onto W' = W ⊓ (ℝ ∙ e)ᗮ and apply the induction hypothesis at scale 81η.
      let W' : Submodule ℝ E := W ⊓ (ℝ ∙ e)ᗮ
      have hW'_fin : Module.finrank ℝ W' ≤ k := by
        have hadd := Submodule.finrank_add_inf_finrank_orthogonal
          ((Submodule.span_singleton_le_iff_mem e W).mpr he_mem)
        have h1 : Module.finrank ℝ (ℝ ∙ e) = 1 := finrank_span_singleton he_ne
        have hcomm : (ℝ ∙ e)ᗮ ⊓ W = W' := inf_comm _ _
        rw [h1, hcomm] at hadd
        omega
      let P : E →L[ℝ] E := W'.starProjection
      obtain ⟨hP_sub, hR''_dist⟩ := memoli_proj_distortion_bound W hsub hXW hYW hη hr_pos hnorm_le_r
        hdist U hUW e he_mem he_norm hUy_bound hinner_e
      let X'' : Set E := P '' X'
      let Y'' : Set E := P '' (U '' Y')
      let R'' : Set (E × E) := Prod.map P (P ∘ U) '' R'
      have hbX'' : Bornology.IsBounded X'' := by
        obtain ⟨M, hM⟩ := hbX.subset_closedBall (0 : E)
        refine Metric.isBounded_closedBall (x := (0 : E)) (r := M) |>.subset ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (W'.norm_starProjection_apply_le x).trans
          (by simpa only [Metric.mem_closedBall, dist_zero_right] using hM hx)
      have h81η : 0 ≤ 81 * η := mul_nonneg (by norm_num) hη
      obtain ⟨Q', hQ'_orth, hQ'_dist⟩ := ih W' hW'_fin X'' Y'' R''
        ⟨(0, 0), h0, by simp [Prod.map]⟩
        (by rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hxy⟩ := hL x hx
            exact ⟨P (U y), ⟨U y, ⟨y, hy, rfl⟩, rfl⟩, ⟨(x, y), hxy, rfl⟩⟩)
        (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; obtain ⟨x, hx, hxy⟩ := hR y hy
            exact ⟨P x, ⟨x, hx, rfl⟩, ⟨(x, y), hxy, rfl⟩⟩)
        (by rintro _ ⟨p, hp, rfl⟩
            exact ⟨⟨p.1, (hsub hp).1, rfl⟩, ⟨U p.2, ⟨p.2, (hsub hp).2, rfl⟩, rfl⟩⟩)
        hbX'' (by rintro _ ⟨z, -, rfl⟩; exact W'.starProjection_apply_mem z)
        (by rintro _ ⟨z, -, rfl⟩; exact W'.starProjection_apply_mem z) h81η
        (by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact hR''_dist p hp q hq)
      -- Step 5: Compose Q = Q' ∘ U and combine projected and axial error estimates.
      refine ⟨U.trans Q', fun v hv ↦ ?_, fun p hp ↦ ?_⟩
      · rw [LinearIsometryEquiv.trans_apply, hU_orth v hv,
          hQ'_orth v (Submodule.orthogonal_le inf_le_left hv)]
      · have hQ'e : Q' e = e := hQ'_orth e fun w hw ↦
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Submodule.mem_inf.mp hw).2
        have hdecomp : p.1 - (U.trans Q') p.2 =
            (P p.1 - Q' (P (U p.2))) + ⟪p.1 - U p.2, e⟫_ℝ • e := by
          have hx_eq : p.1 = P p.1 + ⟪p.1, e⟫_ℝ • e := (sub_add_cancel _ _).symm.trans
            (congrArg (· + ⟪p.1, e⟫_ℝ • e) (hP_sub p.1 (hXW p.1 (hsub hp).1))).symm
          have hy_eq : U p.2 = P (U p.2) + ⟪U p.2, e⟫_ℝ • e := (sub_add_cancel _ _).symm.trans
            (congrArg (· + ⟪U p.2, e⟫_ℝ • e)
              (hP_sub (U p.2) (hUW p.2 (hYW p.2 (hsub hp).2)))).symm
          rw [LinearIsometryEquiv.trans_apply]
          conv_lhs => rw [hx_eq, hy_eq, map_add, map_smul, hQ'e]
          rw [inner_sub_left, sub_smul]; abel
        have hP_est : ‖P p.1 - Q' (P (U p.2))‖ ≤ 9 * memoliIndConst k * Real.sqrt η := by
          have hq := hQ'_dist (P p.1, P (U p.2)) ⟨p, hp, rfl⟩
          have hsq81 : Real.sqrt (81 * η) = 9 * Real.sqrt η := by
            rw [Real.sqrt_mul (by norm_num), show (81 : ℝ) = 9 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
          rw [hsq81] at hq; linarith
        have he_est : |⟪p.1 - U p.2, e⟫_ℝ| ≤ 4 * Real.sqrt η := by
          have h8η : (20 / 3 : ℝ) * η ≤ 4 * r * Real.sqrt η := by
            have hsq : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη
            nlinarith [Real.sqrt_nonneg η, h4η]
          have hdiv : (20 / 3 : ℝ) * (η / r) ≤ 4 * Real.sqrt η := by
            rw [show (20 / 3 : ℝ) * (η / r) = ((20 / 3 : ℝ) * η) / r by ring, div_le_iff₀ hr_pos]
            linarith [h8η]
          exact (hinner_e p hp).trans hdiv
        calc
          ‖p.1 - (U.trans Q') p.2‖
            ≤ ‖P p.1 - Q' (P (U p.2))‖ + ‖⟪p.1 - U p.2, e⟫_ℝ • e‖ := by
              rw [hdecomp]; exact norm_add_le _ _
          _ = ‖P p.1 - Q' (P (U p.2))‖ + |⟪p.1 - U p.2, e⟫_ℝ| := by
              rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
          _ ≤ 9 * memoliIndConst k * Real.sqrt η + 4 * Real.sqrt η := add_le_add hP_est he_est
          _ = memoliIndConst (k + 1) * Real.sqrt η := by
              change 9 * memoliIndConst k * Real.sqrt η + 4 * Real.sqrt η =
                (9 * memoliIndConst k + 4) * Real.sqrt η
              ring

private lemma correspondenceEGHDist_ne_top_of_isBounded {n : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hbX : Bornology.IsBounded X) (hbY : Bornology.IsBounded Y) :
    Metric.correspondenceEGHDist X Y ≠ ⊤ := by
  let R : Set (X × Y) := Set.univ
  have hR_corr : Metric.IsCorrespondence R := by
    obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨y₀, hy₀⟩ := hY
    exact ⟨fun _ ↦ ⟨⟨y₀, hy₀⟩, trivial⟩, fun _ ↦ ⟨⟨x₀, hx₀⟩, trivial⟩⟩
  let M : ℝ := max (Metric.diam X) (Metric.diam Y)
  have hR_le : Metric.edistortion R ≤ ENNReal.ofReal M := by
    rw [Metric.edistortion_le_iff]
    rintro ⟨x, y⟩ - ⟨x', y'⟩ -
    dsimp only
    rw [edist_dist, Real.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
    refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [dist_nonneg (x := (x : EuclideanSpace ℝ (Fin n))) (y := x'),
        Metric.dist_le_diam_of_mem hbY y.property y'.property,
        le_max_right (Metric.diam X) (Metric.diam Y)]
    · linarith [dist_nonneg (x := (y : EuclideanSpace ℝ (Fin n))) (y := y'),
        Metric.dist_le_diam_of_mem hbX x.property x'.property,
        le_max_left (Metric.diam X) (Metric.diam Y)]
  have hdiv_le : Metric.correspondenceEGHDist X Y ≤ ENNReal.ofReal M / 2 := by
    rw [Metric.correspondenceEGHDist_def]
    exact ENNReal.div_le_div_right ((iInf₂_le R hR_corr).trans hR_le) 2
  have hdiv_fin : ENNReal.ofReal M / 2 ≠ ⊤ := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos zero_lt_two]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hdiv_fin hdiv_le

private lemma euclideanHausdorffEDist_le_memoli_step {n : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hbX : Bornology.IsBounded X) (hbY : Bornology.IsBounded Y)
    {ε : ℝ} (hε : 0 < ε) :
    euclideanHausdorffEDist X Y ≤
      ENNReal.ofReal (memoliConst n *
        Real.sqrt (max (Metric.diam X) (Metric.diam Y) *
          ((Metric.correspondenceEGHDist X Y).toReal + ε))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let M : ℝ := max (Metric.diam X) (Metric.diam Y)
  let d : ℝ := (Metric.correspondenceEGHDist X Y).toReal
  have hfin : Metric.correspondenceEGHDist X Y ≠ ⊤ :=
    correspondenceEGHDist_ne_top_of_isBounded hX hY hbX hbY
  let r : ℝ := d + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
  -- Step 1: Pick a correspondence R with distortion ≤ 2(d + ε).
  have hiInf_lt :
      (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) <
        ENNReal.ofReal (2 * r) := by
    have hcorr_lt : Metric.correspondenceEGHDist X Y < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)
    rw [Metric.correspondenceEGHDist_def] at hcorr_lt
    have h2r : ENNReal.ofReal (2 * r) / 2 = ENNReal.ofReal r := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
        ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    rw [← h2r] at hcorr_lt
    by_contra hge
    exact hcorr_lt.not_ge (ENNReal.div_le_div_right (not_lt.mp hge) 2)
  rw [iInf_lt_iff] at hiInf_lt
  obtain ⟨R, hlt⟩ := hiInf_lt
  rw [iInf_lt_iff] at hlt
  obtain ⟨hR_corr, hR_edist⟩ := hlt
  have hR_dis : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * r := fun p hp q hq ↦
    (Metric.abs_dist_sub_le_distortion (ne_top_of_lt hR_edist) hp hq).trans
      (Metric.distortion_def R ▸ ENNReal.toReal_le_of_le_ofReal (by positivity) hR_edist.le)
  -- Step 2: Translate basepoints to (0, 0) and bound squared-norm distortion by 4Mr.
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨y₀_sub, hxy₀⟩ := hR_corr.1 ⟨x₀, hx₀⟩
  let y₀ : E := y₀_sub
  let X' : Set E := (fun x : E ↦ x - x₀) '' X
  let Y' : Set E := (fun y : E ↦ y - y₀) '' Y
  let R' : Set (E × E) := (fun p : X × Y ↦ ((p.1 : E) - x₀, (p.2 : E) - y₀)) '' R
  have hbX' : Bornology.IsBounded X' := by
    have heq : X' = IsometryEquiv.constVAdd (-x₀) '' X := by ext z; simp [X', sub_eq_neg_add]
    rw [heq]
    exact (IsometryEquiv.constVAdd (-x₀)).isometry.lipschitzWith.isBounded_image hbX
  have hdistR' : ∀ p ∈ R', ∀ q ∈ R', |‖p.1 - q.1‖ ^ 2 - ‖p.2 - q.2‖ ^ 2| ≤ (4 * M) * r := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have hpx : ‖((p.1 : E) - x₀) - ((q.1 : E) - x₀)‖ = dist p.1 q.1 := by
      rw [Subtype.dist_eq, dist_eq_norm]; congr 1; abel
    have hpy : ‖((p.2 : E) - y₀) - ((q.2 : E) - y₀)‖ = dist p.2 q.2 := by
      rw [Subtype.dist_eq, dist_eq_norm]; congr 1; abel
    rw [hpx, hpy, show dist p.1 q.1 ^ 2 - dist p.2 q.2 ^ 2 =
        (dist p.1 q.1 - dist p.2 q.2) * (dist p.1 q.1 + dist p.2 q.2) by ring, abs_mul]
    have hxM : dist p.1 q.1 ≤ M :=
      (Metric.dist_le_diam_of_mem hbX p.1.property q.1.property).trans (le_max_left _ _)
    have hyM : dist p.2 q.2 ≤ M :=
      (Metric.dist_le_diam_of_mem hbY p.2.property q.2.property).trans (le_max_right _ _)
    have hsum : |dist p.1 q.1 + dist p.2 q.2| ≤ 2 * M := by
      rw [abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]; linarith
    calc
      |dist p.1 q.1 - dist p.2 q.2| * |dist p.1 q.1 + dist p.2 q.2|
        ≤ (2 * r) * (2 * M) :=
          mul_le_mul (hR_dis p hp q hq) hsum (abs_nonneg _) (by positivity)
      _ = (4 * M) * r := by ring
  -- Step 3: Align X' and Y' via memoli_induction and shift back to an ambient isometry T.
  have hfin_top : Module.finrank ℝ (⊤ : Submodule ℝ E) ≤ n := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨Q, _, hQ_dist⟩ := memoli_induction n (⊤ : Submodule ℝ E) hfin_top X' Y' R'
    ⟨(⟨x₀, hx₀⟩, y₀_sub), hxy₀, by simp [y₀]⟩
    (by rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hxy⟩ := hR_corr.1 ⟨x, hx⟩
        exact ⟨(y : E) - y₀, ⟨y, y.property, rfl⟩, ⟨(⟨x, hx⟩, y), hxy, rfl⟩⟩)
    (by rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hxy⟩ := hR_corr.2 ⟨y, hy⟩
        exact ⟨(x : E) - x₀, ⟨x, x.property, rfl⟩, ⟨(x, ⟨y, hy⟩), hxy, rfl⟩⟩)
    (by rintro _ ⟨p, _, rfl⟩; exact ⟨⟨p.1, p.1.property, rfl⟩, ⟨p.2, p.2.property, rfl⟩⟩)
    hbX' (fun _ _ ↦ Submodule.mem_top) (fun _ _ ↦ Submodule.mem_top)
    (by positivity : 0 ≤ (4 * M) * r) hdistR'
  let T : E ≃ᵢ E :=
    (IsometryEquiv.constVAdd (-y₀)).trans
      (Q.toIsometryEquiv.trans (IsometryEquiv.constVAdd x₀))
  have hT_apply : ∀ y : E, T y = x₀ + Q (y - y₀) := fun y ↦ by
    simp [T, vadd_eq_add, sub_eq_neg_add]
  have hbound_val : memoliIndConst n * Real.sqrt ((4 * M) * r) =
      memoliConst n * Real.sqrt (M * r) := by
    rw [show (4 * M) * r = 4 * (M * r) by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      ← mul_assoc, mul_comm (memoliIndConst n) 2, two_mul_memoliIndConst]
  have hT_dist : ∀ p ∈ R, dist (p.1 : E) (T p.2) ≤ memoliConst n * Real.sqrt (M * r) :=
    fun p hp ↦ by
      rw [hT_apply, dist_eq_norm, show (p.1 : E) - (x₀ + Q ((p.2 : E) - y₀)) =
          ((p.1 : E) - x₀) - Q ((p.2 : E) - y₀) by abel]
      exact (hQ_dist _ ⟨p, hp, rfl⟩).trans_eq hbound_val
  refine (iInf_le _ T).trans (Metric.hausdorffEDist_le_of_mem_edist ?_ ?_)
  · intro x hx
    obtain ⟨y, hxy⟩ := hR_corr.1 ⟨x, hx⟩
    exact ⟨T y, Set.mem_image_of_mem T y.property,
      edist_dist x (T y) ▸ ENNReal.ofReal_le_ofReal (hT_dist (⟨x, hx⟩, y) hxy)⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxy⟩ := hR_corr.2 ⟨y, hy⟩
    exact ⟨x, x.property, edist_dist (T y) x ▸ dist_comm (T y) x ▸
      ENNReal.ofReal_le_ofReal (hT_dist (x, ⟨y, hy⟩) hxy)⟩

/-- Mémoli's quadratic-root bound (extended Hausdorff version): for nonempty bounded subsets
`X, Y` of `EuclideanSpace ℝ (Fin n)`, `euclideanHausdorffEDist X Y` is at most
`ENNReal.ofReal (memoliConst n * (max (Metric.diam X) (Metric.diam Y)) ^ (1 / 2 : ℝ) *`
`(Metric.correspondenceEGHDist X Y).toReal ^ (1 / 2 : ℝ))`. -/
theorem euclideanHausdorffEDist_le_memoli_of_isBounded {n : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hbX : Bornology.IsBounded X) (hbY : Bornology.IsBounded Y) :
    euclideanHausdorffEDist X Y ≤
      ENNReal.ofReal (memoliConst n *
        (max (Metric.diam X) (Metric.diam Y)) ^ (1 / 2 : ℝ) *
        (Metric.correspondenceEGHDist X Y).toReal ^ (1 / 2 : ℝ)) := by
  let M : ℝ := max (Metric.diam X) (Metric.diam Y)
  have hM : 0 ≤ M := le_max_of_le_left Metric.diam_nonneg
  let d : ℝ := (Metric.correspondenceEGHDist X Y).toReal
  have hsqrt_eq : memoliConst n * Real.sqrt (M * d) =
      memoliConst n * M ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul hM d, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, mul_assoc]
  rw [← hsqrt_eq]
  have hstep : ∀ m : ℕ, euclideanHausdorffEDist X Y ≤
      ENNReal.ofReal (memoliConst n * Real.sqrt (M * (d + 1 / ((m : ℝ) + 1)))) :=
    fun m ↦ euclideanHausdorffEDist_le_memoli_step hX hY hbX hbY (by positivity)
  have htend : Tendsto
      (fun m : ℕ ↦ ENNReal.ofReal (memoliConst n * Real.sqrt (M * (d + 1 / ((m : ℝ) + 1)))))
      atTop (𝓝 (ENNReal.ofReal (memoliConst n * Real.sqrt (M * d)))) := by
    have hinner : Tendsto (fun m : ℕ ↦ d + 1 / ((m : ℝ) + 1)) atTop (𝓝 d) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using tendsto_const_nhds.add h0
    have hmul1 : Tendsto (fun m : ℕ ↦ M * (d + 1 / ((m : ℝ) + 1))) atTop (𝓝 (M * d)) :=
      tendsto_const_nhds.mul hinner
    have hsq : Tendsto (fun m : ℕ ↦ Real.sqrt (M * (d + 1 / ((m : ℝ) + 1))))
        atTop (𝓝 (Real.sqrt (M * d))) :=
      (Real.continuous_sqrt.tendsto _).comp hmul1
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.mul hsq)
  exact ge_of_tendsto htend (Eventually.of_forall hstep)

/-- Mémoli's quadratic-root bound (real Hausdorff version): for nonempty bounded subsets
`X, Y` of `EuclideanSpace ℝ (Fin n)`, `euclideanHausdorffDist X Y` is at most
`memoliConst n * (max (Metric.diam X) (Metric.diam Y)) ^ (1 / 2 : ℝ) *`
`(Metric.correspondenceEGHDist X Y).toReal ^ (1 / 2 : ℝ)`. -/
theorem euclideanHausdorffDist_le_memoli_of_isBounded {n : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hbX : Bornology.IsBounded X) (hbY : Bornology.IsBounded Y) :
    euclideanHausdorffDist X Y ≤
      memoliConst n * (max (Metric.diam X) (Metric.diam Y)) ^ (1 / 2 : ℝ) *
        (Metric.correspondenceEGHDist X Y).toReal ^ (1 / 2 : ℝ) := by
  have hnonneg : 0 ≤ memoliConst n * (max (Metric.diam X) (Metric.diam Y)) ^ (1 / 2 : ℝ) *
      (Metric.correspondenceEGHDist X Y).toReal ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (memoliConst_pos n).le
      (Real.rpow_nonneg (le_max_of_le_left Metric.diam_nonneg) _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  rw [euclideanHausdorffDist_def]
  exact ENNReal.toReal_le_of_le_ofReal hnonneg
    (euclideanHausdorffEDist_le_memoli_of_isBounded hX hY hbX hbY)

/-- Combined two-sided comparison on nonempty compact subsets `X, Y` of
`EuclideanSpace ℝ (Fin n)`: `GromovHausdorff.ghDist X Y ≤ euclideanHausdorffDist X Y` and
`euclideanHausdorffDist X Y` is at most
`memoliConst n * (max (Metric.diam X) (Metric.diam Y)) ^ (1 / 2 : ℝ) *`
`(GromovHausdorff.ghDist X Y) ^ (1 / 2 : ℝ)`. -/
theorem ghDist_le_euclideanHausdorffDist_and_le_memoli_of_isCompact {n : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))}
    [Nonempty X] [CompactSpace X] [Nonempty Y] [CompactSpace Y] :
    GromovHausdorff.ghDist X Y ≤ euclideanHausdorffDist X Y ∧
      euclideanHausdorffDist X Y ≤
        memoliConst n * (max (Metric.diam X) (Metric.diam Y)) ^ (1 / 2 : ℝ) *
          (GromovHausdorff.ghDist X Y) ^ (1 / 2 : ℝ) := by
  refine ⟨ghDist_le_euclideanHausdorffDist, ?_⟩
  have hX : X.Nonempty := Set.nonempty_coe_sort.mp ‹_›
  have hY : Y.Nonempty := Set.nonempty_coe_sort.mp ‹_›
  have hbX : Bornology.IsBounded X := (isCompact_iff_compactSpace.mpr ‹_›).isBounded
  have hbY : Bornology.IsBounded Y := (isCompact_iff_compactSpace.mpr ‹_›).isBounded
  simpa only [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist] using
    euclideanHausdorffDist_le_memoli_of_isBounded hX hY hbX hbY

end MemoliInequality

/-! ### Planar Segment Witnesses -/

section PlanarWitnesses

/-- The coordinate axis segment of length `L` along basis direction `i : Fin 2` in
`EuclideanSpace ℝ (Fin 2)`: `{t • e_i | t ∈ [0, L]}`. -/
@[expose] noncomputable def planarAxisSegment (i : Fin 2) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun t : ℝ ↦ EuclideanSpace.single i t) '' Set.Icc 0 L

/-- Equational unfolding of `EuclideanGeometry.planarAxisSegment`. -/
theorem planarAxisSegment_def (i : Fin 2) (L : ℝ) :
    planarAxisSegment i L = (fun t : ℝ ↦ EuclideanSpace.single i t) '' Set.Icc 0 L :=
  rfl

/-- Membership characterization for `EuclideanGeometry.planarAxisSegment`. -/
@[simp, grind =]
theorem mem_planarAxisSegment_iff {i : Fin 2} {L : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarAxisSegment i L ↔ p i ∈ Set.Icc 0 L ∧ ∀ j : Fin 2, j ≠ i → p j = 0 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simpa using ht, fun j hj ↦ by simp [hj]⟩
  · rintro ⟨hi, hj⟩
    refine ⟨p i, hi, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, hj j hji]

private lemma isCompact_planarAxisSegment (i : Fin 2) (L : ℝ) :
    IsCompact (planarAxisSegment i L) := by
  have hisom : Isometry (fun t : ℝ ↦ EuclideanSpace.single i t) :=
    fun s t ↦ PiLp.edist_single_same 2 (fun _ : Fin 2 ↦ ℝ) i s t
  exact isCompact_Icc.image hisom.continuous

private lemma nonempty_planarAxisSegment (i : Fin 2) {L : ℝ} (hL : 0 ≤ L) :
    (planarAxisSegment i L).Nonempty :=
  ⟨EuclideanSpace.single i 0, ⟨0, ⟨le_rfl, hL⟩, rfl⟩⟩

private lemma diam_planarAxisSegment (i : Fin 2) {L : ℝ} (hL : 0 ≤ L) :
    Metric.diam (planarAxisSegment i L) = L := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le hL ?_) ?_
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [PiLp.dist_single_same 2 (fun _ : Fin 2 ↦ ℝ) i, Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
  · have h0 : EuclideanSpace.single i 0 ∈ planarAxisSegment i L := ⟨0, ⟨le_rfl, hL⟩, rfl⟩
    have hLmem : EuclideanSpace.single i L ∈ planarAxisSegment i L := ⟨L, ⟨hL, le_rfl⟩, rfl⟩
    calc
      L = dist (EuclideanSpace.single i 0) (EuclideanSpace.single i L) := by
        rw [PiLp.dist_single_same 2 (fun _ : Fin 2 ↦ ℝ) i, Real.dist_eq, zero_sub, abs_neg,
          abs_of_nonneg hL]
      _ ≤ Metric.diam (planarAxisSegment i L) :=
        Metric.dist_le_diam_of_mem (isCompact_planarAxisSegment i L).isBounded h0 hLmem

private def planarRot90 : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[-p 1, p 0]
  invFun q := !₂[q 1, -q 0]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.dist_eq, add_comm]

private lemma planarRot90_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 p = !₂[-p 1, p 0] := rfl

private lemma planarRot90_symm_apply (q : EuclideanSpace ℝ (Fin 2)) :
    planarRot90.symm q = !₂[q 1, -q 0] := rfl

/-- Rotating the horizontal unit segment `[0, 1] × {0}` by 90 degrees onto `{0} × [0, 1]` yields
extended Euclidean Hausdorff distance zero. -/
theorem euclideanHausdorffEDist_planarAxisSegment_zero_one_unit_rot :
    euclideanHausdorffEDist (planarAxisSegment 0 1) (planarAxisSegment 1 1) = 0 := by
  rw [euclideanHausdorffEDist_def, ← nonpos_iff_eq_zero]
  refine (iInf_le _ planarRot90.symm).trans_eq ?_
  have him : planarRot90.symm '' planarAxisSegment 1 1 = planarAxisSegment 0 1 := by
    ext p
    simp only [Set.mem_image, mem_planarAxisSegment_iff]
    constructor
    · rintro ⟨q, ⟨hq1, hq0⟩, rfl⟩
      rw [planarRot90_symm_apply]
      refine ⟨by simpa using hq1, fun j hj ↦ ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · simpa using hq0 0 (by decide)
    · rintro ⟨hp0, hp1⟩
      refine ⟨planarRot90 p, ?_, planarRot90.symm_apply_apply p⟩
      rw [planarRot90_apply]
      refine ⟨by simpa using hp0, fun j hj ↦ ?_⟩
      fin_cases j
      · simpa using hp1 1 (by decide)
      · exact absurd rfl hj
  rw [him, Metric.hausdorffEDist_self]

/-- Rotating the horizontal unit segment `[0, 1] × {0}` by 90 degrees onto `{0} × [0, 1]` yields
real Euclidean Hausdorff distance zero. -/
theorem euclideanHausdorffDist_planarAxisSegment_zero_one_unit_rot :
    euclideanHausdorffDist (planarAxisSegment 0 1) (planarAxisSegment 1 1) = 0 := by
  simp [euclideanHausdorffDist_def, euclideanHausdorffEDist_planarAxisSegment_zero_one_unit_rot]

/-- The horizontal unit segment `[0, 1] × {0}` and length-2 segment `[0, 2] × {0}` have
strictly positive Euclidean Hausdorff distance (in fact at least `1 / 2`). -/
theorem euclideanHausdorffDist_planarAxisSegment_zero_one_two_pos :
    0 < euclideanHausdorffDist (planarAxisSegment 0 1) (planarAxisSegment 0 2) := by
  have h12 : (1 / 2 : ℝ) ≤ euclideanHausdorffDist (planarAxisSegment 0 1)
      (planarAxisSegment 0 2) := by
    have hX : (planarAxisSegment 0 1).Nonempty := nonempty_planarAxisSegment 0 zero_le_one
    have hY : (planarAxisSegment 0 2).Nonempty := nonempty_planarAxisSegment 0 zero_le_two
    have hbX : Bornology.IsBounded (planarAxisSegment 0 1) :=
      (isCompact_planarAxisSegment 0 1).isBounded
    have hbY : Bornology.IsBounded (planarAxisSegment 0 2) :=
      (isCompact_planarAxisSegment 0 2).isBounded
    have hfin : euclideanHausdorffEDist (planarAxisSegment 0 1) (planarAxisSegment 0 2) ≠ ⊤ :=
      euclideanHausdorffEDist_ne_top_of_isBounded hX hY hbX hbY
    have hed : ENNReal.ofReal (1 / 2 : ℝ) ≤
        euclideanHausdorffEDist (planarAxisSegment 0 1) (planarAxisSegment 0 2) := by
      rw [euclideanHausdorffEDist_def]
      refine le_iInf fun T ↦ ?_
      by_contra hlt
      have hcomm : Metric.hausdorffEDist (T '' planarAxisSegment 0 2) (planarAxisSegment 0 1) <
          ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [Metric.hausdorffEDist_comm]; exact not_le.mp hlt
      let p₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 0
      let p₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
      have hp₀ : T p₀ ∈ T '' planarAxisSegment 0 2 :=
        Set.mem_image_of_mem T ⟨0, ⟨le_rfl, zero_le_two⟩, rfl⟩
      have hp₂ : T p₂ ∈ T '' planarAxisSegment 0 2 :=
        Set.mem_image_of_mem T ⟨2, ⟨zero_le_two, le_rfl⟩, rfl⟩
      obtain ⟨a, ha, hda⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hp₀ hcomm
      obtain ⟨b, hb, hdb⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hp₂ hcomm
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hda hdb
      have hab : dist a b ≤ 1 := by
        simpa [diam_planarAxisSegment 0 zero_le_one] using Metric.dist_le_diam_of_mem hbX ha hb
      have hp02 : dist (T p₀) (T p₂) = 2 := by
        rw [T.isometry.dist_eq, PiLp.dist_single_same 2 (fun _ : Fin 2 ↦ ℝ) 0, Real.dist_eq,
          zero_sub, abs_neg]
        norm_num
      linarith [dist_triangle4 (T p₀) a b (T p₂), dist_comm b (T p₂)]
    rw [euclideanHausdorffDist_def]
    exact (ENNReal.toReal_ofReal (by norm_num)).symm.trans_le (ENNReal.toReal_mono hfin hed)
  linarith

end PlanarWitnesses

end EuclideanGeometry
