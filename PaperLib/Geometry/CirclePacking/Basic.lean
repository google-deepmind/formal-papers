module

public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Circle Packings in the Unit Disk, Triangulation Interstices, and Planar Map Orientation

This module provides the canonical Layer 3 foundations for circle packings of finite simple graphs
in the complex plane $\mathbb{C}$ and the open unit disk $\mathbb{D}$, together with their
combinatorial triangulation-with-boundary structures and orientation-matching conditions:

1. **Planar disks, circles, annuli, and directions**: `unitDisk`, `closedUnitDisk`, `unitCircle`,
   `annulus`, `closedAnnulus`, `unitDir`, and exact distance characterizations of disjoint open
   disks (`disjoint_ball_iff`) and intersecting closed disks (`inter_closedBall_nonempty_iff`).
2. **Circle packings in $\mathbb{C}$ and $\mathbb{D}$**: `CirclePacking`, `DiskCirclePacking`,
   and `RootedDiskCirclePacking` with full simp/intro/projection APIs, center injectivity, and
   tangency characterizations.
3. **Interstice complements and geometric triangulation packings**: `packingIntersticeComplement`,
   `IsTriangulationDiskPacking`, and `IsRootedTriangulationPacking`.
4. **Combinatorial triangulations with boundary and counterclockwise orientation**:
   `IsTriangulationWithBoundary`, `IsRootedTriangulationWithBoundary`, `ccwAngle` in $[0, 2\pi)$,
   `RespectsPlanarMapOrientation`, `IsOrientedTriangulationDiskPacking`, and
   `IsOrientedRootedTriangulationPacking`.
5. **Concrete standard Lean axioms positive and negative witnesses**: the 2-vertex packing on `Fin
   2`
   (`twoVertex_rootedDiskCirclePacking`, `not_isTriangulationDiskPacking_twoVertex`,
   `not_isRootedTriangulationPacking_twoVertex`), overlapping-disk non-packing
   (`not_circlePacking_constant_center`), and the 4-vertex tetrahedral packing of $K_4$ on `Fin 4`
   (`tetra_rootedDiskCirclePacking`, `tetra_isRootedTriangulationPacking`).

## Main declarations

- `PlanarPacking.unitDisk`, `PlanarPacking.closedUnitDisk`, `PlanarPacking.unitCircle`,
  `PlanarPacking.annulus`, `PlanarPacking.closedAnnulus`, `PlanarPacking.unitDir`,
  `PlanarPacking.disjoint_ball_iff`, `PlanarPacking.inter_closedBall_nonempty_iff`.
- `PlanarPacking.CirclePacking`, `PlanarPacking.DiskCirclePacking`,
  `PlanarPacking.RootedDiskCirclePacking`.
- `PlanarPacking.packingIntersticeComplement`, `PlanarPacking.IsTriangulationDiskPacking`,
  `PlanarPacking.IsRootedTriangulationPacking`.
- `PlanarPacking.IsTriangulationWithBoundary`, `PlanarPacking.IsRootedTriangulationWithBoundary`,
  `PlanarPacking.ccwAngle`, `PlanarPacking.RespectsPlanarMapOrientation`,
  `PlanarPacking.IsOrientedTriangulationDiskPacking`,
  `PlanarPacking.IsOrientedRootedTriangulationPacking`.
- `PlanarPacking.twoVertex_rootedDiskCirclePacking`,
  `PlanarPacking.not_circlePacking_constant_center`,
  `PlanarPacking.not_isTriangulationDiskPacking_twoVertex`,
  `PlanarPacking.not_isRootedTriangulationPacking_twoVertex`,
  `PlanarPacking.tetra_rootedDiskCirclePacking`,
  `PlanarPacking.tetra_isRootedTriangulationPacking`.
-/

@[expose] public section

namespace PlanarPacking

section DiskAndAnnulus

/-- The open unit disk `𝔻 = {z : ℂ | ‖z‖ < 1}` in the complex plane. -/
noncomputable def unitDisk : Set ℂ := Metric.ball (0 : ℂ) 1

/-- The closed unit disk `𝔻̄ = {z : ℂ | ‖z‖ ≤ 1}` in the complex plane. -/
noncomputable def closedUnitDisk : Set ℂ := Metric.closedBall (0 : ℂ) 1

/-- The unit circle `∂𝔻 = {z : ℂ | ‖z‖ = 1}` in the complex plane. -/
noncomputable def unitCircle : Set ℂ := Metric.sphere (0 : ℂ) 1

/-- Definitional unfolding of `unitDisk`. -/
lemma unitDisk_def : unitDisk = Metric.ball (0 : ℂ) 1 := rfl

/-- Definitional unfolding of `closedUnitDisk`. -/
lemma closedUnitDisk_def : closedUnitDisk = Metric.closedBall (0 : ℂ) 1 := rfl

/-- Definitional unfolding of `unitCircle`. -/
lemma unitCircle_def : unitCircle = Metric.sphere (0 : ℂ) 1 := rfl

@[simp]
lemma mem_unitDisk {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 := by
  simp [unitDisk]

@[simp]
lemma mem_closedUnitDisk {z : ℂ} : z ∈ closedUnitDisk ↔ ‖z‖ ≤ 1 := by
  simp [closedUnitDisk]

@[simp]
lemma mem_unitCircle {z : ℂ} : z ∈ unitCircle ↔ ‖z‖ = 1 := by
  simp [unitCircle]

/-- The origin belongs to the open unit disk `unitDisk`. -/
lemma zero_mem_unitDisk : (0 : ℂ) ∈ unitDisk := by
  simp

/-- The origin belongs to the closed unit disk `closedUnitDisk`. -/
lemma zero_mem_closedUnitDisk : (0 : ℂ) ∈ closedUnitDisk := by
  simp

/-- The open unit disk is contained in the closed unit disk. -/
lemma unitDisk_subset_closedUnitDisk : unitDisk ⊆ closedUnitDisk :=
  Metric.ball_subset_closedBall

/-- The unit circle is contained in the closed unit disk. -/
lemma unitCircle_subset_closedUnitDisk : unitCircle ⊆ closedUnitDisk :=
  Metric.sphere_subset_closedBall

/-- The open unit disk and the unit circle are disjoint. -/
lemma disjoint_unitDisk_unitCircle : Disjoint unitDisk unitCircle := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [mem_unitDisk] at hz1
  rw [mem_unitCircle] at hz2
  linarith

/-- The open annulus `A_z(r₁, r₂) = {w : ℂ | r₁ < dist w z ∧ dist w z < r₂}` centered at `z`. -/
def annulus (z : ℂ) (r₁ r₂ : ℝ) : Set ℂ :=
  {w : ℂ | r₁ < dist w z ∧ dist w z < r₂}

/-- The closed annulus `{w : ℂ | r₁ ≤ dist w z ∧ dist w z ≤ r₂}` centered at `z`. -/
def closedAnnulus (z : ℂ) (r₁ r₂ : ℝ) : Set ℂ :=
  {w : ℂ | r₁ ≤ dist w z ∧ dist w z ≤ r₂}

/-- Definitional unfolding of `annulus`. -/
lemma annulus_def (z : ℂ) (r₁ r₂ : ℝ) :
    annulus z r₁ r₂ = {w : ℂ | r₁ < dist w z ∧ dist w z < r₂} := rfl

/-- Definitional unfolding of `closedAnnulus`. -/
lemma closedAnnulus_def (z : ℂ) (r₁ r₂ : ℝ) :
    closedAnnulus z r₁ r₂ = {w : ℂ | r₁ ≤ dist w z ∧ dist w z ≤ r₂} := rfl

@[simp]
lemma mem_annulus {z w : ℂ} {r₁ r₂ : ℝ} :
    w ∈ annulus z r₁ r₂ ↔ r₁ < dist w z ∧ dist w z < r₂ :=
  Iff.rfl

@[simp]
lemma mem_closedAnnulus {z w : ℂ} {r₁ r₂ : ℝ} :
    w ∈ closedAnnulus z r₁ r₂ ↔ r₁ ≤ dist w z ∧ dist w z ≤ r₂ :=
  Iff.rfl

/-- Membership in `annulus 0 r₁ r₂` in terms of `‖w‖`. -/
lemma mem_annulus_zero {w : ℂ} {r₁ r₂ : ℝ} :
    w ∈ annulus 0 r₁ r₂ ↔ r₁ < ‖w‖ ∧ ‖w‖ < r₂ := by
  simp [annulus]

/-- Membership in `closedAnnulus 0 r₁ r₂` in terms of `‖w‖`. -/
lemma mem_closedAnnulus_zero {w : ℂ} {r₁ r₂ : ℝ} :
    w ∈ closedAnnulus 0 r₁ r₂ ↔ r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂ := by
  simp [closedAnnulus]

/-- The open annulus `annulus z r₁ r₂` equals `Metric.ball z r₂ \ Metric.closedBall z r₁`. -/
lemma annulus_eq_ball_diff_closedBall (z : ℂ) (r₁ r₂ : ℝ) :
    annulus z r₁ r₂ = Metric.ball z r₂ \ Metric.closedBall z r₁ := by
  ext w
  simp [annulus, and_comm]

/-- The closed annulus `closedAnnulus z r₁ r₂` equals
`Metric.closedBall z r₂ \ Metric.ball z r₁`. -/
lemma closedAnnulus_eq_closedBall_diff_ball (z : ℂ) (r₁ r₂ : ℝ) :
    closedAnnulus z r₁ r₂ = Metric.closedBall z r₂ \ Metric.ball z r₁ := by
  ext w
  simp [closedAnnulus, and_comm]

/-- Every open annulus is contained in the corresponding closed annulus. -/
lemma annulus_subset_closedAnnulus (z : ℂ) (r₁ r₂ : ℝ) :
    annulus z r₁ r₂ ⊆ closedAnnulus z r₁ r₂ :=
  fun _ hw ↦ ⟨le_of_lt hw.1, le_of_lt hw.2⟩

/-- The open annulus `annulus z r₁ r₂` is contained in `Metric.ball z r₂`. -/
lemma annulus_subset_ball (z : ℂ) (r₁ r₂ : ℝ) :
    annulus z r₁ r₂ ⊆ Metric.ball z r₂ :=
  fun _ hw ↦ hw.2

/-- The closed annulus `closedAnnulus z r₁ r₂` is contained in `Metric.closedBall z r₂`. -/
lemma closedAnnulus_subset_closedBall (z : ℂ) (r₁ r₂ : ℝ) :
    closedAnnulus z r₁ r₂ ⊆ Metric.closedBall z r₂ :=
  fun _ hw ↦ hw.2

/-- Monotonicity of open annuli under expanding radial bounds. -/
lemma annulus_mono {z : ℂ} {r₁ r₂ s₁ s₂ : ℝ} (h₁ : s₁ ≤ r₁) (h₂ : r₂ ≤ s₂) :
    annulus z r₁ r₂ ⊆ annulus z s₁ s₂ :=
  fun _ hw ↦ ⟨lt_of_le_of_lt h₁ hw.1, lt_of_lt_of_le hw.2 h₂⟩

/-- Monotonicity of closed annuli under expanding radial bounds. -/
lemma closedAnnulus_mono {z : ℂ} {r₁ r₂ s₁ s₂ : ℝ} (h₁ : s₁ ≤ r₁) (h₂ : r₂ ≤ s₂) :
    closedAnnulus z r₁ r₂ ⊆ closedAnnulus z s₁ s₂ :=
  fun _ hw ↦ ⟨le_trans h₁ hw.1, le_trans hw.2 h₂⟩

/-- Normalized unit direction vector of `z : ℂ`, defaulting to `1` at `z = 0`. -/
noncomputable def unitDir (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / ‖z‖

/-- Definitional unfolding of `unitDir`. -/
lemma unitDir_def (z : ℂ) : unitDir z = if z = 0 then 1 else z / ‖z‖ := rfl

@[simp]
lemma norm_unitDir (z : ℂ) : ‖unitDir z‖ = 1 := by
  by_cases hz : z = 0
  · simp [unitDir, hz]
  · simp [unitDir, hz]

@[simp]
lemma norm_mul_unitDir (z : ℂ) : (‖z‖ : ℂ) * unitDir z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [unitDir, hz, ↓reduceIte]
    exact mul_div_cancel₀ z (by exact_mod_cast norm_ne_zero_iff.mpr hz)

/-- Every unit direction vector is nonzero. -/
lemma unitDir_ne_zero (z : ℂ) : unitDir z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_unitDir]; exact one_ne_zero)

private lemma dist_weightedMidpoint_left {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hsum : 0 < r₁ + r₂) :
    dist (z₁ + ((r₁ / (r₁ + r₂) : ℝ) : ℂ) * (z₂ - z₁)) z₁ =
      (r₁ / (r₁ + r₂)) * dist z₁ z₂ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hr₁ hsum.le), ← dist_eq_norm, dist_comm]

private lemma dist_weightedMidpoint_right {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₂ : 0 ≤ r₂) (hsum : 0 < r₁ + r₂) :
    dist (z₁ + ((r₁ / (r₁ + r₂) : ℝ) : ℂ) * (z₂ - z₁)) z₂ =
      (r₂ / (r₁ + r₂)) * dist z₁ z₂ := by
  have hsub : z₁ + ((r₁ / (r₁ + r₂) : ℝ) : ℂ) * (z₂ - z₁) - z₂ =
      -((r₂ / (r₁ + r₂) : ℝ) : ℂ) * (z₂ - z₁) := by
    push_cast
    have hne : (r₁ : ℂ) + r₂ ≠ 0 := by exact_mod_cast hsum.ne'
    calc z₁ + (r₁ : ℂ) / (r₁ + r₂) * (z₂ - z₁) - z₂
      _ = ((r₁ : ℂ) / (r₁ + r₂) - ((r₁ : ℂ) + r₂) / (r₁ + r₂)) * (z₂ - z₁) := by
        rw [div_self hne]; ring
      _ = -((r₂ : ℂ) / (r₁ + r₂)) * (z₂ - z₁) := by ring
  rw [dist_eq_norm, hsub, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hr₂ hsum.le), ← dist_eq_norm, dist_comm]

/-- Two open disks `Metric.ball z₁ r₁` and `Metric.ball z₂ r₂` in `ℂ` with positive radii are
disjoint if and only if `r₁ + r₂ ≤ dist z₁ z₂`. -/
theorem disjoint_ball_iff {z₁ z₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Disjoint (Metric.ball z₁ r₁) (Metric.ball z₂ r₂) ↔ r₁ + r₂ ≤ dist z₁ z₂ := by
  refine ⟨fun h ↦ ?_, Metric.ball_disjoint_ball⟩
  by_contra! hlt
  have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  let w : ℂ := z₁ + ((r₁ / (r₁ + r₂) : ℝ) : ℂ) * (z₂ - z₁)
  have hw₁ : w ∈ Metric.ball z₁ r₁ := by
    rw [Metric.mem_ball, dist_weightedMidpoint_left hr₁.le hsum]
    calc (r₁ / (r₁ + r₂)) * dist z₁ z₂
      _ < (r₁ / (r₁ + r₂)) * (r₁ + r₂) := mul_lt_mul_of_pos_left hlt (div_pos hr₁ hsum)
      _ = r₁ := div_mul_cancel₀ r₁ hsum.ne'
  have hw₂ : w ∈ Metric.ball z₂ r₂ := by
    rw [Metric.mem_ball, dist_weightedMidpoint_right hr₂.le hsum]
    calc (r₂ / (r₁ + r₂)) * dist z₁ z₂
      _ < (r₂ / (r₁ + r₂)) * (r₁ + r₂) := mul_lt_mul_of_pos_left hlt (div_pos hr₂ hsum)
      _ = r₂ := div_mul_cancel₀ r₂ hsum.ne'
  exact Set.disjoint_left.mp h hw₁ hw₂

/-- Two closed disks `Metric.closedBall z₁ r₁` and `Metric.closedBall z₂ r₂` in `ℂ` with
non-negative radii intersect if and only if `dist z₁ z₂ ≤ r₁ + r₂`. -/
theorem inter_closedBall_nonempty_iff {z₁ z₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (Metric.closedBall z₁ r₁ ∩ Metric.closedBall z₂ r₂).Nonempty ↔ dist z₁ z₂ ≤ r₁ + r₂ := by
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    rw [Metric.mem_closedBall] at hw₁ hw₂
    calc dist z₁ z₂ ≤ dist z₁ w + dist w z₂ := dist_triangle z₁ w z₂
      _ = dist w z₁ + dist w z₂ := by rw [dist_comm z₁ w]
      _ ≤ r₁ + r₂ := add_le_add hw₁ hw₂
  · intro hdist
    rcases eq_or_lt_of_le (add_nonneg hr₁ hr₂) with hzero | hsum
    · have hdist0 : dist z₁ z₂ = 0 := le_antisymm (hdist.trans_eq hzero.symm) dist_nonneg
      have heq : z₁ = z₂ := dist_eq_zero.mp hdist0
      refine ⟨z₁, Metric.mem_closedBall_self hr₁, ?_⟩
      simpa [heq] using Metric.mem_closedBall_self (x := z₂) hr₂
    · refine ⟨z₁ + ((r₁ / (r₁ + r₂) : ℝ) : ℂ) * (z₂ - z₁), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_weightedMidpoint_left hr₁ hsum]
        calc (r₁ / (r₁ + r₂)) * dist z₁ z₂
          _ ≤ (r₁ / (r₁ + r₂)) * (r₁ + r₂) :=
            mul_le_mul_of_nonneg_left hdist (div_nonneg hr₁ hsum.le)
          _ = r₁ := div_mul_cancel₀ r₁ hsum.ne'
      · rw [Metric.mem_closedBall, dist_weightedMidpoint_right hr₂ hsum]
        calc (r₂ / (r₁ + r₂)) * dist z₁ z₂
          _ ≤ (r₂ / (r₁ + r₂)) * (r₁ + r₂) :=
            mul_le_mul_of_nonneg_left hdist (div_nonneg hr₂ hsum.le)
          _ = r₂ := div_mul_cancel₀ r₂ hsum.ne'

end DiskAndAnnulus

section CirclePackingDefs

/-- A circle packing of a simple graph `G` in `ℂ` consists of positive radii `r : V → ℝ` and
centers `c : V → ℂ` such that distinct open disks `Metric.ball (c v) (r v)` are pairwise disjoint
and two distinct vertices are adjacent in `G` if and only if their circles are externally
tangent. -/
structure CirclePacking {V : Type*} (G : SimpleGraph V) (c : V → ℂ) (r : V → ℝ) : Prop where
  /-- Every circle in the packing has strictly positive radius. -/
  r_pos : ∀ v, 0 < r v
  /-- Distinct vertices correspond to open disks with disjoint interiors. -/
  disjoint_ball :
    Pairwise fun u v ↦ Disjoint (Metric.ball (c u) (r u)) (Metric.ball (c v) (r v))
  /-- Distinct vertices are adjacent in `G` iff their circles are externally tangent. -/
  adj_iff_tangent : ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ dist (c u) (c v) = r u + r v)

/-- A circle packing of `(G, boundary)` in the unit disk `𝔻`: boundary circles are internally
tangent to `∂𝔻` (`‖c v‖ + r v = 1`) and interior circles lie strictly inside `𝔻`
(`‖c v‖ + r v < 1`). -/
structure DiskCirclePacking {V : Type*} (G : SimpleGraph V) (boundary : Set V)
    (c : V → ℂ) (r : V → ℝ) : Prop extends CirclePacking G c r where
  /-- Every boundary circle is internally tangent to the unit circle `∂𝔻`. -/
  boundary_tangent : ∀ ⦃v⦄, v ∈ boundary → ‖c v‖ + r v = 1
  /-- Every interior circle lies strictly inside the open unit disk `𝔻`. -/
  interior_in_disk : ∀ ⦃v⦄, v ∉ boundary → ‖c v‖ + r v < 1

/-- A rooted circle packing of `(G, boundary, ρ)` in `𝔻`: the root `ρ` does not belong to
`boundary` and its circle is centered at the origin (`c ρ = 0`). -/
structure RootedDiskCirclePacking {V : Type*} (G : SimpleGraph V) (boundary : Set V) (ρ : V)
    (c : V → ℂ) (r : V → ℝ) : Prop extends DiskCirclePacking G boundary c r where
  /-- The root vertex does not belong to the outer boundary. -/
  root_not_mem_boundary : ρ ∉ boundary
  /-- The circle of the root vertex is centered at the origin. -/
  center_root : c ρ = 0

variable {V : Type*} {G : SimpleGraph V} {boundary : Set V} {ρ : V} {c : V → ℂ} {r : V → ℝ}

@[simp]
lemma circlePacking_iff :
    CirclePacking G c r ↔
      (∀ v, 0 < r v) ∧
      Pairwise (fun u v ↦ Disjoint (Metric.ball (c u) (r u)) (Metric.ball (c v) (r v))) ∧
      ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ dist (c u) (c v) = r u + r v) :=
  ⟨fun h ↦ ⟨h.r_pos, h.disjoint_ball, h.adj_iff_tangent⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

@[simp]
lemma diskCirclePacking_iff :
    DiskCirclePacking G boundary c r ↔
      CirclePacking G c r ∧
      (∀ ⦃v⦄, v ∈ boundary → ‖c v‖ + r v = 1) ∧
      (∀ ⦃v⦄, v ∉ boundary → ‖c v‖ + r v < 1) :=
  ⟨fun h ↦ ⟨h.toCirclePacking, h.boundary_tangent, h.interior_in_disk⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

@[simp]
lemma rootedDiskCirclePacking_iff :
    RootedDiskCirclePacking G boundary ρ c r ↔
      DiskCirclePacking G boundary c r ∧ ρ ∉ boundary ∧ c ρ = 0 :=
  ⟨fun h ↦ ⟨h.toDiskCirclePacking, h.root_not_mem_boundary, h.center_root⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace CirclePacking

/-- Every radius in a circle packing is non-negative. -/
lemma r_nonneg (hp : CirclePacking G c r) (v : V) : 0 ≤ r v :=
  (hp.r_pos v).le

/-- In a circle packing, distinct circle centers are at distance at least `r u + r v`. -/
lemma add_r_le_dist (hp : CirclePacking G c r) {u v : V} (hne : u ≠ v) :
    r u + r v ≤ dist (c u) (c v) :=
  (disjoint_ball_iff (hp.r_pos u) (hp.r_pos v)).mp (hp.disjoint_ball hne)

/-- Constructor for `CirclePacking` from center-distance separation `r u + r v ≤ dist (c u) (c v)`
and tangency characterization of adjacency. -/
lemma of_add_r_le_dist (hr : ∀ v, 0 < r v)
    (hdist : ∀ ⦃u v⦄, u ≠ v → r u + r v ≤ dist (c u) (c v))
    (hadj : ∀ ⦃u v⦄, u ≠ v → (G.Adj u v ↔ dist (c u) (c v) = r u + r v)) :
    CirclePacking G c r where
  r_pos := hr
  disjoint_ball _ _ hne := (disjoint_ball_iff (hr _) (hr _)).mpr (hdist hne)
  adj_iff_tangent := hadj

/-- Distinct vertices in a circle packing have strictly positive distance between their centers. -/
lemma dist_pos_of_ne (hp : CirclePacking G c r) {u v : V} (hne : u ≠ v) :
    0 < dist (c u) (c v) :=
  lt_of_lt_of_le (add_pos (hp.r_pos u) (hp.r_pos v)) (hp.add_r_le_dist hne)

/-- The center map of a circle packing is injective. -/
lemma c_injective (hp : CirclePacking G c r) : Function.Injective c := by
  intro u v huv
  by_contra hne
  exact (hp.dist_pos_of_ne hne).ne' (dist_eq_zero.mpr huv)

/-- Adjacent vertices in a circle packing have centers at distance `r u + r v`. -/
lemma dist_eq_add_r_of_adj (hp : CirclePacking G c r) {u v : V} (hadj : G.Adj u v) :
    dist (c u) (c v) = r u + r v :=
  (hp.adj_iff_tangent hadj.ne).mp hadj

/-- Distinct vertices whose centers lie at distance `r u + r v` are adjacent in `G`. -/
lemma adj_of_dist_eq_add_r (hp : CirclePacking G c r) {u v : V} (hne : u ≠ v)
    (hdist : dist (c u) (c v) = r u + r v) : G.Adj u v :=
  (hp.adj_iff_tangent hne).mpr hdist

/-- If every radius in a circle packing is at most `ε`, every edge has Euclidean center distance at
most `2 * ε`. -/
lemma dist_le_two_mul_of_adj (hp : CirclePacking G c r) {ε : ℝ} (hε : ∀ w, r w ≤ ε)
    {u v : V} (hadj : G.Adj u v) : dist (c u) (c v) ≤ 2 * ε := by
  rw [hp.dist_eq_add_r_of_adj hadj]
  linarith [hε u, hε v]

/-- In a circle packing, the closed disks of two distinct vertices intersect if and only if the
vertices are adjacent in `G`. -/
lemma inter_closedBall_nonempty_iff_adj (hp : CirclePacking G c r) {u v : V} (hne : u ≠ v) :
    (Metric.closedBall (c u) (r u) ∩ Metric.closedBall (c v) (r v)).Nonempty ↔ G.Adj u v := by
  rw [inter_closedBall_nonempty_iff (hp.r_nonneg u) (hp.r_nonneg v), hp.adj_iff_tangent hne]
  exact ⟨fun h ↦ le_antisymm h (hp.add_r_le_dist hne), le_of_eq⟩

end CirclePacking

namespace DiskCirclePacking

/-- Every vertex in a disk circle packing satisfies `‖c v‖ + r v ≤ 1`. -/
lemma norm_add_r_le_one (hp : DiskCirclePacking G boundary c r) (v : V) :
    ‖c v‖ + r v ≤ 1 := by
  by_cases hv : v ∈ boundary
  · exact (hp.boundary_tangent hv).le
  · exact (hp.interior_in_disk hv).le

/-- Every circle in a disk circle packing has radius at most `1`. -/
lemma r_le_one (hp : DiskCirclePacking G boundary c r) (v : V) : r v ≤ 1 := by
  linarith [hp.norm_add_r_le_one v, norm_nonneg (c v)]

/-- Every circle center in a disk circle packing has norm strictly less than `1`. -/
lemma norm_center_lt_one (hp : DiskCirclePacking G boundary c r) (v : V) : ‖c v‖ < 1 := by
  linarith [hp.norm_add_r_le_one v, hp.r_pos v]

/-- Every circle center in a disk circle packing belongs to `unitDisk`. -/
lemma center_mem_unitDisk (hp : DiskCirclePacking G boundary c r) (v : V) :
    c v ∈ unitDisk :=
  mem_unitDisk.mpr (hp.norm_center_lt_one v)

/-- Every open circle disk in a disk circle packing is contained in `unitDisk`. -/
lemma ball_subset_unitDisk (hp : DiskCirclePacking G boundary c r) (v : V) :
    Metric.ball (c v) (r v) ⊆ unitDisk := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [mem_unitDisk]
  have htri : ‖z‖ ≤ ‖z - c v‖ + ‖c v‖ := by
    calc ‖z‖ = ‖(z - c v) + c v‖ := by ring_nf
      _ ≤ ‖z - c v‖ + ‖c v‖ := norm_add_le _ _
  linarith [hp.norm_add_r_le_one v]

/-- Every closed circle disk in a disk circle packing is contained in `closedUnitDisk`. -/
lemma closedBall_subset_closedUnitDisk (hp : DiskCirclePacking G boundary c r) (v : V) :
    Metric.closedBall (c v) (r v) ⊆ closedUnitDisk := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  rw [mem_closedUnitDisk]
  have htri : ‖z‖ ≤ ‖z - c v‖ + ‖c v‖ := by
    calc ‖z‖ = ‖(z - c v) + c v‖ := by ring_nf
      _ ≤ ‖z - c v‖ + ‖c v‖ := norm_add_le _ _
  linarith [hp.norm_add_r_le_one v]

/-- If a disk circle packing has another vertex `u ≠ v`, then `r v < 1`. -/
lemma r_lt_one_of_ne (hp : DiskCirclePacking G boundary c r) {u v : V} (hne : u ≠ v) :
    r v < 1 := by
  have hdist : r u + r v ≤ dist (c u) (c v) := hp.add_r_le_dist hne
  have htri : dist (c u) (c v) ≤ ‖c u‖ + ‖c v‖ := by
    rw [dist_eq_norm]
    exact norm_sub_le (c u) (c v)
  linarith [hp.norm_add_r_le_one u, hp.norm_add_r_le_one v, hp.r_pos u]

/-- A closed circle disk in a disk circle packing meets `unitCircle` if and only if its vertex
belongs to `boundary`. -/
lemma inter_closedBall_unitCircle_nonempty_iff_mem_boundary
    (hp : DiskCirclePacking G boundary c r) {v : V} :
    (Metric.closedBall (c v) (r v) ∩ unitCircle).Nonempty ↔ v ∈ boundary := by
  constructor
  · rintro ⟨w, hw_ball, hw_circ⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hw_ball
    rw [mem_unitCircle] at hw_circ
    have htri : ‖w‖ ≤ ‖w - c v‖ + ‖c v‖ := by
      calc ‖w‖ = ‖(w - c v) + c v‖ := by ring_nf
        _ ≤ ‖w - c v‖ + ‖c v‖ := norm_add_le _ _
    by_contra hnot
    linarith [hp.interior_in_disk hnot]
  · intro hv
    have htan : ‖c v‖ + r v = 1 := hp.boundary_tangent hv
    refine ⟨unitDir (c v), ?_, mem_unitCircle.mpr (norm_unitDir (c v))⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : unitDir (c v) - c v = ((1 - ‖c v‖ : ℝ) : ℂ) * unitDir (c v) := by
      calc unitDir (c v) - c v
        _ = unitDir (c v) - (‖c v‖ : ℂ) * unitDir (c v) := by rw [norm_mul_unitDir]
        _ = ((1 - ‖c v‖ : ℝ) : ℂ) * unitDir (c v) := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, norm_unitDir, mul_one,
      Real.norm_of_nonneg (by linarith [hp.r_pos v])]
    linarith

end DiskCirclePacking

namespace RootedDiskCirclePacking

/-- In a rooted disk circle packing, the root radius `r ρ` is strictly less than `1`. -/
lemma r_root_lt_one (hp : RootedDiskCirclePacking G boundary ρ c r) : r ρ < 1 := by
  have h := hp.interior_in_disk hp.root_not_mem_boundary
  rwa [hp.center_root, norm_zero, zero_add] at h

/-- For any non-root vertex `v ≠ ρ` in a rooted disk circle packing, `r ρ + r v ≤ ‖c v‖`. -/
lemma add_r_le_norm_of_ne (hp : RootedDiskCirclePacking G boundary ρ c r) {v : V} (hv : v ≠ ρ) :
    r ρ + r v ≤ ‖c v‖ := by
  have h := hp.add_r_le_dist hv.symm
  rwa [hp.center_root, dist_zero_left] at h

/-- For any non-root vertex `v ≠ ρ` in a rooted disk circle packing, `r ρ ≤ ‖c v‖ - r v`. -/
lemma r_root_le_norm_sub_r_of_ne (hp : RootedDiskCirclePacking G boundary ρ c r) {v : V}
    (hv : v ≠ ρ) : r ρ ≤ ‖c v‖ - r v :=
  le_sub_iff_add_le.mpr (hp.add_r_le_norm_of_ne hv)

/-- For any non-root vertex `v ≠ ρ` in a rooted disk circle packing, `0 < ‖c v‖ - r v`. -/
lemma pos_norm_sub_r_of_ne (hp : RootedDiskCirclePacking G boundary ρ c r) {v : V} (hv : v ≠ ρ) :
    0 < ‖c v‖ - r v :=
  lt_of_lt_of_le (hp.r_pos ρ) (hp.r_root_le_norm_sub_r_of_ne hv)

/-- For any non-root vertex `v ≠ ρ` in a rooted disk circle packing, `0 < ‖c v‖`. -/
lemma norm_pos_of_ne (hp : RootedDiskCirclePacking G boundary ρ c r) {v : V} (hv : v ≠ ρ) :
    0 < ‖c v‖ :=
  lt_of_lt_of_le (add_pos (hp.r_pos ρ) (hp.r_pos v)) (hp.add_r_le_norm_of_ne hv)

/-- For any non-root vertex `v ≠ ρ` in a rooted disk circle packing, `c v ≠ 0`. -/
lemma center_ne_zero_of_ne (hp : RootedDiskCirclePacking G boundary ρ c r) {v : V} (hv : v ≠ ρ) :
    c v ≠ 0 :=
  norm_pos_iff.mp (hp.norm_pos_of_ne hv)

/-- For any non-root vertex `v ≠ ρ` in a rooted disk circle packing,
`0 ∉ Metric.ball (c v) (r v)`. -/
lemma zero_notMem_ball_of_ne (hp : RootedDiskCirclePacking G boundary ρ c r) {v : V}
    (hv : v ≠ ρ) : (0 : ℂ) ∉ Metric.ball (c v) (r v) := by
  rw [Metric.mem_ball, dist_zero_left]
  linarith [hp.pos_norm_sub_r_of_ne hv]

/-- For any non-root vertex `v ≠ ρ` in a rooted disk circle packing,
`0 ∉ Metric.closedBall (c v) (r v)`. -/
lemma zero_notMem_closedBall_of_ne (hp : RootedDiskCirclePacking G boundary ρ c r) {v : V}
    (hv : v ≠ ρ) : (0 : ℂ) ∉ Metric.closedBall (c v) (r v) := by
  rw [Metric.mem_closedBall, dist_zero_left]
  linarith [hp.pos_norm_sub_r_of_ne hv]

/-- For any non-root vertex `v ≠ ρ` in a rooted disk circle packing, `Metric.ball (c v) (r v)` is
contained in the closed annulus `closedAnnulus 0 (r ρ) 1`. -/
lemma ball_subset_closedAnnulus_of_ne (hp : RootedDiskCirclePacking G boundary ρ c r) {v : V}
    (hv : v ≠ ρ) : Metric.ball (c v) (r v) ⊆ closedAnnulus 0 (r ρ) 1 := by
  intro z hz
  rw [mem_closedAnnulus_zero]
  refine ⟨?_, (mem_unitDisk.mp (hp.ball_subset_unitDisk v hz)).le⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have htri : ‖c v‖ ≤ ‖z‖ + ‖z - c v‖ := by
    calc ‖c v‖ = ‖z - (z - c v)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖z - c v‖ := norm_sub_le z (z - c v)
  linarith [hp.add_r_le_norm_of_ne hv]

end RootedDiskCirclePacking

end CirclePackingDefs

section TriangulationPackings

/-- The interstice complement of a circle packing inside the open unit disk `𝔻`: all points of
`unitDisk` lying outside every closed packing disk `Metric.closedBall (c u) (r u)`. -/
noncomputable def packingIntersticeComplement {V : Type*} (c : V → ℂ) (r : V → ℝ) : Set ℂ :=
  unitDisk \ ⋃ u : V, Metric.closedBall (c u) (r u)

/-- Definitional unfolding of `packingIntersticeComplement`. -/
lemma packingIntersticeComplement_def {V : Type*} (c : V → ℂ) (r : V → ℝ) :
    packingIntersticeComplement c r = unitDisk \ ⋃ u : V, Metric.closedBall (c u) (r u) := rfl

@[simp]
lemma mem_packingIntersticeComplement {V : Type*} {c : V → ℂ} {r : V → ℝ} {z : ℂ} :
    z ∈ packingIntersticeComplement c r ↔ ‖z‖ < 1 ∧ ∀ u : V, r u < dist z (c u) := by
  simp [packingIntersticeComplement, not_le]

/-- A disk circle packing of `(G, boundary)` is a triangulation disk packing if every connected
component of the interstice complement in `𝔻` meets only pairwise adjacent circles, and any
component whose closure touches `∂𝔻` meets only boundary circles. -/
structure IsTriangulationDiskPacking {V : Type*} (G : SimpleGraph V) (boundary : Set V)
    (c : V → ℂ) (r : V → ℝ) : Prop extends DiskCirclePacking G boundary c r where
  /-- Distinct circles meeting the closure of a common interstice component are adjacent in `G`. -/
  interstice_adj :
    ∀ z ∈ packingIntersticeComplement c r, ∀ ⦃u v : V⦄, u ≠ v →
      (closure (connectedComponentIn (packingIntersticeComplement c r) z) ∩
        Metric.closedBall (c u) (r u)).Nonempty →
      (closure (connectedComponentIn (packingIntersticeComplement c r) z) ∩
        Metric.closedBall (c v) (r v)).Nonempty → G.Adj u v
  /-- Any circle meeting the closure of an interstice component that touches `∂𝔻` belongs to
  `boundary`. -/
  interstice_boundary :
    ∀ z ∈ packingIntersticeComplement c r,
      (closure (connectedComponentIn (packingIntersticeComplement c r) z) ∩
        unitCircle).Nonempty →
      ∀ ⦃u : V⦄,
      (closure (connectedComponentIn (packingIntersticeComplement c r) z) ∩
        Metric.closedBall (c u) (r u)).Nonempty → u ∈ boundary

/-- A rooted triangulation packing in `𝔻` is a rooted disk circle packing that is also a
triangulation disk packing and whose every interstice component (together with the centers of all
non-root circles meeting its closure) lies in a strict open half-plane through the origin. -/
structure IsRootedTriangulationPacking {V : Type*} (G : SimpleGraph V) (boundary : Set V) (ρ : V)
    (c : V → ℂ) (r : V → ℝ) : Prop extends
    RootedDiskCirclePacking G boundary ρ c r, IsTriangulationDiskPacking G boundary c r where
  /-- Every interstice component closure and the centers of all non-root circles touching it lie in
  a common open half-plane `{p | 0 < (p / w).re}`. -/
  interstice_halfPlane :
    ∀ z ∈ packingIntersticeComplement c r, ∃ w : ℂ, w ≠ 0 ∧
      (∀ p ∈ closure (connectedComponentIn (packingIntersticeComplement c r) z),
        0 < (p / w).re) ∧
      (∀ u : V, u ≠ ρ →
        (closure (connectedComponentIn (packingIntersticeComplement c r) z) ∩
          Metric.closedBall (c u) (r u)).Nonempty → 0 < (c u / w).re)

variable {V : Type*} {G : SimpleGraph V} {boundary : Set V} {ρ : V} {c : V → ℂ} {r : V → ℝ}

@[simp]
lemma isTriangulationDiskPacking_iff :
    IsTriangulationDiskPacking G boundary c r ↔
      DiskCirclePacking G boundary c r ∧
      (∀ z ∈ packingIntersticeComplement c r, ∀ ⦃u v : V⦄, u ≠ v →
        (closure (connectedComponentIn (packingIntersticeComplement c r) z) ∩
          Metric.closedBall (c u) (r u)).Nonempty →
        (closure (connectedComponentIn (packingIntersticeComplement c r) z) ∩
          Metric.closedBall (c v) (r v)).Nonempty → G.Adj u v) ∧
      (∀ z ∈ packingIntersticeComplement c r,
        (closure (connectedComponentIn (packingIntersticeComplement c r) z) ∩
          unitCircle).Nonempty →
        ∀ ⦃u : V⦄,
        (closure (connectedComponentIn (packingIntersticeComplement c r) z) ∩
          Metric.closedBall (c u) (r u)).Nonempty → u ∈ boundary) :=
  ⟨fun h ↦ ⟨h.toDiskCirclePacking, h.interstice_adj, h.interstice_boundary⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

@[simp]
lemma isRootedTriangulationPacking_iff :
    IsRootedTriangulationPacking G boundary ρ c r ↔
      RootedDiskCirclePacking G boundary ρ c r ∧
      IsTriangulationDiskPacking G boundary c r ∧
      (∀ z ∈ packingIntersticeComplement c r, ∃ w : ℂ, w ≠ 0 ∧
        (∀ p ∈ closure (connectedComponentIn (packingIntersticeComplement c r) z),
          0 < (p / w).re) ∧
        (∀ u : V, u ≠ ρ →
          (closure (connectedComponentIn (packingIntersticeComplement c r) z) ∩
            Metric.closedBall (c u) (r u)).Nonempty → 0 < (c u / w).re)) :=
  ⟨fun h ↦ ⟨h.toRootedDiskCirclePacking, h.toIsTriangulationDiskPacking, h.interstice_halfPlane⟩,
    fun ⟨h1, h2, h3⟩ ↦
      { toRootedDiskCirclePacking := h1
        interstice_adj := h2.interstice_adj
        interstice_boundary := h2.interstice_boundary
        interstice_halfPlane := h3 }⟩

end TriangulationPackings

/-! ### Combinatorial triangulations with boundary and planar map orientation -/

section CombinatorialTriangulationAndOrientation

variable {V : Type*}

/-- A finite simple combinatorial planar map `(M, d_out)` on `G` is a **triangulation with
boundary** if `G` is `2`-vertex-connected (guaranteeing `|V| ≥ 3`, connectedness, and that the
outer face `d_out` is a simple cycle) and every face other than the outer face is a triangle. -/
structure IsTriangulationWithBoundary {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) : Prop where
  /-- The underlying simple graph is `2`-vertex-connected. -/
  isVertexConnected_two : G.IsVertexConnected 2
  /-- Every non-outer face has facial length `3`. -/
  inner_face_triangle : ∀ ⦃d : G.Dart⦄, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d

/-- A **rooted triangulation with boundary** `(M, d_out, ρ)` is a triangulation with boundary
together with an interior root vertex `ρ` not lying on the outer face `d_out`. -/
structure IsRootedTriangulationWithBoundary {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (ρ : V) : Prop extends
    IsTriangulationWithBoundary M d_out where
  /-- The root vertex does not lie on the outer face. -/
  root_not_onOuter : ¬ SimpleGraph.onOuter M d_out ρ

@[simp]
lemma isTriangulationWithBoundary_iff {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} :
    IsTriangulationWithBoundary M d_out ↔
      G.IsVertexConnected 2 ∧
      ∀ ⦃d : G.Dart⦄, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d :=
  ⟨fun h ↦ ⟨h.isVertexConnected_two, h.inner_face_triangle⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

@[simp]
lemma isRootedTriangulationWithBoundary_iff {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} {ρ : V} :
    IsRootedTriangulationWithBoundary M d_out ρ ↔
      IsTriangulationWithBoundary M d_out ∧ ¬ SimpleGraph.onOuter M d_out ρ :=
  ⟨fun h ↦ ⟨h.toIsTriangulationWithBoundary, h.root_not_onOuter⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Counterclockwise directed angle from `z₁ : ℂ` to `z₂ : ℂ`, taking values in `[0, 2π)`:
`arg(z₂ / z₁)` when non-negative, and `arg(z₂ / z₁) + 2π` otherwise. -/
noncomputable def ccwAngle (z₁ z₂ : ℂ) : ℝ :=
  if 0 ≤ Complex.arg (z₂ / z₁) then Complex.arg (z₂ / z₁) else Complex.arg (z₂ / z₁) + 2 * Real.pi

/-- Definitional unfolding of `ccwAngle`. -/
lemma ccwAngle_def (z₁ z₂ : ℂ) :
    ccwAngle z₁ z₂ =
      if 0 ≤ Complex.arg (z₂ / z₁) then Complex.arg (z₂ / z₁)
      else Complex.arg (z₂ / z₁) + 2 * Real.pi := rfl

lemma ccwAngle_nonneg (z₁ z₂ : ℂ) : 0 ≤ ccwAngle z₁ z₂ := by
  dsimp [ccwAngle]
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg (z₂ / z₁)]

lemma ccwAngle_lt_two_pi (z₁ z₂ : ℂ) : ccwAngle z₁ z₂ < 2 * Real.pi := by
  dsimp [ccwAngle]
  split_ifs with h
  · linarith [Complex.arg_le_pi (z₂ / z₁), Real.pi_pos]
  · linarith

lemma ccwAngle_eq_of_div_eq {z₁ z₂ w₁ w₂ : ℂ} (h : z₂ / z₁ = w₂ / w₁) :
    ccwAngle z₁ z₂ = ccwAngle w₁ w₂ := by
  simp [ccwAngle, h]

/-- Scaling both vectors by a common nonzero complex factor preserves `ccwAngle`. -/
lemma ccwAngle_mul_left {a : ℂ} (ha : a ≠ 0) (z₁ z₂ : ℂ) :
    ccwAngle (a * z₁) (a * z₂) = ccwAngle z₁ z₂ :=
  ccwAngle_eq_of_div_eq (mul_div_mul_left z₂ z₁ ha)

/-- Scaling either vector by a strictly positive real scalar preserves `ccwAngle`. -/
lemma ccwAngle_pos_smul {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (z₁ z₂ : ℂ) :
    ccwAngle ((s₁ : ℂ) * z₁) ((s₂ : ℂ) * z₂) = ccwAngle z₁ z₂ := by
  have hdiv : ((s₂ : ℂ) * z₂) / ((s₁ : ℂ) * z₁) = ((s₂ / s₁ : ℝ) : ℂ) * (z₂ / z₁) := by
    push_cast; ring
  have harg : Complex.arg (((s₂ : ℂ) * z₂) / ((s₁ : ℂ) * z₁)) = Complex.arg (z₂ / z₁) := by
    rw [hdiv, Complex.arg_ofReal_mul (div_pos hs₂ hs₁)]
  simp [ccwAngle, harg]

/-- A circle packing `(c, r)` of `G` in `𝔻` **respects the counterclockwise orientation** of a
combinatorial planar map `(M, d_out)` when:
1. at every vertex `v`, the cyclic neighbor permutation `M.rot` advances strictly counterclockwise
   around `c v` among outgoing center-difference vectors `c d.snd - c d.fst`; and
2. along the outer face `d_out`, the forward facial walk `M.facePerm` advances strictly
   counterclockwise along the boundary tangency points `unitDir (c d.fst)` on `∂𝔻`.

Condition (2) rules out orientation-reversing reflections even on `K₃` (where every vertex has
degree `2` so condition (1) holds vacuously). -/
structure RespectsPlanarMapOrientation {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (c : V → ℂ) : Prop where
  /-- At every vertex, `M.rot` is the immediate counterclockwise successor among neighbor rays. -/
  rot_ccw : ∀ ⦃d d' : G.Dart⦄, d'.fst = d.fst → d' ≠ d → d' ≠ M.rot d →
    ccwAngle (c d.snd - c d.fst) (c (M.rot d).snd - c d.fst) <
      ccwAngle (c d.snd - c d.fst) (c d'.snd - c d.fst)
  /-- Along the outer face, `M.facePerm` is the immediate counterclockwise successor on `∂𝔻`. -/
  outer_ccw : ∀ ⦃d d' : G.Dart⦄, M.SameFace d_out d → M.SameFace d_out d' →
    d' ≠ d → d' ≠ M.facePerm d →
    ccwAngle (unitDir (c d.fst)) (unitDir (c (M.facePerm d).fst)) <
      ccwAngle (unitDir (c d.fst)) (unitDir (c d'.fst))

@[simp]
lemma respectsPlanarMapOrientation_iff {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} {c : V → ℂ} :
    RespectsPlanarMapOrientation M d_out c ↔
      (∀ ⦃d d' : G.Dart⦄, d'.fst = d.fst → d' ≠ d → d' ≠ M.rot d →
        ccwAngle (c d.snd - c d.fst) (c (M.rot d).snd - c d.fst) <
          ccwAngle (c d.snd - c d.fst) (c d'.snd - c d.fst)) ∧
      (∀ ⦃d d' : G.Dart⦄, M.SameFace d_out d → M.SameFace d_out d' →
        d' ≠ d → d' ≠ M.facePerm d →
        ccwAngle (unitDir (c d.fst)) (unitDir (c (M.facePerm d).fst)) <
          ccwAngle (unitDir (c d.fst)) (unitDir (c d'.fst))) :=
  ⟨fun h ↦ ⟨h.rot_ccw, h.outer_ccw⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- An **oriented triangulation disk packing** of a combinatorial planar map `(M, d_out)` is an
`IsTriangulationDiskPacking` of `(G, {v | onOuter M d_out v})` respecting the counterclockwise
orientation of `(M, d_out)`. -/
structure IsOrientedTriangulationDiskPacking {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (c : V → ℂ) (r : V → ℝ) : Prop extends
    IsTriangulationDiskPacking G {v | SimpleGraph.onOuter M d_out v} c r,
    RespectsPlanarMapOrientation M d_out c

/-- An **oriented rooted triangulation packing** of `(M, d_out, ρ)` is an
`IsRootedTriangulationPacking` of `(G, {v | onOuter M d_out v}, ρ)` respecting the counterclockwise
orientation of `(M, d_out)`. -/
structure IsOrientedRootedTriangulationPacking {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (ρ : V) (c : V → ℂ) (r : V → ℝ) : Prop extends
    IsRootedTriangulationPacking G {v | SimpleGraph.onOuter M d_out v} ρ c r,
    RespectsPlanarMapOrientation M d_out c

/-- Projection from an oriented rooted triangulation packing to an oriented triangulation disk
packing. -/
lemma IsOrientedRootedTriangulationPacking.toIsOrientedTriangulationDiskPacking
    {G : SimpleGraph V} {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} {ρ : V}
    {c : V → ℂ} {r : V → ℝ}
    (h : IsOrientedRootedTriangulationPacking M d_out ρ c r) :
    IsOrientedTriangulationDiskPacking M d_out c r where
  toIsTriangulationDiskPacking := h.toIsTriangulationDiskPacking
  rot_ccw := h.rot_ccw
  outer_ccw := h.outer_ccw

end CombinatorialTriangulationAndOrientation

section ConcreteInstances

/-- Center map for the 2-vertex rooted disk circle packing on `Fin 2`. -/
noncomputable def twoVertexCenter (v : Fin 2) : ℂ :=
  if v = 0 then 0 else 2 / 3

/-- Radius map for the 2-vertex rooted disk circle packing on `Fin 2`. -/
noncomputable def twoVertexRadius (_ : Fin 2) : ℝ := 1 / 3

private lemma dist_twoVertexCenter_eq_add_twoVertexRadius {u v : Fin 2} (hne : u ≠ v) :
    dist (twoVertexCenter u) (twoVertexCenter v) = twoVertexRadius u + twoVertexRadius v := by
  fin_cases u <;> fin_cases v
  · contradiction
  · simp [twoVertexCenter, twoVertexRadius, dist_eq_norm]; norm_num
  · simp [twoVertexCenter, twoVertexRadius, dist_eq_norm]; norm_num
  · contradiction

/-- Positive witness: the complete graph `⊤` on `Fin 2` with boundary `{1}` and root `0` admits a
rooted disk circle packing with centers `0, 2/3` and radii `1/3, 1/3`. -/
theorem twoVertex_rootedDiskCirclePacking :
    RootedDiskCirclePacking (⊤ : SimpleGraph (Fin 2)) ({1} : Set (Fin 2)) 0
      twoVertexCenter twoVertexRadius where
  toCirclePacking := CirclePacking.of_add_r_le_dist
    (fun _ ↦ by norm_num [twoVertexRadius])
    (fun _ _ hne ↦ (dist_twoVertexCenter_eq_add_twoVertexRadius hne).ge)
    (fun _ _ hne ↦ by simp [hne, dist_twoVertexCenter_eq_add_twoVertexRadius hne])
  boundary_tangent v hv := by
    rw [Set.mem_singleton_iff] at hv
    subst hv
    simp [twoVertexCenter, twoVertexRadius]
    norm_num
  interior_in_disk v hv := by
    rw [Set.mem_singleton_iff] at hv
    fin_cases v
    · simp [twoVertexCenter, twoVertexRadius]; norm_num
    · contradiction
  root_not_mem_boundary := by simp
  center_root := rfl

/-- Negative witness: overlapping unit circles centered at `0` on `Fin 2` do not form a
`CirclePacking`. -/
theorem not_circlePacking_constant_center :
    ¬ CirclePacking (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) (fun _ ↦ 1) := by
  intro hp
  have h := hp.add_r_le_dist (by decide : (0 : Fin 2) ≠ 1)
  simp at h
  linarith

/-- Negative witness: the 2-vertex rooted disk circle packing on `Fin 2` is not a triangulation
disk packing, since the imaginary segment from `i/3` to `i` links the root circle `0` to `∂𝔻`
inside a single interstice component. -/
theorem not_isTriangulationDiskPacking_twoVertex :
    ¬ IsTriangulationDiskPacking (⊤ : SimpleGraph (Fin 2)) ({1} : Set (Fin 2))
      twoVertexCenter twoVertexRadius := by
  intro hp
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) * Complex.I
  have hf : Continuous f := Complex.continuous_ofReal.mul continuous_const
  let I : Set ℝ := Set.Ioo (1 / 3 : ℝ) 1
  have hS_sub : f '' I ⊆ packingIntersticeComplement twoVertexCenter twoVertexRadius := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    rw [mem_packingIntersticeComplement]
    refine ⟨?_, fun u ↦ ?_⟩
    · simp [f, Real.norm_of_nonneg (by linarith : 0 ≤ t), ht2]
    · fin_cases u
      · change twoVertexRadius 0 < dist (f t) (twoVertexCenter 0)
        simp only [f, twoVertexCenter, twoVertexRadius, ↓reduceIte, dist_zero_right, norm_mul,
          Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ t)]
        exact ht1
      · change twoVertexRadius 1 < dist (f t) (twoVertexCenter 1)
        rw [dist_eq_norm]
        have hre : (2 / 3 : ℝ) ≤ ‖f t - twoVertexCenter 1‖ := by
          have h := Complex.abs_re_le_norm (f t - twoVertexCenter 1)
          have hval : (f t - twoVertexCenter 1).re = -(2 / 3 : ℝ) := by
            simp [f, twoVertexCenter]
          rw [hval, abs_neg, abs_of_nonneg (by norm_num)] at h
          exact h
        have hr : twoVertexRadius 1 = 1 / 3 := rfl
        linarith
  have hz₀_mem_S : f (1 / 2) ∈ f '' I := ⟨1 / 2, by constructor <;> norm_num, rfl⟩
  have hz₀ : f (1 / 2) ∈ packingIntersticeComplement twoVertexCenter twoVertexRadius :=
    hS_sub hz₀_mem_S
  have hS_comp : f '' I ⊆
      connectedComponentIn (packingIntersticeComplement twoVertexCenter twoVertexRadius)
        (f (1 / 2)) :=
    (isPreconnected_Ioo.image f hf.continuousOn).subset_connectedComponentIn hz₀_mem_S hS_sub
  have hcl_sub : f '' Set.Icc (1 / 3 : ℝ) 1 ⊆
      closure (connectedComponentIn (packingIntersticeComplement twoVertexCenter twoVertexRadius)
        (f (1 / 2))) := by
    calc f '' Set.Icc (1 / 3 : ℝ) 1
      _ = f '' closure I := by rw [closure_Ioo (by norm_num : (1 / 3 : ℝ) ≠ 1)]
      _ ⊆ closure (f '' I) := image_closure_subset_closure_image hf
      _ ⊆ closure (connectedComponentIn _ (f (1 / 2))) := closure_mono hS_comp
  have hcirc : (closure (connectedComponentIn
      (packingIntersticeComplement twoVertexCenter twoVertexRadius) (f (1 / 2))) ∩
      unitCircle).Nonempty := by
    refine ⟨f 1, hcl_sub ⟨1, by constructor <;> norm_num, rfl⟩, ?_⟩
    simp [f]
  have hroot : (closure (connectedComponentIn
      (packingIntersticeComplement twoVertexCenter twoVertexRadius) (f (1 / 2))) ∩
      Metric.closedBall (twoVertexCenter 0) (twoVertexRadius 0)).Nonempty := by
    refine ⟨f (1 / 3), hcl_sub ⟨1 / 3, by constructor <;> norm_num, rfl⟩, ?_⟩
    simp [f, twoVertexCenter, twoVertexRadius, dist_eq_norm]
  have hmem : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) :=
    hp.interstice_boundary (f (1 / 2)) hz₀ hcirc hroot
  simp at hmem

/-- Negative witness: the 2-vertex rooted disk circle packing on `Fin 2` is not a rooted
triangulation packing. -/
theorem not_isRootedTriangulationPacking_twoVertex :
    ¬ IsRootedTriangulationPacking (⊤ : SimpleGraph (Fin 2)) ({1} : Set (Fin 2)) 0
      twoVertexCenter twoVertexRadius :=
  fun hp ↦ not_isTriangulationDiskPacking_twoVertex hp.toIsTriangulationDiskPacking

/-- Unit direction vectors for the 4-vertex tetrahedral packing on `Fin 4`: `0` at the origin and
`1, 2, 3` at the cube roots of unity `1, (-1 ± i√3)/2`. -/
noncomputable def tetraUnitDir (v : Fin 4) : ℂ :=
  match v with
  | 0 => 0
  | 1 => 1
  | 2 => ⟨-1 / 2, Real.sqrt 3 / 2⟩
  | 3 => ⟨-1 / 2, -Real.sqrt 3 / 2⟩

/-- Center map for the 4-vertex tetrahedral triangulation $K_4$ (`⊤ : SimpleGraph (Fin 4)`), with
interior root `0` at the origin and three boundary circles at radius `4 - 2√3`. -/
noncomputable def tetraCenter (v : Fin 4) : ℂ :=
  ((4 - 2 * Real.sqrt 3 : ℝ) : ℂ) * tetraUnitDir v

/-- Radius map for the 4-vertex tetrahedral triangulation $K_4$ (`⊤ : SimpleGraph (Fin 4)`), with
root radius `7 - 4√3` and boundary radius `2√3 - 3`. -/
noncomputable def tetraRadius (v : Fin 4) : ℝ :=
  if v = 0 then 7 - 4 * Real.sqrt 3 else 2 * Real.sqrt 3 - 3

@[simp]
lemma tetraUnitDir_zero : tetraUnitDir 0 = 0 := rfl

@[simp]
lemma tetraUnitDir_one : tetraUnitDir 1 = 1 := rfl

@[simp]
lemma tetraUnitDir_two : tetraUnitDir 2 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := rfl

@[simp]
lemma tetraUnitDir_three : tetraUnitDir 3 = ⟨-1 / 2, -Real.sqrt 3 / 2⟩ := rfl

/-- Pointwise evaluation formula for `tetraCenter`. -/
lemma tetraCenter_apply (v : Fin 4) :
    tetraCenter v = ((4 - 2 * Real.sqrt 3 : ℝ) : ℂ) * tetraUnitDir v := rfl

@[simp]
lemma tetraCenter_zero : tetraCenter 0 = 0 := by
  simp [tetraCenter_apply]

@[simp]
lemma tetraRadius_zero : tetraRadius 0 = 7 - 4 * Real.sqrt 3 := rfl

/-- Value of `tetraRadius` at any boundary vertex `v ≠ 0`. -/
lemma tetraRadius_of_ne_zero {v : Fin 4} (hv : v ≠ 0) :
    tetraRadius v = 2 * Real.sqrt 3 - 3 := by
  simp [tetraRadius, hv]

/-- Every vertex in the tetrahedral packing has strictly positive radius. -/
lemma tetraRadius_pos (v : Fin 4) : 0 < tetraRadius v := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  dsimp [tetraRadius]
  split_ifs <;> nlinarith

private lemma tetraDist_pos : 0 < 4 - 2 * Real.sqrt 3 := by
  linarith [tetraRadius_pos 0, tetraRadius_pos 1, tetraRadius_zero,
    tetraRadius_of_ne_zero (v := 1) (by decide)]

/-- Each boundary direction vector `tetraUnitDir v` (`v ≠ 0`) has unit norm. -/
lemma norm_tetraUnitDir_of_ne_zero {v : Fin 4} (hv : v ≠ 0) : ‖tetraUnitDir v‖ = 1 := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases v
  · contradiction
  · simp [tetraUnitDir]
  · dsimp [tetraUnitDir]
    rw [Complex.norm_def, Complex.normSq_mk]
    have h : (-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1 := by nlinarith
    rw [h, Real.sqrt_one]
  · dsimp [tetraUnitDir]
    rw [Complex.norm_def, Complex.normSq_mk]
    have h : (-1 / 2 : ℝ) * (-1 / 2) + -Real.sqrt 3 / 2 * (-Real.sqrt 3 / 2) = 1 := by nlinarith
    rw [h, Real.sqrt_one]

private lemma norm_sub_eq_sqrt_three {a b : ℂ} (h : (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 = 3) :
    dist a b = Real.sqrt 3 := by
  rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
  have h' : (a - b).re * (a - b).re + (a - b).im * (a - b).im = 3 := by
    simp only [Complex.sub_re, Complex.sub_im]
    linarith
  rw [h']

/-- Any two distinct boundary direction vectors `tetraUnitDir u` and `tetraUnitDir v` (`u, v ≠ 0`)
are at distance `√3`. -/
lemma dist_tetraUnitDir_of_ne {u v : Fin 4} (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v) :
    dist (tetraUnitDir u) (tetraUnitDir v) = Real.sqrt 3 := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases u <;> fin_cases v <;> try contradiction
  all_goals
    apply norm_sub_eq_sqrt_three
    simp only [tetraUnitDir, Complex.one_re, Complex.one_im]
    nlinarith

/-- For any two distinct vertices `u ≠ v` in `Fin 4`, `dist (tetraCenter u) (tetraCenter v)` equals
`tetraRadius u + tetraRadius v`. -/
lemma dist_tetraCenter_eq_add_tetraRadius {u v : Fin 4} (hne : u ≠ v) :
    dist (tetraCenter u) (tetraCenter v) = tetraRadius u + tetraRadius v := by
  have hd : 0 ≤ 4 - 2 * Real.sqrt 3 := tetraDist_pos.le
  have hdist : dist (tetraCenter u) (tetraCenter v) =
      (4 - 2 * Real.sqrt 3) * dist (tetraUnitDir u) (tetraUnitDir v) := by
    rw [tetraCenter, tetraCenter, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hd, ← dist_eq_norm]
  rw [hdist]
  by_cases hu : u = 0
  · subst hu
    have hv : v ≠ 0 := hne.symm
    rw [tetraUnitDir, dist_zero_left, norm_tetraUnitDir_of_ne_zero hv, mul_one,
      tetraRadius_zero, tetraRadius_of_ne_zero hv]
    ring
  · by_cases hv : v = 0
    · subst hv
      rw [tetraUnitDir, dist_zero_right, norm_tetraUnitDir_of_ne_zero hu, mul_one,
        tetraRadius_of_ne_zero hu, tetraRadius_zero]
      ring
    · rw [dist_tetraUnitDir_of_ne hu hv hne, tetraRadius_of_ne_zero hu, tetraRadius_of_ne_zero hv]
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith

/-- Positive witness: the 4-vertex tetrahedral triangulation $K_4$ (`⊤ : SimpleGraph (Fin 4)`) with
boundary `{1, 2, 3}` and root `0` admits an exact rooted disk circle packing in `𝔻`. -/
theorem tetra_rootedDiskCirclePacking :
    RootedDiskCirclePacking (⊤ : SimpleGraph (Fin 4)) {v : Fin 4 | v ≠ 0} 0
      tetraCenter tetraRadius where
  toCirclePacking := CirclePacking.of_add_r_le_dist tetraRadius_pos
    (fun _ _ hne ↦ (dist_tetraCenter_eq_add_tetraRadius hne).ge)
    (fun _ _ hne ↦ by simp [hne, dist_tetraCenter_eq_add_tetraRadius hne])
  boundary_tangent v hv := by
    have hd : 0 ≤ 4 - 2 * Real.sqrt 3 := tetraDist_pos.le
    rw [tetraCenter, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd,
      norm_tetraUnitDir_of_ne_zero hv, mul_one, tetraRadius_of_ne_zero hv]
    ring
  interior_in_disk v hv := by
    have hv0 : v = 0 := not_not.mp hv
    subst hv0
    have hpos : 0 < 2 * Real.sqrt 3 - 3 := tetraRadius_pos 1
    simp only [tetraCenter, tetraUnitDir, mul_zero, norm_zero, zero_add, tetraRadius_zero]
    linarith
  root_not_mem_boundary := by simp
  center_root := by simp [tetraCenter, tetraUnitDir]

private lemma re_sq_add_im_sq_eq_norm_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  have h := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at h
  nlinarith

private lemma re_div_of_norm_eq_one {z w : ℂ} (hw : ‖w‖ = 1) :
    (z / w).re = z.re * w.re + z.im * w.im := by
  have hns : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  simp [div_eq_mul_inv, Complex.inv_def, hns, Complex.mul_re]

private lemma component_subset_of_disjoint_open {C U V : Set ℂ} {z : ℂ}
    (hz : z ∈ C) (hzU : z ∈ U) (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hsub : C ⊆ U ∪ V) :
    connectedComponentIn C z ⊆ U :=
  isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hdisj
    ((connectedComponentIn_subset C z).trans hsub) ⟨z, mem_connectedComponentIn hz, hzU⟩

private lemma tetra_circle_covered {z : ℂ} (hz : ‖z‖ = 2 - Real.sqrt 3) :
    ∃ k : Fin 4, k ≠ 0 ∧ z ∈ Metric.closedBall (tetraCenter k) (tetraRadius k) := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR_pos : 0 < 2 - Real.sqrt 3 := by linarith [tetraDist_pos]
  have hns : z.re ^ 2 + z.im ^ 2 = (2 - Real.sqrt 3) ^ 2 := by
    rw [re_sq_add_im_sq_eq_norm_sq, hz]
  have h_re_ge : -(2 - Real.sqrt 3) ≤ z.re :=
    neg_le_of_abs_le (hz ▸ Complex.abs_re_le_norm z)
  have h_dot : (2 - Real.sqrt 3) / 2 ≤ z.re ∨
      (2 - Real.sqrt 3) / 2 ≤ -z.re / 2 + Real.sqrt 3 / 2 * z.im ∨
      (2 - Real.sqrt 3) / 2 ≤ -z.re / 2 - Real.sqrt 3 / 2 * z.im := by
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2, h3⟩
    have hsum_pos : 0 < (2 - Real.sqrt 3) + z.re := by nlinarith
    have hlt_sq : (Real.sqrt 3 * z.im) ^ 2 < ((2 - Real.sqrt 3) + z.re) ^ 2 := by nlinarith
    have hfac : 0 ≤ ((2 - Real.sqrt 3) - 2 * z.re) * ((2 - Real.sqrt 3) + z.re) :=
      mul_nonneg (by linarith) hsum_pos.le
    nlinarith
  have hball : ∀ k : Fin 4, k ≠ 0 →
      (2 - Real.sqrt 3) / 2 ≤ z.re * (tetraUnitDir k).re + z.im * (tetraUnitDir k).im →
      z ∈ Metric.closedBall (tetraCenter k) (tetraRadius k) := by
    intro k hk hinner
    rw [Metric.mem_closedBall, dist_eq_norm, tetraRadius_of_ne_zero hk]
    have hr1 : 0 ≤ 2 * Real.sqrt 3 - 3 := (tetraRadius_pos 1).le
    have hnorm_u : (tetraUnitDir k).re ^ 2 + (tetraUnitDir k).im ^ 2 = 1 := by
      rw [re_sq_add_im_sq_eq_norm_sq, norm_tetraUnitDir_of_ne_zero hk, one_pow]
    have hdiff_sq : ‖z - tetraCenter k‖ ^ 2 ≤ (2 * Real.sqrt 3 - 3) ^ 2 := by
      rw [← re_sq_add_im_sq_eq_norm_sq]
      simp only [tetraCenter, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      nlinarith
    nlinarith [norm_nonneg (z - tetraCenter k)]
  rcases h_dot with h1 | h2 | h3
  · exact ⟨1, by decide, hball 1 (by decide) (by simpa [tetraUnitDir] using h1)⟩
  · exact ⟨2, by decide, hball 2 (by decide) (by simp only [tetraUnitDir]; linarith)⟩
  · exact ⟨3, by decide, hball 3 (by decide) (by simp only [tetraUnitDir]; linarith)⟩

private lemma tetra_ray_covered {k : Fin 4} (hk : k ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((t : ℂ) * tetraUnitDir k) ∉ packingIntersticeComplement tetraCenter tetraRadius := by
  intro hmem
  rw [mem_packingIntersticeComplement] at hmem
  have h0 := hmem.2 0
  have hk' := hmem.2 k
  rw [tetraCenter, tetraUnitDir, mul_zero, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ht0, norm_tetraUnitDir_of_ne_zero hk, mul_one, tetraRadius_zero] at h0
  rw [tetraCenter, dist_eq_norm, ← sub_mul, norm_mul, norm_tetraUnitDir_of_ne_zero hk, mul_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, tetraRadius_of_ne_zero hk] at hk'
  have habs : |t - (4 - 2 * Real.sqrt 3)| ≤ 2 * Real.sqrt 3 - 3 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma tetra_not_on_ray {k : Fin 4} (hk : k ≠ 0) {z : ℂ} {t : ℝ}
    (hz : z ∈ packingIntersticeComplement tetraCenter tetraRadius)
    (ht0 : 0 ≤ t) (hzeq : (t : ℂ) * tetraUnitDir k = z) : False := by
  have ht1 : t ≤ 1 := by
    have hnt : ‖((t : ℂ) * tetraUnitDir k)‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
        norm_tetraUnitDir_of_ne_zero hk, mul_one]
    rw [← hnt, hzeq]
    exact (mem_packingIntersticeComplement.mp hz).1.le
  exact tetra_ray_covered hk ht0 ht1 (hzeq.symm ▸ hz)

private lemma tetra_interstice_in_sectors {z : ℂ}
    (hz : z ∈ packingIntersticeComplement tetraCenter tetraRadius) :
    (Real.sqrt 3 * z.re + z.im < 0 ∧ Real.sqrt 3 * z.re - z.im < 0) ∨
    (z.im < 0 ∧ 0 < Real.sqrt 3 * z.re - z.im) ∨
    (0 < z.im ∧ 0 < Real.sqrt 3 * z.re + z.im) := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_contra h
  push Not at h
  rcases h with ⟨hS1, hS2, hS3⟩
  rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
  · rcases eq_or_lt_of_le (hS2 him_neg) with heq | hlt
    · refine tetra_not_on_ray (k := 3) (by decide) hz
        (t := -2 * z.im / Real.sqrt 3) (div_nonneg (by linarith) hpos3.le) ?_
      apply Complex.ext <;>
        simp only [tetraUnitDir, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
        field_simp [hpos3.ne']; nlinarith
    · linarith [hS1 (by linarith)]
  · by_cases hre : 0 ≤ z.re
    · exact tetra_not_on_ray (k := 1) (by decide) hz hre
        (by apply Complex.ext <;> simp [tetraUnitDir, him_zero])
    · push Not at hre
      have hlt : Real.sqrt 3 * z.re < 0 := mul_neg_of_pos_of_neg hpos3 hre
      linarith [hS1 (by linarith)]
  · rcases eq_or_lt_of_le (hS3 him_pos) with heq | hlt
    · refine tetra_not_on_ray (k := 2) (by decide) hz
        (t := 2 * z.im / Real.sqrt 3) (div_nonneg (by linarith) hpos3.le) ?_
      apply Complex.ext <;>
        simp only [tetraUnitDir, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
        field_simp [hpos3.ne']; nlinarith
    · linarith [hS1 hlt]

private lemma tetra_opposite_ball_re_neg {k : Fin 4} (hk : k ≠ 0) {p : ℂ}
    (hp : p ∈ Metric.closedBall (tetraCenter k) (tetraRadius k)) :
    (p / (-tetraUnitDir k)).re < 0 := by
  have hw_norm : ‖-tetraUnitDir k‖ = 1 := by
    rw [norm_neg, norm_tetraUnitDir_of_ne_zero hk]
  have hw_ne : -tetraUnitDir k ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
  have hdecomp : p / (-tetraUnitDir k) =
      (p - tetraCenter k) / (-tetraUnitDir k) - ((4 - 2 * Real.sqrt 3 : ℝ) : ℂ) := by
    rw [tetraCenter]
    have hu_ne : tetraUnitDir k ≠ 0 := neg_ne_zero.mp hw_ne
    field_simp [hw_ne, hu_ne]
    ring
  have hle : ((p - tetraCenter k) / (-tetraUnitDir k)).re ≤ tetraRadius k := by
    calc ((p - tetraCenter k) / (-tetraUnitDir k)).re
      _ ≤ ‖(p - tetraCenter k) / (-tetraUnitDir k)‖ := Complex.re_le_norm _
      _ = dist p (tetraCenter k) := by rw [norm_div, hw_norm, div_one, dist_eq_norm]
      _ ≤ tetraRadius k := Metric.mem_closedBall.mp hp
  rw [hdecomp, Complex.sub_re, Complex.ofReal_re]
  rw [tetraRadius_of_ne_zero hk] at hle
  linarith [tetraRadius_pos 0, tetraRadius_zero]

private lemma tetra_adj_center_re_pos {k u : Fin 4} (hk : k ≠ 0) (hu : u ≠ 0) (hne : u ≠ k) :
    0 < (tetraCenter u / (-tetraUnitDir k)).re := by
  have hw_norm : ‖-tetraUnitDir k‖ = 1 := by
    rw [norm_neg, norm_tetraUnitDir_of_ne_zero hk]
  rw [re_div_of_norm_eq_one hw_norm, tetraCenter]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, Complex.neg_re, Complex.neg_im]
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : 0 < 4 - 2 * Real.sqrt 3 := tetraDist_pos
  have hdot : (tetraUnitDir u).re * -(tetraUnitDir k).re +
      (tetraUnitDir u).im * -(tetraUnitDir k).im = 1 / 2 := by
    fin_cases k <;> fin_cases u <;> try contradiction
    all_goals simp only [tetraUnitDir, Complex.one_re, Complex.one_im]; nlinarith
  nlinarith

private lemma tetra_halfPlane_of_sector {z : ℂ} {k : Fin 4} (hk : k ≠ 0)
    (hpos : ∀ p ∈ closure (connectedComponentIn
      (packingIntersticeComplement tetraCenter tetraRadius) z),
      0 < (p / (-tetraUnitDir k)).re) :
    ∃ w : ℂ, w ≠ 0 ∧
      (∀ p ∈ closure (connectedComponentIn
        (packingIntersticeComplement tetraCenter tetraRadius) z), 0 < (p / w).re) ∧
      (∀ u : Fin 4, u ≠ 0 →
        (closure (connectedComponentIn
          (packingIntersticeComplement tetraCenter tetraRadius) z) ∩
          Metric.closedBall (tetraCenter u) (tetraRadius u)).Nonempty →
        0 < (tetraCenter u / w).re) := by
  have hw_ne : -tetraUnitDir k ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_neg, norm_tetraUnitDir_of_ne_zero hk]; exact one_ne_zero)
  refine ⟨-tetraUnitDir k, hw_ne, hpos, fun u hu ⟨p, hp_cl, hp_ball⟩ ↦ ?_⟩
  by_cases huk : u = k
  · subst huk
    linarith [hpos p hp_cl, tetra_opposite_ball_re_neg hk hp_ball]
  · exact tetra_adj_center_re_pos hk hu huk

private lemma tetra_interstice_boundary {z : ℂ}
    (hz : z ∈ packingIntersticeComplement tetraCenter tetraRadius)
    (hcirc : (closure (connectedComponentIn
      (packingIntersticeComplement tetraCenter tetraRadius) z) ∩ unitCircle).Nonempty)
    {u : Fin 4}
    (hu : (closure (connectedComponentIn
      (packingIntersticeComplement tetraCenter tetraRadius) z) ∩
      Metric.closedBall (tetraCenter u) (tetraRadius u)).Nonempty) :
    u ∈ {v : Fin 4 | v ≠ 0} := by
  let C := packingIntersticeComplement tetraCenter tetraRadius
  let K := connectedComponentIn C z
  let R : ℝ := 2 - Real.sqrt 3
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hC_sub : C ⊆ {w : ℂ | ‖w‖ < R} ∪ {w : ℂ | R < ‖w‖} := fun w hw ↦ by
    rcases lt_trichotomy ‖w‖ R with hlt | heq | hgt
    · exact Or.inl hlt
    · obtain ⟨k, _, hk_ball⟩ := tetra_circle_covered heq
      linarith [(mem_packingIntersticeComplement.mp hw).2 k, Metric.mem_closedBall.mp hk_ball]
    · exact Or.inr hgt
  have hopen1 : IsOpen {w : ℂ | ‖w‖ < R} := isOpen_lt continuous_norm continuous_const
  have hopen2 : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hdisj : Disjoint {w : ℂ | ‖w‖ < R} {w : ℂ | R < ‖w‖} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by dsimp at h1 h2; linarith
  have hK_outer : K ⊆ {w : ℂ | R < ‖w‖} := by
    rcases hC_sub hz with hz1 | hz2
    · exfalso
      have hK_in : K ⊆ {w : ℂ | ‖w‖ < R} :=
        component_subset_of_disjoint_open hz hz1 hopen1 hopen2 hdisj hC_sub
      have hcl_le : closure K ⊆ {w : ℂ | ‖w‖ ≤ R} :=
        closure_minimal (fun w hw ↦ le_of_lt (show ‖w‖ < R from hK_in hw))
          (isClosed_le continuous_norm continuous_const)
      rcases hcirc with ⟨p, hp_cl, hp_circ⟩
      have h1 : ‖p‖ = 1 := mem_unitCircle.mp hp_circ
      have h2 : ‖p‖ ≤ R := hcl_le hp_cl
      nlinarith
    · exact component_subset_of_disjoint_open hz hz2 hopen2 hopen1 hdisj.symm
        (fun w hw ↦ (hC_sub hw).symm)
  have hcl_ge : closure K ⊆ {w : ℂ | R ≤ ‖w‖} :=
    closure_minimal (fun w hw ↦ le_of_lt (show R < ‖w‖ from hK_outer hw))
      (isClosed_le continuous_const continuous_norm)
  rcases hu with ⟨p, hp_cl, hp_ball⟩
  intro hu0
  subst hu0
  have hge : R ≤ ‖p‖ := hcl_ge hp_cl
  have hle : ‖p‖ ≤ 7 - 4 * Real.sqrt 3 := by
    simpa [tetraCenter, tetraUnitDir, tetraRadius_zero, dist_zero_right] using
      Metric.mem_closedBall.mp hp_ball
  nlinarith

private lemma tetra_interstice_halfPlane {z : ℂ}
    (hz : z ∈ packingIntersticeComplement tetraCenter tetraRadius) :
    ∃ w : ℂ, w ≠ 0 ∧
      (∀ p ∈ closure (connectedComponentIn
        (packingIntersticeComplement tetraCenter tetraRadius) z), 0 < (p / w).re) ∧
      (∀ u : Fin 4, u ≠ 0 →
        (closure (connectedComponentIn
          (packingIntersticeComplement tetraCenter tetraRadius) z) ∩
          Metric.closedBall (tetraCenter u) (tetraRadius u)).Nonempty →
        0 < (tetraCenter u / w).re) := by
  let C := packingIntersticeComplement tetraCenter tetraRadius
  let K := connectedComponentIn C z
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr0_pos : 0 < 7 - 4 * Real.sqrt 3 := tetraRadius_pos 0
  have hK_norm_ge : closure K ⊆ {p : ℂ | 7 - 4 * Real.sqrt 3 ≤ ‖p‖} := by
    refine closure_minimal (fun p hp ↦ ?_) (isClosed_le continuous_const continuous_norm)
    have h0 := (mem_packingIntersticeComplement.mp (connectedComponentIn_subset C z hp)).2 0
    simpa [tetraCenter, tetraUnitDir, tetraRadius_zero, dist_zero_right] using h0.le
  let fP : ℂ → ℝ := fun p ↦ Real.sqrt 3 * p.re + p.im
  let fM : ℂ → ℝ := fun p ↦ Real.sqrt 3 * p.re - p.im
  have hcfP : Continuous fP :=
    (continuous_const.mul Complex.continuous_re).add Complex.continuous_im
  have hcfM : Continuous fM :=
    (continuous_const.mul Complex.continuous_re).sub Complex.continuous_im
  let S₁ : Set ℂ := {p | fP p < 0 ∧ fM p < 0}
  let S₂ : Set ℂ := {p | p.im < 0 ∧ 0 < fM p}
  let S₃ : Set ℂ := {p | 0 < p.im ∧ 0 < fP p}
  have hS₁ : IsOpen S₁ := (isOpen_lt hcfP continuous_const).inter (isOpen_lt hcfM continuous_const)
  have hS₂ : IsOpen S₂ :=
    (isOpen_lt Complex.continuous_im continuous_const).inter (isOpen_lt continuous_const hcfM)
  have hS₃ : IsOpen S₃ :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt continuous_const hcfP)
  rcases tetra_interstice_in_sectors hz with hz1 | hz2 | hz3
  · have hK_sub : K ⊆ S₁ := component_subset_of_disjoint_open hz hz1 hS₁ (hS₂.union hS₃)
      (Set.disjoint_left.mpr fun _ h1 h23 ↦
        h23.elim (fun h2 ↦ by linarith [h1.2, h2.2]) (fun h3 ↦ by linarith [h1.1, h3.2]))
      (fun _ hp ↦ (tetra_interstice_in_sectors hp).imp_right fun h ↦ h)
    have hcl_sub : closure K ⊆ {p : ℂ | fP p ≤ 0 ∧ fM p ≤ 0} :=
      closure_minimal (hK_sub.trans fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩)
        ((isClosed_le hcfP continuous_const).inter (isClosed_le hcfM continuous_const))
    refine tetra_halfPlane_of_sector (k := 1) (by decide) fun p hp_cl ↦ ?_
    rw [re_div_of_norm_eq_one (by rw [norm_neg, norm_tetraUnitDir_of_ne_zero (by decide)])]
    simp only [tetraUnitDir, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      neg_zero, mul_zero, add_zero]
    have hge : 7 - 4 * Real.sqrt 3 ≤ ‖p‖ := hK_norm_ge hp_cl
    have ⟨hp1, hp2⟩ := hcl_sub hp_cl
    dsimp only [fP, fM] at hp1 hp2
    have hns := re_sq_add_im_sq_eq_norm_sq p
    have hre_le : p.re ≤ 0 := by nlinarith
    have hsq : ‖p‖ ^ 2 ≤ 4 * p.re ^ 2 := by nlinarith [mul_nonneg_of_nonpos_of_nonpos hp1 hp2]
    nlinarith
  · have hK_sub : K ⊆ S₂ := component_subset_of_disjoint_open hz hz2 hS₂ (hS₁.union hS₃)
      (Set.disjoint_left.mpr fun _ h2 h13 ↦
        h13.elim (fun h1 ↦ by linarith [h2.2, h1.2]) (fun h3 ↦ by linarith [h2.1, h3.1]))
      (fun _ hp ↦ by
        rcases tetra_interstice_in_sectors hp with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3))
    have hcl_sub : closure K ⊆ {p : ℂ | p.im ≤ 0 ∧ 0 ≤ fM p} :=
      closure_minimal (hK_sub.trans fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩)
        ((isClosed_le Complex.continuous_im continuous_const).inter
          (isClosed_le continuous_const hcfM))
    refine tetra_halfPlane_of_sector (k := 2) (by decide) fun p hp_cl ↦ ?_
    rw [re_div_of_norm_eq_one (by rw [norm_neg, norm_tetraUnitDir_of_ne_zero (by decide)])]
    simp only [tetraUnitDir, Complex.neg_re, Complex.neg_im]
    have hge : 7 - 4 * Real.sqrt 3 ≤ ‖p‖ := hK_norm_ge hp_cl
    have ⟨hp1, hp2⟩ := hcl_sub hp_cl
    dsimp only [fM] at hp2
    have hns := re_sq_add_im_sq_eq_norm_sq p
    have hX_nonneg : 0 ≤ p.re - Real.sqrt 3 * p.im := by nlinarith
    have hX_sq : ‖p‖ ^ 2 ≤ (p.re - Real.sqrt 3 * p.im) ^ 2 := by
      nlinarith [mul_nonneg (neg_nonneg.mpr hp1) hp2]
    nlinarith
  · have hK_sub : K ⊆ S₃ := component_subset_of_disjoint_open hz hz3 hS₃ (hS₁.union hS₂)
      (Set.disjoint_left.mpr fun _ h3 h12 ↦
        h12.elim (fun h1 ↦ by linarith [h3.2, h1.1]) (fun h2 ↦ by linarith [h3.1, h2.1]))
      (fun _ hp ↦ by
        rcases tetra_interstice_in_sectors hp with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
        · exact Or.inl h3)
    have hcl_sub : closure K ⊆ {p : ℂ | 0 ≤ p.im ∧ 0 ≤ fP p} :=
      closure_minimal (hK_sub.trans fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩)
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le continuous_const hcfP))
    refine tetra_halfPlane_of_sector (k := 3) (by decide) fun p hp_cl ↦ ?_
    rw [re_div_of_norm_eq_one (by rw [norm_neg, norm_tetraUnitDir_of_ne_zero (by decide)])]
    simp only [tetraUnitDir, Complex.neg_re, Complex.neg_im]
    have hge : 7 - 4 * Real.sqrt 3 ≤ ‖p‖ := hK_norm_ge hp_cl
    have ⟨hp1, hp2⟩ := hcl_sub hp_cl
    dsimp only [fP] at hp2
    have hns := re_sq_add_im_sq_eq_norm_sq p
    have hY_nonneg : 0 ≤ p.re + Real.sqrt 3 * p.im := by nlinarith
    have hY_sq : ‖p‖ ^ 2 ≤ (p.re + Real.sqrt 3 * p.im) ^ 2 := by nlinarith [mul_nonneg hp1 hp2]
    nlinarith

/-- Positive witness: the 4-vertex tetrahedral packing of $K_4$ on `Fin 4` satisfies the full
geometric `IsRootedTriangulationPacking` predicate unconditionally. -/
theorem tetra_isRootedTriangulationPacking :
    IsRootedTriangulationPacking (⊤ : SimpleGraph (Fin 4)) {v : Fin 4 | v ≠ 0} 0
      tetraCenter tetraRadius where
  toRootedDiskCirclePacking := tetra_rootedDiskCirclePacking
  interstice_adj _ _ _ _ hne _ _ := hne
  interstice_boundary _ hz hcirc _ hu := tetra_interstice_boundary hz hcirc hu
  interstice_halfPlane _ hz := tetra_interstice_halfPlane hz

end ConcreteInstances

end PlanarPacking
