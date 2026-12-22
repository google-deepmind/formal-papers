module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Planar Disk Unions, Empty-Circle Geometry, and Euler--Poincaré Bounds

Unconditional proof under standard Lean axioms of Kendall's Euler--Poincaré bound for finite
unions of closed disks
$L_r(\omega) = \bigcup_{x \in \omega} \overline{B}(x, r) \subset \mathbb{R}^2$, together with
reusable empty-circle / radical-axis separation and disjoint-triangle angle-sum theorems.
In any real normed space, `numComponents (diskUnion r ω) ≤ ω.card`. In any real inner product space,
two empty circles with distinct centers have disjoint open convex hulls of their contact sites
(`disjoint_interior_convexHull_contactSites`). In $\mathbb{R}^2$, pairwise disjoint open triangles
with vertices in $\omega$ pack at most $2\pi$ total angle at each vertex, giving $|\iota| \le
2|\omega|$ (`card_le_two_mul_of_disjoint_triangles`). Maximizing distance to $\omega$ inside each
hole yields a maximal empty circle with center in the interior of the convex hull of its contact
sites (`exists_emptyCircle_of_mem_holeSet`), establishing finiteness of `holeSet (diskUnion r ω)`,
`numHoles (diskUnion r ω) ≤ 2 * ω.card`, and
`|topEulerChar (diskUnion r ω)| ≤ 2 * ω.card ≤ 3 * ω.card`.

## Main declarations

* `EuclideanGeometry.diskUnion`, `isClosed_diskUnion`, `isCompact_diskUnion`,
  `isBounded_diskUnion`, `vadd_diskUnion_map`, `vadd_diskUnion`
* `EuclideanGeometry.connectedComponentSet`, `numComponents`, `holeSet`, `numHoles`,
  `topEulerChar`, `finite_connectedComponentSet_diskUnion`, `numComponents_diskUnion_le`
* `EuclideanGeometry.IsEmptyCircle`, `contactSites`, `disjoint_interior_convexHull_contactSites`
* `EuclideanGeometry.sum_angle_le_two_pi_of_disjoint_triangles`,
  `card_le_two_mul_of_disjoint_triangles`, `exists_triangle_subset_of_nonempty_interior_convexHull`
* `EuclideanGeometry.holeSet_diskUnion_of_neg`, `holeSet_diskUnion_zero`,
  `exists_emptyCircle_of_mem_holeSet`
* `EuclideanGeometry.finite_holeSet_diskUnion`, `numHoles_diskUnion_le`,
  `topEulerChar_diskUnion_le`, `neg_two_mul_le_topEulerChar_diskUnion`,
  `abs_topEulerChar_diskUnion_le_two_mul`, `abs_topEulerChar_diskUnion_le_three_mul`
* `EuclideanGeometry.holeSet_closedBall_eq_empty`, `fourDiskRing`,
  `one_le_numHoles_diskUnion_fourDiskRing`, `exists_isEmptyCircle_and_not_isEmptyCircle`
-/

public section

open scoped Real InnerProductSpace

namespace EuclideanGeometry

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : 0 < ‖x‖) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']

private lemma mem_ball_add_half_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p w : E} {ε : ℝ} (hε : 0 < ε) (hw : 0 < ‖w‖) :
    p + (ε / (2 * ‖w‖)) • w ∈ Metric.ball p ε := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_pos hε (by positivity)).le,
    show ε / (2 * ‖w‖) * ‖w‖ = ε / 2 by field_simp [hw.ne']]; linarith

/-! ### Section 1: Disk Unions and Topological Components / Holes -/

section DiskUnion

variable {X : Type*} [PseudoMetricSpace X]

/-- The union of closed balls of radius `r` centered at the points of a finite set `ω`. -/
def diskUnion (r : ℝ) (ω : Finset X) : Set X := ⋃ x ∈ ω, Metric.closedBall x r

/-- Definitional unfolding of `diskUnion`. -/
theorem diskUnion_def (r : ℝ) (ω : Finset X) :
    diskUnion r ω = ⋃ x ∈ ω, Metric.closedBall x r := by rfl

@[simp, grind =] theorem mem_diskUnion {r : ℝ} {ω : Finset X} {p : X} :
    p ∈ diskUnion r ω ↔ ∃ x ∈ ω, dist p x ≤ r := by simp [diskUnion_def, Metric.mem_closedBall]

@[simp] theorem diskUnion_empty (r : ℝ) : diskUnion r (∅ : Finset X) = ∅ := by simp [diskUnion_def]

@[simp] theorem diskUnion_singleton (r : ℝ) (x : X) :
    diskUnion r ({x} : Finset X) = Metric.closedBall x r := by simp [diskUnion_def]

/-- For negative radius, every closed ball is empty, so `diskUnion r ω = ∅`. -/
theorem diskUnion_of_neg {r : ℝ} (hr : r < 0) (ω : Finset X) : diskUnion r ω = ∅ := by
  ext p; simp only [mem_diskUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
  exact fun _ _ ↦ lt_of_lt_of_le hr dist_nonneg

/-- `diskUnion` is monotone in the radius `r`. -/
theorem diskUnion_mono_radius {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (ω : Finset X) :
    diskUnion r₁ ω ⊆ diskUnion r₂ ω := fun _ hp ↦
  let ⟨x, hx, hd⟩ := mem_diskUnion.mp hp; mem_diskUnion.mpr ⟨x, hx, hd.trans hr⟩

/-- `diskUnion` is monotone in the finite set of centers `ω`. -/
theorem diskUnion_mono_sites {r : ℝ} {ω₁ ω₂ : Finset X} (hω : ω₁ ⊆ ω₂) :
    diskUnion r ω₁ ⊆ diskUnion r ω₂ := fun _ hp ↦
  let ⟨x, hx, hd⟩ := mem_diskUnion.mp hp; mem_diskUnion.mpr ⟨x, hω hx, hd⟩

/-- A finite union of closed balls is closed. -/
theorem isClosed_diskUnion (r : ℝ) (ω : Finset X) : IsClosed (diskUnion r ω) := by
  rw [diskUnion_def]; exact ω.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall

/-- In a proper metric space, a finite union of closed balls is compact. -/
theorem isCompact_diskUnion [ProperSpace X] (r : ℝ) (ω : Finset X) : IsCompact (diskUnion r ω) := by
  rw [diskUnion_def]; exact ω.finite_toSet.isCompact_biUnion fun x _ ↦ isCompact_closedBall x r

/-- A finite union of closed balls is bounded. -/
theorem isBounded_diskUnion (r : ℝ) (ω : Finset X) : Bornology.IsBounded (diskUnion r ω) := by
  rw [diskUnion_def]
  exact (Bornology.isBounded_biUnion_finset ω).mpr fun _ _ ↦ Metric.isBounded_closedBall

end DiskUnion

@[simp] theorem diskUnion_zero {X : Type*} [MetricSpace X] (ω : Finset X) :
    diskUnion (0 : ℝ) ω = (ω : Set X) := by
  ext p; simp only [mem_diskUnion, Finset.mem_coe]
  exact ⟨fun ⟨x, hx, hd⟩ ↦ by rwa [dist_eq_zero.mp (le_antisymm hd dist_nonneg)],
    fun hp ↦ ⟨p, hp, by simp⟩⟩

section DiskUnionTranslation

open scoped Pointwise

/-- Translation invariance of `diskUnion` via `Finset.map` (requiring no `DecidableEq`). -/
theorem vadd_diskUnion_map {E : Type*} [NormedAddCommGroup E] (v : E) (r : ℝ) (ω : Finset E) :
    v +ᵥ diskUnion r ω = diskUnion r (ω.map (Equiv.addLeft v).toEmbedding) := by
  ext p
  simp only [Set.mem_vadd_set, mem_diskUnion, Finset.mem_map, Equiv.coe_toEmbedding,
    Equiv.coe_addLeft, vadd_eq_add]
  refine ⟨fun ⟨q, ⟨x, hx, hd⟩, hqp⟩ ↦ ⟨v + x, ⟨x, hx, rfl⟩, by
      subst hqp; simpa [dist_eq_norm] using hd⟩,
    fun ⟨y, ⟨x, hx, hxy⟩, hd⟩ ↦ ⟨p - v, ⟨x, hx, by
      subst hxy; simpa [dist_eq_norm, show p - (v + x) = (p - v) - x by abel] using hd⟩,
      add_sub_cancel v p⟩⟩

/-- Translation invariance of `diskUnion` under pointwise `Finset` translation `v +ᵥ ω`. -/
theorem vadd_diskUnion {E : Type*} [NormedAddCommGroup E] [DecidableEq E]
    (v : E) (r : ℝ) (ω : Finset E) : v +ᵥ diskUnion r ω = diskUnion r (v +ᵥ ω) := by
  rw [vadd_diskUnion_map]; congr 1; ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft,
    Finset.mem_vadd_finset, vadd_eq_add]

end DiskUnionTranslation

section ComponentsAndHoles

variable {X : Type*} [TopologicalSpace X]

/-- The set of connected components of a subset `K` of a topological space `X`. -/
def connectedComponentSet (K : Set X) : Set (Set X) :=
  {C | ∃ x ∈ K, C = connectedComponentIn K x}

/-- Definitional unfolding of `connectedComponentSet`. -/
theorem connectedComponentSet_def (K : Set X) :
    connectedComponentSet K = {C | ∃ x ∈ K, C = connectedComponentIn K x} := by rfl

@[simp, grind =] theorem mem_connectedComponentSet {K C : Set X} :
    C ∈ connectedComponentSet K ↔ ∃ x ∈ K, C = connectedComponentIn K x := by rfl

@[simp] theorem connectedComponentSet_empty : connectedComponentSet (∅ : Set X) = ∅ := by
  ext C; simp [connectedComponentSet_def]

/-- If `x ∈ K`, then `connectedComponentIn K x` belongs to `connectedComponentSet K`. -/
theorem connectedComponentIn_mem_connectedComponentSet {K : Set X} {x : X} (hx : x ∈ K) :
    connectedComponentIn K x ∈ connectedComponentSet K := ⟨x, hx, rfl⟩

/-- Distinct connected components of `K` are disjoint. -/
theorem disjoint_of_mem_connectedComponentSet_ne {K C₁ C₂ : Set X}
    (h₁ : C₁ ∈ connectedComponentSet K) (h₂ : C₂ ∈ connectedComponentSet K) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  rcases h₁ with ⟨_, -, rfl⟩; rcases h₂ with ⟨_, -, rfl⟩
  exact Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦
    hne ((connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm)

/-- A connected set has a unique connected component, equal to itself. -/
theorem connectedComponentSet_eq_singleton_of_isConnected {K : Set X} (hK : IsConnected K) :
    connectedComponentSet K = {K} := by
  ext C; simp only [mem_connectedComponentSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx, hC⟩ ↦ hC.trans (hK.isPreconnected.connectedComponentIn hx), ?_⟩
  rintro rfl; rcases hK.nonempty with ⟨x, hx⟩
  exact ⟨x, hx, (hK.isPreconnected.connectedComponentIn hx).symm⟩

/-- The number of connected components of `K` (defined via `Set.ncard`; equals `0` if infinite). -/
noncomputable def numComponents (K : Set X) : ℕ := (connectedComponentSet K).ncard

/-- Definitional unfolding of `numComponents`. -/
theorem numComponents_def (K : Set X) :
    numComponents K = (connectedComponentSet K).ncard := by rfl

@[simp] theorem numComponents_empty : numComponents (∅ : Set X) = 0 := by simp [numComponents_def]

/-- A connected set has exactly `1` connected component. -/
theorem numComponents_eq_one_of_isConnected {K : Set X} (hK : IsConnected K) :
    numComponents K = 1 := by
  rw [numComponents_def, connectedComponentSet_eq_singleton_of_isConnected hK, Set.ncard_singleton]

variable [Bornology X]

/-- The set of holes of `K`: bounded connected components of the complement `Kᶜ`. -/
def holeSet (K : Set X) : Set (Set X) := {U ∈ connectedComponentSet Kᶜ | Bornology.IsBounded U}

/-- Definitional unfolding of `holeSet`. -/
theorem holeSet_def (K : Set X) :
    holeSet K = {U ∈ connectedComponentSet Kᶜ | Bornology.IsBounded U} := by rfl

@[simp, grind =] theorem mem_holeSet {K U : Set X} :
    U ∈ holeSet K ↔ U ∈ connectedComponentSet Kᶜ ∧ Bornology.IsBounded U := by rfl

/-- Every hole of `K` is a connected component of `Kᶜ`. -/
theorem holeSet_subset_connectedComponentSet (K : Set X) :
    holeSet K ⊆ connectedComponentSet Kᶜ := fun _ hU ↦ hU.1

/-- If `Kᶜ` is preconnected and unbounded, then `K` has no holes. -/
theorem holeSet_empty_of_isPreconnected_unbounded {K : Set X}
    (hconn : IsPreconnected Kᶜ) (hunbdd : ¬ Bornology.IsBounded Kᶜ) : holeSet K = ∅ := by
  ext U; simp only [mem_holeSet, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨x, hx, rfl⟩ hbdd; exact hunbdd (hconn.connectedComponentIn hx ▸ hbdd)

/-- The number of holes (bounded complementary components) of `K` (via `Set.ncard`). -/
noncomputable def numHoles (K : Set X) : ℕ := (holeSet K).ncard

/-- Definitional unfolding of `numHoles`. -/
theorem numHoles_def (K : Set X) : numHoles K = (holeSet K).ncard := by rfl

/-- The topological Euler characteristic `χ_top(K) = N_cc(K) - N_h(K)` in `ℤ`. -/
noncomputable def topEulerChar (K : Set X) : ℤ := (numComponents K : ℤ) - (numHoles K : ℤ)

/-- Definitional unfolding of `topEulerChar`. -/
theorem topEulerChar_def (K : Set X) :
    topEulerChar K = (numComponents K : ℤ) - (numHoles K : ℤ) := by rfl

end ComponentsAndHoles

section NormedComponents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma not_isBounded_univ [Nontrivial E] : ¬ Bornology.IsBounded (Set.univ : Set E) := by
  intro hbdd; rcases hbdd.subset_closedBall (0 : E) with ⟨R, hR⟩
  rcases exists_ne (0 : E) with ⟨v, hv⟩
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have hmem := hR (Set.mem_univ (t • v))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (div_pos (by linarith [le_max_right R 0]) hvpos).le,
    show t * ‖v‖ = max R 0 + 1 from div_mul_cancel₀ _ hvpos.ne'] at hmem
  linarith [le_max_left R 0]

/-- In a nontrivial real normed space, the empty set has no holes. -/
theorem holeSet_empty [Nontrivial E] : holeSet (∅ : Set E) = ∅ :=
  holeSet_empty_of_isPreconnected_unbounded
    (by rw [Set.compl_empty]; exact isPreconnected_univ)
    (by rw [Set.compl_empty]; exact not_isBounded_univ)

/-- In a nontrivial real normed space, the empty set has `0` holes. -/
theorem numHoles_empty [Nontrivial E] : numHoles (∅ : Set E) = 0 := by
  rw [numHoles_def, holeSet_empty, Set.ncard_empty]

/-- In a nontrivial real normed space, the empty set has topological Euler characteristic `0`. -/
theorem topEulerChar_empty [Nontrivial E] : topEulerChar (∅ : Set E) = 0 := by
  simp [topEulerChar_def, numHoles_empty]

/-- For negative radius in a nontrivial real normed space, `diskUnion r ω` has no holes. -/
theorem holeSet_diskUnion_of_neg [Nontrivial E] {r : ℝ} (hr : r < 0) (ω : Finset E) :
    holeSet (diskUnion r ω) = ∅ := by rw [diskUnion_of_neg hr]; exact holeSet_empty

private lemma isOpen_connectedComponentIn_of_isOpen {s : Set E} (hs : IsOpen s) (x : E) :
    IsOpen (connectedComponentIn s x) := Metric.isOpen_iff.mpr fun y hy ↦ by
  rcases Metric.isOpen_iff.mp hs y (connectedComponentIn_subset s x hy) with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, ?_⟩; rw [connectedComponentIn_eq hy]
  exact (convex_ball y ε).isPreconnected.subset_connectedComponentIn
    (Metric.mem_ball_self hε) hball

private lemma closure_inter_open_subset_connectedComponentIn {s : Set E} (hs : IsOpen s)
    {x₀ y : E} (hy_cl : y ∈ closure (connectedComponentIn s x₀)) (hy_s : y ∈ s) :
    y ∈ connectedComponentIn s x₀ := by
  rcases mem_closure_iff.mp hy_cl _ (isOpen_connectedComponentIn_of_isOpen hs y)
    (mem_connectedComponentIn hy_s) with ⟨z, hzy, hzx⟩
  rw [← (connectedComponentIn_eq hzy).trans (connectedComponentIn_eq hzx).symm]
  exact mem_connectedComponentIn hy_s

private lemma connectedComponentSet_diskUnion_subset {r : ℝ} (hr : 0 ≤ r) (ω : Finset E) :
    connectedComponentSet (diskUnion r ω) ⊆
      (fun x ↦ connectedComponentIn (diskUnion r ω) x) '' (ω : Set E) := by
  rintro C ⟨y, hy, rfl⟩; rcases mem_diskUnion.mp hy with ⟨x, hx, hd⟩
  exact ⟨x, hx, connectedComponentIn_eq <|
    (convex_closedBall x r).isPreconnected.subset_connectedComponentIn
      (Metric.mem_closedBall_self hr)
      (fun p hp ↦ mem_diskUnion.mpr ⟨x, hx, Metric.mem_closedBall.mp hp⟩)
      (Metric.mem_closedBall.mpr hd)⟩

/-- `connectedComponentSet (diskUnion r ω)` is finite for all `r` and finite `ω`. -/
theorem finite_connectedComponentSet_diskUnion (r : ℝ) (ω : Finset E) :
    (connectedComponentSet (diskUnion r ω)).Finite := by
  by_cases hr : r < 0
  · rw [diskUnion_of_neg hr, connectedComponentSet_empty]; exact Set.finite_empty
  · exact (ω.finite_toSet.image _).subset (connectedComponentSet_diskUnion_subset (not_lt.mp hr) ω)

/-- `numComponents (diskUnion r ω) ≤ ω.card` for every radius `r` and finite set `ω`. -/
theorem numComponents_diskUnion_le (r : ℝ) (ω : Finset E) :
    numComponents (diskUnion r ω) ≤ ω.card := by
  by_cases hr : r < 0
  · rw [diskUnion_of_neg hr, numComponents_empty]; exact Nat.zero_le _
  · rw [numComponents_def]
    calc (connectedComponentSet (diskUnion r ω)).ncard
        ≤ ((fun x ↦ connectedComponentIn (diskUnion r ω) x) '' (ω : Set E)).ncard :=
          Set.ncard_le_ncard (connectedComponentSet_diskUnion_subset (not_lt.mp hr) ω)
            (ω.finite_toSet.image _)
      _ ≤ (ω : Set E).ncard := Set.ncard_image_le ω.finite_toSet
      _ = ω.card := Set.ncard_coe_finset ω

end NormedComponents

/-! ### Section 2: Reusable Empty-Circle & Radical-Axis Geometry -/

section EmptyCircle

variable {X : Type*} [PseudoMetricSpace X]

/-- The open ball `B(z, R)` is empty of sites from `ω`, i.e., `∀ x ∈ ω, R ≤ dist z x`. -/
def IsEmptyCircle (ω : Finset X) (z : X) (R : ℝ) : Prop := ∀ x ∈ ω, R ≤ dist z x

/-- Definitional unfolding of `IsEmptyCircle`. -/
theorem isEmptyCircle_def (ω : Finset X) (z : X) (R : ℝ) :
    IsEmptyCircle ω z R ↔ ∀ x ∈ ω, R ≤ dist z x := by rfl

/-- Unfolding equivalence for `IsEmptyCircle`. -/
@[simp, grind =] theorem isEmptyCircle_iff {ω : Finset X} {z : X} {R : ℝ} :
    IsEmptyCircle ω z R ↔ ∀ x ∈ ω, R ≤ dist z x := by rfl

/-- Every open ball is empty of sites from the empty set. -/
theorem isEmptyCircle_empty (z : X) (R : ℝ) : IsEmptyCircle (∅ : Finset X) z R :=
  fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)

/-- `IsEmptyCircle` is antitone in the site set `ω`. -/
theorem IsEmptyCircle.anti_sites {ω₁ ω₂ : Finset X} {z : X} {R : ℝ}
    (hω : ω₁ ⊆ ω₂) (h : IsEmptyCircle ω₂ z R) : IsEmptyCircle ω₁ z R := fun x hx ↦ h x (hω hx)

/-- `IsEmptyCircle` is antitone in the radius `R`. -/
theorem IsEmptyCircle.anti_radius {ω : Finset X} {z : X} {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) (h : IsEmptyCircle ω z R₂) : IsEmptyCircle ω z R₁ :=
  fun x hx ↦ hR.trans (h x hx)

/-- The finite subset of sites in `ω` lying on the boundary sphere `dist z x = R`. -/
noncomputable def contactSites (ω : Finset X) (z : X) (R : ℝ) : Finset X := by
  classical exact ω.filter (fun x ↦ dist z x = R)

/-- Definitional membership characterization of `contactSites`. -/
theorem contactSites_def (ω : Finset X) (z : X) (R : ℝ) :
    ∀ x, x ∈ contactSites ω z R ↔ x ∈ ω ∧ dist z x = R := by
  classical intro x; simp [contactSites]

@[simp, grind =] theorem mem_contactSites {ω : Finset X} {z : X} {R : ℝ} {x : X} :
    x ∈ contactSites ω z R ↔ x ∈ ω ∧ dist z x = R := contactSites_def ω z R x

/-- Every contact site belongs to `ω`. -/
theorem contactSites_subset (ω : Finset X) (z : X) (R : ℝ) : contactSites ω z R ⊆ ω :=
  fun _ hx ↦ (mem_contactSites.mp hx).1

@[simp] theorem contactSites_empty (z : X) (R : ℝ) : contactSites (∅ : Finset X) z R = ∅ := by
  ext x; simp

end EmptyCircle

section RadicalAxis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Radical-Axis Separation Theorem**: in any real inner product space, two empty circles with
distinct centers `z₁ ≠ z₂` have disjoint interiors of the convex hulls of their contact sites. -/
theorem disjoint_interior_convexHull_contactSites {ω : Finset E} {z₁ z₂ : E} {R₁ R₂ : ℝ}
    (hne : z₁ ≠ z₂) (h₁ : IsEmptyCircle ω z₁ R₁) (h₂ : IsEmptyCircle ω z₂ R₂) :
    Disjoint (interior (convexHull ℝ (contactSites ω z₁ R₁ : Set E)))
      (interior (convexHull ℝ (contactSites ω z₂ R₂ : Set E))) := by
  have hempty : ∀ z (R : ℝ), R < 0 → (contactSites ω z R : Set E) = ∅ := fun z R hR ↦ by
    ext x; simp only [Finset.mem_coe, mem_contactSites, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ heq ↦ by linarith [dist_nonneg (x := z) (y := x)]
  by_cases hR₁ : R₁ < 0; · simp [hempty z₁ R₁ hR₁]
  by_cases hR₂ : R₂ < 0; · simp [hempty z₂ R₂ hR₂]
  push Not at hR₁ hR₂
  let c₀ : ℝ := ‖z₁‖ ^ 2 - R₁ ^ 2 - ‖z₂‖ ^ 2 + R₂ ^ 2
  let ℓ : E → ℝ := fun p ↦ 2 * inner ℝ p (z₂ - z₁) + c₀
  have hℓ_eq : ∀ p : E, (‖p - z₁‖ ^ 2 - R₁ ^ 2) - (‖p - z₂‖ ^ 2 - R₂ ^ 2) = ℓ p := fun p ↦ by
    dsimp only [ℓ, c₀]; rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]; ring
  have hconv : ∀ s : ℝ, Convex ℝ {p : E | s * ℓ p ≤ 0} := fun s x hx y hy a b ha hb hab ↦ by
    change s * ℓ x ≤ 0 at hx; change s * ℓ y ≤ 0 at hy
    have haff : ℓ (a • x + b • y) = a * ℓ x + b * ℓ y := by
      dsimp only [ℓ]; rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]; linear_combination c₀ * hab.symm
    change s * ℓ (a • x + b • y) ≤ 0; rw [haff]; nlinarith
  have hK₁ : convexHull ℝ (contactSites ω z₁ R₁ : Set E) ⊆ {p : E | 1 * ℓ p ≤ 0} :=
    convexHull_min (fun p hp ↦ by
      rcases mem_contactSites.mp hp with ⟨hpω, hdp⟩
      have hd1 : ‖p - z₁‖ = R₁ := by rwa [← dist_eq_norm, dist_comm]
      have hd2 : R₂ ≤ ‖p - z₂‖ := by rw [← dist_eq_norm, dist_comm]; exact h₂ p hpω
      change 1 * ℓ p ≤ 0; rw [one_mul, ← hℓ_eq p, hd1]; nlinarith) (hconv 1)
  have hK₂ : convexHull ℝ (contactSites ω z₂ R₂ : Set E) ⊆ {p : E | (-1) * ℓ p ≤ 0} :=
    convexHull_min (fun p hp ↦ by
      rcases mem_contactSites.mp hp with ⟨hpω, hdp⟩
      have hd2 : ‖p - z₂‖ = R₂ := by rwa [← dist_eq_norm, dist_comm]
      have hd1 : R₁ ≤ ‖p - z₁‖ := by rw [← dist_eq_norm, dist_comm]; exact h₁ p hpω
      change (-1) * ℓ p ≤ 0; rw [← hℓ_eq p, hd2]; nlinarith) (hconv (-1))
  rw [Set.disjoint_left]; intro p hp₁ hp₂
  rcases Metric.isOpen_iff.mp isOpen_interior p hp₁ with ⟨ε, hε, hball⟩
  have hv_pos : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hℓp : (-1) * ℓ p ≤ 0 := hK₂ (interior_subset hp₂)
  have hℓq : 1 * ℓ (p + (ε / (2 * ‖z₂ - z₁‖)) • (z₂ - z₁)) ≤ 0 :=
    hK₁ (interior_subset (hball (mem_ball_add_half_smul hε hv_pos)))
  have hℓq_eq : ℓ (p + (ε / (2 * ‖z₂ - z₁‖)) • (z₂ - z₁)) = ℓ p + ε * ‖z₂ - z₁‖ := by
    dsimp only [ℓ]; rw [inner_add_left, inner_smul_left]; simp only [conj_trivial]
    rw [real_inner_self_eq_norm_sq]
    have : 2 * (ε / (2 * ‖z₂ - z₁‖) * ‖z₂ - z₁‖ ^ 2) = ε * ‖z₂ - z₁‖ := by field_simp [hv_pos.ne']
    linarith
  linarith [mul_pos hε hv_pos]

end RadicalAxis

/-! ### Section 3: Planar Disjoint-Triangle Angle-Sum Bound -/

section PlanarTriangles

private lemma r2_ext {x y : R2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma r2_norm_sq (u : R2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, pow_two]

private lemma r2_dist_sq (x y : R2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, r2_norm_sq]; simp

private lemma r2_norm_eq_one_iff (u : R2) : ‖u‖ = 1 ↔ u 0 ^ 2 + u 1 ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg u) (by norm_num : (0 : ℝ) ≤ 1), one_pow, r2_norm_sq]

private noncomputable def unitDir (θ : ℝ) : R2 := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma unitDir_norm (θ : ℝ) : ‖unitDir θ‖ = 1 :=
  (r2_norm_eq_one_iff _).mpr (Real.cos_sq_add_sin_sq θ)

private lemma unitDir_add_two_pi (θ : ℝ) : unitDir (θ + 2 * π) = unitDir θ :=
  r2_ext (Real.cos_add_two_pi θ) (Real.sin_add_two_pi θ)

private lemma exists_angle_of_unit {u : R2} (hu : ‖u‖ = 1) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 2 * π ∧ unitDir α = u := by
  let z : ℂ := ⟨u 0, u 1⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z, ← pow_two, (r2_norm_eq_one_iff u).mp hu]
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz_norm; norm_num at hz_norm
  refine ⟨if 0 ≤ z.arg then z.arg else z.arg + 2 * π, ?_, ?_, r2_ext ?_ ?_⟩
  · split_ifs with h <;> [exact h; linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]]
  · split_ifs <;> linarith [Complex.arg_le_pi z, Real.pi_pos]
  · change Real.cos _ = u 0; split_ifs <;>
      simpa [Real.cos_add_two_pi, hz_norm, z] using Complex.cos_arg hz_ne
  · change Real.sin _ = u 1; split_ifs <;>
      simpa [Real.sin_add_two_pi, hz_norm, z] using Complex.sin_arg z

private lemma exists_arc_volume_eq {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α < 2 * π) (hδ : δ < π) :
    ∃ A : Set ℝ, A ⊆ Set.Ioo (0 : ℝ) (2 * π) ∧ MeasurableSet A ∧
      MeasureTheory.volume A = ENNReal.ofReal δ ∧
      ∀ θ ∈ A, ∃ t ∈ Set.Ioo (0 : ℝ) δ, unitDir θ = unitDir (α + t) := by
  by_cases hwrap : α + δ ≤ 2 * π
  · exact ⟨Set.Ioo α (α + δ), fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, measurableSet_Ioo,
      by rw [Real.volume_Ioo, add_sub_cancel_left],
      fun θ ⟨h1, h2⟩ ↦ ⟨θ - α, ⟨by linarith, by linarith⟩, by rw [add_sub_cancel]⟩⟩
  · push Not at hwrap
    have hdisj : Disjoint (Set.Ioo α (2 * π)) (Set.Ioo (0 : ℝ) (α + δ - 2 * π)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
    refine ⟨Set.Ioo α (2 * π) ∪ Set.Ioo (0 : ℝ) (α + δ - 2 * π),
      fun _ h ↦ h.elim (fun ⟨_, b⟩ ↦ ⟨by linarith, b⟩)
        (fun ⟨a, _⟩ ↦ ⟨a, by linarith [Real.pi_pos]⟩),
      measurableSet_Ioo.union measurableSet_Ioo, ?_, fun θ h ↦ h.elim
        (fun ⟨_, _⟩ ↦ ⟨θ - α, ⟨by linarith, by linarith⟩, by rw [add_sub_cancel]⟩)
        (fun ⟨_, _⟩ ↦ ⟨θ + 2 * π - α, ⟨by linarith, by linarith⟩, by
          rw [show α + (θ + 2 * π - α) = θ + 2 * π by ring, unitDir_add_two_pi]⟩)⟩
    rw [MeasureTheory.measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      sub_zero, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

private lemma mem_interior_convexHull_triangle_of_pos_weights {v p q : R2}
    (hdet : planarCross (p - v) (q - v) ≠ 0) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsum : c₁ + c₂ < 1) :
    v + c₁ • (p - v) + c₂ • (q - v) ∈ interior (convexHull ℝ ({v, p, q} : Set R2)) := by
  let d : ℝ := planarCross (p - v) (q - v)
  let fa : R2 → ℝ := fun z ↦ ((z 0 - v 0) * (q 1 - v 1) - (z 1 - v 1) * (q 0 - v 0)) / d
  let fb : R2 → ℝ := fun z ↦ ((p 0 - v 0) * (z 1 - v 1) - (p 1 - v 1) * (z 0 - v 0)) / d
  have hfa : Continuous fa := by dsimp only [fa]; fun_prop
  have hfb : Continuous fb := by dsimp only [fb]; fun_prop
  let U : Set R2 := {z | 0 < fa z} ∩ {z | 0 < fb z} ∩ {z | (fa + fb) z < 1}
  have hU_open : IsOpen U := ((isOpen_lt continuous_const hfa).inter
    (isOpen_lt continuous_const hfb)).inter (isOpen_lt (hfa.add hfb) continuous_const)
  have hU_sub : U ⊆ convexHull ℝ ({v, p, q} : Set R2) := by
    rintro z ⟨⟨ha, hb⟩, hab⟩
    change 0 < fa z at ha; change 0 < fb z at hb; change fa z + fb z < 1 at hab
    have hd_eq : d = (p 0 - v 0) * (q 1 - v 1) - (p 1 - v 1) * (q 0 - v 0) := by
      simp [d, planarCross_def]
    have hfam : fa z * d = (z 0 - v 0) * (q 1 - v 1) - (z 1 - v 1) * (q 0 - v 0) :=
      div_mul_cancel₀ _ hdet
    have hfbm : fb z * d = (p 0 - v 0) * (z 1 - v 1) - (p 1 - v 1) * (z 0 - v 0) :=
      div_mul_cancel₀ _ hdet
    have hcomb : (1 - fa z - fb z) • v + fa z • p + fb z • q = z := by
      refine r2_ext (mul_right_cancel₀ hdet ?_) (mul_right_cancel₀ hdet ?_) <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · linear_combination (p 0 - v 0) * hfam + (q 0 - v 0) * hfbm + (v 0 - z 0) * hd_eq
      · linear_combination (p 1 - v 1) * hfam + (q 1 - v 1) * hfbm + (v 1 - z 1) * hd_eq
    have h1fb : 0 < 1 - fb z := by linarith
    have hstep1 : ((1 - fa z - fb z) / (1 - fb z)) • v + (fa z / (1 - fb z)) • p ∈
        convexHull ℝ ({v, p, q} : Set R2) :=
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (div_nonneg (by linarith) h1fb.le) (div_nonneg ha.le h1fb.le)
        (by field_simp [h1fb.ne']; ring)
    have hq : q ∈ convexHull ℝ ({v, p, q} : Set R2) := subset_convexHull ℝ _ (by simp)
    have hstep2 := (convex_convexHull ℝ _) hstep1 hq h1fb.le hb.le (by ring)
    rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1fb.ne',
      mul_div_cancel₀ _ h1fb.ne', hcomb] at hstep2
  have hz_mem : v + c₁ • (p - v) + c₂ • (q - v) ∈ U := by
    have hsub : v + c₁ • (p - v) + c₂ • (q - v) - v = c₁ • (p - v) + c₂ • (q - v) := by abel
    have hfa_val : fa (v + c₁ • (p - v) + c₂ • (q - v)) = c₁ := by
      rw [show fa _ = planarCross (v + c₁ • (p - v) + c₂ • (q - v) - v) (q - v) / d by
            simp [fa, planarCross_def], hsub, planarCross_add_left, planarCross_smul_left,
        planarCross_smul_left, planarCross_self, mul_zero, add_zero, mul_div_cancel_right₀ _ hdet]
    have hfb_val : fb (v + c₁ • (p - v) + c₂ • (q - v)) = c₂ := by
      rw [show fb _ = planarCross (p - v) (v + c₁ • (p - v) + c₂ • (q - v) - v) / d by
            simp [fb, planarCross_def], hsub, planarCross_add_right, planarCross_smul_right,
        planarCross_smul_right, planarCross_self, mul_zero, zero_add, mul_div_cancel_right₀ _ hdet]
    exact ⟨⟨by change 0 < fa _; rwa [hfa_val], by change 0 < fb _; rwa [hfb_val]⟩,
      by change fa _ + fb _ < 1; rw [hfa_val, hfb_val]; exact hsum⟩
  exact interior_maximal hU_sub hU_open hz_mem

private lemma exists_sector_subset_triangle_interior_pos {v p q : R2}
    (hdet : 0 < planarCross (p - v) (q - v)) :
    ∃ A : Set ℝ, A ⊆ Set.Ioo (0 : ℝ) (2 * π) ∧ MeasurableSet A ∧
      MeasureTheory.volume A = ENNReal.ofReal (angle p v q) ∧
      ∀ θ ∈ A, ∃ ε > 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε,
        v + s • unitDir θ ∈ interior (convexHull ℝ ({v, p, q} : Set R2)) := by
  have hx_pos : 0 < ‖p - v‖ := norm_pos_iff.mpr fun h ↦ by
    rw [h, planarCross_zero_left] at hdet; exact lt_irrefl 0 hdet
  have hy_pos : 0 < ‖q - v‖ := norm_pos_iff.mpr fun h ↦ by
    rw [h, planarCross_zero_right] at hdet; exact lt_irrefl 0 hdet
  let u : R2 := ‖p - v‖⁻¹ • (p - v); let w : R2 := ‖q - v‖⁻¹ • (q - v)
  have hu_norm : ‖u‖ = 1 := norm_inv_smul_eq_one hx_pos
  have hw_norm : ‖w‖ = 1 := norm_inv_smul_eq_one hy_pos
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := (r2_norm_eq_one_iff u).mp hu_norm
  have hdet_uw : 0 < planarCross u w := by
    rw [planarCross_smul_left, planarCross_smul_right]; positivity
  let δ : ℝ := angle p v q
  have hcos_δ : Real.cos δ = inner ℝ u w := by
    dsimp only [δ, u, w]
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      inner_smul_left, inner_smul_right]; simp only [conj_trivial]
    field_simp [hx_pos.ne', hy_pos.ne']
  have hsin_sq : Real.sin δ ^ 2 = planarCross u w ^ 2 := by
    have hpyth := planarCross_sq_add_inner_sq u w
    rw [hu_norm, hw_norm, one_pow, mul_one, ← hcos_δ] at hpyth
    linarith [Real.sin_sq_add_cos_sq δ]
  have hsin_δ : Real.sin δ = planarCross u w := by
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg p v q) (angle_le_pi p v q)
    nlinarith [sq_nonneg (Real.sin δ - planarCross u w)]
  have hsin_pos : 0 < Real.sin δ := hsin_δ ▸ hdet_uw
  have hδ_lt_pi : δ < π := lt_of_le_of_ne (angle_le_pi p v q) fun hpi ↦ by
    rw [hpi, Real.sin_pi] at hsin_pos; exact lt_irrefl 0 hsin_pos
  rcases exists_angle_of_unit hu_norm with ⟨α, hα0, hα, hα_eq⟩
  have hcos_α : Real.cos α = u 0 := congrArg (fun x : R2 ↦ x 0) hα_eq
  have hsin_α : Real.sin α = u 1 := congrArg (fun x : R2 ↦ x 1) hα_eq
  have hinner_uw : inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hcos_αδ : Real.cos (α + δ) = w 0 := by
    rw [Real.cos_add, hcos_α, hsin_α, hcos_δ, hinner_uw, hsin_δ, planarCross_def]
    linear_combination w 0 * hu_sq
  have hsin_αδ : Real.sin (α + δ) = w 1 := by
    rw [Real.sin_add, hcos_α, hsin_α, hcos_δ, hinner_uw, hsin_δ, planarCross_def]
    linear_combination w 1 * hu_sq
  rcases exists_arc_volume_eq hα0 hα hδ_lt_pi with ⟨A, hsub, hmeas, hvol, harc⟩
  refine ⟨A, hsub, hmeas, hvol, fun θ hθ ↦ ?_⟩
  rcases harc θ hθ with ⟨t, ⟨ht0, htδ⟩, hdir⟩
  let a₁ : ℝ := Real.sin (δ - t) / Real.sin δ; let a₂ : ℝ := Real.sin t / Real.sin δ
  have ha₁ : 0 < a₁ := div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hsin_pos
  have ha₂ : 0 < a₂ := div_pos (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)) hsin_pos
  have hlin : unitDir (α + t) = a₁ • u + a₂ • w := r2_ext
    (by simp only [unitDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a₁, a₂]
        change Real.cos (α + t) = _; rw [← hcos_α, ← hcos_αδ]; field_simp [hsin_pos.ne']
        rw [Real.cos_add, Real.cos_add, Real.sin_sub]; ring)
    (by simp only [unitDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a₁, a₂]
        change Real.sin (α + t) = _; rw [← hsin_α, ← hsin_αδ]; field_simp [hsin_pos.ne']
        rw [Real.sin_add, Real.sin_add, Real.sin_sub]; ring)
  let c₁ : ℝ := a₁ * ‖p - v‖⁻¹; let c₂ : ℝ := a₂ * ‖q - v‖⁻¹
  have hc₁ : 0 < c₁ := mul_pos ha₁ (inv_pos.mpr hx_pos)
  have hc₂ : 0 < c₂ := mul_pos ha₂ (inv_pos.mpr hy_pos)
  refine ⟨(c₁ + c₂)⁻¹, inv_pos.mpr (by linarith), fun s ⟨hs0, hsε⟩ ↦ ?_⟩
  have hsm : s * (c₁ + c₂) < 1 :=
    (mul_lt_mul_of_pos_right hsε (by linarith)).trans_eq (inv_mul_cancel₀ (by linarith))
  rw [show v + s • unitDir θ = v + (s * c₁) • (p - v) + (s * c₂) • (q - v) by
    rw [hdir, hlin, smul_add]; dsimp only [u, w, c₁, c₂]
    rw [smul_smul, smul_smul, smul_smul, smul_smul, ← add_assoc, mul_assoc, mul_assoc]]
  exact mem_interior_convexHull_triangle_of_pos_weights hdet.ne'
    (mul_pos hs0 hc₁) (mul_pos hs0 hc₂) (by linarith)

private lemma exists_sector_subset_triangle_interior {v p q : R2}
    (hind : AffineIndependent ℝ ![v, p, q]) :
    ∃ A : Set ℝ, A ⊆ Set.Ioo (0 : ℝ) (2 * π) ∧ MeasurableSet A ∧
      MeasureTheory.volume A = ENNReal.ofReal (angle p v q) ∧
      ∀ θ ∈ A, ∃ ε > 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε,
        v + s • unitDir θ ∈ interior (convexHull ℝ ({v, p, q} : Set R2)) := by
  rcases lt_or_gt_of_ne ((planarCross_ne_zero_iff_affineIndependent v p q).mpr hind) with h | h
  · have hpos' : 0 < planarCross (q - v) (p - v) := by rw [planarCross_antisymm]; linarith
    rcases exists_sector_subset_triangle_interior_pos hpos' with ⟨A, hsub, hmeas, hvol, hray⟩
    have hset : ({v, q, p} : Set R2) = {v, p, q} := by ext x; simp [or_comm]
    exact ⟨A, hsub, hmeas, by rw [hvol, angle_comm], by simpa [hset] using hray⟩
  · exact exists_sector_subset_triangle_interior_pos h

/-- **Angular Packing Lemma**: around `v ∈ ℝ²`, pairwise disjoint open interiors of
non-degenerate triangles `(v, p i, q i)` have total angle at `v` at most `2 * π`. -/
theorem sum_angle_le_two_pi_of_disjoint_triangles {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ (Fin 2)) (p q : ι → EuclideanSpace ℝ (Fin 2))
    (hind : ∀ i, AffineIndependent ℝ ![v, p i, q i])
    (hdisj : Pairwise fun i j ↦ Disjoint
      (interior (convexHull ℝ ({v, p i, q i} : Set (EuclideanSpace ℝ (Fin 2)))))
      (interior (convexHull ℝ ({v, p j, q j} : Set (EuclideanSpace ℝ (Fin 2)))))) :
    ∑ i : ι, angle (p i) v (q i) ≤ 2 * π := by
  choose A hA_sub hA_meas hA_vol hA_ray using
    fun i : ι ↦ exists_sector_subset_triangle_interior (hind i)
  have hA_disj : Set.PairwiseDisjoint (Finset.univ : Finset ι) A := fun i _ j _ hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro θ hθi hθj
    rcases hA_ray i θ hθi with ⟨ε₁, hε₁, hr₁⟩; rcases hA_ray j θ hθj with ⟨ε₂, hε₂, hr₂⟩
    let s : ℝ := min ε₁ ε₂ / 2
    have hs : 0 < s := by dsimp only [s]; positivity
    exact Set.disjoint_left.mp (hdisj hij)
      (hr₁ s ⟨hs, by dsimp only [s]; linarith [min_le_left ε₁ ε₂]⟩)
      (hr₂ s ⟨hs, by dsimp only [s]; linarith [min_le_right ε₁ ε₂]⟩)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <|
    calc ENNReal.ofReal (∑ i : ι, angle (p i) v (q i))
        = ∑ i : ι, ENNReal.ofReal (angle (p i) v (q i)) :=
          ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ angle_nonneg (p i) v (q i))
      _ = ∑ i : ι, MeasureTheory.volume (A i) := Finset.sum_congr rfl fun i _ ↦ (hA_vol i).symm
      _ = MeasureTheory.volume (⋃ i ∈ (Finset.univ : Finset ι), A i) :=
          (MeasureTheory.measure_biUnion_finset hA_disj (fun i _ ↦ hA_meas i)).symm
      _ ≤ MeasureTheory.volume (Set.Ioo (0 : ℝ) (2 * π)) :=
          MeasureTheory.measure_mono (Set.iUnion₂_subset fun i _ ↦ hA_sub i)
      _ = ENNReal.ofReal (2 * π) := by rw [Real.volume_Ioo, sub_zero]

private lemma affineIndependent_rotate_left {v p q : R2}
    (h : AffineIndependent ℝ ![v, p, q]) : AffineIndependent ℝ ![p, q, v] := by
  have hdet := (planarCross_ne_zero_iff_affineIndependent v p q).mpr h
  exact (planarCross_ne_zero_iff_affineIndependent p q v).mp (by
    rwa [show planarCross (q - p) (v - p) = planarCross (p - v) (q - v) by
      simp only [planarCross_def, PiLp.sub_apply]; ring])

/-- **Disjoint-Open-Triangle Cardinality Bound**: a finite family of non-degenerate planar
triangles with vertices in `ω` and pairwise disjoint open interiors has size at most `2 * ω.card`.
-/
theorem card_le_two_mul_of_disjoint_triangles {ι : Type*} [Fintype ι]
    {ω : Finset (EuclideanSpace ℝ (Fin 2))} (a b c : ι → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ i, a i ∈ ω) (hb : ∀ i, b i ∈ ω) (hc : ∀ i, c i ∈ ω)
    (hind : ∀ i, AffineIndependent ℝ ![a i, b i, c i])
    (hdisj : Pairwise fun i j ↦ Disjoint
      (interior (convexHull ℝ ({a i, b i, c i} : Set (EuclideanSpace ℝ (Fin 2)))))
      (interior (convexHull ℝ ({a j, b j, c j} : Set (EuclideanSpace ℝ (Fin 2)))))) :
    Fintype.card ι ≤ 2 * ω.card := by
  classical
  let vert : ι × Fin 3 → R2 := fun ⟨i, k⟩ ↦ ![a i, b i, c i] k
  let leftN : ι × Fin 3 → R2 := fun ⟨i, k⟩ ↦ match k with | 0 => b i | 1 => c i | 2 => a i
  let rightN : ι × Fin 3 → R2 := fun ⟨i, k⟩ ↦ match k with | 0 => c i | 1 => a i | 2 => b i
  have hset_eq : ∀ ik : ι × Fin 3,
      ({vert ik, leftN ik, rightN ik} : Set R2) = {a ik.1, b ik.1, c ik.1} := by
    rintro ⟨i, k⟩; fin_cases k <;> ext x <;> simp [vert, leftN, rightN, or_comm, or_left_comm]
  have hind_k : ∀ ik : ι × Fin 3, AffineIndependent ℝ ![vert ik, leftN ik, rightN ik] := by
    rintro ⟨i, k⟩; fin_cases k
    · simpa [vert, leftN, rightN] using hind i
    · simpa [vert, leftN, rightN] using affineIndependent_rotate_left (hind i)
    · simpa [vert, leftN, rightN] using
        affineIndependent_rotate_left (affineIndependent_rotate_left (hind i))
  have hsum_tri : ∀ i : ι,
      ∑ k : Fin 3, angle (leftN (i, k)) (vert (i, k)) (rightN (i, k)) = π := fun i ↦ by
    rw [Fin.sum_univ_three]
    have hba : b i ≠ a i := fun heq ↦
      (by decide : (1 : Fin 3) ≠ 0) ((hind i).injective (by simpa using heq))
    have hpi := angle_add_angle_add_angle_eq_pi (c i) hba
    dsimp only [vert, leftN, rightN]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linarith [angle_comm (c i) (b i) (a i), angle_comm (b i) (a i) (c i),
      angle_comm (a i) (c i) (b i)]
  have hfiber : ∀ v ∈ ω, ∑ ik ∈ Finset.univ.filter (fun ik : ι × Fin 3 ↦ vert ik = v),
      angle (leftN ik) (vert ik) (rightN ik) ≤ 2 * π := fun v _ ↦ by
    let F := Finset.univ.filter (fun ik : ι × Fin 3 ↦ vert ik = v)
    rw [← Finset.sum_coe_sort F, show ∑ ik : F, angle (leftN ik.val) (vert ik.val) (rightN ik.val) =
        ∑ ik : F, angle (leftN ik.val) v (rightN ik.val) from
      Finset.sum_congr rfl fun ik _ ↦ by rw [(Finset.mem_filter.mp ik.property).2]]
    refine sum_angle_le_two_pi_of_disjoint_triangles v
      (fun ik : F ↦ leftN ik.val) (fun ik : F ↦ rightN ik.val)
      (fun ik ↦ (Finset.mem_filter.mp ik.property).2 ▸ hind_k ik.val) fun x y hxy ↦ ?_
    have hvx : vert x.val = v := (Finset.mem_filter.mp x.property).2
    have hvy : vert y.val = v := (Finset.mem_filter.mp y.property).2
    have hfst : x.val.1 ≠ y.val.1 := fun hsame ↦ hxy (Subtype.ext (Prod.ext hsame (by
      apply (hind x.val.1).injective
      have heq := hvx.trans hvy.symm; dsimp only [vert] at heq; simpa [hsame] using heq)))
    dsimp only
    rw [show ({v, leftN x.val, rightN x.val} : Set R2) = {a x.val.1, b x.val.1, c x.val.1} by
          rw [← hvx, hset_eq x.val],
        show ({v, leftN y.val, rightN y.val} : Set R2) = {a y.val.1, b y.val.1, c y.val.1} by
          rw [← hvy, hset_eq y.val]]
    exact hdisj hfst
  have hmaps : ∀ ik ∈ (Finset.univ : Finset (ι × Fin 3)), vert ik ∈ ω := by
    rintro ⟨i, k⟩ _; fin_cases k <;> [exact ha i; exact hb i; exact hc i]
  have htot : (Fintype.card ι : ℝ) * π ≤ (ω.card : ℝ) * (2 * π) :=
    calc (Fintype.card ι : ℝ) * π
        = ∑ ik : ι × Fin 3, angle (leftN ik) (vert ik) (rightN ik) := by
          rw [Fintype.sum_prod_type]; simp_rw [hsum_tri]; simp [nsmul_eq_mul]
      _ = ∑ v ∈ ω, ∑ ik ∈ Finset.univ.filter (fun ik : ι × Fin 3 ↦ vert ik = v),
            angle (leftN ik) (vert ik) (rightN ik) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ _v ∈ ω, (2 * π) := Finset.sum_le_sum hfiber
      _ = (ω.card : ℝ) * (2 * π) := by simp [nsmul_eq_mul]
  exact_mod_cast (show (Fintype.card ι : ℝ) ≤ 2 * (ω.card : ℝ) by nlinarith [Real.pi_pos])

/-- If `interior (convexHull ℝ S)` is nonempty in `ℝ²`, then `S` contains three affinely
independent points whose convex hull interior is contained in that of `S`. -/
theorem exists_triangle_subset_of_nonempty_interior_convexHull
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hne : (interior (convexHull ℝ S)).Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, AffineIndependent ℝ ![a, b, c] ∧
      interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
        interior (convexHull ℝ S) := by
  rcases hne with ⟨z, hz⟩
  rcases Metric.isOpen_iff.mp isOpen_interior z hz with ⟨ε, hε, hball⟩
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, convexHull_empty, interior_empty] at hz; exact hz
  rcases hS_ne with ⟨a, ha⟩
  have hb_ex : ∃ b ∈ S, b ≠ a := by
    by_contra hall; push Not at hall
    have hball_sub : Metric.ball z ε ⊆ {a} := fun p hp ↦ by
      have := convexHull_mono (fun x hx ↦ Set.mem_singleton_iff.mpr (hall x hx))
        (interior_subset (hball hp))
      rwa [convexHull_singleton] at this
    have hw := mem_ball_add_half_smul (p := z) (w := unitDir 0) hε
      (by rw [unitDir_norm 0]; exact zero_lt_one)
    have h0 := congrArg (fun x : R2 ↦ x 0)
      ((hball_sub hw).trans (hball_sub (Metric.mem_ball_self hε)).symm)
    simp [unitDir] at h0; linarith
  rcases hb_ex with ⟨b, hb, hba⟩
  have hc_ex : ∃ c ∈ S, planarCross (b - a) (c - a) ≠ 0 := by
    by_contra hall; push Not at hall
    let φ : R2 → ℝ := fun p ↦ planarCross (b - a) (p - a)
    have hK_sub : convexHull ℝ S ⊆ {p : R2 | φ p = 0} :=
      convexHull_min (fun x hx ↦ hall x hx) fun x hx y hy s t _ _ hst ↦ by
        change φ (s • x + t • y) = 0
        have hsub : (s • x + t • y) - a = s • (x - a) + t • (y - a) := by
          calc (s • x + t • y) - a = (s • x + t • y) - (s + t) • a := by rw [hst, one_smul]
            _ = s • (x - a) + t • (y - a) := by rw [add_smul, smul_sub, smul_sub]; abel
        dsimp only [φ] at hx hy ⊢
        rw [hsub, planarCross_add_right, planarCross_smul_right, planarCross_smul_right, hx, hy]
        ring
    let w : R2 := rot90 (b - a)
    have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hba)
    have hw_pos : 0 < ‖w‖ := by rw [norm_rot90]; exact hba_pos
    have hφz : φ z = 0 := hK_sub (interior_subset hz)
    have hφp : φ (z + (ε / (2 * ‖w‖)) • w) = 0 :=
      hK_sub (interior_subset (hball (mem_ball_add_half_smul hε hw_pos)))
    have hcalc : φ (z + (ε / (2 * ‖w‖)) • w) = φ z + (ε / (2 * ‖w‖)) * ‖b - a‖ ^ 2 := by
      dsimp only [φ]
      rw [show z + (ε / (2 * ‖w‖)) • w - a = (z - a) + (ε / (2 * ‖w‖)) • w by abel,
        planarCross_add_right, planarCross_smul_right, planarCross_self_rot90]
    linarith [mul_pos (div_pos hε (by positivity : 0 < 2 * ‖w‖)) (sq_pos_of_pos hba_pos)]
  rcases hc_ex with ⟨c, hc, hdet⟩
  refine ⟨a, ha, b, hb, c, hc, (planarCross_ne_zero_iff_affineIndependent a b c).mp hdet,
    interior_mono (convexHull_mono fun x hx ↦ ?_)⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

end PlanarTriangles

/-! ### Section 4: Nonpositive Radii and Maximal Empty Circles Inside Holes -/

section MaximalEmptyCircle

private lemma segment_ray_subsingleton {b d w x : R2}
    (hd : d ≠ 0) (hw : w ≠ 0) (horth : inner ℝ d w = 0) (hxb : x ≠ b) :
    {r : ℝ | x ∈ segment ℝ b (b + d + r • w)}.Subsingleton := fun r₁ hr₁ r₂ hr₂ ↦ by
  have hdiff : ∀ r : ℝ, x ∈ segment ℝ b (b + d + r • w) →
      ∃ t ≠ (0 : ℝ), x - b = t • (d + r • w) := by
    rintro r ⟨a, t, _, _, hab, hmem⟩
    have heq : x - b = t • (d + r • w) := by
      rw [← hmem, show a • b + t • (b + d + r • w) - b =
          a • b + t • (b + d + r • w) - (a + t) • b by rw [hab, one_smul],
        add_smul, add_assoc, smul_add]; abel
    exact ⟨t, fun ht ↦ hxb (sub_eq_zero.mp (by rwa [ht, zero_smul] at heq)), heq⟩
  rcases hdiff r₁ hr₁ with ⟨t₁, ht₁, h1⟩; rcases hdiff r₂ hr₂ with ⟨t₂, _, h2⟩
  have horth' : inner ℝ w d = 0 := by rwa [real_inner_comm]
  have hdv : ∀ (r t : ℝ), x - b = t • (d + r • w) → inner ℝ (x - b) d = t * ‖d‖ ^ 2 :=
    fun r t ht ↦ by
      rw [ht, inner_smul_left, inner_add_left, inner_smul_left]
      simp only [conj_trivial, real_inner_self_eq_norm_sq, horth', mul_zero, add_zero]
  have hwv : ∀ (r t : ℝ), x - b = t • (d + r • w) → inner ℝ (x - b) w = t * r * ‖w‖ ^ 2 :=
    fun r t ht ↦ by
      rw [ht, inner_smul_left, inner_add_left, inner_smul_left]
      simp only [conj_trivial, real_inner_self_eq_norm_sq, horth, zero_add]; ring
  have ht_eq : t₁ = t₂ := mul_right_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hd)).ne'
    ((hdv r₁ t₁ h1).symm.trans (hdv r₂ t₂ h2))
  subst ht_eq
  exact mul_left_cancel₀ ht₁ (mul_right_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
    ((hwv r₁ t₁ h1).symm.trans (hwv r₂ t₁ h2)))

private lemma isPreconnected_compl_finset (ω : Finset R2) : IsPreconnected (ω : Set R2)ᶜ := by
  intro u v hu hv hsub ⟨p, hp, hpu⟩ ⟨q, hq, hqv⟩
  by_cases hpq : p = q; · exact ⟨p, hp, hpu, hpq ▸ hqv⟩
  let d : R2 := (1 / 2 : ℝ) • (q - p); let w : R2 := rot90 (q - p)
  have hd_ne : d ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hpq))
  have hw_ne : w ≠ 0 := fun h ↦ by
    have hn : ‖w‖ = ‖q - p‖ := norm_rot90 (q - p)
    rw [h, norm_zero] at hn; exact Ne.symm hpq (sub_eq_zero.mp (norm_eq_zero.mp hn.symm))
  have horth : inner ℝ d w = 0 := by rw [inner_smul_left, inner_self_rot90, mul_zero]
  let mid : ℝ → R2 := fun r ↦ p + d + r • w
  have hmid_q : ∀ r : ℝ, mid r = q + (-d) + r • w := fun r ↦ by
    ext i; simp only [mid, d, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]; ring
  have hbad_fin : (⋃ x ∈ ω, {r : ℝ | x ∈ segment ℝ p (mid r)} ∪
      {r : ℝ | x ∈ segment ℝ q (mid r)}).Finite := ω.finite_toSet.biUnion fun x hx ↦
    (segment_ray_subsingleton hd_ne hw_ne horth (fun h ↦ hp (by rwa [← h]))).finite.union (by
      rw [show {r : ℝ | x ∈ segment ℝ q (mid r)} =
        {r : ℝ | x ∈ segment ℝ q (q + (-d) + r • w)} by ext r; simp [hmid_q]]
      exact (segment_ray_subsingleton (neg_ne_zero.mpr hd_ne) hw_ne
        (by rw [inner_neg_left, horth, neg_zero]) (fun h ↦ hq (by rwa [← h]))).finite)
  rcases Set.Infinite.exists_notMem_finite Set.infinite_univ hbad_fin with ⟨r₀, -, hr₀⟩
  let path : Set R2 := segment ℝ p (mid r₀) ∪ segment ℝ q (mid r₀)
  have hpath_sub : path ⊆ (ω : Set R2)ᶜ := fun x hx hxω ↦ hr₀ (Set.mem_biUnion hxω hx)
  rcases ((convex_segment p (mid r₀)).isPreconnected.union (mid r₀)
      (right_mem_segment ℝ p (mid r₀)) (right_mem_segment ℝ q (mid r₀))
      (convex_segment q (mid r₀)).isPreconnected) u v hu hv (hpath_sub.trans hsub)
      ⟨p, Or.inl (left_mem_segment ℝ p _), hpu⟩ ⟨q, Or.inr (left_mem_segment ℝ q _), hqv⟩ with
    ⟨z, hzp, hzu, hzv⟩
  exact ⟨z, hpath_sub hzp, hzu, hzv⟩

/-- At radius `0`, a finite point set in `ℝ²` has no holes. -/
theorem holeSet_diskUnion_zero (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    holeSet (diskUnion 0 ω) = ∅ := by
  rw [diskUnion_zero]
  exact holeSet_empty_of_isPreconnected_unbounded (isPreconnected_compl_finset ω) fun hbdd ↦
    not_isBounded_univ (by
      rw [show (Set.univ : Set R2) = (ω : Set R2) ∪ (ω : Set R2)ᶜ by simp]
      exact ω.finite_toSet.isBounded.union hbdd)

private lemma continuous_inf'_dist {E : Type*} [PseudoMetricSpace E]
    (ω : Finset E) (hω : ω.Nonempty) : Continuous (fun z : E ↦ ω.inf' hω (fun x ↦ dist z x)) := by
  classical
  induction ω using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hω)
  | insert a t _ ih =>
    by_cases ht : t.Nonempty
    · rw [show (fun z : E ↦ (insert a t).inf' hω (fun x ↦ dist z x)) =
          fun z : E ↦ min (dist z a) (t.inf' ht (fun x ↦ dist z x)) from
        funext fun z ↦ Finset.inf'_insert (f := fun x ↦ dist z x) ht]
      exact (continuous_id.dist continuous_const).min (ih ht)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using (continuous_id.dist (continuous_const : Continuous fun _ : E ↦ a))

private lemma exists_supporting_unit_vector_of_not_mem_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset E} (hSne : S.Nonempty) {z : E}
    (hz : z ∉ interior (convexHull ℝ (S : Set E))) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ x ∈ S, inner ℝ (x - z) u ≤ 0 := by
  let K : Set E := convexHull ℝ (S : Set E)
  have hy_ex : ∀ n : ℕ, ∃ y : E, dist y z < 1 / ((n : ℝ) + 1) ∧ y ∉ K := fun n ↦ by
    by_contra hall; push Not at hall
    exact hz (interior_maximal (fun p hp ↦ hall p (Metric.mem_ball.mp hp))
      Metric.isOpen_ball (Metric.mem_ball_self (by positivity)))
  choose y hy_dist hy_notK using hy_ex
  have hsep : ∀ n : ℕ, ∃ u : E, ‖u‖ = 1 ∧ ∀ x ∈ K, inner ℝ x u < inner ℝ (y n) u := fun n ↦ by
    rcases geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (S.finite_toSet.isClosed_convexHull ℝ) (hy_notK n) with ⟨f, c, hfK, hfy⟩
    let w : E := (InnerProductSpace.toDual ℝ E).symm f
    have hfw : ∀ p : E, inner ℝ p w = f p := fun p ↦ by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by
      rcases hSne with ⟨x₀, hx₀⟩
      have h1 := hfK x₀ (subset_convexHull ℝ _ hx₀)
      rw [← hfw x₀, h0, inner_zero_right] at h1; rw [← hfw (y n), h0, inner_zero_right] at hfy
      linarith
    refine ⟨‖w‖⁻¹ • w, norm_inv_smul_eq_one hw_pos, fun x hx ↦ ?_⟩
    rw [inner_smul_right, inner_smul_right]
    exact mul_lt_mul_of_pos_left (by rw [hfw x, hfw (y n)]; exact (hfK x hx).trans hfy)
      (inv_pos.mpr hw_pos)
  choose u hu_norm hu_lt using hsep
  rcases (isCompact_sphere (0 : E) 1).tendsto_subseq
      (fun n ↦ by rw [Metric.mem_sphere, dist_zero_right]; exact hu_norm n) with
    ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_lim⟩
  have hy_lim : Filter.Tendsto y Filter.atTop (nhds z) := Metric.tendsto_atTop.mpr fun ε hε ↦
    let ⟨N, hN⟩ := exists_nat_one_div_lt hε
    ⟨N, fun n hn ↦ (hy_dist n).trans_le ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)⟩
  refine ⟨u₀, by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem, fun x hx ↦ ?_⟩
  have hle : inner ℝ x u₀ ≤ inner ℝ z u₀ :=
    le_of_tendsto_of_tendsto (Filter.Tendsto.inner tendsto_const_nhds hφ_lim)
      (Filter.Tendsto.inner (hy_lim.comp hφ_mono.tendsto_atTop) hφ_lim)
      (Filter.Eventually.of_forall fun n ↦ (hu_lt (φ n) x (subset_convexHull ℝ _ hx)).le)
  rw [inner_sub_left]; linarith

/-- **Maximal Empty-Circle Theorem**: for `0 < r` and any hole `U ∈ holeSet (diskUnion r ω)` in a
nontrivial finite-dimensional real inner product space, there exist `z ∈ U` and `R > r` with
`IsEmptyCircle ω z R` and `z ∈ interior (convexHull ℝ (contactSites ω z R : Set E))`. -/
theorem exists_emptyCircle_of_mem_holeSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {r : ℝ} (hr : 0 < r) {ω : Finset E} {U : Set E} (hU : U ∈ holeSet (diskUnion r ω)) :
    ∃ z ∈ U, ∃ R > r, IsEmptyCircle ω z R ∧
      z ∈ interior (convexHull ℝ (contactSites ω z R : Set E)) := by
  classical
  rcases hU with ⟨⟨x₀, hx₀, rfl⟩, hbdd⟩
  have hω_ne : ω.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, diskUnion_empty, Set.compl_empty] at hbdd hx₀
    rw [isPreconnected_univ.connectedComponentIn hx₀] at hbdd; exact not_isBounded_univ hbdd
  let s : Set E := (diskUnion r ω)ᶜ
  have hs_open : IsOpen s := (isClosed_diskUnion r ω).isOpen_compl
  let Uset : Set E := connectedComponentIn s x₀
  let f : E → ℝ := fun z ↦ ω.inf' hω_ne (fun x ↦ dist z x)
  rcases hbdd.isCompact_closure.exists_isMaxOn ⟨x₀, subset_closure (mem_connectedComponentIn hx₀)⟩
      (continuous_inf'_dist ω hω_ne).continuousOn with ⟨z, hz_cl, hz_max⟩
  let R : ℝ := f z
  have hR_gt : r < R := lt_of_lt_of_le
    ((Finset.lt_inf'_iff _).mpr fun x hx ↦ not_le.mp fun hle ↦ hx₀ (mem_diskUnion.mpr ⟨x, hx, hle⟩))
    (hz_max (subset_closure (mem_connectedComponentIn hx₀)))
  have hz_s : z ∈ s := fun hmem ↦ let ⟨x, hx, hd⟩ := mem_diskUnion.mp hmem
    by linarith [(Finset.inf'_le (f := fun y ↦ dist z y) hx).trans hd]
  have hz_U : z ∈ Uset := closure_inter_open_subset_connectedComponentIn hs_open hz_cl hz_s
  have hempty : IsEmptyCircle ω z R := fun x hx ↦ Finset.inf'_le (f := fun y ↦ dist z y) hx
  have hS_ne : (contactSites ω z R).Nonempty :=
    let ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_inf' hω_ne (fun x ↦ dist z x)
    ⟨x, mem_contactSites.mpr ⟨hx, hxe.symm⟩⟩
  refine ⟨z, hz_U, R, hR_gt, hempty, ?_⟩
  by_contra hnot_int
  rcases exists_supporting_unit_vector_of_not_mem_interior hS_ne hnot_int with ⟨u, hu_norm, hu_le⟩
  rcases Metric.isOpen_iff.mp (isOpen_connectedComponentIn_of_isOpen hs_open x₀) z hz_U with
    ⟨δ₂, hδ₂, hball⟩
  let rest : Finset E := ω \ contactSites ω z R
  have hδ₁_ex : ∃ δ₁ > 0, ∀ x ∈ rest, R + δ₁ ≤ dist z x := by
    by_cases hrest : rest.Nonempty
    · refine ⟨rest.inf' hrest (fun x ↦ dist z x - R), (Finset.lt_inf'_iff _).mpr fun x hx ↦ ?_,
        fun x hx ↦ by linarith [Finset.inf'_le (f := fun y ↦ dist z y - R) hx]⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hxω, hxnot⟩
      exact sub_pos.mpr (lt_of_le_of_ne (hempty x hxω)
        fun heq ↦ hxnot (mem_contactSites.mpr ⟨hxω, heq.symm⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at hrest
      exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (Finset.notMem_empty _ (hrest ▸ hx))⟩
  rcases hδ₁_ex with ⟨δ₁, hδ₁, hrest_gap⟩
  let t : ℝ := min δ₁ δ₂ / 2
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hzt_U : z + t • u ∈ Uset := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg ht_pos.le]; dsimp only [t]; linarith [min_le_right δ₁ δ₂])
  have hR_lt_ft : R < f (z + t • u) := (Finset.lt_inf'_iff _).mpr fun x hx ↦ by
    by_cases hxc : x ∈ contactSites ω z R
    · have hdist_sq : dist (z + t • u) x ^ 2 = R ^ 2 - 2 * t * inner ℝ (x - z) u + t ^ 2 := by
        rw [dist_eq_norm, show z + t • u - x = (z - x) + t • u by abel, norm_add_sq_real,
          norm_smul, hu_norm, mul_one, Real.norm_of_nonneg ht_pos.le,
          show ‖z - x‖ = R by rw [← dist_eq_norm, (mem_contactSites.mp hxc).2],
          inner_smul_right, show z - x = -(x - z) by abel, inner_neg_left]; ring
      have : R ^ 2 < dist (z + t • u) x ^ 2 := by nlinarith [hu_le x hxc, sq_pos_of_pos ht_pos]
      nlinarith [dist_nonneg (x := z + t • u) (y := x), hr.le.trans hR_gt.le]
    · have hgap := hrest_gap x (Finset.mem_sdiff.mpr ⟨hx, hxc⟩)
      have hmove : dist z (z + t • u) = t := by
        rw [dist_eq_norm, show z - (z + t • u) = -(t • u) by abel, norm_neg, norm_smul, hu_norm,
          mul_one, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t] at hmove; linarith [dist_triangle z (z + t • u) x, min_le_left δ₁ δ₂]
  have hmax : f (z + t • u) ≤ R := hz_max (subset_closure hzt_U)
  linarith

end MaximalEmptyCircle

/-! ### Section 5: Main Unconditional Euler--Poincaré Bounds in `ℝ²` -/

section MainBounds

private lemma card_finset_holes_le {r : ℝ} (hr : 0 < r) (ω : Finset R2)
    {F : Finset (Set R2)} (hF : (F : Set (Set R2)) ⊆ holeSet (diskUnion r ω)) :
    F.card ≤ 2 * ω.card := by
  choose z hzU R _ hempty hzint using fun U : F ↦
    exists_emptyCircle_of_mem_holeSet hr (hF U.property)
  choose a ha b hb c hc hind hsub using
    fun U : F ↦ exists_triangle_subset_of_nonempty_interior_convexHull ⟨z U, hzint U⟩
  have hdisj_tri : Pairwise fun U₁ U₂ : F ↦ Disjoint
      (interior (convexHull ℝ ({a U₁, b U₁, c U₁} : Set R2)))
      (interior (convexHull ℝ ({a U₂, b U₂, c U₂} : Set R2))) := fun U₁ U₂ hne ↦ by
    have hU := disjoint_of_mem_connectedComponentSet_ne
      (holeSet_subset_connectedComponentSet _ (hF U₁.property))
      (holeSet_subset_connectedComponentSet _ (hF U₂.property)) (fun h ↦ hne (Subtype.ext h))
    have hz_ne : z U₁ ≠ z U₂ := fun h ↦ Set.disjoint_left.mp hU (hzU U₁) (h ▸ hzU U₂)
    exact (disjoint_interior_convexHull_contactSites hz_ne (hempty U₁) (hempty U₂)).mono
      (hsub U₁) (hsub U₂)
  simpa only [Fintype.card_coe] using card_le_two_mul_of_disjoint_triangles (ω := ω) a b c
    (fun U ↦ contactSites_subset _ _ _ (ha U)) (fun U ↦ contactSites_subset _ _ _ (hb U))
    (fun U ↦ contactSites_subset _ _ _ (hc U)) hind hdisj_tri

/-- **Finiteness of Holes**: for all `r : ℝ` and finite `ω ⊂ ℝ²`, `holeSet (diskUnion r ω)` is
finite. -/
theorem finite_holeSet_diskUnion (r : ℝ) (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    (holeSet (diskUnion r ω)).Finite := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [holeSet_diskUnion_of_neg hr]; exact Set.finite_empty
  · rw [holeSet_diskUnion_zero]; exact Set.finite_empty
  · by_contra hinf
    rcases Set.Infinite.exists_subset_card_eq hinf (2 * ω.card + 1) with ⟨F, hF_sub, hF_card⟩
    have := card_finset_holes_le hr ω hF_sub; omega

/-- **Hole Count Bound**: `numHoles (diskUnion r ω) ≤ 2 * ω.card` for all `r : ℝ` and `ω ⊂ ℝ²`. -/
theorem numHoles_diskUnion_le (r : ℝ) (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    numHoles (diskUnion r ω) ≤ 2 * ω.card := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [numHoles_def, holeSet_diskUnion_of_neg hr, Set.ncard_empty]; exact Nat.zero_le _
  · rw [numHoles_def, holeSet_diskUnion_zero, Set.ncard_empty]; exact Nat.zero_le _
  · have hfin := finite_holeSet_diskUnion r ω
    rw [numHoles_def, ← hfin.coe_toFinset, Set.ncard_coe_finset]
    exact card_finset_holes_le hr ω (by rw [hfin.coe_toFinset])

/-- Upper bound: `topEulerChar (diskUnion r ω) ≤ ω.card`. -/
theorem topEulerChar_diskUnion_le (r : ℝ) (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    topEulerChar (diskUnion r ω) ≤ (ω.card : ℤ) := by
  rw [topEulerChar_def]
  linarith [Int.ofNat_le.mpr (numComponents_diskUnion_le r ω),
    Int.natCast_nonneg (numHoles (diskUnion r ω))]

/-- Lower bound: `-(2 * ω.card) ≤ topEulerChar (diskUnion r ω)`. -/
theorem neg_two_mul_le_topEulerChar_diskUnion (r : ℝ) (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    -(2 * (ω.card : ℤ)) ≤ topEulerChar (diskUnion r ω) := by
  rw [topEulerChar_def]
  have hh : (numHoles (diskUnion r ω) : ℤ) ≤ 2 * (ω.card : ℤ) := by
    exact_mod_cast numHoles_diskUnion_le r ω
  linarith [Int.natCast_nonneg (numComponents (diskUnion r ω))]

/-- Sharp linear Euler--Poincaré bound: `|topEulerChar (diskUnion r ω)| ≤ 2 * ω.card`. -/
theorem abs_topEulerChar_diskUnion_le_two_mul (r : ℝ) (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    |topEulerChar (diskUnion r ω)| ≤ 2 * (ω.card : ℤ) :=
  abs_le.mpr ⟨neg_two_mul_le_topEulerChar_diskUnion r ω,
    by linarith [topEulerChar_diskUnion_le r ω, Int.natCast_nonneg ω.card]⟩

/-- Kendall's Euler--Poincaré bound: `|topEulerChar (diskUnion r ω)| ≤ 3 * ω.card`. -/
theorem abs_topEulerChar_diskUnion_le_three_mul (r : ℝ) (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    |topEulerChar (diskUnion r ω)| ≤ 3 * (ω.card : ℤ) := by
  linarith [abs_topEulerChar_diskUnion_le_two_mul r ω, Int.natCast_nonneg ω.card]

end MainBounds

/-! ### Section 6: Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Empty-set component count witness. -/
theorem numComponents_diskUnion_empty (r : ℝ) :
    numComponents (diskUnion r (∅ : Finset (EuclideanSpace ℝ (Fin 2)))) = 0 := by simp

/-- Empty-set hole count witness. -/
theorem numHoles_diskUnion_empty (r : ℝ) :
    numHoles (diskUnion r (∅ : Finset (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  rw [diskUnion_empty]; exact numHoles_empty

/-- Empty-set Euler characteristic witness. -/
theorem topEulerChar_diskUnion_empty (r : ℝ) :
    topEulerChar (diskUnion r (∅ : Finset (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  rw [diskUnion_empty]; exact topEulerChar_empty

/-- A single closed disk in `ℝ²` has no holes (for every center `c` and radius `r : ℝ`). -/
theorem holeSet_closedBall_eq_empty (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    holeSet (Metric.closedBall c r) = ∅ := by
  by_cases hr : r < 0; · rw [Metric.closedBall_eq_empty.mpr hr]; exact holeSet_empty
  push Not at hr
  apply holeSet_empty_of_isPreconnected_unbounded _ (fun hbdd ↦ not_isBounded_univ (by
    rw [show (Set.univ : Set R2) = Metric.closedBall c r ∪ (Metric.closedBall c r)ᶜ by simp]
    exact Metric.isBounded_closedBall.union hbdd))
  let R : ℝ := r + 1; have hR_pos : 0 < R := by linarith
  let circle : Set R2 := (fun θ : ℝ ↦ c + R • unitDir θ) '' Set.univ
  have hcircle_sub : circle ⊆ (Metric.closedBall c r)ᶜ := by
    rintro _ ⟨θ, -, rfl⟩ hmem
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, unitDir_norm θ,
      mul_one, Real.norm_of_nonneg hR_pos.le] at hmem; linarith
  have hcircle_conn : IsPreconnected circle := isPreconnected_univ.image _ (continuous_const.add
    (((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i; exacts [Real.continuous_cos, Real.continuous_sin])).const_smul R)).continuousOn
  have hray_sub : ∀ x ∈ (Metric.closedBall c r)ᶜ,
      segment ℝ x (c + (R / ‖x - c‖) • (x - c)) ⊆ (Metric.closedBall c r)ᶜ := by
    intro x hx p ⟨a, b, ha, hb, hab, hp⟩ hmem; subst hp
    have hxc : r < ‖x - c‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hx
    have hxc_pos : 0 < ‖x - c‖ := lt_of_le_of_lt hr hxc
    have hdiff : a • x + b • (c + (R / ‖x - c‖) • (x - c)) - c =
        (a + b * (R / ‖x - c‖)) • (x - c) := by
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination c i * hab
    rw [Metric.mem_closedBall, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity),
      show (a + b * (R / ‖x - c‖)) * ‖x - c‖ = a * ‖x - c‖ + b * R by
        field_simp [hxc_pos.ne']] at hmem
    rcases eq_or_lt_of_le ha with rfl | _
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith [show r = a * r + b * r by rw [← add_mul, hab, one_mul]]
  have hend : ∀ x ∈ (Metric.closedBall c r)ᶜ, c + (R / ‖x - c‖) • (x - c) ∈ circle := fun x hx ↦ by
    have hxc_pos : 0 < ‖x - c‖ :=
      lt_of_le_of_lt hr (by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hx)
    rcases exists_angle_of_unit (norm_inv_smul_eq_one hxc_pos) with ⟨α, -, -, hα⟩
    exact ⟨α, Set.mem_univ _, by dsimp only; rw [hα, smul_smul, div_eq_mul_inv]⟩
  rw [show (Metric.closedBall c r)ᶜ = ⋃ x : {y : R2 // y ∈ (Metric.closedBall c r)ᶜ},
      (circle ∪ segment ℝ x.val (c + (R / ‖x.val - c‖) • (x.val - c))) by
    ext y; refine ⟨fun hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Or.inr (left_mem_segment ℝ y _)⟩,
      fun hy ↦ let ⟨x, hx⟩ := Set.mem_iUnion.mp hy
        hx.elim (fun h ↦ hcircle_sub h) (fun h ↦ hray_sub x.val x.property h)⟩]
  exact isPreconnected_iUnion
    ⟨c + R • unitDir 0, Set.mem_iInter.mpr fun _ ↦ Or.inl ⟨0, trivial, rfl⟩⟩
    fun x ↦ hcircle_conn.union (c + (R / ‖x.val - c‖) • (x.val - c)) (hend x.val x.property)
      (right_mem_segment ℝ x.val _) (convex_segment x.val _).isPreconnected

/-- Singleton component count witness: for `0 ≤ r`, `diskUnion r {c}` has `1` component. -/
theorem numComponents_diskUnion_singleton {r : ℝ} (hr : 0 ≤ r) (c : EuclideanSpace ℝ (Fin 2)) :
    numComponents (diskUnion r ({c} : Finset (EuclideanSpace ℝ (Fin 2)))) = 1 := by
  rw [diskUnion_singleton]
  exact numComponents_eq_one_of_isConnected
    ⟨⟨c, Metric.mem_closedBall_self hr⟩, (convex_closedBall c r).isPreconnected⟩

/-- Singleton hole count witness: `diskUnion r {c}` has `0` holes for every `r : ℝ`. -/
theorem numHoles_diskUnion_singleton (r : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    numHoles (diskUnion r ({c} : Finset (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  rw [diskUnion_singleton, numHoles_def, holeSet_closedBall_eq_empty, Set.ncard_empty]

/-- Singleton Euler characteristic witness: for `0 ≤ r`, `topEulerChar (diskUnion r {c}) = 1`. -/
theorem topEulerChar_diskUnion_singleton {r : ℝ} (hr : 0 ≤ r) (c : EuclideanSpace ℝ (Fin 2)) :
    topEulerChar (diskUnion r ({c} : Finset (EuclideanSpace ℝ (Fin 2)))) = 1 := by
  rw [topEulerChar_def, numComponents_diskUnion_singleton hr c, numHoles_diskUnion_singleton r c]
  norm_num

/-- Positive and negative witnesses for `IsEmptyCircle` on `ℝ²`. -/
theorem exists_isEmptyCircle_and_not_isEmptyCircle :
    ∃ (ω : Finset (EuclideanSpace ℝ (Fin 2))) (z : EuclideanSpace ℝ (Fin 2)),
      IsEmptyCircle ω z 1 ∧ ¬ IsEmptyCircle ω z 2 := by
  let p : R2 := WithLp.toLp 2 ![1, 0]
  have hp : ‖p‖ = 1 := (r2_norm_eq_one_iff p).mpr (by simp [p])
  refine ⟨{p}, 0, fun x hx ↦ by rw [Finset.mem_singleton.mp hx, dist_zero_left, hp], fun h ↦ ?_⟩
  have := h p (Finset.mem_singleton_self p); rw [dist_zero_left, hp] at this; linarith

/-- The four corner sites `(1, 1), (-1, 1), (-1, -1), (1, -1)` in `ℝ²`. -/
noncomputable def fourDiskRing : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact {WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-1, 1],
    WithLp.toLp 2 ![-1, -1], WithLp.toLp 2 ![1, -1]}

/-- Membership characterization of `fourDiskRing`. -/
theorem mem_fourDiskRing {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fourDiskRing ↔ x = WithLp.toLp 2 ![1, 1] ∨ x = WithLp.toLp 2 ![-1, 1] ∨
      x = WithLp.toLp 2 ![-1, -1] ∨ x = WithLp.toLp 2 ![1, -1] := by classical simp [fourDiskRing]

/-- The four-disk ring has cardinality `4`. -/
theorem card_fourDiskRing : fourDiskRing.card = 4 := by
  classical
  have ne0 : ∀ a b c d : ℝ, a ≠ c → (WithLp.toLp 2 ![a, b] : R2) ≠ WithLp.toLp 2 ![c, d] :=
    fun _ _ _ _ hac h ↦ hac (congrArg (fun x : R2 ↦ x 0) h)
  have ne1 : ∀ a b c d : ℝ, b ≠ d → (WithLp.toLp 2 ![a, b] : R2) ≠ WithLp.toLp 2 ![c, d] :=
    fun _ _ _ _ hbd h ↦ hbd (congrArg (fun x : R2 ↦ x 1) h)
  simp [fourDiskRing, Finset.card_insert_of_notMem, ne0 1 1 (-1) 1 (by norm_num),
    ne0 1 1 (-1) (-1) (by norm_num), ne1 1 1 1 (-1) (by norm_num),
    ne1 (-1) 1 (-1) (-1) (by norm_num), ne0 (-1) 1 1 (-1) (by norm_num),
    ne0 (-1) (-1) 1 (-1) (by norm_num)]

/-- The origin `(0, 0)` does not lie in the unit-radius disk union of `fourDiskRing`. -/
theorem zero_not_mem_diskUnion_fourDiskRing :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ diskUnion 1 fourDiskRing := fun hmem ↦ by
  rcases mem_diskUnion.mp hmem with ⟨x, hx, hd⟩
  have hsq : dist (0 : R2) x ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := (0 : R2)) (y := x)]
  rw [r2_dist_sq] at hsq
  rcases mem_fourDiskRing.mp hx with rfl | rfl | rfl | rfl <;> norm_num [PiLp.zero_apply] at hsq

private lemma mem_diskUnion_fourDiskRing_of_edge {x : R2}
    (h0 : |x 0| ≤ 1) (h1 : |x 1| ≤ 1) (hedge : |x 0| = 1 ∨ |x 1| = 1) :
    x ∈ diskUnion 1 fourDiskRing := by
  let c : R2 := WithLp.toLp 2 ![if 0 ≤ x 0 then 1 else -1, if 0 ≤ x 1 then 1 else -1]
  have hc : c ∈ fourDiskRing := mem_fourDiskRing.mpr (by dsimp only [c]; split_ifs <;> simp)
  have hgap : ∀ a : ℝ, (a - (if 0 ≤ a then 1 else -1)) ^ 2 = (1 - |a|) ^ 2 := fun a ↦ by
    split_ifs with ha
    · rw [abs_of_nonneg ha]; ring
    · rw [abs_of_neg (not_le.mp ha)]; ring
  have hdsq : dist x c ^ 2 ≤ 1 := by
    rw [r2_dist_sq]
    have hc0 : c 0 = if 0 ≤ x 0 then 1 else -1 := rfl
    have hc1 : c 1 = if 0 ≤ x 1 then 1 else -1 := rfl
    rw [hc0, hc1, hgap (x 0), hgap (x 1)]
    rcases hedge with he0 | he1
    · rw [he0]; nlinarith [abs_nonneg (x 1)]
    · rw [he1]; nlinarith [abs_nonneg (x 0)]
  exact mem_diskUnion.mpr ⟨c, hc, by nlinarith [dist_nonneg (x := x) (y := c)]⟩

private lemma isOpen_openUnitSquare : IsOpen {p : R2 | |p 0| < 1 ∧ |p 1| < 1} :=
  (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)

/-- Every point on the boundary of `[-1, 1] × [-1, 1]` lies in `diskUnion 1 fourDiskRing`. -/
theorem frontier_unitSquare_subset_diskUnion_fourDiskRing :
    frontier {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} ⊆
      diskUnion 1 fourDiskRing := fun x hx ↦ by
  have hclosed : IsClosed {p : R2 | |p 0| ≤ 1 ∧ |p 1| ≤ 1} :=
    (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
  have hmem_sq : |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by have h1 := hx.1; rwa [hclosed.closure_eq] at h1
  have hnot_open : ¬ (|x 0| < 1 ∧ |x 1| < 1) := fun hlt ↦ hx.2 (interior_maximal
    (show {p : R2 | |p 0| < 1 ∧ |p 1| < 1} ⊆ {p : R2 | |p 0| ≤ 1 ∧ |p 1| ≤ 1} from
      fun _ h ↦ ⟨h.1.le, h.2.le⟩) isOpen_openUnitSquare hlt)
  exact mem_diskUnion_fourDiskRing_of_edge hmem_sq.1 hmem_sq.2
    ((lt_or_eq_of_le hmem_sq.1).elim (fun h0 ↦ Or.inr ((lt_or_eq_of_le hmem_sq.2).elim
      (fun h1 ↦ False.elim (hnot_open ⟨h0, h1⟩)) id)) Or.inl)

/-- Non-trivial hole witness: `1 ≤ numHoles (diskUnion 1 fourDiskRing)`. -/
theorem one_le_numHoles_diskUnion_fourDiskRing : 1 ≤ numHoles (diskUnion 1 fourDiskRing) := by
  let U : Set R2 := connectedComponentIn (diskUnion 1 fourDiskRing)ᶜ 0
  let W : Set R2 := {p : R2 | |p 0| < 1 ∧ |p 1| < 1}
  let V : Set R2 := {p : R2 | 1 < |p 0| ∨ 1 < |p 1|}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const (continuous_abs.comp (PiLp.continuous_apply 2 _ 0))).union
      (isOpen_lt continuous_const (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)))
  have hcover : (diskUnion 1 fourDiskRing)ᶜ ⊆ W ∪ V := fun p hp ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or, W, V, Set.mem_ofPred_eq, not_and, not_lt] at hnot
    exact hp (mem_diskUnion_fourDiskRing_of_edge hnot.2.1 hnot.2.2
      ((lt_or_eq_of_le hnot.2.1).elim (fun h0 ↦ Or.inr (le_antisymm hnot.2.2 (hnot.1 h0))) Or.inl))
  have hU_sub_W : U ⊆ W := fun x hx ↦ ((connectedComponentIn_subset _ _).trans hcover hx).elim id
    fun hxV ↦ by
      rcases isPreconnected_connectedComponentIn W V isOpen_openUnitSquare hV_open
        ((connectedComponentIn_subset _ _).trans hcover)
        ⟨0, mem_connectedComponentIn zero_not_mem_diskUnion_fourDiskRing, by simp [W]⟩
        ⟨x, hx, hxV⟩ with ⟨z, -, ⟨h0, h1⟩, hzV⟩
      rcases hzV with h0' | h1' <;> linarith
  have hW_bdd : Bornology.IsBounded W :=
    (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, fun p ⟨h0, h1⟩ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖p‖ ^ 2 ≤ 4 := by
        rw [r2_norm_sq]; nlinarith [sq_abs (p 0), sq_abs (p 1), abs_nonneg (p 0), abs_nonneg (p 1)]
      nlinarith [norm_nonneg p]⟩
  rw [numHoles_def]
  exact (Set.ncard_pos (finite_holeSet_diskUnion 1 fourDiskRing)).mpr
    ⟨U, ⟨0, zero_not_mem_diskUnion_fourDiskRing, rfl⟩, hW_bdd.subset hU_sub_W⟩

end Witnesses

end EuclideanGeometry
