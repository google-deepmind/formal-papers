module

public import PaperLib.Topology.FixedPoint.Nadler
public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space

import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Bead Spaces, Asymptotic Centers, Goebel's Regular Subsequences, and Lim's Theorem

This module develops Pasicki's bead spaces, asymptotic radii and centers for set families and
bounded sequences, Pasicki's bead-space center theorem, Goebel's regular subsequence lemma,
Pasicki's almost-convergence lemma for regular sequences in bead spaces, the bead-space
asymptotic-center fixed-point principle for multivalued mappings, and Lim's (1974) fixed-point
theorem for compact-valued Hausdorff-nonexpansive mappings on bounded closed convex subsets of
uniformly convex Banach spaces.

## Main declarations

- `Metric.IsBeadSpace`, `Metric.isBeadSpace_iff`, `Metric.IsBeadSpace.exists_ball_inter_subset`,
  `Metric.isBeadSpace_iff_closedBall`, `Convex.isBeadSpace`,
  `Metric.instIsBeadSpaceOfUniformConvexSpace`, `Metric.instIsBeadSpaceOfSubsingleton`,
  `Metric.not_isBeadSpace_prod_real`: bead spaces, closed-ball characterization, uniform convexity
  and subsingleton instances, and the Euclidean sup-metric product counterexample.
- `Metric.familyRadiusAt`, `Metric.familyRadius`, `Metric.familyCenter`,
  `Metric.mem_familyCenter_iff`, `Metric.lipschitzWith_familyRadiusAt`, `Metric.tailFamily`,
  `Metric.seqRadiusAt`, `Metric.seqRadius`, `Metric.seqCenter`, `Metric.seqRadiusAt_eq_limsup`:
  set-family and sequence asymptotic radii and centers, $1$-Lipschitz continuity, limsup formula,
  subsequence monotonicity, and shift invariance.
- `Metric.exists_pos_forall_dist_lt_of_familyRadiusAt_lt`, `Metric.subsingleton_familyCenter`,
  `Metric.existsUnique_mem_familyCenter`, `Metric.exists_familyCenter_eq_singleton`,
  `Metric.subsingleton_seqCenter`, `Metric.existsUnique_mem_seqCenter`,
  `Metric.exists_seqCenter_eq_singleton`: Pasicki's bead-space center theorem for directed families
  and bounded sequences.
- `Metric.IsRegularSeq`, `Metric.IsAlmostConvergentSeq`, `Metric.IsRegularSeq.subseq`,
  `Metric.exists_isRegularSeq_subseq`, `Metric.IsRegularSeq.isAlmostConvergentSeq`: Goebel's
  regular subsequence lemma and Pasicki's almost-convergence lemma in bead spaces.
- `Metric.mem_of_isRegularSeq_of_limsup_infDist_le`,
  `Metric.exists_fixedPt_of_nonexpansive_of_tendsto_infDist_zero`, `Metric.exists_fixedPt_lim`:
  bead-space asymptotic-center fixed-point principle and Lim's (1974) multivalued fixed-point
  theorem.

## References

* Lech Pasicki, *Contractions, inwardness, tool theorems*, arXiv:2104.12393 (2021) (source
  licensed under CC0 1.0).
-/

@[expose] public section

open Bornology Filter Set
open scoped Topology

namespace Metric

/-! ### Bead Spaces -/

section BeadSpace

/-- A pseudometric space $(X, d)$ is a *bead space* if for all $r > 0$ and $\beta > 0$ there
exists $\delta > 0$ such that whenever $\beta \le d(x, y)$, the intersection of open balls
$B(x, r + \delta) \cap B(y, r + \delta)$ lies inside some open ball $B(z, r - \delta)$. -/
class IsBeadSpace (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Uniform ball-intersection shrinking property defining a bead space. -/
  exists_delta_ball_inter_subset :
    ∀ r > 0, ∀ β > 0, ∃ δ > 0,
      ∀ x y : X, β ≤ dist x y → ∃ z : X, ball x (r + δ) ∩ ball y (r + δ) ⊆ ball z (r - δ)

/-- Characterization of `Metric.IsBeadSpace`. -/
@[grind =]
lemma isBeadSpace_iff {X : Type*} [PseudoMetricSpace X] :
    IsBeadSpace X ↔
      ∀ r > 0, ∀ β > 0, ∃ δ > 0,
        ∀ x y : X, β ≤ dist x y → ∃ z : X, ball x (r + δ) ∩ ball y (r + δ) ⊆ ball z (r - δ) :=
  ⟨fun h ↦ h.exists_delta_ball_inter_subset, fun h ↦ ⟨h⟩⟩

/-- Implicit-radius form of the bead-space ball-intersection shrinking property. -/
theorem IsBeadSpace.exists_ball_inter_subset {X : Type*} [PseudoMetricSpace X] [IsBeadSpace X]
    {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    ∃ δ > 0, ∀ x y : X, β ≤ dist x y → ∃ z : X, ball x (r + δ) ∩ ball y (r + δ) ⊆ ball z (r - δ) :=
  IsBeadSpace.exists_delta_ball_inter_subset r hr β hβ

/-- Closed-ball characterization of `Metric.IsBeadSpace`: a pseudometric space is a bead space if
and only if the bead shrinking condition holds with closed balls in place of open balls. -/
theorem isBeadSpace_iff_closedBall {X : Type*} [PseudoMetricSpace X] :
    IsBeadSpace X ↔
      ∀ r > 0, ∀ β > 0, ∃ δ > 0,
        ∀ x y : X, β ≤ dist x y →
          ∃ z : X, closedBall x (r + δ) ∩ closedBall y (r + δ) ⊆ closedBall z (r - δ) := by
  constructor
  · intro h r hr β hβ
    obtain ⟨δ₀, hδ₀, hball⟩ := h.exists_delta_ball_inter_subset r hr β hβ
    refine ⟨δ₀ / 2, half_pos hδ₀, fun x y hxy ↦ ?_⟩
    obtain ⟨z, hz⟩ := hball x y hxy
    refine ⟨z, fun w hw ↦ ?_⟩
    have hw_in : w ∈ ball x (r + δ₀) ∩ ball y (r + δ₀) := by
      refine ⟨?_, ?_⟩ <;> rw [mem_ball]
      · exact (mem_closedBall.mp hw.1).trans_lt (by linarith)
      · exact (mem_closedBall.mp hw.2).trans_lt (by linarith)
    exact mem_closedBall.mpr ((mem_ball.mp (hz hw_in)).le.trans (by linarith))
  · intro h
    refine ⟨fun r hr β hβ ↦ ?_⟩
    obtain ⟨δ₀, hδ₀, hcball⟩ := h r hr β hβ
    refine ⟨δ₀ / 2, half_pos hδ₀, fun x y hxy ↦ ?_⟩
    obtain ⟨z, hz⟩ := hcball x y hxy
    refine ⟨z, fun w hw ↦ ?_⟩
    have hw_in : w ∈ closedBall x (r + δ₀) ∩ closedBall y (r + δ₀) := by
      refine ⟨?_, ?_⟩ <;> rw [mem_closedBall]
      · exact (mem_ball.mp hw.1).le.trans (by linarith)
      · exact (mem_ball.mp hw.2).le.trans (by linarith)
    exact mem_ball.mpr ((mem_closedBall.mp (hz hw_in)).trans_lt (by linarith))

/-- Closed-ball form of the bead-space ball-intersection shrinking property. -/
theorem IsBeadSpace.exists_closedBall_inter_subset {X : Type*} [PseudoMetricSpace X]
    [hX : IsBeadSpace X] {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    ∃ δ > 0, ∀ x y : X, β ≤ dist x y →
      ∃ z : X, closedBall x (r + δ) ∩ closedBall y (r + δ) ⊆ closedBall z (r - δ) :=
  isBeadSpace_iff_closedBall.mp hX r hr β hβ

/-- Every convex subset of a uniformly convex real normed space is a bead space. -/
theorem _root_.Convex.isBeadSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {C : Set E} (hC : Convex ℝ C) : IsBeadSpace C := by
  refine ⟨fun r hr β hβ ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, huc⟩ :=
    exists_forall_closed_ball_dist_add_le_two_sub E (by positivity : 0 < β / (2 * r))
  let δ : ℝ := min (r / 2) (δ₀ * r / 5)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_r2 : δ ≤ r / 2 := min_le_left _ _
  have hδ_le_uc : δ ≤ δ₀ * r / 5 := min_le_right _ _
  have hrδ_pos : 0 < r + δ := by linarith
  have hrδ_le : r + δ ≤ 2 * r := by linarith
  refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
  let z : C := ⟨(1 / 2 : ℝ) • (x : E) + (1 / 2 : ℝ) • (y : E),
    hC x.property y.property (by positivity) (by positivity) (by norm_num)⟩
  refine ⟨z, fun w ⟨hwx, hwy⟩ ↦ ?_⟩
  rw [mem_ball, Subtype.dist_eq, dist_eq_norm] at hwx hwy ⊢
  let u : E := (r + δ)⁻¹ • ((w : E) - (x : E))
  let v : E := (r + δ)⁻¹ • ((w : E) - (y : E))
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hrδ_pos.le), inv_mul_le_iff₀ hrδ_pos, mul_one]
    exact hwx.le
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hrδ_pos.le), inv_mul_le_iff₀ hrδ_pos, mul_one]
    exact hwy.le
  have huv_eq : u - v = (r + δ)⁻¹ • ((y : E) - (x : E)) := by
    dsimp [u, v]
    rw [← smul_sub]
    congr 1
    abel
  have hxy_norm : β ≤ ‖(y : E) - (x : E)‖ := by
    rw [norm_sub_rev, ← dist_eq_norm, ← Subtype.dist_eq]
    exact hxy
  have huv : β / (2 * r) ≤ ‖u - v‖ := by
    rw [huv_eq, norm_smul_of_nonneg (inv_nonneg.mpr hrδ_pos.le), div_eq_inv_mul]
    exact mul_le_mul ((inv_le_inv₀ (by positivity) hrδ_pos).mpr hrδ_le) hxy_norm
      (by positivity) (by positivity)
  have hsum : ‖u + v‖ ≤ 2 - δ₀ := huc hu hv huv
  have hwz_eq : (w : E) - (z : E) = ((r + δ) / 2) • (u + v) := by
    have hcoeff : ((r + δ) / 2) * (r + δ)⁻¹ = 1 / 2 := by field_simp
    dsimp [u, v, z]
    rw [smul_add, smul_smul, smul_smul, hcoeff]
    module
  have hnorm_wz : ‖(w : E) - (z : E)‖ ≤ ((r + δ) / 2) * (2 - δ₀) := by
    rw [hwz_eq, norm_smul_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hstrict : ((r + δ) / 2) * (2 - δ₀) < r - δ := by
    have h1 : 5 * δ ≤ δ₀ * r := by linarith
    have h2 : 0 < δ₀ * δ := mul_pos hδ₀ hδ_pos
    nlinarith
  exact hnorm_wz.trans_lt hstrict

/-- Every uniformly convex real normed space is a bead space. -/
instance instIsBeadSpaceOfUniformConvexSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] : IsBeadSpace E := by
  have huniv : IsBeadSpace (Set.univ : Set E) :=
    (convex_univ : Convex ℝ (Set.univ : Set E)).isBeadSpace
  refine ⟨fun r hr β hβ ↦ ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := huniv.exists_delta_ball_inter_subset r hr β hβ
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hsub ⟨x, trivial⟩ ⟨y, trivial⟩ hxy
  refine ⟨z.val, fun w ⟨hwx, hwy⟩ ↦ ?_⟩
  have hw' : (⟨w, trivial⟩ : (Set.univ : Set E)) ∈
      ball (⟨x, trivial⟩ : (Set.univ : Set E)) (r + δ) ∩
        ball (⟨y, trivial⟩ : (Set.univ : Set E)) (r + δ) := ⟨hwx, hwy⟩
  exact hz hw'

/-- Every subsingleton pseudometric space is vacuously a bead space. -/
instance instIsBeadSpaceOfSubsingleton {X : Type*} [PseudoMetricSpace X] [Subsingleton X] :
    IsBeadSpace X :=
  ⟨fun r hr β hβ ↦ ⟨r / 2, half_pos hr, fun x y hxy ↦ by
    rw [Subsingleton.elim x y, dist_self] at hxy
    exact absurd (hβ.trans_le hxy) (lt_irrefl 0)⟩⟩

/-- The real line $\mathbb{R}$ with the Euclidean metric is a bead space. -/
theorem isBeadSpace_real : IsBeadSpace ℝ := by
  refine ⟨fun r _ β hβ ↦ ⟨β / 4, by positivity, fun x y hxy ↦ ?_⟩⟩
  refine ⟨(x + y) / 2, fun w ⟨hwx, hwy⟩ ↦ ?_⟩
  rw [mem_ball, Real.dist_eq] at hwx hwy ⊢
  rw [Real.dist_eq] at hxy
  rcases abs_lt.mp hwx with ⟨hwx1, hwx2⟩
  rcases abs_lt.mp hwy with ⟨hwy1, hwy2⟩
  rw [abs_lt]
  rcases le_total x y with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hxy
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
    constructor <;> linarith

/-- The Euclidean plane $\mathbb{R} \times \mathbb{R}$ equipped with the product $\ell^\infty$
metric is not a bead space. -/
theorem not_isBeadSpace_prod_real : ¬ IsBeadSpace (ℝ × ℝ) := by
  intro h
  obtain ⟨δ, hδ, hsub⟩ := h.exists_delta_ball_inter_subset 1 zero_lt_one 2 (by norm_num)
  let x : ℝ × ℝ := (-1, 0)
  let y : ℝ × ℝ := (1, 0)
  have hxy : (2 : ℝ) ≤ dist x y := by
    rw [Prod.dist_eq]
    norm_num [x, y, Real.dist_eq]
  obtain ⟨z, hz⟩ := hsub x y hxy
  let p₁ : ℝ × ℝ := (0, 1)
  let p₂ : ℝ × ℝ := (0, -1)
  have hp₁ : p₁ ∈ ball x (1 + δ) ∩ ball y (1 + δ) := by
    refine ⟨?_, ?_⟩ <;> rw [mem_ball, Prod.dist_eq]
    · norm_num [p₁, x, Real.dist_eq]; exact hδ
    · norm_num [p₁, y, Real.dist_eq]; exact hδ
  have hp₂ : p₂ ∈ ball x (1 + δ) ∩ ball y (1 + δ) := by
    refine ⟨?_, ?_⟩ <;> rw [mem_ball, Prod.dist_eq]
    · norm_num [p₂, x, Real.dist_eq]; exact hδ
    · norm_num [p₂, y, Real.dist_eq]; exact hδ
  have hp₁z : dist p₁ z < 1 - δ := mem_ball.mp (hz hp₁)
  have hp₂z : dist p₂ z < 1 - δ := mem_ball.mp (hz hp₂)
  have hp₁₂ : dist p₁ p₂ = 2 := by
    rw [Prod.dist_eq]
    norm_num [p₁, p₂, Real.dist_eq]
  linarith [dist_triangle_right p₁ p₂ z]

end BeadSpace

/-! ### Asymptotic Radii and Centers for Set Families and Sequences -/

section AsymptoticCenter

section PseudoMetricFamily

variable {X : Type*} [PseudoMetricSpace X]

/-- The asymptotic radius of a set family $\mathcal{A}$ centered at a point $x \in X$:
$r(\mathcal{A}, x) = \inf \{t > 0 : \exists A \in \mathcal{A},\, A \subseteq B(x, t)\}$. -/
noncomputable def familyRadiusAt (𝒜 : Set (Set X)) (x : X) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, A ⊆ ball x t}

/-- Definitional unfolding of `Metric.familyRadiusAt`. -/
lemma familyRadiusAt_def (𝒜 : Set (Set X)) (x : X) :
    familyRadiusAt 𝒜 x = sInf {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, A ⊆ ball x t} := rfl

/-- The asymptotic radius of a set family $\mathcal{A}$ in $X$:
$r(\mathcal{A}) = \inf \{t > 0 : \exists A \in \mathcal{A},\, \exists z \in X,\,
A \subseteq B(z, t)\}$. -/
noncomputable def familyRadius (𝒜 : Set (Set X)) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, ∃ z : X, A ⊆ ball z t}

/-- Definitional unfolding of `Metric.familyRadius`. -/
lemma familyRadius_def (𝒜 : Set (Set X)) :
    familyRadius 𝒜 = sInf {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, ∃ z : X, A ⊆ ball z t} := rfl

/-- The asymptotic center of a set family $\mathcal{A}$ in $X$:
$c(\mathcal{A}) = \{x \in X : r(\mathcal{A}) = r(\mathcal{A}, x)\}$. -/
def familyCenter (𝒜 : Set (Set X)) : Set X :=
  {x : X | familyRadius 𝒜 = familyRadiusAt 𝒜 x}

/-- Definitional unfolding of `Metric.familyCenter`. -/
lemma familyCenter_def (𝒜 : Set (Set X)) :
    familyCenter 𝒜 = {x : X | familyRadius 𝒜 = familyRadiusAt 𝒜 x} := rfl

/-- Membership characterization for `Metric.familyCenter`. -/
@[simp, grind =]
lemma mem_familyCenter_iff {𝒜 : Set (Set X)} {x : X} :
    x ∈ familyCenter 𝒜 ↔ familyRadius 𝒜 = familyRadiusAt 𝒜 x := Iff.rfl

private lemma bddBelow_familyRadiusAt_set (𝒜 : Set (Set X)) (x : X) :
    BddBelow {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, A ⊆ ball x t} :=
  ⟨0, fun _ ht ↦ ht.1.le⟩

private lemma bddBelow_familyRadius_set (𝒜 : Set (Set X)) :
    BddBelow {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, ∃ z : X, A ⊆ ball z t} :=
  ⟨0, fun _ ht ↦ ht.1.le⟩

private lemma nonempty_familyRadiusAt_set {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Nonempty)
    (hbdd : ∀ A ∈ 𝒜, Bornology.IsBounded A) (x : X) :
    {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, A ⊆ ball x t}.Nonempty := by
  obtain ⟨A, hA⟩ := h𝒜
  obtain ⟨r, hr⟩ := (hbdd A hA).subset_ball x
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1), A, hA, ?_⟩
  exact hr.trans (ball_subset_ball (le_max_left r 1))

private lemma nonempty_familyRadius_set {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Nonempty)
    (hmem : ∀ A ∈ 𝒜, A.Nonempty ∧ Bornology.IsBounded A) :
    {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, ∃ z : X, A ⊆ ball z t}.Nonempty := by
  obtain ⟨A, hA⟩ := id h𝒜
  obtain ⟨z, _⟩ := (hmem A hA).1
  obtain ⟨t, ht, A', hA', hsub⟩ :=
    nonempty_familyRadiusAt_set h𝒜 (fun B hB ↦ (hmem B hB).2) z
  exact ⟨t, ht, A', hA', z, hsub⟩

/-- For every set family $\mathcal{A}$ and point $x$, $0 \le r(\mathcal{A}, x)$. -/
theorem familyRadiusAt_nonneg (𝒜 : Set (Set X)) (x : X) : 0 ≤ familyRadiusAt 𝒜 x :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

/-- For every set family $\mathcal{A}$, $0 \le r(\mathcal{A})$. -/
theorem familyRadius_nonneg (𝒜 : Set (Set X)) : 0 ≤ familyRadius 𝒜 :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

/-- For a nonempty family $\mathcal{A}$ of bounded sets, the global asymptotic radius is bounded
above by the asymptotic radius at any point $x$: $r(\mathcal{A}) \le r(\mathcal{A}, x)$. -/
theorem familyRadius_le_familyRadiusAt {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Nonempty)
    (hbdd : ∀ A ∈ 𝒜, Bornology.IsBounded A) (x : X) :
    familyRadius 𝒜 ≤ familyRadiusAt 𝒜 x :=
  csInf_le_csInf (bddBelow_familyRadius_set 𝒜) (nonempty_familyRadiusAt_set h𝒜 hbdd x)
    fun _ ⟨ht, A, hA, hsub⟩ ↦ ⟨ht, A, hA, x, hsub⟩

/-- A point $x$ lies in the asymptotic center $c(\mathcal{A})$ if and only if $r(\mathcal{A}, x) \le
r(\mathcal{A}, y)$ for every $y \in X$. -/
theorem mem_familyCenter_iff_forall_le {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Nonempty)
    (hbdd : ∀ A ∈ 𝒜, Bornology.IsBounded A) {x : X} :
    x ∈ familyCenter 𝒜 ↔ ∀ y : X, familyRadiusAt 𝒜 x ≤ familyRadiusAt 𝒜 y := by
  constructor
  · intro hx y
    rw [← mem_familyCenter_iff.mp hx]
    exact familyRadius_le_familyRadiusAt h𝒜 hbdd y
  · intro hmin
    refine mem_familyCenter_iff.mpr (le_antisymm (familyRadius_le_familyRadiusAt h𝒜 hbdd x) ?_)
    have hne : {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, ∃ z : X, A ⊆ ball z t}.Nonempty := by
      obtain ⟨t, ht, A, hA, hsub⟩ := nonempty_familyRadiusAt_set h𝒜 hbdd x
      exact ⟨t, ht, A, hA, x, hsub⟩
    refine le_csInf hne fun t ⟨ht, A, hA, z, hsub⟩ ↦ ?_
    have hz : familyRadiusAt 𝒜 z ≤ t :=
      csInf_le (bddBelow_familyRadiusAt_set 𝒜 z) ⟨ht, A, hA, hsub⟩
    exact (hmin z).trans hz

private lemma familyRadiusAt_le_add_dist (𝒜 : Set (Set X)) (x y : X) :
    familyRadiusAt 𝒜 x ≤ familyRadiusAt 𝒜 y + dist x y := by
  let Sy : Set ℝ := {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, A ⊆ ball y t}
  let Sx : Set ℝ := {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, A ⊆ ball x t}
  have hshift : ∀ t ∈ Sy, t + dist x y ∈ Sx := by
    rintro t ⟨ht, A, hA, hsub⟩
    refine ⟨add_pos_of_pos_of_nonneg ht dist_nonneg, A, hA, fun a ha ↦ ?_⟩
    rw [mem_ball]
    have hya : dist a y < t := mem_ball.mp (hsub ha)
    calc dist a x ≤ dist a y + dist y x := dist_triangle a y x
      _ < t + dist x y := by rw [dist_comm y x]; linarith
  by_cases hne : Sy.Nonempty
  · have hle : familyRadiusAt 𝒜 x - dist x y ≤ familyRadiusAt 𝒜 y := by
      refine le_csInf hne fun t ht ↦ ?_
      have hmem : familyRadiusAt 𝒜 x ≤ t + dist x y :=
        csInf_le (bddBelow_familyRadiusAt_set 𝒜 x) (hshift t ht)
      linarith
    linarith
  · have hxe : ¬ Sx.Nonempty := by
      rintro ⟨t, ht, A, hA, hsub⟩
      refine hne ⟨t + dist x y, add_pos_of_pos_of_nonneg ht dist_nonneg, A, hA, fun a ha ↦ ?_⟩
      rw [mem_ball]
      have hxa : dist a x < t := mem_ball.mp (hsub ha)
      calc dist a y ≤ dist a x + dist x y := dist_triangle a x y
        _ < t + dist x y := by linarith
    have hx0 : familyRadiusAt 𝒜 x = 0 := by
      have hempty : {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, A ⊆ ball x t} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hxe
      rw [familyRadiusAt_def, hempty, Real.sInf_empty]
    have hy0 : familyRadiusAt 𝒜 y = 0 := by
      have hempty : {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, A ⊆ ball y t} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      rw [familyRadiusAt_def, hempty, Real.sInf_empty]
    rw [hx0, hy0, zero_add]
    exact dist_nonneg

/-- The asymptotic radius functional $x \mapsto r(\mathcal{A}, x)$ is $1$-Lipschitz. -/
theorem lipschitzWith_familyRadiusAt (𝒜 : Set (Set X)) : LipschitzWith 1 (familyRadiusAt 𝒜) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  constructor
  · have h := familyRadiusAt_le_add_dist 𝒜 y x
    rw [dist_comm] at h
    linarith
  · linarith [familyRadiusAt_le_add_dist 𝒜 x y]

/-- The asymptotic radius functional $x \mapsto r(\mathcal{A}, x)$ is continuous. -/
theorem continuous_familyRadiusAt (𝒜 : Set (Set X)) : Continuous (familyRadiusAt 𝒜) :=
  (lipschitzWith_familyRadiusAt 𝒜).continuous

end PseudoMetricFamily

section SequenceAsymptotic

section TailFamilyPure

variable {X : Type*}

/-- The tail set family $\{u([n, \infty)) : n \in \mathbb{N}\}$ associated to a sequence
$u : \mathbb{N} \to X$. -/
def tailFamily (u : ℕ → X) : Set (Set X) :=
  Set.range fun n : ℕ ↦ u '' Set.Ici n

/-- Definitional unfolding of `Metric.tailFamily`. -/
lemma tailFamily_def (u : ℕ → X) :
    tailFamily u = Set.range fun n : ℕ ↦ u '' Set.Ici n := rfl

/-- Membership characterization for `Metric.tailFamily`. -/
@[simp, grind =]
lemma mem_tailFamily_iff {u : ℕ → X} {A : Set X} :
    A ∈ tailFamily u ↔ ∃ n : ℕ, u '' Set.Ici n = A := Iff.rfl

/-- The tail family of any sequence is nonempty. -/
theorem tailFamily_nonempty (u : ℕ → X) : (tailFamily u).Nonempty :=
  ⟨u '' Set.Ici 0, 0, rfl⟩

/-- Every member of the tail family of a sequence is nonempty. -/
theorem nonempty_of_mem_tailFamily {u : ℕ → X} {A : Set X} (hA : A ∈ tailFamily u) :
    A.Nonempty := by
  obtain ⟨n, rfl⟩ := mem_tailFamily_iff.mp hA
  exact ⟨u n, mem_image_of_mem u (mem_Ici.mpr le_rfl)⟩

/-- The tail family of any sequence is downward-directed by reverse inclusion `⊇`. -/
theorem directedOn_tailFamily (u : ℕ → X) : DirectedOn (· ⊇ ·) (tailFamily u) := by
  rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
  refine ⟨u '' Set.Ici (max n₁ n₂), ⟨max n₁ n₂, rfl⟩, ?_, ?_⟩
  · exact image_mono (Ici_subset_Ici.mpr (le_max_left n₁ n₂))
  · exact image_mono (Ici_subset_Ici.mpr (le_max_right n₁ n₂))

end TailFamilyPure

variable {X : Type*} [PseudoMetricSpace X]

/-- The asymptotic radius of a sequence $u : \mathbb{N} \to X$ centered at $x \in X$. -/
noncomputable def seqRadiusAt (u : ℕ → X) (x : X) : ℝ :=
  familyRadiusAt (tailFamily u) x

/-- Definitional unfolding of `Metric.seqRadiusAt`. -/
lemma seqRadiusAt_def (u : ℕ → X) (x : X) :
    seqRadiusAt u x = familyRadiusAt (tailFamily u) x := rfl

/-- The asymptotic radius of a sequence $u : \mathbb{N} \to X$. -/
noncomputable def seqRadius (u : ℕ → X) : ℝ :=
  familyRadius (tailFamily u)

/-- Definitional unfolding of `Metric.seqRadius`. -/
lemma seqRadius_def (u : ℕ → X) :
    seqRadius u = familyRadius (tailFamily u) := rfl

/-- The asymptotic center of a sequence $u : \mathbb{N} \to X$. -/
def seqCenter (u : ℕ → X) : Set X :=
  familyCenter (tailFamily u)

/-- Definitional unfolding of `Metric.seqCenter`. -/
lemma seqCenter_def (u : ℕ → X) :
    seqCenter u = familyCenter (tailFamily u) := rfl

/-- Membership characterization for `Metric.seqCenter`. -/
@[simp, grind =]
lemma mem_seqCenter_iff {u : ℕ → X} {x : X} :
    x ∈ seqCenter u ↔ seqRadius u = seqRadiusAt u x := Iff.rfl

/-- Every member of the tail family of a bounded sequence is bounded. -/
theorem isBounded_of_mem_tailFamily {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u))
    {A : Set X} (hA : A ∈ tailFamily u) : Bornology.IsBounded A := by
  obtain ⟨n, rfl⟩ := mem_tailFamily_iff.mp hA
  exact hu.subset (image_subset_range _ _)

/-- For any sequence $u$ and point $x$, $0 \le r(u, x)$. -/
theorem seqRadiusAt_nonneg (u : ℕ → X) (x : X) : 0 ≤ seqRadiusAt u x :=
  familyRadiusAt_nonneg (tailFamily u) x

/-- For any sequence $u$, $0 \le r(u)$. -/
theorem seqRadius_nonneg (u : ℕ → X) : 0 ≤ seqRadius u :=
  familyRadius_nonneg (tailFamily u)

/-- For a bounded sequence $u$ and any point $x$, $r(u) \le r(u, x)$. -/
theorem seqRadius_le_seqRadiusAt {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) (x : X) :
    seqRadius u ≤ seqRadiusAt u x :=
  familyRadius_le_familyRadiusAt (tailFamily_nonempty u)
    (fun _ hA ↦ isBounded_of_mem_tailFamily hu hA) x

/-- A point $x$ lies in the asymptotic center $c(u)$ of a bounded sequence $u$ if and only if
$r(u, x) \le r(u, y)$ for every $y \in X$. -/
theorem mem_seqCenter_iff_forall_le {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) {x : X} :
    x ∈ seqCenter u ↔ ∀ y : X, seqRadiusAt u x ≤ seqRadiusAt u y :=
  mem_familyCenter_iff_forall_le (tailFamily_nonempty u)
    (fun _ hA ↦ isBounded_of_mem_tailFamily hu hA)

/-- The asymptotic radius functional $x \mapsto r(u, x)$ is $1$-Lipschitz. -/
theorem lipschitzWith_seqRadiusAt (u : ℕ → X) : LipschitzWith 1 (seqRadiusAt u) :=
  lipschitzWith_familyRadiusAt (tailFamily u)

/-- The asymptotic radius functional $x \mapsto r(u, x)$ is continuous. -/
theorem continuous_seqRadiusAt (u : ℕ → X) : Continuous (seqRadiusAt u) :=
  continuous_familyRadiusAt (tailFamily u)

private lemma isBoundedUnder_le_dist_of_isBounded {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) (x : X) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist x (u n)) := by
  obtain ⟨R, hR⟩ := hu.subset_ball x
  exact isBoundedUnder_of ⟨R, fun n ↦ (mem_ball'.mp (hR ⟨n, rfl⟩)).le⟩

private lemma isCoboundedUnder_le_dist (u : ℕ → X) (x : X) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ dist x (u n)) :=
  (isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
    (Eventually.of_forall fun _ ↦ dist_nonneg)).isCoboundedUnder_le

/-- For a bounded sequence $u : \mathbb{N} \to X$, the asymptotic radius at $x$ equals
$\limsup_{n \to \infty} d(x, u_n)$. -/
theorem seqRadiusAt_eq_limsup {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) (x : X) :
    seqRadiusAt u x = Filter.limsup (fun n ↦ dist x (u n)) atTop := by
  let S₁ : Set ℝ := {t : ℝ | 0 < t ∧ ∃ A ∈ tailFamily u, A ⊆ ball x t}
  let S₂ : Set ℝ := {a : ℝ | ∀ᶠ n in atTop, dist x (u n) ≤ a}
  have hS₁_ne : S₁.Nonempty :=
    nonempty_familyRadiusAt_set (tailFamily_nonempty u)
      (fun _ hA ↦ isBounded_of_mem_tailFamily hu hA) x
  have hS₂_ne : S₂.Nonempty := isBoundedUnder_le_dist_of_isBounded hu x
  have hS₁_bdd : BddBelow S₁ := bddBelow_familyRadiusAt_set (tailFamily u) x
  have hS₂_bdd : BddBelow S₂ := isCoboundedUnder_le_dist u x
  have hlim_eq : Filter.limsup (fun n ↦ dist x (u n)) atTop = sInf S₂ := Filter.limsup_eq
  rw [hlim_eq]
  have hle₁ : sInf S₂ ≤ seqRadiusAt u x := by
    refine csInf_le_csInf hS₂_bdd hS₁_ne fun t ⟨_, A, hA, hsub⟩ ↦ ?_
    obtain ⟨N, rfl⟩ := mem_tailFamily_iff.mp hA
    change ∀ᶠ n in atTop, dist x (u n) ≤ t
    rw [eventually_atTop]
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_comm]
    exact (mem_ball.mp (hsub ⟨k, hk, rfl⟩)).le
  have hle₂ : seqRadiusAt u x ≤ sInf S₂ := by
    refine le_csInf hS₂_ne fun a ha ↦ ?_
    change ∀ᶠ n in atTop, dist x (u n) ≤ a at ha
    rw [eventually_atTop] at ha
    obtain ⟨N, hN⟩ := ha
    have ha_nonneg : 0 ≤ a := dist_nonneg.trans (hN N le_rfl)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem : a + ε ∈ S₁ := by
      refine ⟨add_pos_of_nonneg_of_pos ha_nonneg hε, u '' Set.Ici N, ⟨N, rfl⟩, ?_⟩
      rintro _ ⟨k, hk, rfl⟩
      rw [mem_ball, dist_comm]
      exact (hN k hk).trans_lt (lt_add_of_pos_right a hε)
    exact csInf_le hS₁_bdd hmem
  exact le_antisymm hle₂ hle₁

/-- Subsequence monotonicity of centered asymptotic radii: for any bounded sequence $u$ and
strictly increasing $\varphi : \mathbb{N} \to \mathbb{N}$, $r(u \circ \varphi, x) \le r(u, x)$. -/
theorem seqRadiusAt_comp_le {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (x : X) :
    seqRadiusAt (u ∘ φ) x ≤ seqRadiusAt u x := by
  refine csInf_le_csInf (bddBelow_familyRadiusAt_set (tailFamily (u ∘ φ)) x)
    (nonempty_familyRadiusAt_set (tailFamily_nonempty u)
      (fun _ hA ↦ isBounded_of_mem_tailFamily hu hA) x) ?_
  rintro t ⟨ht, _, ⟨n, rfl⟩, hsub⟩
  refine ⟨ht, (u ∘ φ) '' Set.Ici n, ⟨n, rfl⟩, fun y hy ↦ hsub ?_⟩
  rcases hy with ⟨k, hk, rfl⟩
  exact ⟨φ k, le_trans hk (hφ.id_le k), rfl⟩

/-- Subsequence monotonicity of the asymptotic radius: for any bounded sequence $u$ and strictly
increasing $\varphi : \mathbb{N} \to \mathbb{N}$, $r(u \circ \varphi) \le r(u)$. -/
theorem seqRadius_comp_le {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    seqRadius (u ∘ φ) ≤ seqRadius u := by
  refine csInf_le_csInf (bddBelow_familyRadius_set (tailFamily (u ∘ φ)))
    (nonempty_familyRadius_set (tailFamily_nonempty u)
      fun _ hA ↦ ⟨nonempty_of_mem_tailFamily hA, isBounded_of_mem_tailFamily hu hA⟩) ?_
  rintro t ⟨ht, _, ⟨n, rfl⟩, z, hsub⟩
  refine ⟨ht, (u ∘ φ) '' Set.Ici n, ⟨n, rfl⟩, z, fun y hy ↦ hsub ?_⟩
  rcases hy with ⟨k, hk, rfl⟩
  exact ⟨φ k, le_trans hk (hφ.id_le k), rfl⟩

private lemma tailFamily_shift_ball_iff (u : ℕ → X) (m : ℕ) (z : X) (t : ℝ) :
    (∃ A ∈ tailFamily (fun k ↦ u (k + m)), A ⊆ ball z t) ↔
      (∃ A ∈ tailFamily u, A ⊆ ball z t) := by
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, hsub⟩
    refine ⟨u '' Set.Ici (n + m), ⟨n + m, rfl⟩, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    have hjm : j - m + m = j := Nat.sub_add_cancel (le_trans (Nat.le_add_left m n) hj)
    have hge : n ≤ j - m := Nat.le_sub_of_add_le hj
    rw [← hjm]
    exact hsub ⟨j - m, hge, rfl⟩
  · rintro ⟨_, ⟨n, rfl⟩, hsub⟩
    refine ⟨(fun k ↦ u (k + m)) '' Set.Ici n, ⟨n, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact hsub ⟨k + m, le_trans hk (Nat.le_add_right k m), rfl⟩

/-- Shift invariance of centered sequence asymptotic radii:
$r((u_{k+m})_{k \ge 0}, x) = r(u, x)$. -/
theorem seqRadiusAt_shift (u : ℕ → X) (m : ℕ) (x : X) :
    seqRadiusAt (fun k ↦ u (k + m)) x = seqRadiusAt u x := by
  simp only [seqRadiusAt_def, familyRadiusAt_def, tailFamily_shift_ball_iff]

/-- Shift invariance of sequence asymptotic radii: $r((u_{k+m})_{k \ge 0}) = r(u)$. -/
theorem seqRadius_shift (u : ℕ → X) (m : ℕ) :
    seqRadius (fun k ↦ u (k + m)) = seqRadius u := by
  simp only [seqRadius_def, familyRadius_def]
  congr 1
  ext t
  exact and_congr_right fun _ ↦
    ⟨fun ⟨A, hA, z, hsub⟩ ↦ let ⟨B, hB, hBsub⟩ :=
        (tailFamily_shift_ball_iff u m z t).mp ⟨A, hA, hsub⟩
      ⟨B, hB, z, hBsub⟩,
     fun ⟨A, hA, z, hsub⟩ ↦ let ⟨B, hB, hBsub⟩ :=
        (tailFamily_shift_ball_iff u m z t).mpr ⟨A, hA, hsub⟩
      ⟨B, hB, z, hBsub⟩⟩

/-- Shift invariance of sequence asymptotic centers: $c((u_{k+m})_{k \ge 0}) = c(u)$. -/
theorem seqCenter_shift (u : ℕ → X) (m : ℕ) :
    seqCenter (fun k ↦ u (k + m)) = seqCenter u := by
  ext x
  simp only [mem_seqCenter_iff, seqRadius_shift, seqRadiusAt_shift]

end SequenceAsymptotic

end AsymptoticCenter

/-! ### Pasicki's Bead-Space Center Theorem -/

section BeadSpaceCenter

/-- **Diameter estimate for near-centers in a bead space** (Pasicki): if $\mathcal{A}$ is a
nonempty family of nonempty bounded sets directed by `⊇` in a bead space, then for every
$\beta > 0$ there exists $\eta > 0$ such that any two points with $r(\mathcal{A}, x) <
r(\mathcal{A}) + \eta$ and $r(\mathcal{A}, y) < r(\mathcal{A}) + \eta$ satisfy $d(x, y) < \beta$. -/
theorem exists_pos_forall_dist_lt_of_familyRadiusAt_lt {X : Type*} [PseudoMetricSpace X]
    [IsBeadSpace X] {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Nonempty)
    (hmem : ∀ A ∈ 𝒜, A.Nonempty ∧ Bornology.IsBounded A) (hdir : DirectedOn (· ⊇ ·) 𝒜)
    {β : ℝ} (hβ : 0 < β) :
    ∃ η > 0, ∀ x y : X,
      familyRadiusAt 𝒜 x < familyRadius 𝒜 + η →
      familyRadiusAt 𝒜 y < familyRadius 𝒜 + η →
      dist x y < β := by
  have hbdd : ∀ A ∈ 𝒜, Bornology.IsBounded A := fun A hA ↦ (hmem A hA).2
  rcases eq_or_lt_of_le (familyRadius_nonneg 𝒜) with hr0 | hr_pos
  · refine ⟨β / 2, half_pos hβ, fun x y hx hy ↦ ?_⟩
    rw [← hr0, zero_add] at hx hy
    obtain ⟨t₁, ⟨_, A₁, hA₁, hsub₁⟩, ht₁_lt⟩ :=
      (csInf_lt_iff (bddBelow_familyRadiusAt_set 𝒜 x)
        (nonempty_familyRadiusAt_set h𝒜 hbdd x)).mp hx
    obtain ⟨t₂, ⟨_, A₂, hA₂, hsub₂⟩, ht₂_lt⟩ :=
      (csInf_lt_iff (bddBelow_familyRadiusAt_set 𝒜 y)
        (nonempty_familyRadiusAt_set h𝒜 hbdd y)).mp hy
    obtain ⟨A₃, hA₃, hA₃₁, hA₃₂⟩ := hdir A₁ hA₁ A₂ hA₂
    obtain ⟨a, ha⟩ := (hmem A₃ hA₃).1
    have hxa : dist x a < t₁ := by rw [dist_comm]; exact mem_ball.mp (hsub₁ (hA₃₁ ha))
    have hya : dist a y < t₂ := mem_ball.mp (hsub₂ (hA₃₂ ha))
    exact (dist_triangle x a y).trans_lt (by linarith)
  · obtain ⟨δ, hδ, hbead⟩ := IsBeadSpace.exists_ball_inter_subset (X := X) hr_pos hβ
    refine ⟨δ, hδ, fun x y hx hy ↦ ?_⟩
    obtain ⟨t₁, ⟨_, A₁, hA₁, hsub₁⟩, ht₁_lt⟩ :=
      (csInf_lt_iff (bddBelow_familyRadiusAt_set 𝒜 x)
        (nonempty_familyRadiusAt_set h𝒜 hbdd x)).mp hx
    obtain ⟨t₂, ⟨_, A₂, hA₂, hsub₂⟩, ht₂_lt⟩ :=
      (csInf_lt_iff (bddBelow_familyRadiusAt_set 𝒜 y)
        (nonempty_familyRadiusAt_set h𝒜 hbdd y)).mp hy
    obtain ⟨A₃, hA₃, hA₃₁, hA₃₂⟩ := hdir A₁ hA₁ A₂ hA₂
    have hA₃_sub : A₃ ⊆ ball x (familyRadius 𝒜 + δ) ∩ ball y (familyRadius 𝒜 + δ) :=
      subset_inter (hA₃₁.trans (hsub₁.trans (ball_subset_ball ht₁_lt.le)))
        (hA₃₂.trans (hsub₂.trans (ball_subset_ball ht₂_lt.le)))
    by_contra! hdist
    obtain ⟨z, hz⟩ := hbead x y hdist
    have hA₃_z : A₃ ⊆ ball z (familyRadius 𝒜 - δ) := hA₃_sub.trans hz
    obtain ⟨a, ha⟩ := (hmem A₃ hA₃).1
    have hpos_sub : 0 < familyRadius 𝒜 - δ :=
      lt_of_le_of_lt dist_nonneg (mem_ball.mp (hA₃_z ha))
    have hmem_rad :
        familyRadius 𝒜 - δ ∈ {t : ℝ | 0 < t ∧ ∃ A ∈ 𝒜, ∃ w : X, A ⊆ ball w t} :=
      ⟨hpos_sub, A₃, hA₃, z, hA₃_z⟩
    have hle : familyRadius 𝒜 ≤ familyRadius 𝒜 - δ :=
      csInf_le (bddBelow_familyRadius_set 𝒜) hmem_rad
    linarith

/-- Uniqueness of asymptotic centers in a bead space: for any nonempty family $\mathcal{A}$ of
nonempty bounded sets directed by `⊇` in a metric bead space, $c(\mathcal{A})$ has at most one
element. -/
theorem subsingleton_familyCenter {X : Type*} [MetricSpace X] [IsBeadSpace X]
    {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Nonempty)
    (hmem : ∀ A ∈ 𝒜, A.Nonempty ∧ Bornology.IsBounded A) (hdir : DirectedOn (· ⊇ ·) 𝒜) :
    (familyCenter 𝒜).Subsingleton := by
  intro x hx y hy
  by_contra hne
  obtain ⟨η, hη, hdiam⟩ := exists_pos_forall_dist_lt_of_familyRadiusAt_lt h𝒜 hmem hdir
    (dist_pos.mpr hne)
  have hx' : familyRadiusAt 𝒜 x < familyRadius 𝒜 + η := by
    rw [← mem_familyCenter_iff.mp hx]; exact lt_add_of_pos_right _ hη
  have hy' : familyRadiusAt 𝒜 y < familyRadius 𝒜 + η := by
    rw [← mem_familyCenter_iff.mp hy]; exact lt_add_of_pos_right _ hη
  exact lt_irrefl _ (hdiam x y hx' hy')

/-- **Pasicki's Bead-Space Center Theorem**: in a complete metric bead space, every nonempty
family $\mathcal{A}$ of nonempty bounded sets directed by `⊇` admits a unique asymptotic center. -/
theorem existsUnique_mem_familyCenter {X : Type*} [MetricSpace X] [CompleteSpace X] [IsBeadSpace X]
    {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Nonempty)
    (hmem : ∀ A ∈ 𝒜, A.Nonempty ∧ Bornology.IsBounded A) (hdir : DirectedOn (· ⊇ ·) 𝒜) :
    ∃! x : X, x ∈ familyCenter 𝒜 := by
  have hbdd : ∀ A ∈ 𝒜, Bornology.IsBounded A := fun A hA ↦ (hmem A hA).2
  have hex : ∀ n : ℕ, ∃ x : X, familyRadiusAt 𝒜 x < familyRadius 𝒜 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : familyRadius 𝒜 < familyRadius 𝒜 + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨t, ⟨ht_pos, A, hA, z, hsub⟩, ht_lt⟩ :=
      (csInf_lt_iff (bddBelow_familyRadius_set 𝒜) (nonempty_familyRadius_set h𝒜 hmem)).mp hlt
    have hz : familyRadiusAt 𝒜 z ≤ t :=
      csInf_le (bddBelow_familyRadiusAt_set 𝒜 z) ⟨ht_pos, A, hA, hsub⟩
    exact ⟨z, hz.trans_lt ht_lt⟩
  choose x hx using hex
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨η, hη, hdiam⟩ := exists_pos_forall_dist_lt_of_familyRadiusAt_lt h𝒜 hmem hdir hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun m hm n hn ↦ hdiam (x m) (x n) ?_ ?_⟩
    · have hm_le : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      exact (hx m).trans (by linarith)
    · have hn_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact (hx n).trans (by linarith)
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htend_rad : Tendsto (fun n ↦ familyRadiusAt 𝒜 (x n)) atTop (𝓝 (familyRadiusAt 𝒜 xStar)) :=
    (continuous_familyRadiusAt 𝒜).continuousAt.tendsto.comp hxStar
  have htend_rhs : Tendsto (fun n : ℕ ↦ familyRadius 𝒜 + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 (familyRadius 𝒜)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend_r : Tendsto (fun n ↦ familyRadiusAt 𝒜 (x n)) atTop (𝓝 (familyRadius 𝒜)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun n ↦ familyRadius_le_familyRadiusAt h𝒜 hbdd (x n)) (fun n ↦ (hx n).le)
  have heq : familyRadius 𝒜 = familyRadiusAt 𝒜 xStar :=
    tendsto_nhds_unique htend_r htend_rad
  exact ⟨xStar, mem_familyCenter_iff.mpr heq,
    fun y hy ↦ subsingleton_familyCenter h𝒜 hmem hdir hy (mem_familyCenter_iff.mpr heq)⟩

/-- In a complete metric bead space, the asymptotic center of a nonempty family $\mathcal{A}$ of
nonempty bounded sets directed by `⊇` is a singleton `{x}`. -/
theorem exists_familyCenter_eq_singleton {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsBeadSpace X] {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Nonempty)
    (hmem : ∀ A ∈ 𝒜, A.Nonempty ∧ Bornology.IsBounded A) (hdir : DirectedOn (· ⊇ ·) 𝒜) :
    ∃ x : X, familyCenter 𝒜 = {x} := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_mem_familyCenter h𝒜 hmem hdir
  exact ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, huniq⟩⟩

/-- Diameter estimate for near-centers of a bounded sequence in a bead space. -/
theorem exists_pos_forall_dist_lt_of_seqRadiusAt_lt {X : Type*} [PseudoMetricSpace X]
    [IsBeadSpace X] {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) {β : ℝ} (hβ : 0 < β) :
    ∃ η > 0, ∀ x y : X,
      seqRadiusAt u x < seqRadius u + η →
      seqRadiusAt u y < seqRadius u + η →
      dist x y < β :=
  exists_pos_forall_dist_lt_of_familyRadiusAt_lt (tailFamily_nonempty u)
    (fun _ hA ↦ ⟨nonempty_of_mem_tailFamily hA, isBounded_of_mem_tailFamily hu hA⟩)
    (directedOn_tailFamily u) hβ

/-- The asymptotic center of a bounded sequence in a metric bead space has at most one point. -/
theorem subsingleton_seqCenter {X : Type*} [MetricSpace X] [IsBeadSpace X] {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) : (seqCenter u).Subsingleton :=
  subsingleton_familyCenter (tailFamily_nonempty u)
    (fun _ hA ↦ ⟨nonempty_of_mem_tailFamily hA, isBounded_of_mem_tailFamily hu hA⟩)
    (directedOn_tailFamily u)

/-- Every bounded sequence in a complete metric bead space admits a unique asymptotic center. -/
theorem existsUnique_mem_seqCenter {X : Type*} [MetricSpace X] [CompleteSpace X] [IsBeadSpace X]
    {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) : ∃! x : X, x ∈ seqCenter u :=
  existsUnique_mem_familyCenter (tailFamily_nonempty u)
    (fun _ hA ↦ ⟨nonempty_of_mem_tailFamily hA, isBounded_of_mem_tailFamily hu hA⟩)
    (directedOn_tailFamily u)

/-- Every bounded sequence in a complete metric bead space has singleton asymptotic center `{x}`. -/
theorem exists_seqCenter_eq_singleton {X : Type*} [MetricSpace X] [CompleteSpace X] [IsBeadSpace X]
    {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) : ∃ x : X, seqCenter u = {x} :=
  exists_familyCenter_eq_singleton (tailFamily_nonempty u)
    (fun _ hA ↦ ⟨nonempty_of_mem_tailFamily hA, isBounded_of_mem_tailFamily hu hA⟩)
    (directedOn_tailFamily u)

end BeadSpaceCenter

/-! ### Goebel Regular Sequences and Almost-Convergent Sequences -/

section RegularSequences

section RegularDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A bounded sequence $u : \mathbb{N} \to X$ is *regular* (Goebel) if every subsequence
$u \circ \varphi$ has the same asymptotic radius $r(u \circ \varphi) = r(u)$. -/
def IsRegularSeq (u : ℕ → X) : Prop :=
  Bornology.IsBounded (Set.range u) ∧ ∀ φ : ℕ → ℕ, StrictMono φ → seqRadius (u ∘ φ) = seqRadius u

/-- Definitional unfolding of `Metric.IsRegularSeq`. -/
lemma isRegularSeq_def (u : ℕ → X) :
    IsRegularSeq u =
      (Bornology.IsBounded (Set.range u) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → seqRadius (u ∘ φ) = seqRadius u) := rfl

/-- Characterization of `Metric.IsRegularSeq`. -/
@[grind =]
lemma isRegularSeq_iff {u : ℕ → X} :
    IsRegularSeq u ↔
      Bornology.IsBounded (Set.range u) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → seqRadius (u ∘ φ) = seqRadius u := Iff.rfl

/-- A regular sequence is bounded. -/
lemma IsRegularSeq.isBounded {u : ℕ → X} (hu : IsRegularSeq u) :
    Bornology.IsBounded (Set.range u) := hu.1

/-- Every subsequence of a regular sequence has the same asymptotic radius. -/
lemma IsRegularSeq.seqRadius_comp {u : ℕ → X} (hu : IsRegularSeq u) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : seqRadius (u ∘ φ) = seqRadius u := hu.2 φ hφ

/-- Every subsequence of a regular sequence is again regular. -/
theorem IsRegularSeq.subseq {u : ℕ → X} (hu : IsRegularSeq u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsRegularSeq (u ∘ φ) := by
  refine ⟨hu.isBounded.subset (range_comp_subset_range φ u), fun ψ hψ ↦ ?_⟩
  change seqRadius (u ∘ (φ ∘ ψ)) = seqRadius (u ∘ φ)
  rw [hu.seqRadius_comp (hφ.comp hψ), hu.seqRadius_comp hφ]

/-- A regular sequence $u : \mathbb{N} \to X$ is *almost convergent* if every subsequence
$u \circ \varphi$ has the same asymptotic center $c(u \circ \varphi) = c(u)$. -/
def IsAlmostConvergentSeq (u : ℕ → X) : Prop :=
  IsRegularSeq u ∧ ∀ φ : ℕ → ℕ, StrictMono φ → seqCenter (u ∘ φ) = seqCenter u

/-- Definitional unfolding of `Metric.IsAlmostConvergentSeq`. -/
lemma isAlmostConvergentSeq_def (u : ℕ → X) :
    IsAlmostConvergentSeq u =
      (IsRegularSeq u ∧ ∀ φ : ℕ → ℕ, StrictMono φ → seqCenter (u ∘ φ) = seqCenter u) := rfl

/-- Characterization of `Metric.IsAlmostConvergentSeq`. -/
@[grind =]
lemma isAlmostConvergentSeq_iff {u : ℕ → X} :
    IsAlmostConvergentSeq u ↔
      IsRegularSeq u ∧ ∀ φ : ℕ → ℕ, StrictMono φ → seqCenter (u ∘ φ) = seqCenter u := Iff.rfl

/-- Every almost-convergent sequence is regular. -/
lemma IsAlmostConvergentSeq.isRegularSeq {u : ℕ → X} (hu : IsAlmostConvergentSeq u) :
    IsRegularSeq u := hu.1

/-- Every subsequence of an almost-convergent sequence has the same asymptotic center. -/
lemma IsAlmostConvergentSeq.seqCenter_comp {u : ℕ → X} (hu : IsAlmostConvergentSeq u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : seqCenter (u ∘ φ) = seqCenter u := hu.2 φ hφ

/-- Every subsequence of an almost-convergent sequence is almost convergent. -/
theorem IsAlmostConvergentSeq.subseq {u : ℕ → X} (hu : IsAlmostConvergentSeq u) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsAlmostConvergentSeq (u ∘ φ) := by
  refine ⟨hu.isRegularSeq.subseq hφ, fun ψ hψ ↦ ?_⟩
  change seqCenter (u ∘ (φ ∘ ψ)) = seqCenter (u ∘ φ)
  rw [hu.seqCenter_comp (hφ.comp hψ), hu.seqCenter_comp hφ]

end RegularDefs

section GoebelLemma

variable {X : Type*} [PseudoMetricSpace X]

private noncomputable def subseqInfRadius (v : ℕ → X) : ℝ :=
  sInf {t : ℝ | ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ seqRadius (v ∘ ψ) = t}

private lemma bddBelow_subseqInfRadius_set (v : ℕ → X) :
    BddBelow {t : ℝ | ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ seqRadius (v ∘ ψ) = t} :=
  ⟨0, by rintro t ⟨ψ, _, rfl⟩; exact seqRadius_nonneg (v ∘ ψ)⟩

private lemma nonempty_subseqInfRadius_set (v : ℕ → X) :
    {t : ℝ | ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ seqRadius (v ∘ ψ) = t}.Nonempty :=
  ⟨seqRadius v, id, strictMono_id, rfl⟩

private lemma subseqInfRadius_le_seqRadius {v : ℕ → X} {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    subseqInfRadius v ≤ seqRadius (v ∘ ψ) :=
  csInf_le (bddBelow_subseqInfRadius_set v) ⟨ψ, hψ, rfl⟩

/-- **Goebel's Regular Subsequence Lemma** (`[Go, Lemma 2]`): every bounded sequence in a
pseudometric space admits a regular subsequence. -/
theorem exists_isRegularSeq_subseq {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsRegularSeq (u ∘ φ) := by
  classical
  let SubIdx := {f : ℕ → ℕ // StrictMono f}
  have hstep : ∀ (n : ℕ) (idx : SubIdx),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        seqRadius ((u ∘ idx.val) ∘ ψ) < subseqInfRadius (u ∘ idx.val) + 1 / ((n : ℝ) + 1) := by
    intro n idx
    have hlt : subseqInfRadius (u ∘ idx.val) <
        subseqInfRadius (u ∘ idx.val) + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨t, ⟨ψ, hψ, rfl⟩, ht⟩ :=
      (csInf_lt_iff (bddBelow_subseqInfRadius_set (u ∘ idx.val))
        (nonempty_subseqInfRadius_set (u ∘ idx.val))).mp hlt
    exact ⟨ψ, hψ, ht⟩
  let nextPsi (n : ℕ) (idx : SubIdx) : SubIdx :=
    ⟨(hstep n idx).choose, (hstep n idx).choose_spec.1⟩
  let seqIdx : ℕ → SubIdx :=
    Nat.rec ⟨id, strictMono_id⟩ fun n idx ↦
      ⟨idx.val ∘ (nextPsi n idx).val, idx.property.comp (nextPsi n idx).property⟩
  let φ : ℕ → ℕ := fun n ↦ (seqIdx n).val n
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change (seqIdx n).val n < (seqIdx n).val ((nextPsi n (seqIdx n)).val (n + 1))
    have hn_lt : n < (nextPsi n (seqIdx n)).val (n + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self n) ((nextPsi n (seqIdx n)).property.id_le (n + 1))
    exact (seqIdx n).property hn_lt
  let tailAlpha (n : ℕ) : ℕ → SubIdx :=
    Nat.rec ⟨id, strictMono_id⟩ fun d acc ↦
      ⟨acc.val ∘ (nextPsi (n + d) (seqIdx (n + d))).val,
        acc.property.comp (nextPsi (n + d) (seqIdx (n + d))).property⟩
  have hfactor : ∀ n d : ℕ, (seqIdx (n + d)).val = (seqIdx n).val ∘ (tailAlpha n d).val := by
    intro n d
    induction d with
    | zero => rfl
    | succ d ih =>
      ext k
      change (seqIdx (n + d)).val ((nextPsi (n + d) (seqIdx (n + d))).val k) = _
      rw [ih]
      rfl
  let tailMap (n d : ℕ) : ℕ := (tailAlpha n d).val (n + d)
  have htailMap_mono : ∀ n : ℕ, StrictMono (tailMap n) := by
    intro n
    refine strictMono_nat_of_lt_succ fun d ↦ ?_
    change (tailAlpha n d).val (n + d) <
      (tailAlpha n d).val ((nextPsi (n + d) (seqIdx (n + d))).val (n + d + 1))
    have hlt : n + d < (nextPsi (n + d) (seqIdx (n + d))).val (n + d + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (n + d))
        ((nextPsi (n + d) (seqIdx (n + d))).property.id_le (n + d + 1))
    exact (tailAlpha n d).property hlt
  have htailMap_eq : ∀ n d : ℕ, φ (n + d) = (seqIdx n).val (tailMap n d) := by
    intro n d
    dsimp [φ, tailMap]
    rw [hfactor n d]
    rfl
  have hφ_bdd : Bornology.IsBounded (Set.range (u ∘ φ)) :=
    hu.subset (range_comp_subset_range φ u)
  refine ⟨φ, hφ, hφ_bdd, fun χ hχ ↦ ?_⟩
  refine le_antisymm (seqRadius_comp_le hφ_bdd hχ) ?_
  have hbound : ∀ n : ℕ, seqRadius (u ∘ φ) < seqRadius ((u ∘ φ) ∘ χ) + 1 / ((n : ℝ) + 1) := by
    intro n
    have hshift1 : seqRadius (u ∘ φ) = seqRadius (fun d ↦ (u ∘ φ) (d + (n + 1))) :=
      (seqRadius_shift (u ∘ φ) (n + 1)).symm
    have hcomp1 :
        (fun d ↦ (u ∘ φ) (d + (n + 1))) = (u ∘ (seqIdx (n + 1)).val) ∘ tailMap (n + 1) := by
      ext d
      dsimp [Function.comp]
      rw [add_comm d (n + 1), htailMap_eq (n + 1) d]
    have hbdd_n1 : Bornology.IsBounded (Set.range (u ∘ (seqIdx (n + 1)).val)) :=
      hu.subset (range_comp_subset_range _ u)
    have hle1 : seqRadius (u ∘ φ) ≤ seqRadius (u ∘ (seqIdx (n + 1)).val) := by
      rw [hshift1, hcomp1]
      exact seqRadius_comp_le hbdd_n1 (htailMap_mono (n + 1))
    have hlt_step : seqRadius (u ∘ (seqIdx (n + 1)).val) <
        subseqInfRadius (u ∘ (seqIdx n).val) + 1 / ((n : ℝ) + 1) :=
      (hstep n (seqIdx n)).choose_spec.2
    let ξ : ℕ → ℕ := fun k ↦ tailMap n (χ (k + n) - n)
    have hξ : StrictMono ξ := by
      intro k₁ k₂ hk
      apply htailMap_mono n
      have hk1 : n ≤ χ (k₁ + n) := le_trans (Nat.le_add_left n k₁) (hχ.id_le (k₁ + n))
      have hlt_χ : χ (k₁ + n) < χ (k₂ + n) := hχ (Nat.add_lt_add_right hk n)
      omega
    have hshift2 : seqRadius ((u ∘ φ) ∘ χ) = seqRadius (fun k ↦ (u ∘ φ) (χ (k + n))) :=
      (seqRadius_shift ((u ∘ φ) ∘ χ) n).symm
    have hcomp2 : (fun k ↦ (u ∘ φ) (χ (k + n))) = (u ∘ (seqIdx n).val) ∘ ξ := by
      ext k
      have hk : n ≤ χ (k + n) := le_trans (Nat.le_add_left n k) (hχ.id_le (k + n))
      dsimp [Function.comp, ξ]
      rw [← htailMap_eq n (χ (k + n) - n), Nat.add_sub_cancel' hk]
    have hle2 : subseqInfRadius (u ∘ (seqIdx n).val) ≤ seqRadius ((u ∘ φ) ∘ χ) := by
      rw [hshift2, hcomp2]
      exact subseqInfRadius_le_seqRadius hξ
    linarith
  by_contra! hgt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
  linarith [hbound n]

end GoebelLemma

section AlmostConvergentLemma

/-- **Pasicki's Almost-Convergence Lemma** (`[Pt, Lemma 13]`): in a metric bead space, every
regular sequence is almost convergent (even without completeness). -/
theorem IsRegularSeq.isAlmostConvergentSeq {X : Type*} [MetricSpace X] [IsBeadSpace X]
    {u : ℕ → X} (hu : IsRegularSeq u) : IsAlmostConvergentSeq u := by
  refine ⟨hu, fun φ hφ ↦ Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    rw [mem_seqCenter_iff]
    refine le_antisymm (seqRadius_le_seqRadiusAt hu.isBounded x) ?_
    by_contra! hgt
    let r : ℝ := seqRadius u
    let δ₀ : ℝ := (seqRadiusAt u x - r) / 2
    have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hgt)
    have hr_lt : r + δ₀ < seqRadiusAt u x := by dsimp [r, δ₀]; linarith
    rw [seqRadiusAt_eq_limsup hu.isBounded x] at hr_lt
    have hfreq : ∃ᶠ n in atTop, r + δ₀ < dist x (u n) :=
      frequently_lt_of_lt_limsup (isCoboundedUnder_le_dist u x) hr_lt
    let S : Set ℕ := Set.range φ ∪ {n : ℕ | r + δ₀ < dist x (u n)}
    have hS_inf : S.Infinite :=
      (Set.infinite_range_of_injective hφ.injective).mono subset_union_left
    let χ : ℕ → ℕ := Nat.nth (· ∈ S)
    have hχ : StrictMono χ := Nat.nth_strictMono hS_inf
    have hχ_range : Set.range χ = S := by
      simpa [χ] using Nat.range_nth_of_infinite (p := (· ∈ S)) hS_inf
    have hbdd_φ : Bornology.IsBounded (Set.range (u ∘ φ)) :=
      hu.isBounded.subset (range_comp_subset_range φ u)
    obtain ⟨η, hη, hdiam⟩ :=
      exists_pos_forall_dist_lt_of_seqRadiusAt_lt hbdd_φ (half_pos hδ₀)
    let ε : ℝ := min η (δ₀ / 2)
    have hε : 0 < ε := lt_min hη (half_pos hδ₀)
    have hrχ : seqRadius (u ∘ χ) = r := hu.seqRadius_comp hχ
    have hlt_ε : seqRadius (u ∘ χ) < r + ε := by rw [hrχ]; exact lt_add_of_pos_right r hε
    obtain ⟨t, ⟨ht_pos, _, ⟨N, rfl⟩, y, hsub⟩, ht_lt⟩ :=
      (csInf_lt_iff (bddBelow_familyRadius_set (tailFamily (u ∘ χ)))
        (nonempty_familyRadius_set (tailFamily_nonempty (u ∘ χ))
          fun _ hA ↦ ⟨nonempty_of_mem_tailFamily hA,
            isBounded_of_mem_tailFamily (hu.isBounded.subset (range_comp_subset_range χ u)) hA⟩)).mp
        hlt_ε
    have hy_sub : seqRadiusAt (u ∘ φ) y < seqRadius (u ∘ φ) + η := by
      have hsub_φ : (u ∘ φ) '' Set.Ici (χ N + 1) ⊆ ball y t := by
        rintro _ ⟨k, hk, rfl⟩
        have hk_gt : χ N < φ k := by
          calc χ N < χ N + 1 := Nat.lt_succ_self (χ N)
            _ ≤ k := hk
            _ ≤ φ k := hφ.id_le k
        have hmem_χ : φ k ∈ Set.range χ := by
          rw [hχ_range]
          exact Or.inl ⟨k, rfl⟩
        obtain ⟨m, hm⟩ := hmem_χ
        have hm_ge : N ≤ m := (hχ.lt_iff_lt.mp (hm ▸ hk_gt)).le
        exact hsub ⟨m, hm_ge, congrArg u hm⟩
      have hle_t : seqRadiusAt (u ∘ φ) y ≤ t :=
        csInf_le (bddBelow_familyRadiusAt_set (tailFamily (u ∘ φ)) y)
          ⟨ht_pos, (u ∘ φ) '' Set.Ici (χ N + 1), ⟨χ N + 1, rfl⟩, hsub_φ⟩
      rw [hu.seqRadius_comp hφ]
      linarith [min_le_left η (δ₀ / 2)]
    have hx_sub : seqRadiusAt (u ∘ φ) x < seqRadius (u ∘ φ) + η := by
      rw [← mem_seqCenter_iff.mp hx]
      exact lt_add_of_pos_right _ hη
    have hxy : dist x y < δ₀ / 2 := hdiam x y hx_sub hy_sub
    obtain ⟨n, hn_ge, hn_gt⟩ := Filter.frequently_atTop.mp hfreq (χ N + 1)
    have hn_χ : n ∈ Set.range χ := by
      rw [hχ_range]
      exact Or.inr hn_gt
    obtain ⟨m, hm⟩ := hn_χ
    have hm_ge : N ≤ m :=
      (hχ.lt_iff_lt.mp (hm ▸ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn_ge))).le
    have hyun : dist y (u n) < r + δ₀ / 2 := by
      have hun_ball : u n ∈ ball y t := hsub ⟨m, hm_ge, congrArg u hm⟩
      rw [mem_ball, dist_comm] at hun_ball
      linarith [min_le_right η (δ₀ / 2)]
    linarith [dist_triangle x y (u n)]
  · intro x hx
    have hbdd_sub : Bornology.IsBounded (Set.range (u ∘ φ)) :=
      hu.isBounded.subset (range_comp_subset_range φ u)
    have hle_sub : seqRadius (u ∘ φ) ≤ seqRadiusAt (u ∘ φ) x :=
      seqRadius_le_seqRadiusAt hbdd_sub x
    have hle_orig : seqRadiusAt (u ∘ φ) x ≤ seqRadiusAt u x :=
      seqRadiusAt_comp_le hu.isBounded hφ x
    rw [mem_seqCenter_iff] at hx ⊢
    linarith [hu.seqRadius_comp hφ]

end AlmostConvergentLemma

end RegularSequences

/-! ### Bead-Space Fixed-Point Principle and Lim's Theorem -/

section LimFixedPoint

/-- If $F$ is closed-bounded valued and Hausdorff-nonexpansive ($H(Fy, Fx) \le d(y, x)$), then
$F(y)$ lies inside the closed $d(x, y)$-thickening of $F(x)$ for all $x, y \in X$. -/
theorem IsClosedBoundedValued.subset_cthickening_of_nonexpansive {X : Type*}
    [PseudoMetricSpace X] {F : X → Set X} (hF : IsClosedBoundedValued F)
    (hnonexp : ∀ y z : X, hausdorffDist (F y) (F z) ≤ dist y z) (x y : X) :
    F y ⊆ cthickening (dist x y) (F x) := by
  intro v hv
  refine (TauCeti.mem_cthickening_iff_infDist_le (hF.nonempty x) dist_nonneg).mpr ?_
  calc infDist v (F x)
      ≤ hausdorffDist (F y) (F x) :=
        (hF.isClosedBounded y).infDist_le_hausdorffDist_of_mem (hF.isClosedBounded x) hv
    _ ≤ dist y x := hnonexp y x
    _ = dist x y := dist_comm y x

/-- **Bead-Space Asymptotic-Center Fixed-Point Principle**: in a metric bead space, if $u$ is a
regular sequence with center $x \in c(u)$, $v_n \in X$ satisfies $d(v_n, u_n) \to 0$ and
$\limsup_{n \to \infty} D(v_n, F(x)) \le \limsup_{n \to \infty} d(x, u_n)$, and $F(x)$ is nonempty
and compact, then $x \in F(x)$. -/
theorem mem_of_isRegularSeq_of_limsup_infDist_le {X : Type*} [MetricSpace X] [IsBeadSpace X]
    {F : X → Set X} {u v : ℕ → X} {x : X}
    (hne : (F x).Nonempty) (hu : IsRegularSeq u) (hx : x ∈ seqCenter u)
    (hvu : Tendsto (fun n ↦ dist (v n) (u n)) atTop (𝓝 0))
    (hlimsup : Filter.limsup (fun n ↦ infDist (v n) (F x)) atTop ≤
      Filter.limsup (fun n ↦ dist x (u n)) atTop)
    (hcomp : IsCompact (F x)) :
    x ∈ F x := by
  have hnearest : ∀ n : ℕ, ∃ z ∈ F x, infDist (v n) (F x) = dist (v n) z :=
    fun n ↦ hcomp.exists_infDist_eq_dist hne (v n)
  choose z hz_mem hz_dist using hnearest
  have hvu_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (v n) (u n)) :=
    hvu.isBoundedUnder_le
  have hvu_cobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ dist (v n) (u n)) :=
    (isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
      (Eventually.of_forall fun _ ↦ dist_nonneg)).isCoboundedUnder_le
  have hvu_lim : Filter.limsup (fun n ↦ dist (v n) (u n)) atTop = 0 := hvu.limsup_eq
  have hinf_ge_bdd : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ infDist (v n) (F x)) :=
    isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) (Eventually.of_forall fun _ ↦ infDist_nonneg)
  have hinf_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ infDist (v n) (F x)) := by
    obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨R, hR⟩ := (isBoundedUnder_le_dist_of_isBounded hu.isBounded x).eventually_le
    obtain ⟨M, hM⟩ := hvu_bdd.eventually_le
    refine isBoundedUnder_of_eventually_le (a := M + R + dist x y₀) ?_
    filter_upwards [hM, hR] with n hnM hnR
    calc infDist (v n) (F x) ≤ dist (v n) y₀ := infDist_le_dist_of_mem hy₀
      _ ≤ dist (v n) (u n) + dist (u n) x + dist x y₀ := dist_triangle4 (v n) (u n) x y₀
      _ ≤ M + R + dist x y₀ := by rw [dist_comm (u n) x]; gcongr
  have hzu_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (z n) (u n)) := by
    obtain ⟨M₁, hM₁⟩ := hinf_bdd.eventually_le
    obtain ⟨M₂, hM₂⟩ := hvu_bdd.eventually_le
    refine isBoundedUnder_of_eventually_le (a := M₁ + M₂) ?_
    filter_upwards [hM₁, hM₂] with n hn1 hn2
    calc dist (z n) (u n) ≤ dist (z n) (v n) + dist (v n) (u n) := dist_triangle (z n) (v n) (u n)
      _ = infDist (v n) (F x) + dist (v n) (u n) := by rw [dist_comm (z n) (v n), hz_dist n]
      _ ≤ M₁ + M₂ := add_le_add hn1 hn2
  have hzu_cobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ dist (z n) (u n)) :=
    (isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
      (Eventually.of_forall fun _ ↦ dist_nonneg)).isCoboundedUnder_le
  have hzu_limsup : Filter.limsup (fun n ↦ dist (z n) (u n)) atTop ≤ seqRadius u := by
    calc Filter.limsup (fun n ↦ dist (z n) (u n)) atTop
        ≤ Filter.limsup (fun n ↦ infDist (v n) (F x) + dist (v n) (u n)) atTop := by
          refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_) hzu_cobdd
            (isBoundedUnder_le_add hinf_bdd hvu_bdd)
          calc dist (z n) (u n) ≤ dist (z n) (v n) + dist (v n) (u n) :=
                dist_triangle (z n) (v n) (u n)
            _ = infDist (v n) (F x) + dist (v n) (u n) := by
                rw [dist_comm (z n) (v n), hz_dist n]
      _ ≤ Filter.limsup (fun n ↦ infDist (v n) (F x)) atTop +
            Filter.limsup (fun n ↦ dist (v n) (u n)) atTop :=
          limsup_add_le hinf_ge_bdd hinf_bdd hvu_cobdd hvu_bdd
      _ = Filter.limsup (fun n ↦ infDist (v n) (F x)) atTop := by rw [hvu_lim, add_zero]
      _ ≤ Filter.limsup (fun n ↦ dist x (u n)) atTop := hlimsup
      _ = seqRadiusAt u x := (seqRadiusAt_eq_limsup hu.isBounded x).symm
      _ = seqRadius u := (mem_seqCenter_iff.mp hx).symm
  obtain ⟨zStar, hzStar_mem, φ, hφ, hφ_lim⟩ := hcomp.tendsto_subseq hz_mem
  have hzz_tend : Tendsto (fun k ↦ dist zStar (z (φ k))) atTop (𝓝 0) := by
    simpa only [dist_comm, Function.comp_apply] using tendsto_iff_dist_tendsto_zero.mp hφ_lim
  have hzz_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun k ↦ dist zStar (z (φ k))) :=
    hzz_tend.isBoundedUnder_le
  have hzz_ge_bdd : Filter.IsBoundedUnder (· ≥ ·) atTop (fun k ↦ dist zStar (z (φ k))) :=
    isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) (Eventually.of_forall fun _ ↦ dist_nonneg)
  have hzu_comp_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun k ↦ dist (z (φ k)) (u (φ k))) :=
    hφ.tendsto_atTop.isBoundedUnder_comp hzu_bdd
  have hzu_comp_cobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ dist (z (φ k)) (u (φ k))) :=
    (isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
      (Eventually.of_forall fun _ ↦ dist_nonneg)).isCoboundedUnder_le
  have hbdd_sub : Bornology.IsBounded (Set.range (u ∘ φ)) :=
    hu.isBounded.subset (range_comp_subset_range φ u)
  have hzStar_rad : seqRadiusAt (u ∘ φ) zStar ≤ seqRadius (u ∘ φ) := by
    calc seqRadiusAt (u ∘ φ) zStar
        = Filter.limsup (fun k ↦ dist zStar (u (φ k))) atTop :=
          seqRadiusAt_eq_limsup hbdd_sub zStar
      _ ≤ Filter.limsup (fun k ↦ dist zStar (z (φ k)) + dist (z (φ k)) (u (φ k))) atTop := by
          refine limsup_le_limsup (Eventually.of_forall fun k ↦ ?_)
            (isCoboundedUnder_le_dist (u ∘ φ) zStar)
            (isBoundedUnder_le_add hzz_bdd hzu_comp_bdd)
          exact dist_triangle zStar (z (φ k)) (u (φ k))
      _ ≤ Filter.limsup (fun k ↦ dist zStar (z (φ k))) atTop +
            Filter.limsup (fun k ↦ dist (z (φ k)) (u (φ k))) atTop :=
          limsup_add_le hzz_ge_bdd hzz_bdd hzu_comp_cobdd hzu_comp_bdd
      _ = 0 + Filter.limsup (fun k ↦ dist (z (φ k)) (u (φ k))) atTop := by
          rw [hzz_tend.limsup_eq]
      _ ≤ Filter.limsup (fun n ↦ dist (z n) (u n)) atTop := by
          rw [zero_add]
          exact hφ.tendsto_atTop.limsup_comp_le_limsup hzu_comp_cobdd hzu_bdd
      _ ≤ seqRadius u := hzu_limsup
      _ = seqRadius (u ∘ φ) := (hu.seqRadius_comp hφ).symm
  have hzStar_center_sub : zStar ∈ seqCenter (u ∘ φ) :=
    mem_seqCenter_iff.mpr (le_antisymm (seqRadius_le_seqRadiusAt hbdd_sub zStar) hzStar_rad)
  have hzStar_center : zStar ∈ seqCenter u := by
    rwa [← hu.isAlmostConvergentSeq.seqCenter_comp hφ]
  have heq : x = zStar := subsingleton_seqCenter hu.isBounded hx hzStar_center
  exact heq ▸ hzStar_mem

/-- **Pasicki's Nonexpansive Fixed-Point Theorem on Complete Bead Spaces**: on a complete metric
bead space, every compact-valued Hausdorff-nonexpansive mapping $F$ with bounded range admitting an
approximate fixed-point sequence $D(u_n, F(u_n)) \to 0$ has a fixed point $x \in F(x)$. -/
theorem exists_fixedPt_of_nonexpansive_of_tendsto_infDist_zero {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsBeadSpace X] {F : X → Set X} (hF : IsCompactValued F)
    (hbdd : Bornology.IsBounded (⋃ z, F z))
    (hnonexp : ∀ y z : X, hausdorffDist (F y) (F z) ≤ dist y z)
    (happrox : ∃ u : ℕ → X, Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0)) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x := by
  obtain ⟨u₀, hu₀⟩ := happrox
  have hnearest : ∀ n : ℕ, ∃ y ∈ F (u₀ n), infDist (u₀ n) (F (u₀ n)) = dist (u₀ n) y :=
    fun n ↦ (hF.isCompact (u₀ n)).exists_infDist_eq_dist (hF.nonempty (u₀ n)) (u₀ n)
  choose v₀ hv₀_mem hv₀_dist using hnearest
  have hu₀_bdd : Bornology.IsBounded (Set.range u₀) := by
    obtain ⟨R, hR⟩ := hbdd.subset_ball (v₀ 0)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu₀ 1 zero_lt_one
    have hfin_bdd : Bornology.IsBounded (u₀ '' {k : ℕ | k < N}) :=
      ((Set.finite_lt_nat N).image u₀).isBounded
    refine (hfin_bdd.union (isBounded_ball (x := v₀ 0) (r := max R 0 + 1))).subset ?_
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N
    · exact Or.inl ⟨n, hn, rfl⟩
    · refine Or.inr ?_
      have hn_ge : N ≤ n := Nat.le_of_not_lt hn
      have hdist_uv : dist (u₀ n) (v₀ n) < 1 := by
        have hlt := hN n hn_ge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at hlt
        rwa [← hv₀_dist n]
      have hv_ball : dist (v₀ n) (v₀ 0) < R :=
        mem_ball.mp (hR (Set.mem_iUnion.mpr ⟨u₀ n, hv₀_mem n⟩))
      rw [mem_ball]
      calc dist (u₀ n) (v₀ 0) ≤ dist (u₀ n) (v₀ n) + dist (v₀ n) (v₀ 0) :=
            dist_triangle (u₀ n) (v₀ n) (v₀ 0)
        _ < 1 + R := add_lt_add hdist_uv hv_ball
        _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
  obtain ⟨φ, hφ, hu_reg⟩ := exists_isRegularSeq_subseq hu₀_bdd
  obtain ⟨x, hx, _⟩ := existsUnique_mem_seqCenter hu_reg.isBounded
  let u : ℕ → X := u₀ ∘ φ
  let v : ℕ → X := v₀ ∘ φ
  have hv_mem : ∀ n, v n ∈ F (u n) := fun n ↦ hv₀_mem (φ n)
  have hvu : Tendsto (fun n ↦ dist (v n) (u n)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) :=
      hu₀.comp hφ.tendsto_atTop
    refine hcomp.congr fun n ↦ ?_
    dsimp [u, v]
    rw [hv₀_dist (φ n), dist_comm]
  have hlimsup : Filter.limsup (fun n ↦ infDist (v n) (F x)) atTop ≤
      Filter.limsup (fun n ↦ dist x (u n)) atTop := by
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
      ((isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
        (Eventually.of_forall fun _ ↦ infDist_nonneg)).isCoboundedUnder_le)
      (isBoundedUnder_le_dist_of_isBounded hu_reg.isBounded x)
    have hthick := hF.isClosedBoundedValued.subset_cthickening_of_nonexpansive hnonexp x (u n)
    exact (TauCeti.mem_cthickening_iff_infDist_le (hF.nonempty x) dist_nonneg).mp
      (hthick (hv_mem n))
  exact ⟨x, Function.isMultivaluedFixedPt_iff.mpr
    (mem_of_isRegularSeq_of_limsup_infDist_le (hF.nonempty x) hu_reg hx hvu hlimsup
      (hF.isCompact x))⟩

/-- **Lim's Fixed-Point Theorem (1974)**: on a nonempty, bounded, closed, convex subset $C$ of a
uniformly convex Banach space $E$, every compact-valued Hausdorff-nonexpansive multivalued mapping
$F : C \to K(C)$ admits at least one fixed point $x \in F(x)$. -/
theorem exists_fixedPt_lim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] [CompleteSpace E] {C : Set E} (hne : C.Nonempty)
    (hbdd : Bornology.IsBounded C) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : C → Set C} (hF : IsCompactValued F)
    (hnonexp : ∀ x y : C, hausdorffDist (F x) (F y) ≤ dist x y) :
    ∃ x : C, Function.IsMultivaluedFixedPt F x := by
  have hc_complete : CompleteSpace C := hclosed.completeSpace_coe
  have hc_ne : Nonempty C := hne.to_subtype
  have hc_bead : IsBeadSpace C := hconv.isBeadSpace
  let x₀ : C := Classical.arbitrary C
  let lam : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hlam_pos : ∀ n : ℕ, 0 < lam n := fun n ↦ by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    dsimp [lam]; linarith
  have hlam_lt : ∀ n : ℕ, lam n < 1 := fun n ↦ by
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp [lam]; linarith
  let g : ℕ → C → C := fun n y ↦
    ⟨(1 - lam n) • (x₀ : E) + lam n • (y : E),
      hconv x₀.property y.property (sub_nonneg.mpr (hlam_lt n).le) (hlam_pos n).le (by ring)⟩
  have hg_dist : ∀ n (a b : C), dist (g n a) (g n b) = lam n * dist a b := by
    intro n a b
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hsub : (g n a : E) - (g n b : E) = lam n • ((a : E) - (b : E)) := by
      dsimp [g]; module
    rw [hsub, norm_smul_of_nonneg (hlam_pos n).le]
  have hg_cont : ∀ n, Continuous (g n) := fun n ↦
    Continuous.subtype_mk
      (continuous_const.add (continuous_const.smul continuous_subtypeVal)) _
  let Fn : ℕ → C → Set C := fun n x ↦ g n '' F x
  have hFn_comp : ∀ n, IsCompactValued (Fn n) := fun n ↦
    isCompactValued_iff.mpr fun x ↦
      ⟨(hF.nonempty x).image (g n), (hF.isCompact x).image (hg_cont n)⟩
  have hFn_contr : ∀ n, IsMultivaluedContractionWith (lam n) (Fn n) := by
    intro n
    refine isMultivaluedContractionWith_iff.mpr
      ⟨(hFn_comp n).isClosedBoundedValued, (hlam_pos n).le, hlam_lt n, fun x y ↦ ?_⟩
    have h_inf_le : ∀ (p q : C) (a : C),
        a ∈ Fn n p → infDist a (Fn n q) ≤ lam n * dist p q := by
      rintro p q _ ⟨a₀, ha₀, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hdist_lt : hausdorffDist (F p) (F q) < dist p q + ε / lam n :=
        lt_of_le_of_lt (hnonexp p q) (lt_add_of_pos_right _ (div_pos hε (hlam_pos n)))
      obtain ⟨b₀, hb₀, hab⟩ :=
        (hF.isClosedBoundedValued.isClosedBounded p).exists_dist_lt_of_hausdorffDist_lt
          (hF.isClosedBoundedValued.isClosedBounded q) ha₀ hdist_lt
      calc infDist (g n a₀) (Fn n q)
          ≤ dist (g n a₀) (g n b₀) := infDist_le_dist_of_mem ⟨b₀, hb₀, rfl⟩
        _ = lam n * dist a₀ b₀ := hg_dist n a₀ b₀
        _ ≤ lam n * (dist p q + ε / lam n) :=
            mul_le_mul_of_nonneg_left hab.le (hlam_pos n).le
        _ = lam n * dist p q + ε := by
            rw [mul_add, mul_div_cancel₀ _ (hlam_pos n).ne']
    refine hausdorffDist_le_of_infDist (mul_nonneg (hlam_pos n).le dist_nonneg)
      (fun a ha ↦ h_inf_le x y a ha) (fun b hb ↦ ?_)
    rw [dist_comm x y]
    exact h_inf_le y x b hb
  have hex_fp : ∀ n : ℕ, ∃ u : C, ∃ v ∈ F u, g n v = u := by
    intro n
    obtain ⟨u, hu⟩ := (hFn_contr n).exists_fixedPt
    rw [Function.isMultivaluedFixedPt_iff] at hu
    rcases hu with ⟨v, hv, hgv⟩
    exact ⟨u, v, hv, hgv⟩
  choose u v hv_mem hgv using hex_fp
  obtain ⟨R, hR⟩ := hbdd.subset_ball (x₀ : E)
  have hC_ball : ∀ y : C, dist x₀ y < R := fun y ↦ by
    rw [dist_comm, Subtype.dist_eq]
    exact mem_ball.mp (hR y.property)
  have hF_bdd : Bornology.IsBounded (⋃ z : C, F z) := by
    refine (isBounded_ball (x := x₀) (r := R)).subset fun y _ ↦ ?_
    rw [mem_ball, dist_comm]
    exact hC_ball y
  have hu_tend : Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, infDist (u n) (F (u n)) ≤ (1 / ((n : ℝ) + 2)) * R := by
      intro n
      have hsub : (u n : E) - (v n : E) = (1 - lam n) • ((x₀ : E) - (v n : E)) := by
        rw [← hgv n]
        dsimp [g]
        module
      have hdist_uv : dist (u n) (v n) = (1 / ((n : ℝ) + 2)) * dist x₀ (v n) := by
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hsub,
          norm_smul_of_nonneg (sub_nonneg.mpr (hlam_lt n).le)]
        have h1 : 1 - lam n = 1 / ((n : ℝ) + 2) := by dsimp [lam]; ring
        rw [h1]
      calc infDist (u n) (F (u n)) ≤ dist (u n) (v n) := infDist_le_dist_of_mem (hv_mem n)
        _ = (1 / ((n : ℝ) + 2)) * dist x₀ (v n) := hdist_uv
        _ ≤ (1 / ((n : ℝ) + 2)) * R :=
            mul_le_mul_of_nonneg_left (hC_ball (v n)).le (by positivity)
    have htend_rhs : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) * R) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hshift : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          hbase.comp (tendsto_add_atTop_nat 1)
        refine hshift.congr fun n ↦ ?_
        push_cast
        ring
      simpa only [zero_mul] using h1.mul_const R
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun _ ↦ infDist_nonneg) hbound
  exact exists_fixedPt_of_nonexpansive_of_tendsto_infDist_zero hF hF_bdd hnonexp ⟨u, hu_tend⟩

end LimFixedPoint

end Metric
