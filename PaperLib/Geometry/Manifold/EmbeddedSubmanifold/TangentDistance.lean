module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.EuclideanDifferential
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Geometry.Manifold.Topology

/-!
# Subspace Semigap, Tangent Continuity, and Local Simple Connectivity of Embedded Submanifolds

Subspace semigap metric, tangent-bundle continuity, tangent-cone coincidence, and local
star-shaped topology on `C^r` (`1 ≤ r`) embedded submanifolds `M ⊆ EuclideanSpace ℝ (Fin n)`.

1. **Subspace semigap**: `Manifold.subspaceSemigap P Q` measures the directed unit-sphere
   Hausdorff distance `sup_{a ∈ P, ‖a‖ = 1} Metric.infDist a Q` between real linear subspaces of a
   normed space, satisfying nonnegativity, the upper bound `1`, monotonicity/antitonicity,
   homogeneity (`Manifold.infDist_le_subspaceSemigap_mul_norm`), the triangle inequality via
   orthogonal projection (`Manifold.subspaceSemigap_triangle`), unit-sphere strict compactness
   bounds (`Manifold.subspaceSemigap_lt_of_forall_unit_lt`), unit-vector approximation
   (`Manifold.exists_unit_mem_norm_sub_lt_of_subspaceSemigap_lt`), and differential-closeness
   range bounds (`Manifold.subspaceSemigap_range_lt_of_forall_unit_sub_lt`).
2. **Tangent cone and tangent continuity**: For any `1 ≤ r` embedded submanifold
   `M ⊆ EuclideanSpace ℝ (Fin n)`, the tangent cone coincides with the Euclidean tangent subspace
   (`Manifold.tangentConeAt_eq_euclideanTangentSubspace`), and `y ↦ euclideanTangentSubspace M y`
   varies continuously along `M` in both directions of `Manifold.subspaceSemigap`
   (`Manifold.exists_pos_forall_mem_ball_subspaceSemigap_lt`).
3. **Local simple connectivity and connectedness**: Every embedded submanifold is locally
   path-connected (`Manifold.IsEmbeddedSubmanifold.locallyPathConnectedSpace`), and around every
   point `x ∈ M` of a `C^r` (`1 ≤ r`) embedded submanifold in `EuclideanSpace ℝ (Fin n)` all
   sufficiently small ball neighborhoods `Metric.ball x r₀ ∩ M` are connected, simply connected, and
   locally path-connected (`Manifold.exists_ball_inter_isConnected_isSimplyConnected`).
4. **Nontrivial witnesses**: Explicit calculations of `Manifold.subspaceSemigap` on orthogonal and
   trivial coordinate subspaces of `EuclideanSpace ℝ (Fin 2)` together with the `1`-dimensional
   coordinate axis submanifold witness.

## Main declarations

- `Manifold.subspaceSemigap`, `Manifold.subspaceSemigap_def`, `Manifold.subspaceSemigap_nonneg`,
  `Manifold.subspaceSemigap_le_one`, `Manifold.subspaceSemigap_self`,
  `Manifold.subspaceSemigap_bot_left`, `Manifold.subspaceSemigap_bot_right_of_ne_bot`,
  `Manifold.subspaceSemigap_mono_left`, `Manifold.subspaceSemigap_anti_right`,
  `Manifold.subspaceSemigap_le_of_le`, `Manifold.subspaceSemigap_le_iff`,
  `Manifold.subspaceSemigap_le_iff_of_ne_bot`, `Manifold.infDist_smul_submodule`,
  `Manifold.infDist_le_subspaceSemigap_mul_norm`, `Manifold.norm_sub_starProjection_eq_infDist`,
  `Manifold.norm_sub_starProjection_le_subspaceSemigap_mul_norm`,
  `Manifold.subspaceSemigap_triangle`, `Manifold.subspaceSemigap_lt_of_forall_unit_lt`,
  `Manifold.subspaceSemigap_lt_of_forall_unit_exists_lt`,
  `Manifold.exists_unit_mem_norm_sub_lt_of_subspaceSemigap_lt`,
  `Manifold.subspaceSemigap_range_lt_of_forall_unit_sub_lt`.
- `Manifold.mem_tangentConeAt_iff_forall_pos`,
  `Manifold.tangentConeAt_eq_euclideanTangentSubspace`,
  `Manifold.exists_pos_forall_mem_ball_subspaceSemigap_lt`.
- `Manifold.IsEmbeddedSubmanifold.locallyPathConnectedSpace`,
  `Manifold.exists_ball_inter_isConnected_isSimplyConnected`.
- `Manifold.subspaceSemigap_coordLine_perp`, `Manifold.subspaceSemigap_coordLine_self`,
  `Manifold.subspaceSemigap_bot_coordLine`, `Manifold.subspaceSemigap_coordLine_bot`,
  `Manifold.isEmbeddedSubmanifold_coordLine`, `Manifold.locallyPathConnectedSpace_coordLine`,
  `Manifold.exists_ball_inter_isConnected_isSimplyConnected_coordLine`.

## References

* Anna Valette, Guillaume Valette, *A remark on $\mathscr{C}^\infty$ definable equivalence*,
  arXiv:2403.03164 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Manifold

/-! ### Subspace semigap metric -/

section SubspaceSemigap

/-- Directed unit-sphere distance (`sSup_{a ∈ P, ‖a‖ = 1} Metric.infDist a Q`) between two real
subspaces `P` and `Q` of a normed space `E`. Equals `0` when `P = ⊥`. -/
noncomputable def subspaceSemigap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : Submodule ℝ E) : ℝ :=
  sSup ((fun a : E ↦ Metric.infDist a (Q : Set E)) '' ((P : Set E) ∩ Metric.sphere 0 1))

/-- Definitional unfolding of `Manifold.subspaceSemigap`. -/
theorem subspaceSemigap_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : Submodule ℝ E) :
    subspaceSemigap P Q =
      sSup ((fun a : E ↦ Metric.infDist a (Q : Set E)) ''
        ((P : Set E) ∩ Metric.sphere 0 1)) := by
  rfl

private theorem subspaceSemigap_bddAbove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : Submodule ℝ E) :
    BddAbove
      ((fun a : E ↦ Metric.infDist a (Q : Set E)) '' ((P : Set E) ∩ Metric.sphere 0 1)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, ⟨_, ha1⟩, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right] at ha1
  calc
    Metric.infDist a (Q : Set E) ≤ dist a 0 := Metric.infDist_le_dist_of_mem Q.zero_mem
    _ = ‖a‖ := dist_zero_right a
    _ = 1 := ha1

private theorem exists_unit_mem_of_ne_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Submodule ℝ E} (hP : P ≠ ⊥) :
    ∃ a ∈ (P : Set E) ∩ Metric.sphere (0 : E) 1, True := by
  obtain ⟨v, hvP, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  refine ⟨‖v‖⁻¹ • v, ⟨P.smul_mem _ hvP, ?_⟩, trivial⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

/-- `Manifold.subspaceSemigap` is always nonnegative. -/
theorem subspaceSemigap_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : Submodule ℝ E) :
    0 ≤ subspaceSemigap P Q := by
  rw [subspaceSemigap_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ Metric.infDist_nonneg

/-- `Manifold.subspaceSemigap` is always bounded above by `1`. -/
theorem subspaceSemigap_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : Submodule ℝ E) :
    subspaceSemigap P Q ≤ 1 := by
  rw [subspaceSemigap_def]
  by_cases hne : ((fun a : E ↦ Metric.infDist a (Q : Set E)) ''
      ((P : Set E) ∩ Metric.sphere 0 1)).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨a, ⟨_, ha1⟩, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at ha1
    calc
      Metric.infDist a (Q : Set E) ≤ dist a 0 := Metric.infDist_le_dist_of_mem Q.zero_mem
      _ = ‖a‖ := dist_zero_right a
      _ = 1 := ha1
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact zero_le_one

/-- The subspace semigap from any subspace to itself vanishes. -/
@[simp]
theorem subspaceSemigap_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Submodule ℝ E) :
    subspaceSemigap P P = 0 := by
  refine le_antisymm ?_ (subspaceSemigap_nonneg P P)
  rw [subspaceSemigap_def]
  by_cases hne : ((fun a : E ↦ Metric.infDist a (P : Set E)) ''
      ((P : Set E) ∩ Metric.sphere 0 1)).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨a, ⟨haP, _⟩, rfl⟩
    dsimp only
    rw [Metric.infDist_zero_of_mem haP]
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]

/-- The subspace semigap from the zero subspace `⊥` vanishes. -/
@[simp]
theorem subspaceSemigap_bot_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Submodule ℝ E) :
    subspaceSemigap ⊥ Q = 0 := by
  rw [subspaceSemigap_def]
  have hempty : ((⊥ : Submodule ℝ E) : Set E) ∩ Metric.sphere 0 1 = ∅ := by
    ext a
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_bot, Metric.mem_sphere,
      dist_zero_right, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    norm_num
  rw [hempty, Set.image_empty, Real.sSup_empty]

/-- The subspace semigap from a nonzero subspace to `⊥` equals `1`. -/
theorem subspaceSemigap_bot_right_of_ne_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Submodule ℝ E} (hP : P ≠ ⊥) :
    subspaceSemigap P ⊥ = 1 := by
  refine le_antisymm (subspaceSemigap_le_one P ⊥) ?_
  obtain ⟨a, ha, -⟩ := exists_unit_mem_of_ne_bot hP
  have ha1 : ‖a‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using ha.2
  rw [subspaceSemigap_def]
  refine le_csSup (subspaceSemigap_bddAbove P ⊥) ⟨a, ha, ?_⟩
  change Metric.infDist a ({0} : Set E) = 1
  rw [Metric.infDist_singleton, dist_zero_right, ha1]

/-- Monotonicity of `Manifold.subspaceSemigap` in its first argument. -/
theorem subspaceSemigap_mono_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P₁ P₂ Q : Submodule ℝ E} (hP : P₁ ≤ P₂) :
    subspaceSemigap P₁ Q ≤ subspaceSemigap P₂ Q := by
  rw [subspaceSemigap_def, subspaceSemigap_def]
  by_cases hne : ((fun a : E ↦ Metric.infDist a (Q : Set E)) ''
      ((P₁ : Set E) ∩ Metric.sphere 0 1)).Nonempty
  · exact csSup_le_csSup (subspaceSemigap_bddAbove P₂ Q) hne
      (Set.image_mono (Set.inter_subset_inter_left _ hP))
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact subspaceSemigap_nonneg P₂ Q

/-- Antitonicity of `Manifold.subspaceSemigap` in its second argument. -/
theorem subspaceSemigap_anti_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q₁ Q₂ : Submodule ℝ E} (hQ : Q₂ ≤ Q₁) :
    subspaceSemigap P Q₁ ≤ subspaceSemigap P Q₂ := by
  rw [subspaceSemigap_def]
  by_cases hne : ((fun a : E ↦ Metric.infDist a (Q₁ : Set E)) ''
      ((P : Set E) ∩ Metric.sphere 0 1)).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨a, ha, rfl⟩
    calc
      Metric.infDist a (Q₁ : Set E) ≤ Metric.infDist a (Q₂ : Set E) :=
        Metric.infDist_le_infDist_of_subset hQ ⟨0, Q₂.zero_mem⟩
      _ ≤ subspaceSemigap P Q₂ :=
        le_csSup (subspaceSemigap_bddAbove P Q₂) ⟨a, ha, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact subspaceSemigap_nonneg P Q₂

/-- Combined monotonicity/antitonicity of `Manifold.subspaceSemigap`. -/
theorem subspaceSemigap_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P₁ P₂ Q₁ Q₂ : Submodule ℝ E} (hP : P₁ ≤ P₂) (hQ : Q₂ ≤ Q₁) :
    subspaceSemigap P₁ Q₁ ≤ subspaceSemigap P₂ Q₂ :=
  (subspaceSemigap_mono_left hP).trans (subspaceSemigap_anti_right hQ)

/-- Upper-bound characterization of `Manifold.subspaceSemigap` for nonnegative thresholds `c`. -/
theorem subspaceSemigap_le_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q : Submodule ℝ E} {c : ℝ} (hc : 0 ≤ c) :
    subspaceSemigap P Q ≤ c ↔
      ∀ a ∈ P, ‖a‖ = 1 → Metric.infDist a (Q : Set E) ≤ c := by
  constructor
  · intro h a haP ha1
    have ha : a ∈ (P : Set E) ∩ Metric.sphere 0 1 :=
      ⟨haP, by rwa [Metric.mem_sphere, dist_zero_right]⟩
    exact (le_csSup (subspaceSemigap_bddAbove P Q) ⟨a, ha, rfl⟩).trans h
  · intro h
    rw [subspaceSemigap_def]
    by_cases hne : ((fun a : E ↦ Metric.infDist a (Q : Set E)) ''
        ((P : Set E) ∩ Metric.sphere 0 1)).Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨a, ⟨haP, ha1⟩, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at ha1
      exact h a haP ha1
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact hc

/-- Upper-bound characterization of `Manifold.subspaceSemigap` when `P ≠ ⊥`. -/
theorem subspaceSemigap_le_iff_of_ne_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q : Submodule ℝ E} (hP : P ≠ ⊥) (c : ℝ) :
    subspaceSemigap P Q ≤ c ↔
      ∀ a ∈ P, ‖a‖ = 1 → Metric.infDist a (Q : Set E) ≤ c := by
  obtain ⟨a₀, ha₀, -⟩ := exists_unit_mem_of_ne_bot hP
  have hne : ((fun a : E ↦ Metric.infDist a (Q : Set E)) ''
      ((P : Set E) ∩ Metric.sphere 0 1)).Nonempty :=
    ⟨_, ⟨a₀, ha₀, rfl⟩⟩
  rw [subspaceSemigap_def, csSup_le_iff (subspaceSemigap_bddAbove P Q) hne]
  constructor
  · intro h a haP ha1
    exact h _ ⟨a, ⟨haP, by rwa [Metric.mem_sphere, dist_zero_right]⟩, rfl⟩
  · rintro h _ ⟨a, ⟨haP, ha1⟩, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at ha1
    exact h a haP ha1

/-- Homogeneity of `Metric.infDist` to a real linear subspace under scalar multiplication. -/
theorem infDist_smul_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : E) (Q : Submodule ℝ E) :
    Metric.infDist (c • x) (Q : Set E) = |c| * Metric.infDist x (Q : Set E) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Metric.infDist_zero_of_mem Q.zero_mem]
  have hle (t : ℝ) (ht : t ≠ 0) (z : E) :
      Metric.infDist (t • z) (Q : Set E) ≤ |t| * Metric.infDist z (Q : Set E) := by
    have htpos : 0 < |t| := abs_pos.mpr ht
    rw [← inv_mul_le_iff₀ htpos]
    refine (Metric.le_infDist ⟨0, Q.zero_mem⟩).2 fun y hy ↦ ?_
    have hy' : t • y ∈ (Q : Set E) := Q.smul_mem t hy
    have hdist : dist (t • z) (t • y) = |t| * dist z y := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    have h1 := (Metric.infDist_le_dist_of_mem hy').trans_eq hdist
    exact (inv_mul_le_iff₀ htpos).2 h1
  refine le_antisymm (hle c hc x) ?_
  have hback := hle c⁻¹ (inv_ne_zero hc) (c • x)
  rw [inv_smul_smul₀ hc, abs_inv] at hback
  exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).1 hback

/-- Pointwise distance from any vector `a ∈ P` to `Q` is bounded by `subspaceSemigap P Q * ‖a‖`. -/
theorem infDist_le_subspaceSemigap_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : Submodule ℝ E) {a : E} (ha : a ∈ P) :
    Metric.infDist a (Q : Set E) ≤ subspaceSemigap P Q * ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [Metric.infDist_zero_of_mem Q.zero_mem]
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  let u : E := ‖a‖⁻¹ • a
  have huP : u ∈ P := P.smul_mem _ ha
  have hu1 : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
  have hunit : Metric.infDist u (Q : Set E) ≤ subspaceSemigap P Q :=
    (subspaceSemigap_le_iff (subspaceSemigap_nonneg P Q)).1 le_rfl u huP hu1
  have haeq : a = ‖a‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']
  calc
    Metric.infDist a (Q : Set E) = Metric.infDist (‖a‖ • u) (Q : Set E) := by rw [← haeq]
    _ = ‖a‖ * Metric.infDist u (Q : Set E) := by
        rw [infDist_smul_submodule, abs_of_nonneg (norm_nonneg a)]
    _ ≤ ‖a‖ * subspaceSemigap P Q := by gcongr
    _ = subspaceSemigap P Q * ‖a‖ := mul_comm _ _

section InnerProduct

/-- In an inner product space, the norm of the orthogonal residual `a - Q.starProjection a`
equals `Metric.infDist a Q`. -/
theorem norm_sub_starProjection_eq_infDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Q : Submodule ℝ E) [Q.HasOrthogonalProjection] (a : E) :
    ‖a - Q.starProjection a‖ = Metric.infDist a (Q : Set E) := by
  rw [← dist_eq_norm, Q.dist_starProjection_eq_infDist a]

/-- The orthogonal residual norm `‖a - Q.starProjection a‖` for `a ∈ P` is bounded by
`subspaceSemigap P Q * ‖a‖`. -/
theorem norm_sub_starProjection_le_subspaceSemigap_mul_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P Q : Submodule ℝ E) [Q.HasOrthogonalProjection]
    {a : E} (ha : a ∈ P) :
    ‖a - Q.starProjection a‖ ≤ subspaceSemigap P Q * ‖a‖ := by
  rw [norm_sub_starProjection_eq_infDist]
  exact infDist_le_subspaceSemigap_mul_norm P Q ha

/-- Triangle inequality for `Manifold.subspaceSemigap` when the intermediate subspace `Q`
admits an orthogonal projection. -/
theorem subspaceSemigap_triangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q R : Submodule ℝ E) [Q.HasOrthogonalProjection] :
    subspaceSemigap P R ≤ subspaceSemigap P Q + subspaceSemigap Q R := by
  refine (subspaceSemigap_le_iff
    (add_nonneg (subspaceSemigap_nonneg P Q) (subspaceSemigap_nonneg Q R))).2 ?_
  intro a haP ha1
  let b : E := Q.starProjection a
  have hbQ : b ∈ Q := Q.starProjection_apply_mem a
  have hb_norm : ‖b‖ ≤ 1 := (Q.norm_starProjection_apply_le a).trans_eq ha1
  have hab : dist a b ≤ subspaceSemigap P Q := by
    rw [dist_eq_norm]
    simpa [ha1] using norm_sub_starProjection_le_subspaceSemigap_mul_norm P Q haP
  have hbR : Metric.infDist b (R : Set E) ≤ subspaceSemigap Q R := by
    calc
      Metric.infDist b (R : Set E) ≤ subspaceSemigap Q R * ‖b‖ :=
        infDist_le_subspaceSemigap_mul_norm Q R hbQ
      _ ≤ subspaceSemigap Q R * 1 := by
        gcongr
        exact subspaceSemigap_nonneg Q R
      _ = subspaceSemigap Q R := mul_one _
  calc
    Metric.infDist a (R : Set E) ≤ Metric.infDist b (R : Set E) + dist a b :=
      Metric.infDist_le_infDist_add_dist
    _ ≤ subspaceSemigap Q R + subspaceSemigap P Q := add_le_add hbR hab
    _ = subspaceSemigap P Q + subspaceSemigap Q R := add_comm _ _

/-- In a finite-dimensional normed space, a strict pointwise bound `Metric.infDist a Q < c` on the
unit sphere of `P` (with `0 < c`) yields the strict semigap bound `subspaceSemigap P Q < c`. -/
theorem subspaceSemigap_lt_of_forall_unit_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {c : ℝ} (hc : 0 < c)
    (h : ∀ a ∈ P, ‖a‖ = 1 → Metric.infDist a (Q : Set E) < c) :
    subspaceSemigap P Q < c := by
  let K : Set E := (P : Set E) ∩ Metric.sphere 0 1
  by_cases hKne : K.Nonempty
  · have hKc : IsCompact K :=
      (isCompact_sphere (0 : E) 1).inter_left P.isClosed_of_finiteDimensional
    obtain ⟨a₀, ha₀K, ha₀max⟩ :=
      hKc.exists_isMaxOn hKne (Metric.continuous_infDist_pt (Q : Set E)).continuousOn
    have ha₀_lt : Metric.infDist a₀ (Q : Set E) < c := by
      have ha₀1 : ‖a₀‖ = 1 := by simpa [K, Metric.mem_sphere, dist_zero_right] using ha₀K.2
      exact h a₀ ha₀K.1 ha₀1
    have hle : subspaceSemigap P Q ≤ Metric.infDist a₀ (Q : Set E) := by
      refine (subspaceSemigap_le_iff Metric.infDist_nonneg).2 fun a haP ha1 ↦ ?_
      exact ha₀max ⟨haP, by rwa [Metric.mem_sphere, dist_zero_right]⟩
    exact hle.trans_lt ha₀_lt
  · have hKe : (P : Set E) ∩ Metric.sphere 0 1 = ∅ := Set.not_nonempty_iff_eq_empty.1 hKne
    rw [subspaceSemigap_def, hKe, Set.image_empty, Real.sSup_empty]
    exact hc

/-- Variant of `Manifold.subspaceSemigap_lt_of_forall_unit_lt` phrased with existential witnesses
`b ∈ Q` satisfying `‖a - b‖ < c`. -/
theorem subspaceSemigap_lt_of_forall_unit_exists_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {c : ℝ} (hc : 0 < c)
    (h : ∀ a ∈ P, ‖a‖ = 1 → ∃ b ∈ Q, ‖a - b‖ < c) :
    subspaceSemigap P Q < c := by
  refine subspaceSemigap_lt_of_forall_unit_lt hc fun a haP ha1 ↦ ?_
  obtain ⟨b, hbQ, hlt⟩ := h a haP ha1
  exact (Metric.infDist_le_dist_of_mem hbQ).trans_lt (by simpa [dist_eq_norm] using hlt)

/-- If `subspaceSemigap P Q < c` and `subspaceSemigap P Q < 1`, every unit vector `a ∈ P` admits a
unit vector `b ∈ Q` with `‖a - b‖ < 2 * c`. -/
theorem exists_unit_mem_norm_sub_lt_of_subspaceSemigap_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P Q : Submodule ℝ E} [Q.HasOrthogonalProjection] {c : ℝ}
    (hPQ : subspaceSemigap P Q < c) (hPQ1 : subspaceSemigap P Q < 1)
    {a : E} (ha : a ∈ P) (ha1 : ‖a‖ = 1) :
    ∃ b ∈ Q, ‖b‖ = 1 ∧ ‖a - b‖ < 2 * c := by
  let p : E := Q.starProjection a
  have hpQ : p ∈ Q := Q.starProjection_apply_mem a
  have hap : ‖a - p‖ ≤ subspaceSemigap P Q := by
    simpa [p, ha1] using norm_sub_starProjection_le_subspaceSemigap_mul_norm P Q ha
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h1 : (1 : ℝ) ≤ subspaceSemigap P Q := by
      simpa [hp0, ha1] using hap
    linarith
  let b : E := ‖p‖⁻¹ • p
  have hbQ : b ∈ Q := Q.smul_mem _ hpQ
  have hppos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  have hb1 : ‖b‖ = 1 := by simp [b, norm_smul, inv_mul_cancel₀ hppos.ne']
  have hpb : ‖p - b‖ = |‖p‖ - 1| := by
    have hsub : p - b = (1 - ‖p‖⁻¹) • p := by
      simp [b, sub_smul, one_smul]
    calc
      ‖p - b‖ = |1 - ‖p‖⁻¹| * ‖p‖ := by rw [hsub, norm_smul, Real.norm_eq_abs]
      _ = |1 - ‖p‖⁻¹| * |‖p‖| := by rw [abs_of_pos hppos]
      _ = |(1 - ‖p‖⁻¹) * ‖p‖| := (abs_mul _ _).symm
      _ = |‖p‖ - 1| := by
        congr 1
        field_simp [hppos.ne']
  have hpb_le : ‖p - b‖ ≤ ‖a - p‖ := by
    rw [hpb, ← ha1]
    simpa [norm_sub_rev] using abs_norm_sub_norm_le p a
  have hab : ‖a - b‖ ≤ 2 * ‖a - p‖ := by
    calc
      ‖a - b‖ = ‖(a - p) + (p - b)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖a - p‖ + ‖p - b‖ := norm_add_le _ _
      _ ≤ ‖a - p‖ + ‖a - p‖ := by gcongr
      _ = 2 * ‖a - p‖ := by ring
  refine ⟨b, hbQ, hb1, hab.trans_lt ?_⟩
  have hap_lt : ‖a - p‖ < c := hap.trans_lt hPQ
  linarith

/-- If a linear map `L : P →ₗ[ℝ] E` satisfies `‖v - L v‖ < c` on all unit vectors `v ∈ P`,
then `subspaceSemigap (LinearMap.range L) P < c`. -/
theorem subspaceSemigap_range_lt_of_forall_unit_sub_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P : Submodule ℝ E} (L : P →ₗ[ℝ] E)
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ v : P, ‖(v : E)‖ = 1 → ‖(v : E) - L v‖ < c) :
    subspaceSemigap (LinearMap.range L) P < c := by
  refine subspaceSemigap_lt_of_forall_unit_lt hc fun u hu hu1 ↦ ?_
  obtain ⟨z, hzu⟩ := hu
  have hz0 : (z : E) ≠ 0 := by
    intro hz
    have hz' : z = 0 := Subtype.ext hz
    rw [hz', map_zero] at hzu
    rw [← hzu, norm_zero] at hu1
    norm_num at hu1
  have hzpos : 0 < ‖(z : E)‖ := norm_pos_iff.mpr hz0
  let t : ℝ := ‖(z : E)‖⁻¹
  let v : P := t • z
  have hv1 : ‖(v : E)‖ = 1 := by
    change ‖t • (z : E)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzpos)]
    exact inv_mul_cancel₀ hzpos.ne'
  have hLv : L v = t • u := by
    rw [← hzu]
    exact map_smul L t z
  have h_proj_sq : ‖u - ⟪u, (v : E)⟫ • (v : E)‖ ^ 2 = 1 - ⟪(v : E), u⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm (v : E) u,
      Real.norm_eq_abs, hu1, hv1, mul_one, sq_abs]
    ring
  have h_min_sq : 1 - ⟪(v : E), u⟫ ^ 2 ≤ ‖(v : E) - L v‖ ^ 2 := by
    rw [hLv, norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, hv1, hu1]
    have hsq : 1 - ⟪(v : E), u⟫ ^ 2 ≤
        1 ^ 2 - 2 * (t * ⟪(v : E), u⟫) + (|t| * 1) ^ 2 := by
      have habs : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [sq_nonneg (t - ⟪(v : E), u⟫), habs]
    linarith
  have h_lt_c : ‖u - ⟪u, (v : E)⟫ • (v : E)‖ < c := by
    have hsq_lt : ‖u - ⟪u, (v : E)⟫ • (v : E)‖ ^ 2 < c ^ 2 := by
      calc
        ‖u - ⟪u, (v : E)⟫ • (v : E)‖ ^ 2
            = 1 - ⟪(v : E), u⟫ ^ 2 := h_proj_sq
        _ ≤ ‖(v : E) - L v‖ ^ 2 := h_min_sq
        _ < c ^ 2 := by
          have h0 : 0 ≤ ‖(v : E) - L v‖ := norm_nonneg _
          nlinarith [hbound v hv1]
    nlinarith [norm_nonneg (u - ⟪u, (v : E)⟫ • (v : E))]
  have hmem : ⟪u, (v : E)⟫ • (v : E) ∈ P := P.smul_mem _ v.property
  exact (Metric.infDist_le_dist_of_mem hmem).trans_lt (by simpa [dist_eq_norm] using h_lt_c)

end InnerProduct

end SubspaceSemigap

/-! ### Tangent cone coincidence and tangent continuity -/

section TangentContinuity

/-- Sequential ε-δ characterization of membership in the tangent cone `tangentConeAt ℝ s x`. -/
theorem mem_tangentConeAt_iff_forall_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x v : E} :
    v ∈ tangentConeAt ℝ s x ↔
      ∀ ε > 0, ∃ (c : ℝ) (y : E), y ∈ s ∧ ‖y - x‖ < ε ∧ ‖c • (y - x) - v‖ < ε := by
  constructor
  · intro hv ε hε
    rw [mem_tangentConeAt_iff_exists_seq] at hv
    obtain ⟨c, d, hd0, hds, hcd⟩ := hv
    have hd_lt : ∀ᶠ k in atTop, ‖d k‖ < ε := by
      simpa [dist_zero_right] using Metric.tendsto_nhds.1 hd0 ε hε
    have hcd_lt : ∀ᶠ k in atTop, ‖c k • d k - v‖ < ε := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hcd ε hε
    obtain ⟨k, hds_k, hd_k, hcd_k⟩ := (hds.and (hd_lt.and hcd_lt)).exists
    refine ⟨c k, x + d k, hds_k, ?_, ?_⟩
    · simpa [add_sub_cancel_left] using hd_k
    · simpa [add_sub_cancel_left] using hcd_k
  · intro h
    rw [mem_tangentConeAt_iff_exists_seq]
    have hseq : ∀ k : ℕ, ∃ (c : ℝ) (y : E),
        y ∈ s ∧ ‖y - x‖ < 1 / ((k : ℝ) + 1) ∧ ‖c • (y - x) - v‖ < 1 / ((k : ℝ) + 1) :=
      fun k ↦ h (1 / ((k : ℝ) + 1)) (by positivity)
    choose c y hys hyd hcd using hseq
    refine ⟨c, fun k ↦ y k - x, ?_, Eventually.of_forall fun k ↦ by simpa using hys k, ?_⟩
    · refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [sub_zero] using (hyd k).le
    · refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      exact squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hcd k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat

/-- For a `C^r` (`1 ≤ r`) embedded submanifold `M ⊆ EuclideanSpace ℝ (Fin n)`, the tangent cone
`tangentConeAt ℝ M y` at any `y ∈ M` coincides with the linear subspace
`Manifold.euclideanTangentSubspace M y`. -/
theorem tangentConeAt_eq_euclideanTangentSubspace {n d : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r d M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ M) :
    tangentConeAt ℝ M y = (euclideanTangentSubspace M y : Set (EuclideanSpace ℝ (Fin n))) := by
  refine Subset.antisymm (tangentConeAt_subset_euclideanTangentSubspace M y) fun w hw ↦ ?_
  obtain ⟨e, hysrc, hslice, he, hesymm⟩ := ((isEmbeddedSubmanifold_def _ _ _ _).1 hM).2 y hy
  rw [← range_fderiv_sliceParam_eq_euclideanTangentSubspace hr hysrc hy hslice he hesymm] at hw
  obtain ⟨v, rfl⟩ := hw
  let k := Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d
  let g : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u, 0)
  let U₁ : Set (Fin d → ℝ) := (fun u : Fin d → ℝ ↦ (u, (0 : Fin k → ℝ))) ⁻¹' e.target
  have hU₁_open : IsOpen U₁ :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hy_eq : ((e y).1, (0 : Fin k → ℝ)) = e y := hslice.mk_fst_zero_eq hysrc hy
  have hyU₁ : (e y).1 ∈ U₁ := by
    change ((e y).1, (0 : Fin k → ℝ)) ∈ e.target
    rw [hy_eq]
    exact e.map_source hysrc
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hesd : DifferentiableAt ℝ e.symm (e y) :=
    ((contMDiffOn_iff_contDiffOn.1 hesymm).contDiffAt
      (e.open_target.mem_nhds (e.map_source hysrc))).differentiableAt hr0
  have hg_diff : DifferentiableAt ℝ g (e y).1 := by
    have hcomp : g = e.symm ∘ fun u : Fin d → ℝ ↦ (u, (0 : Fin k → ℝ)) := rfl
    rw [hcomp]
    have hesd' : DifferentiableAt ℝ e.symm ((e y).1, (0 : Fin k → ℝ)) := by rwa [hy_eq]
    exact hesd'.comp (e y).1 (differentiableAt_id.prodMk (differentiableAt_const 0))
  have htc : MapsTo (fderiv ℝ g (e y).1) (tangentConeAt ℝ U₁ (e y).1)
      (tangentConeAt ℝ (g '' U₁) (g (e y).1)) :=
    hg_diff.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone
  have hvU₁ : v ∈ tangentConeAt ℝ U₁ (e y).1 := by
    rw [tangentConeAt_of_mem_nhds (hU₁_open.mem_nhds hyU₁)]
    exact mem_univ v
  have hmaps : g '' U₁ ⊆ M := by
    rintro _ ⟨u, hu, rfl⟩
    exact hslice.symm_mk_zero_mem hu
  have hgy : g (e y).1 = y := by
    change e.symm ((e y).1, 0) = y
    rw [hy_eq, e.left_inv hysrc]
  have hmem := htc hvU₁
  rw [hgy] at hmem
  exact tangentConeAt_mono hmaps hmem

/-- Continuity of the tangent subspace `y ↦ euclideanTangentSubspace M y` along a `C^r` (`1 ≤ r`)
embedded submanifold `M ⊆ EuclideanSpace ℝ (Fin n)` in both directions of
`Manifold.subspaceSemigap`. -/
theorem exists_pos_forall_mem_ball_subspaceSemigap_lt {n d : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r d M)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ M) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ y ∈ M, ‖y - y₀‖ < ρ →
      subspaceSemigap (euclideanTangentSubspace M y) (euclideanTangentSubspace M y₀) < η ∧
      subspaceSemigap (euclideanTangentSubspace M y₀) (euclideanTangentSubspace M y) < η := by
  obtain ⟨e, hy₀src, hslice, he, hesymm⟩ := ((isEmbeddedSubmanifold_def _ _ _ _).1 hM).2 y₀ hy₀
  let k := Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d
  let inl : (Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) × (Fin k → ℝ)) :=
    ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin k → ℝ)
  let A : EuclideanSpace ℝ (Fin n) → ((Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun y ↦ (fderiv ℝ e.symm ((e y).1, 0)).comp inl
  have hAy_eq : ∀ y ∈ M, y ∈ e.source →
      A y = fderiv ℝ (fun u : Fin d → ℝ ↦ e.symm (u, 0)) (e y).1 := fun y hy hysrc ↦ by
    dsimp only [A]
    rw [hslice.mk_fst_zero_eq hysrc hy, sliceParam_fderiv hr hysrc hy hslice hesymm]
  have hA0_eq : A y₀ = fderiv ℝ (fun u : Fin d → ℝ ↦ e.symm (u, 0)) (e y₀).1 :=
    hAy_eq y₀ hy₀ hy₀src
  have hA0_inj : Function.Injective (A y₀) := by
    rw [hA0_eq]
    exact injective_fderiv_sliceParam hr hy₀src hy₀ hslice he hesymm
  obtain ⟨K, hKpos, hKanti⟩ := (A y₀).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hA0_inj)
  let c : ℝ := (K : ℝ)⁻¹
  have hcpos : 0 < c := inv_pos.mpr (NNReal.coe_pos.mpr hKpos)
  have hlow0 : ∀ v : Fin d → ℝ, c * ‖v‖ ≤ ‖A y₀ v‖ := fun v ↦ by
    have h1 : dist v 0 ≤ (K : ℝ) * dist (A y₀ v) (A y₀ 0) :=
      hKanti.le_mul_dist v 0
    rw [dist_zero_right, map_zero, dist_zero_right] at h1
    exact (inv_mul_le_iff₀ (NNReal.coe_pos.mpr hKpos)).2 h1
  have hcontA : ContinuousAt A y₀ := by
    have he_cont : ContinuousAt (fun y ↦ ((e y).1, (0 : Fin k → ℝ))) y₀ :=
      (continuous_fst.continuousAt.comp (e.continuousAt hy₀src)).prodMk continuousAt_const
    have h_fderiv_cont : ContinuousAt (fderiv ℝ e.symm) ((e y₀).1, (0 : Fin k → ℝ)) := by
      have hcd : ContDiffAt ℝ 1 e.symm (e y₀) :=
        ((contMDiffOn_iff_contDiffOn.1 hesymm).of_le hr).contDiffAt
          (e.open_target.mem_nhds (e.map_source hy₀src))
      have hca := hcd.continuousAt_fderiv one_ne_zero
      rwa [← hslice.mk_fst_zero_eq hy₀src hy₀] at hca
    have hcomp_cont : ContinuousAt
        (fun L : ((Fin d → ℝ) × (Fin k → ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L.comp inl)
        (fderiv ℝ e.symm ((e y₀).1, (0 : Fin k → ℝ))) :=
      ((ContinuousLinearMap.compL ℝ (Fin d → ℝ) ((Fin d → ℝ) × (Fin k → ℝ))
        (EuclideanSpace ℝ (Fin n))).flip inl).continuous.continuousAt
    exact hcomp_cont.comp (x := y₀) (h_fderiv_cont.comp (x := y₀) he_cont)
  let ε : ℝ := min (c / 2) (η * c / 2)
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  have h_ev : ∀ᶠ y in 𝓝 y₀, y ∈ e.source ∧ ‖A y - A y₀‖ < ε := by
    refine Filter.Eventually.and (e.open_source.mem_nhds hy₀src) ?_
    simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hcontA ε hεpos
  obtain ⟨ρ, hρpos, hρ⟩ := Metric.mem_nhds_iff.1 h_ev
  refine ⟨ρ, hρpos, fun y hy hdist ↦ ?_⟩
  obtain ⟨hysrc, hAdist⟩ := hρ (by simpa [Metric.mem_ball, dist_eq_norm] using hdist)
  have hA_lt_c2 : ‖A y - A y₀‖ < c / 2 := hAdist.trans_le (min_le_left _ _)
  have hA_lt_ηc : ‖A y - A y₀‖ < η * c / 2 := hAdist.trans_le (min_le_right _ _)
  have hlow_y : ∀ v : Fin d → ℝ, (c / 2) * ‖v‖ ≤ ‖A y v‖ := fun v ↦ by
    have htri : ‖A y₀ v‖ ≤ ‖A y v‖ + ‖A y₀ v - A y v‖ := by
      simpa only [add_sub_cancel] using norm_add_le (A y v) (A y₀ v - A y v)
    have hrev : ‖A y₀ v - A y v‖ = ‖(A y - A y₀) v‖ := norm_sub_rev (A y₀ v) (A y v)
    have h2 : ‖(A y - A y₀) v‖ ≤ (c / 2) * ‖v‖ :=
      ((A y - A y₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right hA_lt_c2.le (norm_nonneg v))
    linarith [hlow0 v]
  constructor
  · refine subspaceSemigap_lt_of_forall_unit_exists_lt hη fun u hu hu1 ↦ ?_
    rw [← range_fderiv_sliceParam_eq_euclideanTangentSubspace hr hysrc hy hslice he hesymm,
      ← hAy_eq y hy hysrc] at hu
    obtain ⟨v, rfl⟩ := hu
    have hv_le : ‖v‖ ≤ 2 / c := by
      have hv1 : (c / 2) * ‖v‖ ≤ 1 := (hlow_y v).trans_eq hu1
      rw [le_div_iff₀ hcpos]
      linarith
    have hw_mem : A y₀ v ∈ euclideanTangentSubspace M y₀ := by
      rw [hA0_eq]
      exact fderiv_sliceParam_mem_euclideanTangentSubspace hr hy₀src hy₀ hslice he hesymm v
    refine ⟨A y₀ v, hw_mem, ?_⟩
    calc
      ‖A y v - A y₀ v‖ = ‖(A y - A y₀) v‖ := rfl
      _ ≤ ‖A y - A y₀‖ * ‖v‖ := (A y - A y₀).le_opNorm v
      _ ≤ ‖A y - A y₀‖ * (2 / c) := by gcongr
      _ < (η * c / 2) * (2 / c) := by gcongr
      _ = η := by field_simp [hcpos.ne']
  · refine subspaceSemigap_lt_of_forall_unit_exists_lt hη fun u₀ hu₀ hu₀1 ↦ ?_
    rw [← range_fderiv_sliceParam_eq_euclideanTangentSubspace hr hy₀src hy₀ hslice he hesymm,
      ← hA0_eq] at hu₀
    obtain ⟨v, rfl⟩ := hu₀
    have hv_le : ‖v‖ ≤ 1 / c := by
      have hv1 : c * ‖v‖ ≤ 1 := (hlow0 v).trans_eq hu₀1
      rwa [le_div_iff₀ hcpos, mul_comm]
    have hw_mem : A y v ∈ euclideanTangentSubspace M y := by
      rw [hAy_eq y hy hysrc]
      exact fderiv_sliceParam_mem_euclideanTangentSubspace hr hysrc hy hslice he hesymm v
    refine ⟨A y v, hw_mem, ?_⟩
    calc
      ‖A y₀ v - A y v‖ = ‖(A y - A y₀) v‖ := by
        rw [norm_sub_rev]
        rfl
      _ ≤ ‖A y - A y₀‖ * ‖v‖ := (A y - A y₀).le_opNorm v
      _ ≤ ‖A y - A y₀‖ * (1 / c) := by gcongr
      _ < (η * c / 2) * (1 / c) := by gcongr
      _ = η / 2 := by field_simp [hcpos.ne']
      _ < η := half_lt_self hη

end TangentContinuity

/-! ### Local star-shaped neighborhoods, connectedness, and simple connectivity -/

section LocalTopology

/-- Every `C^r` embedded submanifold is locally path-connected in its subspace topology. -/
theorem IsEmbeddedSubmanifold.locallyPathConnectedSpace {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {r : ℕ∞ω} {d : ℕ} {Z : Set M}
    (hZ : IsEmbeddedSubmanifold I r d Z) :
    LocallyPathConnectedSpace Z := by
  obtain ⟨C, -, -⟩ := hZ.exists_inducedManifold
  exact 𝓘(ℝ, Fin d → ℝ).locallyPathConnectedSpace_of_chartedSpace Z

/-- Around every point `x ∈ M` of a `C^r` (`1 ≤ r`) embedded submanifold
`M ⊆ EuclideanSpace ℝ (Fin n)`, all sufficiently small Euclidean ball intersections
`Metric.ball x r₀ ∩ M` (`r₀ ∈ Set.Ioc 0 q`) are connected, simply connected, and locally
path-connected. -/
theorem exists_ball_inter_isConnected_isSimplyConnected {n d : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r d M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ M) :
    ∃ q > 0, ∀ r₀ ∈ Set.Ioc 0 q,
      IsConnected (Metric.ball x r₀ ∩ M) ∧
      SimplyConnectedSpace ↥(Metric.ball x r₀ ∩ M) ∧
      LocallyPathConnectedSpace ↥(Metric.ball x r₀ ∩ M) := by
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨U, hUopen, hUM⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1
      hM.isDiscrete_of_dim_zero x hx
    have hxU : x ∈ U := by
      have : x ∈ U ∩ M := by rw [hUM]; exact mem_singleton x
      exact this.1
    obtain ⟨q, hqpos, hqU⟩ := Metric.isOpen_iff.1 hUopen x hxU
    refine ⟨q, hqpos, fun r₀ hr₀ ↦ ?_⟩
    have hball_eq : Metric.ball x r₀ ∩ M = {x} := by
      refine Subset.antisymm ?_ ?_
      · intro y ⟨hyball, hyM⟩
        have hyU : y ∈ U := hqU (Metric.ball_subset_ball hr₀.2 hyball)
        have hyUM : y ∈ U ∩ M := ⟨hyU, hyM⟩
        rwa [hUM] at hyUM
      · intro y hy
        rw [mem_singleton_iff.1 hy]
        exact ⟨Metric.mem_ball_self hr₀.1, hx⟩
    have hhomeo : Unit ≃ₜ ↥(Metric.ball x r₀ ∩ M) :=
      { toFun := fun _ ↦ ⟨x, by rw [hball_eq]; exact mem_singleton x⟩
        invFun := fun _ ↦ ()
        left_inv := fun u ↦ Subsingleton.elim _ u
        right_inv := fun y ↦ by
          have hyx : y.val = x := by simpa [hball_eq] using y.property
          exact Subtype.ext hyx.symm
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    have hunit_sc : SimplyConnectedSpace Unit :=
      SimplyConnectedSpace.ofContractible Unit
    have hunit_lpc : LocallyPathConnectedSpace Unit :=
      (Homeomorph.Set.univ Unit).locallyPathConnectedSpace
    exact ⟨by rw [hball_eq]; exact isConnected_singleton,
      hhomeo.symm.toHomotopyEquiv.simplyConnectedSpace,
      hhomeo.locallyPathConnectedSpace⟩
  · obtain ⟨e, hxsrc, hslice, he, hesymm⟩ := ((isEmbeddedSubmanifold_def _ _ _ _).1 hM).2 x hx
    let k := Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d
    let u₀ : Fin d → ℝ := (e x).1
    have hux : (u₀, (0 : Fin k → ℝ)) = e x := hslice.mk_fst_zero_eq hxsrc hx
    have hux_mem : (u₀, (0 : Fin k → ℝ)) ∈ e.target := hux ▸ e.map_source hxsrc
    obtain ⟨U₁, U₂, hU₁open, hU₂open, hu₀U₁, h0U₂, hUprod⟩ :=
      isOpen_prod_iff.1 e.open_target u₀ (0 : Fin k → ℝ) hux_mem
    obtain ⟨δ₀, hδ₀pos, hδ₀sub⟩ := Metric.isOpen_iff.1 hU₁open u₀ hu₀U₁
    let g : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) := fun v ↦ e.symm (u₀ + v, 0)
    have hg0 : g 0 = x := by
      change e.symm (u₀ + 0, 0) = x
      rw [add_zero, hux, e.left_inv hxsrc]
    have hg_mem_target : ∀ v ∈ Metric.ball (0 : Fin d → ℝ) δ₀,
        (u₀ + v, (0 : Fin k → ℝ)) ∈ e.target := fun v hv ↦ by
      refine hUprod ⟨hδ₀sub ?_, h0U₂⟩
      simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hesymm_cd : ContDiffOn ℝ 1 e.symm e.target :=
      (contMDiffOn_iff_contDiffOn.1 hesymm).of_le hr
    have hg_cd_ball : ContDiffOn ℝ 1 g (Metric.ball (0 : Fin d → ℝ) δ₀) := by
      have hadd_cd : ContDiffOn ℝ 1 (fun v : Fin d → ℝ ↦ (u₀ + v, (0 : Fin k → ℝ)))
          (Metric.ball 0 δ₀) :=
        ((contDiff_const.add contDiff_id).prodMk contDiff_const).contDiffOn
      exact hesymm_cd.comp hadd_cd hg_mem_target
    have hg_cd_0 : ContDiffAt ℝ 1 g 0 :=
      hg_cd_ball.contDiffAt (Metric.ball_mem_nhds 0 hδ₀pos)
    have hfderiv_g0 : fderiv ℝ g 0 = fderiv ℝ (fun u : Fin d → ℝ ↦ e.symm (u, 0)) u₀ := by
      have htrans : g = (fun u : Fin d → ℝ ↦ e.symm (u, 0)) ∘ (fun v ↦ u₀ + v) := rfl
      have h_cd_u0 : DifferentiableAt ℝ (fun u : Fin d → ℝ ↦ e.symm (u, 0)) u₀ := by
        have hcd := ((hesymm_cd.contDiffAt (e.open_target.mem_nhds hux_mem)).comp u₀
          (contDiff_id.prodMk contDiff_const).contDiffAt)
        exact hcd.differentiableAt one_ne_zero
      have h_at_zero : HasFDerivAt (fun u : Fin d → ℝ ↦ e.symm (u, 0))
          (fderiv ℝ (fun u : Fin d → ℝ ↦ e.symm (u, 0)) u₀) (u₀ + 0) := by
        rw [add_zero]
        exact h_cd_u0.hasFDerivAt
      have hadd : HasFDerivAt (fun v : Fin d → ℝ ↦ u₀ + v)
          (ContinuousLinearMap.id ℝ (Fin d → ℝ)) 0 :=
        (hasFDerivAt_id (0 : Fin d → ℝ)).const_add u₀
      rw [htrans]
      exact (h_at_zero.comp 0 hadd).fderiv
    have hg0_inj : Function.Injective (fderiv ℝ g 0) := by
      rw [hfderiv_g0]
      exact injective_fderiv_sliceParam hr hxsrc hx hslice he hesymm
    obtain ⟨K, hKpos, hKanti⟩ := (fderiv ℝ g 0).toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 hg0_inj)
    let c : ℝ := (K : ℝ)⁻¹
    have hcpos : 0 < c := inv_pos.mpr (NNReal.coe_pos.mpr hKpos)
    have hlow : ∀ w : Fin d → ℝ, c * ‖w‖ ≤ ‖fderiv ℝ g 0 w‖ := fun w ↦ by
      have h1 : dist w 0 ≤ (K : ℝ) * dist (fderiv ℝ g 0 w) (fderiv ℝ g 0 0) :=
        hKanti.le_mul_dist w 0
      rw [dist_zero_right, map_zero, dist_zero_right] at h1
      exact (inv_mul_le_iff₀ (NNReal.coe_pos.mpr hKpos)).2 h1
    have hcont_Dg : ContinuousAt (fderiv ℝ g) 0 := hg_cd_0.continuousAt_fderiv one_ne_zero
    have h_ev : ∀ᶠ w in 𝓝 (0 : Fin d → ℝ),
        w ∈ Metric.ball 0 δ₀ ∧ ‖fderiv ℝ g w - fderiv ℝ g 0‖ < c / 4 := by
      refine Filter.Eventually.and (Metric.ball_mem_nhds 0 hδ₀pos) ?_
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hcont_Dg (c / 4) (by positivity)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.1 h_ev
    have hg_diff_ball : ∀ w ∈ Metric.ball (0 : Fin d → ℝ) δ₀,
        HasFDerivAt g (fderiv ℝ g w) w := fun w hw ↦
      ((hg_cd_ball.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hg_radial_mono : ∀ ⦃v : Fin d → ℝ⦄, v ∈ Metric.ball 0 δ →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 → ‖g (t • v) - x‖ ≤ ‖g v - x‖ := by
      intro v hv t ht
      rcases eq_or_ne v 0 with rfl | hv0
      · simp
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp
      have hball_sub : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • v ∈ Metric.ball (0 : Fin d → ℝ) δ := by
        intro s hs
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        have hvnorm : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
        calc
          s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
          _ = ‖v‖ := one_mul _
          _ < δ := hvnorm
      have hmvt : ∀ w ∈ Metric.ball (0 : Fin d → ℝ) δ,
          ‖g w - g 0 - (fderiv ℝ g 0) (w - 0)‖ ≤ (c / 4) * ‖w - 0‖ := fun w hw ↦
        (convex_ball (0 : Fin d → ℝ) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
          (fun z hz ↦ (hg_diff_ball z (hδ hz).1).hasFDerivWithinAt)
          (fun z hz ↦ (hδ hz).2.le) (Metric.mem_ball_self hδpos) hw
      let φ : ℝ → ℝ := fun s ↦ ‖g (s • v) - x‖ ^ 2
      have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
        intro s hs
        have hsδ : s • v ∈ Metric.ball (0 : Fin d → ℝ) δ₀ := (hδ (hball_sub s hs)).1
        have hg_cont : ContinuousAt g (s • v) := (hg_diff_ball (s • v) hsδ).continuousAt
        have hsmul : ContinuousAt (fun τ : ℝ ↦ τ • v) s := continuousAt_id.smul continuousAt_const
        exact (((hg_cont.comp (x := s) hsmul).sub continuousAt_const).norm.pow 2).continuousWithinAt
      have hφ_deriv : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1),
          HasDerivWithinAt φ (2 * ⟪g (s • v) - x, fderiv ℝ g (s • v) v⟫)
            (interior (Set.Icc 0 1)) s := by
        intro s hs
        rw [interior_Icc] at hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
        have hsδ : s • v ∈ Metric.ball (0 : Fin d → ℝ) δ := hball_sub s hsIcc
        have hline : HasDerivAt (fun τ : ℝ ↦ τ • v) v s := by
          simpa using (hasDerivAt_id s).smul_const v
        have hgx : HasFDerivAt (fun y ↦ g y - x) (fderiv ℝ g (s • v)) (s • v) :=
          (hg_diff_ball (s • v) (hδ hsδ).1).sub_const x
        exact (hgx.comp_hasDerivAt s hline).norm_sq.hasDerivWithinAt
      have hφ_pos : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1),
          0 < 2 * ⟪g (s • v) - x, fderiv ℝ g (s • v) v⟫ := by
        intro s hs
        rw [interior_Icc] at hs
        have hs_pos : 0 < s := hs.1
        have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
        have hsδ : s • v ∈ Metric.ball (0 : Fin d → ℝ) δ := hball_sub s hsIcc
        let u₀' := fderiv ℝ g 0 v
        have hu₀'_pos : 0 < ‖u₀'‖ := by
          have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          exact lt_of_lt_of_le (mul_pos hcpos hvpos) (hlow v)
        have hv_bound : (c / 4) * ‖v‖ ≤ ‖u₀'‖ / 4 := by
          have := hlow v
          linarith
        let r₁ : EuclideanSpace ℝ (Fin n) := (g (s • v) - x) - s • u₀'
        let r₂ : EuclideanSpace ℝ (Fin n) := fderiv ℝ g (s • v) v - u₀'
        have hr₁_le : ‖r₁‖ ≤ s * (‖u₀'‖ / 4) := by
          have hm := hmvt (s • v) hsδ
          rw [hg0, sub_zero, map_smul] at hm
          have hnorm : ‖s • v‖ = s * ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_pos.le]
          rw [hnorm] at hm
          calc
            ‖r₁‖ ≤ (c / 4) * (s * ‖v‖) := hm
            _ = s * ((c / 4) * ‖v‖) := by ring
            _ ≤ s * (‖u₀'‖ / 4) := mul_le_mul_of_nonneg_left hv_bound hs_pos.le
        have hr₂_le : ‖r₂‖ ≤ ‖u₀'‖ / 4 := by
          calc
            ‖r₂‖ = ‖(fderiv ℝ g (s • v) - fderiv ℝ g 0) v‖ := rfl
            _ ≤ ‖fderiv ℝ g (s • v) - fderiv ℝ g 0‖ * ‖v‖ :=
              (fderiv ℝ g (s • v) - fderiv ℝ g 0).le_opNorm v
            _ ≤ (c / 4) * ‖v‖ := mul_le_mul_of_nonneg_right (hδ hsδ).2.le (norm_nonneg v)
            _ ≤ ‖u₀'‖ / 4 := hv_bound
        have hg_eq : g (s • v) - x = s • u₀' + r₁ := by simp [r₁]
        have hdg_eq : fderiv ℝ g (s • v) v = u₀' + r₂ := by simp [r₂]
        have hinner_exp : ⟪g (s • v) - x, fderiv ℝ g (s • v) v⟫ =
            s * ‖u₀'‖ ^ 2 + s * ⟪u₀', r₂⟫ + ⟪r₁, u₀'⟫ + ⟪r₁, r₂⟫ := by
          rw [hg_eq, hdg_eq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
          ring
        have hc1 : |⟪u₀', r₂⟫| ≤ ‖u₀'‖ ^ 2 / 4 := by
          calc
            |⟪u₀', r₂⟫| ≤ ‖u₀'‖ * ‖r₂‖ := abs_real_inner_le_norm u₀' r₂
            _ ≤ ‖u₀'‖ * (‖u₀'‖ / 4) := mul_le_mul_of_nonneg_left hr₂_le (norm_nonneg u₀')
            _ = ‖u₀'‖ ^ 2 / 4 := by ring
        have hc2 : |⟪r₁, u₀'⟫| ≤ s * (‖u₀'‖ ^ 2 / 4) := by
          calc
            |⟪r₁, u₀'⟫| ≤ ‖r₁‖ * ‖u₀'‖ := abs_real_inner_le_norm r₁ u₀'
            _ ≤ s * (‖u₀'‖ / 4) * ‖u₀'‖ := mul_le_mul_of_nonneg_right hr₁_le (norm_nonneg u₀')
            _ = s * (‖u₀'‖ ^ 2 / 4) := by ring
        have hc3 : |⟪r₁, r₂⟫| ≤ s * (‖u₀'‖ ^ 2 / 16) := by
          calc
            |⟪r₁, r₂⟫| ≤ ‖r₁‖ * ‖r₂‖ := abs_real_inner_le_norm r₁ r₂
            _ ≤ s * (‖u₀'‖ / 4) * (‖u₀'‖ / 4) :=
              mul_le_mul hr₁_le hr₂_le (norm_nonneg r₂) (by positivity)
            _ = s * (‖u₀'‖ ^ 2 / 16) := by ring
        have hlo : (7 / 16 : ℝ) * s * ‖u₀'‖ ^ 2 ≤ ⟪g (s • v) - x, fderiv ℝ g (s • v) v⟫ := by
          have hb1 := (abs_le.1 hc1).1
          have hb2 := (abs_le.1 hc2).1
          have hb3 := (abs_le.1 hc3).1
          nlinarith [hs_pos]
        have hpos_lhs : 0 < (7 / 16 : ℝ) * s * ‖u₀'‖ ^ 2 := by positivity
        linarith
      have hstrict : StrictMonoOn φ (Set.Icc 0 1) :=
        strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) hφ_cont hφ_deriv hφ_pos
      have hlt_sq : φ t < φ 1 := hstrict ht (right_mem_Icc.2 zero_le_one) ht1
      dsimp only [φ] at hlt_sq
      rw [one_smul] at hlt_sq
      nlinarith [norm_nonneg (g (t • v) - x), norm_nonneg (g v - x)]
    let W : Set (EuclideanSpace ℝ (Fin n)) := e.source ∩ e ⁻¹' (Metric.ball u₀ δ ×ˢ U₂)
    have hWopen : IsOpen W := e.isOpen_inter_preimage (Metric.isOpen_ball.prod hU₂open)
    have hxW : x ∈ W :=
      ⟨hxsrc, by rw [mem_preimage, ← hux]; exact ⟨Metric.mem_ball_self hδpos, h0U₂⟩⟩
    obtain ⟨q, hqpos, hq⟩ := Metric.isOpen_iff.1 hWopen x hxW
    refine ⟨q, hqpos, fun r₀ hr₀ ↦ ?_⟩
    let S : Set (Fin d → ℝ) := {v ∈ Metric.ball 0 δ | ‖g v - x‖ < r₀}
    have h0S : (0 : Fin d → ℝ) ∈ S := by
      refine ⟨Metric.mem_ball_self hδpos, ?_⟩
      rw [hg0, sub_self, norm_zero]
      exact hr₀.1
    have hSopen : IsOpen S := by
      refine isOpen_iff_mem_nhds.2 fun v hv ↦ ?_
      have hvδ₀ : v ∈ Metric.ball (0 : Fin d → ℝ) δ₀ := (hδ hv.1).1
      have hg_cont : ContinuousAt g v := (hg_diff_ball v hvδ₀).continuousAt
      have hnorm_cont : ContinuousAt (fun w ↦ ‖g w - x‖) v := (hg_cont.sub continuousAt_const).norm
      have hpre : (fun w ↦ ‖g w - x‖) ⁻¹' Set.Iio r₀ ∈ 𝓝 v :=
        hnorm_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hv.2)
      exact Filter.mem_of_superset (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hv.1) hpre)
        fun w hw ↦ ⟨hw.1, hw.2⟩
    have hstar : StarConvex ℝ (0 : Fin d → ℝ) S := by
      intro v hv a b ha hb hab
      rw [smul_zero, zero_add]
      have hb1 : b ≤ 1 := by linarith
      refine ⟨?_, (hg_radial_mono hv.1 ⟨hb, hb1⟩).trans_lt hv.2⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      have hvnorm : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv.1
      calc
        b * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hb1 (norm_nonneg v)
        _ = ‖v‖ := one_mul _
        _ < δ := hvnorm
    have he_inv_mem : ∀ y ∈ Metric.ball x r₀ ∩ M, (e y).1 - u₀ ∈ S := by
      intro y hy
      have hyW : y ∈ W := hq (Metric.ball_subset_ball hr₀.2 hy.1)
      have hysrc : y ∈ e.source := hyW.1
      have hy_fst : (e y).1 ∈ Metric.ball u₀ δ := hyW.2.1
      have hy_snd : (e y).2 = 0 := ((hslice.mem_iff hysrc).1 hy.2).2
      have hpair : ((e y).1, (0 : Fin k → ℝ)) = e y := Prod.ext rfl hy_snd.symm
      have hgy_eq : g ((e y).1 - u₀) = y := by
        change e.symm (u₀ + ((e y).1 - u₀), 0) = y
        rw [add_sub_cancel, hpair, e.left_inv hysrc]
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_ball, dist_eq_norm] using hy_fst
      · rw [hgy_eq]
        simpa [Metric.mem_ball, dist_eq_norm] using hy.1
    have heS : ↥S ≃ₜ ↥(Metric.ball x r₀ ∩ M) :=
      { toFun := fun v ↦
          ⟨g v.val, by simpa [Metric.mem_ball, dist_eq_norm] using v.property.2,
            hslice.symm_mk_zero_mem (hg_mem_target v.val (hδ v.property.1).1)⟩
        invFun := fun y ↦ ⟨(e y.val).1 - u₀, he_inv_mem y.val y.property⟩
        left_inv := fun v ↦ by
          ext : 1
          have htgt : (u₀ + v.val, (0 : Fin k → ℝ)) ∈ e.target :=
              hg_mem_target v.val (hδ v.property.1).1
          change (e (e.symm (u₀ + v.val, 0))).1 - u₀ = v.val
          rw [e.right_inv htgt]
          simp
        right_inv := fun y ↦ by
          ext : 1
          have hyW : y.val ∈ W := hq (Metric.ball_subset_ball hr₀.2 y.property.1)
          have hysrc : y.val ∈ e.source := hyW.1
          have hy_snd : (e y.val).2 = 0 := ((hslice.mem_iff hysrc).1 y.property.2).2
          have hpair : ((e y.val).1, (0 : Fin k → ℝ)) = e y.val := Prod.ext rfl hy_snd.symm
          change e.symm (u₀ + ((e y.val).1 - u₀), 0) = y.val
          rw [add_sub_cancel, hpair, e.left_inv hysrc]
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          refine continuous_iff_continuousAt.2 fun v ↦ ?_
          exact (hg_diff_ball v.val (hδ v.property.1).1).continuousAt.comp continuousAt_subtypeVal
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          refine continuous_iff_continuousAt.2 fun y ↦ ?_
          have hysrc : y.val ∈ e.source := (hq (Metric.ball_subset_ball hr₀.2 y.property.1)).1
          exact (continuous_fst.continuousAt.comp (x := y)
            ((e.continuousAt hysrc).comp continuousAt_subtypeVal)).sub continuousAt_const }
    have hconnS : IsConnected S := (hstar.isPathConnected h0S).isConnected
    have hconn_space : ConnectedSpace ↥S := isConnected_iff_connectedSpace.1 hconnS
    have hscS : IsSimplyConnected S := StarConvex.isSimplyConnected hstar ⟨0, h0S⟩
    have hsc_space : SimplyConnectedSpace ↥S := hscS.simplyConnectedSpace
    have hlpc_space : LocallyPathConnectedSpace ↥S := hSopen.locallyPathConnectedSpace
    exact ⟨isConnected_iff_connectedSpace.2 (heS.connectedSpace_iff.1 hconn_space),
      heS.symm.toHomotopyEquiv.simplyConnectedSpace,
      heS.locallyPathConnectedSpace⟩

end LocalTopology

/-! ### Nontrivial witnesses -/

section Witnesses

/-- Positive orthogonal witness: the horizontal and vertical coordinate lines in
`EuclideanSpace ℝ (Fin 2)` have `subspaceSemigap = 1`. -/
theorem subspaceSemigap_coordLine_perp :
    subspaceSemigap
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})
      (Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let L₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let L₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
  refine le_antisymm (subspaceSemigap_le_one L₀ L₁) ?_
  have he₀_mem : e₀ ∈ L₀ := Submodule.subset_span (mem_singleton e₀)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hle : Metric.infDist e₀ (L₁ : Set (EuclideanSpace ℝ (Fin 2))) ≤ subspaceSemigap L₀ L₁ := by
    simpa [he₀_norm] using infDist_le_subspaceSemigap_mul_norm L₀ L₁ he₀_mem
  have h1 : 1 ≤ Metric.infDist e₀ (L₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine (Metric.le_infDist ⟨0, L₁.zero_mem⟩).2 fun y hy ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [dist_eq_norm]
    have hinner : ⟪e₀, e₁⟫ = 0 := by
      simp [e₀, e₁, PiLp.inner_apply]
    have hsq : 1 ≤ ‖e₀ - c • e₁‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hinner, he₀_norm]
      have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
      rw [he₁_norm]
      nlinarith [sq_nonneg (|c|)]
    nlinarith [norm_nonneg (e₀ - c • e₁)]
  exact h1.trans hle

/-- Zero self-gap witness: any coordinate line in `EuclideanSpace ℝ (Fin 2)` has
`subspaceSemigap L₀ L₀ = 0`. -/
theorem subspaceSemigap_coordLine_self :
    subspaceSemigap
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}) = 0 :=
  subspaceSemigap_self _

/-- Zero left-trivial witness: `subspaceSemigap ⊥ L₀ = 0`. -/
theorem subspaceSemigap_bot_coordLine :
    subspaceSemigap (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}) = 0 :=
  subspaceSemigap_bot_left _

/-- Positive right-trivial witness: `subspaceSemigap L₀ ⊥ = 1`. -/
theorem subspaceSemigap_coordLine_bot :
    subspaceSemigap
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})
      (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 1 := by
  refine subspaceSemigap_bot_right_of_ne_bot ?_
  intro hbot
  have he₀_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :=
    Submodule.subset_span (mem_singleton _)
  rw [hbot, Submodule.mem_bot] at he₀_mem
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) he₀_mem
  simp at h0

/-- The coordinate line `{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}` is a `1`-dimensional `C^⊤`
embedded submanifold of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isEmbeddedSubmanifold_coordLine :
    IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ⊤ 1
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} := by
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let linEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    { toFun := fun p ↦ (fun _ ↦ p 0, fun _ ↦ p 1)
      invFun := fun uv ↦ uv.1 0 • e₀ + uv.2 0 • e₁
      map_add' := fun p q ↦ by ext i <;> simp
      map_smul' := fun c p ↦ by ext i <;> simp
      left_inv := fun p ↦ by
        ext i
        fin_cases i <;> simp [e₀, e₁]
      right_inv := fun uv ↦ by
        ext i <;>
        · fin_cases i
          simp [e₀, e₁] }
  let Φ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    linEquiv.toContinuousLinearEquiv
  let chart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    Φ.toHomeomorph.toOpenPartialHomeomorph
  have hd : Module.finrank ℝ (Fin 1 → ℝ) = 1 := by simp
  have hdim : Module.finrank ℝ (Fin 1 → ℝ) + Module.finrank ℝ (Fin 1 → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  refine isEmbeddedSubmanifold_of_sliceCharts hd hdim fun y _ ↦ ?_
  refine ⟨chart, mem_univ y, ?_, ?_, ?_⟩
  · refine TauCeti.isSliceChart_iff.2 fun z _ ↦ ?_
    change z 1 = 0 ↔ (fun _ : Fin 1 ↦ z 0, fun _ : Fin 1 ↦ z 1) ∈
      (Set.univ ×ˢ ({0} : Set (Fin 1 → ℝ)))
    simp only [mem_prod, mem_univ, mem_singleton_iff, true_and, funext_iff, Pi.zero_apply,
      forall_const]
  · exact Φ.contDiff.contMDiff.contMDiffOn
  · exact Φ.symm.contDiff.contMDiff.contMDiffOn

/-- The `1`-dimensional coordinate line `{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}` is locally
path-connected. -/
theorem locallyPathConnectedSpace_coordLine :
    LocallyPathConnectedSpace ↥{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} :=
  isEmbeddedSubmanifold_coordLine.locallyPathConnectedSpace

/-- Non-degenerate submanifold witness: sufficiently small ball neighborhoods of `0` in the
`1`-dimensional coordinate axis `{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}` are connected, simply
connected, and locally path-connected. -/
theorem exists_ball_inter_isConnected_isSimplyConnected_coordLine :
    ∃ q > 0, ∀ r₀ ∈ Set.Ioc 0 q,
      IsConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r₀ ∩
        {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}) ∧
      SimplyConnectedSpace ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r₀ ∩
        {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}) ∧
      LocallyPathConnectedSpace ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r₀ ∩
        {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}) :=
  exists_ball_inter_isConnected_isSimplyConnected
    (le_top : (1 : ℕ∞ω) ≤ ⊤) isEmbeddedSubmanifold_coordLine
    (x := 0) (by simp)

end Witnesses

end Manifold
