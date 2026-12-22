module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.RCLike.Basic

import Mathlib.Analysis.Real.Cardinality

/-!
# Ball Covering Properties in Seminormed and Normed Spaces

This module develops the foundational definitions, equivalences, separability criteria, and
non-separable obstruction principles for the ball-covering hierarchy in seminormed and normed
spaces:

1. **Core ball-covering predicates** (`NormedSpace.HasBallCoveringProperty`,
   `NormedSpace.HasStrongBallCoveringProperty`, `NormedSpace.HasUniformBallCoveringProperty`),
   defined on arbitrary `[SeminormedAddCommGroup X]` via countable families `s : Set (X × ℝ)` of
   open balls `Metric.ball p.1 p.2` covering the unit sphere `Metric.sphere (0 : X) 1` while
   excluding the origin (with uniformly bounded radii `R > 0` for SBCP and uniform disjointness
   from `Metric.ball (0 : X) δ` for UBCP).
2. **Implication hierarchy and linear-isometry invariance**: UBCP implies SBCP, SBCP implies BCP,
   and all three properties are preserved and reflected by linear isometric equivalences
   `e : X ≃ₗᵢ[𝕜] Y`.
3. **Metric disjointness criteria and sequential `ℕ`-indexed characterizations**: exact norm-gap
   criteria `δ ≤ ‖x‖ - r` for an open or closed ball to be disjoint from `Metric.ball (0 : X) δ`
   in seminormed spaces over `[RCLike 𝕜]`, equivalences of `HasBallCoveringProperty` and
   `HasStrongBallCoveringProperty` with countable closed-ball coverings avoiding `0` in any
   `[SeminormedAddCommGroup X]`, and `ℕ`-indexed open-ball, closed-ball, and radius-gap
   characterizations for BCP, SBCP, and UBCP on nontrivial normed spaces over `[RCLike 𝕜]`.
4. **Countable-center UBCP criterion, separability, obstruction lemma, and benchmarks**:
   subsingleton and separable seminormed groups satisfy UBCP via a general countable-center
   norm-gap criterion (yielding UBCP, SBCP, and BCP for `[RCLike 𝕜]`, `ℝ`, and `ℂ`), while an
   uncountable-support obstruction refutes BCP, SBCP, and UBCP on `ℓ²(ℝ, 𝕜)` for `[RCLike 𝕜]`.

## Main declarations

* `NormedSpace.HasBallCoveringProperty`, `NormedSpace.hasBallCoveringProperty_def`,
  `NormedSpace.hasBallCoveringProperty_iff`: the ball-covering property (BCP) and unfolding API.
* `NormedSpace.HasStrongBallCoveringProperty`, `NormedSpace.hasStrongBallCoveringProperty_def`,
  `NormedSpace.hasStrongBallCoveringProperty_iff`: the strong ball-covering property (SBCP) and
  unfolding API.
* `NormedSpace.HasUniformBallCoveringProperty`, `NormedSpace.hasUniformBallCoveringProperty_def`,
  `NormedSpace.hasUniformBallCoveringProperty_iff`: the uniform ball-covering property (UBCP) and
  unfolding API.
* `NormedSpace.HasUniformBallCoveringProperty.hasStrongBallCoveringProperty`,
  `NormedSpace.HasStrongBallCoveringProperty.hasBallCoveringProperty`,
  `NormedSpace.HasUniformBallCoveringProperty.hasBallCoveringProperty`,
  `LinearIsometryEquiv.hasBallCoveringProperty_iff`,
  `LinearIsometryEquiv.hasStrongBallCoveringProperty_iff`,
  `LinearIsometryEquiv.hasUniformBallCoveringProperty_iff`: hierarchy and isometric invariance.
* `NormedSpace.disjoint_ball_ball_zero_iff`,
  `NormedSpace.disjoint_closedBall_ball_zero_iff`: metric norm-gap criteria for open and closed
  balls to be disjoint from `Metric.ball (0 : X) δ`.
* `NormedSpace.hasBallCoveringProperty_iff_nat_of_sphere_nonempty`,
  `NormedSpace.hasStrongBallCoveringProperty_iff_nat_of_sphere_nonempty`,
  `NormedSpace.hasBallCoveringProperty_iff_closedBall_nat`,
  `NormedSpace.hasStrongBallCoveringProperty_iff_closedBall_nat`,
  `NormedSpace.hasBallCoveringProperty_iff_nat`,
  `NormedSpace.hasStrongBallCoveringProperty_iff_nat`,
  `NormedSpace.hasUniformBallCoveringProperty_iff_nat`,
  `NormedSpace.hasUniformBallCoveringProperty_iff_closedBall_nat`: sequential open-ball,
  closed-ball, and radius-gap characterizations.
* `NormedSpace.hasUniformBallCoveringProperty_of_subsingleton`,
  `NormedSpace.hasStrongBallCoveringProperty_of_subsingleton`,
  `NormedSpace.hasBallCoveringProperty_of_subsingleton`,
  `NormedSpace.hasUniformBallCoveringProperty_of_countable_centers`,
  `NormedSpace.hasUniformBallCoveringProperty_of_separableSpace`,
  `NormedSpace.hasStrongBallCoveringProperty_of_separableSpace`,
  `NormedSpace.hasBallCoveringProperty_of_separableSpace`,
  `NormedSpace.not_hasBallCoveringProperty_of_forall_seq_exists_sphere`,
  `NormedSpace.hasUniformBallCoveringProperty_rclike`,
  `NormedSpace.hasStrongBallCoveringProperty_rclike`,
  `NormedSpace.hasBallCoveringProperty_rclike`,
  `NormedSpace.hasUniformBallCoveringProperty_real`,
  `NormedSpace.hasStrongBallCoveringProperty_real`,
  `NormedSpace.hasBallCoveringProperty_real`,
  `NormedSpace.hasUniformBallCoveringProperty_complex`,
  `NormedSpace.hasStrongBallCoveringProperty_complex`,
  `NormedSpace.hasBallCoveringProperty_complex`,
  `lp.not_hasBallCoveringProperty_real_rclike_two`,
  `lp.not_hasStrongBallCoveringProperty_real_rclike_two`,
  `lp.not_hasUniformBallCoveringProperty_real_rclike_two`,
  `lp.not_hasBallCoveringProperty_real_two`: countable-center criterion, separability, sequence
  obstruction, and positive/negative benchmarks on `𝕜`, `ℝ`, `ℂ`, and `ℓ²(ℝ, 𝕜)`.

## References

* Sreejith Siju, Bentuo Zheng, *Ball Covering Property on Operators and Calkin Algebra*,
  arXiv:2607.14879 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

namespace NormedSpace

/-! ### Core definitions and unfolding lemmas -/

section Defs

variable (X : Type*) [SeminormedAddCommGroup X]

/-- A seminormed additive commutative group `X` has the **ball-covering property** (BCP) if its
unit sphere `Metric.sphere (0 : X) 1` can be covered by countably many open balls in `X` none of
which contains the origin `0`. -/
def HasBallCoveringProperty : Prop :=
  ∃ s : Set (X × ℝ), s.Countable ∧
    (∀ p ∈ s, (0 : X) ∉ Metric.ball p.1 p.2) ∧
    Metric.sphere (0 : X) 1 ⊆ ⋃ p ∈ s, Metric.ball p.1 p.2

/-- A seminormed additive commutative group `X` has the **strong ball-covering property** (SBCP)
if its unit sphere `Metric.sphere (0 : X) 1` can be covered by countably many open balls of
uniformly bounded radius `R > 0` none of which contains `0`. -/
def HasStrongBallCoveringProperty : Prop :=
  ∃ (s : Set (X × ℝ)) (R : ℝ), s.Countable ∧ 0 < R ∧
    (∀ p ∈ s, p.2 ≤ R ∧ (0 : X) ∉ Metric.ball p.1 p.2) ∧
    Metric.sphere (0 : X) 1 ⊆ ⋃ p ∈ s, Metric.ball p.1 p.2

/-- A seminormed additive commutative group `X` has the **uniform ball-covering property** (UBCP)
if its unit sphere `Metric.sphere (0 : X) 1` can be covered by countably many open balls of
uniformly bounded radius `R > 0` that are all disjoint from a fixed open ball
`Metric.ball (0 : X) δ` (`δ > 0`) around the origin. -/
def HasUniformBallCoveringProperty : Prop :=
  ∃ (s : Set (X × ℝ)) (R δ : ℝ), s.Countable ∧ 0 < R ∧ 0 < δ ∧
    (∀ p ∈ s, p.2 ≤ R ∧ Disjoint (Metric.ball p.1 p.2) (Metric.ball (0 : X) δ)) ∧
    Metric.sphere (0 : X) 1 ⊆ ⋃ p ∈ s, Metric.ball p.1 p.2

variable {X}

/-- Definitional equality for `NormedSpace.HasBallCoveringProperty`. -/
theorem hasBallCoveringProperty_def :
    HasBallCoveringProperty X =
      (∃ s : Set (X × ℝ), s.Countable ∧
        (∀ p ∈ s, (0 : X) ∉ Metric.ball p.1 p.2) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ p ∈ s, Metric.ball p.1 p.2) := by
  rfl

/-- Unfolding characterization of `NormedSpace.HasBallCoveringProperty`. -/
@[simp, grind =]
theorem hasBallCoveringProperty_iff :
    HasBallCoveringProperty X ↔
      ∃ s : Set (X × ℝ), s.Countable ∧
        (∀ p ∈ s, (0 : X) ∉ Metric.ball p.1 p.2) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ p ∈ s, Metric.ball p.1 p.2 := by
  rfl

/-- Definitional equality for `NormedSpace.HasStrongBallCoveringProperty`. -/
theorem hasStrongBallCoveringProperty_def :
    HasStrongBallCoveringProperty X =
      (∃ (s : Set (X × ℝ)) (R : ℝ), s.Countable ∧ 0 < R ∧
        (∀ p ∈ s, p.2 ≤ R ∧ (0 : X) ∉ Metric.ball p.1 p.2) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ p ∈ s, Metric.ball p.1 p.2) := by
  rfl

/-- Unfolding characterization of `NormedSpace.HasStrongBallCoveringProperty`. -/
@[simp, grind =]
theorem hasStrongBallCoveringProperty_iff :
    HasStrongBallCoveringProperty X ↔
      ∃ (s : Set (X × ℝ)) (R : ℝ), s.Countable ∧ 0 < R ∧
        (∀ p ∈ s, p.2 ≤ R ∧ (0 : X) ∉ Metric.ball p.1 p.2) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ p ∈ s, Metric.ball p.1 p.2 := by
  rfl

/-- Definitional equality for `NormedSpace.HasUniformBallCoveringProperty`. -/
theorem hasUniformBallCoveringProperty_def :
    HasUniformBallCoveringProperty X =
      (∃ (s : Set (X × ℝ)) (R δ : ℝ), s.Countable ∧ 0 < R ∧ 0 < δ ∧
        (∀ p ∈ s, p.2 ≤ R ∧ Disjoint (Metric.ball p.1 p.2) (Metric.ball (0 : X) δ)) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ p ∈ s, Metric.ball p.1 p.2) := by
  rfl

/-- Unfolding characterization of `NormedSpace.HasUniformBallCoveringProperty`. -/
@[simp, grind =]
theorem hasUniformBallCoveringProperty_iff :
    HasUniformBallCoveringProperty X ↔
      ∃ (s : Set (X × ℝ)) (R δ : ℝ), s.Countable ∧ 0 < R ∧ 0 < δ ∧
        (∀ p ∈ s, p.2 ≤ R ∧ Disjoint (Metric.ball p.1 p.2) (Metric.ball (0 : X) δ)) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ p ∈ s, Metric.ball p.1 p.2 := by
  rfl

/-! ### Implication hierarchy -/

/-- The uniform ball-covering property implies the strong ball-covering property. -/
theorem HasUniformBallCoveringProperty.hasStrongBallCoveringProperty
    (h : HasUniformBallCoveringProperty X) : HasStrongBallCoveringProperty X := by
  rcases h with ⟨s, R, δ, hsc, hR, hδ, hdisj, hcov⟩
  refine ⟨s, R, hsc, hR, fun p hp ↦ ⟨(hdisj p hp).1, fun h0 ↦ ?_⟩, hcov⟩
  exact Set.disjoint_left.mp (hdisj p hp).2 h0 (Metric.mem_ball_self hδ)

/-- The strong ball-covering property implies the ball-covering property. -/
theorem HasStrongBallCoveringProperty.hasBallCoveringProperty
    (h : HasStrongBallCoveringProperty X) : HasBallCoveringProperty X := by
  rcases h with ⟨s, _, hsc, _, hp, hcov⟩
  exact ⟨s, hsc, fun p hps ↦ (hp p hps).2, hcov⟩

/-- The uniform ball-covering property implies the ball-covering property. -/
theorem HasUniformBallCoveringProperty.hasBallCoveringProperty
    (h : HasUniformBallCoveringProperty X) : HasBallCoveringProperty X :=
  h.hasStrongBallCoveringProperty.hasBallCoveringProperty

end Defs

end NormedSpace

/-! ### Linear isometry invariance -/

namespace LinearIsometryEquiv

section IsometryInvariance

variable {𝕜 X Y : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
  [Module 𝕜 X] [Module 𝕜 Y]

private lemma mem_ball_map_iff (e : X ≃ₗᵢ[𝕜] Y) {y : Y} {x : X} {r : ℝ} :
    y ∈ Metric.ball (e x) r ↔ e.symm y ∈ Metric.ball x r := by
  rw [Metric.mem_ball, Metric.mem_ball, ← e.symm.isometry.dist_eq, e.symm_apply_apply]

private lemma sphere_subset_image_cover (e : X ≃ₗᵢ[𝕜] Y) {s : Set (X × ℝ)}
    (hcov : Metric.sphere (0 : X) 1 ⊆ ⋃ p ∈ s, Metric.ball p.1 p.2) :
    Metric.sphere (0 : Y) 1 ⊆
      ⋃ q ∈ (fun p : X × ℝ ↦ (e p.1, p.2)) '' s, Metric.ball q.1 q.2 := by
  intro y hy
  have hys : e.symm y ∈ Metric.sphere (0 : X) 1 := by
    rw [mem_sphere_zero_iff_norm, e.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp hy
  obtain ⟨p, hps, hyp⟩ := Set.mem_iUnion₂.mp (hcov hys)
  exact Set.mem_iUnion₂.mpr ⟨(e p.1, p.2), ⟨p, hps, rfl⟩, (mem_ball_map_iff e).mpr hyp⟩

private lemma hasBallCoveringProperty_imp (e : X ≃ₗᵢ[𝕜] Y)
    (h : NormedSpace.HasBallCoveringProperty X) : NormedSpace.HasBallCoveringProperty Y := by
  rcases h with ⟨s, hsc, h0, hcov⟩
  refine ⟨(fun p : X × ℝ ↦ (e p.1, p.2)) '' s, hsc.image _, ?_, sphere_subset_image_cover e hcov⟩
  rintro _ ⟨p, hps, rfl⟩ hmem
  exact h0 p hps (by simpa using (mem_ball_map_iff e).mp hmem)

private lemma hasStrongBallCoveringProperty_imp (e : X ≃ₗᵢ[𝕜] Y)
    (h : NormedSpace.HasStrongBallCoveringProperty X) :
    NormedSpace.HasStrongBallCoveringProperty Y := by
  rcases h with ⟨s, R, hsc, hR, hp, hcov⟩
  refine ⟨(fun p : X × ℝ ↦ (e p.1, p.2)) '' s, R, hsc.image _, hR, ?_,
    sphere_subset_image_cover e hcov⟩
  rintro _ ⟨p, hps, rfl⟩
  refine ⟨(hp p hps).1, fun hmem ↦ ?_⟩
  exact (hp p hps).2 (by simpa using (mem_ball_map_iff e).mp hmem)

private lemma hasUniformBallCoveringProperty_imp (e : X ≃ₗᵢ[𝕜] Y)
    (h : NormedSpace.HasUniformBallCoveringProperty X) :
    NormedSpace.HasUniformBallCoveringProperty Y := by
  rcases h with ⟨s, R, δ, hsc, hR, hδ, hp, hcov⟩
  refine ⟨(fun p : X × ℝ ↦ (e p.1, p.2)) '' s, R, δ, hsc.image _, hR, hδ, ?_,
    sphere_subset_image_cover e hcov⟩
  rintro _ ⟨p, hps, rfl⟩
  refine ⟨(hp p hps).1, Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_⟩
  have hx1 : e.symm y ∈ Metric.ball p.1 p.2 := (mem_ball_map_iff e).mp hy1
  have hx2 : e.symm y ∈ Metric.ball (0 : X) δ := by
    rw [Metric.mem_ball, dist_zero_right, e.symm.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hy2
  exact Set.disjoint_left.mp (hp p hps).2 hx1 hx2

/-- Linear isometric equivalences preserve and reflect `NormedSpace.HasBallCoveringProperty`. -/
theorem hasBallCoveringProperty_iff (e : X ≃ₗᵢ[𝕜] Y) :
    NormedSpace.HasBallCoveringProperty X ↔ NormedSpace.HasBallCoveringProperty Y :=
  ⟨hasBallCoveringProperty_imp e, hasBallCoveringProperty_imp e.symm⟩

/-- Linear isometric equivalences preserve and reflect
`NormedSpace.HasStrongBallCoveringProperty`. -/
theorem hasStrongBallCoveringProperty_iff (e : X ≃ₗᵢ[𝕜] Y) :
    NormedSpace.HasStrongBallCoveringProperty X ↔ NormedSpace.HasStrongBallCoveringProperty Y :=
  ⟨hasStrongBallCoveringProperty_imp e, hasStrongBallCoveringProperty_imp e.symm⟩

/-- Linear isometric equivalences preserve and reflect
`NormedSpace.HasUniformBallCoveringProperty`. -/
theorem hasUniformBallCoveringProperty_iff (e : X ≃ₗᵢ[𝕜] Y) :
    NormedSpace.HasUniformBallCoveringProperty X ↔ NormedSpace.HasUniformBallCoveringProperty Y :=
  ⟨hasUniformBallCoveringProperty_imp e, hasUniformBallCoveringProperty_imp e.symm⟩

end IsometryInvariance

end LinearIsometryEquiv

namespace NormedSpace

/-! ### Sequential open-ball, closed-ball, and norm-gap characterizations -/

section SequentialSeminormed

variable {X : Type*} [SeminormedAddCommGroup X]

private lemma zero_notMem_ball_iff {x : X} {r : ℝ} :
    (0 : X) ∉ Metric.ball x r ↔ r ≤ ‖x‖ := by
  rw [Metric.mem_ball, dist_zero_left, not_lt]

private lemma exists_pos_seq_cover_of_countable {s : Set (X × ℝ)} (hsc : s.Countable)
    (hsph : (Metric.sphere (0 : X) 1).Nonempty)
    (hcov : Metric.sphere (0 : X) 1 ⊆ ⋃ p ∈ s, Metric.ball p.1 p.2) :
    ∃ q : ℕ → X × ℝ, (∀ n, q n ∈ s ∧ 0 < (q n).2) ∧
      Metric.sphere (0 : X) 1 ⊆ ⋃ n, Metric.ball (q n).1 (q n).2 := by
  set sPos : Set (X × ℝ) := {p ∈ s | 0 < p.2}
  have hcovPos : Metric.sphere (0 : X) 1 ⊆ ⋃ p ∈ sPos, Metric.ball p.1 p.2 := by
    intro u hu
    obtain ⟨p, hps, hup⟩ := Set.mem_iUnion₂.mp (hcov hu)
    have hp_pos : 0 < p.2 := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hup)
    exact Set.mem_iUnion₂.mpr ⟨p, ⟨hps, hp_pos⟩, hup⟩
  have hsPos_ne : sPos.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hsph
    obtain ⟨p, hp, -⟩ := Set.mem_iUnion₂.mp (hcovPos hu₀)
    exact ⟨p, hp⟩
  obtain ⟨q, hq⟩ := (hsc.mono (show sPos ⊆ s from Set.sep_subset _ _)).exists_eq_range hsPos_ne
  refine ⟨q, fun n ↦ ?_, fun u hu ↦ ?_⟩
  · have hmem : q n ∈ sPos := by rw [hq]; exact Set.mem_range_self n
    exact hmem
  · obtain ⟨p, hp, hup⟩ := Set.mem_iUnion₂.mp (hcovPos hu)
    rw [hq] at hp
    obtain ⟨n, rfl⟩ := hp
    exact Set.mem_iUnion.mpr ⟨n, hup⟩

/-- In any seminormed additive commutative group with nonempty unit sphere,
`HasBallCoveringProperty X` is equivalent to the existence of a sequence of open balls
`Metric.ball (x n) (r n)` covering `Metric.sphere (0 : X) 1` with `0 < r n ≤ ‖x n‖`. -/
theorem hasBallCoveringProperty_iff_nat_of_sphere_nonempty
    (hsph : (Metric.sphere (0 : X) 1).Nonempty) :
    HasBallCoveringProperty X ↔
      ∃ (x : ℕ → X) (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n ≤ ‖x n‖) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ n, Metric.ball (x n) (r n) := by
  constructor
  · rintro ⟨s, hsc, h0, hcov⟩
    obtain ⟨q, hqs, hqcov⟩ := exists_pos_seq_cover_of_countable hsc hsph hcov
    exact ⟨fun n ↦ (q n).1, fun n ↦ (q n).2,
      fun n ↦ ⟨(hqs n).2, zero_notMem_ball_iff.mp (h0 (q n) (hqs n).1)⟩, hqcov⟩
  · rintro ⟨x, r, hxr, hcov⟩
    refine ⟨Set.range fun n ↦ (x n, r n), Set.countable_range _, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact zero_notMem_ball_iff.mpr (hxr n).2
    · intro u hu
      obtain ⟨n, hun⟩ := Set.mem_iUnion.mp (hcov hu)
      exact Set.mem_iUnion₂.mpr ⟨(x n, r n), ⟨n, rfl⟩, hun⟩

/-- In any seminormed additive commutative group with nonempty unit sphere,
`HasStrongBallCoveringProperty X` is equivalent to the existence of a sequence of open balls
`Metric.ball (x n) (r n)` covering `Metric.sphere (0 : X) 1` with `0 < r n ≤ R` and
`r n ≤ ‖x n‖`. -/
theorem hasStrongBallCoveringProperty_iff_nat_of_sphere_nonempty
    (hsph : (Metric.sphere (0 : X) 1).Nonempty) :
    HasStrongBallCoveringProperty X ↔
      ∃ (x : ℕ → X) (r : ℕ → ℝ) (R : ℝ), 0 < R ∧
        (∀ n, 0 < r n ∧ r n ≤ R ∧ r n ≤ ‖x n‖) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ n, Metric.ball (x n) (r n) := by
  constructor
  · rintro ⟨s, R, hsc, hR, hp, hcov⟩
    obtain ⟨q, hqs, hqcov⟩ := exists_pos_seq_cover_of_countable hsc hsph hcov
    refine ⟨fun n ↦ (q n).1, fun n ↦ (q n).2, R, hR, fun n ↦ ?_, hqcov⟩
    exact ⟨(hqs n).2, (hp (q n) (hqs n).1).1,
      zero_notMem_ball_iff.mp (hp (q n) (hqs n).1).2⟩
  · rintro ⟨x, r, R, hR, hxr, hcov⟩
    refine ⟨Set.range fun n ↦ (x n, r n), R, Set.countable_range _, hR, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨(hxr n).2.1, zero_notMem_ball_iff.mpr (hxr n).2.2⟩
    · intro u hu
      obtain ⟨n, hun⟩ := Set.mem_iUnion.mp (hcov hu)
      exact Set.mem_iUnion₂.mpr ⟨(x n, r n), ⟨n, rfl⟩, hun⟩

/-- In any seminormed additive commutative group, `HasBallCoveringProperty X` is equivalent to
covering the unit sphere by a sequence of closed balls `Metric.closedBall (x n) (r n)` none of
which contains the origin `0`. -/
theorem hasBallCoveringProperty_iff_closedBall_nat :
    HasBallCoveringProperty X ↔
      ∃ (x : ℕ → X) (r : ℕ → ℝ),
        (∀ n, (0 : X) ∉ Metric.closedBall (x n) (r n)) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ n, Metric.closedBall (x n) (r n) := by
  constructor
  · rintro ⟨s, hsc, h0, hcov⟩
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · refine ⟨fun _ ↦ 0, fun _ ↦ -1, fun _ ↦ by simp, fun u hu ↦ ?_⟩
      exfalso
      simpa using hcov hu
    · obtain ⟨p, rfl⟩ := hsc.exists_eq_range hsne
      let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
      refine ⟨fun m ↦ (p (e m).1).1, fun m ↦ (p (e m).1).2 - 1 / ((e m).2 + 1 : ℝ),
        fun m ↦ ?_, fun u hu ↦ ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_left, not_le]
        have hle : (p (e m).1).2 ≤ ‖(p (e m).1).1‖ :=
          zero_notMem_ball_iff.mp (h0 (p (e m).1) (Set.mem_range_self _))
        have hpos : (0 : ℝ) < 1 / ((e m).2 + 1 : ℝ) := by positivity
        linarith
      · obtain ⟨_, ⟨n, rfl⟩, hun⟩ := Set.mem_iUnion₂.mp (hcov hu)
        rw [Metric.mem_ball] at hun
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hun)
        refine Set.mem_iUnion.mpr ⟨e.symm (n, k), ?_⟩
        simp only [Equiv.apply_symm_apply, Metric.mem_closedBall]
        linarith
  · rintro ⟨x, r, h0, hcov⟩
    let r' : ℕ → ℝ := fun n ↦ (max 0 (r n) + ‖x n‖) / 2
    refine ⟨Set.range fun n ↦ (x n, r' n), Set.countable_range _, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      rw [zero_notMem_ball_iff]
      have hr : r n < ‖x n‖ := by
        simpa [Metric.mem_closedBall, dist_zero_left, not_le] using h0 n
      have hmax : max 0 (r n) ≤ ‖x n‖ := max_le (norm_nonneg _) hr.le
      dsimp only [r']
      linarith
    · intro u hu
      obtain ⟨n, hun⟩ := Set.mem_iUnion.mp (hcov hu)
      have hr : r n < ‖x n‖ := by
        simpa [Metric.mem_closedBall, dist_zero_left, not_le] using h0 n
      have hpos : 0 < ‖x n‖ :=
        lt_of_le_of_lt dist_nonneg ((Metric.mem_closedBall.mp hun).trans_lt hr)
      have hr_lt : r n < r' n := by
        have hmax : max 0 (r n) < ‖x n‖ := max_lt hpos hr
        have hle : r n ≤ max 0 (r n) := le_max_right 0 (r n)
        dsimp only [r']
        linarith
      exact Set.mem_iUnion₂.mpr
        ⟨(x n, r' n), ⟨n, rfl⟩, Metric.closedBall_subset_ball hr_lt hun⟩

/-- In any seminormed additive commutative group, `HasStrongBallCoveringProperty X` is equivalent
to covering the unit sphere by a sequence of closed balls `Metric.closedBall (x n) (r n)` of
uniformly bounded radius `R > 0` none of which contains the origin `0`. -/
theorem hasStrongBallCoveringProperty_iff_closedBall_nat :
    HasStrongBallCoveringProperty X ↔
      ∃ (x : ℕ → X) (r : ℕ → ℝ) (R : ℝ), 0 < R ∧
        (∀ n, r n ≤ R ∧ (0 : X) ∉ Metric.closedBall (x n) (r n)) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ n, Metric.closedBall (x n) (r n) := by
  constructor
  · rintro ⟨s, R, hsc, hR, hp, hcov⟩
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · refine ⟨fun _ ↦ 0, fun _ ↦ -1, R, hR, fun _ ↦ ⟨by linarith, by simp⟩, fun u hu ↦ ?_⟩
      exfalso
      simpa using hcov hu
    · obtain ⟨p, rfl⟩ := hsc.exists_eq_range hsne
      let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
      refine ⟨fun m ↦ (p (e m).1).1, fun m ↦ (p (e m).1).2 - 1 / ((e m).2 + 1 : ℝ), R, hR,
        fun m ↦ ?_, fun u hu ↦ ?_⟩
      · have hpos : (0 : ℝ) < 1 / ((e m).2 + 1 : ℝ) := by positivity
        refine ⟨by linarith [(hp (p (e m).1) (Set.mem_range_self _)).1], ?_⟩
        rw [Metric.mem_closedBall, dist_zero_left, not_le]
        have hle : (p (e m).1).2 ≤ ‖(p (e m).1).1‖ :=
          zero_notMem_ball_iff.mp (hp (p (e m).1) (Set.mem_range_self _)).2
        linarith
      · obtain ⟨_, ⟨n, rfl⟩, hun⟩ := Set.mem_iUnion₂.mp (hcov hu)
        rw [Metric.mem_ball] at hun
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hun)
        refine Set.mem_iUnion.mpr ⟨e.symm (n, k), ?_⟩
        simp only [Equiv.apply_symm_apply, Metric.mem_closedBall]
        linarith
  · rintro ⟨x, r, R, hR, hxr, hcov⟩
    let r' : ℕ → ℝ := fun n ↦ min ((max 0 (r n) + ‖x n‖) / 2) (max 0 (r n) + 1)
    refine ⟨Set.range fun n ↦ (x n, r' n), R + 1, Set.countable_range _, by linarith, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      have hrR : r n ≤ R := (hxr n).1
      have hr : r n < ‖x n‖ := by
        simpa [Metric.mem_closedBall, dist_zero_left, not_le] using (hxr n).2
      have hmaxR : max 0 (r n) ≤ R := max_le hR.le hrR
      have hmax : max 0 (r n) ≤ ‖x n‖ := max_le (norm_nonneg _) hr.le
      refine ⟨(min_le_right _ _).trans (by linarith), ?_⟩
      rw [zero_notMem_ball_iff]
      exact (min_le_left _ _).trans (by linarith)
    · intro u hu
      obtain ⟨n, hun⟩ := Set.mem_iUnion.mp (hcov hu)
      have hr : r n < ‖x n‖ := by
        simpa [Metric.mem_closedBall, dist_zero_left, not_le] using (hxr n).2
      have hpos : 0 < ‖x n‖ :=
        lt_of_le_of_lt dist_nonneg ((Metric.mem_closedBall.mp hun).trans_lt hr)
      have hr_lt : r n < r' n := by
        have hmax : max 0 (r n) < ‖x n‖ := max_lt hpos hr
        have hle : r n ≤ max 0 (r n) := le_max_right 0 (r n)
        exact lt_min (by linarith) (by linarith)
      exact Set.mem_iUnion₂.mpr
        ⟨(x n, r' n), ⟨n, rfl⟩, Metric.closedBall_subset_ball hr_lt hun⟩

end SequentialSeminormed

section DisjointBallRCLike

/-- In a seminormed space over `𝕜` (`ℝ` or `ℂ`), an open ball `Metric.ball x r` of positive radius
`r > 0` is disjoint from the origin neighborhood `Metric.ball (0 : X) δ` (`δ > 0`) if and only if
`δ ≤ ‖x‖ - r`. -/
theorem disjoint_ball_ball_zero_iff (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    Disjoint (Metric.ball x r) (Metric.ball (0 : X) δ) ↔ δ ≤ ‖x‖ - r := by
  have : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  constructor
  · intro hdisj
    by_contra! hlt
    have hδ_le : δ ≤ ‖x‖ := by
      by_contra! hxδ
      have hx1 : x ∈ Metric.ball x r := Metric.mem_ball_self hr
      have hx2 : x ∈ Metric.ball (0 : X) δ := by
        simpa [Metric.mem_ball, dist_zero_right] using hxδ
      exact Set.disjoint_left.mp hdisj hx1 hx2
    have hx_pos : 0 < ‖x‖ := hδ.trans_le hδ_le
    set a : ℝ := max 0 (‖x‖ - r)
    have ha_nonneg : 0 ≤ a := le_max_left 0 _
    have ha_lt_δ : a < δ := max_lt hδ hlt
    set s : ℝ := (a + δ) / 2 with hs_def
    have hs_pos : 0 < s := by linarith [hs_def]
    have hs_lt_δ : s < δ := by linarith [hs_def]
    have hs_gt : ‖x‖ - r < s := lt_of_le_of_lt (le_max_right 0 _) (by linarith [hs_def])
    let t : ℝ := s / ‖x‖
    have ht_nonneg : 0 ≤ t := div_nonneg hs_pos.le hx_pos.le
    have ht_le_one : t ≤ 1 := (div_le_one hx_pos).mpr (hs_lt_δ.le.trans hδ_le)
    have htx : t * ‖x‖ = s := div_mul_cancel₀ s hx_pos.ne'
    let y : X := t • x
    have hy_zero : y ∈ Metric.ball (0 : X) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg,
        htx]
      exact hs_lt_δ
    have hy_x : y ∈ Metric.ball x r := by
      have hy_sub : y - x = (t - 1) • x := by rw [sub_smul, one_smul]
      rw [Metric.mem_ball, dist_eq_norm, hy_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr ht_le_one)]
      linarith
    exact Set.disjoint_left.mp hdisj hy_x hy_zero
  · intro hle
    refine Set.disjoint_left.mpr fun y hyx hy0 ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hyx
    rw [Metric.mem_ball, dist_zero_right] at hy0
    have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_insert' x y
    linarith

/-- In a seminormed space over `𝕜` (`ℝ` or `ℂ`), a closed ball `Metric.closedBall x r` of
nonnegative radius `r ≥ 0` is disjoint from the origin neighborhood `Metric.ball (0 : X) δ`
(`δ > 0`) if and only if `δ ≤ ‖x‖ - r`. -/
theorem disjoint_closedBall_ball_zero_iff (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    Disjoint (Metric.closedBall x r) (Metric.ball (0 : X) δ) ↔ δ ≤ ‖x‖ - r := by
  have : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  constructor
  · intro hdisj
    by_contra! hlt
    by_cases hxr : ‖x‖ ≤ r
    · have h0x : (0 : X) ∈ Metric.closedBall x r := by
        simpa [Metric.mem_closedBall, dist_zero_left] using hxr
      exact Set.disjoint_left.mp hdisj h0x (Metric.mem_ball_self hδ)
    · push Not at hxr
      have hx_pos : 0 < ‖x‖ := hr.trans_lt hxr
      let t : ℝ := (‖x‖ - r) / ‖x‖
      have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxr.le) hx_pos.le
      have ht_le_one : t ≤ 1 := (div_le_one hx_pos).mpr (by linarith)
      have htx : t * ‖x‖ = ‖x‖ - r := div_mul_cancel₀ (‖x‖ - r) hx_pos.ne'
      let y : X := t • x
      have hy_zero : y ∈ Metric.ball (0 : X) δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg,
          htx]
        exact hlt
      have hy_x : y ∈ Metric.closedBall x r := by
        have hy_sub : y - x = (t - 1) • x := by rw [sub_smul, one_smul]
        rw [Metric.mem_closedBall, dist_eq_norm, hy_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr ht_le_one)]
        linarith
      exact Set.disjoint_left.mp hdisj hy_x hy_zero
  · intro hle
    refine Set.disjoint_left.mpr fun y hyx hy0 ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hyx
    rw [Metric.mem_ball, dist_zero_right] at hy0
    have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_insert' x y
    linarith

end DisjointBallRCLike

section SequentialRCLike

private lemma sphere_zero_one_nonempty (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Nontrivial X] : (Metric.sphere (0 : X) 1).Nonempty := by
  obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty_rclike 𝕜 (E := X) zero_le_one
  exact ⟨u, hu⟩

/-- In a nontrivial normed space over `𝕜` (`ℝ` or `ℂ`), `HasBallCoveringProperty X` is equivalent
to the existence of sequences `x : ℕ → X` and `r : ℕ → ℝ` with `0 < r n ≤ ‖x n‖` whose open balls
cover the unit sphere. -/
theorem hasBallCoveringProperty_iff_nat (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] :
    HasBallCoveringProperty X ↔
      ∃ (x : ℕ → X) (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n ≤ ‖x n‖) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ n, Metric.ball (x n) (r n) :=
  hasBallCoveringProperty_iff_nat_of_sphere_nonempty (sphere_zero_one_nonempty 𝕜)

/-- In a nontrivial normed space over `𝕜` (`ℝ` or `ℂ`), `HasStrongBallCoveringProperty X` is
equivalent to the existence of sequences `x : ℕ → X`, `r : ℕ → ℝ`, and `R > 0` with
`0 < r n ≤ R`, `r n ≤ ‖x n‖`, and `Metric.sphere (0 : X) 1 ⊆ ⋃ n, Metric.ball (x n) (r n)`. -/
theorem hasStrongBallCoveringProperty_iff_nat (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] :
    HasStrongBallCoveringProperty X ↔
      ∃ (x : ℕ → X) (r : ℕ → ℝ) (R : ℝ), 0 < R ∧
        (∀ n, 0 < r n ∧ r n ≤ R ∧ r n ≤ ‖x n‖) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ n, Metric.ball (x n) (r n) :=
  hasStrongBallCoveringProperty_iff_nat_of_sphere_nonempty (sphere_zero_one_nonempty 𝕜)

/-- In a nontrivial normed space over `𝕜` (`ℝ` or `ℂ`), `HasUniformBallCoveringProperty X` is
equivalent to the existence of sequences `x : ℕ → X`, `r : ℕ → ℝ`, and `R, δ > 0` with
`0 < r n ≤ R`, `δ < ‖x n‖ - r n`, and `Metric.sphere (0 : X) 1 ⊆ ⋃ n, Metric.ball (x n) (r n)`. -/
theorem hasUniformBallCoveringProperty_iff_nat (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] :
    HasUniformBallCoveringProperty X ↔
      ∃ (x : ℕ → X) (r : ℕ → ℝ) (R δ : ℝ), 0 < R ∧ 0 < δ ∧
        (∀ n, 0 < r n ∧ r n ≤ R ∧ δ < ‖x n‖ - r n) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ n, Metric.ball (x n) (r n) := by
  constructor
  · rintro ⟨s, R, δ, hsc, hR, hδ, hp, hcov⟩
    obtain ⟨q, hqs, hqcov⟩ :=
      exists_pos_seq_cover_of_countable hsc (sphere_zero_one_nonempty 𝕜) hcov
    refine ⟨fun n ↦ (q n).1, fun n ↦ (q n).2, R, δ / 2, hR, half_pos hδ, fun n ↦ ?_, hqcov⟩
    have hle : δ ≤ ‖(q n).1‖ - (q n).2 :=
      (disjoint_ball_ball_zero_iff 𝕜 (hqs n).2 hδ).mp (hp (q n) (hqs n).1).2
    exact ⟨(hqs n).2, (hp (q n) (hqs n).1).1, by linarith⟩
  · rintro ⟨x, r, R, δ, hR, hδ, hxr, hcov⟩
    refine ⟨Set.range fun n ↦ (x n, r n), R, δ, Set.countable_range _, hR, hδ, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨(hxr n).2.1,
        (disjoint_ball_ball_zero_iff 𝕜 (hxr n).1 hδ).mpr (hxr n).2.2.le⟩
    · intro u hu
      obtain ⟨n, hun⟩ := Set.mem_iUnion.mp (hcov hu)
      exact Set.mem_iUnion₂.mpr ⟨(x n, r n), ⟨n, rfl⟩, hun⟩

/-- In a nontrivial normed space over `𝕜` (`ℝ` or `ℂ`), `HasUniformBallCoveringProperty X` is
equivalent to the existence of sequences `x : ℕ → X`, `r : ℕ → ℝ`, and `R, δ > 0` with
`0 ≤ r n ≤ R`, `Disjoint (Metric.closedBall (x n) (r n)) (Metric.ball (0 : X) δ)`, and
`Metric.sphere (0 : X) 1 ⊆ ⋃ n, Metric.closedBall (x n) (r n)`. -/
theorem hasUniformBallCoveringProperty_iff_closedBall_nat (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] :
    HasUniformBallCoveringProperty X ↔
      ∃ (x : ℕ → X) (r : ℕ → ℝ) (R δ : ℝ), 0 < R ∧ 0 < δ ∧
        (∀ n, 0 ≤ r n ∧ r n ≤ R ∧
          Disjoint (Metric.closedBall (x n) (r n)) (Metric.ball (0 : X) δ)) ∧
        Metric.sphere (0 : X) 1 ⊆ ⋃ n, Metric.closedBall (x n) (r n) := by
  rw [hasUniformBallCoveringProperty_iff_nat 𝕜]
  constructor
  · rintro ⟨x, r, R, δ, hR, hδ, hxr, hcov⟩
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    let r' : ℕ → ℝ := fun m ↦ (((e m).2 + 1 : ℝ) / ((e m).2 + 2 : ℝ)) * r (e m).1
    refine ⟨fun m ↦ x (e m).1, r', R, δ, hR, hδ, fun m ↦ ?_, fun u hu ↦ ?_⟩
    · set n := (e m).1
      set k := (e m).2
      have hr_pos : 0 < r n := (hxr n).1
      have hr_le : r n ≤ R := (hxr n).2.1
      have hgap : δ < ‖x n‖ - r n := (hxr n).2.2
      have hk2_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hfrac_nonneg : 0 ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) := by positivity
      have hfrac_le : ((k + 1 : ℝ) / (k + 2 : ℝ)) ≤ 1 := (div_le_one hk2_pos).mpr (by linarith)
      have hr'_nonneg : 0 ≤ r' m := mul_nonneg hfrac_nonneg hr_pos.le
      have hr'_le_r : r' m ≤ r n :=
        (mul_le_mul_of_nonneg_right hfrac_le hr_pos.le).trans_eq (one_mul _)
      refine ⟨hr'_nonneg, hr'_le_r.trans hr_le,
        (disjoint_closedBall_ball_zero_iff 𝕜 hr'_nonneg hδ).mpr (by linarith)⟩
    · obtain ⟨n, hun⟩ := Set.mem_iUnion.mp (hcov hu)
      rw [Metric.mem_ball] at hun
      have hr_pos : 0 < r n := (hxr n).1
      have hpos : 0 < (r n - dist u (x n)) / r n := div_pos (sub_pos.mpr hun) hr_pos
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      refine Set.mem_iUnion.mpr ⟨e.symm (n, k), ?_⟩
      simp only [r', Equiv.apply_symm_apply, Metric.mem_closedBall]
      have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hdiv_lt : 1 / ((k + 2 : ℝ)) < (r n - dist u (x n)) / r n :=
        (one_div_lt_one_div hk2 hk1).mpr (by linarith) |>.trans hk
      have hmul := (lt_div_iff₀ hr_pos).mp hdiv_lt
      have hident : ((k + 1 : ℝ) / (k + 2 : ℝ)) * r n = r n - 1 / ((k + 2 : ℝ)) * r n := by
        field_simp
        ring
      linarith
  · rintro ⟨x, r, R, δ, hR, hδ, hxr, hcov⟩
    refine ⟨x, fun n ↦ r n + δ / 2, R + δ / 2, δ / 4, by linarith, by positivity,
      fun n ↦ ?_, fun u hu ↦ ?_⟩
    · have hr_nonneg : 0 ≤ r n := (hxr n).1
      have hr_le : r n ≤ R := (hxr n).2.1
      have hgap : δ ≤ ‖x n‖ - r n :=
        (disjoint_closedBall_ball_zero_iff 𝕜 hr_nonneg hδ).mp (hxr n).2.2
      exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨n, hun⟩ := Set.mem_iUnion.mp (hcov hu)
      exact Set.mem_iUnion.mpr ⟨n, Metric.closedBall_subset_ball (by linarith) hun⟩

end SequentialRCLike

/-! ### Subsingleton spaces, countable-center UBCP criterion, separability, and obstructions -/

section CriteriaAndObstructions

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Every subsingleton seminormed additive commutative group has the uniform ball-covering
property (witnessed by the empty family of covering balls). -/
theorem hasUniformBallCoveringProperty_of_subsingleton [Subsingleton X] :
    HasUniformBallCoveringProperty X := by
  refine ⟨∅, 1, 1 / 2, Set.countable_empty, zero_lt_one, by norm_num, by simp, fun u hu ↦ ?_⟩
  exfalso
  have hu0 : u = 0 := Subsingleton.elim u 0
  subst hu0
  simp at hu

/-- Every subsingleton seminormed additive commutative group has the strong ball-covering
property. -/
theorem hasStrongBallCoveringProperty_of_subsingleton [Subsingleton X] :
    HasStrongBallCoveringProperty X :=
  hasUniformBallCoveringProperty_of_subsingleton.hasStrongBallCoveringProperty

/-- Every subsingleton seminormed additive commutative group has the ball-covering property. -/
theorem hasBallCoveringProperty_of_subsingleton [Subsingleton X] :
    HasBallCoveringProperty X :=
  hasUniformBallCoveringProperty_of_subsingleton.hasBallCoveringProperty

/-- **Countable-center UBCP criterion**: if `A ⊆ X` is a countable norm-bounded set (`‖a‖ ≤ R`
with `R > 0`) and `η > 0` is a uniform norm gap such that every unit vector `u` satisfies
`‖u - a‖ < ‖a‖ - η` for some `a ∈ A`, then `X` has the uniform ball-covering property. -/
theorem hasUniformBallCoveringProperty_of_countable_centers {A : Set X} {R η : ℝ}
    (hA : A.Countable) (hR : 0 < R) (hη : 0 < η) (hAR : ∀ a ∈ A, ‖a‖ ≤ R)
    (hcov : ∀ u ∈ Metric.sphere (0 : X) 1, ∃ a ∈ A, ‖u - a‖ < ‖a‖ - η) :
    HasUniformBallCoveringProperty X := by
  let A₀ : Set X := {a ∈ A | η < ‖a‖}
  let s : Set (X × ℝ) := (fun a ↦ (a, ‖a‖ - η / 2)) '' A₀
  refine ⟨s, R, η / 2, (hA.mono (Set.sep_subset _ _)).image _, hR, half_pos hη, ?_, ?_⟩
  · rintro _ ⟨a, ⟨haA, -⟩, rfl⟩
    refine ⟨by linarith [hAR a haA], Set.disjoint_left.mpr fun y hya hy0 ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hya
    rw [Metric.mem_ball, dist_zero_right] at hy0
    have htri : ‖a‖ ≤ ‖y‖ + ‖a - y‖ := norm_le_insert' a y
    linarith
  · intro u hu
    obtain ⟨a, haA, hua⟩ := hcov u hu
    have haη : η < ‖a‖ := by linarith [norm_nonneg (u - a)]
    refine Set.mem_iUnion₂.mpr ⟨(a, ‖a‖ - η / 2), ⟨a, ⟨haA, haη⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    linarith

/-- Every separable seminormed additive commutative group has the uniform ball-covering
property. -/
theorem hasUniformBallCoveringProperty_of_separableSpace [TopologicalSpace.SeparableSpace X] :
    HasUniformBallCoveringProperty X := by
  obtain ⟨A, hAsph, hAcnt, hAclos⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace
      (Metric.sphere (0 : X) 1)).exists_countable_dense_subset
  refine hasUniformBallCoveringProperty_of_countable_centers hAcnt zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (fun a ha ↦ (mem_sphere_zero_iff_norm.mp (hAsph ha)).le)
    (fun u hu ↦ ?_)
  obtain ⟨a, haA, hua⟩ := Metric.mem_closure_iff.mp (hAclos hu) (1 / 2) (by norm_num)
  refine ⟨a, haA, ?_⟩
  have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (hAsph haA)
  rw [dist_eq_norm] at hua
  linarith

/-- Every separable seminormed additive commutative group has the strong ball-covering property. -/
theorem hasStrongBallCoveringProperty_of_separableSpace [TopologicalSpace.SeparableSpace X] :
    HasStrongBallCoveringProperty X :=
  hasUniformBallCoveringProperty_of_separableSpace.hasStrongBallCoveringProperty

/-- Every separable seminormed additive commutative group has the ball-covering property. -/
theorem hasBallCoveringProperty_of_separableSpace [TopologicalSpace.SeparableSpace X] :
    HasBallCoveringProperty X :=
  hasUniformBallCoveringProperty_of_separableSpace.hasBallCoveringProperty

/-- **Sequential obstruction to BCP**: if the unit sphere of `X` is nonempty and for every sequence
`c : ℕ → X` of candidate centers there exists a unit vector `u` with `‖c n‖ ≤ ‖c n - u‖` for all
`n`, then `X` fails the ball-covering property. -/
theorem not_hasBallCoveringProperty_of_forall_seq_exists_sphere
    (hsph : (Metric.sphere (0 : X) 1).Nonempty)
    (h : ∀ c : ℕ → X, ∃ u ∈ Metric.sphere (0 : X) 1, ∀ n, ‖c n‖ ≤ ‖c n - u‖) :
    ¬ HasBallCoveringProperty X := by
  rintro ⟨s, hsc, h0, hcov⟩
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · obtain ⟨u₀, hu₀⟩ := hsph
    simpa using hcov hu₀
  · obtain ⟨p, rfl⟩ := hsc.exists_eq_range hsne
    obtain ⟨u, husph, hu⟩ := h fun n ↦ (p n).1
    obtain ⟨_, ⟨n, rfl⟩, hun⟩ := Set.mem_iUnion₂.mp (hcov husph)
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hun
    have hmem : (0 : X) ∈ Metric.ball (p n).1 (p n).2 := by
      rw [Metric.mem_ball, dist_zero_left]
      exact (hu n).trans_lt hun
    exact h0 (p n) (Set.mem_range_self n) hmem

/-- Every `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) has the uniform ball-covering property. -/
theorem hasUniformBallCoveringProperty_rclike (𝕜 : Type*) [RCLike 𝕜] :
    HasUniformBallCoveringProperty 𝕜 := by
  let f : ℝ × ℝ → 𝕜 := fun p ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I
  have hf_surj : Function.Surjective f := fun z ↦ ⟨(RCLike.re z, RCLike.im z), RCLike.re_add_im z⟩
  have hf_cont : Continuous f :=
    (RCLike.continuous_ofReal.comp continuous_fst).add
      ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have : TopologicalSpace.SeparableSpace 𝕜 := hf_surj.denseRange.separableSpace hf_cont
  exact hasUniformBallCoveringProperty_of_separableSpace

/-- Every `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) has the strong ball-covering property. -/
theorem hasStrongBallCoveringProperty_rclike (𝕜 : Type*) [RCLike 𝕜] :
    HasStrongBallCoveringProperty 𝕜 :=
  (hasUniformBallCoveringProperty_rclike 𝕜).hasStrongBallCoveringProperty

/-- Every `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) has the ball-covering property. -/
theorem hasBallCoveringProperty_rclike (𝕜 : Type*) [RCLike 𝕜] :
    HasBallCoveringProperty 𝕜 :=
  (hasUniformBallCoveringProperty_rclike 𝕜).hasBallCoveringProperty

/-- The real line `ℝ` has the uniform ball-covering property. -/
theorem hasUniformBallCoveringProperty_real : HasUniformBallCoveringProperty ℝ :=
  hasUniformBallCoveringProperty_of_separableSpace

/-- The real line `ℝ` has the strong ball-covering property. -/
theorem hasStrongBallCoveringProperty_real : HasStrongBallCoveringProperty ℝ :=
  hasStrongBallCoveringProperty_of_separableSpace

/-- The real line `ℝ` has the ball-covering property. -/
theorem hasBallCoveringProperty_real : HasBallCoveringProperty ℝ :=
  hasBallCoveringProperty_of_separableSpace

/-- The complex plane `ℂ` has the uniform ball-covering property. -/
theorem hasUniformBallCoveringProperty_complex : HasUniformBallCoveringProperty ℂ :=
  hasUniformBallCoveringProperty_rclike ℂ

/-- The complex plane `ℂ` has the strong ball-covering property. -/
theorem hasStrongBallCoveringProperty_complex : HasStrongBallCoveringProperty ℂ :=
  hasStrongBallCoveringProperty_rclike ℂ

/-- The complex plane `ℂ` has the ball-covering property. -/
theorem hasBallCoveringProperty_complex : HasBallCoveringProperty ℂ :=
  hasBallCoveringProperty_rclike ℂ

end CriteriaAndObstructions

end NormedSpace

namespace lp

/-- For any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), the non-separable Hilbert space `ℓ²(ℝ, 𝕜)`
fails the ball-covering property: any countable family of elements in `ℓ²(ℝ, 𝕜)` has countable
joint support, whereas `ℝ` is uncountable. -/
theorem not_hasBallCoveringProperty_real_rclike_two {𝕜 : Type*} [RCLike 𝕜] :
    ¬ NormedSpace.HasBallCoveringProperty (lp (fun _ : ℝ ↦ 𝕜) 2) := by
  classical
  have hsph : (Metric.sphere (0 : lp (fun _ : ℝ ↦ 𝕜) 2) 1).Nonempty := by
    refine ⟨lp.single 2 (0 : ℝ) (1 : 𝕜), ?_⟩
    rw [mem_sphere_zero_iff_norm, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  refine NormedSpace.not_hasBallCoveringProperty_of_forall_seq_exists_sphere hsph fun c ↦ ?_
  have hcnt : (⋃ n, Function.support (c n)).Countable := by
    refine Set.countable_iUnion fun n ↦ ?_
    have hsum : Summable (fun t : ℝ ↦ ‖(c n) t‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp (c n)).summable (by norm_num)
    refine hsum.countable_support.mono fun t ht ↦ ?_
    rw [Function.mem_support] at ht ⊢
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr ht) _).ne'
  have hex : ∃ t : ℝ, t ∉ ⋃ n, Function.support (c n) := by
    by_contra! hall
    exact Cardinal.not_countable_real (Set.eq_univ_of_forall hall ▸ hcnt)
  obtain ⟨t, ht⟩ := hex
  let u : lp (fun _ : ℝ ↦ 𝕜) 2 := lp.single 2 t (1 : 𝕜)
  have hu_sph : u ∈ Metric.sphere (0 : lp (fun _ : ℝ ↦ 𝕜) 2) 1 := by
    rw [mem_sphere_zero_iff_norm, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  refine ⟨u, hu_sph, fun n ↦ lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun s ↦ ?_⟩
  obtain rfl | hst := eq_or_ne s t
  · have hct : (c n) s = 0 := by
      by_contra hne
      exact ht (Set.mem_iUnion.mpr ⟨n, hne⟩)
    simp [hct]
  · simp [u, Pi.single_eq_of_ne hst]

/-- For any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), the non-separable Hilbert space `ℓ²(ℝ, 𝕜)`
fails the strong ball-covering property. -/
theorem not_hasStrongBallCoveringProperty_real_rclike_two {𝕜 : Type*} [RCLike 𝕜] :
    ¬ NormedSpace.HasStrongBallCoveringProperty (lp (fun _ : ℝ ↦ 𝕜) 2) :=
  fun h ↦ not_hasBallCoveringProperty_real_rclike_two h.hasBallCoveringProperty

/-- For any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), the non-separable Hilbert space `ℓ²(ℝ, 𝕜)`
fails the uniform ball-covering property. -/
theorem not_hasUniformBallCoveringProperty_real_rclike_two {𝕜 : Type*} [RCLike 𝕜] :
    ¬ NormedSpace.HasUniformBallCoveringProperty (lp (fun _ : ℝ ↦ 𝕜) 2) :=
  fun h ↦ not_hasBallCoveringProperty_real_rclike_two h.hasBallCoveringProperty

/-- The non-separable Hilbert space `ℓ²(ℝ, ℝ)` fails the ball-covering property: any countable
family of elements in `ℓ²(ℝ, ℝ)` has countable joint support, whereas `ℝ` is uncountable. -/
theorem not_hasBallCoveringProperty_real_two :
    ¬ NormedSpace.HasBallCoveringProperty (lp (fun _ : ℝ ↦ ℝ) 2) :=
  not_hasBallCoveringProperty_real_rclike_two

end lp
