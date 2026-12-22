module

public import PaperLib.Geometry.Convex.Jung

import TauCeti.Analysis.Convex.Caratheodory

/-!
# Chebyshev Centers, Radii, Affine-Hull Inradius, and Essential Strict Convexity

This module develops Chebyshev centers, Chebyshev radii, diameters, and affine-hull inradii for
subsets of real vector spaces with respect to arbitrary seminorms and norms (including non-Euclidean
norms on finite-dimensional Hausdorff real TVSs without `[NormedAddCommGroup]`):

- **Seminorm balls, continuity, and coercivity**: `Metric.seminormClosedBall`, convexity,
  translation equivariance, continuity (`Metric.continuous_seminorm`), coordinate-basis coercivity
  (`Metric.exists_pos_mul_norm_equivFun_le`), closedness, and compactness of balls.
- **Chebyshev invariants**: `Metric.seminormDiam`, `Metric.seminormEccentricity`,
  `Metric.seminormChebyshevRadius`, `Metric.chebyshevCenters`, and `Metric.seminormInradius`, with
  attainment, compactness/convexity/empty-interior of centers, diameter–radius bounds, translation
  and convex-hull invariances, central symmetry formulas, and affine-hull inradius attainment.
- **Essential strict convexity and uniqueness**: `Seminorm.IsEssentiallyStrictlyConvex`, its
  `SameRay` and nonnegative-scaling characterizations, and uniqueness of Chebyshev centers.
- **Normed bridges and planar witnesses**: equivalence of `StrictConvexSpace ℝ E` with essential
  strict convexity of `normSeminorm ℝ E`, bridges to `Metric.IsCircumcenter` and
  `Metric.circumcenter`, and planar witnesses on `EuclideanSpace ℝ (Fin 2)` and `Fin 2 → ℝ`.

## Main declarations

- `Metric.seminormClosedBall`, `Metric.continuous_seminorm`,
  `Metric.exists_pos_mul_norm_equivFun_le`, `Metric.isClosed_seminormClosedBall`,
  `Metric.isCompact_seminormClosedBall`.
- `Metric.seminormDiam`, `Metric.seminormEccentricity`, `Metric.seminormChebyshevRadius`,
  `Metric.chebyshevCenters`, `Metric.seminormInradius`, `Metric.isGreatest_seminormDiam`,
  `Metric.isGreatest_seminormEccentricity`, `Metric.continuous_seminormEccentricity`,
  `Metric.isLeast_seminormChebyshevRadius`, `Metric.seminormChebyshevRadius_eq_sInf_closedBall`,
  `Metric.chebyshevCenters_nonempty`, `Metric.isCompact_chebyshevCenters`,
  `Metric.convex_chebyshevCenters`, `Metric.interior_chebyshevCenters_eq_empty`,
  `Metric.seminormDiam_le_two_mul_seminormChebyshevRadius`,
  `Metric.seminormChebyshevRadius_le_seminormDiam`, `Metric.isGreatest_seminormInradius`.
- `Seminorm.IsEssentiallyStrictlyConvex`, `Seminorm.isEssentiallyStrictlyConvex_iff_sameRay`,
  `Seminorm.isEssentiallyStrictlyConvex_iff_exists_nonneg_smul`,
  `Metric.chebyshevCenters_subsingleton_of_isEssentiallyStrictlyConvex`,
  `Metric.existsUnique_chebyshevCenters_of_isEssentiallyStrictlyConvex`.
- `Seminorm.strictConvexSpace_iff_isEssentiallyStrictlyConvex`,
  `Metric.mem_chebyshevCenters_normSeminorm_iff_isCircumcenter`,
  `Metric.mem_chebyshevCenters_normSeminorm_iff_eq_circumcenter`,
  `Seminorm.isEssentiallyStrictlyConvex_normSeminorm_euclideanFinTwo`,
  `Seminorm.not_isEssentiallyStrictlyConvex_normSeminorm_finTwo`,
  `Metric.chebyshevCenters_equilateralTriangleEuclideanFinTwo`,
  `Metric.not_subsingleton_chebyshevCenters_equilateralTriangleFinTwo`.

## References

* Amir Shakouri, Henk J. van Waarde, M. Kanat Camlibel, *Chebyshev centers and radii for sets
  induced by quadratic matrix inequalities*, arXiv:2403.05315 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped NNReal Pointwise Topology

namespace Metric

/-! ### Seminorm Closed Balls, Continuity, and Coercivity -/

section SeminormBall

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Closed ball `{x : E | N (x - c) ≤ r}` of radius `r` centered at `c` for seminorm `N`. -/
def seminormClosedBall (N : Seminorm ℝ E) (c : E) (r : ℝ) : Set E := {x : E | N (x - c) ≤ r}

/-- Definitional unfolding of `Metric.seminormClosedBall`. -/
theorem seminormClosedBall_def (N : Seminorm ℝ E) (c : E) (r : ℝ) :
    seminormClosedBall N c r = {x : E | N (x - c) ≤ r} := rfl

/-- Membership criterion for `Metric.seminormClosedBall`. -/
@[simp, grind =] theorem mem_seminormClosedBall {N : Seminorm ℝ E} {c x : E} {r : ℝ} :
    x ∈ seminormClosedBall N c r ↔ N (x - c) ≤ r := Iff.rfl

/-- Every closed seminorm ball is convex over `ℝ`. -/
theorem convex_seminormClosedBall (N : Seminorm ℝ E) (c : E) (r : ℝ) :
    Convex ℝ (seminormClosedBall N c r) := N.convex_closedBall c r

/-- The center `c` lies in `Metric.seminormClosedBall N c r` whenever `0 ≤ r`. -/
theorem self_mem_seminormClosedBall (N : Seminorm ℝ E) (c : E) {r : ℝ} (hr : 0 ≤ r) :
    c ∈ seminormClosedBall N c r := N.mem_closedBall_self hr

/-- Translation of a closed seminorm ball by `x₀` shifts its center by `x₀`. -/
@[simp, grind =] theorem seminormClosedBall_vadd (N : Seminorm ℝ E) (x₀ c : E) (r : ℝ) :
    x₀ +ᵥ seminormClosedBall N c r = seminormClosedBall N (x₀ + c) r := N.vadd_closedBall

end SeminormBall

section TVS

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- Every real seminorm on a finite-dimensional Hausdorff real TVS is continuous. -/
theorem continuous_seminorm (N : Seminorm ℝ E) : Continuous N := by
  let b := Module.finBasis ℝ E; let d := Module.finrank ℝ E
  let M : ℝ≥0 := ⟨∑ i : Fin d, N (b i), Finset.sum_nonneg fun i _ ↦ apply_nonneg N (b i)⟩
  let q : Seminorm ℝ E := (normSeminorm ℝ (Fin d → ℝ)).comp b.equivFun.toLinearMap
  have hq : Continuous q :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap)
  have hMq : Continuous ((M • q : Seminorm ℝ E) : E → ℝ) := by
    change Continuous (fun x ↦ (M : ℝ) * q x); exact continuous_const.mul hq
  refine Seminorm.continuous_of_le hMq fun x ↦ ?_
  have hle_i (i : Fin d) : |b.equivFun x i| ≤ ‖b.equivFun x‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (b.equivFun x) i
  calc
    N x = N (∑ i : Fin d, b.equivFun x i • b i) := congrArg N (b.sum_equivFun x).symm
    _ ≤ ∑ i : Fin d, N (b.equivFun x i • b i) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
    _ = ∑ i : Fin d, |b.equivFun x i| * N (b i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ‖b.equivFun x‖ * N (b i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle_i i) (apply_nonneg N _)
    _ = (M • q) x := by
        rw [← Finset.mul_sum]
        change ‖b.equivFun x‖ * ∑ i : Fin d, N (b i) = (∑ i : Fin d, N (b i)) * ‖b.equivFun x‖
        ring

/-- Positive-definite seminorms on finite-dimensional Hausdorff real TVSs dominate a positive
multiple of the coordinate sup norm on `Module.finBasis ℝ E`. -/
theorem exists_pos_mul_norm_equivFun_le (N : Seminorm ℝ E) (hN : ∀ x, N x = 0 → x = 0) :
    ∃ C > 0, ∀ x : E, C * ‖(Module.finBasis ℝ E).equivFun x‖ ≤ N x := by
  let b := Module.finBasis ℝ E; let d := Module.finrank ℝ E
  let S : Set (Fin d → ℝ) := sphere (0 : Fin d → ℝ) 1
  have hunit {y : Fin d → ℝ} (hy : 0 < ‖y‖) : (‖y‖⁻¹ • y) ∈ S := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy.ne']
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hnorm0 : ‖b.equivFun x‖ = 0 := by
      by_contra hne
      have hmem := hunit (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
      rw [hS_emp] at hmem
      exact hmem
    rw [hnorm0, mul_zero]; exact apply_nonneg N x
  · let f : (Fin d → ℝ) → ℝ := fun y ↦ N (b.equivFun.symm y)
    have hf : Continuous f := (continuous_seminorm N).comp
      (LinearMap.continuous_of_finiteDimensional b.equivFun.symm.toLinearMap)
    obtain ⟨y₀, hy₀S, hy₀min⟩ :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hS_ne hf.continuousOn
    have hy₀_ne : y₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hy₀S]; norm_num)
    have hby₀_ne : b.equivFun.symm y₀ ≠ 0 := fun h ↦
      hy₀_ne (b.equivFun.symm.injective (h.trans (map_zero b.equivFun.symm).symm))
    refine ⟨f y₀, lt_of_le_of_ne (apply_nonneg N _) (fun h ↦ hby₀_ne (hN _ h.symm)), fun x ↦ ?_⟩
    by_cases hx0 : b.equivFun x = 0
    · rw [hx0, norm_zero, mul_zero]; exact apply_nonneg N x
    · have hpos : 0 < ‖b.equivFun x‖ := norm_pos_iff.2 hx0
      have hfu : f (‖b.equivFun x‖⁻¹ • b.equivFun x) = ‖b.equivFun x‖⁻¹ * N x := by
        dsimp only [f]
        rw [map_smul, b.equivFun.symm_apply_apply, map_smul_eq_mul, norm_inv, norm_norm]
      calc
        f y₀ * ‖b.equivFun x‖ ≤ (‖b.equivFun x‖⁻¹ * N x) * ‖b.equivFun x‖ :=
          mul_le_mul_of_nonneg_right (hfu ▸ hy₀min (hunit hpos)) hpos.le
        _ = N x := by rw [mul_assoc, mul_comm (N x), ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Every closed seminorm ball in a finite-dimensional Hausdorff real TVS is closed. -/
theorem isClosed_seminormClosedBall (N : Seminorm ℝ E) (c : E) (r : ℝ) :
    IsClosed (seminormClosedBall N c r) :=
  isClosed_Iic.preimage ((continuous_seminorm N).comp (continuous_id.sub continuous_const))

/-- Every closed seminorm ball of a positive-definite seminorm on a finite-dimensional Hausdorff
real TVS is compact. -/
theorem isCompact_seminormClosedBall (N : Seminorm ℝ E) (hN : ∀ x, N x = 0 → x = 0)
    (c : E) (r : ℝ) : IsCompact (seminormClosedBall N c r) := by
  obtain ⟨C, hC_pos, hC_le⟩ := exists_pos_mul_norm_equivFun_le N hN
  let e := (Module.finBasis ℝ E).equivFunL
  have hsub : e '' seminormClosedBall N c r ⊆ closedBall (e c) (r / C) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_eq_norm, ← map_sub, le_div_iff₀' hC_pos]
    exact (hC_le (x - c)).trans hx
  exact e.toHomeomorph.isCompact_image.1 <| (isCompact_closedBall (e c) (r / C)).of_isClosed_subset
    (e.toHomeomorph.isClosed_image.2 (isClosed_seminormClosedBall N c r)) hsub

end TVS

/-! ### Diameter, Eccentricity, Chebyshev Radius, Chebyshev Centers, and Affine Inradius -/

section InvariantsBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Diameter `sSup (N '' (X - X))` of `X ⊆ E` with respect to seminorm `N`. -/
noncomputable def seminormDiam (N : Seminorm ℝ E) (X : Set E) : ℝ := sSup (N '' (X - X))

/-- Definitional unfolding of `Metric.seminormDiam`. -/
theorem seminormDiam_def (N : Seminorm ℝ E) (X : Set E) :
    seminormDiam N X = sSup (N '' (X - X)) := rfl

@[simp, grind =] theorem seminormDiam_empty (N : Seminorm ℝ E) : seminormDiam N ∅ = 0 := by
  simp [seminormDiam]

@[simp, grind =] theorem seminormDiam_singleton (N : Seminorm ℝ E) (x : E) :
    seminormDiam N {x} = 0 := by simp [seminormDiam]

/-- The seminorm diameter is always nonnegative. -/
theorem seminormDiam_nonneg (N : Seminorm ℝ E) (X : Set E) : 0 ≤ seminormDiam N X :=
  Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact apply_nonneg N _

/-- Upper bound criterion for `Metric.seminormDiam` on nonempty sets. -/
theorem seminormDiam_le (N : Seminorm ℝ E) {X : Set E} (hX : X.Nonempty) {r : ℝ}
    (hr : ∀ x ∈ X, ∀ y ∈ X, N (x - y) ≤ r) : seminormDiam N X ≤ r := by
  refine csSup_le ((hX.sub hX).image N) ?_
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩; exact hr x hx y hy

/-- Eccentricity `sSup ((fun x ↦ N (c - x)) '' X)` of `X ⊆ E` about `c : E`. -/
noncomputable def seminormEccentricity (N : Seminorm ℝ E) (X : Set E) (c : E) : ℝ :=
  sSup ((fun x ↦ N (c - x)) '' X)

/-- Definitional unfolding of `Metric.seminormEccentricity`. -/
theorem seminormEccentricity_def (N : Seminorm ℝ E) (X : Set E) (c : E) :
    seminormEccentricity N X c = sSup ((fun x ↦ N (c - x)) '' X) := rfl

@[simp, grind =] theorem seminormEccentricity_empty (N : Seminorm ℝ E) (c : E) :
    seminormEccentricity N ∅ c = 0 := by simp [seminormEccentricity]

@[simp, grind =] theorem seminormEccentricity_singleton (N : Seminorm ℝ E) (a c : E) :
    seminormEccentricity N {a} c = N (c - a) := by simp [seminormEccentricity]

/-- The seminorm eccentricity is always nonnegative. -/
theorem seminormEccentricity_nonneg (N : Seminorm ℝ E) (X : Set E) (c : E) :
    0 ≤ seminormEccentricity N X c :=
  Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact apply_nonneg N _

/-- Upper bound criterion for `Metric.seminormEccentricity` on nonempty sets. -/
theorem seminormEccentricity_le (N : Seminorm ℝ E) {X : Set E} (hX : X.Nonempty) {c : E} {r : ℝ}
    (hr : ∀ x ∈ X, N (c - x) ≤ r) : seminormEccentricity N X c ≤ r := by
  refine csSup_le (hX.image _) ?_; rintro _ ⟨x, hx, rfl⟩; exact hr x hx

/-- Chebyshev radius `sInf (seminormEccentricity N X '' Set.univ)` of `X ⊆ E`. -/
noncomputable def seminormChebyshevRadius (N : Seminorm ℝ E) (X : Set E) : ℝ :=
  sInf (seminormEccentricity N X '' Set.univ)

/-- Definitional unfolding of `Metric.seminormChebyshevRadius`. -/
theorem seminormChebyshevRadius_def (N : Seminorm ℝ E) (X : Set E) :
    seminormChebyshevRadius N X = sInf (seminormEccentricity N X '' Set.univ) := rfl

/-- The Chebyshev radius is always nonnegative. -/
theorem seminormChebyshevRadius_nonneg (N : Seminorm ℝ E) (X : Set E) :
    0 ≤ seminormChebyshevRadius N X :=
  Real.sInf_nonneg <| by rintro _ ⟨c, _, rfl⟩; exact seminormEccentricity_nonneg N X c

/-- The Chebyshev radius is at most the eccentricity about any point `c : E`. -/
theorem seminormChebyshevRadius_le_seminormEccentricity (N : Seminorm ℝ E) (X : Set E) (c : E) :
    seminormChebyshevRadius N X ≤ seminormEccentricity N X c :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact seminormEccentricity_nonneg N X _⟩
    (mem_image_of_mem _ (mem_univ c))

@[simp, grind =] theorem seminormChebyshevRadius_empty (N : Seminorm ℝ E) :
    seminormChebyshevRadius N ∅ = 0 :=
  le_antisymm (by simpa using seminormChebyshevRadius_le_seminormEccentricity N ∅ 0)
    (seminormChebyshevRadius_nonneg N ∅)

@[simp, grind =] theorem seminormChebyshevRadius_singleton (N : Seminorm ℝ E) (a : E) :
    seminormChebyshevRadius N {a} = 0 :=
  le_antisymm (by simpa using seminormChebyshevRadius_le_seminormEccentricity N {a} a)
    (seminormChebyshevRadius_nonneg N {a})

/-- Set `{c : E | ∀ x ∈ X, N (c - x) ≤ seminormChebyshevRadius N X}` of Chebyshev centers of `X`. -/
def chebyshevCenters (N : Seminorm ℝ E) (X : Set E) : Set E :=
  {c : E | ∀ x ∈ X, N (c - x) ≤ seminormChebyshevRadius N X}

/-- Definitional unfolding of `Metric.chebyshevCenters`. -/
theorem chebyshevCenters_def (N : Seminorm ℝ E) (X : Set E) :
    chebyshevCenters N X = {c : E | ∀ x ∈ X, N (c - x) ≤ seminormChebyshevRadius N X} := rfl

/-- Membership criterion for `Metric.chebyshevCenters`. -/
@[simp, grind =] theorem mem_chebyshevCenters {N : Seminorm ℝ E} {X : Set E} {c : E} :
    c ∈ chebyshevCenters N X ↔ ∀ x ∈ X, N (c - x) ≤ seminormChebyshevRadius N X := Iff.rfl

@[simp, grind =] theorem chebyshevCenters_empty (N : Seminorm ℝ E) :
    chebyshevCenters N ∅ = univ := by ext; simp

@[simp, grind =] theorem chebyshevCenters_singleton (N : Seminorm ℝ E)
    (hN : ∀ x, N x = 0 → x = 0) (a : E) : chebyshevCenters N {a} = {a} := by
  ext c
  simp only [mem_chebyshevCenters, mem_singleton_iff, forall_eq, seminormChebyshevRadius_singleton]
  exact ⟨fun h ↦ sub_eq_zero.1 (hN _ (le_antisymm h (apply_nonneg N _))), fun h ↦ by simp [h]⟩

/-- The set of Chebyshev centers is convex over `ℝ`. -/
theorem convex_chebyshevCenters (N : Seminorm ℝ E) (X : Set E) :
    Convex ℝ (chebyshevCenters N X) := by
  have heq :
      chebyshevCenters N X = ⋂ x ∈ X, seminormClosedBall N x (seminormChebyshevRadius N X) := by
    ext c; simp only [mem_chebyshevCenters, mem_iInter, mem_seminormClosedBall]
  rw [heq]; exact convex_iInter₂ fun x _ ↦ convex_seminormClosedBall N x _

/-- Affine-hull inradius `sSup {ρ ≥ 0 | seminormClosedBall N c ρ ∩ affineSpan ℝ X ⊆ X}`. -/
noncomputable def seminormInradius (N : Seminorm ℝ E) (X : Set E) (c : E) : ℝ :=
  sSup {ρ : ℝ | 0 ≤ ρ ∧ seminormClosedBall N c ρ ∩ (affineSpan ℝ X : Set E) ⊆ X}

/-- Definitional unfolding of `Metric.seminormInradius`. -/
theorem seminormInradius_def (N : Seminorm ℝ E) (X : Set E) (c : E) :
    seminormInradius N X c =
      sSup {ρ : ℝ | 0 ≤ ρ ∧ seminormClosedBall N c ρ ∩ (affineSpan ℝ X : Set E) ⊆ X} := rfl

/-- The affine-hull seminorm inradius is always nonnegative. -/
theorem seminormInradius_nonneg (N : Seminorm ℝ E) (X : Set E) (c : E) :
    0 ≤ seminormInradius N X c := Real.sSup_nonneg fun _ h ↦ h.1

end InvariantsBasic

section TranslationInvariance

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Translation invariance of `Metric.seminormDiam`. -/
@[simp, grind =] theorem seminormDiam_vadd (N : Seminorm ℝ E) (x₀ : E) (X : Set E) :
    seminormDiam N (x₀ +ᵥ X) = seminormDiam N X := by
  have hsub : (x₀ +ᵥ X) - (x₀ +ᵥ X) = X - X := by
    ext z; simp only [Set.mem_sub, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨x, hx, hxx⟩, _, ⟨y, hy, hyy⟩, hxy⟩ ↦
        ⟨x, hx, y, hy, by subst hxx hyy hxy; abel⟩,
      fun ⟨x, hx, y, hy, hxy⟩ ↦
        ⟨x₀ + x, ⟨x, hx, rfl⟩, x₀ + y, ⟨y, hy, rfl⟩, by subst hxy; abel⟩⟩
  rw [seminormDiam_def, seminormDiam_def, hsub]

/-- Translation invariance of `Metric.seminormEccentricity`. -/
@[simp, grind =] theorem seminormEccentricity_vadd (N : Seminorm ℝ E) (x₀ : E) (X : Set E)
    (c : E) : seminormEccentricity N (x₀ +ᵥ X) (x₀ + c) = seminormEccentricity N X c := by
  have himg : ((fun y ↦ N ((x₀ + c) - y)) '' (x₀ +ᵥ X)) = ((fun x ↦ N (c - x)) '' X) := by
    ext r; simp only [mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨x, hx, hxx⟩, hxr⟩ ↦ ⟨x, hx, by subst hxx hxr; congr 1; abel⟩,
      fun ⟨x, hx, hxr⟩ ↦ ⟨x₀ + x, ⟨x, hx, rfl⟩, by subst hxr; congr 1; abel⟩⟩
  rw [seminormEccentricity_def, seminormEccentricity_def, himg]

/-- Translation invariance of `Metric.seminormChebyshevRadius`. -/
@[simp, grind =] theorem seminormChebyshevRadius_vadd (N : Seminorm ℝ E) (x₀ : E) (X : Set E) :
    seminormChebyshevRadius N (x₀ +ᵥ X) = seminormChebyshevRadius N X := by
  have himg : (seminormEccentricity N (x₀ +ᵥ X) '' univ) = (seminormEccentricity N X '' univ) := by
    ext r; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c - x₀, by rw [← hc, ← seminormEccentricity_vadd, add_sub_cancel]⟩,
      fun ⟨c, hc⟩ ↦ ⟨x₀ + c, by rw [seminormEccentricity_vadd, hc]⟩⟩
  rw [seminormChebyshevRadius_def, seminormChebyshevRadius_def, himg]

/-- Translation equivariance of `Metric.chebyshevCenters`. -/
@[simp, grind =] theorem chebyshevCenters_vadd (N : Seminorm ℝ E) (x₀ : E) (X : Set E) :
    chebyshevCenters N (x₀ +ᵥ X) = x₀ +ᵥ chebyshevCenters N X := by
  ext c; simp only [mem_chebyshevCenters, mem_vadd_set, vadd_eq_add, seminormChebyshevRadius_vadd]
  refine ⟨fun hc ↦ ⟨c - x₀, fun x hx ↦ ?_, add_sub_cancel _ _⟩,
    fun ⟨d, hd, hdc⟩ y ⟨x, hx, hy⟩ ↦ ?_⟩
  · simpa only [show c - (x₀ + x) = c - x₀ - x by abel] using hc (x₀ + x) ⟨x, hx, rfl⟩
  · subst hdc hy; rw [show x₀ + d - (x₀ + x) = d - x by abel]; exact hd x hx

/-- Translation invariance of `Metric.seminormInradius`. -/
@[simp, grind =] theorem seminormInradius_vadd (N : Seminorm ℝ E) (x₀ : E) (X : Set E) (c : E) :
    seminormInradius N (x₀ +ᵥ X) (x₀ + c) = seminormInradius N X c := by
  have hset :
      {ρ : ℝ | 0 ≤ ρ ∧ seminormClosedBall N (x₀ + c) ρ ∩ (affineSpan ℝ (x₀ +ᵥ X) : Set E) ⊆
          x₀ +ᵥ X} =
        {ρ : ℝ | 0 ≤ ρ ∧ seminormClosedBall N c ρ ∩ (affineSpan ℝ X : Set E) ⊆ X} := by
    ext ρ; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
    have haff : (affineSpan ℝ (x₀ +ᵥ X) : Set E) = x₀ +ᵥ (affineSpan ℝ X : Set E) := by
      rw [← AffineSubspace.pointwise_vadd_span, AffineSubspace.coe_pointwise_vadd]
    rw [haff, ← seminormClosedBall_vadd, ← vadd_set_inter]; exact vadd_set_subset_vadd_set_iff
  rw [seminormInradius_def, seminormInradius_def, hset]

end TranslationInvariance

section TVSHelpers

private lemma isCompact_sub_self {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {X : Set E} (hcomp : IsCompact X) : IsCompact (X - X) := by
  have hsub : X - X = (fun p : E × E ↦ p.1 - p.2) '' (X ×ˢ X) := by ext z; simp [Set.mem_sub]
  rw [hsub]; exact (hcomp.prod hcomp).image (continuous_fst.sub continuous_snd)

private lemma tendsto_add_smul_zero {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (c v : E) :
    Tendsto (fun t : ℝ ↦ c + t • v) (𝓝 0) (𝓝 c) := by
  have hcont : Continuous (fun t : ℝ ↦ c + t • v) := by fun_prop
  simpa only [zero_smul, add_zero] using hcont.tendsto 0

end TVSHelpers

section TVSInvariants

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- For a nonempty compact set `X`, the seminorm diameter attains its maximum. -/
theorem isGreatest_seminormDiam (N : Seminorm ℝ E) {X : Set E} (hX : X.Nonempty)
    (hcomp : IsCompact X) : IsGreatest (N '' (X - X)) (seminormDiam N X) :=
  ((isCompact_sub_self hcomp).image (continuous_seminorm N)).isGreatest_sSup ((hX.sub hX).image N)

/-- Every difference `x - y` of points in compact `X` has seminorm at most `seminormDiam N X`. -/
theorem apply_sub_le_seminormDiam (N : Seminorm ℝ E) {X : Set E} (hcomp : IsCompact X)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) : N (x - y) ≤ seminormDiam N X :=
  le_csSup ((isCompact_sub_self hcomp).image (continuous_seminorm N)).bddAbove
    ⟨x - y, ⟨x, hx, y, hy, rfl⟩, rfl⟩

/-- For a nonempty compact set `X`, the eccentricity about `c` attains its maximum. -/
theorem isGreatest_seminormEccentricity (N : Seminorm ℝ E) {X : Set E} (hX : X.Nonempty)
    (hcomp : IsCompact X) (c : E) :
    IsGreatest ((fun x ↦ N (c - x)) '' X) (seminormEccentricity N X c) :=
  (hcomp.image ((continuous_seminorm N).comp (continuous_const.sub continuous_id))).isGreatest_sSup
    (hX.image _)

/-- Every point `x` of a compact set `X` satisfies `N (c - x) ≤ seminormEccentricity N X c`. -/
theorem apply_sub_le_seminormEccentricity (N : Seminorm ℝ E) {X : Set E} (hcomp : IsCompact X)
    (c : E) {x : E} (hx : x ∈ X) : N (c - x) ≤ seminormEccentricity N X c :=
  le_csSup (hcomp.image
    ((continuous_seminorm N).comp (continuous_const.sub continuous_id))).bddAbove
    (mem_image_of_mem _ hx)

/-- The eccentricity functional `c ↦ Metric.seminormEccentricity N X c` is continuous on compact
`X`. -/
theorem continuous_seminormEccentricity (N : Seminorm ℝ E) {X : Set E} (hcomp : IsCompact X) :
    Continuous (seminormEccentricity N X) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · have hfn : seminormEccentricity N ∅ = fun _ ↦ 0 := funext (seminormEccentricity_empty N)
    rw [hfn]; exact continuous_const
  · rw [continuous_iff_continuousAt]; intro c₀
    have hle_diff (a b : E) :
        seminormEccentricity N X a ≤ N (a - b) + seminormEccentricity N X b :=
      seminormEccentricity_le N hX fun x hx ↦ by
        have htri : N (a - x) ≤ N (a - b) + N (b - x) := by
          simpa only [sub_add_sub_cancel] using map_add_le_add N (a - b) (b - x)
        linarith [apply_sub_le_seminormEccentricity N hcomp b hx]
    have hcont : Continuous (fun c : E ↦ N (c - c₀)) :=
      (continuous_seminorm N).comp (continuous_id.sub continuous_const)
    have htend : Tendsto (fun c : E ↦ N (c - c₀)) (𝓝 c₀) (𝓝 0) := by
      simpa only [sub_self, map_zero] using hcont.tendsto c₀
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun c ↦ ?_) htend)
    rw [Real.dist_eq, abs_sub_le_iff]
    have h2 := hle_diff c₀ c
    rw [map_sub_rev] at h2
    exact ⟨by linarith [hle_diff c c₀], by linarith⟩

/-- For a nonempty compact set `X` and positive-definite seminorm `N`, the Chebyshev radius is
attained as the minimum of `Metric.seminormEccentricity N X`. -/
theorem isLeast_seminormChebyshevRadius (N : Seminorm ℝ E) (hN : ∀ x, N x = 0 → x = 0)
    {X : Set E} (hX : X.Nonempty) (hcomp : IsCompact X) :
    IsLeast (seminormEccentricity N X '' Set.univ) (seminormChebyshevRadius N X) := by
  obtain ⟨x₀, hx₀⟩ := hX
  let K := seminormClosedBall N x₀ (seminormEccentricity N X x₀)
  have hx₀K : x₀ ∈ K := self_mem_seminormClosedBall N x₀ (seminormEccentricity_nonneg N X x₀)
  obtain ⟨c₀, _, hc₀min⟩ := (isCompact_seminormClosedBall N hN x₀ _).exists_isMinOn ⟨x₀, hx₀K⟩
    (continuous_seminormEccentricity N hcomp).continuousOn
  have hc₀_le (c : E) : seminormEccentricity N X c₀ ≤ seminormEccentricity N X c := by
    by_cases hcK : c ∈ K
    · exact hc₀min hcK
    · exact (hc₀min hx₀K).trans ((lt_of_not_ge hcK).le.trans
        (apply_sub_le_seminormEccentricity N hcomp c hx₀))
  have hleast : IsLeast (seminormEccentricity N X '' Set.univ) (seminormEccentricity N X c₀) :=
    ⟨mem_image_of_mem _ (mem_univ c₀), by rintro _ ⟨c, _, rfl⟩; exact hc₀_le c⟩
  rwa [← hleast.csInf_eq] at hleast

/-- The Chebyshev radius equals the infimum of nonnegative radii `ρ` of closed seminorm balls
containing `X`. -/
theorem seminormChebyshevRadius_eq_sInf_closedBall (N : Seminorm ℝ E) {X : Set E}
    (hcomp : IsCompact X) :
    seminormChebyshevRadius N X = sInf {ρ : ℝ | 0 ≤ ρ ∧ ∃ c : E, X ⊆ seminormClosedBall N c ρ} := by
  let S₁ := seminormEccentricity N X '' Set.univ
  have hsub12 : S₁ ⊆ {ρ : ℝ | 0 ≤ ρ ∧ ∃ c : E, X ⊆ seminormClosedBall N c ρ} := by
    rintro _ ⟨c, _, rfl⟩
    exact ⟨seminormEccentricity_nonneg N X c, c, fun x hx ↦ by
      rw [mem_seminormClosedBall, map_sub_rev]
      exact apply_sub_le_seminormEccentricity N hcomp c hx⟩
  have hS₁_ne : S₁.Nonempty := ⟨_, mem_image_of_mem _ (mem_univ 0)⟩
  refine le_antisymm (le_csInf (hS₁_ne.mono hsub12) ?_)
    (csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ hS₁_ne hsub12)
  rintro ρ ⟨hρ, c, hc⟩
  refine (seminormChebyshevRadius_le_seminormEccentricity N X c).trans ?_
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simpa using hρ
  · exact seminormEccentricity_le N hX fun x hx ↦ by rw [map_sub_rev]; exact hc hx

/-- A point `c` is a Chebyshev center of compact `X` iff its eccentricity equals
`Metric.seminormChebyshevRadius N X`. -/
theorem mem_chebyshevCenters_iff_seminormEccentricity_eq (N : Seminorm ℝ E) {X : Set E}
    (hcomp : IsCompact X) {c : E} :
    c ∈ chebyshevCenters N X ↔ seminormEccentricity N X c = seminormChebyshevRadius N X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · exact ⟨fun hc ↦ le_antisymm (seminormEccentricity_le N hX hc)
      (seminormChebyshevRadius_le_seminormEccentricity N X c),
      fun heq x hx ↦ heq ▸ apply_sub_le_seminormEccentricity N hcomp c hx⟩

/-- Every nonempty compact set admits a Chebyshev center for any positive-definite seminorm. -/
theorem chebyshevCenters_nonempty (N : Seminorm ℝ E) (hN : ∀ x, N x = 0 → x = 0)
    {X : Set E} (hX : X.Nonempty) (hcomp : IsCompact X) : (chebyshevCenters N X).Nonempty := by
  obtain ⟨⟨c, _, hc_eq⟩, _⟩ := isLeast_seminormChebyshevRadius N hN hX hcomp
  exact ⟨c, (mem_chebyshevCenters_iff_seminormEccentricity_eq N hcomp).2 hc_eq⟩

/-- The set of Chebyshev centers of a nonempty set for a positive-definite seminorm is compact. -/
theorem isCompact_chebyshevCenters (N : Seminorm ℝ E) (hN : ∀ x, N x = 0 → x = 0)
    {X : Set E} (hX : X.Nonempty) : IsCompact (chebyshevCenters N X) := by
  obtain ⟨x₀, hx₀⟩ := hX
  have hclosed : IsClosed (chebyshevCenters N X) := by
    have heq :
        chebyshevCenters N X = ⋂ x ∈ X, seminormClosedBall N x (seminormChebyshevRadius N X) := by
      ext c; simp only [mem_chebyshevCenters, mem_iInter, mem_seminormClosedBall]
    rw [heq]; exact isClosed_biInter fun x _ ↦ isClosed_seminormClosedBall N x _
  exact (isCompact_seminormClosedBall N hN x₀ _).of_isClosed_subset hclosed fun c hc ↦ hc x₀ hx₀

/-- In a nontrivial finite-dimensional Hausdorff real TVS, the set of Chebyshev centers of any
nonempty compact set for a positive-definite seminorm has empty interior. -/
theorem interior_chebyshevCenters_eq_empty [Nontrivial E] (N : Seminorm ℝ E)
    (hN : ∀ x, N x = 0 → x = 0) {X : Set E} (hX : X.Nonempty) (hcomp : IsCompact X) :
    interior (chebyshevCenters N X) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun c hc ↦ ?_
  have hnhds : chebyshevCenters N X ∈ 𝓝 c := mem_interior_iff_mem_nhds.1 hc
  rcases (seminormChebyshevRadius_nonneg N X).eq_or_lt with hR0 | hR_pos
  · obtain ⟨v, hv_ne⟩ := exists_ne (0 : E)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.nhds_basis_ball.eventually_iff.1 ((tendsto_add_smul_zero c v) hnhds)
    obtain ⟨x₀, hx₀⟩ := hX
    have hcx : c = x₀ := sub_eq_zero.1 (hN _ (le_antisymm
      (hR0 ▸ interior_subset hc x₀ hx₀) (apply_nonneg N _)))
    have htx : c + (δ / 2) • v = x₀ := sub_eq_zero.1 (hN _ (le_antisymm
      (hR0 ▸ hδ (x := δ / 2) (by simp [abs_of_pos hδ_pos]; linarith) x₀ hx₀) (apply_nonneg N _)))
    rcases smul_eq_zero.1 (by simpa using htx.trans hcx.symm : (δ / 2) • v = 0) with ht0 | hv0
    · linarith
    · exact hv_ne hv0
  · obtain ⟨x, hx, hNx⟩ := (isGreatest_seminormEccentricity N hX hcomp c).1
    dsimp only at hNx
    rw [(mem_chebyshevCenters_iff_seminormEccentricity_eq N hcomp).1 (interior_subset hc)] at hNx
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.nhds_basis_ball.eventually_iff.1 ((tendsto_add_smul_zero c (c - x)) hnhds)
    have hle := hδ (x := δ / 2) (by simp [abs_of_pos hδ_pos]; linarith) x hx
    rw [show c + (δ / 2) • (c - x) - x = (1 + δ / 2) • (c - x) by module, map_smul_eq_mul,
      Real.norm_of_nonneg (by linarith), hNx] at hle
    nlinarith

/-- Half the seminorm diameter bounds the Chebyshev radius from below. -/
theorem seminormDiam_le_two_mul_seminormChebyshevRadius (N : Seminorm ℝ E) {X : Set E}
    (hcomp : IsCompact X) : (1 / 2 : ℝ) * seminormDiam N X ≤ seminormChebyshevRadius N X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · refine le_csInf ⟨_, mem_image_of_mem _ (mem_univ 0)⟩ ?_
    rintro _ ⟨c, _, rfl⟩
    have hdiam : seminormDiam N X ≤ 2 * seminormEccentricity N X c :=
      seminormDiam_le N hX fun x hx y hy ↦ by
        have h1 : N (x - c) ≤ seminormEccentricity N X c := by
          rw [map_sub_rev]; exact apply_sub_le_seminormEccentricity N hcomp c hx
        have h2 := apply_sub_le_seminormEccentricity N hcomp c hy
        calc
          N (x - y) = N ((x - c) + (c - y)) := by congr 1; abel
          _ ≤ N (x - c) + N (c - y) := map_add_le_add N _ _
          _ ≤ 2 * seminormEccentricity N X c := by linarith
    linarith

/-- The Chebyshev radius of a compact set is at most its seminorm diameter. -/
theorem seminormChebyshevRadius_le_seminormDiam (N : Seminorm ℝ E) {X : Set E}
    (hcomp : IsCompact X) :
    seminormChebyshevRadius N X ≤ seminormDiam N X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · obtain ⟨c₀, hc₀⟩ := hX
    exact (seminormChebyshevRadius_le_seminormEccentricity N X c₀).trans
      (seminormEccentricity_le N ⟨c₀, hc₀⟩ fun x hx ↦ apply_sub_le_seminormDiam N hcomp hc₀ hx)

/-- Convex-hull invariance of `Metric.seminormDiam` for compact sets. -/
theorem seminormDiam_convexHull (N : Seminorm ℝ E) {X : Set E} (hcomp : IsCompact X) :
    seminormDiam N (convexHull ℝ X) = seminormDiam N X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · have hsub1 : ∀ x ∈ X, convexHull ℝ X ⊆ seminormClosedBall N x (seminormDiam N X) := fun x hx ↦
      convexHull_min (fun y hy ↦ by
        rw [mem_seminormClosedBall, map_sub_rev]; exact apply_sub_le_seminormDiam N hcomp hx hy)
        (convex_seminormClosedBall N x _)
    have hsub2 : ∀ y ∈ convexHull ℝ X,
        convexHull ℝ X ⊆ seminormClosedBall N y (seminormDiam N X) := fun y hy ↦
      convexHull_min (fun x hx ↦ by
        rw [mem_seminormClosedBall, map_sub_rev]; exact hsub1 x hx hy)
        (convex_seminormClosedBall N y _)
    exact le_antisymm (seminormDiam_le N hX.convexHull fun x hx y hy ↦ hsub2 y hy hx)
      (seminormDiam_le N hX fun x hx y hy ↦ apply_sub_le_seminormDiam N hcomp.convexHull
        (subset_convexHull ℝ X hx) (subset_convexHull ℝ X hy))

/-- Convex-hull invariance of `Metric.seminormEccentricity` for compact sets. -/
theorem seminormEccentricity_convexHull (N : Seminorm ℝ E) {X : Set E} (hcomp : IsCompact X)
    (c : E) : seminormEccentricity N (convexHull ℝ X) c = seminormEccentricity N X c := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · have hconv_sub : convexHull ℝ X ⊆ seminormClosedBall N c (seminormEccentricity N X c) :=
      convexHull_min (fun x hx ↦ by
        rw [mem_seminormClosedBall, map_sub_rev]
        exact apply_sub_le_seminormEccentricity N hcomp c hx) (convex_seminormClosedBall N c _)
    exact le_antisymm
      (seminormEccentricity_le N hX.convexHull fun y hy ↦ by rw [map_sub_rev]; exact hconv_sub hy)
      (seminormEccentricity_le N hX fun x hx ↦
        apply_sub_le_seminormEccentricity N hcomp.convexHull c (subset_convexHull ℝ X hx))

/-- Convex-hull invariance of `Metric.seminormChebyshevRadius` for compact sets. -/
theorem seminormChebyshevRadius_convexHull (N : Seminorm ℝ E) {X : Set E} (hcomp : IsCompact X) :
    seminormChebyshevRadius N (convexHull ℝ X) = seminormChebyshevRadius N X := by
  simp_rw [seminormChebyshevRadius_def, seminormEccentricity_convexHull N hcomp]

/-- Convex-hull invariance of `Metric.chebyshevCenters` for compact sets. -/
theorem chebyshevCenters_convexHull (N : Seminorm ℝ E) {X : Set E} (hcomp : IsCompact X) :
    chebyshevCenters N (convexHull ℝ X) = chebyshevCenters N X := by
  ext c
  rw [mem_chebyshevCenters_iff_seminormEccentricity_eq N hcomp.convexHull,
    mem_chebyshevCenters_iff_seminormEccentricity_eq N hcomp,
    seminormEccentricity_convexHull N hcomp, seminormChebyshevRadius_convexHull N hcomp]

/-- For a centrally symmetric (`∀ x ∈ X, -x ∈ X`) nonempty compact set `X`, the Chebyshev radius
equals the eccentricity about the origin. -/
theorem seminormChebyshevRadius_eq_seminormEccentricity_zero_of_neg_mem (N : Seminorm ℝ E)
    {X : Set E} (hX : X.Nonempty) (hcomp : IsCompact X) (hneg : ∀ x ∈ X, -x ∈ X) :
    seminormChebyshevRadius N X = seminormEccentricity N X 0 := by
  refine le_antisymm (seminormChebyshevRadius_le_seminormEccentricity N X 0)
    (le_csInf ⟨_, mem_image_of_mem _ (mem_univ 0)⟩ ?_)
  rintro _ ⟨c, _, rfl⟩
  refine seminormEccentricity_le N hX fun x hx ↦ ?_
  have h1 := apply_sub_le_seminormEccentricity N hcomp c hx
  have h2 := apply_sub_le_seminormEccentricity N hcomp c (hneg x hx)
  have htwo : 2 * N (0 - x) ≤ 2 * seminormEccentricity N X c := by
    calc
      2 * N (0 - x) = N ((2 : ℝ) • x) := by
          rw [zero_sub, map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg zero_le_two]
      _ = N ((c - (-x)) - (c - x)) := by congr 1; module
      _ ≤ N (c - (-x)) + N (c - x) := map_sub_le_add N _ _
      _ ≤ 2 * seminormEccentricity N X c := by linarith
  linarith

/-- For a centrally symmetric nonempty compact set `X`, `0` is a Chebyshev center. -/
theorem zero_mem_chebyshevCenters_of_neg_mem (N : Seminorm ℝ E) {X : Set E} (hX : X.Nonempty)
    (hcomp : IsCompact X) (hneg : ∀ x ∈ X, -x ∈ X) : (0 : E) ∈ chebyshevCenters N X := by
  rw [mem_chebyshevCenters_iff_seminormEccentricity_eq N hcomp]
  exact (seminormChebyshevRadius_eq_seminormEccentricity_zero_of_neg_mem N hX hcomp hneg).symm

/-- For a centrally symmetric nonempty compact set `X`,
`seminormDiam N X = 2 * seminormChebyshevRadius N X`. -/
theorem seminormDiam_eq_two_mul_seminormChebyshevRadius_of_neg_mem (N : Seminorm ℝ E) {X : Set E}
    (hX : X.Nonempty) (hcomp : IsCompact X) (hneg : ∀ x ∈ X, -x ∈ X) :
    seminormDiam N X = 2 * seminormChebyshevRadius N X := by
  refine le_antisymm (by linarith [seminormDiam_le_two_mul_seminormChebyshevRadius N hcomp]) ?_
  rw [seminormChebyshevRadius_eq_seminormEccentricity_zero_of_neg_mem N hX hcomp hneg]
  have hle : seminormEccentricity N X 0 ≤ (1 / 2 : ℝ) * seminormDiam N X :=
    seminormEccentricity_le N hX fun x hx ↦ by
      have hsub := apply_sub_le_seminormDiam N hcomp hx (hneg x hx)
      have h2 : 2 * N (0 - x) = N (x - (-x)) := by
        rw [zero_sub, map_neg_eq_map, show x - (-x) = (2 : ℝ) • x by module,
          map_smul_eq_mul, Real.norm_of_nonneg zero_le_two]
      linarith
  linarith

/-- Attainment of the affine-hull inradius for a compact set `X` with nontrivial affine hull and
`c ∈ X` under a positive-definite seminorm `N`. -/
theorem isGreatest_seminormInradius (N : Seminorm ℝ E) (hN : ∀ x, N x = 0 → x = 0)
    {X : Set E} (hcomp : IsCompact X) {c : E} (hc : c ∈ X)
    (hnt : (affineSpan ℝ X : Set E).Nontrivial) :
    IsGreatest {ρ : ℝ | 0 ≤ ρ ∧ seminormClosedBall N c ρ ∩ (affineSpan ℝ X : Set E) ⊆ X}
      (seminormInradius N X c) := by
  let S := {ρ : ℝ | 0 ≤ ρ ∧ seminormClosedBall N c ρ ∩ (affineSpan ℝ X : Set E) ⊆ X}
  have hc_aff : c ∈ affineSpan ℝ X := subset_affineSpan ℝ X hc
  have h0_mem : (0 : ℝ) ∈ S := ⟨le_rfl, fun y ⟨hy_ball, _⟩ ↦ by
    rwa [sub_eq_zero.1 (hN _ (le_antisymm hy_ball (apply_nonneg N _)))]⟩
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨a, ha, b, hb, hab⟩ := hnt
    have hv_dir : a - b ∈ (affineSpan ℝ X).direction := AffineSubspace.vsub_mem_direction ha hb
    have hv_pos : 0 < N (a - b) :=
      lt_of_le_of_ne (apply_nonneg N _) (fun h ↦ sub_ne_zero.2 hab (hN _ h.symm))
    refine ⟨seminormEccentricity N X c, fun ρ ⟨hρ, hsub⟩ ↦ ?_⟩
    by_contra! hgt
    have ht_pos : 0 < ρ / N (a - b) :=
      div_pos (by linarith [seminormEccentricity_nonneg N X c]) hv_pos
    let y := c + (ρ / N (a - b)) • (a - b)
    have hy_aff : y ∈ (affineSpan ℝ X : Set E) := by
      rw [SetLike.mem_coe, show y = ((ρ / N (a - b)) • (a - b)) +ᵥ c by simp [y, add_comm]]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ (ρ / N (a - b)) hv_dir) hc_aff
    have hNy : N (y - c) = ρ := by
      rw [show y - c = (ρ / N (a - b)) • (a - b) by simp [y], map_smul_eq_mul,
        Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hv_pos.ne']
    have hle := apply_sub_le_seminormEccentricity N hcomp c (hsub ⟨hNy.le, hy_aff⟩)
    rw [map_sub_rev, hNy] at hle; linarith
  let ρ₀ := sSup S
  have hρ₀_nonneg : 0 ≤ ρ₀ := le_csSup hS_bdd h0_mem
  refine ⟨⟨hρ₀_nonneg, fun y ⟨hy_ball, hy_aff⟩ ↦ ?_⟩, fun _ h ↦ le_csSup hS_bdd h⟩
  rcases hρ₀_nonneg.eq_or_lt with h0 | hpos
  · change N (y - c) ≤ ρ₀ at hy_ball
    exact (sub_eq_zero.1 (hN _ (le_antisymm (h0.symm ▸ hy_ball) (apply_nonneg N _)))).symm ▸ hc
  · let t : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) / (n + 2 : ℝ)
    let yseq : ℕ → E := fun n ↦ c + t n • (y - c)
    have hy_dir : y - c ∈ (affineSpan ℝ X).direction :=
      AffineSubspace.vsub_mem_direction hy_aff hc_aff
    have hyseq_mem : ∀ n : ℕ, yseq n ∈ X := fun n ↦ by
      have ht0 : 0 < t n := by positivity
      have ht1 : t n < 1 := by rw [div_lt_one (by positivity)]; linarith
      obtain ⟨ρ, hρS, hρ_gt⟩ := exists_lt_of_lt_csSup hS_ne (mul_lt_of_lt_one_left hpos ht1)
      have hyseq_ball : yseq n ∈ seminormClosedBall N c ρ := by
        rw [mem_seminormClosedBall, show yseq n - c = t n • (y - c) by simp [yseq],
          map_smul_eq_mul, Real.norm_of_nonneg ht0.le]
        exact (mul_le_mul_of_nonneg_left hy_ball ht0.le).trans hρ_gt.le
      have hyseq_aff : yseq n ∈ (affineSpan ℝ X : Set E) := by
        rw [SetLike.mem_coe, show yseq n = (t n • (y - c)) +ᵥ c by simp [yseq, add_comm]]
        exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ (t n) hy_dir) hc_aff
      exact hρS.2 ⟨hyseq_ball, hyseq_aff⟩
    have ht_tend : Tendsto t atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
          one_add_one_eq_two] using
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have hrewrite : t = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := by
        ext n; have hne : (n : ℝ) + 2 ≠ 0 := by positivity
        simp only [t]; field_simp; ring
      rw [hrewrite]; simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    have hcont : Continuous (fun s : ℝ ↦ c + s • (y - c)) := by fun_prop
    exact hcomp.isClosed.mem_of_tendsto (by simpa only [Function.comp_def, one_smul,
      add_sub_cancel] using hcont.continuousAt.tendsto.comp ht_tend)
      (Eventually.of_forall hyseq_mem)

end TVSInvariants

end Metric

/-! ### Essential Strict Convexity and Uniqueness of Chebyshev Centers -/

namespace Seminorm

section EssentialDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A real seminorm `N` is *essentially strictly convex* if `{x : E | N x ≤ 1}` is strictly
convex. -/
def IsEssentiallyStrictlyConvex (N : Seminorm ℝ E) : Prop := StrictConvex ℝ {x : E | N x ≤ 1}

/-- Definitional unfolding of `Seminorm.IsEssentiallyStrictlyConvex`. -/
theorem isEssentiallyStrictlyConvex_def (N : Seminorm ℝ E) :
    N.IsEssentiallyStrictlyConvex ↔ StrictConvex ℝ {x : E | N x ≤ 1} := Iff.rfl

@[simp, grind =] theorem isEssentiallyStrictlyConvex_iff (N : Seminorm ℝ E) :
    N.IsEssentiallyStrictlyConvex ↔ StrictConvex ℝ {x : E | N x ≤ 1} := Iff.rfl

end EssentialDef

section EssentialCharacterization

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- Interior of the closed unit ball of a real seminorm on a finite-dimensional Hausdorff TVS. -/
theorem interior_unitClosedBall (N : Seminorm ℝ E) :
    interior {x : E | N x ≤ 1} = {x : E | N x < 1} := by
  refine subset_antisymm (fun x hx ↦ ?_) (interior_maximal (fun x (hx : N x < 1) ↦ hx.le)
    (isOpen_lt (Metric.continuous_seminorm N) continuous_const))
  by_contra hlt; rw [Set.mem_ofPred_eq, not_lt] at hlt
  have hx_eq : N x = 1 := le_antisymm (interior_subset hx) hlt
  have hcont : Continuous (fun t : ℝ ↦ (1 + t) • x) := by fun_prop
  have htend : Tendsto (fun t : ℝ ↦ (1 + t) • x) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero, one_smul] using hcont.tendsto 0
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (1 + t) • x ∈ {y : E | N y ≤ 1} :=
    htend (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem := hδ (y := δ / 2) (by simp [abs_of_pos hδ_pos]; linarith)
  rw [Set.mem_ofPred_eq, map_smul_eq_mul, Real.norm_of_nonneg (by linarith), hx_eq, mul_one] at hmem
  linarith

/-- Ray characterization of essential strict convexity for positive-definite seminorms on a
finite-dimensional Hausdorff real TVS. -/
theorem isEssentiallyStrictlyConvex_iff_sameRay (N : Seminorm ℝ E)
    (hN : ∀ x, N x = 0 → x = 0) :
    N.IsEssentiallyStrictlyConvex ↔ ∀ x y : E, N (x + y) = N x + N y → SameRay ℝ x y := by
  rw [isEssentiallyStrictlyConvex_iff]
  refine ⟨fun hsc x y hadd ↦ ?_, fun hray x hx y hy hne a b ha hb hab ↦ ?_⟩
  · by_cases hx0 : x = 0; · subst hx0; exact SameRay.zero_left y
    by_cases hy0 : y = 0; · subst hy0; exact SameRay.zero_right x
    have hNx : 0 < N x := lt_of_le_of_ne (apply_nonneg N x) (fun h ↦ hx0 (hN x h.symm))
    have hNy : 0 < N y := lt_of_le_of_ne (apply_nonneg N y) (fun h ↦ hy0 (hN y h.symm))
    let u := (N x)⁻¹ • x; let v := (N y)⁻¹ • y
    have hu : N u = 1 := by simp [u, map_smul_eq_mul, abs_of_pos hNx, inv_mul_cancel₀ hNx.ne']
    have hv : N v = 1 := by simp [v, map_smul_eq_mul, abs_of_pos hNy, inv_mul_cancel₀ hNy.ne']
    have huv : u = v := by
      by_contra hne
      let s := N x + N y; have hs : 0 < s := add_pos hNx hNy
      have hab : N x / s + N y / s = 1 := by simp [s, ← add_div, div_self hs.ne']
      have hmem := hsc (show u ∈ {z : E | N z ≤ 1} from hu.le)
        (show v ∈ {z : E | N z ≤ 1} from hv.le) hne (div_pos hNx hs) (div_pos hNy hs) hab
      rw [interior_unitClosedBall, Set.mem_ofPred_eq, show (N x / s) • u + (N y / s) • v =
        s⁻¹ • (x + y) by simp only [u, v, div_eq_inv_mul, mul_smul, smul_inv_smul₀ hNx.ne',
          smul_inv_smul₀ hNy.ne', smul_add], map_smul_eq_mul,
        Real.norm_of_nonneg (inv_pos.2 hs).le, hadd, show N x + N y = s from rfl,
        inv_mul_cancel₀ hs.ne'] at hmem
      exact lt_irrefl 1 hmem
    have hsmul : N y • x = N x • y := by
      have h1 := congrArg (fun z : E ↦ (N x * N y) • z) huv; dsimp only [u, v] at h1
      rwa [smul_smul, smul_smul, mul_comm (N x) (N y), mul_assoc, mul_inv_cancel₀ hNx.ne', mul_one,
        mul_comm (N y) (N x), mul_assoc, mul_inv_cancel₀ hNy.ne', mul_one] at h1
    exact Or.inr <| Or.inr ⟨N y, N x, hNy, hNx, hsmul⟩
  · rw [interior_unitClosedBall, Set.mem_ofPred_eq]
    have hx1 : N x ≤ 1 := hx; have hy1 : N y ≤ 1 := hy
    have hsmul_a : N (a • x) = a * N x := by rw [map_smul_eq_mul, Real.norm_of_nonneg ha.le]
    have hsmul_b : N (b • y) = b * N y := by rw [map_smul_eq_mul, Real.norm_of_nonneg hb.le]
    have hle : N (a • x + b • y) ≤ 1 :=
      (map_add_le_add N _ _).trans (by rw [hsmul_a, hsmul_b]; nlinarith)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hsum : N (a • x + b • y) = N (a • x) + N (b • y) := by
      have htri := map_add_le_add N (a • x) (b • y); nlinarith
    have hNx1 : N x = 1 := by nlinarith
    have hNy1 : N y = 1 := by nlinarith
    have hs := ((hray (a • x) (b • y) hsum).pos_smul_left (inv_pos.2 ha)).pos_smul_right
      (inv_pos.2 hb)
    rw [inv_smul_smul₀ ha.ne', inv_smul_smul₀ hb.ne'] at hs
    rcases hs with rfl | rfl | ⟨r₁, r₂, hr₁, hr₂, hrel⟩
    · simp at hNx1
    · simp at hNy1
    · have hNr : r₁ = r₂ := by
        have hNrel := congrArg N hrel
        rwa [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hr₁.le,
          Real.norm_of_nonneg hr₂.le, hNx1, hNy1, mul_one, mul_one] at hNrel
      exact hne (smul_right_injective E hr₁.ne' (hNr ▸ hrel))

/-- Nonnegative-scalar-multiple characterization of essential strict convexity. -/
theorem isEssentiallyStrictlyConvex_iff_exists_nonneg_smul (N : Seminorm ℝ E)
    (hN : ∀ x, N x = 0 → x = 0) :
    N.IsEssentiallyStrictlyConvex ↔
      ∀ x y : E, y ≠ 0 → N (x + y) = N x + N y → ∃ α : ℝ, 0 ≤ α ∧ x = α • y := by
  rw [isEssentiallyStrictlyConvex_iff_sameRay N hN]
  refine ⟨fun h x y hy hadd ↦ (h x y hadd).exists_nonneg_right hy, fun h x y hadd ↦ ?_⟩
  by_cases hy : y = 0
  · subst hy; exact SameRay.zero_right x
  · obtain ⟨α, hα, rfl⟩ := h x y hy hadd; exact SameRay.sameRay_nonneg_smul_left y hα

end EssentialCharacterization

end Seminorm

namespace Metric

section Uniqueness

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- For an essentially strictly convex positive-definite seminorm on a finite-dimensional
Hausdorff real TVS, any nonempty compact set has at most one Chebyshev center. -/
theorem chebyshevCenters_subsingleton_of_isEssentiallyStrictlyConvex (N : Seminorm ℝ E)
    (hN : ∀ x, N x = 0 → x = 0) (hESC : N.IsEssentiallyStrictlyConvex)
    {X : Set E} (hX : X.Nonempty) (hcomp : IsCompact X) :
    (chebyshevCenters N X).Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  let c := (1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • c₂
  have hc_ecc : seminormEccentricity N X c = seminormChebyshevRadius N X :=
    (mem_chebyshevCenters_iff_seminormEccentricity_eq N hcomp).1
      ((convex_chebyshevCenters N X) hc₁ hc₂ (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨x, hx, hNx⟩ := (isGreatest_seminormEccentricity N hX hcomp c).1
  dsimp only at hNx; rw [hc_ecc] at hNx
  have h1 : N (c₁ - x) ≤ seminormChebyshevRadius N X := hc₁ x hx
  have h2 : N (c₂ - x) ≤ seminormChebyshevRadius N X := hc₂ x hx
  have hsplit : c - x = (1 / 2 : ℝ) • (c₁ - x) + (1 / 2 : ℝ) • (c₂ - x) := by
    simp only [c]; module
  have hsmul1 : N ((1 / 2 : ℝ) • (c₁ - x)) = (1 / 2 : ℝ) * N (c₁ - x) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by norm_num)]
  have hsmul2 : N ((1 / 2 : ℝ) • (c₂ - x)) = (1 / 2 : ℝ) * N (c₂ - x) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by norm_num)]
  have htri := map_add_le_add N ((1 / 2 : ℝ) • (c₁ - x)) ((1 / 2 : ℝ) • (c₂ - x))
  rw [← hsplit, hNx] at htri
  have hsum : N ((1 / 2 : ℝ) • (c₁ - x) + (1 / 2 : ℝ) • (c₂ - x)) =
      N ((1 / 2 : ℝ) • (c₁ - x)) + N ((1 / 2 : ℝ) • (c₂ - x)) := by rw [← hsplit, hNx]; linarith
  have hN1 : N (c₁ - x) = seminormChebyshevRadius N X := by linarith
  have hN2 : N (c₂ - x) = seminormChebyshevRadius N X := by linarith
  by_cases hR0 : seminormChebyshevRadius N X = 0
  · exact (sub_eq_zero.1 (hN _ (hN1.trans hR0))).trans (sub_eq_zero.1 (hN _ (hN2.trans hR0))).symm
  · have hc₂x_ne : c₂ - x ≠ 0 := fun h0 ↦ hR0 (by rw [h0, map_zero] at hN2; exact hN2.symm)
    obtain ⟨α, hα, hrel⟩ :=
      (Seminorm.isEssentiallyStrictlyConvex_iff_exists_nonneg_smul N hN).1 hESC
        ((1 / 2 : ℝ) • (c₁ - x)) ((1 / 2 : ℝ) • (c₂ - x)) (smul_ne_zero (by norm_num) hc₂x_ne) hsum
    have hrel' : c₁ - x = α • (c₂ - x) := by
      rw [smul_comm] at hrel; exact smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0) hrel
    have hα1 : α = 1 := by
      have hNrel := congrArg N hrel'
      rw [hN1, map_smul_eq_mul, Real.norm_of_nonneg hα, hN2] at hNrel
      have hR_pos : 0 < seminormChebyshevRadius N X :=
        lt_of_le_of_ne (seminormChebyshevRadius_nonneg N X) (Ne.symm hR0)
      nlinarith
    rw [hα1, one_smul] at hrel'; exact sub_left_inj.1 hrel'

/-- Existence and uniqueness of the Chebyshev center of a nonempty compact set for an essentially
strictly convex positive-definite seminorm. -/
theorem existsUnique_chebyshevCenters_of_isEssentiallyStrictlyConvex (N : Seminorm ℝ E)
    (hN : ∀ x, N x = 0 → x = 0) (hESC : N.IsEssentiallyStrictlyConvex)
    {X : Set E} (hX : X.Nonempty) (hcomp : IsCompact X) :
    ∃! c : E, c ∈ chebyshevCenters N X := by
  obtain ⟨c, hc⟩ := chebyshevCenters_nonempty N hN hX hcomp
  exact ⟨c, hc, fun y hy ↦
    chebyshevCenters_subsingleton_of_isEssentiallyStrictlyConvex N hN hESC hX hcomp hy hc⟩

end Uniqueness

end Metric

/-! ### Bridges to `NormedAddCommGroup` and `Jung.lean` -/

namespace Seminorm

section NormedBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real normed space is a `StrictConvexSpace` iff its norm seminorm is essentially strictly
convex. -/
theorem strictConvexSpace_iff_isEssentiallyStrictlyConvex :
    StrictConvexSpace ℝ E ↔ (normSeminorm ℝ E).IsEssentiallyStrictlyConvex := by
  have hball : {x : E | normSeminorm ℝ E x ≤ 1} = Metric.closedBall (0 : E) 1 := by ext x; simp
  rw [isEssentiallyStrictlyConvex_iff, hball]
  exact ⟨fun _ ↦ strictConvex_closedBall ℝ 0 1,
    fun h ↦ StrictConvexSpace.of_strictConvex_unitClosedBall ℝ h⟩

end NormedBridge

end Seminorm

namespace Metric

section CircumcenterBridge

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The seminorm eccentricity for `normSeminorm ℝ E` coincides with `Metric.circumradius`. -/
@[simp, grind =] theorem seminormEccentricity_normSeminorm (X : Set E) (c : E) :
    seminormEccentricity (normSeminorm ℝ E) X c = circumradius X c := by
  rw [seminormEccentricity_def, circumradius_def]; congr 1; ext r; simp [dist_eq_norm]

/-- For a bounded subset `X` of a real seminormed space, Chebyshev centers for `normSeminorm ℝ E`
coincide with `Metric.IsCircumcenter`. -/
theorem mem_chebyshevCenters_normSeminorm_iff_isCircumcenter {X : Set E}
    (hbdd : Bornology.IsBounded X) {c : E} :
    c ∈ chebyshevCenters (normSeminorm ℝ E) X ↔ IsCircumcenter X c := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · rw [mem_chebyshevCenters, isCircumcenter_iff]
    have hrad :
        seminormChebyshevRadius (normSeminorm ℝ E) X = sInf (circumradius X '' Set.univ) := by
      simp_rw [seminormChebyshevRadius_def, seminormEccentricity_normSeminorm]
    rw [hrad]
    have hsub_iff : (∀ x ∈ X, normSeminorm ℝ E (c - x) ≤ sInf (circumradius X '' Set.univ)) ↔
        circumradius X c ≤ sInf (circumradius X '' Set.univ) := by
      have heq : (∀ x ∈ X, normSeminorm ℝ E (c - x) ≤ sInf (circumradius X '' Set.univ)) ↔
          (∀ x ∈ X, dist c x ≤ sInf (circumradius X '' Set.univ)) := by simp [dist_eq_norm]
      rw [heq, circumradius_le_iff hX hbdd]
    rw [hsub_iff]
    have hbdd_below : BddBelow (circumradius X '' Set.univ) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact circumradius_nonneg X _⟩
    exact ⟨fun h y ↦ h.trans (csInf_le hbdd_below ⟨y, mem_univ y, rfl⟩),
      fun h ↦ le_csInf ⟨_, mem_image_of_mem _ (mem_univ c)⟩ fun _ ⟨y, _, hy⟩ ↦ hy ▸ h y⟩

end CircumcenterBridge

section InnerProductBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space, Chebyshev centers for `normSeminorm ℝ E`
consist uniquely of `Metric.circumcenter`. -/
theorem mem_chebyshevCenters_normSeminorm_iff_eq_circumcenter {X : Set E} (hX : X.Nonempty)
    (hbdd : Bornology.IsBounded X) {c : E} :
    c ∈ chebyshevCenters (normSeminorm ℝ E) X ↔ c = circumcenter hX hbdd := by
  rw [mem_chebyshevCenters_normSeminorm_iff_isCircumcenter hbdd]
  exact ⟨eq_circumcenter_of_isCircumcenter hX hbdd, fun h ↦ h ▸ isCircumcenter_circumcenter hX hbdd⟩

/-- Contact-set characterization of Chebyshev centers via
`Metric.isCircumcenter_iff_mem_convexHull_circumcenterContactSet`. -/
theorem mem_chebyshevCenters_normSeminorm_iff_mem_convexHull_circumcenterContactSet {X : Set E}
    (hX : X.Nonempty) (hcomp : IsCompact X) {c : E} :
    c ∈ chebyshevCenters (normSeminorm ℝ E) X ↔
      c ∈ convexHull ℝ (circumcenterContactSet X c) := by
  rw [mem_chebyshevCenters_normSeminorm_iff_isCircumcenter hcomp.isBounded]
  exact isCircumcenter_iff_mem_convexHull_circumcenterContactSet hX hcomp

/-- Jung's inequality in terms of `Metric.seminormChebyshevRadius` and `Metric.seminormDiam`. -/
theorem seminormChebyshevRadius_normSeminorm_le_jung {X : Set E} (hX : X.Nonempty)
    (hcomp : IsCompact X) :
    seminormChebyshevRadius (normSeminorm ℝ E) X ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) *
        seminormDiam (normSeminorm ℝ E) X := by
  have hc : circumcenter hX hcomp.isBounded ∈ chebyshevCenters (normSeminorm ℝ E) X :=
    (mem_chebyshevCenters_normSeminorm_iff_eq_circumcenter hX hcomp.isBounded).2 rfl
  have hrad_eq : seminormChebyshevRadius (normSeminorm ℝ E) X =
      circumradius X (circumcenter hX hcomp.isBounded) := by
    rw [← seminormEccentricity_normSeminorm,
      (mem_chebyshevCenters_iff_seminormEccentricity_eq _ hcomp).1 hc]
  have hdiam_eq : seminormDiam (normSeminorm ℝ E) X = diam X := le_antisymm
    (seminormDiam_le _ hX fun x hx y hy ↦ by
      simpa [dist_eq_norm] using dist_le_diam_of_mem hcomp.isBounded hx hy)
    (diam_le_of_forall_dist_le (seminormDiam_nonneg _ _) fun x hx y hy ↦ by
      simpa [dist_eq_norm] using apply_sub_le_seminormDiam (normSeminorm ℝ E) hcomp hx hy)
  rw [hrad_eq, hdiam_eq]; exact jung_circumradius_le hX hcomp.isBounded

end InnerProductBridge

end Metric

/-! ### Concrete Planar Witnesses in `EuclideanSpace ℝ (Fin 2)` and `Fin 2 → ℝ` -/

private lemma norm_finTwo (a b : ℝ) : ‖(![a, b] : Fin 2 → ℝ)‖ = max |a| |b| := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i; fin_cases i <;> simp [Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 0
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 1

namespace Seminorm

/-- Positive witness: the Euclidean norm on `EuclideanSpace ℝ (Fin 2)` is essentially strictly
convex. -/
theorem isEssentiallyStrictlyConvex_normSeminorm_euclideanFinTwo :
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))).IsEssentiallyStrictlyConvex :=
  strictConvexSpace_iff_isEssentiallyStrictlyConvex.1 inferInstance

/-- Negative witness: the `ℓ_∞` norm on `Fin 2 → ℝ` is not essentially strictly convex. -/
theorem not_isEssentiallyStrictlyConvex_normSeminorm_finTwo :
    ¬ (normSeminorm ℝ (Fin 2 → ℝ)).IsEssentiallyStrictlyConvex := by
  intro h
  have hray := (isEssentiallyStrictlyConvex_iff_sameRay (normSeminorm ℝ (Fin 2 → ℝ))
    (fun _ hx ↦ norm_eq_zero.1 hx)).1 h
  let x : Fin 2 → ℝ := ![1, 1]; let y : Fin 2 → ℝ := ![1, -1]
  have hx_norm : ‖x‖ = 1 := by simp [x, norm_finTwo]
  have hy_norm : ‖y‖ = 1 := by simp [y, norm_finTwo]
  have hadd_eq : x + y = ![2, 0] := by ext i; fin_cases i <;> norm_num [x, y]
  have hadd_norm : ‖x + y‖ = 2 := by rw [hadd_eq, norm_finTwo]; norm_num
  have hsum : normSeminorm ℝ (Fin 2 → ℝ) (x + y) =
      normSeminorm ℝ (Fin 2 → ℝ) x + normSeminorm ℝ (Fin 2 → ℝ) y := by
    simp only [coe_normSeminorm, hx_norm, hy_norm, hadd_norm]; norm_num
  have hy_ne : y ≠ 0 := fun h0 ↦ by have h0' := congrFun h0 0; norm_num [y] at h0'
  obtain ⟨α, _, hα⟩ := (hray x y hsum).exists_nonneg_right hy_ne
  have h0 := congrFun hα 0; have h1 := congrFun hα 1
  norm_num [x, y] at h0 h1; linarith

end Seminorm

namespace Metric

section PlanarTriangleWitnesses

private lemma dist_eqTriEucCenter (a b : ℝ) (h : a ^ 2 + (b - Real.sqrt 3 / 3) ^ 2 = 4 / 3) :
    dist ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, Real.sqrt 3 / 3])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]) = 2 / Real.sqrt 3 := by
  have hsq : dist ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, Real.sqrt 3 / 3])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]) ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, Real.sqrt 3 / 3] :
        EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, Real.sqrt 3 / 3] :
        EuclideanSpace ℝ (Fin 2)) 1 = Real.sqrt 3 / 3 := rfl
    have ha : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] :
        EuclideanSpace ℝ (Fin 2)) 0 = a := rfl
    have hb : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] :
        EuclideanSpace ℝ (Fin 2)) 1 = b := rfl
    rw [h0, h1, ha, hb, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, sq_abs, sq_abs,
      show (Real.sqrt 3 / 3 - b) ^ 2 = (b - Real.sqrt 3 / 3) ^ 2 by ring, h, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hnonneg : 0 ≤ 2 / Real.sqrt 3 := by positivity
  nlinarith [dist_nonneg (x := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, Real.sqrt 3 / 3])
    (y := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b])]

/-- Concrete uniqueness witness on `EuclideanSpace ℝ (Fin 2)`: the closed equilateral triangle
`convexHull ℝ {(-1, 0), (1, 0), (0, √3)}` has positive diameter and a unique Chebyshev center,
namely `(0, √3 / 3)`. -/
theorem chebyshevCenters_equilateralTriangleEuclideanFinTwo :
    let v₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
    let v₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let v₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, Real.sqrt 3]
    let c₀ : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, Real.sqrt 3 / 3]
    let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {v₀, v₁, v₂}
    T.Nonempty ∧ IsCompact T ∧ 0 < seminormDiam (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) T ∧
      chebyshevCenters (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) T = {c₀} := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let v₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, Real.sqrt 3]
  let c₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, Real.sqrt 3 / 3]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {v₀, v₁, v₂}
  let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ S
  have hT_ne : T.Nonempty := ⟨v₀, subset_convexHull ℝ S (Or.inl rfl)⟩
  have hT_comp : IsCompact T := (((Set.finite_singleton _).insert _).insert _).isCompact.convexHull
  have h01 : dist v₀ v₁ = 2 := by
    have hsq : dist v₀ v₁ ^ 2 = 4 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      have h00 : v₀ 0 = -1 := rfl; have h01' : v₀ 1 = 0 := rfl
      have h10 : v₁ 0 = 1 := rfl; have h11 : v₁ 1 = 0 := rfl
      rw [h00, h01', h10, h11, Real.dist_eq, Real.dist_eq]; norm_num
    nlinarith [dist_nonneg (x := v₀) (y := v₁)]
  have hdiam_pos : 0 < seminormDiam (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) T := by
    have hle := apply_sub_le_seminormDiam (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) hT_comp
      (subset_convexHull ℝ S (Or.inl rfl)) (subset_convexHull ℝ S (Or.inr (Or.inl rfl)))
    rw [coe_normSeminorm, ← dist_eq_norm, h01] at hle; linarith
  have hd0 : dist c₀ v₀ = 2 / Real.sqrt 3 := dist_eqTriEucCenter (-1) 0 (by
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hd1 : dist c₀ v₁ = 2 / Real.sqrt 3 := dist_eqTriEucCenter 1 0 (by
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hd2 : dist c₀ v₂ = 2 / Real.sqrt 3 := dist_eqTriEucCenter 0 (Real.sqrt 3) (by
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hrad_eq : circumradius T c₀ = 2 / Real.sqrt 3 := by
    refine le_antisymm (circumradius_le hT_ne fun x hx ↦ ?_) ?_
    · have hsub : T ⊆ closedBall c₀ (2 / Real.sqrt 3) := convexHull_min (by
        rintro v (rfl | rfl | rfl)
        · rw [mem_closedBall, dist_comm]; exact hd0.le
        · rw [mem_closedBall, dist_comm]; exact hd1.le
        · rw [mem_closedBall, dist_comm]; exact hd2.le) (convex_closedBall _ _)
      exact mem_closedBall'.1 (hsub hx)
    · rw [← hd0]
      exact dist_le_circumradius hT_comp.isBounded (subset_convexHull ℝ S (Or.inl rfl)) _
  have hS_contact : S ⊆ circumcenterContactSet T c₀ := by
    rintro v (rfl | rfl | rfl)
    · exact ⟨subset_convexHull ℝ S (Or.inl rfl), by rw [hrad_eq, hd0]⟩
    · exact ⟨subset_convexHull ℝ S (Or.inr (Or.inl rfl)), by rw [hrad_eq, hd1]⟩
    · exact ⟨subset_convexHull ℝ S (Or.inr (Or.inr rfl)), by rw [hrad_eq, hd2]⟩
  have hc_comb : c₀ = (1 / 3 : ℝ) • v₀ + (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ := by
    ext i; fin_cases i
    · change (0 : ℝ) = (1 / 3 : ℝ) * (-1) + (1 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * 0; ring
    · change Real.sqrt 3 / 3 = (1 / 3 : ℝ) * 0 + (1 / 3 : ℝ) * 0 + (1 / 3 : ℝ) * Real.sqrt 3; ring
  have hc_in_T : c₀ ∈ T := by
    rw [hc_comb]
    have h01_mem : (1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v₁ ∈ T :=
      (convex_convexHull ℝ S) (subset_convexHull ℝ S (Or.inl rfl))
        (subset_convexHull ℝ S (Or.inr (Or.inl rfl))) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 3 : ℝ) • v₀ + (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ =
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v₁) + (1 / 3 : ℝ) • v₂ by module]
    exact (convex_convexHull ℝ S) h01_mem (subset_convexHull ℝ S (Or.inr (Or.inr rfl)))
      (by norm_num) (by norm_num) (by norm_num)
  have hc_mem : c₀ ∈ chebyshevCenters (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) T :=
    (mem_chebyshevCenters_normSeminorm_iff_mem_convexHull_circumcenterContactSet
      hT_ne hT_comp).2 (convexHull_mono hS_contact hc_in_T)
  have hsub := chebyshevCenters_subsingleton_of_isEssentiallyStrictlyConvex
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) (fun _ h ↦ norm_eq_zero.1 h)
    Seminorm.isEssentiallyStrictlyConvex_normSeminorm_euclideanFinTwo hT_ne hT_comp
  refine ⟨hT_ne, hT_comp, hdiam_pos, ?_⟩
  ext c; exact ⟨fun hc ↦ hsub hc hc_mem, fun hc ↦ hc ▸ hc_mem⟩

/-- Concrete non-uniqueness witness on `Fin 2 → ℝ` (`ℓ_∞`): the equilateral triangle
`convexHull ℝ {![-1, 0], ![1, 0], ![0, √3]}` has Chebyshev radius `1` and admits two distinct
Chebyshev centers `![0, 1]` and `![0, √3 - 1]`. -/
theorem not_subsingleton_chebyshevCenters_equilateralTriangleFinTwo :
    let v₀ : Fin 2 → ℝ := ![-1, 0]
    let v₁ : Fin 2 → ℝ := ![1, 0]
    let v₂ : Fin 2 → ℝ := ![0, Real.sqrt 3]
    let T : Set (Fin 2 → ℝ) := convexHull ℝ {v₀, v₁, v₂}
    let c₁ : Fin 2 → ℝ := ![0, 1]
    let c₂ : Fin 2 → ℝ := ![0, Real.sqrt 3 - 1]
    T.Nonempty ∧ IsCompact T ∧ seminormChebyshevRadius (normSeminorm ℝ (Fin 2 → ℝ)) T = 1 ∧
      c₁ ∈ chebyshevCenters (normSeminorm ℝ (Fin 2 → ℝ)) T ∧
      c₂ ∈ chebyshevCenters (normSeminorm ℝ (Fin 2 → ℝ)) T ∧
      c₁ ≠ c₂ ∧ ¬ (chebyshevCenters (normSeminorm ℝ (Fin 2 → ℝ)) T).Subsingleton := by
  let v₀ : Fin 2 → ℝ := ![-1, 0]; let v₁ : Fin 2 → ℝ := ![1, 0]
  let v₂ : Fin 2 → ℝ := ![0, Real.sqrt 3]
  let S : Set (Fin 2 → ℝ) := {v₀, v₁, v₂}; let T : Set (Fin 2 → ℝ) := convexHull ℝ S
  let c₁ : Fin 2 → ℝ := ![0, 1]; let c₂ : Fin 2 → ℝ := ![0, Real.sqrt 3 - 1]
  have hT_ne : T.Nonempty := ⟨v₀, subset_convexHull ℝ S (Or.inl rfl)⟩
  have hT_comp : IsCompact T := (((Set.finite_singleton _).insert _).insert _).isCompact.convexHull
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrad_ge : 1 ≤ seminormChebyshevRadius (normSeminorm ℝ (Fin 2 → ℝ)) T := by
    have hle := apply_sub_le_seminormDiam (normSeminorm ℝ (Fin 2 → ℝ)) hT_comp
      (subset_convexHull ℝ S (Or.inr (Or.inl rfl))) (subset_convexHull ℝ S (Or.inl rfl))
    have hdiff : v₁ - v₀ = ![2, 0] := by ext i; fin_cases i <;> norm_num [v₁, v₀]
    rw [coe_normSeminorm, hdiff, norm_finTwo] at hle
    have h2 : (2 : ℝ) ≤ seminormDiam (normSeminorm ℝ (Fin 2 → ℝ)) T := le_trans (by norm_num) hle
    linarith [seminormDiam_le_two_mul_seminormChebyshevRadius (normSeminorm ℝ (Fin 2 → ℝ)) hT_comp]
  have hc₁_ball : T ⊆ seminormClosedBall (normSeminorm ℝ (Fin 2 → ℝ)) c₁ 1 := by
    refine convexHull_min ?_ (convex_seminormClosedBall _ _ _)
    rintro v (rfl | rfl | rfl) <;> rw [mem_seminormClosedBall, coe_normSeminorm]
    · rw [show v₀ - c₁ = ![-1, -1] by ext i; fin_cases i <;> simp [v₀, c₁], norm_finTwo]; norm_num
    · rw [show v₁ - c₁ = ![1, -1] by ext i; fin_cases i <;> simp [v₁, c₁], norm_finTwo]; norm_num
    · rw [show v₂ - c₁ = ![0, Real.sqrt 3 - 1] by ext i; fin_cases i <;> simp [v₂, c₁],
        norm_finTwo, abs_zero, abs_of_pos (by linarith)]
      exact max_le zero_le_one (by linarith)
  have hc₂_ball : T ⊆ seminormClosedBall (normSeminorm ℝ (Fin 2 → ℝ)) c₂ 1 := by
    refine convexHull_min ?_ (convex_seminormClosedBall _ _ _)
    rintro v (rfl | rfl | rfl) <;> rw [mem_seminormClosedBall, coe_normSeminorm]
    · rw [show v₀ - c₂ = ![-1, -(Real.sqrt 3 - 1)] by ext i; fin_cases i <;> simp [v₀, c₂],
        norm_finTwo, abs_neg, abs_neg, abs_one, abs_of_pos (by linarith)]
      exact max_le le_rfl (by linarith)
    · rw [show v₁ - c₂ = ![1, -(Real.sqrt 3 - 1)] by ext i; fin_cases i <;> simp [v₁, c₂],
        norm_finTwo, abs_neg, abs_one, abs_of_pos (by linarith)]
      exact max_le le_rfl (by linarith)
    · rw [show v₂ - c₂ = ![0, 1] by ext i; fin_cases i <;> simp [v₂, c₂], norm_finTwo]; norm_num
  have hrad_eq : seminormChebyshevRadius (normSeminorm ℝ (Fin 2 → ℝ)) T = 1 :=
    le_antisymm ((seminormChebyshevRadius_le_seminormEccentricity _ T c₁).trans
      (seminormEccentricity_le _ hT_ne fun x hx ↦ by rw [map_sub_rev]; exact hc₁_ball hx))
      hrad_ge
  have hc₁_mem : c₁ ∈ chebyshevCenters (normSeminorm ℝ (Fin 2 → ℝ)) T := fun x hx ↦ by
    rw [hrad_eq, map_sub_rev]; exact hc₁_ball hx
  have hc₂_mem : c₂ ∈ chebyshevCenters (normSeminorm ℝ (Fin 2 → ℝ)) T := fun x hx ↦ by
    rw [hrad_eq, map_sub_rev]; exact hc₂_ball hx
  have hc_ne : c₁ ≠ c₂ := fun heq ↦ by
    have h1 := congrFun heq 1; simp [c₁, c₂] at h1; linarith
  exact ⟨hT_ne, hT_comp, hrad_eq, hc₁_mem, hc₂_mem, hc_ne, fun hsub ↦ hc_ne (hsub hc₁_mem hc₂_mem)⟩

end PlanarTriangleWitnesses

end Metric

end
