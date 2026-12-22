module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Euclidean `C^2` Bounded Domains, Perimeter, and Volume

Euclidean geometric measure theory (`n`-perimeter and `(n + 1)`-volume), spheres, balls, and
`C^2` bounded open sets and connected domains on `EuclideanSpace ℝ (Fin (n + 1))`.

## Main declarations

* `HypersurfaceRigidity.euclideanPerimeter`, `HypersurfaceRigidity.euclideanVolume`,
  `HypersurfaceRigidity.unitBallVolume`, `HypersurfaceRigidity.unitBallPerimeter`,
  `HypersurfaceRigidity.unitBallPerimeter_eq_succ_mul_unitBallVolume`:
  Euclidean `n`-perimeter, `(n + 1)`-volume, scaling/isometry laws, and `P(B_1) = (n + 1) |B_1|`.
* `HypersurfaceRigidity.IsSphere`, `HypersurfaceRigidity.IsOpenBall`,
  `HypersurfaceRigidity.IsEmbeddedSphereImage`, `HypersurfaceRigidity.IsC2BoundedOpen`,
  `HypersurfaceRigidity.IsC2BoundedDomain`,
  `HypersurfaceRigidity.isOpenBall_of_isC2BoundedDomain_of_isSphere_frontier`:
  spheres, balls, `C^2` bounded open sets/domains, and topological ball recovery from spheres.
* `HypersurfaceRigidity.IsC2BoundedOpen.euclideanVolume_pos`,
  `HypersurfaceRigidity.IsC2BoundedOpen.frontier_nonempty`,
  `HypersurfaceRigidity.IsC2BoundedOpen.isCompact_frontier`,
  `HypersurfaceRigidity.IsC2BoundedOpen.measure_frontier_lt_top`,
  `HypersurfaceRigidity.IsC2BoundedOpen.euclideanPerimeter_pos`:
  positivity and finiteness of volume and boundary `μHE[n]`-perimeter on `C^2` bounded open sets.
-/

@[expose] public section

namespace HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Auxiliary Euclidean, topological, and calculus lemmas -/

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private lemma mem_orth_sub_inner_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (y : E) : y - inner ℝ u y • u ∈ (ℝ ∙ u)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm, sub_self]

/-- Positive scaling commutes with `frontier` on `ℝ^{n+1}`. -/
theorem frontier_smul_of_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (Ω : Set Euc[n + 1]) :
    frontier (r • Ω) = r • frontier Ω :=
  (Homeomorph.image_frontier (Homeomorph.smulOfNeZero r hr.ne') Ω).symm

/-- Translation commutes with `frontier` on `ℝ^{n+1}`. -/
theorem frontier_vadd {n : ℕ} (v : Euc[n + 1]) (Ω : Set Euc[n + 1]) :
    frontier (v +ᵥ Ω) = v +ᵥ frontier Ω :=
  (Homeomorph.image_frontier (Homeomorph.addLeft v) Ω).symm

private lemma ball_eq_vadd_smul {n : ℕ} (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    ball c r = c +ᵥ (r • ball (0 : Euc[n + 1]) 1) := by
  ext x; simp only [mem_ball, mem_vadd_set, mem_smul_set, vadd_eq_add, dist_eq_norm, sub_zero]
  refine ⟨fun hx ↦ ⟨r • (r⁻¹ • (x - c)), ⟨r⁻¹ • (x - c), ?_, rfl⟩,
      by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩, fun ⟨_, ⟨y, hy, hy'⟩, hx'⟩ ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_lt_iff₀ hr).mpr (by simpa using hx)
  · rw [← hx', ← hy', add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_left hy hr

private lemma euclideanHausdorffMeasure_image_le_of_lipschitzOnWith {X Y : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : NNReal} {f : X → Y} {s : Set X} (hf : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ENNReal) ^ d * μHE[d] s := by
  simp_rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm]
  exact mul_le_mul_right
    (by simpa [ENNReal.rpow_natCast] using hf.hausdorffMeasure_image_le (Nat.cast_nonneg d)) _

/-- The frontier of a finite union of sets with pairwise disjoint closures equals the union of
their frontiers. -/
theorem frontier_biUnion_of_disjoint_closure {ι X : Type*} [TopologicalSpace X] (J : Finset ι)
    (S : ι → Set X)
    (hdisj : Set.Pairwise (J : Set ι) (Function.onFun Disjoint fun j ↦ closure (S j))) :
    frontier (⋃ j ∈ J, S j) = ⋃ j ∈ J, frontier (S j) := by
  have hcl : closure (⋃ j ∈ J, S j) = ⋃ j ∈ J, closure (S j) := J.finite_toSet.closure_biUnion S
  have hint : ∀ j ∈ J, ∀ x ∈ closure (S j),
      x ∈ interior (⋃ k ∈ J, S k) ↔ x ∈ interior (S j) := fun j hj x hx ↦ by
    refine ⟨fun hxin ↦ ?_, fun h ↦ interior_mono (subset_biUnion_of_mem hj) h⟩; classical
    refine interior_maximal (fun y hy ↦ ?_)
      (isOpen_interior.sdiff (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure)) ⟨hxin, by
        simp only [mem_iUnion, not_exists]
        exact fun k hk ↦ Set.disjoint_left.mp
          (hdisj hj (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm) hx⟩
    rcases mem_iUnion₂.mp (interior_subset hy.1) with ⟨k, hkJ, hyk⟩
    exact if hkj : k = j then hkj ▸ hyk else
      absurd (mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hkj, hkJ⟩, subset_closure hyk⟩) hy.2
  ext x; simp only [frontier, Set.mem_sdiff, hcl, mem_iUnion, exists_prop]
  exact ⟨fun ⟨⟨j, hj, hxj⟩, hn⟩ ↦ ⟨j, hj, hxj, fun h ↦ hn ((hint j hj x hxj).mpr h)⟩,
    fun ⟨j, hj, hxj, hn⟩ ↦ ⟨⟨j, hj, hxj⟩, fun h ↦ hn ((hint j hj x hxj).mp h)⟩⟩

private lemma subset_of_isPreconnected_disjoint_frontier {E : Type*} [TopologicalSpace E]
    {Ω S : Set E} (hΩ : IsOpen Ω) (hS : IsPreconnected S) (hdisj : Disjoint S (frontier Ω))
    (hne : (S ∩ Ω).Nonempty) : S ⊆ Ω := by
  classical
  intro x hx; by_contra hxΩ
  have hcl : ∀ y ∈ S, y ∉ Ω → y ∈ (closure Ω)ᶜ := fun y hy hyΩ h ↦
    Set.disjoint_left.mp hdisj hy ⟨h, hΩ.interior_eq.symm ▸ hyΩ⟩
  rcases hS Ω (closure Ω)ᶜ hΩ isClosed_closure.isOpen_compl
    (fun y hy ↦ if hyΩ : y ∈ Ω then Or.inl hyΩ else Or.inr (hcl y hy hyΩ))
    hne ⟨x, hx, hcl x hx hxΩ⟩ with ⟨_, _, hyΩ, hycl⟩
  exact hycl (subset_closure hyΩ)

/-- Fréchet derivative of `y ↦ ‖y - c‖ ^ 2` on a real Hilbert space. -/
theorem hasFDerivAt_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c x : E) :
    HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2) (InnerProductSpace.toDual ℝ E ((2 : ℝ) • (x - c))) x :=
  (show 2 • (innerSL ℝ (x - c)).comp (ContinuousLinearMap.id ℝ E) =
    InnerProductSpace.toDual ℝ E ((2 : ℝ) • (x - c)) by ext v; simp) ▸
      ((hasFDerivAt_id x).sub_const c).norm_sq

/-- Gradient of the quadratic defining function `y ↦ ‖y - c‖ ^ 2 - r ^ 2`. -/
theorem hasGradientAt_norm_sub_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : E) (r : ℝ) (x : E) :
    HasGradientAt (fun y : E ↦ ‖y - c‖ ^ 2 - r ^ 2) ((2 : ℝ) • (x - c)) x :=
  hasGradientAt_iff_hasFDerivAt.mpr ((hasFDerivAt_norm_sub_sq c x).sub_const (r ^ 2))

/-- Global `C^2` defining-function package for `Metric.ball c r` (`r > 0`) on `ℝ^{n+1}`. -/
theorem ball_defining_fn {n : ℕ} (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) {x : Euc[n + 1]}
    (hx : x ∈ frontier (ball c r)) :
    ContDiffOn ℝ 2 (fun y : Euc[n + 1] ↦ ‖y - c‖ ^ 2 - r ^ 2) univ ∧
      (∀ y ∈ (univ : Set Euc[n + 1]), y ∈ ball c r ↔ ‖y - c‖ ^ 2 - r ^ 2 < 0) ∧
      (∀ y ∈ (univ : Set Euc[n + 1]), y ∈ frontier (ball c r) ↔ ‖y - c‖ ^ 2 - r ^ 2 = 0) ∧
      gradient (fun y : Euc[n + 1] ↦ ‖y - c‖ ^ 2 - r ^ 2) x ≠ 0 := by
  have hnorm : ‖x - c‖ = r := by rwa [frontier_ball c hr.ne', mem_sphere_iff_norm] at hx
  refine ⟨(((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).contDiffOn,
    fun y _ ↦ by
      rw [mem_ball, dist_eq_norm, sub_lt_zero]
      exact ⟨fun _ ↦ by nlinarith [norm_nonneg (y - c)],
        fun _ ↦ by nlinarith [norm_nonneg (y - c)]⟩,
    fun y _ ↦ by
      rw [frontier_ball c hr.ne', mem_sphere_iff_norm, sub_eq_zero]
      exact ⟨fun hy ↦ by rw [hy], fun _ ↦ by nlinarith [norm_nonneg (y - c)]⟩, ?_⟩
  rw [(hasGradientAt_norm_sub_sq_sub c r x).gradient]
  intro h0; linarith [show ‖x - c‖ = 0 by simp [(smul_eq_zero.mp h0).resolve_left two_ne_zero]]

/-! ### Section 1: Euclidean perimeter, volume, and unit ball constants -/

section PerimeterVolume
variable (n : ℕ) (Ω : Set Euc[n + 1])
/-- The `n`-dimensional Euclidean perimeter of `Ω ⊆ ℝ^{n+1}`, defined via `μHE[n]`. -/
noncomputable def euclideanPerimeter : ℝ := (μHE[n] (frontier Ω)).toReal

lemma euclideanPerimeter_def : euclideanPerimeter n Ω = (μHE[n] (frontier Ω)).toReal := rfl

/-- The Euclidean perimeter of any set is nonnegative. -/
lemma euclideanPerimeter_nonneg : 0 ≤ euclideanPerimeter n Ω := ENNReal.toReal_nonneg

/-- Positive scaling by `r > 0` scales the boundary Hausdorff measure `μHE[n]` by `r ^ n`. -/
theorem euclideanHausdorffMeasure_frontier_smul {r : ℝ} (hr : 0 < r) :
    μHE[n] (frontier (r • Ω)) = ENNReal.ofReal (r ^ n) * μHE[n] (frontier Ω) := by
  rw [frontier_smul_of_pos hr, Measure.euclideanHausdorffMeasure_smul₀ n hr.ne', ENNReal.smul_def,
    smul_eq_mul, ENNReal.ofReal_pow hr.le, ENNReal.ofReal_eq_coe_nnreal hr.le, ← ENNReal.coe_pow]
  exact congrArg (fun a : NNReal ↦ (a ^ n : ENNReal) * _) (Real.nnNorm_of_nonneg hr.le)

/-- Positive scaling by `r > 0` scales Euclidean perimeter by `r ^ n`. -/
theorem euclideanPerimeter_smul {r : ℝ} (hr : 0 < r) :
    euclideanPerimeter n (r • Ω) = r ^ n * euclideanPerimeter n Ω := by
  rw [euclideanPerimeter_def, euclideanPerimeter_def,
    euclideanHausdorffMeasure_frontier_smul n Ω hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le n)]

/-- Translating a set preserves its Euclidean perimeter. -/
@[simp] theorem euclideanPerimeter_vadd (v : Euc[n + 1]) :
    euclideanPerimeter n (v +ᵥ Ω) = euclideanPerimeter n Ω := by
  rw [euclideanPerimeter_def, euclideanPerimeter_def, frontier_vadd, measure_vadd]

/-- Any Euclidean isometry preserves Euclidean perimeter. -/
@[simp] theorem euclideanPerimeter_image_isometry (e : Euc[n + 1] ≃ᵢ Euc[n + 1]) :
    euclideanPerimeter n (e '' Ω) = euclideanPerimeter n Ω := by
  rw [euclideanPerimeter_def, euclideanPerimeter_def,
    show frontier (e '' Ω) = e '' frontier Ω from (e.toHomeomorph.image_frontier Ω).symm,
    e.isometry.euclideanHausdorffMeasure_image]

/-- The `(n + 1)`-dimensional Euclidean volume of `Ω ⊆ ℝ^{n+1}`, defined as `(volume Ω).toReal`. -/
noncomputable def euclideanVolume : ℝ := (volume Ω).toReal

lemma euclideanVolume_def : euclideanVolume n Ω = (volume Ω).toReal := rfl

/-- The Euclidean volume of any set is nonnegative. -/
lemma euclideanVolume_nonneg : 0 ≤ euclideanVolume n Ω := ENNReal.toReal_nonneg

/-- Positive scaling by `r > 0` scales Euclidean volume by `r ^ (n + 1)`. -/
theorem euclideanVolume_smul {r : ℝ} (hr : 0 < r) :
    euclideanVolume n (r • Ω) = r ^ (n + 1) * euclideanVolume n Ω := by
  rw [euclideanVolume_def, euclideanVolume_def, Measure.addHaar_smul_of_nonneg volume hr.le Ω,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

/-- Translating a set preserves its Euclidean volume. -/
@[simp] theorem euclideanVolume_vadd (v : Euc[n + 1]) :
    euclideanVolume n (v +ᵥ Ω) = euclideanVolume n Ω := by
  rw [euclideanVolume_def, euclideanVolume_def, measure_vadd]
end PerimeterVolume

/-- Euclidean perimeter is additive over finite unions with pairwise disjoint closures. -/
theorem euclideanPerimeter_biUnion_of_disjoint_closure {ι : Type*} (n : ℕ) (J : Finset ι)
    (S : ι → Set Euc[n + 1])
    (hdisj : Set.Pairwise (J : Set ι) (Function.onFun Disjoint fun j ↦ closure (S j)))
    (hfin : ∀ j ∈ J, μHE[n] (frontier (S j)) ≠ ⊤) :
    euclideanPerimeter n (⋃ j ∈ J, S j) = ∑ j ∈ J, euclideanPerimeter n (S j) := by
  rw [euclideanPerimeter_def, frontier_biUnion_of_disjoint_closure J S hdisj,
    measure_biUnion_finset (hdisj.mono' fun _ _ h ↦ h.mono frontier_subset_closure
      frontier_subset_closure) (fun _ _ ↦ isClosed_frontier.measurableSet),
    ENNReal.toReal_sum hfin]; rfl

/-- Euclidean volume is additive over finite pairwise disjoint unions of measurable sets. -/
theorem euclideanVolume_biUnion_of_disjoint {ι : Type*} (n : ℕ) (J : Finset ι)
    (S : ι → Set Euc[n + 1]) (hdisj : Set.Pairwise (J : Set ι) (Function.onFun Disjoint S))
    (hmeas : ∀ j ∈ J, MeasurableSet (S j)) (hfin : ∀ j ∈ J, volume (S j) ≠ ⊤) :
    euclideanVolume n (⋃ j ∈ J, S j) = ∑ j ∈ J, euclideanVolume n (S j) := by
  rw [euclideanVolume_def, measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum hfin]; rfl

/-- Volume of the unit ball in `ℝ^{n+1}`. -/
noncomputable def unitBallVolume (n : ℕ) : ℝ := euclideanVolume n (ball (0 : Euc[n + 1]) 1)

lemma unitBallVolume_def (n : ℕ) : unitBallVolume n = euclideanVolume n (ball 0 1) := rfl

/-- Perimeter of the unit ball in `ℝ^{n+1}`. -/
noncomputable def unitBallPerimeter (n : ℕ) : ℝ := euclideanPerimeter n (ball (0 : Euc[n + 1]) 1)

lemma unitBallPerimeter_def (n : ℕ) : unitBallPerimeter n = euclideanPerimeter n (ball 0 1) := rfl

/-- The unit ball in `ℝ^{n+1}` has strictly positive volume. -/
theorem unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

/-- The `n`-dimensional Euclidean Hausdorff measure of the unit sphere in `ℝ^{n+1}` is finite. -/
theorem measure_sphere_ne_top (n : ℕ) : μHE[n] (sphere (0 : Euc[n + 1]) 1) ≠ ⊤ := by
  rw [TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
    finrank_euclideanSpace_fin]; exact ENNReal.ofReal_ne_top

/-- The `n`-dimensional perimeter of the unit ball in `ℝ^{n+1}` equals `(n + 1) * |B_1|`. -/
theorem unitBallPerimeter_eq_succ_mul_unitBallVolume (n : ℕ) :
    unitBallPerimeter n = (n + 1 : ℝ) * unitBallVolume n := by
  have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := Euc[n + 1])
  rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at h
  rw [unitBallPerimeter_def, euclideanPerimeter_def, frontier_ball _ one_ne_zero, h,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]; rfl

/-- The unit ball in `ℝ^{n+1}` has strictly positive `n`-dimensional perimeter. -/
theorem unitBallPerimeter_pos (n : ℕ) : 0 < unitBallPerimeter n := by
  rw [unitBallPerimeter_eq_succ_mul_unitBallVolume]
  exact mul_pos (by positivity) (unitBallVolume_pos n)

section BallMeasures
variable (n : ℕ) (c : Euc[n + 1])
/-- The volume of `Metric.ball c r` (`r > 0`) equals `r ^ (n + 1) * unitBallVolume n`. -/
theorem euclideanVolume_ball_eq {r : ℝ} (hr : 0 < r) :
    euclideanVolume n (ball c r) = r ^ (n + 1) * unitBallVolume n := by
  rw [euclideanVolume_def, unitBallVolume_def, euclideanVolume_def,
    Measure.addHaar_ball volume c hr.le, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le (n + 1))]

/-- Any open ball of positive radius has strictly positive volume. -/
theorem euclideanVolume_ball_pos {r : ℝ} (hr : 0 < r) : 0 < euclideanVolume n (ball c r) := by
  rw [euclideanVolume_ball_eq n c hr]; exact mul_pos (pow_pos hr (n + 1)) (unitBallVolume_pos n)

/-- The `n`-dimensional Euclidean Hausdorff measure of any sphere of positive radius is finite. -/
theorem measure_frontier_ball_ne_top {r : ℝ} (hr : 0 < r) : μHE[n] (frontier (ball c r)) ≠ ⊤ := by
  rw [ball_eq_vadd_smul c hr, frontier_vadd, measure_vadd,
    euclideanHausdorffMeasure_frontier_smul n _ hr, frontier_ball _ one_ne_zero]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_sphere_ne_top n)

/-- The perimeter of `Metric.ball c r` (`r > 0`) equals `r ^ n * unitBallPerimeter n`. -/
theorem euclideanPerimeter_ball_eq {r : ℝ} (hr : 0 < r) :
    euclideanPerimeter n (ball c r) = r ^ n * unitBallPerimeter n := by
  rw [ball_eq_vadd_smul c hr, euclideanPerimeter_vadd, euclideanPerimeter_smul n _ hr,
    unitBallPerimeter_def]

/-- Any open ball of positive radius has strictly positive perimeter. -/
theorem euclideanPerimeter_ball_pos {r : ℝ} (hr : 0 < r) : 0 < euclideanPerimeter n (ball c r) := by
  rw [euclideanPerimeter_ball_eq n c hr]; exact mul_pos (pow_pos hr n) (unitBallPerimeter_pos n)
end BallMeasures

/-! ### Section 2: Spheres, balls, `C^2` bounded open sets, and `C^2` bounded domains -/

section SpheresAndBalls
variable {n : ℕ}
/-- A subset of `ℝ^{n+1}` is a Euclidean sphere if it equals `Metric.sphere c r` (`r > 0`). -/
def IsSphere (S : Set Euc[n + 1]) : Prop := ∃ c : Euc[n + 1], ∃ r > 0, S = sphere c r

@[simp] lemma isSphere_iff (S : Set Euc[n + 1]) :
    IsSphere S ↔ ∃ c : Euc[n + 1], ∃ r > 0, S = sphere c r := Iff.rfl

/-- A subset of `ℝ^{n+1}` is an open Euclidean ball if it equals `Metric.ball c r` (`r > 0`). -/
def IsOpenBall (Ω : Set Euc[n + 1]) : Prop := ∃ c : Euc[n + 1], ∃ r > 0, Ω = ball c r

@[simp] lemma isOpenBall_iff (Ω : Set Euc[n + 1]) :
    IsOpenBall Ω ↔ ∃ c : Euc[n + 1], ∃ r > 0, Ω = ball c r := Iff.rfl

/-- Every metric sphere of positive radius satisfies `IsSphere`. -/
theorem isSphere_sphere (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) : IsSphere (sphere c r) :=
  ⟨c, r, hr, rfl⟩

/-- The empty set is not a Euclidean sphere. -/
theorem not_isSphere_empty (n : ℕ) : ¬ IsSphere (∅ : Set Euc[n + 1]) := by
  rintro ⟨c, r, hr, h⟩
  have hx : c + r • e[(0 : Fin (n + 1))] ∈ sphere c r := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    simp [PiLp.norm_single]
  rw [← h] at hx; exact hx

/-- Every open metric ball of positive radius satisfies `IsOpenBall`. -/
theorem isOpenBall_ball (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) : IsOpenBall (ball c r) :=
  ⟨c, r, hr, rfl⟩

/-- The empty set is not an open Euclidean ball. -/
theorem not_isOpenBall_empty (n : ℕ) : ¬ IsOpenBall (∅ : Set Euc[n + 1]) := by
  rintro ⟨c, r, hr, h⟩; have hx : c ∈ ball c r := mem_ball_self hr; rw [← h] at hx; exact hx

/-- The frontier of an open Euclidean ball is a Euclidean sphere. -/
theorem isSphere_frontier_of_isOpenBall {Ω : Set Euc[n + 1]} (hΩ : IsOpenBall Ω) :
    IsSphere (frontier Ω) := by
  rcases hΩ with ⟨c, r, hr, rfl⟩; exact ⟨c, r, hr, frontier_ball c hr.ne'⟩

/-- Euclidean isometries preserve `IsSphere`. -/
theorem isSphere_image_isometry {S : Set Euc[n + 1]} (e : Euc[n + 1] ≃ᵢ Euc[n + 1])
    (hS : IsSphere S) : IsSphere (e '' S) := by
  rcases hS with ⟨c, r, hr, rfl⟩; exact ⟨e c, r, hr, e.image_sphere c r⟩

/-- Euclidean isometries preserve `IsOpenBall`. -/
theorem isOpenBall_image_isometry {Ω : Set Euc[n + 1]} (e : Euc[n + 1] ≃ᵢ Euc[n + 1])
    (hΩ : IsOpenBall Ω) : IsOpenBall (e '' Ω) := by
  rcases hΩ with ⟨c, r, hr, rfl⟩; exact ⟨e c, r, hr, e.image_ball c r⟩
end SpheresAndBalls

/-- A map `ι : M → ℝ^{n+1}` is an embedded sphere image if it is injective with spherical range. -/
def IsEmbeddedSphereImage {n : ℕ} {M : Type*} (ι : M → Euc[n + 1]) : Prop :=
  Function.Injective ι ∧ IsSphere (range ι)

@[simp] lemma isEmbeddedSphereImage_iff {n : ℕ} {M : Type*} (ι : M → Euc[n + 1]) :
    IsEmbeddedSphereImage ι ↔ Function.Injective ι ∧ IsSphere (range ι) := Iff.rfl

/-- The canonical inclusion of a positive-radius Euclidean sphere is an embedded sphere image. -/
theorem isEmbeddedSphereImage_sphere_subtype {n : ℕ} (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    IsEmbeddedSphereImage (Subtype.val : sphere c r → Euc[n + 1]) :=
  ⟨Subtype.val_injective, c, r, hr, Subtype.range_val⟩

/-- Any non-injective map `ι : M → ℝ^{n+1}` fails `IsEmbeddedSphereImage`. -/
theorem not_isEmbeddedSphereImage_of_not_injective {n : ℕ} {M : Type*} {ι : M → Euc[n + 1]}
    (h : ¬ Function.Injective ι) : ¬ IsEmbeddedSphereImage ι := fun hE ↦ h hE.1

/-- Bounded nonempty open set `Ω ⊆ ℝ^{n+1}` with regular `C^2` defining functions on `∂Ω`. -/
def IsC2BoundedOpen (n : ℕ) (Ω : Set Euc[n + 1]) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
      ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
      (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0

lemma isC2BoundedOpen_iff (n : ℕ) (Ω : Set Euc[n + 1]) :
    IsC2BoundedOpen n Ω ↔ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
      ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
        ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0 := Iff.rfl

/-- Every open Euclidean ball of positive radius is a `C^2` bounded nonempty open set. -/
theorem isC2BoundedOpen_ball (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    IsC2BoundedOpen n (ball c r) :=
  ⟨isOpen_ball, isBounded_ball, nonempty_ball.mpr hr, fun x hx ↦
    ⟨univ, isOpen_univ, mem_univ x, fun y ↦ ‖y - c‖ ^ 2 - r ^ 2, ball_defining_fn c hr hx⟩⟩

/-- The empty set is not a `C^2` bounded nonempty open set. -/
theorem not_isC2BoundedOpen_empty (n : ℕ) : ¬ IsC2BoundedOpen n ∅ :=
  fun h ↦ Set.not_nonempty_empty h.2.2.1

/-- Bounded nonempty connected open set `Ω ⊆ ℝ^{n+1}` with regular `C^2` boundary `∂Ω`. -/
def IsC2BoundedDomain (n : ℕ) (Ω : Set Euc[n + 1]) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ IsPreconnected Ω ∧
    ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
      ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
      (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0

lemma isC2BoundedDomain_iff (n : ℕ) (Ω : Set Euc[n + 1]) :
    IsC2BoundedDomain n Ω ↔ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ IsPreconnected Ω ∧
      ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
        ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0 := Iff.rfl

/-- Every `C^2` bounded connected domain is in particular a `C^2` bounded nonempty open set. -/
theorem isC2BoundedOpen_of_isC2BoundedDomain {n : ℕ} {Ω : Set Euc[n + 1]}
    (h : IsC2BoundedDomain n Ω) : IsC2BoundedOpen n Ω := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- Every open Euclidean ball of positive radius is a `C^2` bounded connected domain. -/
theorem isC2BoundedDomain_ball (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    IsC2BoundedDomain n (ball c r) :=
  ⟨isOpen_ball, isBounded_ball, nonempty_ball.mpr hr, (convex_ball c r).isPreconnected, fun x hx ↦
    ⟨univ, isOpen_univ, mem_univ x, fun y ↦ ‖y - c‖ ^ 2 - r ^ 2, ball_defining_fn c hr hx⟩⟩

/-- The empty set is not a `C^2` bounded domain. -/
theorem not_isC2BoundedDomain_empty (n : ℕ) : ¬ IsC2BoundedDomain n ∅ :=
  fun h ↦ Set.not_nonempty_empty h.2.2.1

/-- Two disjoint open balls of positive radius do not form a connected `C^2` bounded domain. -/
theorem not_isC2BoundedDomain_two_disjoint_balls (n : ℕ) {c₁ c₂ : Euc[n + 1]} {r : ℝ}
    (hr : 0 < r) (hdist : 2 * r < dist c₁ c₂) :
    ¬ IsC2BoundedDomain n (ball c₁ r ∪ ball c₂ r) := fun h ↦ by
  rcases h.2.2.2.1 (ball c₁ r) (ball c₂ r) isOpen_ball isOpen_ball Subset.rfl
    ⟨c₁, Or.inl (mem_ball_self hr), mem_ball_self hr⟩
    ⟨c₂, Or.inr (mem_ball_self hr), mem_ball_self hr⟩ with ⟨y, _, hy₁, hy₂⟩
  rw [mem_ball] at hy₁ hy₂; linarith [dist_comm c₁ y ▸ dist_triangle c₁ y c₂]

/-- Any `C^2` bounded domain whose frontier is a Euclidean sphere is the corresponding open ball. -/
theorem isOpenBall_of_isC2BoundedDomain_of_isSphere_frontier {n : ℕ} {Ω : Set Euc[n + 1]}
    (hΩ : IsC2BoundedDomain n Ω) (hS : IsSphere (frontier Ω)) : IsOpenBall Ω := by
  rcases (isC2BoundedDomain_iff n Ω).mp hΩ with ⟨hopen, hbdd, ⟨x₀, hx₀⟩, -, -⟩
  rcases hS with ⟨c, r, hr, hfr⟩
  have hsub : Ω ⊆ ball c r := by
    intro x hxΩ; rw [mem_ball, dist_eq_norm]; by_contra hge; push Not at hge
    have hgt : r < ‖x - c‖ := lt_of_le_of_ne hge fun heq ↦
      (hfr.symm ▸ (by rw [mem_sphere, dist_eq_norm, heq.symm] : x ∈ sphere c r)).2
        (hopen.interior_eq.symm ▸ hxΩ)
    have hray_sub : (fun t : ℝ ↦ c + t • (x - c)) '' Ici 1 ⊆ Ω :=
      subset_of_isPreconnected_disjoint_frontier hopen
        (isPreconnected_Ici.image _
          (continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
        (Set.disjoint_left.mpr fun _ ⟨t, ht, hy⟩ hyfr ↦ by
          rw [← hy, hfr, mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one ht)] at hyfr
          linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (x - c))])
        ⟨x, ⟨1, le_rfl, by simp⟩, hxΩ⟩
    rcases hbdd.subset_closedBall c with ⟨M, hM⟩; have hxpos : 0 < ‖x - c‖ := lt_trans hr hgt
    let t : ℝ := max 1 ((M + 1) / ‖x - c‖)
    have hmem : c + t • (x - c) ∈ closedBall c M := hM (hray_sub ⟨t, le_max_left _ _, rfl⟩)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hmem
    linarith [show M + 1 ≤ t * ‖x - c‖ from (div_mul_cancel₀ (M + 1) hxpos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hxpos.le)]
  exact ⟨c, r, hr, Subset.antisymm hsub (subset_of_isPreconnected_disjoint_frontier hopen
    (convex_ball c r).isPreconnected (Set.disjoint_left.mpr fun _ hyb hys ↦ by
      rw [mem_ball] at hyb; rw [hfr, mem_sphere] at hys; linarith) ⟨x₀, hsub hx₀, hx₀⟩)⟩

/-! ### Section 3: Geometric measure properties of `IsC2BoundedOpen` -/

private lemma contDiffOn_gradient_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : Set E} {φ : E → ℝ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) : ContDiffOn ℝ 1 (gradient φ) U :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    (hφ.fderiv_of_isOpen hU (by norm_num))

private lemma finrank_orth_unit {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ = n := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (fun h0 : u = 0 ↦ by simp [h0] at hu), finrank_euclideanSpace_fin] at h
  omega

/-- Every `C^2` bounded nonempty open set in `ℝ^{n+1}` has strictly positive volume. -/
theorem IsC2BoundedOpen.euclideanVolume_pos {n : ℕ} {Ω : Set Euc[n + 1]}
    (hΩ : IsC2BoundedOpen n Ω) : 0 < euclideanVolume n Ω := by
  rcases hΩ with ⟨hopen, hbdd, ⟨x₀, hx₀⟩, -⟩
  rcases Metric.isOpen_iff.mp hopen x₀ hx₀ with ⟨r, hr, hball⟩
  rcases hbdd.subset_closedBall x₀ with ⟨R, hR⟩
  exact ENNReal.toReal_pos
    (lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hr) (measure_mono hball)).ne'
    ((measure_mono hR).trans_lt measure_closedBall_lt_top).ne

/-- Every `C^2` bounded nonempty open set in `ℝ^{n+1}` has nonempty frontier. -/
theorem IsC2BoundedOpen.frontier_nonempty {n : ℕ} {Ω : Set Euc[n + 1]}
    (hΩ : IsC2BoundedOpen n Ω) : (frontier Ω).Nonempty := by
  rcases hΩ with ⟨_, hbdd, hne, -⟩
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hemp) with rfl | rfl
  · exact Set.not_nonempty_empty hne
  · rcases hbdd.subset_closedBall (0 : Euc[n + 1]) with ⟨R, hR⟩
    have hmem := hR (mem_univ ((|R| + 1) • e[(0 : Fin (n + 1))]))
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < |R| + 1)] at hmem
    simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] at hmem
    linarith [le_abs_self R]

/-- The frontier of any `C^2` bounded open set in `ℝ^{n+1}` is compact. -/
theorem IsC2BoundedOpen.isCompact_frontier {n : ℕ} {Ω : Set Euc[n + 1]}
    (hΩ : IsC2BoundedOpen n Ω) : IsCompact (frontier Ω) :=
  isCompact_of_isClosed_isBounded isClosed_frontier (hΩ.2.1.closure.subset frontier_subset_closure)

/-- The `n`-dimensional Hausdorff measure of the frontier of a `C^2` bounded open set is finite. -/
theorem IsC2BoundedOpen.measure_frontier_lt_top {n : ℕ} {Ω : Set Euc[n + 1]}
    (hΩ : IsC2BoundedOpen n Ω) : μHE[n] (frontier Ω) < ⊤ := by
  have hloc : ∀ x ∈ frontier Ω, ∃ δ > 0, μHE[n] (ball x δ ∩ frontier Ω) < ⊤ := by
    intro x hx; rcases hΩ.2.2.2 x hx with ⟨U, hUopen, hxU, φ, hφcd, -, hφfr, hg_ne⟩
    let g₀ := gradient φ x; have hg_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg_ne
    let u := ‖g₀‖⁻¹ • g₀; have hu_norm : ‖u‖ = 1 := norm_inv_norm_smul hg_ne
    rcases Metric.isOpen_iff.mp hUopen x hxU with ⟨δ₁, hδ₁, hballU⟩
    rcases Metric.continuousAt_iff.mp (((contDiffOn_gradient_of_isOpen hUopen
      hφcd).continuousOn.continuousWithinAt hxU).continuousAt (hUopen.mem_nhds hxU))
        ((1 / 2) * ‖g₀‖) (by positivity) with ⟨δ₂, hδ₂, hδ₂g⟩
    let δ : ℝ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hsubU : ball x δ ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hballU
    let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ u)ᗮ
    let P : Euc[n + 1] → K := fun y ↦ ⟨y - inner ℝ u y • u, mem_orth_sub_inner_smul hu_norm y⟩
    have hpyth : ∀ y z, ‖y - z‖ ^ 2 = ‖P y - P z‖ ^ 2 + (inner ℝ u (y - z)) ^ 2 := fun y z ↦ by
      have hsub : (P y - P z : K).val = (y - z) - inner ℝ u (y - z) • u := by
        simp [P, inner_sub_right, sub_smul]; abel
      have horth : inner ℝ ((P y - P z : K).val) (inner ℝ u (y - z) • u) = 0 := by
        rw [real_inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (P y - P z).property, mul_zero]
      calc ‖y - z‖ ^ 2 = ‖(P y - P z : K).val + inner ℝ u (y - z) • u‖ ^ 2 := by rw [hsub]; simp
        _ = ‖P y - P z‖ ^ 2 + (inner ℝ u (y - z)) ^ 2 := by
            rw [norm_add_sq_real, Submodule.norm_coe, horth, norm_smul, hu_norm, mul_one,
              Real.norm_eq_abs, sq_abs]; ring
    let S := ball x δ ∩ frontier Ω
    have hanti : ∀ y ∈ S, ∀ z ∈ S, ‖y - z‖ ≤ 2 * ‖P y - P z‖ := fun y hy z hz ↦ by
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (y - z) ∈ ball x δ :=
        fun t ht ↦ (convex_ball x δ).add_smul_sub_mem hz.1 hy.1 ht
      let ψ : ℝ → ℝ := φ ∘ fun t : ℝ ↦ z + t • (y - z)
      have hψd : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt ψ (inner ℝ (gradient φ (z + t • (y - z))) (y - z)) t := fun t ht ↦
        ((((hφcd.contDiffAt (hUopen.mem_nhds (hsubU (hseg t ht)))).differentiableAt
          (by norm_num)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t
            ((((hasDerivAt_id t).smul_const (y - z)).const_add z).congr_deriv
              (one_smul ℝ _))).congr_deriv InnerProductSpace.toDual_apply_apply
      rcases exists_hasDerivAt_eq_slope ψ _ zero_lt_one
          (fun t ht ↦ (hψd t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ hψd t ⟨ht.1.le, ht.2.le⟩) with ⟨t₀, ht₀, hslope⟩
      have hψ0 : ψ 0 = 0 := by simpa [ψ] using (hφfr z (hsubU hz.1)).mp hz.2
      have hψ1 : ψ 1 = 0 := by simpa [ψ] using (hφfr y (hsubU hy.1)).mp hy.2
      rw [hψ1, hψ0, sub_zero, sub_zero, zero_div] at hslope
      have hg_diff : ‖gradient φ (z + t₀ • (y - z)) - g₀‖ ≤ (1 / 2) * ‖g₀‖ :=
        (hδ₂g (lt_of_lt_of_le (hseg t₀ ⟨ht₀.1.le, ht₀.2.le⟩) (min_le_right _ _))).le
      have hinner_g₀ : |inner ℝ g₀ (y - z)| ≤ (1 / 2) * ‖g₀‖ * ‖y - z‖ := by
        rw [show inner ℝ g₀ (y - z) = inner ℝ (g₀ - gradient φ (z + t₀ • (y - z))) (y - z) by
          rw [inner_sub_left, hslope, sub_zero]]
        exact (abs_real_inner_le_norm _ _).trans (by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hg_diff (norm_nonneg _))
      have hinner_u : |inner ℝ u (y - z)| ≤ (1 / 2) * ‖y - z‖ := by
        rw [show inner ℝ u (y - z) = ‖g₀‖⁻¹ * inner ℝ g₀ (y - z) from real_inner_smul_left _ _ _,
          abs_mul, abs_of_pos (inv_pos.mpr hg_pos)]
        exact (mul_le_mul_of_nonneg_left hinner_g₀ (inv_nonneg.mpr hg_pos.le)).trans_eq
          (by field_simp [hg_pos.ne'])
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hinner_u 2
      rw [sq_abs, mul_pow, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h1
      nlinarith [hpyth y z, norm_nonneg (y - z), norm_nonneg (P y - P z)]
    classical
    let T : Set K := P '' S
    let Ψ : K → Euc[n + 1] := fun w ↦ if hw : w ∈ T then Classical.choose hw else x
    have hΨ_spec : ∀ w (hw : w ∈ T), Ψ w ∈ S ∧ P (Ψ w) = w := fun w hw ↦ by
      simp only [Ψ, hw, ↓reduceDIte]; exact Classical.choose_spec hw
    have hS_sub : S ⊆ Ψ '' T := fun y hy ↦ ⟨P y, ⟨y, hy, rfl⟩, by
      rcases hΨ_spec (P y) ⟨y, hy, rfl⟩ with ⟨hΨS, hPΨ⟩
      have h0 := hanti (Ψ (P y)) hΨS y hy; rw [hPΨ, sub_self, norm_zero, mul_zero] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)⟩
    have hΨ_lip : LipschitzOnWith 2 Ψ T := LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ by
      rcases hΨ_spec w₁ hw₁ with ⟨h1S, h1P⟩; rcases hΨ_spec w₂ hw₂ with ⟨h2S, h2P⟩
      simpa [dist_eq_norm, h1P, h2P] using hanti (Ψ w₁) h1S (Ψ w₂) h2S
    have hT_ball : T ⊆ ball (P x) δ := by
      rintro _ ⟨y, hy, rfl⟩; rw [mem_ball, dist_eq_norm]; have hyx : ‖y - x‖ < δ := hy.1
      nlinarith [hpyth y x, sq_nonneg (inner ℝ u (y - x)), norm_nonneg (P y - P x),
        norm_nonneg (y - x)]
    have hvol : (Measure.euclideanHausdorffMeasure n : Measure K) = volume :=
      (congrArg (Measure.euclideanHausdorffMeasure (X := K)) (finrank_orth_unit hu_norm).symm).trans
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume
    have hle := (measure_mono hS_sub).trans ((euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
      hΨ_lip n).trans (mul_le_mul_right (measure_mono hT_ball) _))
    refine ⟨δ, hδ, hle.trans_lt ?_⟩; rw [hvol]
    exact ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top).lt_top measure_ball_lt_top
  choose δ hδ_pos hδ_fin using hloc
  rcases hΩ.isCompact_frontier.elim_finite_subcover (fun x : frontier Ω ↦
    ball x.val (δ x.val x.property))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ_pos x hx)⟩)
      with ⟨F, hFcov⟩
  refine lt_of_le_of_lt ((measure_mono (s := frontier Ω)
    (t := ⋃ x ∈ F, (ball x.val (δ x.val x.property) ∩ frontier Ω)) fun y hy ↦ ?_).trans
      (measure_biUnion_finset_le F _)) (ENNReal.sum_lt_top.mpr fun x _ ↦ hδ_fin x.val x.property)
  rcases mem_iUnion₂.mp (hFcov hy) with ⟨x, hxF, hyb⟩; exact mem_iUnion₂.mpr ⟨x, hxF, hyb, hy⟩

/-- Every `C^2` bounded nonempty open set in `ℝ^{n+1}` has strictly positive `n`-perimeter. -/
theorem IsC2BoundedOpen.euclideanPerimeter_pos {n : ℕ} {Ω : Set Euc[n + 1]}
    (hΩ : IsC2BoundedOpen n Ω) : 0 < euclideanPerimeter n Ω := by
  let π : Euc[n + 1] → Euc[n] := fun x ↦ WithLp.toLp 2 (Fin.tail x.ofLp)
  have hπ_norm : ∀ z : Euc[n + 1], ‖z‖ ^ 2 = (z 0) ^ 2 + ‖π z‖ ^ 2 := fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
    simp [π, Real.norm_eq_abs, sq_abs, Fin.tail]
  have hπ_lip : LipschitzWith 1 π := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have h := hπ_norm (x - y)
    rw [show π (x - y) = π x - π y by ext _; simp [π, Fin.tail]] at h
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (x - y), norm_nonneg (π x - π y), sq_nonneg ((x - y) 0)]
  rcases hΩ.2.2.1 with ⟨x₀, hx₀⟩; rcases Metric.isOpen_iff.mp hΩ.1 x₀ hx₀ with ⟨r, hr, hball⟩
  rcases hΩ.2.1.subset_closedBall x₀ with ⟨R, hR⟩
  have hcov : ball (π x₀) r ⊆ π '' frontier Ω := by
    intro w hw; rw [mem_ball, dist_eq_norm] at hw
    let L : ℝ → Euc[n + 1] := fun t ↦ WithLp.toLp 2 (Fin.cons t w.ofLp)
    have hL_lip : LipschitzWith 1 L := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      have h := hπ_norm (L t₁ - L t₂)
      rw [show (L t₁ - L t₂) 0 = t₁ - t₂ by simp [L],
        show π (L t₁ - L t₂) = 0 by ext _; simp [π, L, Fin.tail], norm_zero, zero_pow two_ne_zero,
        add_zero, ← sq_abs (t₁ - t₂)] at h
      rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
      nlinarith [norm_nonneg (L t₁ - L t₂), abs_nonneg (t₁ - t₂)]
    let t₀ := x₀ 0; let t₁ := x₀ 0 + (|R| + 1); have ht01 : t₀ ≤ t₁ := by linarith [abs_nonneg R]
    have hLt₀ : L t₀ ∈ Ω := hball (by
      rw [mem_ball, dist_eq_norm]; have h := hπ_norm (L t₀ - x₀)
      rw [show (L t₀ - x₀) 0 = 0 by simp [L, t₀],
        show π (L t₀ - x₀) = w - π x₀ by ext i; simp [π, L, Fin.tail]] at h
      nlinarith [norm_nonneg (L t₀ - x₀), norm_nonneg (w - π x₀)])
    have hLt₁ : L t₁ ∉ Ω := fun hmem ↦ by
      have hb := hR hmem; rw [mem_closedBall, dist_eq_norm] at hb
      have h := hπ_norm (L t₁ - x₀); rw [show (L t₁ - x₀) 0 = |R| + 1 by simp [L, t₁]] at h
      linarith [le_abs_self R, show |R| + 1 ≤ ‖L t₁ - x₀‖ by
        nlinarith [sq_nonneg ‖π (L t₁ - x₀)‖, norm_nonneg (L t₁ - x₀), abs_nonneg R]]
    rcases Set.not_disjoint_iff.mp (fun hdisj : Disjoint (L '' Icc t₀ t₁) (frontier Ω) ↦
      hLt₁ (subset_of_isPreconnected_disjoint_frontier hΩ.1
        ((convex_Icc t₀ t₁).isPreconnected.image L hL_lip.continuous.continuousOn) hdisj
        ⟨L t₀, ⟨t₀, ⟨le_rfl, ht01⟩, rfl⟩, hLt₀⟩ ⟨t₁, ⟨ht01, le_rfl⟩, rfl⟩))
          with ⟨_, ⟨t, -, rfl⟩, hp⟩
    exact ⟨L t, hp, by ext _; simp [π, L, Fin.tail]⟩
  have hpos_ball : 0 < μHE[n] (ball (π x₀) r) := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
    exact Metric.measure_ball_pos volume (π x₀) hr
  have hle : μHE[n] (ball (π x₀) r) ≤ μHE[n] (frontier Ω) := (measure_mono hcov).trans
    (by simpa using euclideanHausdorffMeasure_image_le_of_lipschitzOnWith hπ_lip.lipschitzOnWith n)
  exact ENNReal.toReal_pos (hpos_ball.trans_le hle).ne' hΩ.measure_frontier_lt_top.ne

end HypersurfaceRigidity
