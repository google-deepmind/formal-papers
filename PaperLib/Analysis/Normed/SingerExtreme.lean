module

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Convex.Extreme

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Extreme Duality Functionals, Pointwise Smoothness, and Singer's Finite-Dimensional Theorem

This module develops the extremal geometry of normalized duality sets in real and complex normed
spaces, pointwise smoothness of the norm, dual hyperplane distance and Birkhoff--James
orthogonality formulas, and Singer's extreme-point characterization of finite-dimensional best
approximation.

1. **Unit duality set and pointwise smoothness**: for `x : E`, `NormedSpace.unitDualitySet`
   collects all functionals `f : StrongDual 𝕜 E` of norm `1` attaining `f x = ‖x‖`. Whenever
   `x ≠ 0` in a normed space, `unitDualitySet 𝕜 x` is nonempty, real-convex, weak-star compact,
   and an extreme subset of the closed dual unit ball `Metric.closedBall 0 1`, so its extreme
   points are extreme points of the dual unit ball. Pointwise smoothness
   `NormedSpace.IsSmoothAt 𝕜 x` asserts `x ≠ 0` and `(TauCeti.dualitySet 𝕜 x).Subsingleton`, and
   is characterized via `unitDualitySet 𝕜 x`, equality of directional norm tangents
   `normTangentNeg x y = normTangentPos x y`, local right-additivity of
   `IsBirkhoffOrthogonal`, and invariance under linear isometric equivalences.
2. **Extreme-point representation of directional norm tangents**: for `x ≠ 0`,
   `normTangentPos x y` and `normTangentNeg x y` are the least upper bound and greatest lower
   bound of `RCLike.re (f y)` as `f` varies over `(unitDualitySet 𝕜 x).extremePoints ℝ`, proved
   via Ascoli--Mazur representation and the Krein--Milman theorem in `WeakDual 𝕜 E`.
3. **Dual hyperplane distance and reflexive Birkhoff--James orthogonality**: the distance from
   `f : StrongDual 𝕜 E` to `Submodule.span 𝕜 {g}` equals the operator norm of the restriction of
   `f` to `LinearMap.ker g.toLinearMap`, equals the supremum of `‖f x‖` over unit vectors in
   `ker g`, is attained when `E` is reflexive and `ker g` is nontrivial, and yields a
   norm-attaining unit vector satisfying `f x * g x = 0` (indeed `g x = 0`) whenever `f` is
   smooth and `IsBirkhoffOrthogonal 𝕜 f g`.
4. **Singer's finite-dimensional extreme-point best-approximation theorem**: for a
   finite-dimensional subspace `W : Submodule 𝕜 E` (`x ∉ W`, `y ∈ W`),
   `y ∈ NormedSpace.metricProjSet (W : Set E) x` holds if and only if there exist
   `1 ≤ h ≤ Module.finrank ℝ 𝕜 * Module.finrank 𝕜 W + 1` extreme points `f i` of
   `Metric.closedBall (0 : StrongDual 𝕜 E) 1` and positive weights `t i` summing to `1` such that
   `∑ i, (t i : 𝕜) • f i` annihilates `W` and each `f i (x - y) = ‖x - y‖`, with explicit real
   (`h ≤ finrank ℝ W + 1`) and complex (`h ≤ 2 * finrank ℂ W + 1`) specializations.
5. **Concrete nontrivial witnesses and sharpness**: an explicit 3-point Singer decomposition
   attaining `h = dim W + 1 = 3` on a 2-dimensional zero-sum plane in `Fin 3 → ℝ`, together with
   sharpness witnesses for `W = ⊤` where `x ∉ W` fails.

## Main declarations

* `NormedSpace.unitDualitySet`, `NormedSpace.unitDualitySet_def`,
  `NormedSpace.mem_unitDualitySet_iff`, `NormedSpace.unitDualitySet_nonempty`,
  `NormedSpace.convex_unitDualitySet`, `NormedSpace.isExtreme_closedBall_unitDualitySet`,
  `NormedSpace.extremePoints_unitDualitySet_subset`,
  `NormedSpace.isCompact_toWeakDual_unitDualitySet`, `NormedSpace.unitDualitySet_smul_unit`
* `NormedSpace.IsSmoothAt`, `NormedSpace.isSmoothAt_def`, `NormedSpace.isSmoothAt_iff`,
  `NormedSpace.isSmoothAt_iff_unitDualitySet_subsingleton`,
  `NormedSpace.isSmoothAt_iff_existsUnique_unitDualitySet`,
  `NormedSpace.isSmoothAt_iff_forall_normTangent`,
  `NormedSpace.isSmoothAt_iff_forall_normTangent_of_nontrivial`,
  `NormedSpace.IsSmoothNorm.isSmoothAt`, `NormedSpace.isSmoothAt_iff_real`,
  `NormedSpace.IsSmoothAt.smul`,
  `NormedSpace.IsSmoothAt.isBirkhoffOrthogonal_add_right`,
  `LinearIsometryEquiv.isSmoothAt_iff`
* `NormedSpace.re_apply_le_normTangentPos_of_mem_unitDualitySet`,
  `NormedSpace.normTangentNeg_le_re_apply_of_mem_unitDualitySet`,
  `NormedSpace.isLUB_re_apply_extremePoints_unitDualitySet`,
  `NormedSpace.isGLB_re_apply_extremePoints_unitDualitySet`,
  `NormedSpace.isLUB_apply_extremePoints_unitDualitySet`,
  `NormedSpace.isGLB_apply_extremePoints_unitDualitySet`
* `StrongDual.infDist_span_eq_opNorm_ker`, `StrongDual.infDist_span_eq_sSup_ker`,
  `StrongDual.exists_norm_eq_infDist_span_ker`,
  `StrongDual.exists_norm_eq_and_mul_eq_zero_of_isBirkhoffOrthogonal`
* `Submodule.mem_metricProjSet_of_exists_extremePoints`,
  `Submodule.exists_extremePoints_of_mem_metricProjSet_finrank`,
  `Submodule.mem_metricProjSet_iff_exists_extremePoints_finrank`,
  `Submodule.mem_metricProjSet_iff_exists_extremePoints_real`,
  `Submodule.mem_metricProjSet_iff_exists_extremePoints_complex`
* `NormedSpace.zeroSumPlaneSubmodule`, `NormedSpace.zeroSumPlane_singer_witness`,
  `NormedSpace.top_unitDualitySet_sharpness_witness`

## References

* Arpita Mal, *Min-max relations for tuples of operators in terms of component spaces*,
  arXiv:2503.10128 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped Pointwise

namespace NormedSpace

/-! ### Unit duality set and pointwise smoothness -/

section UnitDualitySet

variable {𝕜 E : Type*} [RCLike 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) in
/-- The **unit duality set** of `x : E`, consisting of all continuous `𝕜`-linear functionals of
operator norm `1` attaining `f x = (‖x‖ : 𝕜)`. -/
def unitDualitySet (x : E) : Set (StrongDual 𝕜 E) :=
  {f | ‖f‖ = 1 ∧ f x = (‖x‖ : 𝕜)}

/-- Defining set expression for `NormedSpace.unitDualitySet`. -/
theorem unitDualitySet_def (x : E) :
    unitDualitySet 𝕜 x = {f : StrongDual 𝕜 E | ‖f‖ = 1 ∧ f x = (‖x‖ : 𝕜)} := by
  rfl

/-- Membership characterization for `NormedSpace.unitDualitySet`. -/
@[simp, grind =]
theorem mem_unitDualitySet_iff {x : E} {f : StrongDual 𝕜 E} :
    f ∈ unitDualitySet 𝕜 x ↔ ‖f‖ = 1 ∧ f x = (‖x‖ : 𝕜) := by
  rfl

/-- Scaling a vector by a unit scalar `c : 𝕜` (`‖c‖ = 1`) transforms `unitDualitySet` by
`star c`. -/
theorem unitDualitySet_smul_unit {c : 𝕜} (hc : ‖c‖ = 1) (x : E) :
    unitDualitySet 𝕜 (c • x) = star c • unitDualitySet 𝕜 x := by
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ one_ne_zero)
  have hsc_norm : ‖star c‖ = 1 := by simpa using hc
  have hsc_mul : star c * c = 1 := by
    rw [RCLike.star_def, RCLike.conj_mul, hc]
    norm_num
  have hinv : (star c)⁻¹ = c := inv_eq_of_mul_eq_one_right hsc_mul
  ext f
  simp only [mem_unitDualitySet_iff, Set.mem_smul_set_iff_inv_smul_mem₀ (star_ne_zero.mpr hc_ne),
    norm_smul, norm_inv, hsc_norm, inv_one, one_mul, map_smul, smul_eq_mul, smul_apply]
  refine and_congr_right fun _ ↦ ?_
  rw [hc, one_mul, hinv]

end Seminormed

section Normed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma im_eq_zero_of_re_eq_norm_of_le_norm {x : E} {f : StrongDual 𝕜 E}
    (hle : ‖f‖ ≤ 1) (hre : RCLike.re (f x) = ‖x‖) :
    f x = (‖x‖ : 𝕜) := by
  have hnorm : ‖f x‖ ≤ ‖x‖ := by
    calc ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg x)
      _ = ‖x‖ := one_mul ‖x‖
  have hsq : ‖f x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [RCLike.norm_sq_eq_def, hre] at hsq
  have him_sq : RCLike.im (f x) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  have him : RCLike.im (f x) = 0 := sq_eq_zero_iff.mp him_sq
  apply RCLike.ext <;> simp [hre, him]

/-- At any nonzero vector `x : E`, the norm equality `‖f‖ = 1` in `unitDualitySet 𝕜 x` may be
relaxed to `‖f‖ ≤ 1`. -/
theorem mem_unitDualitySet_iff_norm_le {x : E} (hx : x ≠ 0) {f : StrongDual 𝕜 E} :
    f ∈ unitDualitySet 𝕜 x ↔ ‖f‖ ≤ 1 ∧ f x = (‖x‖ : 𝕜) := by
  rw [mem_unitDualitySet_iff]
  refine ⟨fun ⟨hn, hx'⟩ ↦ ⟨hn.le, hx'⟩, fun ⟨hle, hx'⟩ ↦ ⟨le_antisymm hle ?_, hx'⟩⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := f.le_opNorm x
  rw [hx', RCLike.norm_ofReal, abs_norm] at h
  exact (le_mul_iff_one_le_left hx_pos).mp h

variable (𝕜) in
/-- For any nonzero vector `x : E`, `unitDualitySet 𝕜 x` is nonempty. -/
theorem unitDualitySet_nonempty {x : E} (hx : x ≠ 0) :
    (unitDualitySet 𝕜 x).Nonempty := by
  obtain ⟨g, hgn, hgx⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx)
  exact ⟨g, (mem_unitDualitySet_iff).mpr ⟨hgn, hgx⟩⟩

/-- For any nonzero vector `x : E`, `unitDualitySet 𝕜 x` is convex over `ℝ`. -/
theorem convex_unitDualitySet {x : E} (hx : x ≠ 0) :
    Convex ℝ (unitDualitySet 𝕜 x) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  obtain ⟨hf₁n, hf₁x⟩ := (mem_unitDualitySet_iff_norm_le hx).mp hf₁
  obtain ⟨hf₂n, hf₂x⟩ := (mem_unitDualitySet_iff_norm_le hx).mp hf₂
  refine (mem_unitDualitySet_iff_norm_le hx).mpr ⟨?_, ?_⟩
  · calc ‖a • f₁ + b • f₂‖ ≤ ‖a • f₁‖ + ‖b • f₂‖ := norm_add_le _ _
      _ = a * ‖f₁‖ + b * ‖f₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  · have hab_k : (a : 𝕜) + (b : 𝕜) = 1 := by exact_mod_cast hab
    simp only [add_apply, smul_apply, hf₁x, hf₂x, RCLike.real_smul_eq_coe_mul]
    linear_combination (‖x‖ : 𝕜) * hab_k

/-- For any nonzero vector `x : E`, `unitDualitySet 𝕜 x` is an extreme subset of the closed unit
ball `Metric.closedBall (0 : StrongDual 𝕜 E) 1`. -/
theorem isExtreme_closedBall_unitDualitySet {x : E} (hx : x ≠ 0) :
    IsExtreme ℝ (Metric.closedBall (0 : StrongDual 𝕜 E) 1) (unitDualitySet 𝕜 x) := by
  refine ⟨fun f hf ↦ mem_closedBall_zero_iff.mpr ((mem_unitDualitySet_iff).mp hf).1.le, ?_⟩
  intro f₁ hf₁ f₂ hf₂ f hf hseg
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hf₁n : ‖f₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hf₁
  have hf₂n : ‖f₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hf₂
  have hfx : f x = (‖x‖ : 𝕜) := ((mem_unitDualitySet_iff).mp hf).2
  have hre₁ : RCLike.re (f₁ x) ≤ ‖x‖ := (RCLike.re_le_norm (f₁ x)).trans <| by
    calc ‖f₁ x‖ ≤ ‖f₁‖ * ‖x‖ := f₁.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf₁n (norm_nonneg x)
      _ = ‖x‖ := one_mul ‖x‖
  have hre₂ : RCLike.re (f₂ x) ≤ ‖x‖ := (RCLike.re_le_norm (f₂ x)).trans <| by
    calc ‖f₂ x‖ ≤ ‖f₂‖ * ‖x‖ := f₂.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf₂n (norm_nonneg x)
      _ = ‖x‖ := one_mul ‖x‖
  have hsum_re : a * RCLike.re (f₁ x) + b * RCLike.re (f₂ x) = ‖x‖ := by
    have hval := congrArg (fun φ : StrongDual 𝕜 E ↦ RCLike.re (φ x)) hcomb
    simpa [RCLike.real_smul_eq_coe_mul, hfx] using hval
  have hre₁_eq : RCLike.re (f₁ x) = ‖x‖ := by
    by_contra hne
    have hlt : RCLike.re (f₁ x) < ‖x‖ := lt_of_le_of_ne hre₁ hne
    have h1 : a * RCLike.re (f₁ x) < a * ‖x‖ := mul_lt_mul_of_pos_left hlt ha
    have h2 : b * RCLike.re (f₂ x) ≤ b * ‖x‖ := mul_le_mul_of_nonneg_left hre₂ hb.le
    have hsum_rhs : a * ‖x‖ + b * ‖x‖ = ‖x‖ := by linear_combination ‖x‖ * hab
    linarith
  exact (mem_unitDualitySet_iff_norm_le hx).mpr
    ⟨hf₁n, im_eq_zero_of_re_eq_norm_of_le_norm hf₁n hre₁_eq⟩

/-- For any nonzero vector `x : E`, every extreme point of `unitDualitySet 𝕜 x` is an extreme
point of the closed unit ball of `StrongDual 𝕜 E`. -/
theorem extremePoints_unitDualitySet_subset {x : E} (hx : x ≠ 0) :
    (unitDualitySet 𝕜 x).extremePoints ℝ ⊆
      (Metric.closedBall (0 : StrongDual 𝕜 E) 1).extremePoints ℝ :=
  (isExtreme_closedBall_unitDualitySet hx).extremePoints_subset_extremePoints

/-- For any nonzero vector `x : E`, the image of `unitDualitySet 𝕜 x` in `WeakDual 𝕜 E` is
compact in the weak-star topology. -/
theorem isCompact_toWeakDual_unitDualitySet {x : E} (hx : x ≠ 0) :
    IsCompact (StrongDual.toWeakDual '' unitDualitySet 𝕜 x) := by
  have himg : StrongDual.toWeakDual '' unitDualitySet 𝕜 x =
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1) ∩
        {φ : WeakDual 𝕜 E | φ x = (‖x‖ : 𝕜)} := by
    ext φ
    simp only [Set.mem_image, mem_unitDualitySet_iff_norm_le hx, Set.mem_inter_iff,
      Set.mem_preimage, mem_closedBall_zero_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, ⟨hfn, hfx⟩, rfl⟩
      exact ⟨by simpa using hfn, hfx⟩
    · rintro ⟨hφn, hφx⟩
      exact ⟨WeakDual.toStrongDual φ, ⟨hφn, hφx⟩, rfl⟩
  rw [himg]
  exact (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) 1).inter_right
    (isClosed_eq (WeakDual.continuous_eval continuous_id x) continuous_const)

end Normed

end UnitDualitySet

section PointwiseSmoothness

variable {𝕜 E : Type*} [RCLike 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) in
/-- A vector `x : E` is a **smooth point** of the norm (written `NormedSpace.IsSmoothAt 𝕜 x`) if
`x ≠ 0` and its normalized duality set `TauCeti.dualitySet 𝕜 x` has at most one functional. -/
def IsSmoothAt (x : E) : Prop :=
  x ≠ 0 ∧ (TauCeti.dualitySet 𝕜 x).Subsingleton

/-- Defining characterization of `NormedSpace.IsSmoothAt`. -/
theorem isSmoothAt_def {x : E} :
    IsSmoothAt 𝕜 x ↔ x ≠ 0 ∧ (TauCeti.dualitySet 𝕜 x).Subsingleton := by
  rfl

/-- Unique-functional characterization of `NormedSpace.IsSmoothAt`. -/
theorem isSmoothAt_iff {x : E} :
    IsSmoothAt 𝕜 x ↔ x ≠ 0 ∧ ∃! f : StrongDual 𝕜 E, f ∈ TauCeti.dualitySet 𝕜 x := by
  rw [isSmoothAt_def]
  refine and_congr_right fun _ ↦ ⟨fun hsub ↦ ?_, fun ⟨f, _, huniq⟩ g₁ hg₁ g₂ hg₂ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty 𝕜 x
    exact ⟨f, hf, fun g hg ↦ hsub hg hf⟩
  · exact (huniq g₁ hg₁).trans (huniq g₂ hg₂).symm

/-- Pointwise smoothness is invariant under nonzero scalar multiplication. -/
theorem IsSmoothAt.smul {x : E} (hx : IsSmoothAt 𝕜 x) {c : 𝕜} (hc : c ≠ 0) :
    IsSmoothAt 𝕜 (c • x) := by
  rw [isSmoothAt_def] at hx ⊢
  refine ⟨smul_ne_zero hc hx.1, ?_⟩
  rw [TauCeti.dualitySet_smul]
  intro f₁ ⟨g₁, hg₁, h₁⟩ f₂ ⟨g₂, hg₂, h₂⟩
  rw [← h₁, ← h₂, hx.2 hg₁ hg₂]

/-- At a smooth point `x`, Birkhoff--James orthogonality `IsBirkhoffOrthogonal 𝕜 x ·` is
right-additive. -/
theorem IsSmoothAt.isBirkhoffOrthogonal_add_right {x y z : E} (hx : IsSmoothAt 𝕜 x)
    (hy : IsBirkhoffOrthogonal 𝕜 x y) (hz : IsBirkhoffOrthogonal 𝕜 x z) :
    IsBirkhoffOrthogonal 𝕜 x (y + z) := by
  obtain ⟨f₁, hf₁, hfy⟩ := isBirkhoffOrthogonal_iff_exists_dualitySet.mp hy
  obtain ⟨f₂, hf₂, hfz⟩ := isBirkhoffOrthogonal_iff_exists_dualitySet.mp hz
  have hsub := (isSmoothAt_def.mp hx).2
  rw [hsub hf₂ hf₁] at hfz
  exact isBirkhoffOrthogonal_iff_exists_dualitySet.mpr
    ⟨f₁, hf₁, by rw [map_add, hfy, hfz, add_zero]⟩

end Seminormed

section Normed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- At any vector `x` of a normed space, `IsSmoothAt 𝕜 x` holds if and only if `x ≠ 0` and
`unitDualitySet 𝕜 x` is a subsingleton. -/
theorem isSmoothAt_iff_unitDualitySet_subsingleton {x : E} :
    IsSmoothAt 𝕜 x ↔ x ≠ 0 ∧ (unitDualitySet 𝕜 x).Subsingleton := by
  rw [isSmoothAt_def]
  refine and_congr_right fun hx ↦ ?_
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnx : (‖x‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hx_pos.ne'
  constructor
  · intro hsub f₁ hf₁ f₂ hf₂
    obtain ⟨hf₁n, hf₁x⟩ := (mem_unitDualitySet_iff).mp hf₁
    obtain ⟨hf₂n, hf₂x⟩ := (mem_unitDualitySet_iff).mp hf₂
    have h₁ : (‖x‖ : 𝕜) • f₁ ∈ TauCeti.dualitySet 𝕜 x :=
      TauCeti.smul_mem_dualitySet hf₁n.le hf₁x
    have h₂ : (‖x‖ : 𝕜) • f₂ ∈ TauCeti.dualitySet 𝕜 x :=
      TauCeti.smul_mem_dualitySet hf₂n.le hf₂x
    exact smul_right_injective (StrongDual 𝕜 E) hnx (hsub h₁ h₂)
  · intro hsub f₁ hf₁ f₂ hf₂
    obtain ⟨hf₁x, hf₁n⟩ := (TauCeti.mem_dualitySet_iff).mp hf₁
    obtain ⟨hf₂x, hf₂n⟩ := (TauCeti.mem_dualitySet_iff).mp hf₂
    let g₁ : StrongDual 𝕜 E := (‖x‖⁻¹ : 𝕜) • f₁
    let g₂ : StrongDual 𝕜 E := (‖x‖⁻¹ : 𝕜) • f₂
    have hg₁ : g₁ ∈ unitDualitySet 𝕜 x := by
      refine (mem_unitDualitySet_iff).mpr ⟨?_, ?_⟩
      · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, hf₁n, inv_mul_cancel₀ hx_pos.ne']
      · simp [g₁, hf₁x, sq, inv_mul_cancel_left₀ hnx]
    have hg₂ : g₂ ∈ unitDualitySet 𝕜 x := by
      refine (mem_unitDualitySet_iff).mpr ⟨?_, ?_⟩
      · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, hf₂n, inv_mul_cancel₀ hx_pos.ne']
      · simp [g₂, hf₂x, sq, inv_mul_cancel_left₀ hnx]
    exact smul_right_injective (StrongDual 𝕜 E) (inv_ne_zero hnx) (hsub hg₁ hg₂)

/-- Unique-functional characterization of `IsSmoothAt 𝕜 x` in terms of `unitDualitySet 𝕜 x`. -/
theorem isSmoothAt_iff_existsUnique_unitDualitySet {x : E} :
    IsSmoothAt 𝕜 x ↔ x ≠ 0 ∧ ∃! f : StrongDual 𝕜 E, f ∈ unitDualitySet 𝕜 x := by
  rw [isSmoothAt_iff_unitDualitySet_subsingleton]
  refine and_congr_right fun hx ↦ ⟨fun hsub ↦ ?_, fun ⟨f, _, huniq⟩ g₁ hg₁ g₂ hg₂ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := unitDualitySet_nonempty 𝕜 hx
    exact ⟨f, hf, fun g hg ↦ hsub hg hf⟩
  · exact (huniq g₁ hg₁).trans (huniq g₂ hg₂).symm

end Normed

section RealAndSmoothNorm

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Pointwise smoothness over `𝕜` (`ℝ` or `ℂ`) is equivalent to pointwise smoothness over `ℝ`. -/
theorem isSmoothAt_iff_real {x : E} :
    IsSmoothAt 𝕜 x ↔ IsSmoothAt ℝ x := by
  rw [isSmoothAt_def, isSmoothAt_def, dualitySet_subsingleton_iff 𝕜]

/-- Pointwise smoothness characterization via equality of one-sided directional norm tangents
`normTangentNeg x y = normTangentPos x y`. -/
theorem isSmoothAt_iff_forall_normTangent {x : E} :
    IsSmoothAt 𝕜 x ↔ x ≠ 0 ∧ ∀ y : E, normTangentNeg x y = normTangentPos x y := by
  rw [isSmoothAt_iff_real, isSmoothAt_def]
  refine and_congr_right fun hx ↦ ?_
  exact dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos (norm_pos_iff.mpr hx)

/-- In a nontrivial space, `∀ y, normTangentNeg x y = normTangentPos x y` automatically forces
`x ≠ 0`, hence characterizes `IsSmoothAt 𝕜 x`. -/
theorem isSmoothAt_iff_forall_normTangent_of_nontrivial [Nontrivial E] {x : E} :
    IsSmoothAt 𝕜 x ↔ ∀ y : E, normTangentNeg x y = normTangentPos x y := by
  rw [isSmoothAt_iff_forall_normTangent]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have hy0 := h y
  rw [normTangentNeg_zero_left, normTangentPos_zero_left] at hy0
  have hnorm : ‖y‖ = 0 := by linarith
  exact hy (norm_eq_zero.mp hnorm)

/-- Every nonzero vector in a smooth normed space is a smooth point of the norm. -/
theorem IsSmoothNorm.isSmoothAt [IsSmoothNorm E] {x : E} (hx : x ≠ 0) :
    IsSmoothAt 𝕜 x :=
  (isSmoothAt_def).mpr ⟨hx, (dualitySet_subsingleton_iff 𝕜).mpr
    (IsSmoothNorm.dualitySet_subsingleton x)⟩

end RealAndSmoothNorm

end PointwiseSmoothness

end NormedSpace

namespace LinearIsometryEquiv

/-- Linear isometric equivalences over `𝕜` preserve and reflect pointwise smoothness of the
norm. -/
theorem isSmoothAt_iff {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) {x : E} :
    NormedSpace.IsSmoothAt 𝕜 (e x) ↔ NormedSpace.IsSmoothAt 𝕜 x := by
  rw [NormedSpace.isSmoothAt_def, NormedSpace.isSmoothAt_def, map_ne_zero_iff e e.injective]
  refine and_congr_right fun _ ↦ ?_
  let pull : StrongDual 𝕜 F → StrongDual 𝕜 E :=
    fun f ↦ f.comp e.toLinearIsometry.toContinuousLinearMap
  have hnorm_pull (f : StrongDual 𝕜 F) : ‖pull f‖ = ‖f‖ := by
    apply le_antisymm
    · exact (f.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (e.toLinearIsometry.norm_toContinuousLinearMap_le))
    · refine f.opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
      have hy : e (e.symm y) = y := e.apply_symm_apply y
      calc ‖f y‖ = ‖pull f (e.symm y)‖ := by simp [pull, hy]
        _ ≤ ‖pull f‖ * ‖e.symm y‖ := (pull f).le_opNorm _
        _ = ‖pull f‖ * ‖y‖ := by rw [e.symm.norm_map]
  have hmem_pull {f : StrongDual 𝕜 F} :
      pull f ∈ TauCeti.dualitySet 𝕜 x ↔ f ∈ TauCeti.dualitySet 𝕜 (e x) := by
    simp only [TauCeti.mem_dualitySet_iff, pull, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, coe_toLinearIsometry, e.norm_map, hnorm_pull]
  have hpull_inj : Function.Injective pull := fun f₁ f₂ h ↦ by
    ext y
    simpa [pull] using DFunLike.congr_fun h (e.symm y)
  have hpull_surj : Function.Surjective pull := fun g ↦ by
    refine ⟨g.comp e.symm.toLinearIsometry.toContinuousLinearMap, ?_⟩
    ext z
    simp [pull]
  constructor
  · intro hsub g₁ hg₁ g₂ hg₂
    obtain ⟨f₁, rfl⟩ := hpull_surj g₁
    obtain ⟨f₂, rfl⟩ := hpull_surj g₂
    rw [hsub (hmem_pull.mp hg₁) (hmem_pull.mp hg₂)]
  · intro hsub f₁ hf₁ f₂ hf₂
    exact hpull_inj (hsub (hmem_pull.mpr hf₁) (hmem_pull.mpr hf₂))

end LinearIsometryEquiv

namespace NormedSpace

/-! ### Extreme-point representation of one-sided Gâteaux derivatives -/

section ExtremeGateaux

private lemma weakDual_add_apply {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (φ₁ φ₂ : WeakDual 𝕜 E) (z : E) :
    (φ₁ + φ₂) z = φ₁ z + φ₂ z := by
  rw [← WeakDual.toStrongDual_apply (φ₁ + φ₂) z, map_add, add_apply,
    WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply]

private lemma convex_toWeakDual_image {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set (StrongDual 𝕜 E)}
    (hS : Convex ℝ S) :
    Convex ℝ (StrongDual.toWeakDual '' S) := by
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ a b ha hb hab
  refine ⟨a • f₁ + b • f₂, hS hf₁ hf₂ ha hb hab, DFunLike.ext _ _ fun z ↦ ?_⟩
  rw [StrongDual.toWeakDual_apply, add_apply, smul_apply, smul_apply,
    weakDual_add_apply, WeakDual.real_smul_apply, WeakDual.real_smul_apply,
    StrongDual.toWeakDual_apply, StrongDual.toWeakDual_apply,
    RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul]

private lemma extremePoints_toWeakDual_image {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set (StrongDual 𝕜 E)) :
    StrongDual.toWeakDual '' S.extremePoints ℝ =
      (StrongDual.toWeakDual '' S).extremePoints ℝ := by
  ext ψ
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g, hg.1, rfl⟩, ?_⟩
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have hcomb' : a • g₁ + b • g₂ = g := DFunLike.ext _ _ fun z ↦ by
      have hz := DFunLike.congr_fun hcomb z
      rw [weakDual_add_apply, WeakDual.real_smul_apply, WeakDual.real_smul_apply,
        StrongDual.toWeakDual_apply, StrongDual.toWeakDual_apply,
        StrongDual.toWeakDual_apply] at hz
      simpa only [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul] using hz
    exact congrArg StrongDual.toWeakDual (hg.2 hg₁ hg₂ ⟨a, b, ha, hb, hab, hcomb'⟩)
  · rintro ⟨⟨g, hg, rfl⟩, hext⟩
    refine ⟨g, ⟨hg, fun g₁ hg₁ g₂ hg₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩, rfl⟩
    have hcomb' : a • StrongDual.toWeakDual g₁ + b • StrongDual.toWeakDual g₂ =
        StrongDual.toWeakDual g := DFunLike.ext _ _ fun z ↦ by
      have hz := DFunLike.congr_fun hcomb z
      rw [weakDual_add_apply, WeakDual.real_smul_apply, WeakDual.real_smul_apply,
        StrongDual.toWeakDual_apply, StrongDual.toWeakDual_apply, StrongDual.toWeakDual_apply]
      simpa only [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul] using hz
    have heq := hext ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb'⟩
    exact DFunLike.ext _ _ fun z ↦ by
      simpa only [StrongDual.toWeakDual_apply] using DFunLike.congr_fun heq z

section RCLikeGateaux

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- For every `f ∈ unitDualitySet 𝕜 x`, `RCLike.re (f y)` never exceeds `normTangentPos x y`. -/
theorem re_apply_le_normTangentPos_of_mem_unitDualitySet {x : E} {f : StrongDual 𝕜 E}
    (hf : f ∈ unitDualitySet 𝕜 x) (y : E) :
    RCLike.re (f y) ≤ normTangentPos x y := by
  obtain ⟨hfn, hfx⟩ := (mem_unitDualitySet_iff).mp hf
  let u : StrongDual ℝ E := (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)).symm f
  have hun : ‖u‖ ≤ 1 := by
    rw [← hfn]
    exact ((StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)).symm.norm_map f).le
  have hux : u x = ‖x‖ := by
    change RCLike.re (f x) = ‖x‖
    simpa using congrArg RCLike.re hfx
  exact apply_le_normTangentPos_of_norm_le_one hun hux y

/-- For every `f ∈ unitDualitySet 𝕜 x`, `normTangentNeg x y` never exceeds `RCLike.re (f y)`. -/
theorem normTangentNeg_le_re_apply_of_mem_unitDualitySet {x : E} {f : StrongDual 𝕜 E}
    (hf : f ∈ unitDualitySet 𝕜 x) (y : E) :
    normTangentNeg x y ≤ RCLike.re (f y) := by
  have hle := re_apply_le_normTangentPos_of_mem_unitDualitySet hf (-y)
  rw [map_neg, map_neg] at hle
  rw [normTangentNeg_eq_neg_normTangentPos_neg]
  linarith

/-- **Extreme-point representation of the right directional norm derivative**: for `x ≠ 0`,
`normTangentPos x y` is the least upper bound of `RCLike.re (f y)` over
`(unitDualitySet 𝕜 x).extremePoints ℝ`. -/
theorem isLUB_re_apply_extremePoints_unitDualitySet {x : E} (hx : x ≠ 0) (y : E) :
    IsLUB ((fun f : StrongDual 𝕜 E ↦ RCLike.re (f y)) ''
      (unitDualitySet 𝕜 x).extremePoints ℝ) (normTangentPos x y) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact re_apply_le_normTangentPos_of_mem_unitDualitySet (extremePoints_subset hf) y
  · intro c hc
    obtain ⟨u₀, ⟨hu₀n, hu₀x⟩, hu₀y⟩ := (isGreatest_normTangentPos x y).1
    let f₀ : StrongDual 𝕜 E := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E) u₀
    have hf₀n : ‖f₀‖ ≤ 1 := by
      rw [← (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)).norm_map u₀] at hu₀n
      exact hu₀n
    have hre_f₀x : RCLike.re (f₀ x) = ‖x‖ := by
      change RCLike.re ((StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E) u₀) x) = ‖x‖
      rw [StrongDual.extendRCLikeₗᵢ_apply]
      simpa using hu₀x
    have hf₀x : f₀ x = (‖x‖ : 𝕜) := im_eq_zero_of_re_eq_norm_of_le_norm hf₀n hre_f₀x
    have hf₀ : f₀ ∈ unitDualitySet 𝕜 x := (mem_unitDualitySet_iff_norm_le hx).mpr ⟨hf₀n, hf₀x⟩
    let K : Set (WeakDual 𝕜 E) := StrongDual.toWeakDual '' unitDualitySet 𝕜 x
    have hK_comp : IsCompact K := isCompact_toWeakDual_unitDualitySet hx
    have hK_conv : Convex ℝ K := convex_toWeakDual_image (convex_unitDualitySet hx)
    have hK_km : closure (convexHull ℝ (K.extremePoints ℝ)) = K :=
      closure_convexHull_extremePoints hK_comp hK_conv
    let half : Set (WeakDual 𝕜 E) := {ψ | RCLike.re (ψ y) ≤ c}
    have hhalf_conv : Convex ℝ half := by
      intro ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab
      change RCLike.re ((a • ψ₁ + b • ψ₂) y) ≤ c
      have hre : RCLike.re ((a • ψ₁ + b • ψ₂) y) =
          a * RCLike.re (ψ₁ y) + b * RCLike.re (ψ₂ y) := by
        change RCLike.re ((a • ψ₁) y + (b • ψ₂) y) = _
        rw [map_add, WeakDual.real_smul_apply, WeakDual.real_smul_apply]
        simp
      rw [hre]
      calc a * RCLike.re (ψ₁ y) + b * RCLike.re (ψ₂ y)
          ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hψ₁ ha)
              (mul_le_mul_of_nonneg_left hψ₂ hb)
        _ = c := by linear_combination c * hab
    have hhalf_closed : IsClosed half :=
      isClosed_le (RCLike.continuous_re.comp (WeakDual.continuous_eval continuous_id y))
        continuous_const
    have hext_sub : K.extremePoints ℝ ⊆ half := by
      rw [← extremePoints_toWeakDual_image (unitDualitySet 𝕜 x)]
      rintro _ ⟨f, hf, rfl⟩
      exact hc ⟨f, hf, rfl⟩
    have hK_sub : K ⊆ half := by
      rw [← hK_km]
      exact closure_minimal (convexHull_min hext_sub hhalf_conv) hhalf_closed
    have hf₀_half : StrongDual.toWeakDual f₀ ∈ half := hK_sub ⟨f₀, hf₀, rfl⟩
    have hf₀_val : RCLike.re (f₀ y) = normTangentPos x y := by
      change RCLike.re ((StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E) u₀) y) = normTangentPos x y
      rw [StrongDual.extendRCLikeₗᵢ_apply]
      simpa using hu₀y
    exact hf₀_val ▸ hf₀_half

/-- **Extreme-point representation of the left directional norm derivative**: for `x ≠ 0`,
`normTangentNeg x y` is the greatest lower bound of `RCLike.re (f y)` over
`(unitDualitySet 𝕜 x).extremePoints ℝ`. -/
theorem isGLB_re_apply_extremePoints_unitDualitySet {x : E} (hx : x ≠ 0) (y : E) :
    IsGLB ((fun f : StrongDual 𝕜 E ↦ RCLike.re (f y)) ''
      (unitDualitySet 𝕜 x).extremePoints ℝ) (normTangentNeg x y) := by
  have hlub := isLUB_re_apply_extremePoints_unitDualitySet (𝕜 := 𝕜) hx (-y)
  rw [normTangentNeg_eq_neg_normTangentPos_neg]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    have hle : RCLike.re (f (-y)) ≤ normTangentPos x (-y) := hlub.1 ⟨f, hf, rfl⟩
    rw [map_neg, map_neg] at hle
    linarith
  · intro c hc
    have hle : normTangentPos x (-y) ≤ -c := hlub.2 <| by
      rintro _ ⟨f, hf, rfl⟩
      have hge : c ≤ RCLike.re (f y) := hc ⟨f, hf, rfl⟩
      dsimp only
      rw [map_neg, map_neg]
      linarith
    linarith

end RCLikeGateaux

section RealGateaux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real specialization of `isLUB_re_apply_extremePoints_unitDualitySet`: `normTangentPos x y` is
the least upper bound of `f y` over `(unitDualitySet ℝ x).extremePoints ℝ`. -/
theorem isLUB_apply_extremePoints_unitDualitySet {x : E} (hx : x ≠ 0) (y : E) :
    IsLUB ((fun f : StrongDual ℝ E ↦ f y) '' (unitDualitySet ℝ x).extremePoints ℝ)
      (normTangentPos x y) := by
  simpa using isLUB_re_apply_extremePoints_unitDualitySet (𝕜 := ℝ) hx y

/-- Real specialization of `isGLB_re_apply_extremePoints_unitDualitySet`: `normTangentNeg x y` is
the greatest lower bound of `f y` over `(unitDualitySet ℝ x).extremePoints ℝ`. -/
theorem isGLB_apply_extremePoints_unitDualitySet {x : E} (hx : x ≠ 0) (y : E) :
    IsGLB ((fun f : StrongDual ℝ E ↦ f y) '' (unitDualitySet ℝ x).extremePoints ℝ)
      (normTangentNeg x y) := by
  simpa using isGLB_re_apply_extremePoints_unitDualitySet (𝕜 := ℝ) hx y

end RealGateaux

end ExtremeGateaux

end NormedSpace

namespace StrongDual

/-! ### Dual hyperplane distance and smooth-dual orthogonality -/

section DualHyperplaneDistance

variable {𝕜 E : Type*} [RCLike 𝕜]

private lemma mem_span_singleton_of_ker_le
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {g φ : StrongDual 𝕜 E}
    (hker : LinearMap.ker g.toLinearMap ≤ LinearMap.ker φ.toLinearMap) :
    φ ∈ Submodule.span 𝕜 ({g} : Set (StrongDual 𝕜 E)) := by
  by_cases hg : g = 0
  · rw [hg] at hker
    have hφ : φ = 0 := by
      ext x
      exact hker (by simp)
    rw [hφ]
    exact Submodule.zero_mem _
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, g x₀ ≠ 0 := by
      by_contra! h
      exact hg (ContinuousLinearMap.ext h)
    rw [Submodule.mem_span_singleton]
    refine ⟨φ x₀ / g x₀, ?_⟩
    ext x
    have hy : x - (g x / g x₀) • x₀ ∈ LinearMap.ker g.toLinearMap := by
      change g (x - (g x / g x₀) • x₀) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx₀, sub_self]
    have hφy : φ (x - (g x / g x₀) • x₀) = 0 := hker hy
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hφy
    rw [smul_apply, smul_eq_mul, hφy]
    ring

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Dual hyperplane distance formula**: the distance in `StrongDual 𝕜 E` from `f` to the line
`Submodule.span 𝕜 {g}` equals the operator norm of the restriction of `f` to `ker g`. -/
theorem infDist_span_eq_opNorm_ker (f g : StrongDual 𝕜 E) :
    Metric.infDist f (Submodule.span 𝕜 ({g} : Set (StrongDual 𝕜 E)) : Set (StrongDual 𝕜 E)) =
      ‖f.comp (LinearMap.ker g.toLinearMap).subtypeL‖ := by
  let K : Submodule 𝕜 E := LinearMap.ker g.toLinearMap
  let M : Set (StrongDual 𝕜 E) := (Submodule.span 𝕜 ({g} : Set (StrongDual 𝕜 E)) : Set _)
  refine le_antisymm ?_ ((Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun h hh ↦ ?_)
  · obtain ⟨f₁, hf₁_ext, hf₁_norm⟩ := exists_extension_norm_eq K (f.comp K.subtypeL)
    have hker : K ≤ LinearMap.ker (f - f₁).toLinearMap := by
      intro y hy
      change (f - f₁) y = 0
      rw [sub_apply, hf₁_ext ⟨y, hy⟩]
      simp
    have hmem : f - f₁ ∈ M := mem_span_singleton_of_ker_le hker
    calc Metric.infDist f M ≤ dist f (f - f₁) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖f₁‖ := by rw [dist_eq_norm, sub_sub_cancel]
      _ = ‖f.comp K.subtypeL‖ := hf₁_norm
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
    have hres : (f - c • g).comp K.subtypeL = f.comp K.subtypeL := by
      ext y
      have hy : g y = 0 := y.property
      simp [hy]
    rw [← hres, dist_eq_norm]
    calc ‖(f - c • g).comp K.subtypeL‖ ≤ ‖f - c • g‖ * ‖K.subtypeL‖ :=
          (f - c • g).opNorm_comp_le _
      _ ≤ ‖f - c • g‖ * 1 := mul_le_mul_of_nonneg_left K.norm_subtypeL_le (norm_nonneg _)
      _ = ‖f - c • g‖ := mul_one _

end Seminormed

section Normed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Unit-sphere kernel supremum formula**: the distance from `f` to `Submodule.span 𝕜 {g}`
equals the supremum of `‖f x‖` over unit vectors `x ∈ ker g`. -/
theorem infDist_span_eq_sSup_ker (f g : StrongDual 𝕜 E) :
    Metric.infDist f (Submodule.span 𝕜 ({g} : Set (StrongDual 𝕜 E)) : Set (StrongDual 𝕜 E)) =
      sSup ((fun x : E ↦ ‖f x‖) '' {x ∈ Metric.sphere (0 : E) 1 | g x = 0}) := by
  rw [infDist_span_eq_opNorm_ker]
  let K : Submodule 𝕜 E := LinearMap.ker g.toLinearMap
  let S : Set ℝ := (fun x : E ↦ ‖f x‖) '' {x ∈ Metric.sphere (0 : E) 1 | g x = 0}
  refine le_antisymm ?_ (Real.sSup_le (fun _ ⟨x, hx, hx_eq⟩ ↦ ?_) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sSup_nonneg ?_) fun y ↦ ?_
    · rintro _ ⟨x, _, rfl⟩
      exact norm_nonneg _
    · rcases eq_or_ne (y : E) 0 with hy0 | hy0
      · have hyK : y = 0 := Subtype.ext hy0
        simp [hyK]
      · have hy_pos : 0 < ‖(y : E)‖ := norm_pos_iff.mpr hy0
        let x : E := ((‖(y : E)‖ : 𝕜)⁻¹) • (y : E)
        have hx_sph : x ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
            inv_mul_cancel₀ hy_pos.ne']
        have hxg : g x = 0 := by
          have hyK : g (y : E) = 0 := y.property
          simp [x, hyK]
        have hxS : ‖f x‖ ∈ S := ⟨x, ⟨hx_sph, hxg⟩, rfl⟩
        have hbdd : BddAbove S := by
          refine ⟨‖f.comp K.subtypeL‖, ?_⟩
          rintro _ ⟨z, ⟨hz_sph, hzg⟩, rfl⟩
          have hz_norm : ‖(⟨z, hzg⟩ : K)‖ = 1 := mem_sphere_zero_iff_norm.mp hz_sph
          calc ‖f z‖ = ‖(f.comp K.subtypeL) ⟨z, hzg⟩‖ := rfl
            _ ≤ ‖f.comp K.subtypeL‖ * ‖(⟨z, hzg⟩ : K)‖ := (f.comp K.subtypeL).le_opNorm _
            _ = ‖f.comp K.subtypeL‖ := by rw [hz_norm, mul_one]
        have hle := le_csSup hbdd hxS
        have hfx : ‖f x‖ = ‖f y‖ / ‖(y : E)‖ := by
          simp [x, norm_inv, div_eq_inv_mul]
        rw [hfx, div_le_iff₀ hy_pos] at hle
        exact hle
  · rw [← hx_eq]
    have hx_norm : ‖(⟨x, hx.2⟩ : K)‖ = 1 := mem_sphere_zero_iff_norm.mp hx.1
    calc ‖f x‖ = ‖(f.comp K.subtypeL) ⟨x, hx.2⟩‖ := rfl
      _ ≤ ‖f.comp K.subtypeL‖ * ‖(⟨x, hx.2⟩ : K)‖ := (f.comp K.subtypeL).le_opNorm _
      _ = ‖f.comp K.subtypeL‖ := by rw [hx_norm, mul_one]

/-- **Reflexive attainment of dual hyperplane distance**: when `E` is reflexive and `ker g`
contains a unit vector, there exists `x ∈ Metric.sphere (0 : E) 1` with `g x = 0` and
`‖f x‖ = Metric.infDist f (Submodule.span 𝕜 {g})`. -/
theorem exists_norm_eq_infDist_span_ker
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (f g : StrongDual 𝕜 E) (hne : ∃ x ∈ Metric.sphere (0 : E) 1, g x = 0) :
    ∃ x ∈ Metric.sphere (0 : E) 1,
      g x = 0 ∧ ‖f x‖ = Metric.infDist f (Submodule.span 𝕜 ({g} : Set (StrongDual 𝕜 E))) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  let K : Submodule 𝕜 E := LinearMap.ker g.toLinearMap
  let C : Set E := (K : Set E) ∩ Metric.closedBall (0 : E) 1
  have hC_closed : IsClosed C := g.isClosed_ker.inter Metric.isClosed_closedBall
  have hC_conv : Convex ℝ C := by
    have hK_conv : Convex ℝ (K : Set E) := by
      simpa only [Submodule.coe_restrictScalars] using (K.restrictScalars ℝ).convex
    exact hK_conv.inter (convex_closedBall 0 1)
  have hC_comp : IsCompact (toWeakSpace 𝕜 E '' C) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE hC_closed hC_conv
      (Bornology.IsBounded.subset Metric.isBounded_closedBall Set.inter_subset_right)
  have hC_ne : (toWeakSpace 𝕜 E '' C).Nonempty :=
    ⟨toWeakSpace 𝕜 E 0, 0, ⟨K.zero_mem, by simp⟩, rfl⟩
  let φ : WeakSpace 𝕜 E → ℝ := fun w ↦ ‖f ((toWeakSpace 𝕜 E).symm w)‖
  have hφ_cont : Continuous φ :=
    continuous_norm.comp (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) f)
  obtain ⟨w₀, ⟨x₀, ⟨hx₀K, hx₀_ball⟩, rfl⟩, hmax⟩ :=
    hC_comp.exists_isMaxOn hC_ne hφ_cont.continuousOn
  have hfx₀_le : ‖f x₀‖ ≤ Metric.infDist f (Submodule.span 𝕜 ({g} : Set (StrongDual 𝕜 E))) := by
    rw [infDist_span_eq_opNorm_ker]
    have hx₀_norm : ‖(⟨x₀, hx₀K⟩ : K)‖ ≤ 1 := mem_closedBall_zero_iff.mp hx₀_ball
    calc ‖f x₀‖ = ‖(f.comp K.subtypeL) ⟨x₀, hx₀K⟩‖ := rfl
      _ ≤ ‖f.comp K.subtypeL‖ * ‖(⟨x₀, hx₀K⟩ : K)‖ := (f.comp K.subtypeL).le_opNorm _
      _ ≤ ‖f.comp K.subtypeL‖ * 1 := mul_le_mul_of_nonneg_left hx₀_norm (norm_nonneg _)
      _ = ‖f.comp K.subtypeL‖ := mul_one _
  have hinf_le : Metric.infDist f (Submodule.span 𝕜 ({g} : Set (StrongDual 𝕜 E))) ≤ ‖f x₀‖ := by
    rw [infDist_span_eq_sSup_ker]
    refine Real.sSup_le ?_ (norm_nonneg _)
    rintro _ ⟨x, ⟨hx_sph, hxg⟩, rfl⟩
    have hxC : x ∈ C := ⟨hxg, Metric.sphere_subset_closedBall hx_sph⟩
    exact hmax ⟨x, hxC, rfl⟩
  have hfx₀_eq : ‖f x₀‖ = Metric.infDist f (Submodule.span 𝕜 ({g} : Set (StrongDual 𝕜 E))) :=
    le_antisymm hfx₀_le hinf_le
  rcases eq_or_lt_of_le (norm_nonneg (f x₀)) with h0 | hpos
  · obtain ⟨x, hx_sph, hxg⟩ := hne
    refine ⟨x, hx_sph, hxg, le_antisymm ?_ ?_⟩
    · rw [← hfx₀_eq]
      exact hmax ⟨x, ⟨hxg, Metric.sphere_subset_closedBall hx_sph⟩, rfl⟩
    · rw [← hfx₀_eq, ← h0]
      exact norm_nonneg _
  · have hx₀_ne : x₀ ≠ 0 := by
      rintro rfl
      simp at hpos
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    have hx₀_le1 : ‖x₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hx₀_ball
    let x : E := ((‖x₀‖ : 𝕜)⁻¹) • x₀
    have hx_sph : x ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
        inv_mul_cancel₀ hx₀_pos.ne']
    have hxg : g x = 0 := by
      have hx₀g : g x₀ = 0 := hx₀K
      simp [x, hx₀g]
    have hfx_le : ‖f x‖ ≤ Metric.infDist f (Submodule.span 𝕜 ({g} : Set (StrongDual 𝕜 E))) := by
      rw [infDist_span_eq_sSup_ker]
      refine le_csSup ?_ ⟨x, ⟨hx_sph, hxg⟩, rfl⟩
      refine ⟨‖f.comp K.subtypeL‖, ?_⟩
      rintro _ ⟨z, ⟨hz_sph, hzg⟩, rfl⟩
      have hz_norm : ‖(⟨z, hzg⟩ : K)‖ = 1 := mem_sphere_zero_iff_norm.mp hz_sph
      calc ‖f z‖ = ‖(f.comp K.subtypeL) ⟨z, hzg⟩‖ := rfl
        _ ≤ ‖f.comp K.subtypeL‖ * ‖(⟨z, hzg⟩ : K)‖ := (f.comp K.subtypeL).le_opNorm _
        _ = ‖f.comp K.subtypeL‖ := by rw [hz_norm, mul_one]
    have hfx_ge : Metric.infDist f (Submodule.span 𝕜 ({g} : Set (StrongDual 𝕜 E))) ≤ ‖f x‖ := by
      rw [← hfx₀_eq]
      have hfx : ‖f x‖ = ‖f x₀‖ / ‖x₀‖ := by
        simp [x, norm_inv, div_eq_inv_mul]
      rw [hfx, le_div_iff₀ hx₀_pos]
      exact mul_le_of_le_one_right (norm_nonneg _) hx₀_le1
    exact ⟨x, hx_sph, hxg, le_antisymm hfx_le hfx_ge⟩

/-- **Smooth-dual Birkhoff--James orthogonality criterion**: in a reflexive normed space `E`, if
`f ≠ 0` is a smooth point of `StrongDual 𝕜 E` and `IsBirkhoffOrthogonal 𝕜 f g`, then there is a
unit vector `x ∈ Metric.sphere (0 : E) 1` attaining `‖f x‖ = ‖f‖` with `f x * g x = 0` (indeed
`g x = 0`). -/
theorem exists_norm_eq_and_mul_eq_zero_of_isBirkhoffOrthogonal
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    {f g : StrongDual 𝕜 E} (hf : f ≠ 0) (hsmooth : NormedSpace.IsSmoothAt 𝕜 f)
    (hb : NormedSpace.IsBirkhoffOrthogonal 𝕜 f g) :
    ∃ x ∈ Metric.sphere (0 : E) 1, ‖f x‖ = ‖f‖ ∧ f x * g x = 0 := by
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  obtain ⟨Φ₀, hΦ₀_mem⟩ := TauCeti.dualitySet_nonempty 𝕜 f
  obtain ⟨y₀, hy₀⟩ := hE Φ₀
  have hy₀_norm : ‖y₀‖ = ‖f‖ := by
    have h1 := (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)).norm_map y₀
    change ‖NormedSpace.inclusionInDoubleDual 𝕜 E y₀‖ = ‖y₀‖ at h1
    rw [hy₀, (TauCeti.mem_dualitySet_iff.mp hΦ₀_mem).2] at h1
    exact h1.symm
  have hy₀_pos : 0 < ‖y₀‖ := hy₀_norm ▸ hf_pos
  let x : E := ((‖y₀‖ : 𝕜)⁻¹) • y₀
  have hx_sph : x ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ hy₀_pos.ne']
  have hfx_eq : f x = (‖f‖ : 𝕜) := by
    have hΦ₀f : Φ₀ f = (‖f‖ : 𝕜) ^ 2 := (TauCeti.mem_dualitySet_iff.mp hΦ₀_mem).1
    have hfy₀ : f y₀ = (‖f‖ : 𝕜) ^ 2 := by
      simpa [NormedSpace.inclusionInDoubleDual] using (DFunLike.congr_fun hy₀ f).trans hΦ₀f
    have hfn_ne : (‖f‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hf_pos.ne'
    simp [x, hy₀_norm, hfy₀, sq, inv_mul_cancel_left₀ hfn_ne]
  have hfx_norm : ‖f x‖ = ‖f‖ := by
    rw [hfx_eq, RCLike.norm_ofReal, abs_norm]
  obtain ⟨Ψ, hΨ_mem, hΨg⟩ := NormedSpace.isBirkhoffOrthogonal_iff_exists_dualitySet.mp hb
  have hΦ₀Ψ : Φ₀ = Ψ := (NormedSpace.isSmoothAt_def.mp hsmooth).2 hΦ₀_mem hΨ_mem
  have hΦ₀g : Φ₀ g = 0 := by rw [hΦ₀Ψ, hΨg]
  have hgy₀ : g y₀ = 0 := by
    simpa [NormedSpace.inclusionInDoubleDual] using (DFunLike.congr_fun hy₀ g).trans hΦ₀g
  have hgx : g x = 0 := by simp [x, hgy₀]
  exact ⟨x, hx_sph, hfx_norm, by simp [hgx]⟩

end Normed

end DualHyperplaneDistance

end StrongDual

namespace Submodule

/-! ### Singer's finite-dimensional extreme-point best-approximation theorem -/

section SingerFiniteDimensional

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Sufficient extreme-point criterion for best approximation**: if `y ∈ W` and there exist
`f : Fin h → StrongDual 𝕜 E` in `(Metric.closedBall 0 1).extremePoints ℝ` and nonnegative weights
`t : Fin h → ℝ` summing to `1` such that `∑ i, (t i : 𝕜) • f i` annihilates `W` and
`f i (x - y) = (‖x - y‖ : 𝕜)` for each `i`, then `y ∈ NormedSpace.metricProjSet (W : Set E) x`. -/
theorem mem_metricProjSet_of_exists_extremePoints (W : Submodule 𝕜 E) {x y : E} (hy : y ∈ W)
    {h : ℕ} {f : Fin h → StrongDual 𝕜 E} {t : Fin h → ℝ}
    (hf : ∀ i, f i ∈ (Metric.closedBall (0 : StrongDual 𝕜 E) 1).extremePoints ℝ)
    (ht_nonneg : ∀ i, 0 ≤ t i) (ht_sum : ∑ i, t i = 1)
    (hfW : ∀ w ∈ W, ∑ i, (t i : 𝕜) * f i w = 0) (hfx : ∀ i, f i (x - y) = (‖x - y‖ : 𝕜)) :
    y ∈ NormedSpace.metricProjSet (W : Set E) x := by
  refine (W.mem_metricProjSet_iff_exists_norm_le_one x hy).mpr ⟨∑ i, (t i : 𝕜) • f i, ?_, ?_, ?_⟩
  · calc ‖∑ i : Fin h, (t i : 𝕜) • f i‖
        ≤ ∑ i : Fin h, ‖(t i : 𝕜) • f i‖ := norm_sum_le _ _
      _ = ∑ i : Fin h, t i * ‖f i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (ht_nonneg i)]
      _ ≤ ∑ i : Fin h, t i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hfi : ‖f i‖ ≤ 1 := mem_closedBall_zero_iff.mp (extremePoints_subset (hf i))
          exact mul_le_mul_of_nonneg_left hfi (ht_nonneg i)
      _ = 1 := by simp [ht_sum]
  · intro w hw
    simpa only [sum_apply, smul_apply, smul_eq_mul] using hfW w hw
  · simp only [sum_apply, smul_apply, smul_eq_mul, hfx, ← Finset.sum_mul]
    have ht_sum_k : (∑ i : Fin h, (t i : 𝕜)) = 1 := by exact_mod_cast ht_sum
    rw [ht_sum_k, one_mul]

/-- **Singer's finite-dimensional extreme-point theorem**: if `W : Submodule 𝕜 E` is
finite-dimensional over `𝕜`, `x ∉ W`, and `y ∈ NormedSpace.metricProjSet (W : Set E) x`, then
there exist `1 ≤ h ≤ Module.finrank ℝ 𝕜 * Module.finrank 𝕜 W + 1` extreme points `f i` of the
closed dual unit ball and strictly positive weights `t i` summing to `1` such that
`∑ i, (t i : 𝕜) • f i` annihilates `W` and `f i (x - y) = (‖x - y‖ : 𝕜)` for every `i`. -/
theorem exists_extremePoints_of_mem_metricProjSet_finrank (W : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 W] {x y : E} (hx : x ∉ W)
    (hy : y ∈ NormedSpace.metricProjSet (W : Set E) x) :
    ∃ (h : ℕ) (f : Fin h → StrongDual 𝕜 E) (t : Fin h → ℝ),
      1 ≤ h ∧ h ≤ Module.finrank ℝ 𝕜 * Module.finrank 𝕜 W + 1 ∧
        (∀ i, f i ∈ (Metric.closedBall (0 : StrongDual 𝕜 E) 1).extremePoints ℝ) ∧
        (∀ i, 0 < t i) ∧ (∑ i, t i = 1) ∧
        (∀ w ∈ W, ∑ i, (t i : 𝕜) * f i w = 0) ∧
        (∀ i, f i (x - y) = (‖x - y‖ : 𝕜)) := by
  classical
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  have hyW : y ∈ W := (NormedSpace.mem_metricProjSet_iff.mp hy).1
  have hxy : x - y ≠ 0 := fun h0 ↦ hx (sub_eq_zero.mp h0 ▸ hyW)
  obtain ⟨g₀, hg₀n, hg₀W, hg₀x⟩ := (W.mem_metricProjSet_iff_exists_norm_le_one x hyW).mp hy
  have hg₀ : g₀ ∈ NormedSpace.unitDualitySet 𝕜 (x - y) :=
    (NormedSpace.mem_unitDualitySet_iff_norm_le hxy).mpr ⟨hg₀n, hg₀x⟩
  let S : Set (StrongDual 𝕜 E) := NormedSpace.unitDualitySet 𝕜 (x - y)
  let S_w : Set (WeakDual 𝕜 E) := StrongDual.toWeakDual '' S
  have hS_w_comp : IsCompact S_w := NormedSpace.isCompact_toWeakDual_unitDualitySet hxy
  have hS_w_conv : Convex ℝ S_w :=
    NormedSpace.convex_toWeakDual_image (NormedSpace.convex_unitDualitySet hxy)
  have hfin_W : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ 𝕜 W
  let d : ℕ := Module.finrank ℝ W
  let b : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
  let Φ_lin : StrongDual ℝ W ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun u i ↦ u (b i)
      invFun := fun v ↦ (b.constr ℝ v : W →ₗ[ℝ] ℝ).toContinuousLinearMap
      left_inv := fun u ↦ by
        ext w
        have hlhs : ((b.constr ℝ fun i ↦ u (b i)) : W →ₗ[ℝ] ℝ).toContinuousLinearMap w =
            ∑ i, (b.repr w) i * u (b i) := by
          conv_lhs => rw [← b.sum_repr w]
          simp
        have hrhs : u w = ∑ i, (b.repr w) i * u (b i) := by
          conv_lhs => rw [← b.sum_repr w]
          simp only [map_sum, map_smul, smul_eq_mul]
        exact hlhs.trans hrhs.symm
      right_inv := fun v ↦ by
        ext i
        simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Φ : StrongDual ℝ W ≃L[ℝ] (Fin d → ℝ) := Φ_lin.toContinuousLinearEquiv
  let Rfun : WeakDual 𝕜 E → StrongDual ℝ W := fun ψ ↦
    { toLinearMap :=
        (RCLike.reLm.comp ((ψ.toStrongDual : StrongDual 𝕜 E).toLinearMap.restrictScalars ℝ)).comp
          (W.restrictScalars ℝ).subtype
      cont := by
        change Continuous fun w : W ↦ RCLike.re (ψ (w : E))
        exact RCLike.continuous_re.comp ((WeakDual.toStrongDual ψ).continuous.comp
          continuous_subtypeVal) }
  have hR_cont : Continuous Rfun := by
    rw [← Φ.toHomeomorph.comp_continuous_iff]
    refine continuous_pi fun i ↦ ?_
    exact RCLike.continuous_re.comp (WeakDual.continuous_eval continuous_id (b i : E))
  let R_lin : WeakDual 𝕜 E →ₗ[ℝ] StrongDual ℝ W :=
    { toFun := Rfun
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext w
        change RCLike.re ((ψ₁ + ψ₂) (w : E)) = RCLike.re (ψ₁ (w : E)) + RCLike.re (ψ₂ (w : E))
        rw [NormedSpace.weakDual_add_apply, map_add]
      map_smul' := fun a ψ ↦ by
        ext w
        change RCLike.re ((a • ψ) (w : E)) = a * RCLike.re (ψ (w : E))
        simp [RCLike.smul_re] }
  let RCLM : WeakDual 𝕜 E →L[ℝ] StrongDual ℝ W := ⟨R_lin, hR_cont⟩
  let R : WeakDual 𝕜 E →ᴬ[ℝ] StrongDual ℝ W := RCLM.toContinuousAffineMap
  let K_W : Set (StrongDual ℝ W) := R '' S_w
  have hKW_comp : IsCompact K_W := hS_w_comp.image R.continuous
  have hKW_conv : Convex ℝ K_W := hS_w_conv.linear_image R_lin
  have h0_KW : (0 : StrongDual ℝ W) ∈ K_W := by
    refine ⟨StrongDual.toWeakDual g₀, ⟨g₀, hg₀, rfl⟩, ?_⟩
    ext w
    change RCLike.re (g₀ (w : E)) = 0
    rw [hg₀W w.val w.property, map_zero]
  obtain ⟨T_W, hTW_sub, hTW_card, h0_conv⟩ :=
    hKW_comp.exists_finset_subset_extremePoints_mem_convexHull hKW_conv h0_KW
  obtain ⟨ι, hι_fin, z, w, hz_sub, hz_aff, hw_pos, hw_sum1, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_conv
  let h : ℕ := Fintype.card ι
  have hh_pos : 1 ≤ h := by
    rw [Nat.succ_le_iff, Fintype.card_pos_iff]
    by_contra! hne
    have : IsEmpty ι := hne
    simp at hw_sum1
  have hdim_dual :
      Module.finrank ℝ (StrongDual ℝ W) = Module.finrank ℝ 𝕜 * Module.finrank 𝕜 W := by
    let eDual : StrongDual ℝ W ≃ₗ[ℝ] Module.Dual ℝ W :=
      LinearMap.toContinuousLinearMap.symm
    rw [eDual.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_mul_finrank ℝ 𝕜 W]
  have hcard_le : h ≤ Module.finrank ℝ 𝕜 * Module.finrank 𝕜 W + 1 := by
    have hle_T : h ≤ T_W.card := by
      have h_inj : Function.Injective z := hz_aff.injective
      change Fintype.card ι ≤ T_W.card
      rw [← Finset.card_univ]
      exact Finset.card_le_card_of_injOn z (fun i _ ↦ hz_sub (Set.mem_range_self i)) h_inj.injOn
    exact hle_T.trans (hTW_card.trans (by rw [hdim_dual]))
  let σ : Fin h ≃ ι := (Fintype.equivFin ι).symm
  have hsurj := surjOn_extremePoints_image R hS_w_comp
  have hlift : ∀ i : Fin h, ∃ ψ ∈ S_w.extremePoints ℝ, R ψ = z (σ i) := fun i ↦
    hsurj (hTW_sub (hz_sub (Set.mem_range_self (σ i))))
  choose ψ hψ_ext hψ_eq using hlift
  have he_ext : ∀ i, WeakDual.toStrongDual (ψ i) ∈ S.extremePoints ℝ := fun i ↦ by
    have hmem : ψ i ∈ StrongDual.toWeakDual '' (S.extremePoints ℝ) := by
      rw [NormedSpace.extremePoints_toWeakDual_image S]
      exact hψ_ext i
    obtain ⟨f₀, hf₀, hf₀_eq⟩ := hmem
    simpa [← hf₀_eq] using hf₀
  let f : Fin h → StrongDual 𝕜 E := fun i ↦ WeakDual.toStrongDual (ψ i)
  let t : Fin h → ℝ := fun i ↦ w (σ i)
  refine ⟨h, f, t, hh_pos, hcard_le, ?_, fun i ↦ hw_pos (σ i), ?_, ?_, ?_⟩
  · exact fun i ↦ NormedSpace.extremePoints_unitDualitySet_subset hxy (he_ext i)
  · simpa [t] using Equiv.sum_comp σ w |>.trans hw_sum1
  · intro u hu
    have hre_zero (v : E) (hv : v ∈ W) : ∑ i : Fin h, t i * RCLike.re (f i v) = 0 := by
      have hsum_R : ∑ i : Fin h, t i • R (ψ i) = 0 := by
        have hsum_z : ∑ i : Fin h, t i • z (σ i) = 0 :=
          (Equiv.sum_comp σ (fun j ↦ w j • z j)).trans hw_eq
        simpa [hψ_eq] using hsum_z
      have happ := congrArg (fun φ : StrongDual ℝ W ↦ φ ⟨v, hv⟩) hsum_R
      have happ' : ∑ i : Fin h, t i * (R (ψ i)) ⟨v, hv⟩ = 0 := by
        simpa [sum_apply, smul_apply, smul_eq_mul] using happ
      have hterm : ∀ i : Fin h, (R (ψ i)) ⟨v, hv⟩ = RCLike.re (f i v) := fun _ ↦ rfl
      simpa only [hterm] using happ'
    have hre_sum : RCLike.re (∑ i : Fin h, (t i : 𝕜) * f i u) = 0 := by
      simpa [RCLike.real_smul_eq_coe_mul] using hre_zero u hu
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
    · rw [← RCLike.re_add_im (∑ i : Fin h, (t i : 𝕜) * f i u), hI, hre_sum]
      simp
    · have him_sum : RCLike.im (∑ i : Fin h, (t i : 𝕜) * f i u) = 0 := by
        have hI_re : RCLike.re (RCLike.I : 𝕜) = 0 := RCLike.I_re
        have him_neg : ∀ z : 𝕜, RCLike.im z = -RCLike.re ((RCLike.I : 𝕜) * z) := fun z ↦ by
          rw [RCLike.mul_re, hI_re, hI]
          ring
        rw [him_neg]
        have hIu : (RCLike.I : 𝕜) • u ∈ W := W.smul_mem _ hu
        have hmul_sum :
            (RCLike.I : 𝕜) * ∑ i : Fin h, (t i : 𝕜) * f i u =
              ∑ i : Fin h, (t i : 𝕜) * f i ((RCLike.I : 𝕜) • u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul]
          ring
        rw [hmul_sum]
        have hre_I : RCLike.re (∑ i : Fin h, (t i : 𝕜) * f i ((RCLike.I : 𝕜) • u)) = 0 := by
          simpa [RCLike.real_smul_eq_coe_mul] using hre_zero ((RCLike.I : 𝕜) • u) hIu
        rw [hre_I, neg_zero]
      exact RCLike.ext (by simpa using hre_sum) (by simpa using him_sum)
  · intro i
    exact ((NormedSpace.mem_unitDualitySet_iff).mp (extremePoints_subset (he_ext i))).2

/-- **Singer's finite-dimensional extreme-point best-approximation theorem** (`↔` form over `𝕜` =
`ℝ` or `ℂ`): for a finite-dimensional subspace `W : Submodule 𝕜 E` with `x ∉ W` and `y ∈ W`,
`y` is a best approximation to `x` in `W` iff `y` admits a convex combination of at most
`Module.finrank ℝ 𝕜 * Module.finrank 𝕜 W + 1` extreme points of the closed dual unit ball
annihilating `W` and attaining `‖x - y‖` on `x - y`. -/
theorem mem_metricProjSet_iff_exists_extremePoints_finrank (W : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 W] {x y : E} (hx : x ∉ W) (hy : y ∈ W) :
    y ∈ NormedSpace.metricProjSet (W : Set E) x ↔
      ∃ (h : ℕ) (f : Fin h → StrongDual 𝕜 E) (t : Fin h → ℝ),
        1 ≤ h ∧ h ≤ Module.finrank ℝ 𝕜 * Module.finrank 𝕜 W + 1 ∧
          (∀ i, f i ∈ (Metric.closedBall (0 : StrongDual 𝕜 E) 1).extremePoints ℝ) ∧
          (∀ i, 0 < t i) ∧ (∑ i, t i = 1) ∧
          (∀ w ∈ W, ∑ i, (t i : 𝕜) * f i w = 0) ∧
          (∀ i, f i (x - y) = (‖x - y‖ : 𝕜)) := by
  refine ⟨exists_extremePoints_of_mem_metricProjSet_finrank W hx, ?_⟩
  rintro ⟨h, f, t, _, _, hf, ht_pos, ht_sum, hfW, hfx⟩
  exact mem_metricProjSet_of_exists_extremePoints W hy hf (fun i ↦ (ht_pos i).le) ht_sum hfW hfx

end SingerFiniteDimensional

section SingerRealComplex

/-- **Singer's finite-dimensional extreme-point best-approximation theorem (real case)**: over
`ℝ`, at most `Module.finrank ℝ W + 1` extreme points of the closed dual unit ball are needed. -/
theorem mem_metricProjSet_iff_exists_extremePoints_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (W : Submodule ℝ E) [FiniteDimensional ℝ W] {x y : E} (hx : x ∉ W)
    (hy : y ∈ W) :
    y ∈ NormedSpace.metricProjSet (W : Set E) x ↔
      ∃ (h : ℕ) (f : Fin h → StrongDual ℝ E) (t : Fin h → ℝ),
        1 ≤ h ∧ h ≤ Module.finrank ℝ W + 1 ∧
          (∀ i, f i ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ) ∧
          (∀ i, 0 < t i) ∧ (∑ i, t i = 1) ∧
          (∀ w ∈ W, ∑ i, t i * f i w = 0) ∧
          (∀ i, f i (x - y) = ‖x - y‖) := by
  simpa using mem_metricProjSet_iff_exists_extremePoints_finrank W hx hy

/-- **Singer's finite-dimensional extreme-point best-approximation theorem (complex case)**: over
`ℂ`, at most `2 * Module.finrank ℂ W + 1` extreme points of the closed dual unit ball are
needed. -/
theorem mem_metricProjSet_iff_exists_extremePoints_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (W : Submodule ℂ E) [FiniteDimensional ℂ W] {x y : E} (hx : x ∉ W)
    (hy : y ∈ W) :
    y ∈ NormedSpace.metricProjSet (W : Set E) x ↔
      ∃ (h : ℕ) (f : Fin h → StrongDual ℂ E) (t : Fin h → ℝ),
        1 ≤ h ∧ h ≤ 2 * Module.finrank ℂ W + 1 ∧
          (∀ i, f i ∈ (Metric.closedBall (0 : StrongDual ℂ E) 1).extremePoints ℝ) ∧
          (∀ i, 0 < t i) ∧ (∑ i, t i = 1) ∧
          (∀ w ∈ W, ∑ i, (t i : ℂ) * f i w = 0) ∧
          (∀ i, f i (x - y) = (‖x - y‖ : ℂ)) := by
  simpa [Complex.finrank_real_complex] using
    mem_metricProjSet_iff_exists_extremePoints_finrank W hx hy

end SingerRealComplex

end Submodule

namespace NormedSpace

/-! ### Concrete nontrivial witnesses and sharpness -/

section Witnesses

/-- The 2-dimensional zero-sum plane `{w : Fin 3 → ℝ | w 0 + w 1 + w 2 = 0}` inside
`ℓ^∞_3(ℝ) = Fin 3 → ℝ`. -/
def zeroSumPlaneSubmodule : Submodule ℝ (Fin 3 → ℝ) :=
  LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)

/-- Defining formula for `NormedSpace.zeroSumPlaneSubmodule`. -/
theorem zeroSumPlaneSubmodule_def :
    zeroSumPlaneSubmodule =
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) := by
  rfl

/-- Membership in `NormedSpace.zeroSumPlaneSubmodule` is vanishing of the coordinate sum. -/
@[simp, grind =]
theorem mem_zeroSumPlaneSubmodule_iff {w : Fin 3 → ℝ} :
    w ∈ zeroSumPlaneSubmodule ↔ w 0 + w 1 + w 2 = 0 := by
  simp [zeroSumPlaneSubmodule_def]

/-- `NormedSpace.zeroSumPlaneSubmodule` has real dimension `2`. -/
theorem finrank_zeroSumPlaneSubmodule :
    Module.finrank ℝ zeroSumPlaneSubmodule = 2 := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hsurj : Function.Surjective L := fun r ↦ by
    refine ⟨![r, 0, 0], ?_⟩
    simp [L]
  have hrng : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  rw [hrng, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hsum
  change 1 + Module.finrank ℝ zeroSumPlaneSubmodule = 3 at hsum
  omega

/-- Each coordinate projection `ContinuousLinearMap.proj i : StrongDual ℝ (Fin n → ℝ)` is an
extreme point of the closed dual unit ball `Metric.closedBall 0 1`. -/
theorem proj_mem_extremePoints_closedBall (n : ℕ) (i : Fin n) :
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i ∈
      (Metric.closedBall (0 : StrongDual ℝ (Fin n → ℝ)) 1).extremePoints ℝ := by
  let e : StrongDual ℝ (Fin n → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have he_norm : ‖e‖ ≤ 1 := by
    refine e.opNorm_le_bound zero_le_one fun v ↦ ?_
    simpa [e] using norm_le_pi_norm v i
  refine ⟨mem_closedBall_zero_iff.mpr he_norm, fun f₁ hf₁ f₂ hf₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hf₁n : ‖f₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hf₁
  have hf₂n : ‖f₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hf₂
  let ui : Fin n → ℝ := Pi.single i 1
  have hui_norm : ‖ui‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
    by_cases hk : k = i <;> simp [ui, hk]
  have hf₁_ui_le : f₁ ui ≤ 1 := (le_abs_self _).trans <| by
    simpa [Real.norm_eq_abs] using (f₁.le_opNorm ui).trans <|
      (mul_le_mul hf₁n hui_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hf₂_ui_le : f₂ ui ≤ 1 := (le_abs_self _).trans <| by
    simpa [Real.norm_eq_abs] using (f₂.le_opNorm ui).trans <|
      (mul_le_mul hf₂n hui_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsum_ui : a * f₁ ui + b * f₂ ui = 1 := by
    have hval := congrArg (fun φ : StrongDual ℝ (Fin n → ℝ) ↦ φ ui) hcomb
    simpa [e, ui] using hval
  have hf₁_ui : f₁ ui = 1 := by
    by_contra hne
    have hlt : f₁ ui < 1 := lt_of_le_of_ne hf₁_ui_le hne
    have h1 : a * f₁ ui < a * 1 := mul_lt_mul_of_pos_left hlt ha
    have h2 : b * f₂ ui ≤ b * 1 := mul_le_mul_of_nonneg_left hf₂_ui_le hb.le
    linarith
  have hcoord : ∀ j : Fin n, f₁ (Pi.single j 1) = if j = i then 1 else 0 := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [ui] using hf₁_ui
    · simp only [hj, ↓reduceIte]
      let uj : Fin n → ℝ := Pi.single j 1
      have hplus_norm : ‖ui + uj‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
        by_cases hki : k = i
        · subst hki; simp [ui, uj, Ne.symm hj]
        · by_cases hkj : k = j
          · subst hkj; simp [ui, uj, hki]
          · simp [ui, uj, hki, hkj]
      have hminus_norm : ‖ui - uj‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
        by_cases hki : k = i
        · subst hki; simp [ui, uj, Ne.symm hj]
        · by_cases hkj : k = j
          · subst hkj; simp [ui, uj, hki]
          · simp [ui, uj, hki, hkj]
      have hplus : |1 + f₁ uj| ≤ 1 := by
        have hp := (f₁.le_opNorm (ui + uj)).trans <|
          (mul_le_mul hf₁n hplus_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        simpa [Real.norm_eq_abs, map_add, hf₁_ui] using hp
      have hminus : |1 - f₁ uj| ≤ 1 := by
        have hm := (f₁.le_opNorm (ui - uj)).trans <|
          (mul_le_mul hf₁n hminus_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        simpa [Real.norm_eq_abs, map_sub, hf₁_ui] using hm
      have h1 := (abs_le.mp hplus).2
      have h2 := (abs_le.mp hminus).2
      linarith
  ext v
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, hcoord]

/-- **Nontrivial 3-point Singer witness**: for `W = zeroSumPlaneSubmodule` in `Fin 3 → ℝ` and
`x = ![1, 1, 1]`, we have `x ∉ W`, `0 ∈ metricProjSet (W : Set (Fin 3 → ℝ)) x`,
`Module.finrank ℝ W = 2`, the 3 coordinate projections `f i = proj i` with weights `t i = 1/3`
realize Singer's decomposition attaining the sharp bound `h = Module.finrank ℝ W + 1 = 3`, and no
single extreme-point functional (`h = 1`) suffices. -/
theorem zeroSumPlane_singer_witness :
    let x : Fin 3 → ℝ := fun _ ↦ 1
    let f : Fin 3 → StrongDual ℝ (Fin 3 → ℝ) :=
      fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
    let t : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) / 3
    x ∉ zeroSumPlaneSubmodule ∧
      (0 : Fin 3 → ℝ) ∈ metricProjSet (zeroSumPlaneSubmodule : Set (Fin 3 → ℝ)) x ∧
      Module.finrank ℝ zeroSumPlaneSubmodule + 1 = 3 ∧
      (∀ i, f i ∈ (Metric.closedBall (0 : StrongDual ℝ (Fin 3 → ℝ)) 1).extremePoints ℝ) ∧
      (∀ i, 0 < t i) ∧ (∑ i, t i = 1) ∧
      (∀ w ∈ zeroSumPlaneSubmodule, ∑ i, t i * f i w = 0) ∧
      (∀ i, f i (x - 0) = ‖x - 0‖) ∧
      ¬ ∃ g ∈ (Metric.closedBall (0 : StrongDual ℝ (Fin 3 → ℝ)) 1).extremePoints ℝ,
          (∀ w ∈ zeroSumPlaneSubmodule, g w = 0) ∧ g (x - 0) = ‖x - 0‖ := by
  let x : Fin 3 → ℝ := fun _ ↦ 1
  let f : Fin 3 → StrongDual ℝ (Fin 3 → ℝ) :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  let t : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) / 3
  have hx_not : x ∉ zeroSumPlaneSubmodule := by
    rw [mem_zeroSumPlaneSubmodule_iff]
    norm_num [x]
  have hf_ext : ∀ i, f i ∈ (Metric.closedBall (0 : StrongDual ℝ (Fin 3 → ℝ)) 1).extremePoints ℝ :=
    proj_mem_extremePoints_closedBall 3
  have ht_pos : ∀ i : Fin 3, 0 < t i := fun _ ↦ by norm_num [t]
  have ht_sum : ∑ i : Fin 3, t i = 1 := by norm_num [t]
  have hfW : ∀ w ∈ zeroSumPlaneSubmodule, ∑ i : Fin 3, t i * f i w = 0 := fun w hw ↦ by
    rw [mem_zeroSumPlaneSubmodule_iff] at hw
    simp [f, t, Fin.sum_univ_three]
    linarith
  have hx_norm : ‖x - 0‖ = 1 := by
    rw [sub_zero]
    simp [x]
  have hfx : ∀ i : Fin 3, f i (x - 0) = ‖x - 0‖ := fun i ↦ by
    rw [hx_norm, sub_zero]
    simp [f, x]
  have hproj : (0 : Fin 3 → ℝ) ∈ metricProjSet (zeroSumPlaneSubmodule : Set (Fin 3 → ℝ)) x :=
    Submodule.mem_metricProjSet_of_exists_extremePoints zeroSumPlaneSubmodule
      zeroSumPlaneSubmodule.zero_mem hf_ext (fun i ↦ (ht_pos i).le) ht_sum hfW hfx
  have hno1 : ¬ ∃ g ∈ (Metric.closedBall (0 : StrongDual ℝ (Fin 3 → ℝ)) 1).extremePoints ℝ,
      (∀ w ∈ zeroSumPlaneSubmodule, g w = 0) ∧ g (x - 0) = ‖x - 0‖ := by
    rintro ⟨g, hg_ext, hgW, hgx⟩
    have h101 : ![1, 0, -1] ∈ zeroSumPlaneSubmodule := by
      rw [mem_zeroSumPlaneSubmodule_iff]; norm_num
    have h011 : ![0, 1, -1] ∈ zeroSumPlaneSubmodule := by
      rw [mem_zeroSumPlaneSubmodule_iff]; norm_num
    let u0 : Fin 3 → ℝ := Pi.single 0 1
    let u1 : Fin 3 → ℝ := Pi.single 1 1
    let u2 : Fin 3 → ℝ := Pi.single 2 1
    have hu02 : u0 - u2 = ![1, 0, -1] := by ext k; fin_cases k <;> simp [u0, u2]
    have hu12 : u1 - u2 = ![0, 1, -1] := by ext k; fin_cases k <;> simp [u1, u2]
    have hg02 : g u0 = g u2 := sub_eq_zero.mp (by rw [← map_sub, hu02]; exact hgW _ h101)
    have hg12 : g u1 = g u2 := sub_eq_zero.mp (by rw [← map_sub, hu12]; exact hgW _ h011)
    have hx_sum : x - 0 = u0 + u1 + u2 := by ext k; fin_cases k <;> simp [x, u0, u1, u2]
    rw [hx_norm, hx_sum, map_add, map_add, hg02, hg12] at hgx
    have hgu2 : g u2 = 1 / 3 := by linarith
    have hgu : ∀ i, g (Pi.single i 1) = 1 / 3 := fun i ↦ by
      fin_cases i
      · exact hg02.trans hgu2
      · exact hg12.trans hgu2
      · exact hgu2
    have hg_eq :
        g = (1 / 3 : ℝ) • f 0 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • f 1 + (1 / 2 : ℝ) • f 2) := by
      ext v
      have hv : v = v 0 • u0 + v 1 • u1 + v 2 • u2 := by
        ext k; fin_cases k <;> simp [u0, u1, u2]
      conv_lhs => rw [hv]
      have hgu0 : g u0 = 1 / 3 := hgu 0
      have hgu1 : g u1 = 1 / 3 := hgu 1
      have hgu2 : g u2 = 1 / 3 := hgu 2
      simp only [map_add, map_smul, smul_eq_mul, hgu0, hgu1, hgu2, add_apply, smul_apply, f,
        ContinuousLinearMap.proj_apply]
      ring
    have hf0_ball : f 0 ∈ Metric.closedBall (0 : StrongDual ℝ (Fin 3 → ℝ)) 1 :=
      extremePoints_subset (hf_ext 0)
    have hm_ball : (1 / 2 : ℝ) • f 1 + (1 / 2 : ℝ) • f 2 ∈
        Metric.closedBall (0 : StrongDual ℝ (Fin 3 → ℝ)) 1 :=
      (convex_closedBall (0 : StrongDual ℝ (Fin 3 → ℝ)) 1)
        (extremePoints_subset (hf_ext 1)) (extremePoints_subset (hf_ext 2))
        (by norm_num) (by norm_num) (by norm_num)
    have hseg : g ∈ openSegment ℝ (f 0) ((1 / 2 : ℝ) • f 1 + (1 / 2 : ℝ) • f 2) :=
      ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, hg_eq.symm⟩
    have hf0_eq : f 0 = g := hg_ext.2 hf0_ball hm_ball hseg
    have hval := congrArg (fun φ : StrongDual ℝ (Fin 3 → ℝ) ↦ φ u0) hf0_eq
    simp only [f, ContinuousLinearMap.proj_apply, u0, Pi.single_eq_same] at hval
    linarith [hgu 0]
  exact ⟨hx_not, hproj, by rw [finrank_zeroSumPlaneSubmodule], hf_ext, ht_pos, ht_sum, hfW, hfx,
    hno1⟩

/-- **Sharpness witness when `W = ⊤`**: on `E = ℝ` with `W = ⊤`, no `x ∉ W` exists and at
`x = y = 0` the unit duality set `unitDualitySet ℝ (0 : ℝ) = {-id, id}` is not convex (and no
`h = 1` extreme-point annihilator exists on `⊤`), whereas
`mem_metricProjSet_of_exists_extremePoints` still holds via the balanced pair `![id, -id]` with
weights `![1/2, 1/2]`. -/
theorem top_unitDualitySet_sharpness_witness :
    (¬ ∃ x : ℝ, x ∉ (⊤ : Submodule ℝ ℝ)) ∧
      (0 : ℝ) ∈ metricProjSet ((⊤ : Submodule ℝ ℝ) : Set ℝ) 0 ∧
      ¬ Convex ℝ (unitDualitySet ℝ (0 : ℝ)) ∧
      (¬ ∃ f ∈ (Metric.closedBall (0 : StrongDual ℝ ℝ) 1).extremePoints ℝ,
          ∀ w ∈ (⊤ : Submodule ℝ ℝ), f w = 0) ∧
      ∃ (f : Fin 2 → StrongDual ℝ ℝ) (t : Fin 2 → ℝ),
        (∀ i, f i ∈ (Metric.closedBall (0 : StrongDual ℝ ℝ) 1).extremePoints ℝ) ∧
        (∀ i, 0 < t i) ∧ (∑ i, t i = 1) ∧
        (∀ w ∈ (⊤ : Submodule ℝ ℝ), ∑ i, t i * f i w = 0) ∧
        (∀ i, f i (0 - 0) = ‖(0 : ℝ) - 0‖) := by
  let idL : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hid_norm : ‖idL‖ = 1 := ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := ℝ)
  have hid_mem : idL ∈ unitDualitySet ℝ (0 : ℝ) :=
    (mem_unitDualitySet_iff).mpr ⟨hid_norm, by simp⟩
  have hnid_mem : -idL ∈ unitDualitySet ℝ (0 : ℝ) :=
    (mem_unitDualitySet_iff).mpr ⟨by simp [hid_norm], by simp⟩
  have hid_ext : idL ∈ (Metric.closedBall (0 : StrongDual ℝ ℝ) 1).extremePoints ℝ := by
    refine ⟨mem_closedBall_zero_iff.mpr hid_norm.le,
      fun f₁ hf₁ f₂ hf₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩
    have hf₁1 : |f₁ 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (f₁.le_opNorm 1).trans (by
        simpa using mem_closedBall_zero_iff.mp hf₁)
    have hf₂1 : |f₂ 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (f₂.le_opNorm 1).trans (by
        simpa using mem_closedBall_zero_iff.mp hf₂)
    have hsum1 : a * f₁ 1 + b * f₂ 1 = 1 := by
      simpa [idL] using congrArg (fun φ : StrongDual ℝ ℝ ↦ φ 1) hc
    have hf₁_1 : f₁ 1 = 1 := by
      by_contra hne
      have hlt : f₁ 1 < 1 := lt_of_le_of_ne (abs_le.mp hf₁1).2 hne
      have h1 : a * f₁ 1 < a * 1 := mul_lt_mul_of_pos_left hlt ha
      have h2 : b * f₂ 1 ≤ b * 1 := mul_le_mul_of_nonneg_left (abs_le.mp hf₂1).2 hb.le
      linarith
    ext
    simp [idL, hf₁_1]
  have hnid_ext : -idL ∈ (Metric.closedBall (0 : StrongDual ℝ ℝ) 1).extremePoints ℝ := by
    refine ⟨mem_closedBall_zero_iff.mpr (by simp [hid_norm]),
      fun f₁ hf₁ f₂ hf₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩
    have hseg : idL ∈ openSegment ℝ (-f₁) (-f₂) := ⟨a, b, ha, hb, hab, by
      rw [smul_neg, smul_neg, ← neg_add, hc, neg_neg]⟩
    have hneg_eq : -f₁ = idL := hid_ext.2 (by simpa using hf₁) (by simpa using hf₂) hseg
    exact by rw [← neg_neg f₁, hneg_eq]
  have hnot_conv : ¬ Convex ℝ (unitDualitySet ℝ (0 : ℝ)) := by
    intro hconv
    have hmid := hconv hid_mem hnid_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero : (1 / 2 : ℝ) • idL + (1 / 2 : ℝ) • (-idL) = 0 := by simp [smul_neg]
    rw [hzero, mem_unitDualitySet_iff, norm_zero] at hmid
    exact one_ne_zero hmid.1.symm
  have hno_single : ¬ ∃ f ∈ (Metric.closedBall (0 : StrongDual ℝ ℝ) 1).extremePoints ℝ,
      ∀ w ∈ (⊤ : Submodule ℝ ℝ), f w = 0 := by
    rintro ⟨f, hf_ext, hfW⟩
    have hf0 : f = 0 := by
      ext
      simpa using hfW 1 trivial
    subst hf0
    have hseg : (0 : StrongDual ℝ ℝ) ∈ openSegment ℝ idL (-idL) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [smul_neg]⟩
    have heq := hf_ext.2 (mem_closedBall_zero_iff.mpr hid_norm.le)
      (mem_closedBall_zero_iff.mpr (by simp [hid_norm])) hseg
    have h1 := congrArg (fun φ : StrongDual ℝ ℝ ↦ φ 1) heq
    simp [idL] at h1
  let f : Fin 2 → StrongDual ℝ ℝ := ![idL, -idL]
  let t : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hf_ext : ∀ i, f i ∈ (Metric.closedBall (0 : StrongDual ℝ ℝ) 1).extremePoints ℝ :=
    fun i ↦ by
    fin_cases i
    · exact hid_ext
    · exact hnid_ext
  have ht_pos : ∀ i, 0 < t i := fun i ↦ by fin_cases i <;> norm_num [t]
  have ht_sum : ∑ i, t i = 1 := by norm_num [t]
  have hfW : ∀ w ∈ (⊤ : Submodule ℝ ℝ), ∑ i, t i * f i w = 0 := fun w _ ↦ by
    simp [f, t, Fin.sum_univ_two]
  have hfx : ∀ i, f i (0 - 0) = ‖(0 : ℝ) - 0‖ := fun i ↦ by simp
  have hproj : (0 : ℝ) ∈ metricProjSet ((⊤ : Submodule ℝ ℝ) : Set ℝ) 0 :=
    Submodule.mem_metricProjSet_of_exists_extremePoints (⊤ : Submodule ℝ ℝ) trivial
      hf_ext (fun i ↦ (ht_pos i).le) ht_sum hfW hfx
  exact ⟨fun ⟨x, hx⟩ ↦ hx trivial, hproj, hnot_conv, hno_single, ⟨f, t, hf_ext, ht_pos, ht_sum,
    hfW, hfx⟩⟩

end Witnesses

end NormedSpace
