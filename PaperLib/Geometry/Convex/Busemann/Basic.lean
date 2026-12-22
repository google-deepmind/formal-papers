module

public import PaperLib.Geometry.Convex.MinkowskiNorm
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import PaperLib.Geometry.Finsler.VolumeDensity
public import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Busemann $\sigma$-Function, Sine Function, Planar Isoperimetrix, and Symmetric John Ellipsoids

Foundational Minkowski--Busemann convex geometry in `EuclideanSpace ℝ (Fin n)` and the Minkowski
plane `EuclideanSpace ℝ (Fin 2)`, built on `Convex.IsCenteredSymmetricConvexBody`,
`Convex.MinkowskiNormedSpace`, `InnerProductSpace.oneSidedPolar`, `EuclideanGeometry.planarCross`,
`EuclideanGeometry.rot90`, `FinslerGeometry.unitBallVolume`,
`FinslerGeometry.busemannHausdorffSigma`, and `TauCeti.exists_isMaxVolumeEllipsoid`:

- **Busemann $\sigma$-function on subspaces, affine flats, lines, and full space**:
  `Convex.busemannSigmaSubmodule`, `Convex.busemannSigmaAffine`, `Convex.busemannSigmaLine`,
  `Convex.busemannSigmaTop`, `Convex.busemannVolume`, `Convex.busemannParallelogramArea`, and
  `Convex.busemannSimplexArea`, with the 1-dimensional span formula
  $\gamma_B(v) = \sigma_B(\mathbb{R} v) \|v\|$, bridge to
  `FinslerGeometry.busemannHausdorffSigma`, $\mathrm{GL}(n)$ scaling law, and unit-ball
  normalization.
- **Busemann sine function and Law of Sines in $\mathbb{R}^2$**: `Convex.busemannSineVec`, with
  nonnegativity, symmetry, nonzero-scalar (segment/line) invariance, $\mathrm{GL}(2)$ invariance,
  the Euclidean sine comparison identity, and Busemann's Law of Sines.
- **Planar Busemann isoperimetrix**: `Convex.planarUnscaledIsoperimetrix` ($J(B^\circ)$) and
  `Convex.planarIsoperimetrix` ($\sigma_B(\top)^{-1} J(B^\circ)$), preserving
  `IsCenteredSymmetricConvexBody`, with exact Minkowski gauge formulas and unit-disk fixed point.
- **Centered symmetric John / Löwner ellipsoid bridge**: `Convex.exists_isMaxVolumeEllipsoid_fin`
  and `Convex.IsCenteredSymmetricConvexBody.exists_maxVolumeEllipsoid`.
- **Nontrivial witnesses**: exact evaluations on the Euclidean unit disk $\overline{B}(0, 1)$ and
  on the elliptic disk $\Phi(\overline{B}(0, 1))$ with $\Phi(x, y) = (2 x, y)$.

## Main declarations

- `Convex.busemannSigmaSubmodule`, `Convex.busemannSigmaAffine`, `Convex.busemannSigmaLine`,
  `Convex.busemannSigmaTop`, `Convex.busemannVolume`, `Convex.busemannParallelogramArea`,
  `Convex.busemannSimplexArea`.
- `Convex.busemannSigmaSubmodule_top`, `Convex.busemannSigmaSubmodule_span_singleton`,
  `Convex.gauge_eq_busemannSigmaSubmodule_span_mul_norm`, `Convex.busemannSigmaTop_pos`,
  `Convex.busemannSigmaTop_eq_busemannHausdorffSigma`,
  `Convex.busemannSigmaTop_image_continuousLinearEquiv`,
  `Convex.busemannSigmaTop_closedBall_zero_one`.
- `Convex.busemannSineVec`, `Convex.busemannSineVec_comm`, `Convex.busemannSineVec_smul_left`,
  `Convex.busemannSineVec_smul_right`, `Convex.busemannSineVec_image_continuousLinearEquiv`,
  `Convex.busemannSineVec_eq_euclidean_mul_sigma_ratio`, `Convex.busemann_law_of_sines`,
  `Convex.busemann_law_of_sines_ratio`.
- `Convex.planarUnscaledIsoperimetrix`, `Convex.planarIsoperimetrix`,
  `Convex.IsCenteredSymmetricConvexBody.isCenteredSymmetricConvexBody_planarUnscaledIsoperimetrix`,
  `Convex.IsCenteredSymmetricConvexBody.isCenteredSymmetricConvexBody_planarIsoperimetrix`,
  `Convex.gauge_planarUnscaledIsoperimetrix`, `Convex.gauge_planarIsoperimetrix`,
  `Convex.planarIsoperimetrix_closedBall_zero_one`.
- `Convex.exists_isMaxVolumeEllipsoid_fin`,
  `Convex.IsCenteredSymmetricConvexBody.exists_maxVolumeEllipsoid`.
- `Convex.horizontalScaleTwoEquiv`, `Convex.ellipticDiskTwo`,
  `Convex.busemannSigmaTop_closedBall_fin_two`, `Convex.busemannSigmaLine_closedBall_fin_two`,
  `Convex.busemannSineVec_closedBall_fin_two_basis`, `Convex.busemannSigmaTop_ellipticDiskTwo`,
  `Convex.busemannSigmaLine_ellipticDiskTwo_e0`, `Convex.busemannSigmaLine_ellipticDiskTwo_e1`.

## References

* Joseph Kalarickal, David Rotunno, Salil Singh, Tomasz Tkocz, *Convexity properties of sections
  of 1-symmetric bodies and Rademacher sums*, arXiv:2312.13922 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Metric Set MeasureTheory Module
open scoped Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### Private Euclidean and measure helpers -/

private lemma fin2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i; exacts [h0, h1]

private lemma det_continuousLinearEquiv_symm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E ≃L[ℝ] E) : LinearMap.det Φ.symm.toLinearMap = (LinearMap.det Φ.toLinearMap)⁻¹ := by
  have hprod : LinearMap.det Φ.symm.toLinearMap * LinearMap.det Φ.toLinearMap = 1 := by
    rw [← LinearMap.det_comp,
      show Φ.symm.toLinearMap.comp Φ.toLinearMap = LinearMap.id from
        LinearMap.ext fun x ↦ Φ.symm_apply_apply x, LinearMap.det_id]
  exact eq_inv_of_mul_eq_one_left hprod

private lemma det_continuousLinearEquiv_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E ≃L[ℝ] E) : LinearMap.det Φ.toLinearMap ≠ 0 := by
  intro h0
  have hprod : LinearMap.det Φ.symm.toLinearMap * LinearMap.det Φ.toLinearMap = 1 := by
    rw [← LinearMap.det_comp,
      show Φ.symm.toLinearMap.comp Φ.toLinearMap = LinearMap.id from
        LinearMap.ext fun x ↦ Φ.symm_apply_apply x, LinearMap.det_id]
  rw [h0, mul_zero] at hprod; exact zero_ne_one hprod

private lemma det_fin2_eq_planarCross
    (Φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det Φ =
      EuclideanGeometry.planarCross (Φ (EuclideanSpace.single 0 1))
        (Φ (EuclideanSpace.single 1 1)) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb0 : b 0 = EuclideanSpace.single 0 (1 : ℝ) :=
    fin2_ext (by simp [b, EuclideanSpace.basisFun_apply])
      (by simp [b, EuclideanSpace.basisFun_apply])
  have hb1 : b 1 = EuclideanSpace.single 1 (1 : ℝ) :=
    fin2_ext (by simp [b, EuclideanSpace.basisFun_apply])
      (by simp [b, EuclideanSpace.basisFun_apply])
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, EuclideanGeometry.planarCross_def]
  have hrep : ∀ i j : Fin 2, LinearMap.toMatrix b b Φ i j = Φ (b j) i := fun i j ↦ by
    simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr]
  rw [hrep 0 0, hrep 1 1, hrep 0 1, hrep 1 0, hb0, hb1]; ring

private lemma planarCross_map_linearMap
    (Φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarCross (Φ u) (Φ v) =
      LinearMap.det Φ * EuclideanGeometry.planarCross u v := by
  have hdecomp : ∀ w : EuclideanSpace ℝ (Fin 2),
      w = w 0 • EuclideanSpace.single 0 (1 : ℝ) + w 1 • EuclideanSpace.single 1 (1 : ℝ) :=
    fun w ↦ fin2_ext (by simp) (by simp)
  rw [det_fin2_eq_planarCross]; conv_lhs => rw [hdecomp u, hdecomp v]
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    EuclideanGeometry.planarCross_add_left, EuclideanGeometry.planarCross_add_right,
    EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_left,
    EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_smul_left,
    EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_smul_left,
    EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_smul_left,
    EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
    EuclideanGeometry.planarCross_self,
    EuclideanGeometry.planarCross_antisymm (Φ (EuclideanSpace.single 1 1)),
    EuclideanGeometry.planarCross_def u v]; ring

private lemma gauge_image_continuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E ≃L[ℝ] F) (B : Set E) (x : E) : gauge (Φ '' B) (Φ x) = gauge B x := by
  have heq : {r : ℝ | 0 < r ∧ Φ x ∈ r • (Φ '' B)} = {r : ℝ | 0 < r ∧ x ∈ r • B} := by
    ext r; simp only [mem_ofPred_eq, mem_smul_set, mem_image]
    exact ⟨fun ⟨hr, _, ⟨y, hy, rfl⟩, hxy⟩ ↦
        ⟨hr, y, hy, Φ.injective (by simpa [map_smul] using hxy)⟩,
      fun ⟨hr, y, hy, hxy⟩ ↦ ⟨hr, Φ y, ⟨y, hy, rfl⟩, by rw [← map_smul, hxy]⟩⟩
  simp only [gauge, heq]

private lemma volume_real_closedBall_zero_one (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      FinslerGeometry.unitBallVolume n := by
  rw [FinslerGeometry.unitBallVolume_def, Measure.real, Measure.real,
    Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin n)) zero_le_one, one_pow,
    ENNReal.ofReal_one, one_mul]

private lemma volume_real_pos_and_ne_top_of_isCenteredSymmetricConvexBody {n : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsCenteredSymmetricConvexBody B) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real B ∧
      (volume : Measure (EuclideanSpace ℝ (Fin n))) B ≠ ⊤ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hB.mem_nhds_zero
  obtain ⟨R, hR_sub⟩ := hB.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hne_top : (volume : Measure (EuclideanSpace ℝ (Fin n))) B ≠ ⊤ :=
    ne_top_of_le_ne_top
      (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R)).ne
      (measure_mono hR_sub)
  have hpos_enn : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) B :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) hr_pos)
      (measure_mono hr_sub)
  exact ⟨ENNReal.toReal_pos hpos_enn.ne' hne_top, hne_top⟩

private lemma volume_real_image_continuousLinearEquiv {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Φ '' S) =
      |LinearMap.det Φ.toLinearMap| *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real S := by
  have himg : Φ '' S = Φ.toLinearMap '' S := rfl
  rw [himg, Measure.real, Measure.real, Measure.addHaar_image_linearMap volume Φ.toLinearMap S,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private noncomputable def smulContinuousLinearEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (hc : c ≠ 0) : E ≃L[ℝ] E where
  toFun := fun x ↦ c • x
  invFun := fun x ↦ c⁻¹ • x
  left_inv := fun x ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  right_inv := fun x ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  map_add' := fun x y ↦ smul_add c x y
  map_smul' := fun r x ↦ smul_comm c r x
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

private lemma rot90_neg_rot90 (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.rot90 (-EuclideanGeometry.rot90 v) = v := by
  have hneg : EuclideanGeometry.rot90 (-EuclideanGeometry.rot90 v) =
      -EuclideanGeometry.rot90 (EuclideanGeometry.rot90 v) := by
    simpa using EuclideanGeometry.rot90_smul (-1 : ℝ) (EuclideanGeometry.rot90 v)
  rw [hneg, EuclideanGeometry.rot90_rot90, neg_neg]

private noncomputable def rot90LinearIsometryEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := EuclideanGeometry.rot90
  invFun := fun v ↦ -EuclideanGeometry.rot90 v
  left_inv v := by simp [EuclideanGeometry.rot90_rot90]
  right_inv := rot90_neg_rot90
  map_add' := EuclideanGeometry.rot90_add
  map_smul' := EuclideanGeometry.rot90_smul
  norm_map' := EuclideanGeometry.norm_rot90

private lemma inner_rot90_eq_neg_planarCross (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, EuclideanGeometry.rot90 v⟫ = -EuclideanGeometry.planarCross u v := by
  rw [real_inner_comm, ← EuclideanGeometry.planarCross_eq_inner_rot90,
    EuclideanGeometry.planarCross_antisymm]

/-! ### 1. Busemann $\sigma$-Function on Subspaces, Affine Flats, Lines, and Full Space -/

section BusemannSigma

variable {n : ℕ}

/-- The Busemann $\sigma$-function of a set $B \subseteq \mathbb{R}^n$ on a linear subspace
$V \le \mathbb{R}^n$: $\sigma_B(V) = \omega_{\dim V} / \mathrm{vol}_V(V \cap B)$ with respect to
the induced inner-product Haar/Lebesgue measure on $V$. -/
noncomputable def busemannSigmaSubmodule (B : Set (EuclideanSpace ℝ (Fin n)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  FinslerGeometry.unitBallVolume (Module.finrank ℝ V) /
    (volume : Measure V).real (V.subtype ⁻¹' B)

lemma busemannSigmaSubmodule_def (B : Set (EuclideanSpace ℝ (Fin n)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    busemannSigmaSubmodule B V =
      FinslerGeometry.unitBallVolume (Module.finrank ℝ V) /
        (volume : Measure V).real (V.subtype ⁻¹' B) := rfl

/-- Nonnegativity of `busemannSigmaSubmodule`. -/
theorem busemannSigmaSubmodule_nonneg (B : Set (EuclideanSpace ℝ (Fin n)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : 0 ≤ busemannSigmaSubmodule B V :=
  div_nonneg (FinslerGeometry.unitBallVolume_pos _).le ENNReal.toReal_nonneg

/-- The Busemann $\sigma$-function of a set $B \subseteq \mathbb{R}^n$ on an affine subspace $A$,
defined via its direction subspace $A.\mathrm{direction}$. -/
noncomputable def busemannSigmaAffine (B : Set (EuclideanSpace ℝ (Fin n)))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  busemannSigmaSubmodule B A.direction

lemma busemannSigmaAffine_def (B : Set (EuclideanSpace ℝ (Fin n)))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
    busemannSigmaAffine B A = busemannSigmaSubmodule B A.direction := rfl

/-- Nonnegativity of `busemannSigmaAffine`. -/
theorem busemannSigmaAffine_nonneg (B : Set (EuclideanSpace ℝ (Fin n)))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : 0 ≤ busemannSigmaAffine B A :=
  busemannSigmaSubmodule_nonneg B A.direction

/-- Directional Busemann $\sigma$-function $\sigma_B(v) = \gamma_B(v) / \|v\|$ along $v$
(evaluating to $0$ at $v = 0$). -/
noncomputable def busemannSigmaLine (B : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : ℝ := gauge B v / ‖v‖

lemma busemannSigmaLine_def (B : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : busemannSigmaLine B v = gauge B v / ‖v‖ := rfl

/-- Nonnegativity of `busemannSigmaLine`. -/
theorem busemannSigmaLine_nonneg (B : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ busemannSigmaLine B v :=
  div_nonneg (gauge_nonneg v) (norm_nonneg v)

@[simp, grind =] lemma busemannSigmaLine_zero (B : Set (EuclideanSpace ℝ (Fin n))) :
    busemannSigmaLine B 0 = 0 := by simp [busemannSigmaLine_def]

/-- Scaling invariance of `busemannSigmaLine` for centered symmetric convex bodies. -/
theorem busemannSigmaLine_smul {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsCenteredSymmetricConvexBody B) {c : ℝ} (hc : c ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) : busemannSigmaLine B (c • v) = busemannSigmaLine B v := by
  rw [busemannSigmaLine_def, busemannSigmaLine_def, hB.gauge_smul, norm_smul, Real.norm_eq_abs,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Evenness of `busemannSigmaLine` for centered symmetric convex bodies. -/
theorem busemannSigmaLine_neg {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsCenteredSymmetricConvexBody B) (v : EuclideanSpace ℝ (Fin n)) :
    busemannSigmaLine B (-v) = busemannSigmaLine B v := by
  simpa using busemannSigmaLine_smul hB (by norm_num : (-1 : ℝ) ≠ 0) v

/-- Strict positivity of `busemannSigmaLine` along every nonzero vector for a centered symmetric
convex body. -/
theorem busemannSigmaLine_pos {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsCenteredSymmetricConvexBody B) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < busemannSigmaLine B v :=
  div_pos (hB.pos_gauge_of_ne_zero hv) (norm_pos_iff.mpr hv)

/-- Directional tangent-length identity $\gamma_B(v) = \sigma_B(v) \|v\|$ for $v \neq 0$. -/
theorem gauge_eq_busemannSigmaLine_mul_norm (B : Set (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    gauge B v = busemannSigmaLine B v * ‖v‖ := by
  rw [busemannSigmaLine_def, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]

/-- **1-Dimensional Busemann $\sigma$-Formula**: for a centered symmetric convex body
$B \subseteq \mathbb{R}^n$ and any $v \neq 0$,
`busemannSigmaSubmodule B (Submodule.span ℝ {v}) = gauge B v / ‖v‖`. -/
theorem busemannSigmaSubmodule_span_singleton {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsCenteredSymmetricConvexBody B) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    busemannSigmaSubmodule B (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n)))) =
      busemannSigmaLine B v := by
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ ({v} : Set _)
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hgv_pos : 0 < gauge B v := hB.pos_gauge_of_ne_zero hv
  let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn_pos.le), inv_mul_cancel₀ hvn_pos.ne']
  have hu_mem : u ∈ V := Submodule.smul_mem V ‖v‖⁻¹ (Submodule.subset_span (mem_singleton v))
  let eLin : ℝ →ₗ[ℝ] V :=
    { toFun := fun t ↦ ⟨t • u, Submodule.smul_mem V t hu_mem⟩
      map_add' := fun s t ↦ Subtype.ext (add_smul s t u)
      map_smul' := fun s t ↦ Subtype.ext (by simp [smul_smul]) }
  let eIso : ℝ →ₗᵢ[ℝ] V := eLin.isometryOfInner fun s t ↦ by
    change ⟪s • u, t • u⟫ = ⟪s, t⟫
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      mul_one, RCLike.inner_apply, conj_trivial, mul_comm]
  have he_surj : Function.Surjective eIso := by
    rintro ⟨x, hx⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨c * ‖v‖, Subtype.ext ?_⟩
    change (c * ‖v‖) • (‖v‖⁻¹ • v) = c • v
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hvn_pos.ne', mul_one]
  let eEquiv : ℝ ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.ofSurjective eIso he_surj
  have hpre : eEquiv.toHomeomorph.toMeasurableEquiv ⁻¹' (V.subtype ⁻¹' B) =
      Icc (-(‖v‖ / gauge B v)) (‖v‖ / gauge B v) := by
    ext t; simp only [mem_preimage, Submodule.coe_subtype]
    have heval : ((eEquiv t : V) : EuclideanSpace ℝ (Fin n)) = (t * ‖v‖⁻¹) • v := by
      change t • (‖v‖⁻¹ • v) = (t * ‖v‖⁻¹) • v; rw [smul_smul]
    change ((eEquiv t : V) : EuclideanSpace ℝ (Fin n)) ∈ B ↔ _
    rw [heval, hB.mem_iff_gauge_le_one, hB.gauge_smul, abs_mul,
      abs_of_pos (inv_pos.mpr hvn_pos), mul_assoc,
      ← le_div_iff₀ (mul_pos (inv_pos.mpr hvn_pos) hgv_pos)]
    have hbound : 1 / (‖v‖⁻¹ * gauge B v) = ‖v‖ / gauge B v := by
      field_simp [hvn_pos.ne', hgv_pos.ne']
    rw [hbound, abs_le, Set.mem_Icc]
  have hmp : MeasurePreserving eEquiv.toHomeomorph.toMeasurableEquiv volume volume :=
    eEquiv.measurePreserving
  have hvol_pre : (volume : Measure V).real (V.subtype ⁻¹' B) = 2 * (‖v‖ / gauge B v) := by
    have hnonneg : 0 ≤ ‖v‖ / gauge B v - -(‖v‖ / gauge B v) := by
      linarith [div_nonneg hvn_pos.le hgv_pos.le]
    rw [Measure.real, ← hmp.measure_preimage_equiv (V.subtype ⁻¹' B), hpre, Real.volume_Icc,
      ENNReal.toReal_ofReal hnonneg]; ring
  have hω1 : FinslerGeometry.unitBallVolume 1 = 2 := by
    rw [FinslerGeometry.unitBallVolume_eq]
    have hG : Real.Gamma ((1 : ℕ) / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((1 : ℕ) : ℝ) / 2 + 1 = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    rw [hG, pow_one]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [busemannSigmaSubmodule_def, finrank_span_singleton hv, hω1, hvol_pre, busemannSigmaLine_def]
  field_simp [hvn_pos.ne', hgv_pos.ne']

/-- **Tangent-Length Comparison Formula**: $\gamma_B(v) = \sigma_B(\mathbb{R} v) \|v\|$ for any
centered symmetric convex body $B \subseteq \mathbb{R}^n$ and any $v \neq 0$. -/
theorem gauge_eq_busemannSigmaSubmodule_span_mul_norm {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsCenteredSymmetricConvexBody B) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    gauge B v =
      busemannSigmaSubmodule B (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n)))) * ‖v‖ := by
  rw [busemannSigmaSubmodule_span_singleton hB hv, gauge_eq_busemannSigmaLine_mul_norm B hv]

/-- Top-dimensional Busemann $\sigma$-density $\sigma_B(\top) = \omega_n / \mathrm{vol}(B)$. -/
noncomputable def busemannSigmaTop (B : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  FinslerGeometry.unitBallVolume n / (volume : Measure (EuclideanSpace ℝ (Fin n))).real B

lemma busemannSigmaTop_def (B : Set (EuclideanSpace ℝ (Fin n))) :
    busemannSigmaTop B =
      FinslerGeometry.unitBallVolume n /
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real B := rfl

/-- Nonnegativity of `busemannSigmaTop`. -/
theorem busemannSigmaTop_nonneg (B : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ busemannSigmaTop B :=
  div_nonneg (FinslerGeometry.unitBallVolume_pos n).le ENNReal.toReal_nonneg

/-- Identification `busemannSigmaSubmodule B ⊤ = busemannSigmaTop B`. -/
@[simp, grind =]
theorem busemannSigmaSubmodule_top (B : Set (EuclideanSpace ℝ (Fin n))) :
    busemannSigmaSubmodule B ⊤ = busemannSigmaTop B := by
  let eTop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearEquiv := Submodule.topEquiv, norm_map' := fun _ ↦ rfl }
  have hfin : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) = n := by
    rw [eTop.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hmp : MeasurePreserving eTop.toHomeomorph.toMeasurableEquiv volume volume :=
    eTop.measurePreserving
  have hpre :
      ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))).subtype ⁻¹' B) =
        eTop.toHomeomorph.toMeasurableEquiv ⁻¹' B := rfl
  rw [busemannSigmaSubmodule_def, busemannSigmaTop_def, hfin, Measure.real, Measure.real, hpre,
    hmp.measure_preimage_equiv]

/-- Strict positivity of `busemannSigmaTop B` for centered symmetric convex bodies. -/
theorem busemannSigmaTop_pos {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsCenteredSymmetricConvexBody B) : 0 < busemannSigmaTop B :=
  div_pos (FinslerGeometry.unitBallVolume_pos n)
    (volume_real_pos_and_ne_top_of_isCenteredSymmetricConvexBody hB).1

/-- Non-vanishing of `busemannSigmaTop B` for centered symmetric convex bodies. -/
theorem busemannSigmaTop_ne_zero {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsCenteredSymmetricConvexBody B) : busemannSigmaTop B ≠ 0 :=
  (busemannSigmaTop_pos hB).ne'

/-- **Bridge to Finsler Busemann--Hausdorff volume density**: for every centered symmetric convex
body $B \subseteq \mathbb{R}^n$, `busemannSigmaTop B = FinslerGeometry.busemannHausdorffSigma
(gauge B)`. -/
theorem busemannSigmaTop_eq_busemannHausdorffSigma {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsCenteredSymmetricConvexBody B) :
    busemannSigmaTop B = FinslerGeometry.busemannHausdorffSigma (gauge B) := by
  have hind : FinslerGeometry.indicatrixBall (gauge B) = interior B :=
    Set.ext fun x ↦ by rw [FinslerGeometry.mem_indicatrixBall, hB.mem_interior_iff_gauge_lt_one]
  rw [busemannSigmaTop_def, FinslerGeometry.busemannHausdorffSigma_def, hind, Measure.real,
    Measure.real, measure_interior_of_null_frontier (hB.convex.addHaar_frontier volume)]

/-- **$\mathrm{GL}(n)$ scaling law**: $\sigma_{\Phi(B)}(\top) = |\det \Phi|^{-1} \sigma_B(\top)$
for every continuous linear equivalence $\Phi \colon \mathbb{R}^n \simeq_L \mathbb{R}^n$. -/
theorem busemannSigmaTop_image_continuousLinearEquiv
    (Φ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    busemannSigmaTop (Φ '' B) = |LinearMap.det Φ.toLinearMap|⁻¹ * busemannSigmaTop B := by
  have habs : |LinearMap.det Φ.toLinearMap| ≠ 0 :=
    abs_ne_zero.mpr (det_continuousLinearEquiv_ne_zero Φ)
  rw [busemannSigmaTop_def, busemannSigmaTop_def, volume_real_image_continuousLinearEquiv Φ B]
  by_cases hB0 : (volume : Measure (EuclideanSpace ℝ (Fin n))).real B = 0
  · simp [hB0]
  · field_simp [habs, hB0]

/-- Unit-ball normalization: $\sigma_{\overline{B}(0, 1)}(\top) = 1$. -/
@[simp, grind =]
theorem busemannSigmaTop_closedBall_zero_one :
    busemannSigmaTop (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) = 1 := by
  rw [busemannSigmaTop_def, volume_real_closedBall_zero_one,
    div_self (FinslerGeometry.unitBallVolume_ne_zero n)]

/-- Busemann $n$-volume $\mathrm{vol}_B(S) = \sigma_B(\top) \, \mathrm{vol}_E(S)$. -/
noncomputable def busemannVolume (B S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  busemannSigmaTop B * (volume : Measure (EuclideanSpace ℝ (Fin n))).real S

lemma busemannVolume_def (B S : Set (EuclideanSpace ℝ (Fin n))) :
    busemannVolume B S =
      busemannSigmaTop B * (volume : Measure (EuclideanSpace ℝ (Fin n))).real S := rfl

/-- Nonnegativity of `busemannVolume`. -/
theorem busemannVolume_nonneg (B S : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ busemannVolume B S :=
  mul_nonneg (busemannSigmaTop_nonneg B) ENNReal.toReal_nonneg

/-- The Busemann volume of the unit ball $B$ equals $\omega_n$. -/
theorem busemannVolume_self {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsCenteredSymmetricConvexBody B) :
    busemannVolume B B = FinslerGeometry.unitBallVolume n := by
  rw [busemannVolume_def, busemannSigmaTop_def,
    div_mul_cancel₀ _ (volume_real_pos_and_ne_top_of_isCenteredSymmetricConvexBody hB).1.ne']

/-- Linear invariance of Busemann volume: $\mathrm{vol}_{\Phi(B)}(\Phi(S)) = \mathrm{vol}_B(S)$. -/
theorem busemannVolume_image_continuousLinearEquiv
    (Φ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (B S : Set (EuclideanSpace ℝ (Fin n))) :
    busemannVolume (Φ '' B) (Φ '' S) = busemannVolume B S := by
  have habs : |LinearMap.det Φ.toLinearMap| ≠ 0 :=
    abs_ne_zero.mpr (det_continuousLinearEquiv_ne_zero Φ)
  rw [busemannVolume_def, busemannVolume_def, busemannSigmaTop_image_continuousLinearEquiv,
    volume_real_image_continuousLinearEquiv Φ S]; field_simp [habs]

/-- Busemann area of the planar parallelogram spanned by $u, v \in \mathbb{R}^2$:
$\mathrm{area}_B(\pi(u, v)) = \sigma_B(\top) \, |u \times_2 v|$. -/
noncomputable def busemannParallelogramArea (B : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  busemannSigmaTop B * |EuclideanGeometry.planarCross u v|

lemma busemannParallelogramArea_def (B : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    busemannParallelogramArea B u v =
      busemannSigmaTop B * |EuclideanGeometry.planarCross u v| := rfl

/-- Nonnegativity of `busemannParallelogramArea`. -/
theorem busemannParallelogramArea_nonneg (B : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ busemannParallelogramArea B u v :=
  mul_nonneg (busemannSigmaTop_nonneg B) (abs_nonneg _)

/-- Symmetry of `busemannParallelogramArea`. -/
theorem busemannParallelogramArea_comm (B : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    busemannParallelogramArea B u v = busemannParallelogramArea B v u := by
  rw [busemannParallelogramArea_def, busemannParallelogramArea_def,
    EuclideanGeometry.planarCross_antisymm u v, abs_neg]

/-- Linear invariance of `busemannParallelogramArea`. -/
theorem busemannParallelogramArea_image_continuousLinearEquiv
    (Φ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : Set (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)) :
    busemannParallelogramArea (Φ '' B) (Φ u) (Φ v) = busemannParallelogramArea B u v := by
  have habs : |LinearMap.det Φ.toLinearMap| ≠ 0 :=
    abs_ne_zero.mpr (det_continuousLinearEquiv_ne_zero Φ)
  have hcr : EuclideanGeometry.planarCross (Φ u) (Φ v) =
      LinearMap.det Φ.toLinearMap * EuclideanGeometry.planarCross u v :=
    planarCross_map_linearMap Φ.toLinearMap u v
  rw [busemannParallelogramArea_def, busemannParallelogramArea_def,
    busemannSigmaTop_image_continuousLinearEquiv, hcr, abs_mul]; field_simp [habs]

/-- Busemann area of the planar triangle $(p_0, p_1, p_2)$:
$\frac{1}{2} \mathrm{area}_B(\pi(p_1 - p_0, p_2 - p_0))$. -/
noncomputable def busemannSimplexArea (B : Set (EuclideanSpace ℝ (Fin 2)))
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * busemannParallelogramArea B (p₁ - p₀) (p₂ - p₀)

lemma busemannSimplexArea_def (B : Set (EuclideanSpace ℝ (Fin 2)))
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    busemannSimplexArea B p₀ p₁ p₂ =
      (1 / 2 : ℝ) * busemannParallelogramArea B (p₁ - p₀) (p₂ - p₀) := rfl

/-- Nonnegativity of `busemannSimplexArea`. -/
theorem busemannSimplexArea_nonneg (B : Set (EuclideanSpace ℝ (Fin 2)))
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : 0 ≤ busemannSimplexArea B p₀ p₁ p₂ :=
  mul_nonneg (by norm_num) (busemannParallelogramArea_nonneg B _ _)

end BusemannSigma

/-! ### 2. Busemann Sine Function and Law of Sines in $\mathbb{R}^2$ -/

section BusemannSine

/-- **Busemann sine function** on pairs of vectors in $(\mathbb{R}^2, B)$:
$\mathrm{sm}_B(u, v) = \mathrm{area}_B(\pi(u, v)) / (\gamma_B(u) \, \gamma_B(v))$. -/
noncomputable def busemannSineVec (B : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  busemannParallelogramArea B u v / (gauge B u * gauge B v)

lemma busemannSineVec_def (B : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    busemannSineVec B u v = busemannParallelogramArea B u v / (gauge B u * gauge B v) := rfl

/-- Nonnegativity of `busemannSineVec`. -/
theorem busemannSineVec_nonneg (B : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ busemannSineVec B u v :=
  div_nonneg (busemannParallelogramArea_nonneg B u v)
    (mul_nonneg (gauge_nonneg u) (gauge_nonneg v))

@[simp, grind =] lemma busemannSineVec_zero_left (B : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : busemannSineVec B 0 v = 0 := by
  simp [busemannSineVec_def, busemannParallelogramArea_def]

@[simp, grind =] lemma busemannSineVec_zero_right (B : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) : busemannSineVec B u 0 = 0 := by
  simp [busemannSineVec_def, busemannParallelogramArea_def]

@[simp, grind =] lemma busemannSineVec_self (B : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) : busemannSineVec B u u = 0 := by
  simp [busemannSineVec_def, busemannParallelogramArea_def]

/-- Symmetry of Busemann's sine function: $\mathrm{sm}_B(u, v) = \mathrm{sm}_B(v, u)$. -/
theorem busemannSineVec_comm (B : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : busemannSineVec B u v = busemannSineVec B v u := by
  rw [busemannSineVec_def, busemannSineVec_def, busemannParallelogramArea_comm, mul_comm]

/-- Left nonzero-scalar (segment/line) invariance of Busemann's sine function. -/
theorem busemannSineVec_smul_left {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : IsCenteredSymmetricConvexBody B) {c : ℝ} (hc : c ≠ 0)
    (u v : EuclideanSpace ℝ (Fin 2)) : busemannSineVec B (c • u) v = busemannSineVec B u v := by
  rw [busemannSineVec_def, busemannSineVec_def, busemannParallelogramArea_def,
    busemannParallelogramArea_def, EuclideanGeometry.planarCross_smul_left, abs_mul, hB.gauge_smul,
    show busemannSigmaTop B * (|c| * |EuclideanGeometry.planarCross u v|) =
      |c| * (busemannSigmaTop B * |EuclideanGeometry.planarCross u v|) by ring,
    mul_assoc |c| (gauge B u) (gauge B v), mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Right nonzero-scalar (segment/line) invariance of Busemann's sine function. -/
theorem busemannSineVec_smul_right {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : IsCenteredSymmetricConvexBody B) {c : ℝ} (hc : c ≠ 0)
    (u v : EuclideanSpace ℝ (Fin 2)) : busemannSineVec B u (c • v) = busemannSineVec B u v := by
  rw [busemannSineVec_comm, busemannSineVec_smul_left hB hc, busemannSineVec_comm]

/-- Negation invariance in the left argument of `busemannSineVec`. -/
theorem busemannSineVec_neg_left {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : IsCenteredSymmetricConvexBody B) (u v : EuclideanSpace ℝ (Fin 2)) :
    busemannSineVec B (-u) v = busemannSineVec B u v := by
  simpa using busemannSineVec_smul_left hB (by norm_num : (-1 : ℝ) ≠ 0) u v

/-- Negation invariance in the right argument of `busemannSineVec`. -/
theorem busemannSineVec_neg_right {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : IsCenteredSymmetricConvexBody B) (u v : EuclideanSpace ℝ (Fin 2)) :
    busemannSineVec B u (-v) = busemannSineVec B u v := by
  simpa using busemannSineVec_smul_right hB (by norm_num : (-1 : ℝ) ≠ 0) u v

/-- Positivity criterion: for a centered symmetric convex body $B$,
$\mathrm{sm}_B(u, v) > 0 \iff u \times_2 v \neq 0$. -/
theorem busemannSineVec_pos_iff {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : IsCenteredSymmetricConvexBody B) (u v : EuclideanSpace ℝ (Fin 2)) :
    0 < busemannSineVec B u v ↔ EuclideanGeometry.planarCross u v ≠ 0 := by
  constructor
  · intro hpos h0
    rw [busemannSineVec_def, busemannParallelogramArea_def, h0, abs_zero, mul_zero,
      zero_div] at hpos
    exact lt_irrefl 0 hpos
  · intro hcr
    rw [busemannSineVec_def, busemannParallelogramArea_def]
    exact div_pos (mul_pos (busemannSigmaTop_pos hB) (abs_pos.mpr hcr))
      (mul_pos (hB.pos_gauge_of_ne_zero fun h ↦ hcr (by simp [h]))
        (hB.pos_gauge_of_ne_zero fun h ↦ hcr (by simp [h])))

/-- **$\mathrm{GL}(2)$-invariance**: $\mathrm{sm}_{\Phi(B)}(\Phi u, \Phi v) = \mathrm{sm}_B(u, v)$
for every $\Phi \colon \mathbb{R}^2 \simeq_L \mathbb{R}^2$. -/
theorem busemannSineVec_image_continuousLinearEquiv
    (Φ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : Set (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)) :
    busemannSineVec (Φ '' B) (Φ u) (Φ v) = busemannSineVec B u v := by
  rw [busemannSineVec_def, busemannSineVec_def,
    busemannParallelogramArea_image_continuousLinearEquiv,
    gauge_image_continuousLinearEquiv, gauge_image_continuousLinearEquiv]

/-- **Euclidean comparison formula**: for a centered symmetric convex body
$B \subseteq \mathbb{R}^2$ and nonzero $u, v \neq 0$,
$\mathrm{sm}_B(u, v) = (|u \times_2 v| / (\|u\|\|v\|)) (\sigma_B(\top) / (\sigma_B(u)\sigma_B(v)))$.
-/
theorem busemannSineVec_eq_euclidean_mul_sigma_ratio {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : IsCenteredSymmetricConvexBody B) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    busemannSineVec B u v =
      (|EuclideanGeometry.planarCross u v| / (‖u‖ * ‖v‖)) *
        (busemannSigmaTop B / (busemannSigmaLine B u * busemannSigmaLine B v)) := by
  rw [busemannSineVec_def, busemannParallelogramArea_def, busemannSigmaLine_def,
    busemannSigmaLine_def]
  field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv,
    (hB.pos_gauge_of_ne_zero hu).ne', (hB.pos_gauge_of_ne_zero hv).ne']

private lemma planarCross_triangle_swap (A B_pt C : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarCross (B_pt - A) (C - A) =
      -EuclideanGeometry.planarCross (A - B_pt) (C - B_pt) := by
  have hsplit : C - A = (C - B_pt) - (A - B_pt) := by abel
  have hneg : B_pt - A = (-1 : ℝ) • (A - B_pt) := by rw [neg_one_smul]; abel
  rw [hsplit, hneg, EuclideanGeometry.planarCross_sub_right,
    EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_left,
    EuclideanGeometry.planarCross_self]; ring

/-- **Busemann's Law of Sines**: for any triangle $(A, B_{\mathrm{pt}}, C)$ with distinct vertices,
$\mathrm{sm}_B(B_{\mathrm{pt}} - A, C - A) / \gamma_B(C - B_{\mathrm{pt}}) =
\mathrm{sm}_B(A - B_{\mathrm{pt}}, C - B_{\mathrm{pt}}) / \gamma_B(A - C)$. -/
theorem busemann_law_of_sines {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : IsCenteredSymmetricConvexBody B)
    {A B_pt C : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B_pt) (hBC : B_pt ≠ C) (hCA : C ≠ A) :
    busemannSineVec B (B_pt - A) (C - A) / gauge B (C - B_pt) =
      busemannSineVec B (A - B_pt) (C - B_pt) / gauge B (A - C) := by
  have hgBA : gauge B (B_pt - A) = gauge B (A - B_pt) := by
    rw [show B_pt - A = -(A - B_pt) by abel, hB.gauge_neg]
  have hgCA : gauge B (C - A) = gauge B (A - C) := by
    rw [show C - A = -(A - C) by abel, hB.gauge_neg]
  rw [busemannSineVec_def, busemannSineVec_def, busemannParallelogramArea_def,
    busemannParallelogramArea_def, planarCross_triangle_swap A B_pt C, abs_neg, hgBA, hgCA]
  field_simp [(hB.pos_gauge_of_ne_zero (sub_ne_zero.mpr hAB)).ne',
    (hB.pos_gauge_of_ne_zero (sub_ne_zero.mpr hBC.symm)).ne',
    (hB.pos_gauge_of_ne_zero (sub_ne_zero.mpr hCA.symm)).ne']

/-- **Ratio form of Busemann's Law of Sines** for any non-collinear triangle
$(A, B_{\mathrm{pt}}, C)$ in $\mathbb{R}^2$. -/
theorem busemann_law_of_sines_ratio {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : IsCenteredSymmetricConvexBody B)
    {A B_pt C : EuclideanSpace ℝ (Fin 2)}
    (hnc : EuclideanGeometry.planarCross (B_pt - A) (C - A) ≠ 0) :
    busemannSineVec B (B_pt - A) (C - A) / busemannSineVec B (A - B_pt) (C - B_pt) =
      gauge B (C - B_pt) / gauge B (A - C) := by
  have hAB : A ≠ B_pt := fun h ↦ hnc (by simp [h])
  have hCA : C ≠ A := fun h ↦ hnc (by simp [h])
  have hBC : B_pt ≠ C := fun h ↦ hnc (by simp [h])
  have hcr2 : EuclideanGeometry.planarCross (A - B_pt) (C - B_pt) ≠ 0 := by
    intro h0; exact hnc (by rw [planarCross_triangle_swap, h0, neg_zero])
  have hs2_ne : busemannSineVec B (A - B_pt) (C - B_pt) ≠ 0 :=
    ((busemannSineVec_pos_iff hB (A - B_pt) (C - B_pt)).mpr hcr2).ne'
  have hgBC : gauge B (C - B_pt) ≠ 0 := (hB.pos_gauge_of_ne_zero (sub_ne_zero.mpr hBC.symm)).ne'
  have hgAC : gauge B (A - C) ≠ 0 := (hB.pos_gauge_of_ne_zero (sub_ne_zero.mpr hCA.symm)).ne'
  have hlaw := busemann_law_of_sines hB hAB hBC hCA
  rw [div_eq_div_iff hs2_ne hgAC]; rw [div_eq_div_iff hgBC hgAC] at hlaw; linarith

end BusemannSine

/-! ### 3. Planar Busemann Isoperimetrix -/

section PlanarIsoperimetrix

/-- Unscaled planar Busemann isoperimetrix $J(B^\circ)$ of $B \subseteq \mathbb{R}^2$. -/
noncomputable def planarUnscaledIsoperimetrix (B : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.rot90 '' InnerProductSpace.oneSidedPolar B

lemma planarUnscaledIsoperimetrix_def (B : Set (EuclideanSpace ℝ (Fin 2))) :
    planarUnscaledIsoperimetrix B =
      EuclideanGeometry.rot90 '' InnerProductSpace.oneSidedPolar B := rfl

@[simp, grind =] lemma mem_planarUnscaledIsoperimetrix_iff {B : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarUnscaledIsoperimetrix B ↔
      -EuclideanGeometry.rot90 x ∈ InnerProductSpace.oneSidedPolar B := by
  rw [planarUnscaledIsoperimetrix_def, mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa [EuclideanGeometry.rot90_rot90] using hy,
    fun hx ↦ ⟨-EuclideanGeometry.rot90 x, hx, rot90_neg_rot90 x⟩⟩

/-- Area-normalized planar Busemann isoperimetrix $T_B = \sigma_B(\top)^{-1} \cdot J(B^\circ)$. -/
noncomputable def planarIsoperimetrix (B : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (busemannSigmaTop B)⁻¹ • planarUnscaledIsoperimetrix B

lemma planarIsoperimetrix_def (B : Set (EuclideanSpace ℝ (Fin 2))) :
    planarIsoperimetrix B = (busemannSigmaTop B)⁻¹ • planarUnscaledIsoperimetrix B := rfl

private lemma isCenteredSymmetricConvexBody_oneSidedPolar {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsCenteredSymmetricConvexBody B) :
    IsCenteredSymmetricConvexBody (InnerProductSpace.oneSidedPolar B) := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin d)) :=
    ⟨B, hB.convex, Metric.isCompact_of_isClosed_isBounded hB.isClosed hB.isBounded, hB.nonempty⟩
  have hKcoe : (K : Set (EuclideanSpace ℝ (Fin d))) = B := rfl
  have hK0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin d))) :=
    hB.zero_mem_interior
  refine ⟨InnerProductSpace.convex_oneSidedPolar B, InnerProductSpace.isClosed_oneSidedPolar B,
    (K.isCompact_oneSidedPolar hK0).isBounded, ?_, fun y hy ↦ ?_⟩
  · have h0 := K.zero_mem_interior_polarBody hK0
    rwa [ConvexBody.coe_polarBody, hKcoe] at h0
  · rw [InnerProductSpace.mem_oneSidedPolar] at hy ⊢
    intro x hx
    simpa [inner_neg_left, inner_neg_right] using hy (-x) (hB.neg_mem hx)

/-- The unscaled planar isoperimetrix $J(B^\circ)$ of a centered symmetric convex body is a
centered symmetric convex body. -/
theorem IsCenteredSymmetricConvexBody.isCenteredSymmetricConvexBody_planarUnscaledIsoperimetrix
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : IsCenteredSymmetricConvexBody B) :
    IsCenteredSymmetricConvexBody (planarUnscaledIsoperimetrix B) := by
  have himg : planarUnscaledIsoperimetrix B =
      rot90LinearIsometryEquiv.toContinuousLinearEquiv '' InnerProductSpace.oneSidedPolar B := rfl
  rw [himg]
  exact (isCenteredSymmetricConvexBody_oneSidedPolar hB).image_continuousLinearEquiv
    rot90LinearIsometryEquiv.toContinuousLinearEquiv

/-- The area-normalized planar isoperimetrix $T_B = \sigma_B(\top)^{-1} J(B^\circ)$ of a centered
symmetric convex body is a centered symmetric convex body. -/
theorem IsCenteredSymmetricConvexBody.isCenteredSymmetricConvexBody_planarIsoperimetrix
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : IsCenteredSymmetricConvexBody B) :
    IsCenteredSymmetricConvexBody (planarIsoperimetrix B) := by
  let e := smulContinuousLinearEquiv (E := EuclideanSpace ℝ (Fin 2))
    (inv_ne_zero (busemannSigmaTop_ne_zero hB))
  have heq : planarIsoperimetrix B = e '' planarUnscaledIsoperimetrix B := by
    ext x; simp [planarIsoperimetrix_def, e, smulContinuousLinearEquiv, mem_smul_set]
  rw [heq]
  exact hB.isCenteredSymmetricConvexBody_planarUnscaledIsoperimetrix.image_continuousLinearEquiv e

/-- Minkowski gauge of the unscaled planar isoperimetrix:
$\gamma_{J(B^\circ)}(x) = \sup_{y \in B} (x \times_2 y)$. -/
theorem gauge_planarUnscaledIsoperimetrix {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : IsCenteredSymmetricConvexBody B) (x : EuclideanSpace ℝ (Fin 2)) :
    gauge (planarUnscaledIsoperimetrix B) x =
      sSup ((fun y : EuclideanSpace ℝ (Fin 2) ↦ EuclideanGeometry.planarCross x y) '' B) := by
  have himg : planarUnscaledIsoperimetrix B =
      rot90LinearIsometryEquiv.toContinuousLinearEquiv '' InnerProductSpace.oneSidedPolar B := rfl
  have hgauge_rot : gauge (planarUnscaledIsoperimetrix B) x =
      gauge (InnerProductSpace.oneSidedPolar B) (-EuclideanGeometry.rot90 x) := by
    have h2 :
        rot90LinearIsometryEquiv.toContinuousLinearEquiv (-EuclideanGeometry.rot90 x) = x :=
      rot90_neg_rot90 x
    rw [himg]; conv_lhs => rw [← h2]
    exact gauge_image_continuousLinearEquiv rot90LinearIsometryEquiv.toContinuousLinearEquiv
      (InnerProductSpace.oneSidedPolar B) (-EuclideanGeometry.rot90 x)
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ⟨B, hB.convex, Metric.isCompact_of_isClosed_isBounded hB.isClosed hB.isBounded, hB.nonempty⟩
  have hKcoe : (K : Set (EuclideanSpace ℝ (Fin 2))) = B := rfl
  have hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    hB.zero_mem_interior
  have hpolar_eq : InnerProductSpace.oneSidedPolar B = (K.polarBody hK0 : Set _) := by
    rw [ConvexBody.coe_polarBody, hKcoe]
  rw [hgauge_rot, hpolar_eq, K.gauge_polarBody_eq_innerSupportFun hK0,
    ConvexBody.innerSupportFun_def, hKcoe]
  congr 1; ext r; simp only [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨-y, hB.neg_mem hy, ?_⟩
    rw [inner_neg_right, inner_rot90_eq_neg_planarCross, neg_neg,
      EuclideanGeometry.planarCross_antisymm y x,
      show -y = (-1 : ℝ) • y by simp, EuclideanGeometry.planarCross_smul_right]; ring
  · rintro ⟨y, hy, rfl⟩
    refine ⟨-y, hB.neg_mem hy, ?_⟩
    rw [inner_neg_left, inner_neg_right, neg_neg, inner_rot90_eq_neg_planarCross,
      EuclideanGeometry.planarCross_antisymm y x, neg_neg]

/-- Minkowski gauge of the area-normalized planar isoperimetrix:
$\gamma_{T_B}(x) = \sigma_B(\top) \, \gamma_{J(B^\circ)}(x)$. -/
theorem gauge_planarIsoperimetrix {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : IsCenteredSymmetricConvexBody B) (x : EuclideanSpace ℝ (Fin 2)) :
    gauge (planarIsoperimetrix B) x =
      busemannSigmaTop B * gauge (planarUnscaledIsoperimetrix B) x := by
  have hσ_pos : 0 < busemannSigmaTop B := busemannSigmaTop_pos hB
  let e := smulContinuousLinearEquiv (E := EuclideanSpace ℝ (Fin 2)) (inv_ne_zero hσ_pos.ne')
  have heq : planarIsoperimetrix B = e '' planarUnscaledIsoperimetrix B := by
    ext z; simp [planarIsoperimetrix_def, e, smulContinuousLinearEquiv, mem_smul_set]
  have hinv : e (busemannSigmaTop B • x) = x := by
    change (busemannSigmaTop B)⁻¹ • (busemannSigmaTop B • x) = x
    rw [smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul]
  rw [heq]; conv_lhs => rw [← hinv]
  rw [gauge_image_continuousLinearEquiv,
    hB.isCenteredSymmetricConvexBody_planarUnscaledIsoperimetrix.gauge_smul, abs_of_pos hσ_pos]

/-- Fixed-point normalization: the planar isoperimetrix of the Euclidean unit disk is itself. -/
@[simp, grind =]
theorem planarIsoperimetrix_closedBall_zero_one :
    planarIsoperimetrix (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [planarIsoperimetrix_def, busemannSigmaTop_closedBall_zero_one, inv_one, one_smul,
    planarUnscaledIsoperimetrix_def, InnerProductSpace.oneSidedPolar_closedBall one_pos, inv_one]
  ext z; simp only [mem_image, mem_closedBall_zero_iff]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ by rwa [← hwz, EuclideanGeometry.norm_rot90],
    fun hz ↦ ⟨-EuclideanGeometry.rot90 z, by simpa [EuclideanGeometry.norm_rot90] using hz,
      rot90_neg_rot90 z⟩⟩

end PlanarIsoperimetrix

/-! ### 4. Centered Symmetric John / Löwner Ellipsoid Bridge -/

section SymmetricJohnEllipsoid

/-- **Maximal-volume inscribed ellipsoid on a $d$-dimensional real normed space**: for any
finite-dimensional real normed space $X$ with $\dim_{\mathbb{R}} X = d$, there exists
$T \colon \mathbb{R}^d \simeq_L X$ satisfying `ContinuousLinearEquiv.IsMaxVolumeEllipsoid`. -/
theorem exists_isMaxVolumeEllipsoid_fin {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X = d) :
    ∃ T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] X, T.IsMaxVolumeEllipsoid :=
  TauCeti.exists_isMaxVolumeEllipsoid (by rw [finrank_euclideanSpace_fin, hdim])

/-- **Centered symmetric John / Löwner ellipsoid theorem**: every centered symmetric convex body
$B \subseteq \mathbb{R}^d$ contains a centered Euclidean ellipsoid $T(\overline{B}(0, 1))$
($T \colon \mathbb{R}^d \simeq_L \mathbb{R}^d$) of maximal determinant among all linear maps
$S \colon \mathbb{R}^d \to_L \mathbb{R}^d$ with $S(\overline{B}(0, 1)) \subseteq B$. -/
theorem IsCenteredSymmetricConvexBody.exists_maxVolumeEllipsoid {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsCenteredSymmetricConvexBody B) :
    ∃ T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      T '' closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ B ∧
        ∀ S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
          S '' closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ B →
            |LinearMap.det S.toLinearMap| ≤ |LinearMap.det T.toLinearMap| := by
  have hdim : Module.finrank ℝ (MinkowskiNormedSpace B hB) = d := by
    rw [MinkowskiNormedSpace.finrank_eq, finrank_euclideanSpace_fin]
  obtain ⟨T₀, hT₀⟩ := exists_isMaxVolumeEllipsoid_fin (d := d) (X := MinkowskiNormedSpace B hB) hdim
  let e := MinkowskiNormedSpace.continuousLinearEquiv B hB
  let T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := T₀.trans e
  refine ⟨T, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx
    have hnorm : ‖T₀ x‖ ≤ 1 :=
      ((T₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] MinkowskiNormedSpace B hB).le_of_opNorm_le
        hT₀.norm_le_one x).trans (by simpa using hx)
    rw [MinkowskiNormedSpace.norm_eq_gauge] at hnorm
    exact hB.mem_iff_gauge_le_one.mpr hnorm
  · intro S hS
    let S₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] MinkowskiNormedSpace B hB :=
      (e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] MinkowskiNormedSpace B hB).comp S
    have hS₀_norm : ‖S₀‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound S₀ zero_le_one fun x ↦ ?_
      rw [one_mul]; by_cases hx : x = 0
      · simp [hx]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hunit : ‖x‖⁻¹ • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
        have hg : gauge B (S (‖x‖⁻¹ • x)) ≤ 1 :=
          hB.mem_iff_gauge_le_one.mp (hS ⟨‖x‖⁻¹ • x, hunit, rfl⟩)
        rw [map_smul, hB.gauge_smul, abs_of_pos (inv_pos.mpr hxn),
          inv_mul_le_iff₀ hxn, mul_one] at hg
        simpa [S₀, e] using hg
    have hdet_le := hT₀.norm_det_le_one S₀ hS₀_norm
    have hcomp : ((T₀.symm :
        MinkowskiNormedSpace B hB →L[ℝ] EuclideanSpace ℝ (Fin d)).comp S₀).toLinearMap =
          T.symm.toLinearMap.comp S.toLinearMap := by ext x; rfl
    have hdet_mul : LinearMap.det T.symm.toLinearMap * LinearMap.det S.toLinearMap =
        LinearMap.det ((T₀.symm :
          MinkowskiNormedSpace B hB →L[ℝ] EuclideanSpace ℝ (Fin d)).comp S₀).toLinearMap := by
      rw [hcomp, LinearMap.det_comp]
    rw [Real.norm_eq_abs] at hdet_le
    change |LinearMap.det ((T₀.symm :
        MinkowskiNormedSpace B hB →L[ℝ] EuclideanSpace ℝ (Fin d)).comp S₀).toLinearMap|
      ≤ 1 at hdet_le
    rw [← hdet_mul, det_continuousLinearEquiv_symm T, abs_mul, abs_inv] at hdet_le
    rwa [inv_mul_le_iff₀ (abs_pos.mpr (det_continuousLinearEquiv_ne_zero T)), mul_one] at hdet_le

end SymmetricJohnEllipsoid

/-! ### 5. Nontrivial Euclidean and Elliptic Witnesses -/

section Witnesses

/-- Axis-scaling linear equivalence $\Phi(x, y) = (2 x, y)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def horizontalScaleTwoEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let toLin : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![2 * v 0, v 1]
      invFun := fun v ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) * v 0, v 1]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp; ring }
  toLin.toContinuousLinearEquiv

/-- The elliptic disk $\Phi(\overline{B}(0, 1)) = \{(x, y) \mid (x / 2)^2 + y^2 \le 1\}$. -/
noncomputable def ellipticDiskTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  horizontalScaleTwoEquiv '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Definitional unfolding of `Convex.ellipticDiskTwo`. -/
theorem ellipticDiskTwo_def :
    ellipticDiskTwo =
      horizontalScaleTwoEquiv '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl

private lemma det_horizontalScaleTwoEquiv :
    LinearMap.det horizontalScaleTwoEquiv.toLinearMap = 2 := by
  rw [det_fin2_eq_planarCross, EuclideanGeometry.planarCross_def]; simp [horizontalScaleTwoEquiv]

private lemma gauge_closedBall_zero_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    gauge (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) v = ‖v‖ := by
  have hB := isCenteredSymmetricConvexBody_closedBall (E := EuclideanSpace ℝ (Fin n)) one_pos
  by_cases hv : v = 0
  · subst hv; simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hunit : gauge (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (‖v‖⁻¹ • v) = 1 := by
      rw [← hB.mem_frontier_iff_gauge_eq_one,
        frontier_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero,
        mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
        inv_mul_cancel₀ hvn.ne']
    have hsc := hB.gauge_smul ‖v‖ (‖v‖⁻¹ • v)
    rw [smul_inv_smul₀ hvn.ne', abs_of_pos hvn, hunit, mul_one] at hsc; exact hsc

/-- Positive Euclidean witness: `busemannSigmaTop` on the planar unit disk equals `1`. -/
theorem busemannSigmaTop_closedBall_fin_two :
    busemannSigmaTop (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 1 :=
  busemannSigmaTop_closedBall_zero_one

/-- Positive Euclidean witness: `busemannSigmaLine` on the planar unit disk equals `1`. -/
theorem busemannSigmaLine_closedBall_fin_two {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    busemannSigmaLine (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) v = 1 := by
  rw [busemannSigmaLine_def, gauge_closedBall_zero_one, div_self (norm_ne_zero_iff.mpr hv)]

/-- Positive Euclidean witness: `busemannSineVec` of standard basis vectors on the unit disk. -/
theorem busemannSineVec_closedBall_fin_two_basis :
    busemannSineVec (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 1 := by
  rw [busemannSineVec_def, busemannParallelogramArea_def, busemannSigmaTop_closedBall_zero_one,
    one_mul, gauge_closedBall_zero_one, gauge_closedBall_zero_one,
    EuclideanGeometry.planarCross_def]
  simp [PiLp.norm_single]

/-- Non-Euclidean witness: `ellipticDiskTwo` is a centered symmetric convex body. -/
theorem isCenteredSymmetricConvexBody_ellipticDiskTwo :
    IsCenteredSymmetricConvexBody ellipticDiskTwo :=
  (isCenteredSymmetricConvexBody_closedBall one_pos).image_continuousLinearEquiv
    horizontalScaleTwoEquiv

/-- Non-Euclidean witness: `busemannSigmaTop ellipticDiskTwo = 1 / 2`. -/
theorem busemannSigmaTop_ellipticDiskTwo : busemannSigmaTop ellipticDiskTwo = 1 / 2 := by
  rw [ellipticDiskTwo_def, busemannSigmaTop_image_continuousLinearEquiv,
    busemannSigmaTop_closedBall_zero_one, det_horizontalScaleTwoEquiv, mul_one]; norm_num

/-- Non-Euclidean witness: along $e_0 = (1, 0)$, `busemannSigmaLine ellipticDiskTwo e₀ = 1 / 2`. -/
theorem busemannSigmaLine_ellipticDiskTwo_e0 :
    busemannSigmaLine ellipticDiskTwo (EuclideanSpace.single 0 1) = 1 / 2 := by
  have heq : EuclideanSpace.single 0 (1 : ℝ) =
      horizontalScaleTwoEquiv ((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) :=
    fin2_ext (by simp [horizontalScaleTwoEquiv]) (by simp [horizontalScaleTwoEquiv])
  rw [busemannSigmaLine_def, ellipticDiskTwo_def, heq, gauge_image_continuousLinearEquiv,
    gauge_closedBall_zero_one, ← heq]; simp [PiLp.norm_single, norm_smul]

/-- Non-Euclidean witness: along $e_1 = (0, 1)$, `busemannSigmaLine ellipticDiskTwo e₁ = 1`. -/
theorem busemannSigmaLine_ellipticDiskTwo_e1 :
    busemannSigmaLine ellipticDiskTwo (EuclideanSpace.single 1 1) = 1 := by
  have heq : EuclideanSpace.single 1 (1 : ℝ) =
      horizontalScaleTwoEquiv (EuclideanSpace.single 1 (1 : ℝ)) :=
    fin2_ext (by simp [horizontalScaleTwoEquiv]) (by simp [horizontalScaleTwoEquiv])
  rw [busemannSigmaLine_def, ellipticDiskTwo_def, heq, gauge_image_continuousLinearEquiv,
    gauge_closedBall_zero_one, ← heq]; simp [PiLp.norm_single]

end Witnesses

end Convex
