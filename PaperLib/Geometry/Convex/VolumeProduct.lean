module

public import PaperLib.Geometry.Convex.PolarSection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Mahler Volume Product, Projective-Polarity Shifts, and Polar Continuity

This module develops foundational convex-geometric infrastructure for the Mahler volume product,
the projective-polarity shift map and its exact Jacobian/integral formula, and Hausdorff-metric
continuity of translation and polarity on origin-interior convex bodies:

- **Polar volume product (`Convex.polarVolumeProduct`)**: on a finite-dimensional real inner
  product space $E$ with canonical Lebesgue measure, $P(K) = |K| \cdot |K^\circ|$. We establish
  nonnegativity, strict positivity for origin-interior convex bodies, polarity invariance
  $P(K^\circ) = P(K)$, adjoint equivariance of one-sided polars under invertible linear maps
  $(T(S))^\circ = (T^{-1})^*(S^\circ)$, full $\mathrm{GL}(E)$-invariance $P(T(K)) = P(K)$,
  nonzero dilation invariance, and reflection invariance.
- **Projective-polarity shift map (`Convex.polarShiftMap`)**:
  $\Phi_v(z) = (1 + \langle v, z\rangle)^{-1} z$. For an origin-interior convex body $A$ and
  $-v \in \mathrm{int}(A)$, we prove the interior positivity characterization
  $-v \in \mathrm{int}(A) \iff \forall z \in A^\circ,\; 1 + \langle v, z\rangle > 0$, exact image
  identities $\Phi_v(A^\circ) = (v + A)^\circ$ and $\Phi_\xi(K) = (\xi + K^\circ)^\circ$,
  injectivity on $\{z \mid 1 + \langle v, z\rangle > 0\}$, the exact Fréchet derivative and
  Jacobian determinant $\det D\Phi_v(z) = (1 + \langle v, z\rangle)^{-(\dim E + 1)}$ (valid in all
  finite dimensions, including $\dim E = 0$), and the exact translated polar volume integral
  formula $|(v + A)^\circ| = \int_{A^\circ} (1 + \langle v, z\rangle)^{-(\dim E + 1)}\,\mathrm{d}z$.
- **Hausdorff-metric continuity**: continuity of translation $x \mapsto x + K$, openness of the
  locus $\{K \mid 0 \in \mathrm{int}(K)\}$ in `ConvexBody E`, and continuity of polarity
  $K \mapsto K^\circ$ on this open subtype.
- **Concrete non-vacuity witnesses**: exact computation on $\mathbb{R}$ showing
  $P(\overline{B}(0, 1)) = 4$.

## Main declarations

- `Convex.polarVolumeProduct`, `Convex.polarVolumeProduct_def`, `Convex.polarVolumeProduct_nonneg`,
  `Convex.volumeReal_pos_of_zero_mem_interior`,
  `Convex.polarVolumeProduct_pos_of_zero_mem_interior`, `Convex.polarVolumeProduct_oneSidedPolar`,
  `InnerProductSpace.oneSidedPolar_image_linearEquiv`,
  `Convex.polarVolumeProduct_image_linearEquiv`, `Convex.polarVolumeProduct_smul`,
  `Convex.polarVolumeProduct_neg`
- `Convex.polarShiftMap`, `Convex.polarShiftMap_def`,
  `Convex.neg_mem_interior_iff_forall_one_add_inner_pos`, `Convex.zero_mem_interior_vadd_iff`,
  `Convex.polarShiftMap_image_oneSidedPolar`, `Convex.polarShiftMap_image_coe`,
  `Convex.injOn_polarShiftMap`, `Convex.hasFDerivAt_polarShiftMap`,
  `Convex.det_fderiv_polarShiftMap`, `Convex.volumeReal_oneSidedPolar_vadd_eq_integral`
- `ConvexBody.continuous_vadd_left`, `ConvexBody.isOpen_zero_mem_interior`,
  `ConvexBody.continuous_polarBody_subtype`
- `Convex.polarVolumeProduct_closedBall_real_one`

## References

* Florent Balacheff, Gil Solanes, Kroum Tzanev, *Projective transformations of convex bodies and
  volume product*, arXiv:2303.17794 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set MeasureTheory
open scoped Pointwise Topology RealInnerProductSpace ContDiff

/-! ### Private linear-algebraic and measure-theoretic helpers -/

private lemma det_adjoint_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E) :
    LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose]
  simp

private lemma volume_real_image_linearEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : E ≃ₗ[ℝ] E) (K : Set E) :
    volume.real (T '' K) = |LinearMap.det T.toLinearMap| * volume.real K := by
  rw [Measure.real, Measure.real,
    show volume (T '' K) = ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume K from
      Measure.addHaar_image_linearMap volume T.toLinearMap K,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma abs_supportFun_sub_le_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L K : ConvexBody E) {g : StrongDual ℝ E} (hg : ‖g‖ ≤ 1) :
    |L.supportFun g - K.supportFun g| ≤ dist L K := by
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine le_csSup ?_ ⟨g, mem_closedBall_zero_iff.mpr hg, rfl⟩
  refine ⟨sSup ((‖·‖) '' (L : Set E)) + sSup ((‖·‖) '' (K : Set E)), ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  have hψ1 : ‖ψ‖ ≤ 1 := mem_closedBall_zero_iff.mp hψ
  have hLψ := L.abs_supportFun_sub_le ψ 0
  have hKψ := K.abs_supportFun_sub_le ψ 0
  simp only [ConvexBody.supportFun_zero_right, sub_zero] at hLψ hKψ
  exact (abs_sub _ _).trans (add_le_add
    (hLψ.trans (mul_le_of_le_one_right L.sSup_norm_image_nonneg hψ1))
    (hKψ.trans (mul_le_of_le_one_right K.sSup_norm_image_nonneg hψ1)))

/-! ### 1. Linear equivariance of one-sided polars and volume product -/

namespace InnerProductSpace

section LinearEquivPolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Under an invertible linear map $T \colon E \simeq_{\mathbb{R}} E$, the one-sided polar
transforms contravariantly via the inverse adjoint:
$(T(S))^\circ = (T^{-1})^*(S^\circ)$. -/
theorem oneSidedPolar_image_linearEquiv (T : E ≃ₗ[ℝ] E) (S : Set E) :
    oneSidedPolar (T '' S) = (LinearMap.adjoint T.symm.toLinearMap) '' oneSidedPolar S := by
  ext y
  constructor
  · intro hy
    refine ⟨LinearMap.adjoint T.toLinearMap y, ?_, ?_⟩
    · rw [mem_oneSidedPolar]
      intro x hx
      rw [LinearMap.adjoint_inner_right]
      exact mem_oneSidedPolar.mp hy (T x) ⟨x, hx, rfl⟩
    · rw [← LinearMap.comp_apply, ← LinearMap.adjoint_comp]
      have hcomp : T.toLinearMap ∘ₗ T.symm.toLinearMap = LinearMap.id := by ext z; simp
      rw [hcomp, LinearMap.adjoint_id, LinearMap.id_apply]
  · rintro ⟨w, hw, rfl⟩
    rw [mem_oneSidedPolar]
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap, T.symm_apply_apply]
    exact mem_oneSidedPolar.mp hw x hx

end LinearEquivPolar

end InnerProductSpace

namespace Convex

section PolarVolumeProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **pointed Mahler volume product** $P(K) = |K| \cdot |K^\circ|$ of a subset $K \subseteq E$,
computed with respect to the canonical Euclidean Lebesgue measure `volume` on $E$. -/
noncomputable def polarVolumeProduct (K : Set E) : ℝ :=
  volume.real K * volume.real (InnerProductSpace.oneSidedPolar K)

/-- Definitional unfolding of `Convex.polarVolumeProduct`. -/
theorem polarVolumeProduct_def (K : Set E) :
    polarVolumeProduct K = volume.real K * volume.real (InnerProductSpace.oneSidedPolar K) := (rfl)

/-- The polar volume product `Convex.polarVolumeProduct` is unconditionally nonnegative. -/
theorem polarVolumeProduct_nonneg (K : Set E) : 0 ≤ polarVolumeProduct K :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Any convex body $K \subseteq E$ containing $0$ in its interior has strictly positive
real-valued Lebesgue measure $|K| > 0$. -/
theorem volumeReal_pos_of_zero_mem_interior (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) : 0 < volume.real (K : Set E) :=
  ENNReal.toReal_pos
    (lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨0, hK⟩)
      (measure_mono interior_subset)).ne'
    K.isCompact.measure_lt_top.ne

/-- Every convex body $K \subseteq E$ containing $0$ in its interior has strictly positive polar
volume product $P(K) > 0$. -/
theorem polarVolumeProduct_pos_of_zero_mem_interior (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) : 0 < polarVolumeProduct (K : Set E) := by
  rw [polarVolumeProduct_def, ← ConvexBody.coe_polarBody K hK]
  exact mul_pos (volumeReal_pos_of_zero_mem_interior K hK)
    (volumeReal_pos_of_zero_mem_interior (K.polarBody hK) (K.zero_mem_interior_polarBody hK))

/-- Polarity invariance of the polar volume product for origin-interior convex bodies:
$P(K^\circ) = P(K)$. -/
theorem polarVolumeProduct_oneSidedPolar (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    polarVolumeProduct (InnerProductSpace.oneSidedPolar (K : Set E)) =
      polarVolumeProduct (K : Set E) := by
  have hbipolar : InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar (K : Set E)) =
      (K : Set E) := by
    simpa only [ConvexBody.coe_polarBody] using K.oneSidedPolar_polarBody hK
  rw [polarVolumeProduct_def, polarVolumeProduct_def, hbipolar, mul_comm]

/-- Full $\mathrm{GL}(E)$-invariance of the polar volume product: $P(T(K)) = P(K)$ for every linear
equivalence $T : E \simeq_{\mathbb{R}} E$. -/
theorem polarVolumeProduct_image_linearEquiv (T : E ≃ₗ[ℝ] E) (K : Set E) :
    polarVolumeProduct (T '' K) = polarVolumeProduct K := by
  rw [polarVolumeProduct_def, polarVolumeProduct_def,
    InnerProductSpace.oneSidedPolar_image_linearEquiv T K]
  let S : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap (LinearMap.adjoint T.symm.toLinearMap)
    (LinearMap.adjoint T.toLinearMap)
    (by
      rw [← LinearMap.adjoint_comp]
      have h : T.toLinearMap ∘ₗ T.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [h, LinearMap.adjoint_id])
    (by
      rw [← LinearMap.adjoint_comp]
      have h : T.symm.toLinearMap ∘ₗ T.toLinearMap = LinearMap.id := by ext x; simp
      rw [h, LinearMap.adjoint_id])
  have hS_img : (LinearMap.adjoint T.symm.toLinearMap) '' InnerProductSpace.oneSidedPolar K =
      S '' InnerProductSpace.oneSidedPolar K := rfl
  rw [hS_img, volume_real_image_linearEquiv T K, volume_real_image_linearEquiv S]
  have hdetS : LinearMap.det S.toLinearMap = (LinearMap.det T.toLinearMap)⁻¹ := by
    change LinearMap.det (LinearMap.adjoint T.symm.toLinearMap) = _
    rw [det_adjoint_eq]
    have hmul : LinearMap.det T.toLinearMap * LinearMap.det T.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have h : T.toLinearMap ∘ₗ T.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [h, LinearMap.det_id]
    exact eq_inv_of_mul_eq_one_right hmul
  have hdet_ne : |LinearMap.det T.toLinearMap| ≠ 0 :=
    abs_ne_zero.mpr (LinearEquiv.isUnit_det' T).ne_zero
  rw [hdetS, abs_inv]
  field_simp [hdet_ne]

/-- Nonzero scaling invariance of the polar volume product: $P(c K) = P(K)$ for $c \ne 0$. -/
theorem polarVolumeProduct_smul {c : ℝ} (hc : c ≠ 0) (K : Set E) :
    polarVolumeProduct (c • K) = polarVolumeProduct K := by
  simpa [show (LinearEquiv.smulOfNeZero ℝ E c hc : E → E) '' K = c • K by
      ext; simp [mem_smul_set]]
    using polarVolumeProduct_image_linearEquiv (LinearEquiv.smulOfNeZero ℝ E c hc) K

/-- Central reflection invariance of the polar volume product: $P(-K) = P(K)$. -/
@[simp, grind =]
theorem polarVolumeProduct_neg (K : Set E) : polarVolumeProduct (-K) = polarVolumeProduct K := by
  simpa using polarVolumeProduct_smul (c := (-1 : ℝ)) (by norm_num) K

end PolarVolumeProduct

/-! ### 2. Projective-polarity shift map and exact integral formula -/

section PolarShiftBasic

/-- Translation characterization of origin-interior membership:
$0 \in \mathrm{int}(v + A) \iff -v \in \mathrm{int}(A)$. -/
theorem zero_mem_interior_vadd_iff {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] (A : Set E) (v : E) :
    (0 : E) ∈ interior (v +ᵥ A) ↔ -v ∈ interior A := by
  have himg : v +ᵥ A = (Homeomorph.addLeft v) '' A := by
    ext x
    simp [Homeomorph.addLeft, mem_vadd_set_iff_neg_vadd_mem]
  rw [himg, ← (Homeomorph.addLeft v).image_interior]
  constructor
  · rintro ⟨x, hx, hxv⟩
    have hx_eq : x = -v := by
      have h0 : v + x = 0 := hxv
      calc x = -v + (v + x) := by abel
        _ = -v + 0 := by rw [h0]
        _ = -v := add_zero _
    rwa [← hx_eq]
  · intro hv
    exact ⟨-v, hv, add_neg_cancel v⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **projective-polarity shift map** $\Phi_v(z) = (1 + \langle v, z\rangle)^{-1} z$, sending
the polar $A^\circ$ onto $(v + A)^\circ$ whenever $-v \in \mathrm{int}(A)$. -/
noncomputable def polarShiftMap (v z : E) : E :=
  (1 + ⟪v, z⟫)⁻¹ • z

/-- Definitional unfolding of `Convex.polarShiftMap`. -/
theorem polarShiftMap_def (v z : E) : polarShiftMap v z = (1 + ⟪v, z⟫)⁻¹ • z := (rfl)

/-- Evaluating `polarShiftMap` at shift vector `0` yields the identity map. -/
@[simp, grind =]
theorem polarShiftMap_zero_left (z : E) : polarShiftMap (0 : E) z = z := by
  simp [polarShiftMap_def]

/-- Evaluating `polarShiftMap v` at `0` yields `0`. -/
@[simp, grind =]
theorem polarShiftMap_zero_right (v : E) : polarShiftMap v (0 : E) = 0 := by
  simp [polarShiftMap_def]

/-- Interior positivity criterion via the polar body: for a convex body $A$ with
$0 \in \mathrm{int}(A)$, $-v \in \mathrm{int}(A)$ holds if and only if
$1 + \langle v, z\rangle > 0$ for every $z \in A^\circ$. -/
theorem neg_mem_interior_iff_forall_one_add_inner_pos {A : ConvexBody E}
    (hA : (0 : E) ∈ interior (A : Set E)) (v : E) :
    -v ∈ interior (A : Set E) ↔
      ∀ z ∈ InnerProductSpace.oneSidedPolar (A : Set E), 0 < 1 + ⟪v, z⟫ := by
  have hgauge_lt : -v ∈ interior (A : Set E) ↔ gauge (A : Set E) (-v) < 1 := by
    constructor
    · intro hv
      have hnhds : interior (A : Set E) ∈ 𝓝 ((1 : ℝ) • (-v)) := by
        rw [one_smul]; exact isOpen_interior.mem_nhds hv
      have hcont : ContinuousAt (fun t : ℝ ↦ t • (-v)) 1 :=
        (continuous_id.smul continuous_const).continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.preimage_mem_nhds hnhds)
      have ht_mem : (1 + δ / 2) • (-v) ∈ (A : Set E) :=
        interior_subset (hball (by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
          exact half_lt_self hδ))
      have ht_pos : 0 < 1 + δ / 2 := by linarith
      have hmem_smul : -v ∈ (1 + δ / 2)⁻¹ • (A : Set E) := by
        rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ht_pos.ne'), inv_inv]
        exact ht_mem
      have hgle : gauge (A : Set E) (-v) ≤ (1 + δ / 2)⁻¹ :=
        (ConvexBody.gauge_le_iff_mem_smul hA (inv_pos.mpr ht_pos)).mpr hmem_smul
      exact hgle.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
    · intro hlt
      obtain ⟨r, hgr, hr1⟩ := exists_between hlt
      have hr_pos : 0 < r := (gauge_nonneg _).trans_lt hgr
      obtain ⟨a, ha, hra⟩ :=
        mem_smul_set.mp ((ConvexBody.gauge_le_iff_mem_smul hA hr_pos).mp hgr.le)
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA)
      rw [← hra]
      refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨(1 - r) * ε,
        mul_pos h1r hε, fun y hy ↦ ?_⟩)
      have hz_norm : ‖(1 - r)⁻¹ • (y - r • a)‖ < ε := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1r.le), inv_mul_lt_iff₀ h1r]
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hz_mem : (1 - r)⁻¹ • (y - r • a) ∈ (A : Set E) :=
        hball (by simpa [Metric.mem_ball, dist_eq_norm] using hz_norm)
      have hy_eq : y = r • a + (1 - r) • ((1 - r)⁻¹ • (y - r • a)) := by
        rw [smul_smul, mul_inv_cancel₀ h1r.ne', one_smul]; abel
      rw [hy_eq]
      exact A.convex ha hz_mem hr_pos.le h1r.le (by ring)
  rw [hgauge_lt, A.gauge_eq_innerSupportFun_polarBody hA (-v)]
  constructor
  · intro hlt z hz
    have hle : ⟪z, -v⟫ ≤ (A.polarBody hA).innerSupportFun (-v) :=
      (A.polarBody hA).inner_le_innerSupportFun (-v)
        (by rwa [← SetLike.mem_coe, ConvexBody.coe_polarBody])
    rw [inner_neg_right, real_inner_comm] at hle
    linarith
  · intro hpos
    obtain ⟨z₀, hz₀, hz₀_eq⟩ := (A.polarBody hA).exists_mem_inner_eq_innerSupportFun (-v)
    have h1 := hpos z₀ (by rwa [← ConvexBody.coe_polarBody, SetLike.mem_coe])
    rw [← hz₀_eq, inner_neg_right, real_inner_comm]
    linarith

/-- Exact image identity for the projective-polarity shift map:
for a convex body $A$ with $0 \in \mathrm{int}(A)$ and $-v \in \mathrm{int}(A)$,
$\Phi_v(A^\circ) = (v + A)^\circ$. -/
theorem polarShiftMap_image_oneSidedPolar {A : ConvexBody E}
    (hA : (0 : E) ∈ interior (A : Set E)) {v : E} (hv : -v ∈ interior (A : Set E)) :
    polarShiftMap v '' InnerProductSpace.oneSidedPolar (A : Set E) =
      InnerProductSpace.oneSidedPolar (v +ᵥ (A : Set E)) := by
  have hpos := (neg_mem_interior_iff_forall_one_add_inner_pos hA v).mp hv
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [InnerProductSpace.mem_oneSidedPolar]
    rintro _ ⟨a, ha, rfl⟩
    have h1z : 0 < 1 + ⟪v, z⟫ := hpos z hz
    change ⟪v + a, (1 + ⟪v, z⟫)⁻¹ • z⟫ ≤ 1
    rw [inner_smul_right, inner_add_left, mul_comm, ← div_eq_mul_inv, div_le_one h1z]
    linarith [InnerProductSpace.mem_oneSidedPolar.mp hz a ha]
  · intro hy
    have h1y : 0 < 1 - ⟪v, y⟫ := by
      have h0_int : (0 : E) ∈ interior ((v +ᵥ A : ConvexBody E) : Set E) := by
        rw [ConvexBody.coe_vadd]
        exact (zero_mem_interior_vadd_iff (A : Set E) v).mpr hv
      have hv_int : -(-v) ∈ interior ((v +ᵥ A : ConvexBody E) : Set E) := by
        rw [neg_neg, ConvexBody.coe_vadd]
        have himg : v +ᵥ (A : Set E) = (Homeomorph.addLeft v) '' (A : Set E) := by
          ext x; simp [Homeomorph.addLeft, mem_vadd_set_iff_neg_vadd_mem]
        rw [himg, ← (Homeomorph.addLeft v).image_interior]
        exact ⟨0, hA, add_zero v⟩
      have hpos' :=
        (neg_mem_interior_iff_forall_one_add_inner_pos h0_int (-v)).mp hv_int y
          (by simpa [ConvexBody.coe_vadd] using hy)
      simpa [inner_neg_left, sub_eq_add_neg] using hpos'
    let z : E := (1 - ⟪v, y⟫)⁻¹ • y
    have hz_mem : z ∈ InnerProductSpace.oneSidedPolar (A : Set E) := by
      rw [InnerProductSpace.mem_oneSidedPolar]
      intro a ha
      have hya : ⟪v + a, y⟫ ≤ 1 := InnerProductSpace.mem_oneSidedPolar.mp hy (v + a) ⟨a, ha, rfl⟩
      rw [inner_add_left] at hya
      rw [show ⟪a, z⟫ = (1 - ⟪v, y⟫)⁻¹ * ⟪a, y⟫ by simp [z, inner_smul_right],
        inv_mul_le_iff₀ h1y, mul_one]
      linarith
    have h1z : 1 + ⟪v, z⟫ = (1 - ⟪v, y⟫)⁻¹ := by
      rw [show ⟪v, z⟫ = (1 - ⟪v, y⟫)⁻¹ * ⟪v, y⟫ by simp [z, inner_smul_right]]
      field_simp [h1y.ne']; ring
    refine ⟨z, hz_mem, ?_⟩
    rw [polarShiftMap_def, h1z, inv_inv, smul_smul, mul_inv_cancel₀ h1y.ne', one_smul]

/-- Dual image identity: for an origin-interior convex body $K$ and
$-\xi \in \mathrm{int}(K^\circ)$, $\Phi_\xi(K) = (\xi + K^\circ)^\circ$. -/
theorem polarShiftMap_image_coe {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    {ξ : E} (hξ : -ξ ∈ interior (InnerProductSpace.oneSidedPolar (K : Set E))) :
    polarShiftMap ξ '' (K : Set E) =
      InnerProductSpace.oneSidedPolar (ξ +ᵥ InnerProductSpace.oneSidedPolar (K : Set E)) := by
  have h := polarShiftMap_image_oneSidedPolar (A := K.polarBody hK)
    (K.zero_mem_interior_polarBody hK) (by simpa [ConvexBody.coe_polarBody] using hξ)
  rw [K.oneSidedPolar_polarBody hK, ConvexBody.coe_polarBody] at h
  exact h

/-- `polarShiftMap v` is injective on $\{z \in E \mid 1 + \langle v, z\rangle > 0\}$. -/
theorem injOn_polarShiftMap (v : E) :
    InjOn (polarShiftMap v) {z : E | 0 < 1 + ⟪v, z⟫} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have h1 : 0 < 1 + ⟪v, z₁⟫ := hz₁
  have h2 : 0 < 1 + ⟪v, z₂⟫ := hz₂
  have hinner : ⟪v, polarShiftMap v z₁⟫ = ⟪v, polarShiftMap v z₂⟫ :=
    congrArg (fun x ↦ ⟪v, x⟫) hEq
  simp only [polarShiftMap_def, inner_smul_right] at hinner
  have hden_eq : 1 + ⟪v, z₁⟫ = 1 + ⟪v, z₂⟫ := by
    have heq1 : (1 + ⟪v, z₁⟫)⁻¹ * ⟪v, z₁⟫ = 1 - (1 + ⟪v, z₁⟫)⁻¹ := by
      field_simp [h1.ne']; ring
    have heq2 : (1 + ⟪v, z₂⟫)⁻¹ * ⟪v, z₂⟫ = 1 - (1 + ⟪v, z₂⟫)⁻¹ := by
      field_simp [h2.ne']; ring
    rw [heq1, heq2] at hinner
    exact inv_injective (by linarith)
  have hsmul : (1 + ⟪v, z₁⟫)⁻¹ • z₁ = (1 + ⟪v, z₁⟫)⁻¹ • z₂ := by
    simpa [polarShiftMap_def, hden_eq] using hEq
  exact smul_right_injective E (inv_ne_zero h1.ne') hsmul

/-- Exact Fréchet derivative of `polarShiftMap v` at any $z$ with $1 + \langle v, z\rangle \ne 0$:
$D\Phi_v(z)(h) = (1 + \langle v, z\rangle)^{-1} h
- (1 + \langle v, z\rangle)^{-2} \langle v, h\rangle z$. -/
theorem hasFDerivAt_polarShiftMap (v z : E) (hz : 1 + ⟪v, z⟫ ≠ 0) :
    HasFDerivAt (polarShiftMap v)
      ((1 + ⟪v, z⟫)⁻¹ • ContinuousLinearMap.id ℝ E -
        ((1 + ⟪v, z⟫) ^ 2)⁻¹ •
          (ContinuousLinearMap.smulRight (innerSL ℝ v) z)) z := by
  have h1 : HasFDerivAt (fun w : E ↦ 1 + ⟪v, w⟫) (innerSL ℝ v) z :=
    (hasFDerivAt_const_add_iff (1 : ℝ)).mpr (innerSL ℝ v).hasFDerivAt
  have h2 : HasFDerivAt (fun w : E ↦ (1 + ⟪v, w⟫)⁻¹)
      (-((1 + ⟪v, z⟫) ^ 2)⁻¹ • innerSL ℝ v) z :=
    (hasDerivAt_inv hz).comp_hasFDerivAt z h1
  have h3 := h2.smul (hasFDerivAt_id z)
  have heq : polarShiftMap v = fun w ↦ (1 + ⟪v, w⟫)⁻¹ • w := funext fun _ ↦ rfl
  rw [heq]
  refine h3.congr_fderiv ?_
  ext h
  simp [sub_eq_add_neg, add_comm, smul_smul]

end PolarShiftBasic

section PolarShiftDetAndIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact Jacobian determinant of the projective-polarity shift map:
$\det D\Phi_v(z) = (1 + \langle v, z\rangle)^{-(\dim E + 1)}$ whenever
$1 + \langle v, z\rangle \ne 0$. Valid for every finite-dimensional real inner product space $E$
(including $\dim E = 0$). -/
theorem det_fderiv_polarShiftMap (v z : E) (hz : 1 + ⟪v, z⟫ ≠ 0) :
    LinearMap.det (fderiv ℝ (polarShiftMap v) z).toLinearMap =
      (1 + ⟪v, z⟫)⁻¹ ^ (Module.finrank ℝ E + 1) := by
  rw [(hasFDerivAt_polarShiftMap v z hz).fderiv]
  set c : ℝ := 1 + ⟪v, z⟫
  set L : E →ₗ[ℝ] E :=
    (c⁻¹ • ContinuousLinearMap.id ℝ E -
      (c ^ 2)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ v) z).toLinearMap
  by_cases hv : v = 0
  · have hc1 : c = 1 := by simp [c, hv]
    have hL : L = LinearMap.id := by ext h; simp [L, hc1, hv]
    rw [hL, LinearMap.det_id, hc1, inv_one, one_pow]
  · have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hpos_dim : 0 < Module.finrank ℝ E := Module.finrank_pos_iff.mpr ⟨⟨v, 0, hv⟩⟩
    let d : ℕ := Module.finrank ℝ E
    let i0 : Fin d := ⟨0, hpos_dim⟩
    let u0 : E := ‖v‖⁻¹ • v
    have hu0_norm : ‖u0‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm.le), inv_mul_cancel₀ hv_norm.ne']
    let s : Set (Fin d) := {i0}
    have horth : Orthonormal ℝ (s.domRestrict fun _ : Fin d ↦ u0) := by
      rw [orthonormal_iff_ite]
      intro a b
      have hab : a = b := Subtype.ext (a.property.trans b.property.symm)
      subst hab
      simp [hu0_norm]
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin d).symm
    have hb0 : b i0 = u0 := hb i0 rfl
    have hv_eq : v = ‖v‖ • b i0 := by
      rw [hb0, smul_smul, mul_inv_cancel₀ hv_norm.ne', one_smul]
    have hinner_b : ∀ j : Fin d, ⟪v, b j⟫ = if j = i0 then ‖v‖ else 0 := by
      intro j
      conv_lhs => rw [hv_eq]
      rw [inner_smul_left, conj_trivial]
      by_cases hj : j = i0
      · subst hj
        rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 i0]
        simp
      · rw [ite_eq_right hj, b.orthonormal.2 (Ne.symm hj), mul_zero]
    let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b.toBasis b.toBasis L
    have hM_entry : ∀ i j : Fin d, M i j =
        (if i = j then c⁻¹ else 0) -
          (c ^ 2)⁻¹ * (if j = i0 then ‖v‖ else 0) * ⟪b i, z⟫ := by
      intro i j
      rw [show M i j = ⟪b i, L (b j)⟫ by
        simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.coe_toBasis, b.repr_apply_apply]]
      have hLj : L (b j) = c⁻¹ • b j - ((c ^ 2)⁻¹ * ⟪v, b j⟫) • z := by
        simp [L, smul_smul]
      rw [hLj, inner_sub_right, inner_smul_right, inner_smul_right, hinner_b j]
      congr 1
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
        simp
      · rw [ite_eq_right hij, b.orthonormal.2 hij, mul_zero]
    have hlow : M.IsLowerTriangular := by
      intro i j hij
      have hlt : i < j := hij
      have hj_ne0 : j ≠ i0 := by
        intro h; subst h; exact Nat.not_lt_zero i.val hlt
      rw [hM_entry i j, ite_eq_right (ne_of_lt hlt), ite_eq_right hj_ne0]
      ring
    have hdiag0 : M i0 i0 = c⁻¹ ^ 2 := by
      rw [hM_entry i0 i0, ite_eq_left rfl, ite_eq_left rfl]
      have hvz : ‖v‖ * ⟪b i0, z⟫ = ⟪v, z⟫ := by
        conv_rhs => rw [hv_eq]
        rw [inner_smul_left, conj_trivial]
      rw [mul_assoc, hvz, show ⟪v, z⟫ = c - 1 by simp [c]]
      field_simp [hz]; ring
    have hdiag_ne : ∀ i : Fin d, i ≠ i0 → M i i = c⁻¹ := by
      intro i hi
      rw [hM_entry i i, ite_eq_left rfl, ite_eq_right hi]
      ring
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_of_isLowerTriangular M hlow,
      ← Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ M i i) (Finset.mem_univ i0),
      hdiag0, Finset.prod_congr rfl (fun i hi ↦ hdiag_ne i (Finset.mem_erase.mp hi).1),
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
      Fintype.card_fin, ← pow_add, show 2 + (d - 1) = d + 1 by omega]

/-- **Exact Translated Polar Volume Integral Formula**: for a convex body $A \subseteq E$ with
$0 \in \mathrm{int}(A)$ and any shift vector $v$ with $-v \in \mathrm{int}(A)$,
$|(v + A)^\circ| = \int_{A^\circ} (1 + \langle v, z\rangle)^{-(\dim E + 1)}\,\mathrm{d}z$. -/
theorem volumeReal_oneSidedPolar_vadd_eq_integral [MeasurableSpace E] [BorelSpace E]
    (A : ConvexBody E) (hA : (0 : E) ∈ interior (A : Set E)) {v : E}
    (hv : -v ∈ interior (A : Set E)) :
    volume.real (InnerProductSpace.oneSidedPolar (v +ᵥ (A : Set E))) =
      ∫ z in InnerProductSpace.oneSidedPolar (A : Set E),
        (1 + ⟪v, z⟫)⁻¹ ^ (Module.finrank ℝ E + 1) := by
  have hpos := (neg_mem_interior_iff_forall_one_add_inner_pos hA v).mp hv
  have hmeas : MeasurableSet (InnerProductSpace.oneSidedPolar (A : Set E)) :=
    (InnerProductSpace.isClosed_oneSidedPolar _).measurableSet
  have hdiff : ∀ z ∈ InnerProductSpace.oneSidedPolar (A : Set E),
      HasFDerivWithinAt (polarShiftMap v) (fderiv ℝ (polarShiftMap v) z)
        (InnerProductSpace.oneSidedPolar (A : Set E)) z := fun z hz ↦ by
    have hfd := hasFDerivAt_polarShiftMap v z (hpos z hz).ne'
    rw [hfd.fderiv]
    exact hfd.hasFDerivWithinAt
  have hinj : InjOn (polarShiftMap v) (InnerProductSpace.oneSidedPolar (A : Set E)) :=
    (injOn_polarShiftMap v).mono fun z hz ↦ hpos z hz
  have hint := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
    hmeas hdiff hinj (fun _ : E ↦ (1 : ℝ))
  rw [polarShiftMap_image_oneSidedPolar hA hv, setIntegral_const, smul_eq_mul, mul_one] at hint
  rw [hint]
  refine setIntegral_congr_fun hmeas fun z hz ↦ ?_
  have h1z : 0 < 1 + ⟪v, z⟫ := hpos z hz
  have hdet := det_fderiv_polarShiftMap v z h1z.ne'
  change |(fderiv ℝ (polarShiftMap v) z).det| * 1 = _
  rw [mul_one, ContinuousLinearMap.det, hdet, abs_of_pos (pow_pos (inv_pos.mpr h1z) _)]

end PolarShiftDetAndIntegral

end Convex

/-! ### 4. Hausdorff-metric continuity of translation and polarity -/

namespace ConvexBody

section HausdorffContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translation $x \mapsto x + K$ is continuous (in fact isometric) with respect to the Hausdorff
metric on `ConvexBody E`. -/
theorem continuous_vadd_left (K : ConvexBody E) : Continuous (fun x : E ↦ x +ᵥ K) := by
  refine (Isometry.of_dist_eq fun x y ↦ ?_).continuous
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  have hfun : (fun f : StrongDual ℝ E ↦ |(x +ᵥ K).supportFun f - (y +ᵥ K).supportFun f|) =
      fun f : StrongDual ℝ E ↦ |f (x - y)| := by
    funext f
    have hsup (v : E) : (v +ᵥ K).supportFun f = f v + K.supportFun f := by
      refine le_antisymm ((v +ᵥ K).supportFun_le_iff.mpr fun z hz ↦ ?_) ?_
      · rw [show z = v + (-v + z) by abel, map_add]
        exact add_le_add le_rfl (K.apply_le_supportFun f (mem_vadd.mp hz))
      · obtain ⟨z₀, hz₀⟩ := K.exists_mem_supportFace f; rw [mem_supportFace] at hz₀
        calc f v + K.supportFun f = f (v + z₀) := by rw [map_add, hz₀.2]
          _ ≤ (v +ᵥ K).supportFun f :=
            (v +ᵥ K).apply_le_supportFun f (mem_vadd.mpr (by simpa using hz₀.1))
    rw [hsup x, hsup y, map_sub]; congr 1; ring
  rw [hfun]
  have hle : ∀ f ∈ Metric.closedBall (0 : StrongDual ℝ E) 1, |f (x - y)| ≤ ‖x - y‖ :=
    fun f hf ↦ by
      calc |f (x - y)| = ‖f (x - y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖x - y‖ := f.le_opNorm (x - y)
        _ ≤ 1 * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hf) (norm_nonneg _)
        _ = ‖x - y‖ := one_mul _
  have hbdd : BddAbove ((fun f : StrongDual ℝ E ↦ |f (x - y)|) '' Metric.closedBall 0 1) :=
    ⟨‖x - y‖, by rintro _ ⟨f, hf, rfl⟩; exact hle f hf⟩
  refine le_antisymm (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_) ?_
  · rintro _ ⟨f, hf, rfl⟩; exact (hle f hf).trans_eq (dist_eq_norm x y).symm
  · by_cases hxy : x - y = 0
    · rw [show dist x y = 0 by rw [dist_eq_norm, hxy, norm_zero]]
      exact (abs_nonneg _).trans
        (le_csSup hbdd ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
    · let f : StrongDual ℝ E := innerSL ℝ (‖x - y‖⁻¹ • (x - y))
      have hf_norm : ‖f‖ = 1 := by
        rw [show ‖f‖ = ‖‖x - y‖⁻¹ • (x - y)‖ from innerSL_apply_norm ℝ _, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxy)]
      have hf_val : |f (x - y)| = dist x y := by
        rw [dist_eq_norm, show f (x - y) = ‖x - y‖⁻¹ * ⟪x - y, x - y⟫ by
          rw [show f (x - y) = ⟪‖x - y‖⁻¹ • (x - y), x - y⟫ from rfl,
            inner_smul_left, conj_trivial],
          real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxy), one_mul, abs_of_nonneg (norm_nonneg _)]
      exact hf_val ▸ le_csSup hbdd ⟨f, mem_closedBall_zero_iff.mpr hf_norm.le, rfl⟩

/-- The locus $\{K \in \mathrm{ConvexBody}(E) \mid 0 \in \mathrm{int}(K)\}$ of origin-interior
convex bodies is open in the Hausdorff metric. -/
theorem isOpen_zero_mem_interior :
    IsOpen {K : ConvexBody E | (0 : E) ∈ interior (K : Set E)} := by
  rw [Metric.isOpen_iff]; intro K hK
  have := K.finiteDimensional_of_zero_mem_interior hK
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hcb_sub : closedBall (0 : E) _ (half_pos hr).le ≤ K := by
    rw [← SetLike.coe_subset_coe, coe_closedBall]
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  refine ⟨r / 4, by linarith, fun L hLK ↦ ?_⟩
  have hcb_L : Metric.closedBall (0 : E) (r / 4) ⊆ (L : Set E) := by
    rw [← coe_closedBall (0 : E) _ (by linarith : (0 : ℝ) ≤ r / 4),
      coe_subset_iff_forall_supportFun_le]
    intro f
    by_cases hf : f = 0; · simp [hf]
    · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
      let g : StrongDual ℝ E := ‖f‖⁻¹ • f
      have hg_norm : ‖g‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn.le), inv_mul_cancel₀ hfn.ne']
      have hK_sup : r / 2 ≤ K.supportFun g := by
        simpa [supportFun_closedBall, hg_norm] using le_iff_forall_supportFun_le.mp hcb_sub g
      have hL_sup : r / 4 ≤ L.supportFun g := by
        have hlt : dist L K < r / 4 := hLK
        linarith [(abs_sub_le_iff.mp (abs_supportFun_sub_le_dist L K hg_norm.le)).2]
      rw [show f = ‖f‖ • g by simp [g, smul_smul, mul_inv_cancel₀ hfn.ne'],
        supportFun_smul_of_nonneg _ g hfn.le, supportFun_smul_of_nonneg _ g hfn.le,
        supportFun_closedBall, map_zero, zero_add, hg_norm, mul_one]
      exact mul_le_mul_of_nonneg_left hL_sup hfn.le
  exact interior_mono hcb_L
    (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (by linarith)))

/-- Polarity $K \mapsto K^\circ$ is continuous in the Hausdorff metric on the open subtype
`{K : ConvexBody E // (0 : E) ∈ interior (K : Set E)}`. -/
theorem continuous_polarBody_subtype :
    Continuous
      (fun K : {K : ConvexBody E // (0 : E) ∈ interior (K : Set E)} ↦
        (⟨K.val.polarBody K.property, K.val.zero_mem_interior_polarBody K.property⟩ :
          {K : ConvexBody E // (0 : E) ∈ interior (K : Set E)})) := by
  rw [Metric.continuous_iff]; intro K ε hε
  have := K.val.finiteDimensional_of_zero_mem_interior K.property
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp K.property)
  set r0 : ℝ := r / 2; have hr0 : 0 < r0 := half_pos hr
  have hK_low : Metric.closedBall (0 : E) r0 ⊆ (K.val : Set E) :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hK_sup_low : ∀ f : StrongDual ℝ E, ‖f‖ = 1 → r0 ≤ K.val.supportFun f := fun f hf ↦ by
    have hle : closedBall (0 : E) _ hr0.le ≤ K.val := by
      rw [← SetLike.coe_subset_coe, coe_closedBall]; exact hK_low
    simpa [supportFun_closedBall, hf] using le_iff_forall_supportFun_le.mp hle f
  have hKpol_sub : (K.val.polarBody K.property : Set E) ⊆ Metric.closedBall (0 : E) r0⁻¹ := by
    rw [coe_polarBody, ← InnerProductSpace.oneSidedPolar_closedBall hr0]
    exact InnerProductSpace.oneSidedPolar_antitone hK_low
  set η : ℝ := min (r0 / 2) (ε * r0 ^ 2 / (2 * (2 + ε * r0)))
  have hη_pos : 0 < η := lt_min (half_pos hr0) (by positivity)
  refine ⟨η, hη_pos, fun L hLK ↦ ?_⟩
  have hdist_LK : dist L.val K.val < η := hLK
  have hη_lt_r0 : η < r0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0)
  have hratio_pos : 0 < 1 - η / r0 := by rw [sub_pos, div_lt_one hr0]; exact hη_lt_r0
  have hsand : ∀ f : StrongDual ℝ E,
      (1 - η / r0) * K.val.supportFun f ≤ L.val.supportFun f ∧
        L.val.supportFun f ≤ (1 + η / r0) * K.val.supportFun f := by
    intro f
    by_cases hf : f = 0; · simp [hf]
    · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
      let g : StrongDual ℝ E := ‖f‖⁻¹ • f
      have hg_norm : ‖g‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn.le), inv_mul_cancel₀ hfn.ne']
      have hdiff := (abs_supportFun_sub_le_dist L.val K.val hg_norm.le).trans hdist_LK.le
      have hη_le : η ≤ (η / r0) * K.val.supportFun g := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
        exact mul_le_mul_of_nonneg_left (hK_sup_low g hg_norm) hη_pos.le
      rw [show f = ‖f‖ • g by simp [g, smul_smul, mul_inv_cancel₀ hfn.ne'],
        supportFun_smul_of_nonneg _ g hfn.le, supportFun_smul_of_nonneg _ g hfn.le]
      constructor <;> nlinarith [(abs_sub_le_iff.mp hdiff).1, (abs_sub_le_iff.mp hdiff).2]
  have hpol_low : (1 + η / r0)⁻¹ • K.val.polarBody K.property ≤ L.val.polarBody L.property := by
    rw [← SetLike.coe_subset_coe, coe_smul, coe_polarBody, coe_polarBody,
      ← InnerProductSpace.oneSidedPolar_smul (by positivity : 0 < 1 + η / r0)]
    refine InnerProductSpace.oneSidedPolar_antitone ?_
    rw [← coe_smul, coe_subset_iff_forall_supportFun_le]
    intro f; rw [supportFun_smul_eq_mul_of_nonneg (by positivity)]; exact (hsand f).2
  have hpol_high : L.val.polarBody L.property ≤ (1 - η / r0)⁻¹ • K.val.polarBody K.property := by
    rw [← SetLike.coe_subset_coe, coe_smul, coe_polarBody, coe_polarBody,
      ← InnerProductSpace.oneSidedPolar_smul hratio_pos]
    refine InnerProductSpace.oneSidedPolar_antitone ?_
    rw [← coe_smul, coe_subset_iff_forall_supportFun_le]
    intro f; rw [supportFun_smul_eq_mul_of_nonneg hratio_pos.le]; exact (hsand f).1
  change dist (L.val.polarBody L.property) (K.val.polarBody K.property) < ε
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  have hbound_val : ((1 - η / r0)⁻¹ - 1) * r0⁻¹ < ε := by
    have hη_le1 : η ≤ r0 / 2 := min_le_left _ _
    have hη_le2 : η ≤ ε * r0 ^ 2 / (2 * (2 + ε * r0)) := min_le_right _ _
    rw [show ((1 - η / r0)⁻¹ - 1) * r0⁻¹ = η / (r0 * (r0 - η)) by
      have hsub_ne : r0 - η ≠ 0 := by linarith
      field_simp [hr0.ne', hratio_pos.ne', hsub_ne]; ring]
    refine lt_of_le_of_lt
      (div_le_div_of_nonneg_left hη_pos.le (by positivity) (by nlinarith : r0 ^ 2 / 2 ≤ _)) ?_
    rw [div_lt_iff₀ (by positivity)]
    have h6 := (le_div_iff₀ (by positivity : 0 < 2 * (2 + ε * r0))).mp hη_le2
    nlinarith
  refine lt_of_le_of_lt (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_)
    hbound_val
  rintro _ ⟨f, hf, rfl⟩
  have hKpol_f_nn : 0 ≤ (K.val.polarBody K.property).supportFun f := by
    simpa using (K.val.polarBody K.property).apply_le_supportFun f
        (K.val.zero_mem_polarBody K.property)
  have hKpol_f_le : (K.val.polarBody K.property).supportFun f ≤ r0⁻¹ :=
    (K.val.polarBody K.property).supportFun_le_iff.mpr fun z hz ↦ by
      calc f z ≤ ‖f z‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
        _ ≤ 1 * r0⁻¹ := mul_le_mul (mem_closedBall_zero_iff.mp hf)
            (mem_closedBall_zero_iff.mp (hKpol_sub hz)) (norm_nonneg z) zero_le_one
        _ = r0⁻¹ := one_mul _
  have hL_le : (L.val.polarBody L.property).supportFun f ≤
      (1 - η / r0)⁻¹ * (K.val.polarBody K.property).supportFun f := by
    have h1 := le_iff_forall_supportFun_le.mp hpol_high f
    rwa [supportFun_smul_eq_mul_of_nonneg (inv_nonneg.mpr hratio_pos.le)] at h1
  have hL_ge : (1 + η / r0)⁻¹ * (K.val.polarBody K.property).supportFun f ≤
      (L.val.polarBody L.property).supportFun f := by
    have h1 := le_iff_forall_supportFun_le.mp hpol_low f
    rwa [supportFun_smul_eq_mul_of_nonneg (inv_nonneg.mpr (by positivity))] at h1
  have hsym : 1 - (1 + η / r0)⁻¹ ≤ (1 - η / r0)⁻¹ - 1 := by
    have h1 : 0 < 1 + η / r0 := by positivity
    rw [show 1 - (1 + η / r0)⁻¹ = (η / r0) / (1 + η / r0) by field_simp [h1.ne']; ring,
      show (1 - η / r0)⁻¹ - 1 = (η / r0) / (1 - η / r0) by field_simp [hratio_pos.ne']; ring]
    exact div_le_div_of_nonneg_left (by positivity) hratio_pos (by linarith [div_pos hη_pos hr0])
  have hcoeff_nn : 0 ≤ (1 - η / r0)⁻¹ - 1 := by
    have := (one_le_inv₀ hratio_pos).mpr (by linarith [div_pos hη_pos hr0])
    linarith
  rw [abs_sub_le_iff]
  exact ⟨by nlinarith, by nlinarith⟩

end HausdorffContinuity

end ConvexBody

/-! ### 5. Concrete non-vacuity witness on `ℝ` -/

namespace Convex

/-- Non-vacuity witness on $\mathbb{R}$: the unit interval $\overline{B}(0, 1) = [-1, 1]$ has
polar volume product $P([-1, 1]) = 2 \cdot 2 = 4$. -/
theorem polarVolumeProduct_closedBall_real_one :
    polarVolumeProduct (Metric.closedBall (0 : ℝ) 1) = 4 := by
  rw [polarVolumeProduct_def, InnerProductSpace.oneSidedPolar_closedBall zero_lt_one, inv_one,
    Measure.real, Real.volume_closedBall]
  norm_num

end Convex
