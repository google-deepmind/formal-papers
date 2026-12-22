module

public import PaperLib.Geometry.Convex.MinkowskiNorm
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Convex.Tomography.Basic
public import TauCeti.Analysis.Normed.Module.BanachMazur

import PaperLib.Analysis.BanachLocalTheory.BanachMazur
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# Origin-Centered Ellipsoids, Geometric Banach–Mazur Distance, and Subgroup Ellipsoid Averaging

This module develops origin-centered ellipsoids, the geometric Banach–Mazur distance between convex
bodies, equivalence with `TauCeti.banachMazurDist` on `Convex.MinkowskiNormedSpace`, polarity
invariance, ellipsoid sandwich characterizations, and Haar averaging over closed orthogonal
subgroups:

- **Origin-centered ellipsoids (`ConvexBody.IsOriginEllipsoid`)**: images of the Euclidean closed
  unit ball under continuous linear equivalences on finite-dimensional real inner product spaces,
  closed balls of positive radius, interiority of `0`, central symmetry, closure under positive
  dilations, continuous linear equivalences, and polarity, and the self-adjoint positive-definite
  quadratic-form characterization
  (`ConvexBody.isOriginEllipsoid_iff_exists_isSelfAdjoint_innerSupportFun`).
- **Geometric Banach–Mazur distance (`ConvexBody.banachMazurDist`)**: infimal sandwich factor
  $a \ge 1$ over $T \in \mathrm{GL}(E)$ with $L \subseteq T(K) \subseteq a L$, reflexivity,
  symmetry, multiplicative triangle inequality, equality with `TauCeti.banachMazurDist`
  (`ConvexBody.banachMazurDist_eq_tauCeti`), polarity invariance
  (`ConvexBody.banachMazurDist_polarBody`), ellipsoid sandwich formula
  (`ConvexBody.banachMazurDist_closedBall_eq_sInf_ellipsoid`), ellipsoid characterization at
  distance `1`, and John's $\sqrt{\dim E}$ bound.
- **Orthogonal subgroup ellipsoid averaging
  (`ConvexBody.exists_groupInvariant_ellipsoid_sandwich`)**: Haar averaging of the quadratic form
  replaces any sandwich $\mathcal{E} \le K \le a \mathcal{E}$ ($a > 0$) of a $G$-invariant body $K$
  over a closed subgroup $G \le O(E)$ by a $G$-invariant ellipsoid $\overline{\mathcal{E}}$.
- **Planar witnesses**: $d_{\mathrm{BM}}(B_2^2, B_2^2) = 1$,
  $d_{\mathrm{BM}}([-1, 1]^2, B_2^2) = \sqrt{2} > 1$, and non-ellipsoidality of $[-1, 1]^2$.

## Main declarations

- `ConvexBody.IsOriginEllipsoid`, `ConvexBody.isOriginEllipsoid_closedBall`,
  `ConvexBody.IsOriginEllipsoid.zero_mem_interior`,
  `ConvexBody.IsOriginEllipsoid.isCenteredSymmetricConvexBody`,
  `ConvexBody.IsOriginEllipsoid.smul_pos`, `ConvexBody.IsOriginEllipsoid.map_equiv`,
  `ConvexBody.IsOriginEllipsoid.polarBody`,
  `ConvexBody.exists_isOriginEllipsoid_innerSupportFun_eq_sqrt`,
  `ConvexBody.isOriginEllipsoid_iff_exists_isSelfAdjoint_innerSupportFun`.
- `ConvexBody.banachMazurSet`, `ConvexBody.banachMazurDist`,
  `ConvexBody.bddBelow_banachMazurSet`, `ConvexBody.nonempty_banachMazurSet`,
  `ConvexBody.one_le_banachMazurDist`, `ConvexBody.banachMazurDist_self`,
  `ConvexBody.banachMazurDist_comm`, `ConvexBody.banachMazurDist_le_of_sandwich`,
  `ConvexBody.le_banachMazurDist_iff`, `ConvexBody.banachMazurDist_triangle`,
  `ConvexBody.banachMazurDist_eq_tauCeti`, `ConvexBody.banachMazurDist_polarBody`,
  `ConvexBody.banachMazurDist_closedBall_eq_sInf_ellipsoid`,
  `ConvexBody.banachMazurDist_closedBall_eq_one_iff_isOriginEllipsoid`,
  `ConvexBody.banachMazurDist_closedBall_le_sqrt_finrank`.
- `ConvexBody.exists_groupInvariant_ellipsoid_sandwich`,
  `ConvexBody.banachMazurDist_closedBall_eq_sInf_groupInvariant_ellipsoid`.
- `ConvexBody.banachMazurDist_unitBall_euclideanFinTwo_self`,
  `ConvexBody.isCenteredSymmetricConvexBody_unitSquareEuclideanFinTwo`,
  `ConvexBody.banachMazurDist_unitSquareEuclideanFinTwo_closedBall`,
  `ConvexBody.one_lt_banachMazurDist_unitSquareEuclideanFinTwo_closedBall`,
  `ConvexBody.not_isOriginEllipsoid_unitSquareEuclideanFinTwo`.

## References

* Dmitry Ryabogin, Artem Zvavitch, *Zonoids whose polars are zonoids: the Banach--Mazur distance
  need not tend to one*, arXiv:2609.10852 (2026) (source licensed under CC BY 4.0).
-/

public section

open InnerProductSpace MeasureTheory Metric Module Set
open scoped Convex ENNReal Pointwise RealInnerProductSpace Topology

namespace ConvexBody

/-! ### Private analytic and linear-algebraic helpers -/

private noncomputable def scaleCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) : E ≃L[ℝ] E :=
  Units.mk0 c hc • ContinuousLinearEquiv.refl ℝ E

@[simp]
private lemma scaleCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (x : E) : scaleCLE hc x = c • x := rfl

private lemma isCenteredSymmetric_coe_closedBall_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Convex.IsCenteredSymmetricConvexBody (closedBall (0 : E) 1 zero_le_one : Set E) := by
  rw [coe_closedBall]; exact Convex.isCenteredSymmetricConvexBody_closedBall zero_lt_one

private lemma innerSupportFun_closedBall_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 ≤ r) (u : E) :
    (closedBall (0 : E) _ hr).innerSupportFun u = r * ‖u‖ := by
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall, map_zero, zero_add,
    LinearIsometryEquiv.norm_map]

private lemma innerSupportFun_smul_of_nonneg_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) (u : E) :
    (c • K).innerSupportFun u = c * K.innerSupportFun u := by
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_smul_eq_mul_of_nonneg hc,
    ← innerSupportFun_eq_supportFun_toDual]

private lemma sum_smul_rankOne_apply_basis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E) (w : ι → ℝ) (j : ι) :
    (∑ i, w i • rankOne ℝ (b i) (b i)) (b j) = w j • b j := by
  simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply]
  rw [Finset.sum_eq_single j]
  · simp [b.orthonormal.1 j]
  · intro i _ hij; simp [b.orthonormal.2 hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private def linearIsometryEquivOfNormLeOneIff {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (e : X ≃ₗ[ℝ] Z)
    (h : ∀ x : X, ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1) : X ≃ₗᵢ[ℝ] Z where
  toLinearEquiv := e
  norm_map' x := by
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hex_pos : 0 < ‖e x‖ := norm_pos_iff.mpr (e.map_ne_zero_iff.mpr hx)
      refine le_antisymm ?_ ?_
      · have h1 : ‖e (‖x‖⁻¹ • x)‖ ≤ 1 := (h (‖x‖⁻¹ • x)).mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
            inv_mul_cancel₀ hx_pos.ne'])
        rwa [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_le_one₀ hx_pos] at h1
      · have h2 : ‖‖e x‖⁻¹ • x‖ ≤ 1 := (h (‖e x‖⁻¹ • x)).mp (by
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hex_pos.le),
            inv_mul_cancel₀ hex_pos.ne'])
        rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hex_pos.le),
          inv_mul_le_one₀ hex_pos] at h2

/-! ### Origin-centered ellipsoids (`ConvexBody.IsOriginEllipsoid`) -/

section OriginEllipsoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A convex body $\mathcal{E} \subseteq E$ in a finite-dimensional real inner product space is an
*origin-centered ellipsoid* if it is the image of the closed Euclidean unit ball
$\overline{B}(0, 1)$ under a continuous linear equivalence $T \colon E \simeq_L E$. -/
def IsOriginEllipsoid (ℰ : ConvexBody E) : Prop :=
  ∃ T : E ≃L[ℝ] E, ℰ = (closedBall (0 : E) 1 zero_le_one).map (T : E →L[ℝ] E)

/-- Definitional unfolding of `ConvexBody.IsOriginEllipsoid`. -/
theorem isOriginEllipsoid_def (ℰ : ConvexBody E) : ℰ.IsOriginEllipsoid ↔
    ∃ T : E ≃L[ℝ] E, ℰ = (closedBall (0 : E) 1 zero_le_one).map (T : E →L[ℝ] E) := Iff.rfl

/-- Characterization of `ConvexBody.IsOriginEllipsoid` via continuous linear equivalences. -/
@[simp, grind =]
theorem isOriginEllipsoid_iff {ℰ : ConvexBody E} : ℰ.IsOriginEllipsoid ↔
    ∃ T : E ≃L[ℝ] E, ℰ = (closedBall (0 : E) 1 zero_le_one).map (T : E →L[ℝ] E) := Iff.rfl

/-- The closed Euclidean unit ball $\overline{B}(0, 1)$ is an origin-centered ellipsoid. -/
theorem isOriginEllipsoid_closedBall_one : (closedBall (0 : E) 1 zero_le_one).IsOriginEllipsoid :=
  ⟨ContinuousLinearEquiv.refl ℝ E, (map_id _).symm⟩

/-- Every Euclidean closed ball $\overline{B}(0, r)$ ($r > 0$) is an origin-centered ellipsoid. -/
theorem isOriginEllipsoid_closedBall {r : ℝ} (hr : 0 < r) :
    (closedBall (0 : E) _ hr.le).IsOriginEllipsoid := by
  refine ⟨scaleCLE hr.ne', ConvexBody.ext ?_⟩; ext x
  simp only [coe_closedBall, mem_closedBall_zero_iff, coe_map, mem_image,
    ContinuousLinearEquiv.coe_coe, scaleCLE_apply]
  refine ⟨fun hx ↦ ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
  · rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_one₀ hr]
  · rw [← hxy, norm_smul, Real.norm_of_nonneg hr.le]; exact mul_le_of_le_one_right hr.le hy

/-- Every origin-centered ellipsoid contains the origin in its interior. -/
theorem IsOriginEllipsoid.zero_mem_interior {ℰ : ConvexBody E} (hℰ : ℰ.IsOriginEllipsoid) :
    (0 : E) ∈ interior (ℰ : Set E) :=
  let ⟨T, hT⟩ := hℰ
  hT ▸ PaperLib.ConvexBody.zero_mem_interior_map_continuousLinearEquiv T
    (zero_mem_interior_closedBall zero_lt_one)

/-- Every origin-centered ellipsoid is invariant under negation. -/
theorem IsOriginEllipsoid.neg_mem {ℰ : ConvexBody E} (hℰ : ℰ.IsOriginEllipsoid) {x : E}
    (hx : x ∈ ℰ) : -x ∈ ℰ := by
  obtain ⟨T, rfl⟩ := hℰ; rcases mem_map.mp hx with ⟨y, hy, rfl⟩
  exact mem_map.mpr ⟨-y, by simpa [mem_closedBall, dist_zero_right] using hy, map_neg T y⟩

/-- Every origin-centered ellipsoid is an origin-symmetric convex body. -/
theorem IsOriginEllipsoid.isOriginSymmetric {ℰ : ConvexBody E} (hℰ : ℰ.IsOriginEllipsoid) :
    ℰ.IsOriginSymmetric := isOriginSymmetric_iff.mpr fun _ hx ↦ hℰ.neg_mem hx

/-- Every origin-centered ellipsoid satisfies `Convex.IsCenteredSymmetricConvexBody`. -/
theorem IsOriginEllipsoid.isCenteredSymmetricConvexBody {ℰ : ConvexBody E}
    (hℰ : ℰ.IsOriginEllipsoid) : Convex.IsCenteredSymmetricConvexBody (ℰ : Set E) :=
  (Convex.isCenteredSymmetricConvexBody_iff _).mpr
    ⟨ℰ.convex, ℰ.isClosed, ℰ.isBounded, hℰ.zero_mem_interior, fun _ hx ↦ hℰ.neg_mem hx⟩

/-- Positive scalar dilations preserve `ConvexBody.IsOriginEllipsoid`. -/
theorem IsOriginEllipsoid.smul_pos {ℰ : ConvexBody E} (hℰ : ℰ.IsOriginEllipsoid) {c : ℝ}
    (hc : 0 < c) : (c • ℰ).IsOriginEllipsoid := by
  obtain ⟨T, rfl⟩ := hℰ; refine ⟨T.trans (scaleCLE hc.ne'), ConvexBody.ext ?_⟩
  ext x; rw [coe_smul, coe_map, coe_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨T y, ⟨y, hy, rfl⟩, rfl⟩

/-- Continuous linear equivalences preserve `ConvexBody.IsOriginEllipsoid`. -/
theorem IsOriginEllipsoid.map_equiv {ℰ : ConvexBody E} (hℰ : ℰ.IsOriginEllipsoid)
    (S : E ≃L[ℝ] E) : (ℰ.map (S : E →L[ℝ] E)).IsOriginEllipsoid :=
  let ⟨T, hT⟩ := hℰ; ⟨T.trans S, hT ▸ (map_comp _ _ _).symm⟩

/-- Mapping by a continuous linear equivalence preserves `ConvexBody.IsOriginEllipsoid` in both
directions. -/
@[grind =]
theorem isOriginEllipsoid_map_equiv_iff {ℰ : ConvexBody E} (S : E ≃L[ℝ] E) :
    (ℰ.map (S : E →L[ℝ] E)).IsOriginEllipsoid ↔ ℰ.IsOriginEllipsoid :=
  ⟨fun h ↦ by simpa [← map_comp, S.coe_symm_comp_coe] using h.map_equiv S.symm,
    fun h ↦ h.map_equiv S⟩

/-- Polarity preserves `ConvexBody.IsOriginEllipsoid`: the polar body of any origin-centered
ellipsoid is again an origin-centered ellipsoid. -/
theorem IsOriginEllipsoid.polarBody {ℰ : ConvexBody E} (hℰ : ℰ.IsOriginEllipsoid)
    (h0 : (0 : E) ∈ interior (ℰ : Set E)) : (ℰ.polarBody h0).IsOriginEllipsoid := by
  obtain ⟨T, hT⟩ := hℰ; subst hT
  have hpol : ((closedBall (0 : E) 1 zero_le_one).map (T : E →L[ℝ] E)).polarBody h0 =
      ((closedBall (0 : E) 1 zero_le_one).polarBody
        (zero_mem_interior_closedBall zero_lt_one)).map (T.symm.adjointEquiv : E →L[ℝ] E) := by
    rw [T.symm.coe_adjointEquiv]
    exact PaperLib.ConvexBody.polarBody_map_continuousLinearEquiv T
      (closedBall (0 : E) 1 zero_le_one) (zero_mem_interior_closedBall zero_lt_one)
  rw [hpol, polarBody_closedBall zero_lt_one,
    show closedBall (0 : E) _ (inv_nonneg.mpr zero_le_one) = closedBall (0 : E) 1 zero_le_one from
      ConvexBody.ext (by simp [coe_closedBall])]
  exact isOriginEllipsoid_closedBall_one.map_equiv T.symm.adjointEquiv

/-- Every self-adjoint strictly positive-definite operator $A \colon E \to_L E$ realizes the
squared inner support function of an origin-centered ellipsoid: there exists an origin-centered
ellipsoid $\mathcal{E}$ with $H_{\mathcal{E}}(u) = \sqrt{\langle A u, u \rangle}$ for all
$u \in E$. -/
theorem exists_isOriginEllipsoid_innerSupportFun_eq_sqrt {A : E →L[ℝ] E}
    (hA_sa : IsSelfAdjoint A) (hA_pos : ∀ u ≠ 0, 0 < ⟪A u, u⟫_ℝ) :
    ∃ ℰ : ConvexBody E, ℰ.IsOriginEllipsoid ∧ ∀ u : E, ℰ.innerSupportFun u = √⟪A u, u⟫_ℝ := by
  have hA_symm : (A : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA_sa
  let b := hA_symm.eigenvectorBasis rfl
  let lam := hA_symm.eigenvalues rfl
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by
    have hbi_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hbi_ne : b i ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hbi_norm; exact zero_ne_one hbi_norm
    have hpos := hA_pos (b i) hbi_ne
    have hAb : A (b i) = lam i • b i := hA_symm.apply_eigenvectorBasis rfl i
    rw [hAb, real_inner_smul_left, real_inner_self_eq_norm_sq, hbi_norm, one_pow, mul_one] at hpos
    exact hpos
  let μ : Fin (finrank ℝ E) → ℝ := fun i ↦ √(lam i)
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ Real.sqrt_pos.mpr (hlam_pos i)
  let Bclm : E →L[ℝ] E := ∑ i, μ i • rankOne ℝ (b i) (b i)
  let Binv : E →L[ℝ] E := ∑ i, (μ i)⁻¹ • rankOne ℝ (b i) (b i)
  have hB_b (j) : Bclm (b j) = μ j • b j := sum_smul_rankOne_apply_basis b μ j
  have hBinv_b (j) : Binv (b j) = (μ j)⁻¹ • b j :=
    sum_smul_rankOne_apply_basis b (fun i ↦ (μ i)⁻¹) j
  have hcomp₁ : Binv.comp Bclm = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.coe_injective <| b.toBasis.ext fun j ↦ by
      simp [hB_b j, hBinv_b j, smul_smul, mul_inv_cancel₀ (hμ_pos j).ne']
  have hcomp₂ : Bclm.comp Binv = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.coe_injective <| b.toBasis.ext fun j ↦ by
      simp [hBinv_b j, hB_b j, smul_smul, inv_mul_cancel₀ (hμ_pos j).ne']
  have hB_sq : Bclm.comp Bclm = A :=
    ContinuousLinearMap.coe_injective <| b.toBasis.ext fun j ↦ by
      have hAb : A (b j) = lam j • b j := hA_symm.apply_eigenvectorBasis rfl j
      simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
        OrthonormalBasis.coe_toBasis, hB_b j, map_smul, smul_smul, hAb]
      rw [Real.mul_self_sqrt (hlam_pos j).le]
  have hB_symm : (Bclm : E →ₗ[ℝ] E).IsSymmetric := fun x y ↦ by
    simp only [Bclm, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.coe_coe, rankOne_apply, inner_sum, sum_inner, real_inner_smul_left,
      real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) x]; ring
  have hB_adj : Bclm.adjoint = Bclm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hB_symm
  let B : E ≃L[ℝ] E := ContinuousLinearEquiv.ofContinuousLinearMap Bclm Binv hcomp₂ hcomp₁
  refine ⟨(closedBall (0 : E) 1 zero_le_one).map (B : E →L[ℝ] E), ⟨B, rfl⟩, fun u ↦ ?_⟩
  rw [PaperLib.ConvexBody.innerSupportFun_map_continuousLinearEquiv B,
    innerSupportFun_closedBall_zero zero_le_one, one_mul,
    show (B : E →L[ℝ] E) = Bclm from rfl, hB_adj]
  have hAu : ⟪A u, u⟫_ℝ = ‖Bclm u‖ ^ 2 := by
    calc ⟪A u, u⟫_ℝ = ⟪Bclm (Bclm u), u⟫_ℝ := by rw [← hB_sq]; rfl
      _ = ⟪Bclm u, Bclm.adjoint u⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right Bclm _ u).symm
      _ = ‖Bclm u‖ ^ 2 := by rw [hB_adj, real_inner_self_eq_norm_sq]
  rw [hAu, Real.sqrt_sq (norm_nonneg _)]

/-- **Quadratic-Form Characterization of Origin-Centered Ellipsoids**: a convex body
$\mathcal{E} \subseteq E$ in a finite-dimensional real inner product space is an origin-centered
ellipsoid if and only if there exists a self-adjoint strictly positive-definite continuous linear
operator $A \colon E \to_L E$ such that $H_{\mathcal{E}}(u) = \sqrt{\langle A u, u \rangle}$ for
every $u \in E$. -/
theorem isOriginEllipsoid_iff_exists_isSelfAdjoint_innerSupportFun {ℰ : ConvexBody E} :
    ℰ.IsOriginEllipsoid ↔
      ∃ A : E →L[ℝ] E, IsSelfAdjoint A ∧ (∀ u ≠ 0, 0 < ⟪A u, u⟫_ℝ) ∧
        ∀ u : E, ℰ.innerSupportFun u = √⟪A u, u⟫_ℝ := by
  constructor
  · rintro ⟨T, rfl⟩
    let A : E →L[ℝ] E := (T : E →L[ℝ] E).comp (T : E →L[ℝ] E).adjoint
    have hAu (u : E) : ⟪A u, u⟫_ℝ = ‖(T : E →L[ℝ] E).adjoint u‖ ^ 2 := by
      calc ⟪(T : E →L[ℝ] E) ((T : E →L[ℝ] E).adjoint u), u⟫_ℝ
          = ⟪(T : E →L[ℝ] E).adjoint u, (T : E →L[ℝ] E).adjoint u⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_right (T : E →L[ℝ] E) _ u).symm
        _ = ‖(T : E →L[ℝ] E).adjoint u‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hA_sa : IsSelfAdjoint A := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
      change ⟪(T : E →L[ℝ] E) ((T : E →L[ℝ] E).adjoint x), y⟫_ℝ =
        ⟪x, (T : E →L[ℝ] E) ((T : E →L[ℝ] E).adjoint y)⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_right (T : E →L[ℝ] E),
        ContinuousLinearMap.adjoint_inner_left (T : E →L[ℝ] E)]
    have hA_pos : ∀ u ≠ 0, 0 < ⟪A u, u⟫_ℝ := fun u hu ↦ by
      rw [hAu]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦
        hu (T.adjointEquiv.map_eq_zero_iff.mp ((T.adjointEquiv_apply u).trans h0)))
    refine ⟨A, hA_sa, hA_pos, fun u ↦ ?_⟩
    rw [PaperLib.ConvexBody.innerSupportFun_map_continuousLinearEquiv T,
      innerSupportFun_closedBall_zero zero_le_one, one_mul, hAu, Real.sqrt_sq (norm_nonneg _)]
  · rintro ⟨A, hA_sa, hA_pos, hℰ⟩
    obtain ⟨ℰ', hℰ', hℰ'_sup⟩ := exists_isOriginEllipsoid_innerSupportFun_eq_sqrt hA_sa hA_pos
    have heq : ℰ = ℰ' := le_antisymm
      (PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le.mpr fun u ↦ by
        rw [hℰ u, hℰ'_sup u])
      (PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le.mpr fun u ↦ by
        rw [hℰ u, hℰ'_sup u])
    exact heq ▸ hℰ'

end OriginEllipsoid

/-! ### Geometric Banach–Mazur distance (`ConvexBody.banachMazurDist`) -/

section BanachMazurNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of admissible sandwich factors $a \ge 1$ between convex bodies $K, L \subseteq E$ for
which $L \subseteq T(K) \subseteq a L$ for some continuous linear equivalence
$T \colon E \simeq_L E$. -/
def banachMazurSet (K L : ConvexBody E) : Set ℝ :=
  {a : ℝ | 1 ≤ a ∧ ∃ T : E ≃L[ℝ] E,
    (L : Set E) ⊆ T '' (K : Set E) ∧ T '' (K : Set E) ⊆ a • (L : Set E)}

/-- Definitional unfolding of `ConvexBody.banachMazurSet`. -/
theorem banachMazurSet_def (K L : ConvexBody E) :
    K.banachMazurSet L = {a : ℝ | 1 ≤ a ∧ ∃ T : E ≃L[ℝ] E,
      (L : Set E) ⊆ T '' (K : Set E) ∧ T '' (K : Set E) ⊆ a • (L : Set E)} := (rfl)

/-- Membership criterion for `ConvexBody.banachMazurSet`. -/
@[simp, grind =]
theorem mem_banachMazurSet_iff {K L : ConvexBody E} {a : ℝ} :
    a ∈ K.banachMazurSet L ↔ 1 ≤ a ∧ ∃ T : E ≃L[ℝ] E,
      (L : Set E) ⊆ T '' (K : Set E) ∧ T '' (K : Set E) ⊆ a • (L : Set E) := Iff.rfl

/-- The geometric **Banach–Mazur distance** between convex bodies $K, L \subseteq E$:
$d_{\mathrm{BM}}(K, L) = \inf \{ a \ge 1 \mid \exists T \in \mathrm{GL}(E),\;
L \subseteq T(K) \subseteq a L \}$. -/
noncomputable def banachMazurDist (K L : ConvexBody E) : ℝ :=
  sInf {a : ℝ | 1 ≤ a ∧ ∃ T : E ≃L[ℝ] E,
    (L : Set E) ⊆ T '' (K : Set E) ∧ T '' (K : Set E) ⊆ a • (L : Set E)}

/-- Definitional unfolding of `ConvexBody.banachMazurDist`. -/
theorem banachMazurDist_def (K L : ConvexBody E) :
    K.banachMazurDist L = sInf {a : ℝ | 1 ≤ a ∧ ∃ T : E ≃L[ℝ] E,
      (L : Set E) ⊆ T '' (K : Set E) ∧ T '' (K : Set E) ⊆ a • (L : Set E)} := (rfl)

/-- Every `ConvexBody.banachMazurSet K L` is bounded below by `1`. -/
theorem bddBelow_banachMazurSet (K L : ConvexBody E) :
    BddBelow (K.banachMazurSet L) := ⟨1, fun _ ha ↦ ha.1⟩

private lemma nonempty_banachMazurSet_of_zero_mem_interior {K L : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E)) :
    (K.banachMazurSet L).Nonempty := by
  obtain ⟨rK, hrK_pos, hrK_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  obtain ⟨rL, hrL_pos, hrL_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hL)
  obtain ⟨RK, hRK_pos, hRK_le⟩ := K.isBounded.exists_pos_norm_le
  obtain ⟨RL, hRL_pos, hRL_le⟩ := L.isBounded.exists_pos_norm_le
  let c : ℝ := RL / rK
  have hc_pos : 0 < c := div_pos hRL_pos hrK_pos
  let a : ℝ := max 1 (c * RK / rL)
  have ha_pos : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨a, le_max_left _ _, scaleCLE hc_pos.ne', fun y hy ↦ ?_, ?_⟩
  · refine ⟨c⁻¹ • y, hrK_sub ?_, smul_inv_smul₀ hc_pos.ne' y⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
    calc c⁻¹ * ‖y‖ ≤ c⁻¹ * RL := mul_le_mul_of_nonneg_left (hRL_le y hy) (inv_nonneg.mpr hc_pos.le)
      _ = rK := by dsimp [c]; field_simp [hRL_pos.ne', hrK_pos.ne']
  · rintro _ ⟨x, hx, rfl⟩; rw [scaleCLE_apply]
    refine ⟨a⁻¹ • (c • x), hrL_sub ?_, smul_inv_smul₀ ha_pos.ne' (c • x)⟩
    rw [mem_closedBall_zero_iff, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), Real.norm_of_nonneg hc_pos.le,
      inv_mul_le_iff₀ ha_pos]
    exact (mul_le_mul_of_nonneg_left (hRK_le x hx) hc_pos.le).trans
      ((div_le_iff₀ hrL_pos).mp (le_max_right _ _))

/-- For centered symmetric convex bodies $K, L \subseteq E$, `K.banachMazurSet L` is nonempty. -/
theorem nonempty_banachMazurSet {K L : ConvexBody E}
    (hK : Convex.IsCenteredSymmetricConvexBody (K : Set E))
    (hL : Convex.IsCenteredSymmetricConvexBody (L : Set E)) : (K.banachMazurSet L).Nonempty :=
  nonempty_banachMazurSet_of_zero_mem_interior hK.zero_mem_interior hL.zero_mem_interior

/-- Any sandwich $L \subseteq T(K) \subseteq a L$ ($a \ge 1$) bounds `K.banachMazurDist L ≤ a`. -/
theorem banachMazurDist_le_of_sandwich {K L : ConvexBody E} {a : ℝ} (ha : 1 ≤ a) (T : E ≃L[ℝ] E)
    (hL : (L : Set E) ⊆ T '' (K : Set E)) (hK : T '' (K : Set E) ⊆ a • (L : Set E)) :
    K.banachMazurDist L ≤ a := csInf_le (bddBelow_banachMazurSet K L) ⟨ha, T, hL, hK⟩

/-- Lower-bound characterization of `ConvexBody.banachMazurDist` on centered symmetric bodies. -/
theorem le_banachMazurDist_iff {K L : ConvexBody E}
    (hK : Convex.IsCenteredSymmetricConvexBody (K : Set E))
    (hL : Convex.IsCenteredSymmetricConvexBody (L : Set E)) {b : ℝ} :
    b ≤ K.banachMazurDist L ↔ ∀ a : ℝ, 1 ≤ a → (∃ T : E ≃L[ℝ] E,
      (L : Set E) ⊆ T '' (K : Set E) ∧ T '' (K : Set E) ⊆ a • (L : Set E)) → b ≤ a := by
  rw [banachMazurDist_def, ← banachMazurSet_def,
    le_csInf_iff (bddBelow_banachMazurSet K L) (nonempty_banachMazurSet hK hL)]
  exact ⟨fun h a ha hT ↦ h a ⟨ha, hT⟩, fun h a ⟨ha, hT⟩ ↦ h a ha hT⟩

/-- Between centered symmetric convex bodies, `1 ≤ K.banachMazurDist L`. -/
theorem one_le_banachMazurDist {K L : ConvexBody E}
    (hK : Convex.IsCenteredSymmetricConvexBody (K : Set E))
    (hL : Convex.IsCenteredSymmetricConvexBody (L : Set E)) : 1 ≤ K.banachMazurDist L :=
  (le_banachMazurDist_iff hK hL).mpr fun _ ha _ ↦ ha

/-- Every convex body is at geometric Banach–Mazur distance `1` from itself. -/
@[simp, grind =]
theorem banachMazurDist_self (K : ConvexBody E) : K.banachMazurDist K = 1 := by
  have h1 : (1 : ℝ) ∈ K.banachMazurSet K :=
    ⟨le_rfl, ContinuousLinearEquiv.refl ℝ E, by simp, by simp⟩
  exact le_antisymm (csInf_le (bddBelow_banachMazurSet K K) h1) (le_csInf ⟨1, h1⟩ fun _ ha ↦ ha.1)

/-- Symmetry of the admissible sandwich set: `K.banachMazurSet L = L.banachMazurSet K`. -/
theorem banachMazurSet_comm (K L : ConvexBody E) : K.banachMazurSet L = L.banachMazurSet K := by
  have hsub : ∀ A B : ConvexBody E, A.banachMazurSet B ⊆ B.banachMazurSet A := by
    rintro A B a ⟨ha, T, h1, h2⟩
    have ha_pos : 0 < a := zero_lt_one.trans_le ha
    refine ⟨ha, T.symm.trans (scaleCLE ha_pos.ne'), fun x hx ↦ ?_, ?_⟩
    · obtain ⟨y, hy, hyx⟩ := mem_smul_set.mp (h2 (mem_image_of_mem T hx))
      exact ⟨y, hy, by simp [← map_smul, hyx]⟩
    · rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, rfl⟩ := h1 hy
      simpa using smul_mem_smul_set hx
  exact Subset.antisymm (hsub K L) (hsub L K)

/-- Symmetry of `ConvexBody.banachMazurDist`: $d_{\mathrm{BM}}(K, L) = d_{\mathrm{BM}}(L, K)$. -/
theorem banachMazurDist_comm (K L : ConvexBody E) : K.banachMazurDist L = L.banachMazurDist K :=
  congrArg sInf (banachMazurSet_comm K L)

/-- Multiplicative triangle inequality: $d_{\mathrm{BM}}(K, M) \le d_{\mathrm{BM}}(K, L) \,
d_{\mathrm{BM}}(L, M)$. -/
theorem banachMazurDist_triangle {K L M : ConvexBody E}
    (hK : Convex.IsCenteredSymmetricConvexBody (K : Set E))
    (hL : Convex.IsCenteredSymmetricConvexBody (L : Set E))
    (hM : Convex.IsCenteredSymmetricConvexBody (M : Set E)) :
    K.banachMazurDist M ≤ K.banachMazurDist L * L.banachMazurDist M := by
  have hdKL_pos : 0 < K.banachMazurDist L := zero_lt_one.trans_le (one_le_banachMazurDist hK hL)
  rw [← div_le_iff₀' hdKL_pos, le_banachMazurDist_iff hL hM]
  rintro b hb ⟨S, hMS, hSL⟩; rw [div_le_iff₀' hdKL_pos]
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  rw [← div_le_iff₀ hb_pos, le_banachMazurDist_iff hK hL]
  rintro a ha ⟨T, hLT, hTK⟩; rw [div_le_iff₀ hb_pos]
  refine banachMazurDist_le_of_sandwich (one_le_mul_of_one_le_of_one_le ha hb) (T.trans S) ?_ ?_
  · intro z hz; obtain ⟨y, hy, rfl⟩ := hMS hz; obtain ⟨x, hx, rfl⟩ := hLT hy; exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hTx⟩ := mem_smul_set.mp (hTK (mem_image_of_mem T hx))
    obtain ⟨z, hz, hSy⟩ := mem_smul_set.mp (hSL (mem_image_of_mem S hy))
    change S (T x) ∈ (a * b) • (M : Set E); rw [← hTx, map_smul, ← hSy, smul_smul]
    exact smul_mem_smul_set hz

private lemma opNorm_minkowski_le_of_image_subset_smul {A B : ConvexBody E}
    (hA : Convex.IsCenteredSymmetricConvexBody (A : Set E))
    (hB : Convex.IsCenteredSymmetricConvexBody (B : Set E)) (T : E ≃L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hsub : T '' (A : Set E) ⊆ c • (B : Set E)) :
    ‖(((Convex.MinkowskiNormedSpace.continuousLinearEquiv (A : Set E) hA).trans
      (T.trans (Convex.MinkowskiNormedSpace.continuousLinearEquiv (B : Set E) hB).symm)) :
        Convex.MinkowskiNormedSpace (A : Set E) hA →L[ℝ]
          Convex.MinkowskiNormedSpace (B : Set E) hB)‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc.le fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have huA : ‖x‖⁻¹ • x.ofMinkowski ∈ (A : Set E) := by
      rw [hA.mem_iff_gauge_le_one, hA.gauge_smul, abs_of_pos (inv_pos.mpr hx_pos)]
      change ‖x‖⁻¹ * ‖x‖ ≤ 1; rw [inv_mul_cancel₀ hx_pos.ne']
    have hgauge_Tu : gauge (B : Set E) (T (‖x‖⁻¹ • x.ofMinkowski)) ≤ c :=
      (ConvexBody.gauge_le_iff_mem_smul hB.zero_mem_interior hc).mpr (hsub (mem_image_of_mem T huA))
    rwa [map_smul, hB.gauge_smul, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_le_iff₀ hx_pos,
      mul_comm] at hgauge_Tu

/-- **Equivalence of Geometric and Functional-Analytic Banach–Mazur Distances**: for centered
symmetric convex bodies $K, L \subseteq E$ in a nontrivial real normed space, the geometric
Banach–Mazur distance `K.banachMazurDist L` equals `TauCeti.banachMazurDist` between the
corresponding Minkowski normed spaces `Convex.MinkowskiNormedSpace (K : Set E) hK` and
`Convex.MinkowskiNormedSpace (L : Set E) hL`. -/
theorem banachMazurDist_eq_tauCeti [Nontrivial E] {K L : ConvexBody E}
    (hK : Convex.IsCenteredSymmetricConvexBody (K : Set E))
    (hL : Convex.IsCenteredSymmetricConvexBody (L : Set E)) :
    K.banachMazurDist L =
      TauCeti.banachMazurDist ℝ
        (Convex.MinkowskiNormedSpace (K : Set E) hK)
        (Convex.MinkowskiNormedSpace (L : Set E) hL) := by
  let X := Convex.MinkowskiNormedSpace (K : Set E) hK
  let Y := Convex.MinkowskiNormedSpace (L : Set E) hL
  let eK : X ≃L[ℝ] E := Convex.MinkowskiNormedSpace.continuousLinearEquiv (K : Set E) hK
  let eL : Y ≃L[ℝ] E := Convex.MinkowskiNormedSpace.continuousLinearEquiv (L : Set E) hL
  have hne : Nonempty (X ≃L[ℝ] Y) := ⟨eK.trans eL.symm⟩
  refine le_antisymm ?_ ?_
  · rw [TauCeti.le_banachMazurDist_iff]; intro S
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    have hSx₀_pos : 0 < ‖S x₀‖ := norm_pos_iff.mpr (S.map_ne_zero_iff.mpr hx₀)
    have hm₁_pos : 0 < ‖(S : X →L[ℝ] Y)‖ := by
      by_contra! hm
      have hle : ‖S x₀‖ ≤ ‖(S : X →L[ℝ] Y)‖ * ‖x₀‖ := (S : X →L[ℝ] Y).le_opNorm x₀
      nlinarith [norm_nonneg (S : X →L[ℝ] Y)]
    have hm₂_pos : 0 < ‖(S.symm : Y →L[ℝ] X)‖ := by
      by_contra! hm
      have hle : ‖S.symm (S x₀)‖ ≤ ‖(S.symm : Y →L[ℝ] X)‖ * ‖S x₀‖ :=
        (S.symm : Y →L[ℝ] X).le_opNorm (S x₀)
      rw [S.symm_apply_apply] at hle; nlinarith [norm_nonneg (S.symm : Y →L[ℝ] X)]
    have ha_one : 1 ≤ ‖(S : X →L[ℝ] Y)‖ * ‖(S.symm : Y →L[ℝ] X)‖ := by
      have h1 : ‖x₀‖ = ‖S.symm (S x₀)‖ := by rw [S.symm_apply_apply]
      have h2 : ‖S.symm (S x₀)‖ ≤ ‖(S.symm : Y →L[ℝ] X)‖ * (‖(S : X →L[ℝ] Y)‖ * ‖x₀‖) :=
        ((S.symm : Y →L[ℝ] X).le_opNorm (S x₀)).trans
          (mul_le_mul_of_nonneg_left ((S : X →L[ℝ] Y).le_opNorm x₀) (norm_nonneg _))
      nlinarith
    set m₁ := ‖(S : X →L[ℝ] Y)‖
    set m₂ := ‖(S.symm : Y →L[ℝ] X)‖
    let T₀ : E ≃L[ℝ] E := eK.symm.trans (S.trans eL)
    refine banachMazurDist_le_of_sandwich ha_one (T₀.trans (scaleCLE hm₂_pos.ne')) ?_ ?_
    · intro y hy
      have hy_norm : ‖Convex.MinkowskiNormedSpace.toMinkowski (L : Set E) hL y‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mpr hy)
      have hsymm_le : ‖S.symm (Convex.MinkowskiNormedSpace.toMinkowski (L : Set E) hL y)‖ ≤ m₂ :=
        ((S.symm : Y →L[ℝ] X).le_opNorm _).trans (mul_le_of_le_one_right hm₂_pos.le hy_norm)
      refine ⟨m₂⁻¹ • T₀.symm y, ?_, ?_⟩
      · rwa [hK.mem_iff_gauge_le_one, hK.gauge_smul, abs_of_pos (inv_pos.mpr hm₂_pos),
          inv_mul_le_one₀ hm₂_pos]
      · change m₂ • T₀ (m₂⁻¹ • T₀.symm y) = y
        rw [map_smul, T₀.apply_symm_apply, smul_smul, mul_inv_cancel₀ hm₂_pos.ne', one_smul]
    · rintro _ ⟨x, hx, rfl⟩
      have hx_norm : ‖Convex.MinkowskiNormedSpace.toMinkowski (K : Set E) hK x‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mpr hx)
      have hSx_le : ‖S (Convex.MinkowskiNormedSpace.toMinkowski (K : Set E) hK x)‖ ≤ m₁ :=
        ((S : X →L[ℝ] Y).le_opNorm _).trans (mul_le_of_le_one_right hm₁_pos.le hx_norm)
      rw [← ConvexBody.gauge_le_iff_mem_smul hL.zero_mem_interior (mul_pos hm₁_pos hm₂_pos)]
      change gauge (L : Set E) (m₂ • T₀ x) ≤ m₁ * m₂
      rw [hL.gauge_smul, abs_of_pos hm₂_pos, mul_comm m₁ m₂]
      exact mul_le_mul_of_nonneg_left hSx_le hm₂_pos.le
  · rw [le_banachMazurDist_iff hK hL]
    rintro a ha ⟨T, hLT, hTK⟩
    have ha_pos : 0 < a := zero_lt_one.trans_le ha
    let S : X ≃L[ℝ] Y := eK.trans (T.trans eL.symm)
    have hT_symm : T.symm '' (L : Set E) ⊆ (1 : ℝ) • (K : Set E) := by
      rintro _ ⟨y, hy, rfl⟩; rw [one_smul]
      obtain ⟨u, huK, rfl⟩ := hLT hy; simpa using huK
    have hnormS : ‖(S : X →L[ℝ] Y)‖ ≤ a :=
      opNorm_minkowski_le_of_image_subset_smul hK hL T ha_pos hTK
    have hnormS_symm : ‖(S.symm : Y →L[ℝ] X)‖ ≤ 1 :=
      opNorm_minkowski_le_of_image_subset_smul hL hK T.symm zero_lt_one hT_symm
    calc TauCeti.banachMazurDist ℝ X Y
        ≤ ‖(S : X →L[ℝ] Y)‖ * ‖(S.symm : Y →L[ℝ] X)‖ := TauCeti.banachMazurDist_le S
      _ ≤ a * 1 := mul_le_mul hnormS hnormS_symm (norm_nonneg _) ha_pos.le
      _ = a := mul_one a

end BanachMazurNormed

/-! ### Polarity invariance and ellipsoid sandwich characterization -/

section BanachMazurInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Polarity Invariance of the Geometric Banach–Mazur Distance**: for any convex bodies
$K, L \subseteq E$ containing $0$ in their interior in a real inner product space,
$d_{\mathrm{BM}}(K^\circ, L^\circ) = d_{\mathrm{BM}}(K, L)$. -/
@[simp, grind =]
theorem banachMazurDist_polarBody {K L : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E)) :
    (K.polarBody hK).banachMazurDist (L.polarBody hL) = K.banachMazurDist L := by
  have := K.finiteDimensional_of_zero_mem_interior hK
  have hsub : ∀ (A B : ConvexBody E) (hA : (0 : E) ∈ interior (A : Set E))
      (hB : (0 : E) ∈ interior (B : Set E)),
      A.banachMazurSet B ⊆ (A.polarBody hA).banachMazurSet (B.polarBody hB) := by
    rintro A B hA hB a ⟨ha, T, hBT, hTB⟩
    have ha_pos : 0 < a := zero_lt_one.trans_le ha
    have hadj : (T.symm.adjointEquiv : E → E) = (T.symm : E →L[ℝ] E).adjoint :=
      funext T.symm.adjointEquiv_apply
    have hpol₁ : T.symm.adjointEquiv '' (A.polarBody hA : Set E) ⊆ (B.polarBody hB : Set E) := by
      rw [coe_polarBody, coe_polarBody, hadj]
      have h := InnerProductSpace.oneSidedPolar_antitone hBT
      rw [PaperLib.Convex.oneSidedPolar_image_continuousLinearEquiv T (A : Set E)] at h
      exact h
    have hpol₂ : a⁻¹ • (B.polarBody hB : Set E) ⊆
        T.symm.adjointEquiv '' (A.polarBody hA : Set E) := by
      rw [coe_polarBody, coe_polarBody, hadj]
      have h := InnerProductSpace.oneSidedPolar_antitone hTB
      rw [InnerProductSpace.oneSidedPolar_smul ha_pos (B : Set E),
        PaperLib.Convex.oneSidedPolar_image_continuousLinearEquiv T (A : Set E)] at h
      exact h
    refine ⟨ha, T.symm.adjointEquiv.trans (scaleCLE ha_pos.ne'), fun y hy ↦ ?_, ?_⟩
    · obtain ⟨x, hx, hxy⟩ := hpol₂ (smul_mem_smul_set (a := a⁻¹) hy)
      refine ⟨x, hx, ?_⟩
      simp only [ContinuousLinearEquiv.trans_apply, scaleCLE_apply]
      rw [hxy, smul_inv_smul₀ ha_pos.ne']
    · rintro _ ⟨x, hx, rfl⟩
      exact smul_mem_smul_set (hpol₁ (mem_image_of_mem T.symm.adjointEquiv hx))
  refine congrArg sInf (Subset.antisymm ?_ (hsub K L hK hL))
  have h := hsub (K.polarBody hK) (L.polarBody hL)
    (K.zero_mem_interior_polarBody hK) (L.zero_mem_interior_polarBody hL)
  rwa [K.polarBody_polarBody hK, L.polarBody_polarBody hL] at h

section EllipsoidSandwich

variable [FiniteDimensional ℝ E]

private lemma banachMazurSet_closedBall_eq_ellipsoidSet (K : ConvexBody E) :
    K.banachMazurSet (closedBall (0 : E) 1 zero_le_one) =
      {a : ℝ | 1 ≤ a ∧ ∃ ℰ : ConvexBody E, ℰ.IsOriginEllipsoid ∧ ℰ ≤ K ∧ K ≤ a • ℰ} := by
  ext a
  simp only [mem_banachMazurSet_iff, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨T, hBT, hTB⟩
    refine ⟨(closedBall (0 : E) 1 zero_le_one).map (T.symm : E →L[ℝ] E), ⟨T.symm, rfl⟩, ?_, ?_⟩
    · rw [← SetLike.coe_subset_coe, coe_map]
      rintro _ ⟨b, hb, rfl⟩; obtain ⟨x, hx, rfl⟩ := hBT hb; simpa using hx
    · rw [← SetLike.coe_subset_coe, coe_smul, coe_map]; intro x hx
      obtain ⟨b, hb, hTx⟩ := mem_smul_set.mp (hTB (mem_image_of_mem T hx))
      exact mem_smul_set.mpr ⟨T.symm b, ⟨b, hb, rfl⟩, by rw [← map_smul, hTx, T.symm_apply_apply]⟩
  · rintro ⟨ℰ, ⟨S, rfl⟩, hℰK, hKℰ⟩
    refine ⟨S.symm, fun b hb ↦ ⟨S b, hℰK (mem_map.mpr ⟨b, hb, rfl⟩), S.symm_apply_apply b⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ a • ((closedBall (0 : E) 1 zero_le_one).map (S : E →L[ℝ] E) : Set E) := by
      rw [← coe_smul]; exact hKℰ hx
    obtain ⟨_, hmem, rfl⟩ := mem_smul_set.mp hx'
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hmem
    change S.symm (a • S b) ∈ a • (closedBall (0 : E) 1 zero_le_one : Set E)
    rw [map_smul, S.symm_apply_apply]; exact smul_mem_smul_set hb

/-- The ellipsoid sandwich factor set
$\{ a \ge 1 \mid \exists \mathcal{E},\; \mathcal{E}.\mathrm{IsOriginEllipsoid} \land
\mathcal{E} \le K \land K \le a \mathcal{E} \}$ is bounded below by `1`. -/
theorem bddBelow_ellipsoidSandwichSet (K : ConvexBody E) :
    BddBelow {a : ℝ | 1 ≤ a ∧ ∃ ℰ : ConvexBody E, ℰ.IsOriginEllipsoid ∧ ℰ ≤ K ∧ K ≤ a • ℰ} :=
  ⟨1, fun _ ha ↦ ha.1⟩

/-- For any centered symmetric convex body $K \subseteq E$, the ellipsoid sandwich factor set is
nonempty. -/
theorem nonempty_ellipsoidSandwichSet {K : ConvexBody E}
    (hK : Convex.IsCenteredSymmetricConvexBody (K : Set E)) :
    {a : ℝ | 1 ≤ a ∧ ∃ ℰ : ConvexBody E, ℰ.IsOriginEllipsoid ∧ ℰ ≤ K ∧ K ≤ a • ℰ}.Nonempty := by
  rw [← banachMazurSet_closedBall_eq_ellipsoidSet]
  exact nonempty_banachMazurSet hK isCenteredSymmetric_coe_closedBall_one

/-- **Ellipsoid Sandwich Characterization**: the geometric Banach–Mazur distance from a convex body
$K \subseteq E$ to the Euclidean closed unit ball $\overline{B}(0, 1)$ equals the infimum of
$a \ge 1$ over all origin-centered ellipsoids $\mathcal{E}$ satisfying
$\mathcal{E} \le K \le a \mathcal{E}$. -/
theorem banachMazurDist_closedBall_eq_sInf_ellipsoid (K : ConvexBody E) :
    K.banachMazurDist (closedBall (0 : E) 1 zero_le_one) =
      sInf {a : ℝ | 1 ≤ a ∧ ∃ ℰ : ConvexBody E, ℰ.IsOriginEllipsoid ∧ ℰ ≤ K ∧ K ≤ a • ℰ} :=
  congrArg sInf (banachMazurSet_closedBall_eq_ellipsoidSet K)

private noncomputable def minkowskiClosedBallOneLIE :
    Convex.MinkowskiNormedSpace
        (closedBall (0 : E) 1 zero_le_one : Set E)
        isCenteredSymmetric_coe_closedBall_one ≃ₗᵢ[ℝ] E :=
  linearIsometryEquivOfNormLeOneIff
    (Convex.MinkowskiNormedSpace.linearEquiv
      (closedBall (0 : E) 1 zero_le_one : Set E) isCenteredSymmetric_coe_closedBall_one)
    (fun x ↦ by
      rw [Convex.MinkowskiNormedSpace.linearEquiv_apply, ← mem_closedBall_zero_iff (a := x),
        Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff,
        SetLike.mem_coe, mem_closedBall, dist_zero_right])

/-- **Isometric Characterization of Origin-Centered Ellipsoids**: a centered symmetric convex body
$K \subseteq E$ has Banach–Mazur distance `1` to the Euclidean unit ball if and only if $K$ is an
origin-centered ellipsoid. -/
theorem banachMazurDist_closedBall_eq_one_iff_isOriginEllipsoid {K : ConvexBody E}
    (hK : Convex.IsCenteredSymmetricConvexBody (K : Set E)) :
    K.banachMazurDist (closedBall (0 : E) 1 zero_le_one) = 1 ↔ K.IsOriginEllipsoid := by
  have hB := isCenteredSymmetric_coe_closedBall_one (E := E)
  refine ⟨fun hdist ↦ ?_, fun hℰ ↦ ?_⟩
  · rcases subsingleton_or_nontrivial E with hsub | hnt
    · have hKB : K = closedBall (0 : E) 1 zero_le_one := ConvexBody.ext <| by
        rw [K.nonempty.eq_zero, (closedBall (0 : E) 1 zero_le_one).nonempty.eq_zero]
      exact hKB ▸ isOriginEllipsoid_closedBall_one
    · rw [banachMazurDist_eq_tauCeti hK isCenteredSymmetric_coe_closedBall_one,
        minkowskiClosedBallOneLIE.banachMazurDist_congr_right,
        TauCeti.banachMazurDist_eq_one_iff] at hdist
      obtain ⟨U⟩ := hdist
      let T : E ≃L[ℝ] E := U.symm.toContinuousLinearEquiv.trans
        (Convex.MinkowskiNormedSpace.continuousLinearEquiv (K : Set E) hK)
      refine ⟨T, ConvexBody.ext ?_⟩; ext z
      simp only [coe_map, mem_image, coe_closedBall, mem_closedBall_zero_iff,
        ContinuousLinearEquiv.coe_coe]
      refine ⟨fun hz ↦ ⟨T.symm z, ?_, T.apply_symm_apply z⟩, ?_⟩
      · have h1 : ‖U (Convex.MinkowskiNormedSpace.toMinkowski (K : Set E) hK z)‖ ≤ 1 := by
          rwa [U.norm_map, ← mem_closedBall_zero_iff,
            Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff]
        simpa [T] using h1
      · rintro ⟨u, hu, rfl⟩
        have h1 : ‖Convex.MinkowskiNormedSpace.toMinkowski (K : Set E) hK (T u)‖ ≤ 1 := by
          rw [← U.norm_map]; simpa [T] using hu
        exact Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mp
          (mem_closedBall_zero_iff.mpr h1)
  · refine le_antisymm ?_ (one_le_banachMazurDist hK hB)
    rw [banachMazurDist_closedBall_eq_sInf_ellipsoid]
    exact csInf_le (bddBelow_ellipsoidSandwichSet K) ⟨le_rfl, K, hℰ, le_rfl, by simp⟩

/-- **John's Upper Bound for Convex Bodies**: every centered symmetric convex body $K$ in a
nontrivial finite-dimensional real inner product space $E$ satisfies
$d_{\mathrm{BM}}(K, \overline{B}(0, 1)) \le \sqrt{\dim_{\mathbb{R}} E}$. -/
theorem banachMazurDist_closedBall_le_sqrt_finrank [Nontrivial E] {K : ConvexBody E}
    (hK : Convex.IsCenteredSymmetricConvexBody (K : Set E)) :
    K.banachMazurDist (closedBall (0 : E) 1 zero_le_one) ≤ √(finrank ℝ E) := by
  rw [banachMazurDist_eq_tauCeti hK isCenteredSymmetric_coe_closedBall_one,
    minkowskiClosedBallOneLIE.banachMazurDist_congr_right, TauCeti.banachMazurDist_comm]
  exact TauCeti.banachMazurDist_le_sqrt_finrank Convex.MinkowskiNormedSpace.finrank_eq.symm

end EllipsoidSandwich

end BanachMazurInnerProduct

/-! ### Compact orthogonal subgroup ellipsoid averaging -/

section SubgroupEllipsoidAveraging

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma innerSupportFun_eq_of_isGroupInvariantSet {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    {K : ConvexBody E} (hK : Convex.IsGroupInvariantSet G (K : Set E)) {g : E ≃ₗᵢ[ℝ] E}
    (hg : g ∈ G) (u : E) : K.innerSupportFun (g u) = K.innerSupportFun u := by
  have hmap : K.map (g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap = K :=
    ConvexBody.ext (by rw [coe_map]; exact hK.image_eq (G.inv_mem hg))
  have hsup := congrArg (fun M : ConvexBody E ↦ M.innerSupportFun u) hmap
  rwa [PaperLib.ConvexBody.innerSupportFun_map_linearIsometryEquiv] at hsup

private lemma exists_haarAveraged_operator {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (hG : Convex.IsClosedOrthogonalSubgroup G) {A : E →L[ℝ] E} (hA_sa : IsSelfAdjoint A) :
    ∃ A_bar : E →L[ℝ] E, IsSelfAdjoint A_bar ∧
      ∀ u v : E, ⟪A_bar u, v⟫_ℝ = ∫ g : G, ⟪A (g.val u), g.val v⟫_ℝ ∂hG.haarMeasure := by
  have : CompactSpace G := hG.compactSpace
  have : IsProbabilityMeasure hG.haarMeasure := hG.isProbabilityMeasure_haarMeasure
  let F : G → (E →L[ℝ] E) := fun g ↦
    g.val.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (A.comp g.val.toContinuousLinearEquiv.toContinuousLinearMap)
  have hF_inner (g : G) (u v : E) : ⟪F g u, v⟫_ℝ = ⟪A (g.val u), g.val v⟫_ℝ := by
    change ⟪g.val.symm (A (g.val u)), v⟫_ℝ = ⟪A (g.val u), g.val v⟫_ℝ
    rw [g.val.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  have hcont_act (u : E) : Continuous (fun g : G ↦ g.val u) :=
    Convex.continuous_linearIsometryEquiv_apply_prod.comp
      (continuous_subtypeVal.prodMk continuous_const)
  have hcont_eval (u : E) : Continuous (fun g : G ↦ F g u) :=
    Convex.continuous_linearIsometryEquiv_apply_prod.comp
      ((continuous_subtypeVal.comp continuous_inv).prodMk (A.continuous.comp (hcont_act u)))
  let b := stdOrthonormalBasis ℝ E
  have hF_decomp : F = fun g ↦ ∑ i, (innerSL ℝ (b i)).smulRight (F g (b i)) := by
    ext g u
    simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [b.repr_apply_apply, map_smul]
  have hF_cont : Continuous F := by
    rw [hF_decomp]
    have hterm (i : Fin (finrank ℝ E)) :
        Continuous (fun g : G ↦ (innerSL ℝ (b i)).smulRight (F g (b i))) :=
      (StrongDual.smulRightL ℝ E E (innerSL ℝ (b i))).continuous.comp (hcont_eval (b i))
    fun_prop
  have hF_int : Integrable F hG.haarMeasure :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  let A_bar : E →L[ℝ] E := ∫ g : G, F g ∂hG.haarMeasure
  have hA_bar_inner (u v : E) :
      ⟪A_bar u, v⟫_ℝ = ∫ g : G, ⟪A (g.val u), g.val v⟫_ℝ ∂hG.haarMeasure := by
    let φ : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E u)
    have hφ : ⟪v, A_bar u⟫_ℝ = ∫ g : G, ⟪v, F g u⟫_ℝ ∂hG.haarMeasure :=
      (φ.integral_comp_comm hF_int).symm
    rw [real_inner_comm v (A_bar u), hφ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only; rw [real_inner_comm (F g u) v, hF_inner g u v]
  have hA_symm : (A : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA_sa
  refine ⟨A_bar, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ ?_, hA_bar_inner⟩
  change ⟪A_bar u, v⟫_ℝ = ⟪u, A_bar v⟫_ℝ
  rw [real_inner_comm (A_bar v) u, hA_bar_inner u v, hA_bar_inner v u]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦
    (hA_symm (g.val u) (g.val v)).trans (real_inner_comm _ _))

/-- **Orthogonal Subgroup Ellipsoid Averaging**: if $K \subseteq E$ is invariant under a closed
subgroup $G \le O(E)$ and an origin-centered ellipsoid $\mathcal{E}$ satisfies
$\mathcal{E} \le K \le a \mathcal{E}$ with $a > 0$, then there exists a $G$-invariant
origin-centered ellipsoid $\overline{\mathcal{E}}$ satisfying
$\overline{\mathcal{E}} \le K \le a \overline{\mathcal{E}}$. -/
theorem exists_groupInvariant_ellipsoid_sandwich {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (hG : Convex.IsClosedOrthogonalSubgroup G) {K ℰ : ConvexBody E}
    (hK : Convex.IsGroupInvariantSet G (K : Set E)) (hℰ : ℰ.IsOriginEllipsoid)
    {a : ℝ} (ha : 0 < a) (hℰK : ℰ ≤ K) (hKℰ : K ≤ a • ℰ) :
    ∃ ℰ_bar : ConvexBody E, ℰ_bar.IsOriginEllipsoid ∧
      Convex.IsGroupInvariantSet G (ℰ_bar : Set E) ∧ ℰ_bar ≤ K ∧ K ≤ a • ℰ_bar := by
  have : CompactSpace G := hG.compactSpace
  have : IsProbabilityMeasure hG.haarMeasure := hG.isProbabilityMeasure_haarMeasure
  have : hG.haarMeasure.IsMulRightInvariant := hG.isMulRightInvariant_haarMeasure
  obtain ⟨A, hA_sa, hA_pos, hA_sup⟩ :=
    isOriginEllipsoid_iff_exists_isSelfAdjoint_innerSupportFun.mp hℰ
  obtain ⟨A_bar, hA_bar_sa, hA_bar_inner⟩ := exists_haarAveraged_operator hG hA_sa
  have hcont_act (u : E) : Continuous (fun g : G ↦ g.val u) :=
    Convex.continuous_linearIsometryEquiv_apply_prod.comp
      (continuous_subtypeVal.prodMk continuous_const)
  have hquad_cont (u : E) : Continuous (fun g : G ↦ ⟪A (g.val u), g.val u⟫_ℝ) :=
    (A.continuous.comp (hcont_act u)).inner (hcont_act u)
  have hquad_int (u : E) : Integrable (fun g : G ↦ ⟪A (g.val u), g.val u⟫_ℝ) hG.haarMeasure :=
    (hquad_cont u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA_bar_pos : ∀ u ≠ 0, 0 < ⟪A_bar u, u⟫_ℝ := fun u hu ↦ by
    obtain ⟨g₀, -, hg₀_min⟩ :=
      isCompact_univ.exists_isMinOn univ_nonempty (hquad_cont u).continuousOn
    have hc_pos : 0 < ⟪A (g₀.val u), g₀.val u⟫_ℝ :=
      hA_pos (g₀.val u) (g₀.val.toLinearEquiv.map_ne_zero_iff.mpr hu)
    have hint_le : ∫ _ : G, ⟪A (g₀.val u), g₀.val u⟫_ℝ ∂hG.haarMeasure ≤
        ∫ g : G, ⟪A (g.val u), g.val u⟫_ℝ ∂hG.haarMeasure :=
      integral_mono (integrable_const _) (hquad_int u) fun g ↦ hg₀_min (mem_univ g)
    rw [integral_const, probReal_univ, one_smul, ← hA_bar_inner u u] at hint_le
    exact hc_pos.trans_le hint_le
  obtain ⟨ℰ_bar, hℰ_bar, hℰ_bar_sup⟩ :=
    exists_isOriginEllipsoid_innerSupportFun_eq_sqrt hA_bar_sa hA_bar_pos
  have h0K : (0 : E) ∈ K := hℰK (interior_subset hℰ.zero_mem_interior)
  have hK_sup_nonneg (v : E) : 0 ≤ K.innerSupportFun v := by
    simpa using K.inner_le_innerSupportFun v h0K
  have hA_eq_sq (v : E) : ⟪A v, v⟫_ℝ = ℰ.innerSupportFun v ^ 2 := by
    have hnn : 0 ≤ ⟪A v, v⟫_ℝ := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (hA_pos v hv).le
    rw [hA_sup v, Real.sq_sqrt hnn]
  refine ⟨ℰ_bar, hℰ_bar, Convex.isGroupInvariantSet_iff.mpr fun k hk ↦ ?_,
    PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le.mpr fun u ↦ ?_,
    PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le.mpr fun u ↦ ?_⟩
  · have hmap : ℰ_bar.map k.toContinuousLinearEquiv.toContinuousLinearMap = ℰ_bar := by
      refine le_antisymm
        (PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le.mpr fun u ↦ ?_)
        (PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le.mpr fun u ↦ ?_) <;>
      · rw [PaperLib.ConvexBody.innerSupportFun_map_linearIsometryEquiv, hℰ_bar_sup, hℰ_bar_sup,
          hA_bar_inner, hA_bar_inner]
        have hfn : (fun g : G ↦ ⟪A (g.val (k.symm u)), g.val (k.symm u)⟫_ℝ) =
            fun g : G ↦ ⟪A ((g * ⟨k⁻¹, G.inv_mem hk⟩).val u),
              (g * ⟨k⁻¹, G.inv_mem hk⟩).val u⟫_ℝ := rfl
        rw [hfn, integral_mul_right_eq_self (fun g : G ↦ ⟪A (g.val u), g.val u⟫_ℝ)
          ⟨k⁻¹, G.inv_mem hk⟩]
    have hcoe := congrArg (fun M : ConvexBody E ↦ (M : Set E)) hmap
    rwa [coe_map] at hcoe
  · rw [hℰ_bar_sup u, ← Real.sqrt_sq (hK_sup_nonneg u), hA_bar_inner u u]
    refine Real.sqrt_le_sqrt ?_
    have hpt : ∀ g : G, ⟪A (g.val u), g.val u⟫_ℝ ≤ K.innerSupportFun u ^ 2 := fun g ↦ by
      rw [hA_eq_sq (g.val u), ← innerSupportFun_eq_of_isGroupInvariantSet hK g.property u]
      have h0ℰ : 0 ≤ ℰ.innerSupportFun (g.val u) := by rw [hA_sup]; exact Real.sqrt_nonneg _
      exact pow_le_pow_left₀ h0ℰ
        (PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le.mp hℰK (g.val u)) 2
    calc ∫ g : G, ⟪A (g.val u), g.val u⟫_ℝ ∂hG.haarMeasure
        ≤ ∫ _ : G, K.innerSupportFun u ^ 2 ∂hG.haarMeasure :=
          integral_mono (hquad_int u) (integrable_const _) hpt
      _ = K.innerSupportFun u ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  · rw [innerSupportFun_smul_of_nonneg_left ha.le, hℰ_bar_sup u,
      ← Real.sqrt_sq (hK_sup_nonneg u), ← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg a)]
    refine Real.sqrt_le_sqrt ?_
    have hpt : ∀ g : G, K.innerSupportFun u ^ 2 ≤ a ^ 2 * ⟪A (g.val u), g.val u⟫_ℝ := fun g ↦ by
      have hle := PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le.mp hKℰ (g.val u)
      rw [innerSupportFun_eq_of_isGroupInvariantSet hK g.property u,
        innerSupportFun_smul_of_nonneg_left ha.le] at hle
      have hsq := pow_le_pow_left₀ (hK_sup_nonneg u) hle 2
      rwa [mul_pow, ← hA_eq_sq (g.val u)] at hsq
    calc K.innerSupportFun u ^ 2
        = ∫ _ : G, K.innerSupportFun u ^ 2 ∂hG.haarMeasure := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ g : G, a ^ 2 * ⟪A (g.val u), g.val u⟫_ℝ ∂hG.haarMeasure :=
          integral_mono (integrable_const _) ((hquad_int u).const_mul (a ^ 2)) hpt
      _ = a ^ 2 * ⟪A_bar u, u⟫_ℝ := by rw [integral_const_mul, ← hA_bar_inner u u]

/-- **Invariant Ellipsoid Sandwich Formula**: when $K \subseteq E$ is invariant under a closed
subgroup $G \le O(E)$, the Banach–Mazur distance from $K$ to the Euclidean unit ball equals the
infimum of $a \ge 1$ restricted to $G$-invariant origin-centered ellipsoids. -/
theorem banachMazurDist_closedBall_eq_sInf_groupInvariant_ellipsoid {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (hG : Convex.IsClosedOrthogonalSubgroup G) {K : ConvexBody E}
    (hK : Convex.IsGroupInvariantSet G (K : Set E)) :
    K.banachMazurDist (closedBall (0 : E) 1 zero_le_one) =
      sInf {a : ℝ | 1 ≤ a ∧ ∃ ℰ : ConvexBody E, ℰ.IsOriginEllipsoid ∧
        Convex.IsGroupInvariantSet G (ℰ : Set E) ∧ ℰ ≤ K ∧ K ≤ a • ℰ} := by
  rw [banachMazurDist_closedBall_eq_sInf_ellipsoid]
  congr 1; ext a; simp only [mem_ofPred_eq]
  refine and_congr_right fun ha ↦ ⟨fun ⟨ℰ, hℰ, h1, h2⟩ ↦
    exists_groupInvariant_ellipsoid_sandwich hG hK hℰ (zero_lt_one.trans_le ha) h1 h2,
    fun ⟨ℰ, hℰ, _, h1, h2⟩ ↦ ⟨ℰ, hℰ, h1, h2⟩⟩

end SubgroupEllipsoidAveraging

/-! ### Planar Euclidean benchmark witnesses -/

section PlanarWitnesses

/-- The unit disk in `EuclideanSpace ℝ (Fin 2)` has Banach–Mazur distance `1` to itself. -/
theorem banachMazurDist_unitBall_euclideanFinTwo_self :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).banachMazurDist
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one) = 1 := banachMazurDist_self _

/-- The planar unit square $[-1, 1]^2$ (`ConvexBody.unitSquareEuclideanFinTwo`) is a centered
symmetric convex body in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCenteredSymmetricConvexBody_unitSquareEuclideanFinTwo :
    Convex.IsCenteredSymmetricConvexBody
      (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Convex.isCenteredSymmetricConvexBody_iff _).mpr
    ⟨unitSquareEuclideanFinTwo.convex, unitSquareEuclideanFinTwo.isClosed,
      unitSquareEuclideanFinTwo.isBounded, ?_,
      fun _ hx ↦ isOriginSymmetric_unitSquareEuclideanFinTwo.neg_mem hx⟩
  refine mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 zero_lt_one) fun x hx ↦ ?_)
  rw [mem_closedBall_zero_iff] at hx
  exact mem_unitSquareEuclideanFinTwo.mpr
    ⟨abs_le.mp ((Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans hx),
     abs_le.mp ((Real.norm_eq_abs (x 1) ▸ PiLp.norm_apply_le x 1).trans hx)⟩

private noncomputable def minkowskiUnitSquareLIE :
    Convex.MinkowskiNormedSpace
        (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))
        isCenteredSymmetricConvexBody_unitSquareEuclideanFinTwo ≃ₗᵢ[ℝ]
      PiLp ∞ (fun _ : Fin 2 ↦ ℝ) :=
  linearIsometryEquivOfNormLeOneIff
    ((Convex.MinkowskiNormedSpace.linearEquiv
      (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))
      isCenteredSymmetricConvexBody_unitSquareEuclideanFinTwo).trans
        ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (WithLp.linearEquiv ∞ ℝ (Fin 2 → ℝ)).symm))
    (fun x ↦ by
      rw [← mem_closedBall_zero_iff (a := x),
        Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff]
      change ‖(WithLp.toLp ∞ (WithLp.ofLp x.ofMinkowski) : PiLp ∞ (fun _ : Fin 2 ↦ ℝ))‖ ≤ 1 ↔
        x.ofMinkowski ∈ unitSquareEuclideanFinTwo
      rw [PiLp.norm_eq_ciSup, ciSup_le_iff (Finite.bddAbove_range _),
        mem_unitSquareEuclideanFinTwo]
      refine ⟨fun h ↦ ⟨abs_le.mp (by simpa [Real.norm_eq_abs] using h 0),
          abs_le.mp (by simpa [Real.norm_eq_abs] using h 1)⟩, fun ⟨h0, h1⟩ i ↦ ?_⟩
      fin_cases i <;> [simpa [Real.norm_eq_abs] using abs_le.mpr h0;
        simpa [Real.norm_eq_abs] using abs_le.mpr h1])

/-- The geometric Banach–Mazur distance between $[-1, 1]^2$ and the Euclidean unit disk in
`EuclideanSpace ℝ (Fin 2)` equals $\sqrt{2}$. -/
@[simp, grind =]
theorem banachMazurDist_unitSquareEuclideanFinTwo_closedBall :
    unitSquareEuclideanFinTwo.banachMazurDist
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one) = √2 := by
  rw [banachMazurDist_eq_tauCeti isCenteredSymmetricConvexBody_unitSquareEuclideanFinTwo
      isCenteredSymmetric_coe_closedBall_one,
    minkowskiUnitSquareLIE.banachMazurDist_congr_left,
    minkowskiClosedBallOneLIE.banachMazurDist_congr_right,
    TauCeti.banachMazurDist_piLp_top_fin_two_euclideanSpace]

/-- The planar unit square $[-1, 1]^2$ has Banach–Mazur distance $> 1$ to the unit disk. -/
theorem one_lt_banachMazurDist_unitSquareEuclideanFinTwo_closedBall :
    1 < unitSquareEuclideanFinTwo.banachMazurDist
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one) :=
  banachMazurDist_unitSquareEuclideanFinTwo_closedBall ▸ Real.one_lt_sqrt_two

/-- Negative witness: $[-1, 1]^2$ is not an origin-centered ellipsoid. -/
theorem not_isOriginEllipsoid_unitSquareEuclideanFinTwo :
    ¬ unitSquareEuclideanFinTwo.IsOriginEllipsoid := by
  rw [← banachMazurDist_closedBall_eq_one_iff_isOriginEllipsoid
    isCenteredSymmetricConvexBody_unitSquareEuclideanFinTwo]
  exact one_lt_banachMazurDist_unitSquareEuclideanFinTwo_closedBall.ne'

end PlanarWitnesses

end ConvexBody
