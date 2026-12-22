module

public import PaperLib.Topology.Grassmannian.PrincipalOrbit
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Procrustes

import PaperLib.Topology.Grassmannian.UnitaryArcMetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Procrustes and Grassmann Geodesic Metrics on Finite Grassmannians

Over `𝕜` satisfying `RCLike 𝕜` (`ℝ` or `ℂ`), this module develops the canonical **Procrustes
metric** `TauCeti.finiteGrassmannian.procrustesDist` and the canonical **Grassmann geodesic
(arc-length) metric** `TauCeti.finiteGrassmannian.grassmannDist` on the finite Grassmannian
`TauCeti.finiteGrassmannian 𝕜 r N`, together with their principal-angle formulas, metric-space
axioms, isometric/unitary/zero-padding invariances, comparison inequalities with `chordalDist`,
and compact metric carriers `WithProcrustes 𝕜 r N` and `WithGrassmann 𝕜 r N` inducing the
frame-quotient topology.

The proof of `grassmannDist_triangle` is completely elementary under standard Lean axioms: it
complexifies frames via `𝕜 →+* ℂ`, zero-pads into ambient dimension `2 * N`, maps pairs of
`r`-planes to products of unitary subspace reflections `R_A = 2 P_A - I` whose eigenangles equal
`± 2 θ_i`, and proves the unitary arc-distance triangle inequality via the unitary spectral
theorem, Birkhoff's theorem (Hoffman–Wielandt), a circle arc-chord bound from the mean value
theorem for `Real.arcsin`, and discrete telescoping along an eigenbasis path.

## Main declarations

* `procrustesDist`, `procrustesDist_def`, `procrustesDist_nonneg`, `procrustesDist_self`,
  `procrustesDist_comm`, `sq_procrustesDist_eq_four_mul_sum_sq_sin_half`,
  `sq_procrustesDist_eq_two_mul_sum_one_sub_cos`, `procrustesDist_eq_zero_iff`,
  `procrustesDist_pos_iff`, `procrustesDist_triangle`, `procrustesDist_mapLinearIsometry`,
  `procrustesDist_mapLinearIsometryEquiv`, `procrustesDist_unitaryGroup_smul`,
  `procrustesDist_ambientInclusion`, `procrustesDist_ambientStabilization`,
  `procrustesDist_le_sqrt_two_mul_rank`, `chordalDist_le_procrustesDist`,
  `procrustesDist_le_sqrt_two_mul_chordalDist`, `WithProcrustes`, `toWithProcrustes`,
  `ofWithProcrustes`, `instMetricSpaceWithProcrustes`, `dist_withProcrustes`,
  `dist_toWithProcrustes`, `withProcrustesHomeomorph`, `instCompactSpaceWithProcrustes`.
* `grassmannDist`, `grassmannDist_def`, `grassmannDist_nonneg`, `grassmannDist_self`,
  `grassmannDist_comm`, `sq_grassmannDist_eq_sum_sq_ascendingPrincipalAngles`,
  `grassmannDist_eq_zero_iff`, `grassmannDist_pos_iff`, `grassmannDist_triangle`,
  `grassmannDist_mapLinearIsometry`, `grassmannDist_mapLinearIsometryEquiv`,
  `grassmannDist_unitaryGroup_smul`, `grassmannDist_ambientInclusion`,
  `grassmannDist_ambientStabilization`, `grassmannDist_le_sqrt_rank_mul_pi_div_two`,
  `chordalDist_le_grassmannDist`, `procrustesDist_le_grassmannDist`,
  `grassmannDist_le_pi_div_two_mul_chordalDist`, `WithGrassmann`, `toWithGrassmann`,
  `ofWithGrassmann`, `instMetricSpaceWithGrassmann`, `dist_withGrassmann`,
  `dist_toWithGrassmann`, `withGrassmannHomeomorph`, `instCompactSpaceWithGrassmann`.
* Concrete witnesses on `finiteGrassmannian ℝ 1 2`: `instNontrivialWithProcrustesOneTwo`,
  `instNontrivialWithGrassmannOneTwo`, `procrustesDist_graph_one_neg_one_real`,
  `grassmannDist_graph_one_neg_one_real`, `procrustesDist_graph_zero_one_real`,
  `grassmannDist_graph_zero_one_real`.

## References

* Alberto Padoan, Jeremy Coulson, *Distances between finite-horizon linear behaviors*,
  arXiv:2503.22849 (2025) (source licensed under CC BY 4.0).
-/

public section

open Module Set Topology
open scoped InnerProductSpace Matrix

namespace TauCeti.finiteGrassmannian

noncomputable section

/-! ### 1. Procrustes Metric on `finiteGrassmannian 𝕜 r N` -/

section ProcrustesMetric

variable {𝕜 : Type*} [RCLike 𝕜] {r N M : ℕ}

/-- The canonical Procrustes distance
`d_P(V, W) = 2 * √(∑ i, sin (θ_i / 2) ^ 2) = √(2 * ∑ i, (1 - cos θ_i)) = min_Q ‖U - V Q‖_F`
between equal-rank subspaces `V, W : finiteGrassmannian 𝕜 r N`. -/
def procrustesDist (V W : finiteGrassmannian 𝕜 r N) : ℝ :=
  2 * √(∑ i : Fin r, Real.sin (ascendingPrincipalAngles V W i / 2) ^ 2)

/-- Definitional formula for `procrustesDist`. -/
theorem procrustesDist_def (V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist V W =
      2 * √(∑ i : Fin r, Real.sin (ascendingPrincipalAngles V W i / 2) ^ 2) := (rfl)

/-- Nonnegativity `0 ≤ procrustesDist V W`. -/
theorem procrustesDist_nonneg (V W : finiteGrassmannian 𝕜 r N) : 0 ≤ procrustesDist V W :=
  mul_nonneg zero_le_two (Real.sqrt_nonneg _)

/-- The Procrustes distance from any plane `V` to itself is zero. -/
@[simp, grind =] theorem procrustesDist_self (V : finiteGrassmannian 𝕜 r N) :
    procrustesDist V V = 0 := by simp [procrustesDist_def]

/-- Symmetry of `procrustesDist` in `(V, W)`. -/
theorem procrustesDist_comm (V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist V W = procrustesDist W V := by
  simp only [procrustesDist_def, ascendingPrincipalAngles_comm V W]

/-- Squared half-angle formula:
`procrustesDist V W ^ 2 = 4 * ∑ i : Fin r, Real.sin (ascendingPrincipalAngles V W i / 2) ^ 2`. -/
theorem sq_procrustesDist_eq_four_mul_sum_sq_sin_half (V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist V W ^ 2 =
      4 * ∑ i : Fin r, Real.sin (ascendingPrincipalAngles V W i / 2) ^ 2 := by
  rw [procrustesDist_def, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  norm_num

/-- Squared cosine formula:
`procrustesDist V W ^ 2 = 2 * ∑ i : Fin r, (1 - Real.cos (ascendingPrincipalAngles V W i))`. -/
theorem sq_procrustesDist_eq_two_mul_sum_one_sub_cos (V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist V W ^ 2 =
      2 * ∑ i : Fin r, (1 - Real.cos (ascendingPrincipalAngles V W i)) := by
  rw [sq_procrustesDist_eq_four_mul_sum_sq_sin_half, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := Real.cos_two_mul' (ascendingPrincipalAngles V W i / 2)
  rw [show 2 * (ascendingPrincipalAngles V W i / 2) = ascendingPrincipalAngles V W i by ring] at h
  linarith [Real.sin_sq_add_cos_sq (ascendingPrincipalAngles V W i / 2)]

/-- `procrustesDist V W = 0` if and only if `V = W`. -/
@[simp, grind =] theorem procrustesDist_eq_zero_iff {V W : finiteGrassmannian 𝕜 r N} :
    procrustesDist V W = 0 ↔ V = W := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ procrustesDist_self V⟩
  have hsq : procrustesDist V W ^ 2 = 0 := by rw [h]; norm_num
  rw [sq_procrustesDist_eq_four_mul_sum_sq_sin_half] at hsq
  have hsum : ∑ i : Fin r, Real.sin (ascendingPrincipalAngles V W i / 2) ^ 2 = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum
  rw [← ascendingPrincipalAngles_eq_zero_iff]
  ext i
  have hsin0 : Real.sin (ascendingPrincipalAngles V W i / 2) = 0 :=
    sq_eq_zero_iff.1 (hall i (Finset.mem_univ i))
  by_contra hne
  have hpos : 0 < ascendingPrincipalAngles V W i / 2 := by
    have := lt_of_le_of_ne (ascendingPrincipalAngles_nonneg V W i) (Ne.symm hne)
    linarith
  exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos
    (by linarith [ascendingPrincipalAngles_le_pi_div_two V W i, Real.pi_pos]))) hsin0

/-- `0 < procrustesDist V W` if and only if `V ≠ W`. -/
theorem procrustesDist_pos_iff {V W : finiteGrassmannian 𝕜 r N} :
    0 < procrustesDist V W ↔ V ≠ W := by
  rw [lt_iff_le_and_ne, and_iff_right (procrustesDist_nonneg V W), ne_comm, ne_eq,
    procrustesDist_eq_zero_iff]

private theorem sq_procrustesDist_eq_two_mul_sum_range_one_sub_cosPrincipalAngles
    {V W : finiteGrassmannian 𝕜 r N} {u v : Fin r → EuclideanSpace 𝕜 (Fin N)}
    (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v)
    (hV : Submodule.span 𝕜 (Set.range u) = V.toEuclidean)
    (hW : Submodule.span 𝕜 (Set.range v) = W.toEuclidean) :
    procrustesDist V W ^ 2 =
      2 * ∑ k ∈ Finset.range r, (1 - TauCeti.cosPrincipalAngles hu hv k) := by
  rw [sq_procrustesDist_eq_two_mul_sum_one_sub_cos, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cos_ascendingPrincipalAngles, hu.principalCosines_eq_cosPrincipalAngles hv hV hW]

/-- Triangle inequality for the Procrustes distance on `finiteGrassmannian 𝕜 r N`, proved via
aligned orthonormal frames and the orthogonal Procrustes optimality bound. -/
theorem procrustesDist_triangle (U V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist U W ≤ procrustesDist U V + procrustesDist V W := by
  obtain ⟨fU, hfU⟩ := frameSpan_toFullRankFrame_surjective U
  obtain ⟨fV, hfV⟩ := frameSpan_toFullRankFrame_surjective V
  obtain ⟨fW, hfW⟩ := frameSpan_toFullRankFrame_surjective W
  let u : Fin r → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (fU.val i)
  let v₀ : Fin r → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (fV.val i)
  let w₀ : Fin r → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (fW.val i)
  have hUspan : Submodule.span 𝕜 (Set.range u) = U.toEuclidean := by
    rw [← hfU, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hVspan₀ : Submodule.span 𝕜 (Set.range v₀) = V.toEuclidean := by
    rw [← hfV, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hWspan₀ : Submodule.span 𝕜 (Set.range w₀) = W.toEuclidean := by
    rw [← hfW, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  obtain ⟨v, hv, hVeq, hUV_in⟩ :=
    TauCeti.exists_orthonormal_span_eq_sum_inner_eq fU.property fV.property
  obtain ⟨w, hw, hWeq, hVW_in⟩ :=
    TauCeti.exists_orthonormal_span_eq_sum_inner_eq hv fW.property
  have hUV_sq : ∑ j : Fin r, ‖v j - u j‖ ^ 2 = procrustesDist U V ^ 2 := by
    rw [fU.property.sum_norm_sub_sq_eq hv, hUV_in, RCLike.ofReal_re, Fintype.card_fin,
      sq_procrustesDist_eq_two_mul_sum_range_one_sub_cosPrincipalAngles fU.property fV.property
        hUspan hVspan₀,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]
  have hVW_sq : ∑ j : Fin r, ‖w j - v j‖ ^ 2 = procrustesDist V W ^ 2 := by
    rw [hv.sum_norm_sub_sq_eq hw, hVW_in, RCLike.ofReal_re, Fintype.card_fin,
      sq_procrustesDist_eq_two_mul_sum_range_one_sub_cosPrincipalAngles hv fW.property
        (hVeq.trans hVspan₀) hWspan₀,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]
  have hUW_le : procrustesDist U W ^ 2 ≤ ∑ j : Fin r, ‖w j - u j‖ ^ 2 := by
    rw [sq_procrustesDist_eq_two_mul_sum_range_one_sub_cosPrincipalAngles fU.property fW.property
      hUspan hWspan₀]
    simpa only [Fintype.card_fin] using
      TauCeti.two_mul_sum_one_sub_cosPrincipalAngles_le_sum_norm_sub_sq fU.property fW.property hw
        fun j ↦ hWeq ▸ Submodule.subset_span ⟨j, rfl⟩
  let a : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j ↦ ‖v j - u j‖
  let b : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j ↦ ‖w j - v j‖
  let c : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j ↦ ‖w j - u j‖
  have ha : ‖a‖ = procrustesDist U V := by
    rw [EuclideanSpace.norm_eq, show ∑ j : Fin r, ‖a.ofLp j‖ ^ 2 = procrustesDist U V ^ 2 by
      simpa [a] using hUV_sq, Real.sqrt_sq (procrustesDist_nonneg U V)]
  have hb : ‖b‖ = procrustesDist V W := by
    rw [EuclideanSpace.norm_eq, show ∑ j : Fin r, ‖b.ofLp j‖ ^ 2 = procrustesDist V W ^ 2 by
      simpa [b] using hVW_sq, Real.sqrt_sq (procrustesDist_nonneg V W)]
  have hc_le : ‖c‖ ≤ ‖a + b‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
    have htri : ‖w j - u j‖ ≤ ‖v j - u j‖ + ‖w j - v j‖ := by
      have h1 := norm_add_le (w j - v j) (v j - u j)
      rw [sub_add_sub_cancel] at h1
      linarith
    have hnn : 0 ≤ ‖v j - u j‖ + ‖w j - v j‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa [a, b, c, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hnn] using
      pow_le_pow_left₀ (norm_nonneg _) htri 2
  calc procrustesDist U W ≤ ‖c‖ := by
        rw [EuclideanSpace.norm_eq]; exact Real.le_sqrt_of_sq_le (by simpa [c] using hUW_le)
    _ ≤ ‖a + b‖ := hc_le
    _ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    _ = procrustesDist U V + procrustesDist V W := by rw [ha, hb]

/-- Every Euclidean linear isometry preserves `procrustesDist`. -/
theorem procrustesDist_mapLinearIsometry
    (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist (mapLinearIsometry L V) (mapLinearIsometry L W) = procrustesDist V W := by
  simp only [procrustesDist_def, ascendingPrincipalAngles_mapLinearIsometry]

/-- Every Euclidean linear isometric equivalence preserves `procrustesDist`. -/
theorem procrustesDist_mapLinearIsometryEquiv
    (L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist (mapLinearIsometryEquiv L V) (mapLinearIsometryEquiv L W) =
      procrustesDist V W := by
  simp only [procrustesDist_def, ascendingPrincipalAngles_mapLinearIsometryEquiv]

/-- Diagonal invariance of `procrustesDist` under `Matrix.unitaryGroup (Fin N) 𝕜`. -/
theorem procrustesDist_unitaryGroup_smul (Q : Matrix.unitaryGroup (Fin N) 𝕜)
    (V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist (Q • V) (Q • W) = procrustesDist V W := by
  simp only [procrustesDist_def, ascendingPrincipalAngles_unitaryGroup_smul]

/-- Zero-padding coordinate `ambientInclusion` preserves `procrustesDist`. -/
theorem procrustesDist_ambientInclusion (h : N ≤ M) (V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist (ambientInclusion h V) (ambientInclusion h W) = procrustesDist V W := by
  simp only [procrustesDist_def, ascendingPrincipalAngles_ambientInclusion]

/-- One-step `ambientStabilization` preserves `procrustesDist`. -/
theorem procrustesDist_ambientStabilization (V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist (ambientStabilization V) (ambientStabilization W) = procrustesDist V W := by
  simp only [procrustesDist_def, ascendingPrincipalAngles_ambientStabilization]

/-- Sharp upper bound `procrustesDist V W ≤ √(2 * r)`. -/
theorem procrustesDist_le_sqrt_two_mul_rank (V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist V W ≤ √(2 * (r : ℝ)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_procrustesDist_eq_two_mul_sum_one_sub_cos]
  have hle : ∑ i : Fin r, (1 - Real.cos (ascendingPrincipalAngles V W i)) ≤ (r : ℝ) := by
    calc ∑ i : Fin r, (1 - Real.cos (ascendingPrincipalAngles V W i))
        ≤ ∑ _i : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have := Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [ascendingPrincipalAngles_nonneg V W i, Real.pi_pos],
              ascendingPrincipalAngles_le_pi_div_two V W i⟩
          linarith
      _ = (r : ℝ) := by simp
  linarith

/-- Lower comparison with the chordal metric: `chordalDist V W ≤ procrustesDist V W`. -/
theorem chordalDist_le_procrustesDist (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist V W ≤ procrustesDist V W := by
  refine (sq_le_sq₀ (chordalDist_nonneg V W) (procrustesDist_nonneg V W)).1 ?_
  rw [sq_chordalDist_eq_sum_sq_sin_ascendingPrincipalAngles,
    sq_procrustesDist_eq_four_mul_sum_sq_sin_half, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set θ := ascendingPrincipalAngles V W i
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hcos_sq : Real.cos (θ / 2) ^ 2 ≤ 1 := by
    nlinarith [Real.cos_le_one (θ / 2), Real.neg_one_le_cos (θ / 2)]
  rw [hsin]
  nlinarith [sq_nonneg (Real.sin (θ / 2))]

/-- Upper comparison with the chordal metric: `procrustesDist V W ≤ √2 * chordalDist V W`. -/
theorem procrustesDist_le_sqrt_two_mul_chordalDist (V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist V W ≤ √2 * chordalDist V W := by
  refine (sq_le_sq₀ (procrustesDist_nonneg V W)
    (mul_nonneg (Real.sqrt_nonneg _) (chordalDist_nonneg V W))).1 ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two, sq_procrustesDist_eq_two_mul_sum_one_sub_cos,
    sq_chordalDist_eq_sum_sq_sin_ascendingPrincipalAngles, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set θ := ascendingPrincipalAngles V W i
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [ascendingPrincipalAngles_nonneg V W i, Real.pi_pos],
      ascendingPrincipalAngles_le_pi_div_two V W i⟩
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hsin_sq]
  nlinarith [Real.cos_le_one θ]

end ProcrustesMetric

section WithProcrustes

/-- Type carrier equipping `finiteGrassmannian 𝕜 r N` with its Procrustes `MetricSpace` structure
(`dist x y = procrustesDist (ofWithProcrustes x) (ofWithProcrustes y)`). -/
@[ext]
structure WithProcrustes (𝕜 : Type*) [RCLike 𝕜] (r N : ℕ) where
  /-- Underlying `r`-plane in `finiteGrassmannian 𝕜 r N`. -/
  val : finiteGrassmannian 𝕜 r N

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- Canonical equivalence from `finiteGrassmannian 𝕜 r N` to `WithProcrustes 𝕜 r N`. -/
def toWithProcrustes : finiteGrassmannian 𝕜 r N ≃ WithProcrustes 𝕜 r N :=
  ⟨WithProcrustes.mk, WithProcrustes.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical equivalence from `WithProcrustes 𝕜 r N` to `finiteGrassmannian 𝕜 r N`. -/
def ofWithProcrustes : WithProcrustes 𝕜 r N ≃ finiteGrassmannian 𝕜 r N := toWithProcrustes.symm

/-- The inverse of `toWithProcrustes` is `ofWithProcrustes`. -/
@[simp] theorem toWithProcrustes_symm_eq :
    (toWithProcrustes (𝕜 := 𝕜) (r := r) (N := N)).symm = ofWithProcrustes := (rfl)

/-- The inverse of `ofWithProcrustes` is `toWithProcrustes`. -/
@[simp] theorem ofWithProcrustes_symm_eq :
    (ofWithProcrustes (𝕜 := 𝕜) (r := r) (N := N)).symm = toWithProcrustes := (rfl)

/-- Applying `ofWithProcrustes` after `toWithProcrustes` returns the original plane. -/
@[simp, grind =] theorem ofWithProcrustes_toWithProcrustes (V : finiteGrassmannian 𝕜 r N) :
    ofWithProcrustes (toWithProcrustes V) = V := (rfl)

/-- Applying `toWithProcrustes` after `ofWithProcrustes` returns the original element. -/
@[simp, grind =] theorem toWithProcrustes_ofWithProcrustes (x : WithProcrustes 𝕜 r N) :
    toWithProcrustes (ofWithProcrustes x) = x := (rfl)

/-- Procrustes `MetricSpace` structure on `WithProcrustes 𝕜 r N`. -/
instance instMetricSpaceWithProcrustes : MetricSpace (WithProcrustes 𝕜 r N) where
  dist x y := procrustesDist (ofWithProcrustes x) (ofWithProcrustes y)
  dist_self x := procrustesDist_self (ofWithProcrustes x)
  dist_comm x y := procrustesDist_comm (ofWithProcrustes x) (ofWithProcrustes y)
  dist_triangle x y z :=
    procrustesDist_triangle (ofWithProcrustes x) (ofWithProcrustes y) (ofWithProcrustes z)
  eq_of_dist_eq_zero h := ofWithProcrustes.injective (procrustesDist_eq_zero_iff.1 h)

/-- Distance on `WithProcrustes 𝕜 r N` equals `procrustesDist` on underlying planes. -/
@[simp, grind =] theorem dist_withProcrustes (x y : WithProcrustes 𝕜 r N) :
    dist x y = procrustesDist (ofWithProcrustes x) (ofWithProcrustes y) := (rfl)

/-- Distance between `toWithProcrustes V` and `toWithProcrustes W` equals `procrustesDist V W`. -/
@[grind =] theorem dist_toWithProcrustes (V W : finiteGrassmannian 𝕜 r N) :
    dist (toWithProcrustes V) (toWithProcrustes W) = procrustesDist V W := (rfl)

/-- Canonical homeomorphism `WithProcrustes 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r N`. -/
def withProcrustesHomeomorph : WithProcrustes 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r N where
  toEquiv := ofWithProcrustes
  continuous_toFun := by
    have hlip :
        LipschitzWith 1 (fun x : WithProcrustes 𝕜 r N ↦ toWithChordal (ofWithProcrustes x)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [dist_toWithChordal, dist_withProcrustes] using
          chordalDist_le_procrustesDist (ofWithProcrustes x) (ofWithProcrustes y)
    exact (withChordalHomeomorph.continuous.comp hlip.continuous).congr fun x ↦ by
      rw [Function.comp_apply, withChordalHomeomorph_apply, ofWithChordal_toWithChordal]; rfl
  continuous_invFun := by
    have hlip : LipschitzWith ⟨√2, Real.sqrt_nonneg _⟩
        (fun x : WithChordal 𝕜 r N ↦ toWithProcrustes (ofWithChordal x)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_toWithProcrustes, dist_withChordal]
        exact procrustesDist_le_sqrt_two_mul_chordalDist (ofWithChordal x) (ofWithChordal y)
    exact (hlip.continuous.comp withChordalHomeomorph.symm.continuous).congr fun V ↦ by
      rw [Function.comp_apply, withChordalHomeomorph_symm_apply, ofWithChordal_toWithChordal]; rfl

/-- Evaluation of `withProcrustesHomeomorph` is `ofWithProcrustes`. -/
@[simp, grind =] theorem withProcrustesHomeomorph_apply (x : WithProcrustes 𝕜 r N) :
    withProcrustesHomeomorph x = ofWithProcrustes x := (rfl)

/-- Evaluation of `withProcrustesHomeomorph.symm` is `toWithProcrustes`. -/
@[simp, grind =] theorem withProcrustesHomeomorph_symm_apply (V : finiteGrassmannian 𝕜 r N) :
    withProcrustesHomeomorph.symm V = toWithProcrustes V := (rfl)

/-- `WithProcrustes 𝕜 r N` is a compact metric space. -/
instance instCompactSpaceWithProcrustes : CompactSpace (WithProcrustes 𝕜 r N) :=
  withProcrustesHomeomorph.symm.compactSpace

end WithProcrustes

/-! ### 2. Private Machinery for the Grassmann Geodesic Triangle Inequality -/

section UnitaryArcHelpers

private theorem starProjectionMap_idem {r M : ℕ} (A : finiteGrassmannian ℂ r M)
    (x : EuclideanSpace ℂ (Fin M)) :
    starProjectionMap A (starProjectionMap A x) = starProjectionMap A x := by
  have h := DFunLike.congr_fun (isIdempotentElem_starProjectionMap A).eq x
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using h

private def subspaceRefl {r M : ℕ} (A : finiteGrassmannian ℂ r M) :
    EuclideanSpace ℂ (Fin M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M) where
  toFun x := (2 : ℂ) • starProjectionMap A x - x
  invFun x := (2 : ℂ) • starProjectionMap A x - x
  left_inv x := by simp only [map_sub, map_smul, starProjectionMap_idem]; module
  right_inv x := by simp only [map_sub, map_smul, starProjectionMap_idem]; module
  map_add' x y := by simp only [map_add]; module
  map_smul' c x := by simp only [map_smul, RingHom.id_apply]; module
  norm_map' x := by
    have hP : starProjectionMap A x = A.toEuclidean.starProjection x := by
      rw [starProjectionMap_def]
    have horth : ⟪A.toEuclidean.starProjection x, x - A.toEuclidean.starProjection x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal A.toEuclidean _).1
        (A.toEuclidean.sub_starProjection_mem_orthogonal x) _
        (A.toEuclidean.starProjection_apply_mem x)
    have hsq : ‖(2 : ℂ) • starProjectionMap A x - x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [show (2 : ℂ) • starProjectionMap A x - x =
        A.toEuclidean.starProjection x - (x - A.toEuclidean.starProjection x) by rw [hP]; module,
        @norm_sub_sq ℂ, horth, map_zero, mul_zero, sub_zero]
      conv_rhs => rw [show x = A.toEuclidean.starProjection x +
        (x - A.toEuclidean.starProjection x) by abel]
      rw [@norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private theorem subspaceRefl_trans_self {r M : ℕ} (A : finiteGrassmannian ℂ r M) :
    (subspaceRefl A).trans (subspaceRefl A) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin M)) := by
  apply LinearIsometryEquiv.ext
  intro x
  exact (subspaceRefl A).left_inv x

private theorem subspaceRefl_mapLinearIsometryEquiv {r M : ℕ}
    (L : EuclideanSpace ℂ (Fin M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M))
    (A : finiteGrassmannian ℂ r M) :
    subspaceRefl (mapLinearIsometryEquiv L A) = (L.symm.trans (subspaceRefl A)).trans L := by
  apply LinearIsometryEquiv.ext
  intro x
  have hproj : starProjectionMap (mapLinearIsometryEquiv L A) x =
      L (starProjectionMap A (L.symm x)) := by
    rw [starProjectionMap_def, starProjectionMap_def]
    have hmem : L (A.toEuclidean.starProjection (L.symm x)) ∈
        (mapLinearIsometryEquiv L A).toEuclidean := by
      rw [mapLinearIsometryEquiv_apply, toEuclidean_mapLinearIsometry]
      exact ⟨A.toEuclidean.starProjection (L.symm x),
        A.toEuclidean.starProjection_apply_mem _, rfl⟩
    have horth : x - L (A.toEuclidean.starProjection (L.symm x)) ∈
        (mapLinearIsometryEquiv L A).toEuclideanᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [mapLinearIsometryEquiv_apply, toEuclidean_mapLinearIsometry] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have h1 : L.toLinearIsometry.toLinearMap z = L z := rfl
      rw [h1, show x - L (A.toEuclidean.starProjection (L.symm x)) =
          L (L.symm x - A.toEuclidean.starProjection (L.symm x)) by
          rw [map_sub, L.apply_symm_apply], L.inner_map_map]
      exact (Submodule.mem_orthogonal A.toEuclidean _).1
        (A.toEuclidean.sub_starProjection_mem_orthogonal (L.symm x)) z hz
    have hsub : (mapLinearIsometryEquiv L A).toEuclidean.starProjection x -
        L (A.toEuclidean.starProjection (L.symm x)) ∈
        (mapLinearIsometryEquiv L A).toEuclidean ⊓
          (mapLinearIsometryEquiv L A).toEuclideanᗮ :=
      ⟨Submodule.sub_mem _ ((mapLinearIsometryEquiv L A).toEuclidean.starProjection_apply_mem x)
        hmem, by
        rw [show (mapLinearIsometryEquiv L A).toEuclidean.starProjection x -
            L (A.toEuclidean.starProjection (L.symm x)) =
          (x - L (A.toEuclidean.starProjection (L.symm x))) -
            (x - (mapLinearIsometryEquiv L A).toEuclidean.starProjection x) by abel]
        exact Submodule.sub_mem _ horth
          ((mapLinearIsometryEquiv L A).toEuclidean.sub_starProjection_mem_orthogonal x)⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hsub
    exact sub_eq_zero.1 hsub
  simp only [subspaceRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, LinearIsometryEquiv.trans_apply, hproj, map_sub, map_smul,
    LinearIsometryEquiv.apply_symm_apply]

private def rclikeToComplex {𝕜 : Type*} [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun z := ⟨RCLike.re z, RCLike.im z⟩
  map_one' := by apply Complex.ext <;> simp
  map_mul' x y := by
    apply Complex.ext
    · simp only [Complex.mul_re, RCLike.mul_re]
    · simp only [Complex.mul_im, RCLike.mul_im]
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp

private theorem rclikeToComplex_star {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    rclikeToComplex (star x) = star (rclikeToComplex x) := by
  apply Complex.ext <;> simp [rclikeToComplex, RCLike.star_def]

private theorem rclikeToComplex_ofReal {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    rclikeToComplex (r : 𝕜) = (r : ℂ) := by
  apply Complex.ext <;> simp [rclikeToComplex]

private theorem inner_map_rclikeToComplex {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (x y : EuclideanSpace 𝕜 (Fin N)) :
    ⟪(WithLp.toLp 2 fun j ↦ rclikeToComplex (x.ofLp j) : EuclideanSpace ℂ (Fin N)),
      (WithLp.toLp 2 fun j ↦ rclikeToComplex (y.ofLp j) : EuclideanSpace ℂ (Fin N))⟫_ℂ =
      rclikeToComplex ⟪x, y⟫_𝕜 := by
  simp only [PiLp.inner_apply, map_sum, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, ← RCLike.star_def, ← RCLike.star_def, rclikeToComplex_star]

private theorem orthonormal_complexify {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}
    {u : Fin r → EuclideanSpace 𝕜 (Fin N)} (hu : Orthonormal 𝕜 u) :
    Orthonormal ℂ (fun i ↦ (WithLp.toLp 2 fun j ↦ rclikeToComplex ((u i).ofLp j) :
      EuclideanSpace ℂ (Fin N))) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_map_rclikeToComplex, (orthonormal_iff_ite.1 hu) i j]
  split_ifs <;> simp

private theorem ascendingPrincipalAngles_complexify_frames {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}
    {V W : finiteGrassmannian 𝕜 r N} {u v : Fin r → EuclideanSpace 𝕜 (Fin N)}
    (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v)
    (hV : Submodule.span 𝕜 (Set.range u) = V.toEuclidean)
    (hW : Submodule.span 𝕜 (Set.range v) = W.toEuclidean) :
    let u' : Fin r → EuclideanSpace ℂ (Fin N) :=
      fun i ↦ WithLp.toLp 2 fun j ↦ rclikeToComplex ((u i).ofLp j)
    let v' : Fin r → EuclideanSpace ℂ (Fin N) :=
      fun i ↦ WithLp.toLp 2 fun j ↦ rclikeToComplex ((v i).ofLp j)
    ascendingPrincipalAngles
      (frameSpan (finiteOrthonormalFrame.toFullRankFrame
        ⟨fun i ↦ (u' i).ofLp, orthonormal_complexify hu⟩))
      (frameSpan (finiteOrthonormalFrame.toFullRankFrame
        ⟨fun i ↦ (v' i).ofLp, orthonormal_complexify hv⟩)) =
    ascendingPrincipalAngles V W := by
  intro u' v'
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · ext i; exact Fin.elim0 i
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hu' := orthonormal_complexify hu
  have hv' := orthonormal_complexify hv
  let V' := frameSpan (finiteOrthonormalFrame.toFullRankFrame ⟨fun i ↦ (u' i).ofLp, hu'⟩)
  let W' := frameSpan (finiteOrthonormalFrame.toFullRankFrame ⟨fun i ↦ (v' i).ofLp, hv'⟩)
  have hV' : Submodule.span ℂ (Set.range u') = V'.toEuclidean := by
    rw [toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hW' : Submodule.span ℂ (Set.range v') = W'.toEuclidean := by
    rw [toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  let O := TauCeti.overlapOperator 𝕜 u v
  let O' := TauCeti.overlapOperator ℂ u' v'
  let e : OrthonormalBasis (Fin r) 𝕜 (EuclideanSpace 𝕜 (Fin r)) :=
    O.rightSingularBasis.reindex (finCongr finrank_euclideanSpace_fin)
  let e'fun : Fin r → EuclideanSpace ℂ (Fin r) :=
    fun i ↦ WithLp.toLp 2 fun j ↦ rclikeToComplex ((e i).ofLp j)
  have he'_orth : Orthonormal ℂ e'fun := orthonormal_complexify e.orthonormal
  let e' : OrthonormalBasis (Fin r) ℂ (EuclideanSpace ℂ (Fin r)) :=
    (basisOfLinearIndependentOfCardEqFinrank he'_orth.linearIndependent
      (by simp)).toOrthonormalBasis (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank])
  have he'_apply (i : Fin r) : e' i = e'fun i := by
    simp [e', Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hO'_map (x : EuclideanSpace 𝕜 (Fin r)) :
      O' (WithLp.toLp 2 fun j ↦ rclikeToComplex (x.ofLp j)) =
        WithLp.toLp 2 fun a ↦ rclikeToComplex ((O x).ofLp a) := by
    ext a
    simp only [O, O', TauCeti.overlapOperator_def, LinearMap.comp_apply, TauCeti.synthesisMap_apply,
      map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, TauCeti.analysisMap_apply]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [map_mul, inner_map_rclikeToComplex]
  have hadj_map (y : EuclideanSpace 𝕜 (Fin r)) :
      LinearMap.adjoint O' (WithLp.toLp 2 fun j ↦ rclikeToComplex (y.ofLp j)) =
        WithLp.toLp 2 fun a ↦ rclikeToComplex ((LinearMap.adjoint O y).ofLp a) := by
    refine ext_inner_right ℂ fun z ↦ ?_
    rw [← (EuclideanSpace.basisFun (Fin r) ℂ).sum_repr' z, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inner_smul_right, inner_smul_right]
    congr 1
    have heb : EuclideanSpace.basisFun (Fin r) ℂ b =
        WithLp.toLp 2 fun j ↦ rclikeToComplex ((EuclideanSpace.basisFun (Fin r) 𝕜 b).ofLp j) := by
      ext j; simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
      split_ifs <;> simp
    rw [heb, LinearMap.adjoint_inner_left, hO'_map, inner_map_rclikeToComplex,
      inner_map_rclikeToComplex, ← LinearMap.adjoint_inner_left]
  have he'_eig (i : Fin r) :
      (LinearMap.adjoint O' ∘ₗ O') (e' i) = ((O.singularValues i.val ^ 2 : ℝ) : ℂ) • e' i := by
    rw [he'_apply, LinearMap.comp_apply, hO'_map, hadj_map]
    ext a
    let i₀ : Fin (finrank 𝕜 (EuclideanSpace 𝕜 (Fin r))) :=
      (finCongr finrank_euclideanSpace_fin).symm i
    have hi₀_val : i₀.val = i.val := rfl
    have ha := congrArg (fun z : EuclideanSpace 𝕜 (Fin r) ↦ z.ofLp a)
      (O.adjoint_comp_self_rightSingularBasis i₀)
    simp only [LinearMap.comp_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at ha
    change rclikeToComplex ((LinearMap.adjoint O (O (e i))).ofLp a) =
      ((O.singularValues i.val ^ 2 : ℝ) : ℂ) * rclikeToComplex ((e i).ofLp a)
    have hei : e i = O.rightSingularBasis i₀ := by
      simp [e, i₀, OrthonormalBasis.reindex_apply]
    rw [hei, ha, map_mul, hi₀_val, rclikeToComplex_ofReal]
  ext i
  rw [ascendingPrincipalAngles_eq_arccos_principalCosines,
    ascendingPrincipalAngles_eq_arccos_principalCosines,
    hu'.principalCosines_eq_cosPrincipalAngles hv' hV' hW',
    hu.principalCosines_eq_cosPrincipalAngles hv hV hW,
    TauCeti.cosPrincipalAngles_def, TauCeti.cosPrincipalAngles_def]
  have hsq := O'.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e'
    (fun _ _ hj ↦ O.sq_singularValues_antitone hj) he'_eig i
  rw [(sq_eq_sq₀ (O'.singularValues_nonneg i.val) (O.singularValues_nonneg i.val)).1 hsq]

/-- Block-diagonal 2×2 unitary change-of-basis sending `(e_i, e_{r+i})` to
`(e_i ± I • e_{r+i}) / √2` for `i < r`, and fixing `e_k` for `2 * r ≤ k`. -/
private def pairDiagUnitary {r M : ℕ} (h2r : 2 * r ≤ M) :
    EuclideanSpace ℂ (Fin M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M) :=
  let s2 : ℂ := ((1 / √2 : ℝ) : ℂ)
  have hs2 : s2 * s2 = (1 / 2 : ℂ) := by
    simp only [s2]
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hs2n : ‖s2‖ ^ 2 = (1 / 2 : ℝ) := by
    simp only [s2, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √2),
      div_pow, one_pow, Real.sq_sqrt zero_le_two]
  { toFun := fun x ↦ WithLp.toLp 2 fun k : Fin M ↦
      if h1 : k.val < r then s2 * (x.ofLp k + x.ofLp ⟨r + k.val, by omega⟩)
      else if h2 : k.val < 2 * r then s2 * Complex.I * (x.ofLp ⟨k.val - r, by omega⟩ - x.ofLp k)
      else x.ofLp k
    invFun := fun y ↦ WithLp.toLp 2 fun k : Fin M ↦
      if h1 : k.val < r then s2 * (y.ofLp k - Complex.I * y.ofLp ⟨r + k.val, by omega⟩)
      else if h2 : k.val < 2 * r then s2 * (y.ofLp ⟨k.val - r, by omega⟩ + Complex.I * y.ofLp k)
      else y.ofLp k
    left_inv := fun x ↦ by
      ext k
      by_cases h1 : k.val < r
      · have h1' : ¬ (r + k.val < r) := by omega
        have h2' : r + k.val < 2 * r := by omega
        have hsub : (⟨r + k.val - r, by omega⟩ : Fin M) = k := Fin.ext (by simp)
        simp only [h1, ↓reduceDIte, h1', h2', hsub]
        linear_combination (x.ofLp k + x.ofLp ⟨r + k.val, by omega⟩) * hs2 +
          (-(s2 * s2 * (x.ofLp k - x.ofLp ⟨r + k.val, by omega⟩))) * Complex.I_sq +
          (x.ofLp k - x.ofLp ⟨r + k.val, by omega⟩) * hs2
      · by_cases h2 : k.val < 2 * r
        · have h1' : k.val - r < r := by omega
          have hadd : (⟨r + (k.val - r), by omega⟩ : Fin M) = k := Fin.ext (by dsimp; omega)
          simp only [h1, h2, ↓reduceDIte, h1', hadd]
          linear_combination (x.ofLp ⟨k.val - r, by omega⟩ + x.ofLp k) * hs2 +
            (s2 * s2 * (x.ofLp ⟨k.val - r, by omega⟩ - x.ofLp k)) * Complex.I_sq +
            (-(x.ofLp ⟨k.val - r, by omega⟩ - x.ofLp k)) * hs2
        · simp [h1, h2]
    right_inv := fun y ↦ by
      ext k
      by_cases h1 : k.val < r
      · have h1' : ¬ (r + k.val < r) := by omega
        have h2' : r + k.val < 2 * r := by omega
        have hsub : (⟨r + k.val - r, by omega⟩ : Fin M) = k := Fin.ext (by simp)
        simp only [h1, ↓reduceDIte, h1', h2', hsub]
        linear_combination (2 * y.ofLp k) * hs2
      · by_cases h2 : k.val < 2 * r
        · have h1' : k.val - r < r := by omega
          have hadd : (⟨r + (k.val - r), by omega⟩ : Fin M) = k := Fin.ext (by dsimp; omega)
          simp only [h1, h2, ↓reduceDIte, h1', hadd]
          linear_combination -(2 * s2 * s2 * y.ofLp k) * Complex.I_sq + (2 * y.ofLp k) * hs2
        · simp [h1, h2]
    map_add' := fun x y ↦ by
      ext k; simp only [WithLp.ofLp_add, Pi.add_apply]
      split_ifs <;> ring
    map_smul' := fun c x ↦ by
      ext k; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring
    norm_map' := fun x ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      let s1 : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ k.val < r
      let s2f : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ r ≤ k.val ∧ k.val < 2 * r
      let s3 : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ 2 * r ≤ k.val
      have hpart (f : Fin M → ℝ) :
          ∑ k : Fin M, f k = (∑ k ∈ s1, f k) + (∑ k ∈ s2f, f k) + (∑ k ∈ s3, f k) := by
        have hd12 : Disjoint s1 s2f := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by omega
        have hd123 : Disjoint (s1 ∪ s2f) s3 := Finset.disjoint_left.2 fun k hk1 hk3 ↦ by
          simp only [s1, s2f, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and] at hk1 hk3; omega
        have hun : (s1 ∪ s2f) ∪ s3 = Finset.univ := by
          ext k; simp only [s1, s2f, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; omega
        rw [← hun, Finset.sum_union hd123, Finset.sum_union hd12]
      have hbij (f : Fin M → ℝ) :
          ∑ k ∈ s2f, f k = ∑ k ∈ s1, if hk : r + k.val < M then f ⟨r + k.val, hk⟩ else 0 := by
        symm
        refine Finset.sum_bij
          (fun k hk ↦ (⟨r + k.val, by
            have hkr : k.val < r := (Finset.mem_filter.1 hk).2; omega⟩ : Fin M))
          (fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            have hkr : k.val < r := (Finset.mem_filter.1 hk).2
            dsimp; omega⟩)
          (fun k₁ _ k₂ _ h ↦ Fin.ext (by
            have hv : r + k₁.val = r + k₂.val := congrArg Fin.val h; omega))
          (fun k hk ↦ ⟨⟨k.val - r, by
            have hkr : r ≤ k.val ∧ k.val < 2 * r := (Finset.mem_filter.1 hk).2; omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by
              have hkr : r ≤ k.val ∧ k.val < 2 * r := (Finset.mem_filter.1 hk).2; dsimp; omega⟩,
            Fin.ext (by
              have hkr : r ≤ k.val ∧ k.val < 2 * r := (Finset.mem_filter.1 hk).2; simp; omega)⟩)
          (fun k hk ↦ by
            have hkr : k.val < r := (Finset.mem_filter.1 hk).2
            have hlt : r + k.val < M := by omega
            simp only [hlt, ↓reduceDIte])
      rw [hpart, hpart, hbij, hbij, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : k.val < r := (Finset.mem_filter.1 hk).2
        have hlt : r + k.val < M := by omega
        have hk1' : ¬ (r + k.val < r) := by omega
        have hk2' : r + k.val < 2 * r := by omega
        have hsub : (⟨r + k.val - r, by omega⟩ : Fin M) = k := Fin.ext (by simp)
        simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
          hlt, hk1, ↓reduceDIte, hk1', hk2', hsub, norm_mul, Complex.norm_I, mul_one, mul_pow, hs2n]
        have hpar := parallelogram_law_with_norm ℂ (x.ofLp k) (x.ofLp ⟨r + k.val, hlt⟩)
        linarith
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk3 : 2 * r ≤ k.val := (Finset.mem_filter.1 hk).2
        have hk1 : ¬ k.val < r := by omega
        have hk2 : ¬ k.val < 2 * r := by omega
        simp [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hk1, hk2] }

/-- Reflection-product spectral identity on `finiteGrassmannian ℂ r M` (`2 * r ≤ M`). -/
private theorem exists_eigenbasis_subspaceRefl_trans {r M : ℕ} (h2r : 2 * r ≤ M)
    (A B : finiteGrassmannian ℂ r M) :
    ∃ (b : OrthonormalBasis (Fin M) ℂ (EuclideanSpace ℂ (Fin M))) (μ : Fin M → ℂ),
      (∀ k, ((subspaceRefl B).trans (subspaceRefl A)) (b k) = μ k • b k) ∧
      (∀ k, ‖μ k‖ = 1) ∧
      ∑ k : Fin M, Complex.arg (μ k) ^ 2 = 8 * ∑ i : Fin r, ascendingPrincipalAngles A B i ^ 2 := by
  set θ : Fin r → ℝ := ascendingPrincipalAngles A B
  set e : OrthonormalBasis (Fin M) ℂ (EuclideanSpace ℂ (Fin M)) :=
    EuclideanSpace.basisFun (Fin M) ℂ
  let idx₁ : Fin r → Fin M := fun i ↦ ⟨i.val, by omega⟩
  let idx₂ : Fin r → Fin M := fun i ↦ ⟨r + i.val, by omega⟩
  let u₀ : Fin r → EuclideanSpace ℂ (Fin M) := fun i ↦ e (idx₁ i)
  let v₀ : Fin r → EuclideanSpace ℂ (Fin M) := fun i ↦
    (Real.cos (θ i) : ℂ) • e (idx₁ i) + (Real.sin (θ i) : ℂ) • e (idx₂ i)
  have h12_ne (i j : Fin r) : idx₁ i ≠ idx₂ j := by simp [idx₁, idx₂, Fin.ext_iff]; omega
  have hu₀ : Orthonormal ℂ u₀ := by
    rw [orthonormal_iff_ite]; intro i j
    have hinj : idx₁ i = idx₁ j ↔ i = j := by simp [idx₁, Fin.ext_iff]
    simpa [u₀, hinj] using (orthonormal_iff_ite.1 e.orthonormal) (idx₁ i) (idx₁ j)
  have hv₀ : Orthonormal ℂ v₀ := by
    rw [orthonormal_iff_ite]; intro i j
    have he := orthonormal_iff_ite.1 e.orthonormal
    have h11 : ⟪e (idx₁ i), e (idx₁ j)⟫_ℂ = if i = j then 1 else 0 := by
      simpa [idx₁, Fin.ext_iff] using he (idx₁ i) (idx₁ j)
    have h22 : ⟪e (idx₂ i), e (idx₂ j)⟫_ℂ = if i = j then 1 else 0 := by
      simpa [idx₂, Fin.ext_iff] using he (idx₂ i) (idx₂ j)
    have h12 : ⟪e (idx₁ i), e (idx₂ j)⟫_ℂ = 0 := by simp [he, h12_ne i j]
    have h21 : ⟪e (idx₂ i), e (idx₁ j)⟫_ℂ = 0 := by simp [he, (h12_ne j i).symm]
    simp only [v₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, h11, h22, h12, h21, mul_zero, add_zero, zero_add]
    split_ifs with hij
    · subst hij; norm_cast; linarith [Real.sin_sq_add_cos_sq (θ i)]
    · simp
  let A₀ : finiteGrassmannian ℂ r M :=
    frameSpan (finiteOrthonormalFrame.toFullRankFrame ⟨fun i ↦ (u₀ i).ofLp, hu₀⟩)
  let B₀ : finiteGrassmannian ℂ r M :=
    frameSpan (finiteOrthonormalFrame.toFullRankFrame ⟨fun i ↦ (v₀ i).ofLp, hv₀⟩)
  have hA₀_span : Submodule.span ℂ (Set.range u₀) = A₀.toEuclidean := by
    rw [toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hB₀_span : Submodule.span ℂ (Set.range v₀) = B₀.toEuclidean := by
    rw [toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hθ_eq : ascendingPrincipalAngles A₀ B₀ = θ := by
    let O₀ := TauCeti.overlapOperator ℂ u₀ v₀
    let er := EuclideanSpace.basisFun (Fin r) ℂ
    have huv (i j : Fin r) : ⟪u₀ i, v₀ j⟫_ℂ = if i = j then (Real.cos (θ i) : ℂ) else 0 := by
      have he := orthonormal_iff_ite.1 e.orthonormal
      have h11 : ⟪e (idx₁ i), e (idx₁ j)⟫_ℂ = if i = j then 1 else 0 := by
        simpa [idx₁, Fin.ext_iff] using he (idx₁ i) (idx₁ j)
      have h12 : ⟪e (idx₁ i), e (idx₂ j)⟫_ℂ = 0 := by simp [he, h12_ne i j]
      simp only [u₀, v₀, inner_add_right, inner_smul_right, h11, h12, mul_zero, add_zero]
      split_ifs with hij
      · subst hij; simp
      · simp
    have hO₀_er (j : Fin r) : O₀ (er j) = (Real.cos (θ j) : ℂ) • er j := by
      ext i
      simp only [O₀, er, TauCeti.overlapOperator_def, LinearMap.comp_apply,
        TauCeti.analysisMap_apply, TauCeti.synthesisMap_apply, EuclideanSpace.basisFun_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp only [↓reduceIte, one_smul, huv i j]
      split_ifs with hij
      · subst hij; simp
      · simp
    have hO₀_adj (j : Fin r) : (LinearMap.adjoint O₀ ∘ₗ O₀) (er j) =
        ((Real.cos (θ j) ^ 2 : ℝ) : ℂ) • er j := by
      refine ext_inner_right ℂ fun z ↦ ?_
      rw [← er.sum_repr' z, inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, inner_smul_right, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
        hO₀_er j, hO₀_er i, inner_smul_left, inner_smul_right, inner_smul_left,
        Complex.conj_ofReal, Complex.conj_ofReal, (orthonormal_iff_ite.1 er.orthonormal) j i]
      split_ifs with hij
      · subst hij; push_cast; ring
      · simp
    have hcos_anti : Antitone (fun j : Fin r ↦ Real.cos (θ j) ^ 2) := fun i j hij ↦ by
      have hi : θ i ∈ Set.Icc 0 Real.pi := ⟨ascendingPrincipalAngles_nonneg A B i,
        (ascendingPrincipalAngles_le_pi_div_two A B i).trans (by linarith [Real.pi_pos])⟩
      have hj : θ j ∈ Set.Icc 0 Real.pi := ⟨ascendingPrincipalAngles_nonneg A B j,
        (ascendingPrincipalAngles_le_pi_div_two A B j).trans (by linarith [Real.pi_pos])⟩
      have hnn := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [ascendingPrincipalAngles_nonneg A B j, Real.pi_pos],
          ascendingPrincipalAngles_le_pi_div_two A B j⟩
      exact pow_le_pow_left₀ hnn
        (Real.strictAntiOn_cos.antitoneOn hi hj (ascendingPrincipalAngles_monotone A B hij)) 2
    ext i
    rw [ascendingPrincipalAngles_eq_arccos_principalCosines,
      hu₀.principalCosines_eq_cosPrincipalAngles hv₀ hA₀_span hB₀_span,
      TauCeti.cosPrincipalAngles_def]
    have hsq := O₀.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis er hcos_anti hO₀_adj i
    have hcos_nn := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [ascendingPrincipalAngles_nonneg A B i, Real.pi_pos],
        ascendingPrincipalAngles_le_pi_div_two A B i⟩
    rw [(sq_eq_sq₀ (O₀.singularValues_nonneg i.val) hcos_nn).1 hsq]
    exact Real.arccos_cos (ascendingPrincipalAngles_nonneg A B i)
      ((ascendingPrincipalAngles_le_pi_div_two A B i).trans (by linarith [Real.pi_pos]))
  obtain ⟨Q, hQA, hQB⟩ := exists_unitaryGroup_smul_eq_iff_ascendingPrincipalAngles_eq.2 hθ_eq.symm
  let L : EuclideanSpace ℂ (Fin M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv Q
  have hLA : mapLinearIsometryEquiv L A = A₀ :=
    (mapLinearIsometryEquiv_unitary Q A).trans hQA
  have hLB : mapLinearIsometryEquiv L B = B₀ :=
    (mapLinearIsometryEquiv_unitary Q B).trans hQB
  let b₀ : OrthonormalBasis (Fin M) ℂ (EuclideanSpace ℂ (Fin M)) := e.map (pairDiagUnitary h2r)
  let s2 : ℂ := ((1 / √2 : ℝ) : ℂ)
  let μ : Fin M → ℂ := fun k ↦
    if h1 : k.val < r then Complex.exp (((2 * θ ⟨k.val, h1⟩ : ℝ) : ℂ) * Complex.I)
    else if h2 : k.val < 2 * r then
      Complex.exp (((-(2 * θ ⟨k.val - r, by omega⟩) : ℝ) : ℂ) * Complex.I)
    else 1
  have hμ_norm (k : Fin M) : ‖μ k‖ = 1 := by
    simp only [μ]; split_ifs
    · exact Complex.norm_exp_ofReal_mul_I _
    · exact Complex.norm_exp_ofReal_mul_I _
    · simp
  have hb₀_1 (i : Fin r) : b₀ (idx₁ i) = s2 • (e (idx₁ i) + Complex.I • e (idx₂ i)) := by
    have hi : i.val < r := i.isLt
    ext j
    simp only [b₀, OrthonormalBasis.map_apply, pairDiagUnitary, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, e, EuclideanSpace.basisFun_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, PiLp.single_apply, idx₁, idx₂, s2]
    by_cases h1 : j.val < r
    · simp only [h1, ↓reduceDIte]
      split_ifs <;> simp only [Fin.ext_iff] at * <;> first | (exfalso; omega) | ring
    · by_cases h2 : j.val < 2 * r
      · simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> simp only [Fin.ext_iff] at * <;> first | (exfalso; omega) | ring
      · simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> simp only [Fin.ext_iff] at * <;> first | (exfalso; omega) | ring
  have hb₀_2 (i : Fin r) : b₀ (idx₂ i) = s2 • (e (idx₁ i) - Complex.I • e (idx₂ i)) := by
    have hi : i.val < r := i.isLt
    ext j
    simp only [b₀, OrthonormalBasis.map_apply, pairDiagUnitary, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, e, EuclideanSpace.basisFun_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, PiLp.single_apply, idx₁, idx₂, s2]
    by_cases h1 : j.val < r
    · simp only [h1, ↓reduceDIte]
      split_ifs <;> simp only [Fin.ext_iff] at * <;> first | (exfalso; omega) | ring
    · by_cases h2 : j.val < 2 * r
      · simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> simp only [Fin.ext_iff] at * <;> first | (exfalso; omega) | ring
      · simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> simp only [Fin.ext_iff] at * <;> first | (exfalso; omega) | ring
  have hb₀_hi {k : Fin M} (hk : 2 * r ≤ k.val) : b₀ k = e k := by
    ext j
    simp only [b₀, OrthonormalBasis.map_apply, pairDiagUnitary, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, e, EuclideanSpace.basisFun_apply,
      WithLp.ofLp_toLp, PiLp.single_apply]
    by_cases h1 : j.val < r
    · simp only [h1, ↓reduceDIte]
      have hne1 : j ≠ k := by simp [Fin.ext_iff]; omega
      have hne2 : (⟨r + j.val, by omega⟩ : Fin M) ≠ k := by simp [Fin.ext_iff]; omega
      simp [hne1, hne2]
    · by_cases h2 : j.val < 2 * r
      · simp only [h1, h2, ↓reduceDIte]
        have hne1 : (⟨j.val - r, by omega⟩ : Fin M) ≠ k := by simp [Fin.ext_iff]; omega
        have hne2 : j ≠ k := by simp [Fin.ext_iff]; omega
        simp [hne1, hne2]
      · simp only [h1, h2, ↓reduceDIte]
  -- Action of `subspaceRefl A₀` and `subspaceRefl B₀` on basis vectors `e`.
  have hPA₀ (x : EuclideanSpace ℂ (Fin M)) :
      starProjectionMap A₀ x = ∑ i : Fin r, ⟪u₀ i, x⟫_ℂ • u₀ i := by
    rw [starProjectionMap_def, hu₀.starProjection_apply_eq_sum hA₀_span]
  have hPB₀ (x : EuclideanSpace ℂ (Fin M)) :
      starProjectionMap B₀ x = ∑ i : Fin r, ⟪v₀ i, x⟫_ℂ • v₀ i := by
    rw [starProjectionMap_def, hv₀.starProjection_apply_eq_sum hB₀_span]
  have hRA₀_1 (i : Fin r) : subspaceRefl A₀ (e (idx₁ i)) = e (idx₁ i) := by
    have hP : starProjectionMap A₀ (e (idx₁ i)) = e (idx₁ i) := by
      rw [hPA₀, Finset.sum_eq_single i (fun j _ hji ↦ by
        simp [u₀, (orthonormal_iff_ite.1 e.orthonormal), show idx₁ j ≠ idx₁ i from fun h ↦
          hji (Fin.ext (by simpa [idx₁] using congrArg Fin.val h))])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp [u₀, e.orthonormal.1]
    simp only [subspaceRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, hP]; module
  have hRA₀_2 (i : Fin r) : subspaceRefl A₀ (e (idx₂ i)) = -e (idx₂ i) := by
    have hP : starProjectionMap A₀ (e (idx₂ i)) = 0 := by
      rw [hPA₀]; exact Finset.sum_eq_zero fun j _ ↦ by
        simp [u₀, (orthonormal_iff_ite.1 e.orthonormal), h12_ne j i]
    simp only [subspaceRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, hP]; module
  have hRA₀_hi {k : Fin M} (hk : 2 * r ≤ k.val) : subspaceRefl A₀ (e k) = -e k := by
    have hP : starProjectionMap A₀ (e k) = 0 := by
      rw [hPA₀]; exact Finset.sum_eq_zero fun j _ ↦ by
        simp [u₀, (orthonormal_iff_ite.1 e.orthonormal), show idx₁ j ≠ k by
          simp [idx₁, Fin.ext_iff]; omega]
    simp only [subspaceRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, hP]; module
  have hRB₀_1 (i : Fin r) :
      subspaceRefl B₀ (e (idx₁ i)) =
        (Real.cos (2 * θ i) : ℂ) • e (idx₁ i) + (Real.sin (2 * θ i) : ℂ) • e (idx₂ i) := by
    have hP : starProjectionMap B₀ (e (idx₁ i)) = (Real.cos (θ i) : ℂ) • v₀ i := by
      rw [hPB₀, Finset.sum_eq_single i (fun j _ hji ↦ by
        simp [v₀, inner_add_left, inner_smul_left, (orthonormal_iff_ite.1 e.orthonormal),
          show idx₁ j ≠ idx₁ i from fun h ↦
            hji (Fin.ext (by simpa [idx₁] using congrArg Fin.val h)),
          (h12_ne i j).symm]) (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [v₀, inner_add_left, inner_smul_left, Complex.conj_ofReal,
        (orthonormal_iff_ite.1 e.orthonormal), ↓reduceIte, (h12_ne i i).symm, mul_one, mul_zero,
        add_zero]
    simp only [subspaceRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, hP, v₀, smul_add, smul_smul]
    rw [show (Real.cos (2 * θ i) : ℂ) = 2 * ((Real.cos (θ i) : ℂ) * Real.cos (θ i)) - 1 by
      norm_cast; rw [Real.cos_two_mul]; ring,
      show (Real.sin (2 * θ i) : ℂ) = 2 * ((Real.cos (θ i) : ℂ) * Real.sin (θ i)) by
      norm_cast; rw [Real.sin_two_mul]; ring]
    module
  have hRB₀_2 (i : Fin r) :
      subspaceRefl B₀ (e (idx₂ i)) =
        (Real.sin (2 * θ i) : ℂ) • e (idx₁ i) - (Real.cos (2 * θ i) : ℂ) • e (idx₂ i) := by
    have hP : starProjectionMap B₀ (e (idx₂ i)) = (Real.sin (θ i) : ℂ) • v₀ i := by
      rw [hPB₀, Finset.sum_eq_single i (fun j _ hji ↦ by
        simp [v₀, inner_add_left, inner_smul_left, (orthonormal_iff_ite.1 e.orthonormal),
          show idx₂ j ≠ idx₂ i from fun h ↦ hji (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp [idx₂] at hv; omega)),
          h12_ne j i]) (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [v₀, inner_add_left, inner_smul_left, Complex.conj_ofReal,
        (orthonormal_iff_ite.1 e.orthonormal), ↓reduceIte, h12_ne i i, mul_zero, mul_one, zero_add]
    simp only [subspaceRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, hP, v₀, smul_add, smul_smul]
    rw [show (Real.cos (2 * θ i) : ℂ) = 1 - 2 * ((Real.sin (θ i) : ℂ) * Real.sin (θ i)) by
      norm_cast; rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (θ i)],
      show (Real.sin (2 * θ i) : ℂ) = 2 * ((Real.sin (θ i) : ℂ) * Real.cos (θ i)) by
      norm_cast; rw [Real.sin_two_mul]; ring]
    module
  have hRB₀_hi {k : Fin M} (hk : 2 * r ≤ k.val) : subspaceRefl B₀ (e k) = -e k := by
    have hP : starProjectionMap B₀ (e k) = 0 := by
      rw [hPB₀]; exact Finset.sum_eq_zero fun j _ ↦ by
        simp [v₀, inner_add_left, inner_smul_left, (orthonormal_iff_ite.1 e.orthonormal),
          show idx₁ j ≠ k by simp [idx₁, Fin.ext_iff]; omega,
          show idx₂ j ≠ k by simp [idx₂, Fin.ext_iff]; omega]
    simp only [subspaceRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, hP]; module
  have hb₀_eig (k : Fin M) :
      ((subspaceRefl B₀).trans (subspaceRefl A₀)) (b₀ k) = μ k • b₀ k := by
    simp only [μ, LinearIsometryEquiv.trans_apply]
    split_ifs with h1 h2
    · set i : Fin r := ⟨k.val, h1⟩
      have hk : k = idx₁ i := Fin.ext rfl
      rw [hk, hb₀_1 i, map_smul, map_smul, map_add, map_smul, hRB₀_1 i, hRB₀_2 i, map_add, map_add,
        map_smul, map_smul, map_smul, map_sub, map_smul, map_smul, hRA₀_1 i, hRA₀_2 i,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [smul_neg, smul_add, smul_sub, smul_smul]
      have hc1 : s2 * (Real.cos (2 * θ i) : ℂ) + s2 * (Complex.I * (Real.sin (2 * θ i) : ℂ)) =
          ((Real.cos (2 * θ i) : ℂ) + (Real.sin (2 * θ i) : ℂ) * Complex.I) * s2 := by ring
      have hc2 : -(s2 * (Real.sin (2 * θ i) : ℂ)) + s2 * (Complex.I * (Real.cos (2 * θ i) : ℂ)) =
          ((Real.cos (2 * θ i) : ℂ) + (Real.sin (2 * θ i) : ℂ) * Complex.I) * (s2 * Complex.I) := by
        linear_combination -(s2 * (Real.sin (2 * θ i) : ℂ)) * Complex.I_sq
      calc _ = (s2 * (Real.cos (2 * θ i) : ℂ) + s2 * (Complex.I * (Real.sin (2 * θ i) : ℂ))) •
              e (idx₁ i) +
            (-(s2 * (Real.sin (2 * θ i) : ℂ)) + s2 * (Complex.I * (Real.cos (2 * θ i) : ℂ))) •
              e (idx₂ i) := by module
        _ = _ := by rw [hc1, hc2]
    · set i : Fin r := ⟨k.val - r, by omega⟩
      have hk : k = idx₂ i := Fin.ext (by simp [idx₂, i]; omega)
      rw [hk, hb₀_2 i, map_smul, map_smul, map_sub, map_smul, hRB₀_1 i, hRB₀_2 i, map_sub, map_add,
        map_smul, map_smul, map_smul, map_sub, map_smul, map_smul, hRA₀_1 i, hRA₀_2 i,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg]
      simp only [smul_neg, smul_add, smul_sub, smul_smul]
      have hc1 : s2 * (Real.cos (2 * θ i) : ℂ) - s2 * (Complex.I * (Real.sin (2 * θ i) : ℂ)) =
          ((Real.cos (2 * θ i) : ℂ) + -(Real.sin (2 * θ i) : ℂ) * Complex.I) * s2 := by ring
      have hc2 : -(s2 * (Real.sin (2 * θ i) : ℂ)) - s2 * (Complex.I * (Real.cos (2 * θ i) : ℂ)) =
          -((Real.cos (2 * θ i) : ℂ) + -(Real.sin (2 * θ i) : ℂ) * Complex.I) *
            (s2 * Complex.I) := by
        linear_combination -(s2 * (Real.sin (2 * θ i) : ℂ)) * Complex.I_sq
      calc _ = (s2 * (Real.cos (2 * θ i) : ℂ) - s2 * (Complex.I * (Real.sin (2 * θ i) : ℂ))) •
              e (idx₁ i) +
            (-(s2 * (Real.sin (2 * θ i) : ℂ)) - s2 * (Complex.I * (Real.cos (2 * θ i) : ℂ))) •
              e (idx₂ i) := by module
        _ = _ := by rw [hc1, hc2]; module
    · have hk : 2 * r ≤ k.val := by omega
      rw [hb₀_hi hk, hRB₀_hi hk, map_neg, hRA₀_hi hk, neg_neg, one_smul]
  let b : OrthonormalBasis (Fin M) ℂ (EuclideanSpace ℂ (Fin M)) := b₀.map L.symm
  have hconj : (subspaceRefl B).trans (subspaceRefl A) =
      (L.trans ((subspaceRefl B₀).trans (subspaceRefl A₀))).trans L.symm := by
    have hA_eq := subspaceRefl_mapLinearIsometryEquiv L A; rw [hLA] at hA_eq
    have hB_eq := subspaceRefl_mapLinearIsometryEquiv L B; rw [hLB] at hB_eq
    apply LinearIsometryEquiv.ext
    intro x
    have h1 := congrArg (fun f ↦ f (L x)) hB_eq
    have h2 := congrArg (fun f ↦ f (L (subspaceRefl B x))) hA_eq
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply] at h1 h2 ⊢
    rw [h1, h2, LinearIsometryEquiv.symm_apply_apply]
  have hb_eig (k : Fin M) : ((subspaceRefl B).trans (subspaceRefl A)) (b k) = μ k • b k := by
    rw [hconj]
    simp only [b, OrthonormalBasis.map_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, hb₀_eig, map_smul]
  have hsum_arg : ∑ k : Fin M, Complex.arg (μ k) ^ 2 = 8 * ∑ i : Fin r, θ i ^ 2 := by
    have harg_pos (i : Fin r) :
        Complex.arg (Complex.exp (((2 * θ i : ℝ) : ℂ) * Complex.I)) ^ 2 = 4 * θ i ^ 2 := by
      have hnn := ascendingPrincipalAngles_nonneg A B i
      have hle := ascendingPrincipalAngles_le_pi_div_two A B i
      rw [Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2
        ⟨by linarith [Real.pi_pos], by linarith⟩]
      ring
    have harg_neg (i : Fin r) :
        Complex.arg (Complex.exp (((-(2 * θ i) : ℝ) : ℂ) * Complex.I)) ^ 2 = 4 * θ i ^ 2 := by
      have hnn : 0 ≤ θ i := ascendingPrincipalAngles_nonneg A B i
      have hle : θ i ≤ Real.pi / 2 := ascendingPrincipalAngles_le_pi_div_two A B i
      rcases eq_or_lt_of_le hle with hpi | hlt
      · have hexp : Complex.exp (((-(2 * θ i) : ℝ) : ℂ) * Complex.I) = -1 := by
          rw [hpi, show ((-(2 * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by
            push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        rw [hexp, Complex.arg_neg_one, hpi]; ring
      · rw [Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2
          ⟨by linarith, by linarith [Real.pi_pos]⟩]
        ring
    let s1 : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ k.val < r
    let s2f : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ r ≤ k.val ∧ k.val < 2 * r
    have hdisj : Disjoint s1 s2f := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by omega
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin M)), k ∉ s1 ∪ s2f →
        Complex.arg (μ k) ^ 2 = 0 := fun k _ hk ↦ by
      simp only [s1, s2f, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hk
      simp [μ, hk.1, show ¬ k.val < 2 * r from fun h ↦ hk.2 ⟨by omega, h⟩]
    rw [← Finset.sum_subset (Finset.subset_univ (s1 ∪ s2f)) hzero, Finset.sum_union hdisj]
    have hs1 : ∑ k ∈ s1, Complex.arg (μ k) ^ 2 = ∑ i : Fin r, 4 * θ i ^ 2 :=
      Finset.sum_bij (fun k hk ↦ (⟨k.val, (Finset.mem_filter.1 hk).2⟩ : Fin r))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨idx₁ i, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        (fun k hk ↦ by
          have hk1 : k.val < r := (Finset.mem_filter.1 hk).2
          simp only [μ, hk1, ↓reduceDIte]; exact harg_pos ⟨k.val, hk1⟩)
    have hs2 : ∑ k ∈ s2f, Complex.arg (μ k) ^ 2 = ∑ i : Fin r, 4 * θ i ^ 2 :=
      Finset.sum_bij
        (fun k hk ↦ (⟨k.val - r, by have := (Finset.mem_filter.1 hk).2; omega⟩ : Fin r))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have h1 := (Finset.mem_filter.1 hk₁).2
          have h2 := (Finset.mem_filter.1 hk₂).2
          have hv : k₁.val - r = k₂.val - r := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun i _ ↦ ⟨idx₂ i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [idx₂]; omega⟩,
          Fin.ext (by simp [idx₂])⟩)
        (fun k hk ↦ by
          have h := (Finset.mem_filter.1 hk).2
          simp only [μ, show ¬ k.val < r by omega, h.2, ↓reduceDIte]
          exact harg_neg ⟨k.val - r, by omega⟩)
    rw [hs1, hs2, ← Finset.mul_sum]; ring
  exact ⟨b, μ, hb_eig, hμ_norm, hsum_arg⟩

end UnitaryArcHelpers

/-! ### 3. Grassmann Geodesic Metric on `finiteGrassmannian 𝕜 r N` -/

section GrassmannMetric

variable {𝕜 : Type*} [RCLike 𝕜] {r N M : ℕ}

/-- The canonical Grassmann geodesic (arc-length) distance
`d_g(V, W) = √(∑ i, θ_i ^ 2)` between equal-rank subspaces `V, W : finiteGrassmannian 𝕜 r N`. -/
def grassmannDist (V W : finiteGrassmannian 𝕜 r N) : ℝ :=
  √(∑ i : Fin r, ascendingPrincipalAngles V W i ^ 2)

/-- Definitional formula for `grassmannDist`. -/
theorem grassmannDist_def (V W : finiteGrassmannian 𝕜 r N) :
    grassmannDist V W = √(∑ i : Fin r, ascendingPrincipalAngles V W i ^ 2) := (rfl)

/-- Nonnegativity `0 ≤ grassmannDist V W`. -/
theorem grassmannDist_nonneg (V W : finiteGrassmannian 𝕜 r N) : 0 ≤ grassmannDist V W :=
  Real.sqrt_nonneg _

/-- The Grassmann geodesic distance from any plane `V` to itself is zero. -/
@[simp, grind =] theorem grassmannDist_self (V : finiteGrassmannian 𝕜 r N) :
    grassmannDist V V = 0 := by simp [grassmannDist_def]

/-- Symmetry of `grassmannDist` in `(V, W)`. -/
theorem grassmannDist_comm (V W : finiteGrassmannian 𝕜 r N) :
    grassmannDist V W = grassmannDist W V := by
  simp only [grassmannDist_def, ascendingPrincipalAngles_comm V W]

/-- Squared principal-angle formula:
`grassmannDist V W ^ 2 = ∑ i : Fin r, ascendingPrincipalAngles V W i ^ 2`. -/
theorem sq_grassmannDist_eq_sum_sq_ascendingPrincipalAngles (V W : finiteGrassmannian 𝕜 r N) :
    grassmannDist V W ^ 2 = ∑ i : Fin r, ascendingPrincipalAngles V W i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `grassmannDist V W = 0` if and only if `V = W`. -/
@[simp, grind =] theorem grassmannDist_eq_zero_iff {V W : finiteGrassmannian 𝕜 r N} :
    grassmannDist V W = 0 ↔ V = W := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ grassmannDist_self V⟩
  have hsq : grassmannDist V W ^ 2 = 0 := by rw [h]; norm_num
  rw [sq_grassmannDist_eq_sum_sq_ascendingPrincipalAngles] at hsq
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsq
  rw [← ascendingPrincipalAngles_eq_zero_iff]
  ext i
  exact sq_eq_zero_iff.1 (hall i (Finset.mem_univ i))

/-- `0 < grassmannDist V W` if and only if `V ≠ W`. -/
theorem grassmannDist_pos_iff {V W : finiteGrassmannian 𝕜 r N} :
    0 < grassmannDist V W ↔ V ≠ W := by
  rw [lt_iff_le_and_ne, and_iff_right (grassmannDist_nonneg V W), ne_comm, ne_eq,
    grassmannDist_eq_zero_iff]

private theorem grassmannDist_triangle_complex (U V W : finiteGrassmannian ℂ r N) :
    grassmannDist U W ≤ grassmannDist U V + grassmannDist V W := by
  have hrN : r ≤ N := by
    have h1 := finrank_toEuclidean U
    have h2 : finrank ℂ U.toEuclidean ≤ finrank ℂ (EuclideanSpace ℂ (Fin N)) :=
      Submodule.finrank_le U.toEuclidean
    simpa [h1] using h2
  have hN2N : N ≤ 2 * N := by omega
  let A : finiteGrassmannian ℂ r (2 * N) := ambientInclusion hN2N U
  let B : finiteGrassmannian ℂ r (2 * N) := ambientInclusion hN2N V
  let C : finiteGrassmannian ℂ r (2 * N) := ambientInclusion hN2N W
  obtain ⟨bAB, μAB, hAB, hμAB, hsumAB⟩ := exists_eigenbasis_subspaceRefl_trans (by omega) A B
  obtain ⟨bBC, μBC, hBC, hμBC, hsumBC⟩ := exists_eigenbasis_subspaceRefl_trans (by omega) B C
  obtain ⟨bAC, μAC, hAC, hμAC, hsumAC⟩ := exists_eigenbasis_subspaceRefl_trans (by omega) A C
  have hprod : ((subspaceRefl C).trans (subspaceRefl B)).trans
      ((subspaceRefl B).trans (subspaceRefl A)) = (subspaceRefl C).trans (subspaceRefl A) := by
    apply LinearIsometryEquiv.ext
    intro x
    simp only [LinearIsometryEquiv.trans_apply]
    exact congrArg (subspaceRefl A) ((subspaceRefl B).left_inv (subspaceRefl C x))
  have htri := LinearIsometryEquiv.sqrt_sum_sq_arg_trans_le
    ((subspaceRefl B).trans (subspaceRefl A)) ((subspaceRefl C).trans (subspaceRefl B))
    bAB bBC bAC μAB μBC μAC hAB hBC (hprod.symm ▸ hAC) hμAB hμBC hμAC
  rw [hsumAC, hsumAB, hsumBC, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8),
    ← grassmannDist_def A C, ← grassmannDist_def A B, ← grassmannDist_def B C, ← mul_add] at htri
  have hABC := le_of_mul_le_mul_left htri (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 8))
  simpa only [A, B, C, grassmannDist_def, ascendingPrincipalAngles_ambientInclusion] using hABC

/-- **Triangle inequality for the Grassmann geodesic metric** on `finiteGrassmannian 𝕜 r N`. -/
theorem grassmannDist_triangle (U V W : finiteGrassmannian 𝕜 r N) :
    grassmannDist U W ≤ grassmannDist U V + grassmannDist V W := by
  obtain ⟨fU, hfU⟩ := frameSpan_toFullRankFrame_surjective U
  obtain ⟨fV, hfV⟩ := frameSpan_toFullRankFrame_surjective V
  obtain ⟨fW, hfW⟩ := frameSpan_toFullRankFrame_surjective W
  let u : Fin r → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (fU.val i)
  let v : Fin r → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (fV.val i)
  let w : Fin r → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (fW.val i)
  have hUspan : Submodule.span 𝕜 (Set.range u) = U.toEuclidean := by
    rw [← hfU, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hVspan : Submodule.span 𝕜 (Set.range v) = V.toEuclidean := by
    rw [← hfV, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hWspan : Submodule.span 𝕜 (Set.range w) = W.toEuclidean := by
    rw [← hfW, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  let U' := frameSpan (finiteOrthonormalFrame.toFullRankFrame
    ⟨fun i ↦ (WithLp.toLp 2 fun j ↦ rclikeToComplex ((u i).ofLp j) :
      EuclideanSpace ℂ (Fin N)).ofLp, orthonormal_complexify fU.property⟩)
  let V' := frameSpan (finiteOrthonormalFrame.toFullRankFrame
    ⟨fun i ↦ (WithLp.toLp 2 fun j ↦ rclikeToComplex ((v i).ofLp j) :
      EuclideanSpace ℂ (Fin N)).ofLp, orthonormal_complexify fV.property⟩)
  let W' := frameSpan (finiteOrthonormalFrame.toFullRankFrame
    ⟨fun i ↦ (WithLp.toLp 2 fun j ↦ rclikeToComplex ((w i).ofLp j) :
      EuclideanSpace ℂ (Fin N)).ofLp, orthonormal_complexify fW.property⟩)
  have hUV : ascendingPrincipalAngles U' V' = ascendingPrincipalAngles U V :=
    ascendingPrincipalAngles_complexify_frames fU.property fV.property hUspan hVspan
  have hVW : ascendingPrincipalAngles V' W' = ascendingPrincipalAngles V W :=
    ascendingPrincipalAngles_complexify_frames fV.property fW.property hVspan hWspan
  have hUW : ascendingPrincipalAngles U' W' = ascendingPrincipalAngles U W :=
    ascendingPrincipalAngles_complexify_frames fU.property fW.property hUspan hWspan
  have htri := grassmannDist_triangle_complex U' V' W'
  simpa only [grassmannDist_def, hUV, hVW, hUW] using htri

/-- Every Euclidean linear isometry preserves `grassmannDist`. -/
theorem grassmannDist_mapLinearIsometry
    (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V W : finiteGrassmannian 𝕜 r N) :
    grassmannDist (mapLinearIsometry L V) (mapLinearIsometry L W) = grassmannDist V W := by
  simp only [grassmannDist_def, ascendingPrincipalAngles_mapLinearIsometry]

/-- Every Euclidean linear isometric equivalence preserves `grassmannDist`. -/
theorem grassmannDist_mapLinearIsometryEquiv
    (L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V W : finiteGrassmannian 𝕜 r N) :
    grassmannDist (mapLinearIsometryEquiv L V) (mapLinearIsometryEquiv L W) =
      grassmannDist V W := by
  simp only [grassmannDist_def, ascendingPrincipalAngles_mapLinearIsometryEquiv]

/-- Diagonal invariance of `grassmannDist` under `Matrix.unitaryGroup (Fin N) 𝕜`. -/
theorem grassmannDist_unitaryGroup_smul (Q : Matrix.unitaryGroup (Fin N) 𝕜)
    (V W : finiteGrassmannian 𝕜 r N) :
    grassmannDist (Q • V) (Q • W) = grassmannDist V W := by
  simp only [grassmannDist_def, ascendingPrincipalAngles_unitaryGroup_smul]

/-- Zero-padding coordinate `ambientInclusion` preserves `grassmannDist`. -/
theorem grassmannDist_ambientInclusion (h : N ≤ M) (V W : finiteGrassmannian 𝕜 r N) :
    grassmannDist (ambientInclusion h V) (ambientInclusion h W) = grassmannDist V W := by
  simp only [grassmannDist_def, ascendingPrincipalAngles_ambientInclusion]

/-- One-step `ambientStabilization` preserves `grassmannDist`. -/
theorem grassmannDist_ambientStabilization (V W : finiteGrassmannian 𝕜 r N) :
    grassmannDist (ambientStabilization V) (ambientStabilization W) = grassmannDist V W := by
  simp only [grassmannDist_def, ascendingPrincipalAngles_ambientStabilization]

/-- Sharp upper bound `grassmannDist V W ≤ √r * (π / 2)`. -/
theorem grassmannDist_le_sqrt_rank_mul_pi_div_two (V W : finiteGrassmannian 𝕜 r N) :
    grassmannDist V W ≤ √(r : ℝ) * (Real.pi / 2) := by
  refine (sq_le_sq₀ (grassmannDist_nonneg V W) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r),
    sq_grassmannDist_eq_sum_sq_ascendingPrincipalAngles]
  calc ∑ i : Fin r, ascendingPrincipalAngles V W i ^ 2
      ≤ ∑ _i : Fin r, (Real.pi / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (ascendingPrincipalAngles_nonneg V W i)
          (ascendingPrincipalAngles_le_pi_div_two V W i) 2
    _ = (r : ℝ) * (Real.pi / 2) ^ 2 := by simp

/-- Comparison with the Procrustes metric: `procrustesDist V W ≤ grassmannDist V W`. -/
theorem procrustesDist_le_grassmannDist (V W : finiteGrassmannian 𝕜 r N) :
    procrustesDist V W ≤ grassmannDist V W := by
  refine (sq_le_sq₀ (procrustesDist_nonneg V W) (grassmannDist_nonneg V W)).1 ?_
  rw [sq_procrustesDist_eq_four_mul_sum_sq_sin_half,
    sq_grassmannDist_eq_sum_sq_ascendingPrincipalAngles, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set θ := ascendingPrincipalAngles V W i
  have hnn : 0 ≤ θ / 2 := by linarith [ascendingPrincipalAngles_nonneg V W i]
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hnn
    (by linarith [ascendingPrincipalAngles_le_pi_div_two V W i, Real.pi_pos])
  linarith [pow_le_pow_left₀ hsin_nn (Real.sin_le hnn) 2]

/-- Comparison with the chordal metric: `chordalDist V W ≤ grassmannDist V W`. -/
theorem chordalDist_le_grassmannDist (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist V W ≤ grassmannDist V W :=
  (chordalDist_le_procrustesDist V W).trans (procrustesDist_le_grassmannDist V W)

/-- Upper comparison with the chordal metric via Jordan's inequality:
`grassmannDist V W ≤ (π / 2) * chordalDist V W`. -/
theorem grassmannDist_le_pi_div_two_mul_chordalDist (V W : finiteGrassmannian 𝕜 r N) :
    grassmannDist V W ≤ (Real.pi / 2) * chordalDist V W := by
  refine (sq_le_sq₀ (grassmannDist_nonneg V W)
    (mul_nonneg (by positivity) (chordalDist_nonneg V W))).1 ?_
  rw [mul_pow, sq_grassmannDist_eq_sum_sq_ascendingPrincipalAngles,
    sq_chordalDist_eq_sum_sq_sin_ascendingPrincipalAngles, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set θ := ascendingPrincipalAngles V W i
  have hj := Real.mul_le_sin (ascendingPrincipalAngles_nonneg V W i)
    (ascendingPrincipalAngles_le_pi_div_two V W i)
  have hle : θ ≤ (Real.pi / 2) * Real.sin θ := by
    have h := mul_le_mul_of_nonneg_left hj (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
    rwa [show Real.pi / 2 * (2 / Real.pi * θ) = θ by field_simp [Real.pi_pos.ne']] at h
  have hsq := pow_le_pow_left₀ (ascendingPrincipalAngles_nonneg V W i) hle 2
  rwa [mul_pow] at hsq

end GrassmannMetric

section WithGrassmann

/-- Type carrier equipping `finiteGrassmannian 𝕜 r N` with its Grassmann geodesic `MetricSpace`
structure (`dist x y = grassmannDist (ofWithGrassmann x) (ofWithGrassmann y)`). -/
@[ext]
structure WithGrassmann (𝕜 : Type*) [RCLike 𝕜] (r N : ℕ) where
  /-- Underlying `r`-plane in `finiteGrassmannian 𝕜 r N`. -/
  val : finiteGrassmannian 𝕜 r N

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- Canonical equivalence from `finiteGrassmannian 𝕜 r N` to `WithGrassmann 𝕜 r N`. -/
def toWithGrassmann : finiteGrassmannian 𝕜 r N ≃ WithGrassmann 𝕜 r N :=
  ⟨WithGrassmann.mk, WithGrassmann.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical equivalence from `WithGrassmann 𝕜 r N` to `finiteGrassmannian 𝕜 r N`. -/
def ofWithGrassmann : WithGrassmann 𝕜 r N ≃ finiteGrassmannian 𝕜 r N := toWithGrassmann.symm

/-- The inverse of `toWithGrassmann` is `ofWithGrassmann`. -/
@[simp] theorem toWithGrassmann_symm_eq :
    (toWithGrassmann (𝕜 := 𝕜) (r := r) (N := N)).symm = ofWithGrassmann := (rfl)

/-- The inverse of `ofWithGrassmann` is `toWithGrassmann`. -/
@[simp] theorem ofWithGrassmann_symm_eq :
    (ofWithGrassmann (𝕜 := 𝕜) (r := r) (N := N)).symm = toWithGrassmann := (rfl)

/-- Applying `ofWithGrassmann` after `toWithGrassmann` returns the original plane. -/
@[simp, grind =] theorem ofWithGrassmann_toWithGrassmann (V : finiteGrassmannian 𝕜 r N) :
    ofWithGrassmann (toWithGrassmann V) = V := (rfl)

/-- Applying `toWithGrassmann` after `ofWithGrassmann` returns the original element. -/
@[simp, grind =] theorem toWithGrassmann_ofWithGrassmann (x : WithGrassmann 𝕜 r N) :
    toWithGrassmann (ofWithGrassmann x) = x := (rfl)

/-- Grassmann geodesic `MetricSpace` structure on `WithGrassmann 𝕜 r N`. -/
instance instMetricSpaceWithGrassmann : MetricSpace (WithGrassmann 𝕜 r N) where
  dist x y := grassmannDist (ofWithGrassmann x) (ofWithGrassmann y)
  dist_self x := grassmannDist_self (ofWithGrassmann x)
  dist_comm x y := grassmannDist_comm (ofWithGrassmann x) (ofWithGrassmann y)
  dist_triangle x y z :=
    grassmannDist_triangle (ofWithGrassmann x) (ofWithGrassmann y) (ofWithGrassmann z)
  eq_of_dist_eq_zero h := ofWithGrassmann.injective (grassmannDist_eq_zero_iff.1 h)

/-- Distance on `WithGrassmann 𝕜 r N` equals `grassmannDist` on underlying planes. -/
@[simp, grind =] theorem dist_withGrassmann (x y : WithGrassmann 𝕜 r N) :
    dist x y = grassmannDist (ofWithGrassmann x) (ofWithGrassmann y) := (rfl)

/-- Distance between `toWithGrassmann V` and `toWithGrassmann W` equals `grassmannDist V W`. -/
@[grind =] theorem dist_toWithGrassmann (V W : finiteGrassmannian 𝕜 r N) :
    dist (toWithGrassmann V) (toWithGrassmann W) = grassmannDist V W := (rfl)

/-- Canonical homeomorphism `WithGrassmann 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r N`. -/
def withGrassmannHomeomorph : WithGrassmann 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r N where
  toEquiv := ofWithGrassmann
  continuous_toFun := by
    have hlip :
        LipschitzWith 1 (fun x : WithGrassmann 𝕜 r N ↦ toWithChordal (ofWithGrassmann x)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [dist_toWithChordal, dist_withGrassmann] using
          chordalDist_le_grassmannDist (ofWithGrassmann x) (ofWithGrassmann y)
    exact (withChordalHomeomorph.continuous.comp hlip.continuous).congr fun x ↦ by
      rw [Function.comp_apply, withChordalHomeomorph_apply, ofWithChordal_toWithChordal]; rfl
  continuous_invFun := by
    have hlip : LipschitzWith ⟨Real.pi / 2, by positivity⟩
        (fun x : WithChordal 𝕜 r N ↦ toWithGrassmann (ofWithChordal x)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_toWithGrassmann, dist_withChordal]
        exact grassmannDist_le_pi_div_two_mul_chordalDist (ofWithChordal x) (ofWithChordal y)
    exact (hlip.continuous.comp withChordalHomeomorph.symm.continuous).congr fun V ↦ by
      rw [Function.comp_apply, withChordalHomeomorph_symm_apply, ofWithChordal_toWithChordal]; rfl

/-- Evaluation of `withGrassmannHomeomorph` is `ofWithGrassmann`. -/
@[simp, grind =] theorem withGrassmannHomeomorph_apply (x : WithGrassmann 𝕜 r N) :
    withGrassmannHomeomorph x = ofWithGrassmann x := (rfl)

/-- Evaluation of `withGrassmannHomeomorph.symm` is `toWithGrassmann`. -/
@[simp, grind =] theorem withGrassmannHomeomorph_symm_apply (V : finiteGrassmannian 𝕜 r N) :
    withGrassmannHomeomorph.symm V = toWithGrassmann V := (rfl)

/-- `WithGrassmann 𝕜 r N` is a compact metric space. -/
instance instCompactSpaceWithGrassmann : CompactSpace (WithGrassmann 𝕜 r N) :=
  withGrassmannHomeomorph.symm.compactSpace

end WithGrassmann

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `finiteGrassmannian ℝ 1 2` -/

section ConcreteWitnesses

/-- Non-degeneracy witness: `WithProcrustes ℝ 1 2` is nontrivial. -/
instance instNontrivialWithProcrustesOneTwo : Nontrivial (WithProcrustes ℝ 1 2) :=
  ⟨⟨toWithProcrustes (graph (0 : Matrix (Fin 1) (Fin 1) ℝ)),
    toWithProcrustes (graph (1 : Matrix (Fin 1) (Fin 1) ℝ)), fun h ↦ by
      have h0 : ascendingPrincipalAngles (graph (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (graph (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 = 0 := by
        rw [toWithProcrustes.injective h, ascendingPrincipalAngles_self]; rfl
      rw [ascendingPrincipalAngles_graph_zero_one_real] at h0
      linarith [Real.pi_pos]⟩⟩

/-- Non-degeneracy witness: `WithGrassmann ℝ 1 2` is nontrivial. -/
instance instNontrivialWithGrassmannOneTwo : Nontrivial (WithGrassmann ℝ 1 2) :=
  ⟨⟨toWithGrassmann (graph (0 : Matrix (Fin 1) (Fin 1) ℝ)),
    toWithGrassmann (graph (1 : Matrix (Fin 1) (Fin 1) ℝ)), fun h ↦ by
      have h0 : ascendingPrincipalAngles (graph (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (graph (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 = 0 := by
        rw [toWithGrassmann.injective h, ascendingPrincipalAngles_self]; rfl
      rw [ascendingPrincipalAngles_graph_zero_one_real] at h0
      linarith [Real.pi_pos]⟩⟩

/-- Exact Procrustes distance `√2` between orthogonal lines `graph 1` and `graph (-1)` in
`finiteGrassmannian ℝ 1 2`. -/
theorem procrustesDist_graph_one_neg_one_real :
    procrustesDist (graph (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (graph (-1 : Matrix (Fin 1) (Fin 1) ℝ)) = √2 := by
  refine (sq_eq_sq₀ (procrustesDist_nonneg _ _) (Real.sqrt_nonneg _)).1 ?_
  rw [sq_procrustesDist_eq_two_mul_sum_one_sub_cos, Fin.sum_univ_one,
    ascendingPrincipalAngles_graph_one_neg_one_real, Real.cos_pi_div_two,
    Real.sq_sqrt zero_le_two]
  norm_num

/-- Exact Grassmann geodesic distance `π / 2` between orthogonal lines `graph 1` and `graph (-1)`
in `finiteGrassmannian ℝ 1 2`. -/
theorem grassmannDist_graph_one_neg_one_real :
    grassmannDist (graph (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (graph (-1 : Matrix (Fin 1) (Fin 1) ℝ)) = Real.pi / 2 := by
  rw [grassmannDist_def, Fin.sum_univ_one, ascendingPrincipalAngles_graph_one_neg_one_real,
    Real.sqrt_sq (by positivity)]

/-- Exact Procrustes distance `√(2 - √2)` between `45°` lines `graph 0` and `graph 1` in
`finiteGrassmannian ℝ 1 2`. -/
theorem procrustesDist_graph_zero_one_real :
    procrustesDist (graph (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (graph (1 : Matrix (Fin 1) (Fin 1) ℝ)) = √(2 - √2) := by
  refine (sq_eq_sq₀ (procrustesDist_nonneg _ _) (Real.sqrt_nonneg _)).1 ?_
  have h2 : (0 : ℝ) ≤ 2 - √2 := by
    have hsq2 : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
    linarith [Real.sqrt_le_iff.2 ⟨zero_le_two, hsq2⟩]
  rw [sq_procrustesDist_eq_two_mul_sum_one_sub_cos, Fin.sum_univ_one,
    ascendingPrincipalAngles_graph_zero_one_real, Real.cos_pi_div_four, Real.sq_sqrt h2]
  ring

/-- Exact Grassmann geodesic distance `π / 4` between `45°` lines `graph 0` and `graph 1` in
`finiteGrassmannian ℝ 1 2`. -/
theorem grassmannDist_graph_zero_one_real :
    grassmannDist (graph (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (graph (1 : Matrix (Fin 1) (Fin 1) ℝ)) = Real.pi / 4 := by
  rw [grassmannDist_def, Fin.sum_univ_one, ascendingPrincipalAngles_graph_zero_one_real,
    Real.sqrt_sq (by positivity)]

end ConcreteWitnesses

end

end TauCeti.finiteGrassmannian
