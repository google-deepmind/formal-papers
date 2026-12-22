module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Optimization.Conic.SecondOrderProgram
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Ellipsoidal--Box Uncertainty Sets and Robust Linear Duality

This module formalizes finite-dimensional ellipsoidal uncertainty sets and their intersection with
coordinate-wise box intervals (ellipsoidal--box uncertainty sets), together with exact robust
linear inequality reformulations and planar sharpness witnesses:

1. **Ellipsoidal and ellipsoidal--box uncertainty sets**: `Optimization.ellipsoidSet` defined via
   the continuous-functional-calculus matrix square root `CFC.sqrt S` as
   `{u | ∃ ξ, ‖WithLp.toLp 2 ξ‖ ≤ Ω ∧ CFC.sqrt S *ᵥ ξ = u}` (handling both positive-definite and
   rank-deficient positive-semidefinite covariance matrices uniformly), and
   `Optimization.ellipsoidalBoxSet` defined as `Set.Icc L U ∩ ellipsoidSet S Ω`, equipped with
   membership equivalences (`mem_ellipsoidSet_iff`, `mem_ellipsoidalBoxSet_iff`), origin-membership
   characterizations (`zero_mem_ellipsoidSet_iff`, `zero_mem_ellipsoidalBoxSet_iff`), zero-radius
   collapse (`ellipsoidSet_zero`), convexity (`convex_ellipsoidSet`, `convex_ellipsoidalBoxSet`),
   compactness (`isCompact_ellipsoidSet`, `isCompact_ellipsoidalBoxSet`), and the
   inverse-square-root norm characterization for positive-definite `S`
   (`mem_ellipsoidSet_iff_invSqrt_mulVec`).
2. **Ellipsoidal support function**: `Optimization.forall_mem_ellipsoidSet_dotProduct_le_iff`
   proves that for `S.PosSemidef` and `0 ≤ Ω`, `∀ u ∈ ellipsoidSet S Ω, q ⬝ᵥ u ≤ r` holds if and
   only if `Ω * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q)‖ ≤ r`.
3. **Ellipsoidal--box robust duality**:
   `Optimization.forall_mem_ellipsoidalBoxSet_dotProduct_le_iff` proves that for `S.PosSemidef`,
   `0 ≤ Ω`, and `L ≤ 0 ≤ U`, a linear inequality `q ⬝ᵥ u ≤ r` holds for all
   `u ∈ ellipsoidalBoxSet S Ω L U` if and only if there exist nonnegative dual multipliers
   `α, β ≥ 0` satisfying `U ⬝ᵥ β - L ⬝ᵥ α + Ω * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖ ≤ r`,
   established via refined Slater strong duality (`Optimization.MixedSOCPProgram.HasRefinedSlater`).
4. **Planar non-vacuity and sharpness witnesses**:
   `Optimization.fin2_singular_ellipsoidalBox_witness` demonstrates primal validity and dual
   attainment on `Fin 2` for a singular positive-semidefinite matrix `S` and boundary box
   `L ≤ 0 ≤ U`, while `Optimization.fin2_tangent_ellipsoidalBox_no_dual_attainment` demonstrates
   that when `0 ∉ [L, U]` and the box meets the ellipsoid tangentially, the robust bound can hold
   without dual attainment.

## Main declarations

- `Optimization.ellipsoidSet`, `Optimization.ellipsoidSet_def`, `Optimization.mem_ellipsoidSet_iff`,
  `Optimization.zero_mem_ellipsoidSet_iff`, `Optimization.ellipsoidSet_zero`,
  `Optimization.convex_ellipsoidSet`, `Optimization.isCompact_ellipsoidSet`,
  `Optimization.mem_ellipsoidSet_iff_invSqrt_mulVec`.
- `Optimization.ellipsoidalBoxSet`, `Optimization.ellipsoidalBoxSet_def`,
  `Optimization.mem_ellipsoidalBoxSet_iff`, `Optimization.zero_mem_ellipsoidalBoxSet_iff`,
  `Optimization.convex_ellipsoidalBoxSet`, `Optimization.isCompact_ellipsoidalBoxSet`.
- `Optimization.forall_mem_ellipsoidSet_dotProduct_le_iff`.
- `Optimization.forall_mem_ellipsoidalBoxSet_dotProduct_le_iff`.
- `Optimization.fin2_singular_ellipsoidalBox_witness`,
  `Optimization.fin2_tangent_ellipsoidalBox_no_dual_attainment`.

## References

* Karl Zhu, Yassine Bohafid, Omar Kadir, Dimitris Bertsimas, *Robust Optimization for Green
  Ammonia Production*, arXiv:2606.08335 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix MatrixOrder

namespace Optimization

section Ellipsoid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Centered ellipsoidal uncertainty set `{u | ∃ ξ, ‖WithLp.toLp 2 ξ‖ ≤ Ω ∧ CFC.sqrt S *ᵥ ξ = u}`
parametrized by a matrix `S` and radius `Ω`. -/
def ellipsoidSet (S : Matrix ι ι ℝ) (Ω : ℝ) : Set (ι → ℝ) :=
  {u | ∃ ξ : ι → ℝ, ‖WithLp.toLp 2 ξ‖ ≤ Ω ∧ CFC.sqrt S *ᵥ ξ = u}

theorem ellipsoidSet_def (S : Matrix ι ι ℝ) (Ω : ℝ) :
    ellipsoidSet S Ω = {u | ∃ ξ : ι → ℝ, ‖WithLp.toLp 2 ξ‖ ≤ Ω ∧ CFC.sqrt S *ᵥ ξ = u} := by
  rw [ellipsoidSet]

@[simp, grind =]
theorem mem_ellipsoidSet_iff {S : Matrix ι ι ℝ} {Ω : ℝ} {u : ι → ℝ} :
    u ∈ ellipsoidSet S Ω ↔ ∃ ξ : ι → ℝ, ‖WithLp.toLp 2 ξ‖ ≤ Ω ∧ CFC.sqrt S *ᵥ ξ = u := by
  rw [ellipsoidSet_def]; rfl

/-- The origin lies in `ellipsoidSet S Ω` if and only if the radius `Ω` is nonnegative. -/
theorem zero_mem_ellipsoidSet_iff {S : Matrix ι ι ℝ} {Ω : ℝ} :
    (0 : ι → ℝ) ∈ ellipsoidSet S Ω ↔ 0 ≤ Ω := by
  rw [mem_ellipsoidSet_iff]
  refine ⟨?_, fun hΩ ↦ ⟨0, by simpa using hΩ, Matrix.mulVec_zero _⟩⟩
  rintro ⟨ξ, hξ, _⟩
  exact (norm_nonneg _).trans hξ

/-- At radius `Ω = 0`, the ellipsoidal uncertainty set collapses to `{0}`. -/
@[simp]
theorem ellipsoidSet_zero (S : Matrix ι ι ℝ) : ellipsoidSet S 0 = {0} := by
  ext u
  simp only [mem_ellipsoidSet_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ξ, hξ, rfl⟩
    have h0 : WithLp.toLp 2 ξ = 0 := norm_le_zero_iff.mp hξ
    have hξ0 : ξ = 0 := congrArg WithLp.ofLp h0
    simp [hξ0]
  · rintro rfl
    exact ⟨0, by simp, Matrix.mulVec_zero _⟩

/-- Every ellipsoidal uncertainty set `ellipsoidSet S Ω` is convex. -/
theorem convex_ellipsoidSet (S : Matrix ι ι ℝ) (Ω : ℝ) : Convex ℝ (ellipsoidSet S Ω) := by
  rintro _ h₁ _ h₂ a b ha hb hab
  rw [mem_ellipsoidSet_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨ξ₁, hξ₁, rfl⟩
  rcases h₂ with ⟨ξ₂, hξ₂, rfl⟩
  refine ⟨a • ξ₁ + b • ξ₂, ?_, ?_⟩
  · have hlp : WithLp.toLp 2 (a • ξ₁ + b • ξ₂) =
        a • WithLp.toLp 2 ξ₁ + b • WithLp.toLp 2 ξ₂ := rfl
    rw [hlp]
    calc ‖a • WithLp.toLp 2 ξ₁ + b • WithLp.toLp 2 ξ₂‖
        ≤ ‖a • WithLp.toLp 2 ξ₁‖ + ‖b • WithLp.toLp 2 ξ₂‖ := norm_add_le _ _
      _ = a * ‖WithLp.toLp 2 ξ₁‖ + b * ‖WithLp.toLp 2 ξ₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * Ω + b * Ω :=
          add_le_add (mul_le_mul_of_nonneg_left hξ₁ ha) (mul_le_mul_of_nonneg_left hξ₂ hb)
      _ = (a + b) * Ω := by ring
      _ = Ω := by rw [hab, one_mul]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Every ellipsoidal uncertainty set `ellipsoidSet S Ω` is compact. -/
theorem isCompact_ellipsoidSet (S : Matrix ι ι ℝ) (Ω : ℝ) : IsCompact (ellipsoidSet S Ω) := by
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℝ) :=
    (Matrix.mulVecLin (CFC.sqrt S)).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
  have himg : ellipsoidSet S Ω = f '' Metric.closedBall (0 : EuclideanSpace ℝ ι) Ω := by
    ext u
    simp only [mem_ellipsoidSet_iff, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    refine ⟨?_, ?_⟩
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨WithLp.toLp 2 ξ, hξ, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨WithLp.ofLp x, hx, rfl⟩
  rw [himg]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ ι) Ω).image
    f.toContinuousLinearMap.continuous

/-- For positive-definite `S`, membership in `ellipsoidSet S Ω` is equivalent to the Euclidean
norm bound `‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ u)‖ ≤ Ω`. -/
theorem mem_ellipsoidSet_iff_invSqrt_mulVec {S : Matrix ι ι ℝ} (hS : S.PosDef) (Ω : ℝ)
    (u : ι → ℝ) :
    u ∈ ellipsoidSet S Ω ↔ ‖WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ u)‖ ≤ Ω := by
  have hunit : IsUnit (CFC.sqrt S) := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hdet : IsUnit (CFC.sqrt S).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinvL : (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 := Matrix.nonsing_inv_mul (CFC.sqrt S) hdet
  have hinvR : CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 := Matrix.mul_nonsing_inv (CFC.sqrt S) hdet
  rw [mem_ellipsoidSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ξ, hξ, rfl⟩
    rw [Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec]
    exact hξ
  · intro hu
    refine ⟨(CFC.sqrt S)⁻¹ *ᵥ u, hu, ?_⟩
    rw [Matrix.mulVec_mulVec, hinvR, Matrix.one_mulVec]

end Ellipsoid

section EllipsoidalBox

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ellipsoidal--box uncertainty set `Set.Icc L U ∩ ellipsoidSet S Ω` intersecting a coordinate
box `[L, U]` with a centered ellipsoid `ellipsoidSet S Ω`. -/
def ellipsoidalBoxSet (S : Matrix ι ι ℝ) (Ω : ℝ) (L U : ι → ℝ) : Set (ι → ℝ) :=
  Set.Icc L U ∩ ellipsoidSet S Ω

theorem ellipsoidalBoxSet_def (S : Matrix ι ι ℝ) (Ω : ℝ) (L U : ι → ℝ) :
    ellipsoidalBoxSet S Ω L U = Set.Icc L U ∩ ellipsoidSet S Ω := by
  rw [ellipsoidalBoxSet]

@[simp, grind =]
theorem mem_ellipsoidalBoxSet_iff {S : Matrix ι ι ℝ} {Ω : ℝ} {L U u : ι → ℝ} :
    u ∈ ellipsoidalBoxSet S Ω L U ↔ L ≤ u ∧ u ≤ U ∧ u ∈ ellipsoidSet S Ω := by
  rw [ellipsoidalBoxSet_def]
  simp [Set.mem_inter_iff, Set.mem_Icc, and_assoc]

/-- The origin belongs to `ellipsoidalBoxSet S Ω L U` if and only if `L ≤ 0`, `0 ≤ U`, and
`0 ≤ Ω`. -/
theorem zero_mem_ellipsoidalBoxSet_iff {S : Matrix ι ι ℝ} {Ω : ℝ} {L U : ι → ℝ} :
    (0 : ι → ℝ) ∈ ellipsoidalBoxSet S Ω L U ↔ L ≤ 0 ∧ 0 ≤ U ∧ 0 ≤ Ω := by
  rw [mem_ellipsoidalBoxSet_iff, zero_mem_ellipsoidSet_iff]

/-- Every ellipsoidal--box uncertainty set `ellipsoidalBoxSet S Ω L U` is convex. -/
theorem convex_ellipsoidalBoxSet (S : Matrix ι ι ℝ) (Ω : ℝ) (L U : ι → ℝ) :
    Convex ℝ (ellipsoidalBoxSet S Ω L U) := by
  rw [ellipsoidalBoxSet_def]
  exact (convex_Icc L U).inter (convex_ellipsoidSet S Ω)

/-- Every ellipsoidal--box uncertainty set `ellipsoidalBoxSet S Ω L U` is compact. -/
theorem isCompact_ellipsoidalBoxSet (S : Matrix ι ι ℝ) (Ω : ℝ) (L U : ι → ℝ) :
    IsCompact (ellipsoidalBoxSet S Ω L U) := by
  rw [ellipsoidalBoxSet_def]
  exact (isCompact_ellipsoidSet S Ω).inter_left isClosed_Icc

end EllipsoidalBox

section SupportAndDuality

open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Ellipsoidal support function**: for positive-semidefinite `S` and `0 ≤ Ω`, a linear upper
bound `q ⬝ᵥ u ≤ r` holds on `ellipsoidSet S Ω` if and only if
`Ω * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q)‖ ≤ r`. -/
theorem forall_mem_ellipsoidSet_dotProduct_le_iff {S : Matrix ι ι ℝ} (_hS : S.PosSemidef)
    {Ω : ℝ} (hΩ : 0 ≤ Ω) (q : ι → ℝ) (r : ℝ) :
    (∀ u ∈ ellipsoidSet S Ω, q ⬝ᵥ u ≤ r) ↔ Ω * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q)‖ ≤ r := by
  have hsymm : (CFC.sqrt S).IsSymm :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.isSymm
  refine ⟨?_, ?_⟩
  · intro hall
    let v : ι → ℝ := CFC.sqrt S *ᵥ q
    let nv : ℝ := ‖WithLp.toLp 2 v‖
    by_cases hnv : nv = 0
    · have h0 : q ⬝ᵥ (0 : ι → ℝ) ≤ r := hall 0 (zero_mem_ellipsoidSet_iff.mpr hΩ)
      simp only [dotProduct_zero] at h0
      have hnv' : ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q)‖ = 0 := hnv
      rw [hnv', mul_zero]
      exact h0
    · have hnv_pos : 0 < nv := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnv)
      let ξ : ι → ℝ := (Ω / nv) • v
      have hξ_norm : ‖WithLp.toLp 2 ξ‖ ≤ Ω := by
        have hlp : WithLp.toLp 2 ξ = (Ω / nv) • WithLp.toLp 2 v := rfl
        rw [hlp, norm_smul, Real.norm_of_nonneg (div_nonneg hΩ hnv_pos.le)]
        exact (div_mul_cancel₀ Ω hnv).le
      have hu_mem : CFC.sqrt S *ᵥ ξ ∈ ellipsoidSet S Ω :=
        mem_ellipsoidSet_iff.mpr ⟨ξ, hξ_norm, rfl⟩
      have hdot : q ⬝ᵥ (CFC.sqrt S *ᵥ ξ) = Ω * nv := by
        rw [hsymm.dotProduct_mulVec_comm (x := q) (y := ξ), smul_dotProduct, smul_eq_mul]
        have hvv : v ⬝ᵥ v = nv ^ 2 := by
          have hnorm_sq : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
            rw [EuclideanSpace.real_norm_sq_eq]
            simp only [dotProduct]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          exact hnorm_sq.symm
        change (Ω / nv) * (v ⬝ᵥ v) = Ω * nv
        rw [hvv]
        field_simp [hnv]
      have hle := hall (CFC.sqrt S *ᵥ ξ) hu_mem
      rw [hdot] at hle
      exact hle
  · intro hbound u hu
    rw [mem_ellipsoidSet_iff] at hu
    rcases hu with ⟨ξ, hξ, rfl⟩
    have hcs : ⟪WithLp.toLp 2 ξ, WithLp.toLp 2 (CFC.sqrt S *ᵥ q)⟫_ℝ ≤
        ‖WithLp.toLp 2 ξ‖ * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q)‖ :=
      real_inner_le_norm (WithLp.toLp 2 ξ) (WithLp.toLp 2 (CFC.sqrt S *ᵥ q))
    have hinner : dotProduct (CFC.sqrt S *ᵥ q) ξ =
        ⟪WithLp.toLp 2 ξ, WithLp.toLp 2 (CFC.sqrt S *ᵥ q)⟫_ℝ := by
      rw [EuclideanSpace.inner_toLp_toLp]; simp
    have hmul : ‖WithLp.toLp 2 ξ‖ * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q)‖ ≤
        Ω * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ q)‖ :=
      mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
    rw [hsymm.dotProduct_mulVec_comm (x := q) (y := ξ), dotProduct_comm, hinner]
    exact (hcs.trans hmul).trans hbound

private noncomputable def ellipsoidalBoxSOCP (S : Matrix ι ι ℝ) (Ω : ℝ) (L U q : ι → ℝ) :
    MixedSOCPProgram ι Empty (ι ⊕ ι) Unit (fun _ ↦ ι) where
  c := CFC.sqrt S *ᵥ q
  A := 0
  b := 0
  G := Matrix.of fun s j ↦
    match s with
    | Sum.inl i => CFC.sqrt S i j
    | Sum.inr i => -(CFC.sqrt S i j)
  h := Sum.elim U (-L)
  M := fun _ ↦ 1
  m := fun _ ↦ 0
  d := fun _ ↦ 0
  e := fun _ ↦ Ω

private lemma ellipsoidalBoxSOCP_hasRefinedSlater (S : Matrix ι ι ℝ) {Ω : ℝ} (hΩ : 0 < Ω)
    {L U : ι → ℝ} (hL : L ≤ 0) (hU : 0 ≤ U) (q : ι → ℝ) :
    (ellipsoidalBoxSOCP S Ω L U q).HasRefinedSlater := by
  refine ⟨0, by simp [ellipsoidalBoxSOCP], fun s ↦ ?_, fun k ↦ ?_⟩
  · cases s with
    | inl i =>
      change ((ellipsoidalBoxSOCP S Ω L U q).G *ᵥ (0 : ι → ℝ)) (Sum.inl i) ≤ U i
      rw [Matrix.mulVec_zero, Pi.zero_apply]
      exact hU i
    | inr i =>
      change ((ellipsoidalBoxSOCP S Ω L U q).G *ᵥ (0 : ι → ℝ)) (Sum.inr i) ≤ -L i
      rw [Matrix.mulVec_zero, Pi.zero_apply]
      exact neg_nonneg.mpr (hL i)
  · have hzero : ((ellipsoidalBoxSOCP S Ω L U q).M k)ᵀ *ᵥ (0 : ι → ℝ) +
        (ellipsoidalBoxSOCP S Ω L U q).m k = 0 := by
      simp [ellipsoidalBoxSOCP]
    rw [hzero]
    have hnorm0 : ‖WithLp.toLp 2 (0 : ι → ℝ)‖ = 0 := norm_zero
    rw [hnorm0]
    simpa [ellipsoidalBoxSOCP] using hΩ

private lemma ellipsoidalBoxSOCP_mem_of_isPrimalFeasible {S : Matrix ι ι ℝ} {Ω : ℝ}
    {L U q ξ : ι → ℝ} (hfeas : (ellipsoidalBoxSOCP S Ω L U q).IsPrimalFeasible ξ) :
    CFC.sqrt S *ᵥ ξ ∈ ellipsoidalBoxSet S Ω L U := by
  obtain ⟨_, hG, hM⟩ := hfeas
  rw [mem_ellipsoidalBoxSet_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, mem_ellipsoidSet_iff.mpr ⟨ξ, ?_, rfl⟩⟩
  · have hri := hG (Sum.inr i)
    simp only [ellipsoidalBoxSOCP, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hri
    exact hri
  · have hli := hG (Sum.inl i)
    simpa [ellipsoidalBoxSOCP, Matrix.mulVec, dotProduct] using hli
  · simpa [ellipsoidalBoxSOCP] using hM ()

private lemma ellipsoidalBoxSOCP_dualObj_eq (S : Matrix ι ι ℝ) (Ω : ℝ) (L U q : ι → ℝ)
    (w : MixedSOCPDualVars Empty (ι ⊕ ι) Unit (fun _ ↦ ι)) :
    (ellipsoidalBoxSOCP S Ω L U q).dualObj w =
      U ⬝ᵥ (fun i ↦ w.β (Sum.inl i)) - L ⬝ᵥ (fun i ↦ w.β (Sum.inr i)) + Ω * w.θ () := by
  simp only [MixedSOCPProgram.dualObj_apply, ellipsoidalBoxSOCP, Fintype.sum_unique,
    Fintype.sum_sum_type, dotProduct, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  ring

private lemma ellipsoidalBoxSOCP_mu_eq {S : Matrix ι ι ℝ} {Ω : ℝ} {L U q : ι → ℝ}
    {w : MixedSOCPDualVars Empty (ι ⊕ ι) Unit (fun _ ↦ ι)}
    (hw : (ellipsoidalBoxSOCP S Ω L U q).IsDualFeasible w) :
    w.μ () = -(CFC.sqrt S *ᵥ (q - (fun i ↦ w.β (Sum.inl i)) + (fun i ↦ w.β (Sum.inr i)))) := by
  obtain ⟨_, _, hstat⟩ := hw
  let β : ι → ℝ := fun i ↦ w.β (Sum.inl i)
  let α : ι → ℝ := fun i ↦ w.β (Sum.inr i)
  have hGβ : (ellipsoidalBoxSOCP S Ω L U q).Gᵀ *ᵥ w.β = CFC.sqrt S *ᵥ (β - α) := by
    ext j
    simp only [ellipsoidalBoxSOCP, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply,
      dotProduct, Fintype.sum_sum_type, Pi.sub_apply, β, α]
    have hsym : ∀ i : ι, CFC.sqrt S i j = CFC.sqrt S j i := fun i ↦
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.isSymm.apply j i
    simp_rw [hsym, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  ext j
  have hj := congrFun hstat j
  have hterm : ((ellipsoidalBoxSOCP S Ω L U q).c -
      (ellipsoidalBoxSOCP S Ω L U q).Gᵀ *ᵥ w.β + w.μ ()) j = 0 := by
    simpa [ellipsoidalBoxSOCP] using hj
  rw [hGβ] at hterm
  have hlin : CFC.sqrt S *ᵥ (q - β + α) = CFC.sqrt S *ᵥ q - CFC.sqrt S *ᵥ (β - α) := by
    have hvec : q - β + α = q - (β - α) := by ext i; simp [sub_eq_add_neg]; ring
    rw [hvec, Matrix.mulVec_sub]
  have hcj : (ellipsoidalBoxSOCP S Ω L U q).c = CFC.sqrt S *ᵥ q := rfl
  rw [hcj] at hterm
  have hterm' : (CFC.sqrt S *ᵥ q) j - (CFC.sqrt S *ᵥ (β - α)) j + w.μ () j = 0 := hterm
  have hlin' : (CFC.sqrt S *ᵥ (q - β + α)) j =
      (CFC.sqrt S *ᵥ q) j - (CFC.sqrt S *ᵥ (β - α)) j := by
    rw [hlin]; rfl
  have hrhs : (-(CFC.sqrt S *ᵥ (q - β + α))) j = -(CFC.sqrt S *ᵥ (q - β + α)) j := rfl
  rw [hrhs, hlin']
  linarith

/-- **Ellipsoidal--box robust linear duality**: for positive-semidefinite `S`, radius `0 ≤ Ω`, and
a box containing the origin (`L ≤ 0 ≤ U`), a linear inequality `q ⬝ᵥ u ≤ r` holds for every
`u ∈ ellipsoidalBoxSet S Ω L U` if and only if there exist nonnegative dual variables `α, β ≥ 0`
satisfying `U ⬝ᵥ β - L ⬝ᵥ α + Ω * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖ ≤ r`. -/
theorem forall_mem_ellipsoidalBoxSet_dotProduct_le_iff {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {Ω : ℝ} (hΩ : 0 ≤ Ω) {L U : ι → ℝ} (hL : L ≤ 0) (hU : 0 ≤ U) (q : ι → ℝ) (r : ℝ) :
    (∀ u ∈ ellipsoidalBoxSet S Ω L U, q ⬝ᵥ u ≤ r) ↔
      ∃ α β : ι → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        U ⬝ᵥ β - L ⬝ᵥ α + Ω * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖ ≤ r := by
  refine ⟨?_, ?_⟩
  · intro hall
    rcases hΩ.eq_or_lt with rfl | hΩ_pos
    · refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
      have h0 : q ⬝ᵥ (0 : ι → ℝ) ≤ r :=
        hall 0 (zero_mem_ellipsoidalBoxSet_iff.mpr ⟨hL, hU, le_rfl⟩)
      simpa using h0
    · let P := ellipsoidalBoxSOCP S Ω L U q
      have hslater : P.HasRefinedSlater := ellipsoidalBoxSOCP_hasRefinedSlater S hΩ_pos hL hU q
      have hbound : ∀ ξ : ι → ℝ, P.IsPrimalFeasible ξ → P.c ⬝ᵥ ξ ≤ r := by
        intro ξ hfeas
        have hmem := ellipsoidalBoxSOCP_mem_of_isPrimalFeasible hfeas
        have hsymm : (CFC.sqrt S).IsSymm :=
          (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.isSymm
        change (CFC.sqrt S *ᵥ q) ⬝ᵥ ξ ≤ r
        rw [dotProduct_comm, hsymm.dotProduct_mulVec_comm (x := ξ) (y := q)]
        exact hall (CFC.sqrt S *ᵥ ξ) hmem
      obtain ⟨w, hwFeas, hwObj⟩ :=
        hslater.exists_dualObj_le_of_forall_primalObj_le hbound
      let β : ι → ℝ := fun i ↦ w.β (Sum.inl i)
      let α : ι → ℝ := fun i ↦ w.β (Sum.inr i)
      refine ⟨α, β, fun i ↦ hwFeas.1 (Sum.inr i), fun i ↦ hwFeas.1 (Sum.inl i), ?_⟩
      have hmu : w.μ () = -(CFC.sqrt S *ᵥ (q - β + α)) := ellipsoidalBoxSOCP_mu_eq hwFeas
      have hnorm_le : ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖ ≤ w.θ () := by
        have h1 : ‖WithLp.toLp 2 (w.μ ())‖ ≤ w.θ () := hwFeas.2.1 ()
        have hlp : WithLp.toLp 2 (w.μ ()) = -WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α)) := by
          rw [hmu]; rfl
        rwa [hlp, norm_neg] at h1
      have hobj_eq : P.dualObj w =
          U ⬝ᵥ β - L ⬝ᵥ α + Ω * w.θ () := ellipsoidalBoxSOCP_dualObj_eq S Ω L U q w
      calc U ⬝ᵥ β - L ⬝ᵥ α + Ω * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖
          ≤ U ⬝ᵥ β - L ⬝ᵥ α + Ω * w.θ () :=
            add_le_add_right (mul_le_mul_of_nonneg_left hnorm_le hΩ) _
        _ = P.dualObj w := hobj_eq.symm
        _ ≤ r := hwObj
  · intro hex u hu
    rcases hex with ⟨α, β, hα, hβ, hdual⟩
    rw [mem_ellipsoidalBoxSet_iff] at hu
    rcases hu with ⟨huL, huU, huEll⟩
    have hsplit : q ⬝ᵥ u = u ⬝ᵥ β - u ⬝ᵥ α + (q - β + α) ⬝ᵥ u := by
      simp only [dotProduct, Pi.add_apply, Pi.sub_apply]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have huβ : u ⬝ᵥ β ≤ U ⬝ᵥ β :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (huU i) (hβ i)
    have hLα : L ⬝ᵥ α ≤ u ⬝ᵥ α :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (huL i) (hα i)
    have hqba : (q - β + α) ⬝ᵥ u ≤ Ω * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖ :=
      (forall_mem_ellipsoidSet_dotProduct_le_iff hS hΩ (q - β + α) _).mpr le_rfl u huEll
    linarith

end SupportAndDuality

section Witnesses

private lemma fin2_proj_posSemidef :
    (!![(1 : ℝ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
      add_zero]
    nlinarith [sq_nonneg (x 0)]

private lemma cfcSqrt_fin2_proj :
    CFC.sqrt !![(1 : ℝ), 0; 0, 0] = !![(1 : ℝ), 0; 0, 0] := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 0]
  let R : Matrix (Fin 2) (Fin 2) ℝ := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hS_nn : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ S :=
    Matrix.nonneg_iff_posSemidef.mpr fin2_proj_posSemidef
  have hsq : R * R = S := CFC.sqrt_mul_sqrt_self S hS_nn
  have hsym : R 0 1 = R 1 0 := hR_psd.isHermitian.isSymm.apply 1 0
  have h11_eq : R 1 0 * R 1 0 + R 1 1 * R 1 1 = 0 := by
    have h := congrFun (congrFun hsq 1) 1
    simpa [S, Matrix.mul_apply, Fin.sum_univ_two, hsym] using h
  have h10 : R 1 0 = 0 := by nlinarith [sq_nonneg (R 1 0), sq_nonneg (R 1 1)]
  have h11 : R 1 1 = 0 := by nlinarith [sq_nonneg (R 1 0), sq_nonneg (R 1 1)]
  have h01 : R 0 1 = 0 := hsym.trans h10
  have h00_sq : R 0 0 * R 0 0 = 1 := by
    have h := congrFun (congrFun hsq 0) 0
    simpa [S, Matrix.mul_apply, Fin.sum_univ_two, h01, h10] using h
  have h00_nn : 0 ≤ R 0 0 := hR_psd.diag_nonneg
  have h00 : R 0 0 = 1 := by nlinarith
  ext i j; fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private lemma cfcSqrt_fin2_one :
    CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have hsq : R * R = 1 := CFC.sqrt_mul_sqrt_self 1 zero_le_one
  have hsym : R 0 1 = R 1 0 := hR_psd.isHermitian.isSymm.apply 1 0
  have h00_nn : 0 ≤ R 0 0 := hR_psd.diag_nonneg
  have h11_nn : 0 ≤ R 1 1 := hR_psd.diag_nonneg
  have h00_eq : R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hsq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, hsym] at h
    nlinarith
  have h11_eq : R 1 0 ^ 2 + R 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hsq 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, hsym] at h
    nlinarith
  have h01_eq : R 1 0 * (R 0 0 + R 1 1) = 0 := by
    have h := congrFun (congrFun hsq 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne, hsym] at h
    nlinarith
  have h10 : R 1 0 = 0 := by
    rcases mul_eq_zero.mp h01_eq with h | h
    · exact h
    · have h00_0 : R 0 0 = 0 := by linarith
      have h11_0 : R 1 1 = 0 := by linarith
      have hpos : ∀ x : Fin 2 → ℝ,
          0 ≤ x 0 ^ 2 * R 0 0 + 2 * x 0 * x 1 * R 1 0 + x 1 ^ 2 * R 1 1 := by
        intro x
        have hx := hR_psd.dotProduct_mulVec_nonneg x
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym] at hx
        nlinarith
      have h1 := hpos ![1, 1]
      have h2 := hpos ![1, -1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h00_0, h11_0] at h1 h2
      linarith
  have h01 : R 0 1 = 0 := hsym.trans h10
  have h00 : R 0 0 = 1 := by nlinarith
  have h11 : R 1 1 = 1 := by nlinarith
  ext i j; fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- **Planar singular-covariance and boundary-box witness**: on `Fin 2`, for the singular
positive-semidefinite matrix `S = !![1, 0; 0, 0]`, boundary box `L = ![0, -1] ≤ 0 ≤ ![1, 1] = U`,
radius `Ω = 1`, `q = ![-1, 1]`, and `r = 0`, `S` is positive semidefinite (and singular), the
robust inequality `∀ u ∈ ellipsoidalBoxSet S 1 L U, q ⬝ᵥ u ≤ 0` holds, and dual attainment holds at
`α = ![1, 0]`, `β = ![0, 0]`. -/
theorem fin2_singular_ellipsoidalBox_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 0]
    let L : Fin 2 → ℝ := ![0, -1]
    let U : Fin 2 → ℝ := ![1, 1]
    let q : Fin 2 → ℝ := ![-1, 1]
    S.PosSemidef ∧ ¬ S.PosDef ∧
      (∀ u ∈ ellipsoidalBoxSet S 1 L U, q ⬝ᵥ u ≤ 0) ∧
      (∃ α β : Fin 2 → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        U ⬝ᵥ β - L ⬝ᵥ α + 1 * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖ ≤ 0) := by
  intro S L U q
  have hS_psd : S.PosSemidef := fin2_proj_posSemidef
  have hS_not_pd : ¬ S.PosDef := by
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![0, 1]) (by simp)
    simp [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hpos
  have hprimal : ∀ u ∈ ellipsoidalBoxSet S 1 L U, q ⬝ᵥ u ≤ 0 := by
    intro u hu
    rw [mem_ellipsoidalBoxSet_iff, mem_ellipsoidSet_iff] at hu
    rcases hu with ⟨huL, -, ξ, -, rfl⟩
    have hu0 : 0 ≤ (CFC.sqrt S *ᵥ ξ) 0 := huL 0
    have hvec : CFC.sqrt S *ᵥ ξ = ![ξ 0, 0] := by
      rw [cfcSqrt_fin2_proj]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hvec] at hu0 ⊢
    simp only [Matrix.cons_val_zero] at hu0
    simp [q, dotProduct, Fin.sum_univ_two]
    linarith
  have hdual : ∃ α β : Fin 2 → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      U ⬝ᵥ β - L ⬝ᵥ α + 1 * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (q - β + α))‖ ≤ 0 := by
    refine ⟨![1, 0], ![0, 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp
    · rw [cfcSqrt_fin2_proj]
      have hmv : !![(1 : ℝ), 0; 0, 0] *ᵥ (q - ![0, 0] + ![1, 0]) = 0 := by
        ext i; fin_cases i <;>
          simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hmv]
      have hnorm0 : ‖WithLp.toLp 2 (0 : Fin 2 → ℝ)‖ = 0 := norm_zero
      rw [hnorm0]
      simp [U, L, dotProduct, Fin.sum_univ_two]
  exact ⟨hS_psd, hS_not_pd, hprimal, hdual⟩

/-- **Sharpness of `0 ∈ [L, U]` (tangent ellipsoidal box without dual attainment)**: on `Fin 2`,
with `S = 1`, `Ω = 1`, `L = ![1, -1]`, `U = ![1, 1]` (so `0 ∉ [L, U]`), `q = ![0, 1]`, and `r = 0`,
`ellipsoidalBoxSet 1 1 L U = {![1, 0]}` so `∀ u ∈ ellipsoidalBoxSet 1 1 L U, q ⬝ᵥ u ≤ 0` holds,
yet no `α, β ≥ 0` satisfies
`U ⬝ᵥ β - L ⬝ᵥ α + 1 * ‖WithLp.toLp 2 (CFC.sqrt 1 *ᵥ (q - β + α))‖ ≤ 0`. -/
theorem fin2_tangent_ellipsoidalBox_no_dual_attainment :
    let L : Fin 2 → ℝ := ![1, -1]
    let U : Fin 2 → ℝ := ![1, 1]
    let q : Fin 2 → ℝ := ![0, 1]
    (0 : Fin 2 → ℝ) ∉ Set.Icc L U ∧
      ellipsoidalBoxSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 L U = {![1, 0]} ∧
      (∀ u ∈ ellipsoidalBoxSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 L U, q ⬝ᵥ u ≤ 0) ∧
      ¬ ∃ α β : Fin 2 → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        U ⬝ᵥ β - L ⬝ᵥ α +
          1 * ‖WithLp.toLp 2 (CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (q - β + α))‖ ≤ 0 := by
  intro L U q
  have hzero_not_mem : (0 : Fin 2 → ℝ) ∉ Set.Icc L U := by
    intro h0
    have h00 : L 0 ≤ (0 : Fin 2 → ℝ) 0 := h0.1 0
    change (1 : ℝ) ≤ 0 at h00
    linarith
  have hset_eq : ellipsoidalBoxSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 L U = {![1, 0]} := by
    ext u
    simp only [mem_ellipsoidalBoxSet_iff, mem_ellipsoidSet_iff, cfcSqrt_fin2_one,
      Matrix.one_mulVec, exists_eq_right, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨huL, huU, hunorm⟩
      have hu0 : u 0 = 1 := le_antisymm (by simpa [U] using huU 0) (by simpa [L] using huL 0)
      have hsq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hunorm 2
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_two] at h1
        simpa using h1
      have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 1)]
      ext i; fin_cases i <;> simp [hu0, hu1]
    · rintro rfl
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp [L]
      · fin_cases i <;> simp [U]
      · rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two]
  have hprimal : ∀ u ∈ ellipsoidalBoxSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 L U, q ⬝ᵥ u ≤ 0 := by
    intro u hu
    rw [hset_eq, Set.mem_singleton_iff] at hu
    subst hu
    simp [q, dotProduct, Fin.sum_univ_two]
  have hno_dual : ¬ ∃ α β : Fin 2 → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      U ⬝ᵥ β - L ⬝ᵥ α +
        1 * ‖WithLp.toLp 2 (CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (q - β + α))‖ ≤ 0 := by
    rintro ⟨α, β, hα, hβ, hle⟩
    rw [cfcSqrt_fin2_one, Matrix.one_mulVec, one_mul] at hle
    have hα1 : 0 ≤ α 1 := hα 1
    have hβ1 : 0 ≤ β 1 := hβ 1
    let N : ℝ := ‖WithLp.toLp 2 (q - β + α)‖
    have hN_nn : 0 ≤ N := norm_nonneg _
    have hN_sq : N ^ 2 = (β 0 - α 0) ^ 2 + (1 - β 1 + α 1) ^ 2 := by
      have h1 : N ^ 2 = ∑ i : Fin 2, ‖(q - β + α) i‖ ^ 2 := by
        dsimp only [N]
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [h1, Fin.sum_univ_two]
      simp only [q, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      ring
    have hlin : (β 0 - α 0) + β 1 + α 1 + N ≤ 0 := by
      have hdot : U ⬝ᵥ β - L ⬝ᵥ α = (β 0 - α 0) + β 1 + α 1 := by
        simp [U, L, dotProduct, Fin.sum_univ_two]
        ring
      linarith
    have hN_ge : -(β 0 - α 0) ≤ N := by
      have hsq_ge : (β 0 - α 0) ^ 2 ≤ N ^ 2 := by nlinarith [sq_nonneg (1 - β 1 + α 1)]
      nlinarith [sq_nonneg (N + (β 0 - α 0))]
    have hβ1_0 : β 1 = 0 := by linarith
    have hα1_0 : α 1 = 0 := by linarith
    have hN_eq : N = -(β 0 - α 0) := by linarith
    rw [hβ1_0, hα1_0] at hN_sq
    nlinarith
  exact ⟨hzero_not_mem, hset_eq, hprimal, hno_dual⟩

end Witnesses

end Optimization
