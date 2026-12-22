module

public import PaperLib.Analysis.CStarAlgebra.RealRankZero
public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Star.Unitary

import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
import PaperLib.Analysis.CStarAlgebra.UnitaryComponent
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal

/-!
# Real Rank Zero of $\mathcal{B}(H)$, Projection Lifting, and Path-Connectedness of
# $\mathcal{U}(\mathcal{B}(H))$

This module develops four central structural properties of projections and unitaries in
$C^*$-algebras and Hilbert-space operator algebras $\mathcal{B}(H)$:

1. **Real rank zero of $\mathcal{B}(H)$** (`CStarAlgebra.hasRealRankZero_continuousLinearMap`):
   every bounded self-adjoint operator $T \in \mathcal{B}(H)$ on a complex Hilbert space is
   norm-approximated by an invertible self-adjoint operator via continuous functional calculus and
   kernel projections.
2. **Projection lifting for real-rank-zero quotients**
   (`CStarAlgebra.exists_isStarProjection_lift_of_surjective`,
   `CStarAlgebra.exists_orthogonal_projection_lift_of_surjective`,
   `ContinuousLinearMap.exists_orthogonal_projection_lift_calkin`): every single $*$-projection and
   every finite partition of unity by mutually orthogonal $*$-projections along a surjective unital
   $*$-homomorphism out of a real-rank-zero $C^*$-algebra lifts to orthogonal $*$-projections
   summing to $1$, specializing to the Calkin algebra
   $\mathcal{Q}(H) = \mathcal{B}(H)/\mathcal{K}(H)$.
3. **Path-connectedness of $\mathcal{U}(\mathcal{B}(H))$**
   (`Unitary.unitary_mem_pathComponentOne_continuousLinearMap`,
   `Unitary.instPathConnectedSpaceUnitaryContinuousLinearMap`): every unitary on a complex Hilbert
   space factors as a product of three exponential unitaries via the spectral splitting of its real
   part at $-1/2$.
4. **Separable Hilbert space partial-isometry equivalence**
   (`ContinuousLinearMap.exists_isPartialIsometry_of_not_isCompactOperator`,
   `ContinuousLinearMap.exists_orthogonal_noncompact_projections`): on a separable complex Hilbert
   space, any two non-compact $*$-projections are Murray--von Neumann equivalent via a partial
   isometry, and every infinite-dimensional separable space admits finite partitions of unity into
   mutually orthogonal non-compact projections.

## Main declarations

- `CStarAlgebra.hasRealRankZero_continuousLinearMap`: $\mathcal{B}(H)$ has real rank zero.
- `CStarAlgebra.exists_isStarProjection_lift_of_surjective`: single $*$-projection lifting for
  surjective unital $*$-homomorphisms out of a real-rank-zero $C^*$-algebra.
- `CStarAlgebra.exists_orthogonal_projection_lift_of_surjective`: finite orthogonal projection
  partition lifting for surjective unital $*$-homomorphisms out of a real-rank-zero $C^*$-algebra.
- `ContinuousLinearMap.exists_orthogonal_projection_lift_calkin`: Calkin-algebra specialization of
  orthogonal projection lifting.
- `Unitary.unitary_mem_pathComponentOne_continuousLinearMap`,
  `Unitary.pathConnectedSpace_continuousLinearMap`,
  `Unitary.instPathConnectedSpaceUnitaryContinuousLinearMap`: every unitary in $\mathcal{B}(H)$ lies
  in $\mathcal{U}_0(\mathcal{B}(H))$ and $\mathcal{U}(\mathcal{B}(H))$ is path-connected.
- `ContinuousLinearMap.exists_isPartialIsometry_of_not_isCompactOperator`,
  `ContinuousLinearMap.exists_orthogonal_noncompact_projections`: partial-isometry equivalence and
  orthogonal partitions for non-compact projections on separable Hilbert spaces.
- `CStarAlgebra.witness_fin_two_realRankZero_and_unitary_path`,
  `ContinuousLinearMap.witness_lp_nat_two_noncompact_projections`: concrete witnesses on
  $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) and $\ell^2(\mathbb{N}, \mathbb{C})$.

## References

* Shanwen Hu, Yifeng Xue, *Completeness of $n$--tuple of projections in $C^*$--algebras*,
  arXiv:1210.4670 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace NNReal lp

/-! ### Helper Lemmas for Kernel Projections, Block Diagonal Algebra, and Functional Calculus -/

section Helpers

private lemma norm_le_one_of_isStarProjection_cstar {B : Type*} [CStarAlgebra B] {p : B}
    (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ ^ 2 = ‖p‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  nlinarith [norm_nonneg p]

private lemma ker_starProjection_mul_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F : H →L[ℂ] H) :
    F * F.ker.starProjection = 0 := by
  ext x
  change F (F.ker.starProjection x) = 0
  exact Submodule.starProjection_apply_mem F.ker x

private lemma mul_ker_starProjection_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : H →L[ℂ] H} (hF : IsSelfAdjoint F) :
    F.ker.starProjection * F = 0 := by
  have h0 := congrArg star (ker_starProjection_mul_left F)
  rwa [star_mul, (isSelfAdjoint_starProjection F.ker).star_eq, hF.star_eq, star_zero] at h0

private lemma one_sub_ker_starProjection_mul_of_mul_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F G : H →L[ℂ] H} (hFG : F * G = 0) :
    (1 - F.ker.starProjection) * G = 0 := by
  ext x
  have hmem : G x ∈ F.ker := by
    change F (G x) = 0
    exact DFunLike.congr_fun hFG x
  change G x - F.ker.starProjection (G x) = 0
  rw [Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]

private lemma mul_one_sub_ker_starProjection_of_mul_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F G : H →L[ℂ] H} (hG : IsSelfAdjoint G)
    (hFG : F * G = 0) :
    G * (1 - F.ker.starProjection) = 0 := by
  have h0 := congrArg star (one_sub_ker_starProjection_mul_of_mul_eq_zero hFG)
  rwa [star_mul, star_sub, star_one, (isSelfAdjoint_starProjection F.ker).star_eq, hG.star_eq,
    star_zero] at h0

private lemma commute_ker_starProjection_of_commute {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F X : H →L[ℂ] H}
    (hX : Commute X F) (hXs : Commute (star X) F) :
    Commute F.ker.starProjection X := by
  let P : H →L[ℂ] H := F.ker.starProjection
  have hP_sa : star P = P := (isSelfAdjoint_starProjection F.ker).star_eq
  have hinv (Y : H →L[ℂ] H) (hYF : Commute Y F) : P * Y * P = Y * P := by
    ext x
    change P (Y (P x)) = Y (P x)
    refine Submodule.starProjection_eq_self_iff.mpr ?_
    change F (Y (P x)) = 0
    have h1 : F (Y (P x)) = Y (F (P x)) := by
      simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hYF.symm.eq (P x)
    rw [h1, show F (P x) = 0 from Submodule.starProjection_apply_mem F.ker x, map_zero]
  have h1 : P * X * P = X * P := hinv X hX
  have h2 : P * star X * P = star X * P := hinv (star X) hXs
  have h3 : P * X * P = P * X := by
    have hs := congrArg star h2
    simp only [star_mul, star_star] at hs
    change star P * X * star P = star P * X at hs
    rw [hP_sa] at hs
    exact hs
  exact h3.symm.trans h1

private lemma block_diag_mul {A : Type*} [Ring A] {P : A} (hP : IsIdempotentElem P)
    {a₁ b₁ a₂ b₂ : A} (ha₂ : Commute P a₂) (hb₂ : Commute P b₂) :
    (a₁ * (1 - P) + b₁ * P) * (a₂ * (1 - P) + b₂ * P) =
      (a₁ * a₂) * (1 - P) + (b₁ * b₂) * P := by
  have hP2 : P * P = P := hP.eq
  have h1P2 : (1 - P) * (1 - P) = 1 - P := hP.one_sub.eq
  have hP1P : P * (1 - P) = 0 := hP.mul_one_sub_self
  have h1PP : (1 - P) * P = 0 := hP.one_sub_mul_self
  have h1Pa₂ : (1 - P) * a₂ = a₂ * (1 - P) := ((Commute.one_left a₂).sub_left ha₂).eq
  have h1Pb₂ : (1 - P) * b₂ = b₂ * (1 - P) := ((Commute.one_left b₂).sub_left hb₂).eq
  calc (a₁ * (1 - P) + b₁ * P) * (a₂ * (1 - P) + b₂ * P)
      = a₁ * (((1 - P) * a₂) * (1 - P)) + a₁ * (((1 - P) * b₂) * P) +
        b₁ * ((P * a₂) * (1 - P)) + b₁ * ((P * b₂) * P) := by noncomm_ring
    _ = a₁ * (a₂ * ((1 - P) * (1 - P))) + a₁ * (b₂ * ((1 - P) * P)) +
        b₁ * (a₂ * (P * (1 - P))) + b₁ * (b₂ * (P * P)) := by
        rw [h1Pa₂, h1Pb₂, ha₂.eq, hb₂.eq]
        noncomm_ring
    _ = (a₁ * a₂) * (1 - P) + (b₁ * b₂) * P := by
        rw [h1P2, h1PP, hP1P, hP2]
        noncomm_ring

private lemma star_block_diag {A : Type*} [Ring A] [StarRing A] {P : A}
    (hP : IsSelfAdjoint P) {a b : A} (ha : Commute P a) (hb : Commute P b) :
    star (a * (1 - P) + b * P) = star a * (1 - P) + star b * P := by
  have hsa : Commute P (star a) := by
    rw [commute_iff_eq]
    simpa [hP.star_eq] using (congrArg star ha.eq).symm
  have hsb : Commute P (star b) := by
    rw [commute_iff_eq]
    simpa [hP.star_eq] using (congrArg star hb.eq).symm
  rw [star_add, star_mul, star_mul, star_sub, star_one, hP.star_eq,
    ((Commute.one_left (star a)).sub_left hsa).eq, hsb.eq]

private lemma cfc_mul_eq_zero_of_mul_eq_zero {A : Type*} [CStarAlgebra A] {a : A}
    (_ha : IsSelfAdjoint a) {f g : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ a))
    (hg : ContinuousOn g (spectrum ℝ a)) (hfg : ∀ t ∈ spectrum ℝ a, f t * g t = 0) :
    cfc f a * cfc g a = 0 := by
  rw [← cfc_mul f g a hf hg, cfc_congr hfg, cfc_const_zero ℝ a]

private lemma conjugate_le_conjugate_of_isSelfAdjoint {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {p a b : A} (hp : IsSelfAdjoint p) (hab : a ≤ b) :
    p * a * p ≤ p * b * p := by
  simpa only [hp.star_eq] using hp.conjugate_le_conjugate hab

private lemma isSelfAdjoint_mul_of_commute {A : Type*} [Ring A] [StarRing A] {a b : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hab : Commute a b) :
    IsSelfAdjoint (a * b) :=
  (IsSelfAdjoint.commute_iff ha hb).mp hab

private lemma isUnit_of_isUnit_mul_self {A : Type*} [Monoid A] {a : A} (ha : IsUnit (a * a)) :
    IsUnit a :=
  (Commute.refl a).isUnit_mul_iff.mp ha |>.1

end Helpers

/-! ### Section 1: Real Rank Zero of $\mathcal{B}(H)$ -/

namespace CStarAlgebra

section RealRankZeroBLH

/-- For every complex Hilbert space $H$, the operator algebra $\mathcal{B}(H)$ has real rank
zero: invertible self-adjoint bounded operators are operator-norm dense in the self-adjoint
bounded operators. -/
theorem hasRealRankZero_continuousLinearMap (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : HasRealRankZero (H →L[ℂ] H) := by
  rw [hasRealRankZero_iff_unital]
  intro T hT ε hε
  set δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  let f : ℝ → ℝ := fun t ↦ max 0 (δ - |t|)
  let g : ℝ → ℝ := fun t ↦ max 0 (|t| - δ)
  have hf_cont : Continuous f := continuous_const.max (continuous_const.sub continuous_abs)
  have hg_cont : Continuous g := continuous_const.max (continuous_abs.sub continuous_const)
  let F : H →L[ℂ] H := cfc f T
  let G : H →L[ℂ] H := cfc g T
  let P : H →L[ℂ] H := F.ker.starProjection
  have hF_sa : IsSelfAdjoint F := cfc_predicate f T
  have hG_sa : IsSelfAdjoint G := cfc_predicate g T
  have hP_proj : IsStarProjection P := isStarProjection_starProjection
  have hTF : Commute T F := (Commute.cfc_real (Commute.refl T) f).symm
  have hPT : Commute P T :=
    commute_ker_starProjection_of_commute hTF (hT.star_eq.symm ▸ hTF)
  have hPF : P * F = 0 := mul_ker_starProjection_of_isSelfAdjoint hF_sa
  have hFG : F * G = 0 := by
    refine cfc_mul_eq_zero_of_mul_eq_zero hT hf_cont.continuousOn hg_cont.continuousOn
      fun t _ ↦ ?_
    rcases le_total |t| δ with ht | ht
    · simp [g, max_eq_left (sub_nonpos.mpr ht)]
    · simp [f, max_eq_left (sub_nonpos.mpr ht)]
  have h1PG : (1 - P) * G = 0 := one_sub_ker_starProjection_mul_of_mul_eq_zero hFG
  have hG1P : G * (1 - P) = 0 := mul_one_sub_ker_starProjection_of_mul_eq_zero hG_sa hFG
  let S : H →L[ℂ] H := (δ : ℂ) • (1 : H →L[ℂ] H) * (1 - P) + T * P
  have hS_sa : IsSelfAdjoint S := by
    refine IsSelfAdjoint.add ?_ (isSelfAdjoint_mul_of_commute hT hP_proj.isSelfAdjoint hPT.symm)
    rw [IsSelfAdjoint, star_mul, star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
      hP_proj.one_sub.isSelfAdjoint.star_eq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hS_sq : S * S = T ^ 2 * P + ((δ ^ 2 : ℝ) : ℂ) • (1 - P) := by
    have hmul := block_diag_mul hP_proj.isIdempotentElem
      (a₁ := (δ : ℂ) • (1 : H →L[ℂ] H)) (b₁ := T)
      (Commute.smul_right (Commute.one_right P) (δ : ℂ)) hPT
    dsimp only [S]
    rw [hmul, smul_mul_smul_comm, one_mul, smul_one_mul, ← Complex.ofReal_mul, ← sq, ← sq,
      add_comm]
  have hTF_ge : algebraMap ℝ (H →L[ℂ] H) (δ ^ 2 / 2) ≤ T ^ 2 + F ^ 2 := by
    have hsum_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2 + f t ^ 2) (spectrum ℝ T) :=
      ((continuous_id.pow 2).add (hf_cont.pow 2)).continuousOn
    have hcfc : T ^ 2 + F ^ 2 = cfc (fun t : ℝ ↦ t ^ 2 + f t ^ 2) T := by
      rw [cfc_add T (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ f t ^ 2)
          ((continuous_id.pow 2).continuousOn) (hf_cont.pow 2).continuousOn,
        cfc_pow_id (R := ℝ) T 2 hT, cfc_pow f 2 T hf_cont.continuousOn hT]
    rw [hcfc, algebraMap_le_cfc_iff _ _ _ hsum_cont hT]
    intro t _
    rcases le_total |t| δ with ht | ht
    · have hfval : f t = δ - |t| := max_eq_right (sub_nonneg.mpr ht)
      rw [hfval]
      nlinarith [sq_abs t, sq_nonneg (|t| - δ / 2)]
    · have htsq : δ ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ hδ.le ht 2
      nlinarith [sq_nonneg (f t)]
  have hSS_ge : algebraMap ℝ (H →L[ℂ] H) (δ ^ 2 / 2) ≤ S * S := by
    have hconj : algebraMap ℝ (H →L[ℂ] H) (δ ^ 2 / 2) * P ≤ T ^ 2 * P := by
      have h1 := conjugate_le_conjugate_of_isSelfAdjoint hP_proj.isSelfAdjoint hTF_ge
      have hL : P * algebraMap ℝ (H →L[ℂ] H) (δ ^ 2 / 2) * P =
          algebraMap ℝ (H →L[ℂ] H) (δ ^ 2 / 2) * P := by
        rw [← Algebra.commutes, mul_assoc, hP_proj.isIdempotentElem.eq, Algebra.commutes]
      have hR : P * (T ^ 2 + F ^ 2) * P = T ^ 2 * P := calc
        P * (T ^ 2 + F ^ 2) * P = (P * T ^ 2) * P + (P * F) * F * P := by noncomm_ring
        _ = T ^ 2 * P := by
            rw [(hPT.pow_right 2).eq, mul_assoc, hP_proj.isIdempotentElem.eq, hPF,
              zero_mul, zero_mul, add_zero]
      rwa [hL, hR] at h1
    have hcomp : algebraMap ℝ (H →L[ℂ] H) (δ ^ 2 / 2) * (1 - P) ≤
        ((δ ^ 2 : ℝ) : ℂ) • (1 - P) := by
      have h1P_nonneg : 0 ≤ 1 - P :=
        ContinuousLinearMap.nonneg_iff_isPositive.mpr
          (ContinuousLinearMap.IsPositive.of_isStarProjection hP_proj.one_sub)
      have hsub_nonneg : 0 ≤ (δ ^ 2 / 2 : ℝ) • (1 - P) :=
        smul_nonneg (by positivity) h1P_nonneg
      rw [← sub_nonneg]
      convert hsub_nonneg using 1
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← Complex.coe_smul, ← sub_smul]
      congr 1; push_cast; ring
    have hsum : algebraMap ℝ (H →L[ℂ] H) (δ ^ 2 / 2) * P +
        algebraMap ℝ (H →L[ℂ] H) (δ ^ 2 / 2) * (1 - P) =
        algebraMap ℝ (H →L[ℂ] H) (δ ^ 2 / 2) := by
      rw [← mul_add, add_sub_cancel, mul_one]
    rw [hS_sq, ← hsum]
    exact add_le_add hconj hcomp
  have hS_unit : IsUnit S := by
    have hSS_sa : IsSelfAdjoint (S * S) := by rw [IsSelfAdjoint, star_mul, hS_sa.star_eq]
    have hspec : (0 : ℝ) ∉ spectrum ℝ (S * S) := fun h0 ↦ by
      have hle := (algebraMap_le_iff_le_spectrum (a := S * S) (ha := hSS_sa)).mp hSS_ge 0 h0
      linarith [sq_pos_of_pos hδ]
    exact isUnit_of_isUnit_mul_self (spectrum.isUnit_of_zero_notMem ℝ hspec)
  have hT_bound : ‖T * (1 - P)‖ ≤ δ := by
    have hspec_le : T ^ 2 ≤ (algebraMap ℝ (H →L[ℂ] H) δ + G) ^ 2 := by
      have hlin_cont : ContinuousOn (fun t : ℝ ↦ (δ + g t) ^ 2) (spectrum ℝ T) :=
        ((continuous_const.add hg_cont).pow 2).continuousOn
      have hlhs : T ^ 2 = cfc (fun t : ℝ ↦ t ^ 2) T := (cfc_pow_id (R := ℝ) T 2 hT).symm
      have hrhs : (algebraMap ℝ (H →L[ℂ] H) δ + G) ^ 2 =
          cfc (fun t : ℝ ↦ (δ + g t) ^ 2) T := by
        have hlin : algebraMap ℝ (H →L[ℂ] H) δ + G = cfc (fun t : ℝ ↦ δ + g t) T := by
          rw [cfc_add T (fun _ : ℝ ↦ δ) g continuousOn_const hg_cont.continuousOn,
            cfc_const δ T hT]
        rw [hlin, cfc_pow (fun t : ℝ ↦ δ + g t) 2 T
          (continuous_const.add hg_cont).continuousOn hT]
      rw [hlhs, hrhs, cfc_le_iff (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ (δ + g t) ^ 2) T
        (continuous_id.pow 2).continuousOn hlin_cont hT]
      intro t _
      have habs : |t| ≤ δ + g t := by
        rcases le_total |t| δ with ht | ht
        · exact ht.trans (le_add_of_nonneg_right (le_max_left 0 _))
        · simp [g, max_eq_right (sub_nonneg.mpr ht)]
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) habs 2
    have hconj : star (T * (1 - P)) * (T * (1 - P)) ≤ algebraMap ℝ (H →L[ℂ] H) (δ ^ 2) := by
      have h1 := conjugate_le_conjugate_of_isSelfAdjoint hP_proj.one_sub.isSelfAdjoint hspec_le
      have hL : (1 - P) * T ^ 2 * (1 - P) = star (T * (1 - P)) * (T * (1 - P)) := by
        rw [star_mul, hP_proj.one_sub.isSelfAdjoint.star_eq, hT.star_eq, sq]
        noncomm_ring
      have hR : (1 - P) * (algebraMap ℝ (H →L[ℂ] H) δ + G) ^ 2 * (1 - P) =
          algebraMap ℝ (H →L[ℂ] H) (δ ^ 2) * (1 - P) := by
        calc (1 - P) * (algebraMap ℝ (H →L[ℂ] H) δ + G) ^ 2 * (1 - P)
            = (1 - P) * algebraMap ℝ (H →L[ℂ] H) δ ^ 2 * (1 - P) +
              (1 - P) * algebraMap ℝ (H →L[ℂ] H) δ * (G * (1 - P)) +
              ((1 - P) * G) * algebraMap ℝ (H →L[ℂ] H) δ * (1 - P) +
              ((1 - P) * G) * (G * (1 - P)) := by noncomm_ring
          _ = algebraMap ℝ (H →L[ℂ] H) (δ ^ 2) * (1 - P) := by
              simp only [hG1P, h1PG, mul_zero, zero_mul, add_zero]
              rw [← map_pow, ← Algebra.commutes, mul_assoc, hP_proj.one_sub.isIdempotentElem.eq,
                Algebra.commutes]
      rw [hL, hR] at h1
      have h2 : algebraMap ℝ (H →L[ℂ] H) (δ ^ 2) * (1 - P) ≤
          algebraMap ℝ (H →L[ℂ] H) (δ ^ 2) := by
        have hdiff : algebraMap ℝ (H →L[ℂ] H) (δ ^ 2) -
            algebraMap ℝ (H →L[ℂ] H) (δ ^ 2) * (1 - P) = (δ ^ 2 : ℝ) • P := by
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← smul_sub,
            sub_sub_cancel]
        rw [← sub_nonneg, hdiff]
        exact smul_nonneg (sq_nonneg δ)
          (ContinuousLinearMap.nonneg_iff_isPositive.mpr
            (ContinuousLinearMap.IsPositive.of_isStarProjection hP_proj))
      exact h1.trans h2
    have hnorm_sq : ‖T * (1 - P)‖ ^ 2 ≤ δ ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg δ)
        (star_mul_self_nonneg _)).mpr hconj
    nlinarith [norm_nonneg (T * (1 - P))]
  have hS_dist : ‖S - T‖ < ε := by
    have hdiff : S - T = (δ : ℂ) • (1 - P) - T * (1 - P) := by
      calc S - T = (δ : ℂ) • (1 - P) + T * P - T * (P + (1 - P)) := by
            dsimp only [S]; rw [smul_one_mul, add_sub_cancel, mul_one]
        _ = (δ : ℂ) • (1 - P) - T * (1 - P) := by rw [mul_add]; abel
    have h1P_norm : ‖1 - P‖ ≤ 1 := norm_le_one_of_isStarProjection_cstar hP_proj.one_sub
    have hterm1 : ‖(δ : ℂ) • (1 - P)‖ ≤ δ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact mul_le_of_le_one_right hδ.le h1P_norm
    calc ‖S - T‖ = ‖(δ : ℂ) • (1 - P) - T * (1 - P)‖ := by rw [hdiff]
      _ ≤ ‖(δ : ℂ) • (1 - P)‖ + ‖T * (1 - P)‖ := norm_sub_le _ _
      _ ≤ δ + δ := add_le_add hterm1 hT_bound
      _ < ε := by dsimp only [δ]; linarith
  exact ⟨S, hS_sa, hS_unit, hS_dist⟩

end RealRankZeroBLH

/-! ### Section 2: Projection Lifting for Real-Rank-Zero $C^*$-Algebras -/

section ProjectionLifting

private lemma norm_two_mul_proj_sub_one_le {B : Type*} [CStarAlgebra B] {q : B}
    (hq : IsStarProjection q) : ‖q - (1 / 2 : ℂ) • (1 : B)‖ ≤ 1 / 2 := by
  let w : B := (2 : ℂ) • q - 1
  have hw_sa : IsSelfAdjoint w := by
    simp [w, IsSelfAdjoint, hq.isSelfAdjoint.star_eq]
  have hw_sq : w * w = 1 := by
    dsimp only [w]
    rw [show (2 : ℂ) • q = q + q from two_smul ℂ q]
    have hq2 : q * q = q := hq.isIdempotentElem.eq
    noncomm_ring [hq2]
  have hw_norm : ‖w‖ ≤ 1 := by
    have hsq : ‖w‖ ^ 2 = ‖(1 : B)‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, hw_sa.star_eq, hw_sq]
    have h1 : ‖(1 : B)‖ ≤ 1 := norm_le_one_of_isStarProjection_cstar (.one B)
    nlinarith [norm_nonneg w]
  have hhalf : q - (1 / 2 : ℂ) • (1 : B) = (1 / 2 : ℂ) • w := by
    dsimp only [w]
    rw [smul_sub, smul_smul]
    norm_num
  rw [hhalf, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  nlinarith

private lemma abs_indicator_Ioi_sub_le_of_sq_sub_quarter {t : ℝ}
    (ht : |t ^ 2 - 1 / 4| ≤ 9 / 64) :
    |(Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) t - (t + 1 / 2)| ≤ 9 / 32 := by
  rcases le_or_gt t 0 with hle | hgt
  · rw [Set.indicator_of_notMem (not_lt.mpr hle), zero_sub, abs_neg]
    have hprod : |t + 1 / 2| * (1 / 2) ≤ |t ^ 2 - 1 / 4| := by
      have h1 : (1 / 2 : ℝ) ≤ |t - 1 / 2| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      calc |t + 1 / 2| * (1 / 2) ≤ |t + 1 / 2| * |t - 1 / 2| :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |(t + 1 / 2) * (t - 1 / 2)| := (abs_mul _ _).symm
        _ = |t ^ 2 - 1 / 4| := by congr 1; ring
    linarith
  · rw [Set.indicator_of_mem hgt, Pi.one_apply]
    have hprod : |1 - (t + 1 / 2)| * (1 / 2) ≤ |t ^ 2 - 1 / 4| := by
      have h1 : (1 / 2 : ℝ) ≤ |t + 1 / 2| := by
        rw [abs_of_pos (by linarith)]; linarith
      calc |1 - (t + 1 / 2)| * (1 / 2) ≤ |1 / 2 - t| * |t + 1 / 2| := by
            rw [show 1 - (t + 1 / 2) = 1 / 2 - t by ring]
            exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |(1 / 2 - t) * (t + 1 / 2)| := (abs_mul _ _).symm
        _ = |-(t ^ 2 - 1 / 4)| := by congr 1; ring
        _ = |t ^ 2 - 1 / 4| := abs_neg _
    linarith

/-- **Single-projection lifting:** if $A$ and $B$ are unital complex $C^*$-algebras with $A$ of
real rank zero and $\pi \colon A \to B$ is a surjective unital $*$-homomorphism, then every
$*$-projection $q \in B$ lifts to a $*$-projection $R \in A$ satisfying $\pi(R) = q$. -/
theorem exists_isStarProjection_lift_of_surjective {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (hA : HasRealRankZero A) {π : A →⋆ₐ[ℂ] B} (hπ : Function.Surjective π)
    {q : B} (hq : IsStarProjection q) :
    ∃ R : A, IsStarProjection R ∧ π R = q := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  obtain ⟨a₀, ha₀⟩ := hπ q
  let a : A := (2⁻¹ : ℂ) • (a₀ + star a₀)
  have ha_sa : IsSelfAdjoint a := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    simp [a]
  have hπa : π a = q := by
    rw [map_smul, map_add, map_star, ha₀, hq.isSelfAdjoint.star_eq, ← two_smul ℂ q, smul_smul]
    norm_num
  have ha_shift_sa : IsSelfAdjoint (a - (1 / 2 : ℂ) • (1 : A)) := by
    refine ha_sa.sub ?_
    rw [IsSelfAdjoint, star_smul, star_one]
    simp
  obtain ⟨y, hy_sa, hy_unit, hy_dist⟩ :=
    (hasRealRankZero_iff_unital A).mp hA (a - (1 / 2 : ℂ) • 1) ha_shift_sa (1 / 8) (by norm_num)
  let ind : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)
  let r : A := cfc ind y
  have hr : IsStarProjection r := TauCeti.isStarProjection_cfc_indicator y (Set.Ioi (0 : ℝ))
  have hind_cont : ContinuousOn ind (spectrum ℝ y) :=
    hy_unit.continuousOn_indicator_spectrum frontier_Ioi.subset
  have hπy_sa : IsSelfAdjoint (π y) := hy_sa.map π
  have hπy_unit : IsUnit (π y) := hy_unit.map π
  have hπr_eq : π r = cfc ind (π y) :=
    (π.restrictScalars ℝ).map_cfc ind y hind_cont (map_continuous π) hy_sa hπy_sa
  let x : B := π y
  let q₀ : B := q - (1 / 2 : ℂ) • 1
  let e : B := x - q₀
  have he_norm : ‖e‖ < 1 / 8 := by
    have he_eq : e = π (y - (a - (1 / 2 : ℂ) • 1)) := by
      dsimp only [e, q₀, x]
      rw [← hπa]
      simp only [map_sub, map_smul, map_one]
    rw [he_eq]
    exact (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _).trans_lt hy_dist
  have hq₀_norm : ‖q₀‖ ≤ 1 / 2 := norm_two_mul_proj_sub_one_le hq
  have hx_sq_norm : ‖x ^ 2 - algebraMap ℝ B (1 / 4)‖ ≤ 9 / 64 := by
    have hq₀_sq : q₀ ^ 2 = algebraMap ℝ B (1 / 4) := by
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
      dsimp only [q₀]
      rw [sq, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm,
        mul_one, one_mul, mul_one, hq.isIdempotentElem.eq]
      have hhalf : (1 / 2 : ℂ) • q + (1 / 2 : ℂ) • q = q := by
        rw [← add_smul]; norm_num
      calc q - (1 / 2 : ℂ) • q - ((1 / 2 : ℂ) • q - ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • (1 : B))
          = q - ((1 / 2 : ℂ) • q + (1 / 2 : ℂ) • q) +
            ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • (1 : B) := by abel
        _ = ((1 / 4 : ℝ) : ℂ) • (1 : B) := by rw [hhalf, sub_self, zero_add]; norm_num
    have hdiff : x ^ 2 - algebraMap ℝ B (1 / 4) = q₀ * e + e * q₀ + e ^ 2 := by
      have hx_eq : x = q₀ + e := (add_sub_cancel q₀ x).symm
      rw [hx_eq, ← hq₀_sq, sq, sq, sq]
      noncomm_ring
    rw [hdiff]
    have h1 : ‖q₀ * e‖ ≤ 1 / 2 * (1 / 8) :=
      (norm_mul_le _ _).trans (mul_le_mul hq₀_norm he_norm.le (norm_nonneg _) (by norm_num))
    have h2 : ‖e * q₀‖ ≤ 1 / 8 * (1 / 2) :=
      (norm_mul_le _ _).trans (mul_le_mul he_norm.le hq₀_norm (norm_nonneg _) (by norm_num))
    have h3 : ‖e ^ 2‖ ≤ (1 / 8) ^ 2 := calc
      ‖e ^ 2‖ ≤ ‖e‖ * ‖e‖ := by rw [sq]; exact norm_mul_le e e
      _ ≤ (1 / 8) ^ 2 := by nlinarith [norm_nonneg e]
    linarith [norm_add_le (q₀ * e + e * q₀) (e ^ 2), norm_add_le (q₀ * e) (e * q₀)]
  have hπr_shift_norm : ‖π r - (x + (1 / 2 : ℂ) • 1)‖ ≤ 9 / 32 := by
    have hind_x : ContinuousOn ind (spectrum ℝ x) :=
      hπy_unit.continuousOn_indicator_spectrum frontier_Ioi.subset
    have hx_shift : x + (1 / 2 : ℂ) • (1 : B) = cfc (fun t : ℝ ↦ t + 1 / 2) x := by
      rw [cfc_add x (fun t : ℝ ↦ t) (fun _ : ℝ ↦ (1 / 2 : ℝ)) continuousOn_id
          continuousOn_const,
        cfc_id' ℝ x hπy_sa, cfc_const (1 / 2 : ℝ) x hπy_sa,
        Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
      norm_num
    rw [hπr_eq, hx_shift, ← cfc_sub ind (fun t : ℝ ↦ t + 1 / 2) x hind_x
      (continuous_id.add continuous_const).continuousOn]
    refine norm_cfc_le (by norm_num) fun t ht ↦ ?_
    have ht_bound : |t ^ 2 - 1 / 4| ≤ 9 / 64 := by
      have hpoly : x ^ 2 - algebraMap ℝ B (1 / 4) = cfc (fun s : ℝ ↦ s ^ 2 - 1 / 4) x := by
        rw [cfc_sub (fun s : ℝ ↦ s ^ 2) (fun _ : ℝ ↦ (1 / 4 : ℝ)) x
            (continuous_id.pow 2).continuousOn continuousOn_const,
          cfc_pow_id (R := ℝ) x 2 hπy_sa, cfc_const (1 / 4 : ℝ) x hπy_sa]
      rw [← Real.norm_eq_abs]
      have hle := norm_apply_le_norm_cfc (fun s : ℝ ↦ s ^ 2 - 1 / 4) x ht
        ((continuous_id.pow 2).sub continuous_const).continuousOn hπy_sa
      rw [← hpoly] at hle
      exact hle.trans hx_sq_norm
    rw [Real.norm_eq_abs]
    exact abs_indicator_Ioi_sub_le_of_sq_sub_quarter ht_bound
  have hdist : ‖π r - q‖ < 1 := by
    have hsplit : π r - q = (π r - (x + (1 / 2 : ℂ) • 1)) + e := by
      dsimp only [e, q₀]; abel
    rw [hsplit]
    calc ‖(π r - (x + (1 / 2 : ℂ) • 1)) + e‖
        ≤ ‖π r - (x + (1 / 2 : ℂ) • 1)‖ + ‖e‖ := norm_add_le _ _
      _ < 9 / 32 + 1 / 8 := add_lt_add_of_le_of_lt hπr_shift_norm he_norm
      _ < 1 := by norm_num
  have hπr : IsStarProjection (π r) := hr.map π
  let v : unitary B := hπr.closeProjUnitary hq hdist
  have hv_mem : v ∈ Subgroup.pathComponentOne (unitary B) :=
    hπr.closeProjUnitary_mem_pathComponent hq hdist
  obtain ⟨u, _, hu_map⟩ := Unitary.exists_mem_pathComponentOne_map_eq_of_surjective hπ hv_mem
  have hu_eq : π (u : A) = (v : B) := congrArg Subtype.val hu_map
  refine ⟨(u : A) * r * star (u : A), hr.unitary_conj u, ?_⟩
  rw [map_mul, map_mul, map_star, hu_eq]
  exact hπr.closeProjUnitary_conj hq hdist

private def cornerStarAlgHom {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] B) {p : A} (hp : IsStarProjection p) :
    hp.corner →⋆ₐ[ℂ] (hp.map π).corner where
  toFun x := ⟨π x.val, by
    rw [(hp.map π).mem_corner_iff, ← map_mul, ← map_mul, hp.mem_corner_iff.mp x.property]⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext (map_mul π _ _)
  map_zero' := Subtype.ext (map_zero π)
  map_add' _ _ := Subtype.ext (map_add π _ _)
  commutes' c := Subtype.ext (by
    simp only [Algebra.algebraMap_eq_smul_one, SetLike.val_smul,
      hp.coe_one_corner, (hp.map π).coe_one_corner, map_smul])
  map_star' _ := Subtype.ext (map_star π _)

private lemma cornerStarAlgHom_surjective {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] B} (hπ : Function.Surjective π) {p : A} (hp : IsStarProjection p) :
    Function.Surjective (cornerStarAlgHom π hp) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := hπ y
  refine ⟨⟨p * x * p, hp.mul_mem_corner x⟩, Subtype.ext ?_⟩
  change π (p * x * p) = y
  rw [map_mul, map_mul, hx]
  exact (hp.map π).mem_corner_iff.mp hy

private lemma exists_orthogonal_projection_lift_succ :
    ∀ (m : ℕ) {A B : Type*} [CStarAlgebra A] [CStarAlgebra B],
      HasRealRankZero A → ∀ {π : A →⋆ₐ[ℂ] B}, Function.Surjective π →
      ∀ (q : Fin (m + 1) → B),
      (∀ i, IsStarProjection (q i)) →
      (∀ i j, i ≠ j → q i * q j = 0) →
      ∑ i, q i = 1 →
      ∃ R : Fin (m + 1) → A,
        (∀ i, IsStarProjection (R i)) ∧
        (∀ i j, i ≠ j → R i * R j = 0) ∧
        ∑ i, R i = 1 ∧
        ∀ i, π (R i) = q i
  | 0, A, B, _, _, _, _, _, q, _, _, hq_sum => by
      refine ⟨fun _ ↦ 1, fun _ ↦ .one A, fun i j hij ↦ ?_, by simp, fun i ↦ ?_⟩
      · rw [Fin.eq_zero i, Fin.eq_zero j] at hij
        exact absurd rfl hij
      · have hq0 : q 0 = 1 := by simpa using hq_sum
        rw [Fin.eq_zero i, hq0, map_one]
  | m + 1, A, B, _, _, hA, π, hπ, q, hq_proj, hq_orth, hq_sum => by
      obtain ⟨R₀, hR₀, hπR₀⟩ := exists_isStarProjection_lift_of_surjective hA hπ (hq_proj 0)
      let p : A := 1 - R₀
      have hp : IsStarProjection p := hR₀.one_sub
      have hA_corner : HasRealRankZero hp.corner := hA.corner hp
      let π' := cornerStarAlgHom π hp
      have hπ' : Function.Surjective π' := cornerStarAlgHom_surjective hπ hp
      have hp_eq : π p = 1 - q 0 := by simp [p, hπR₀]
      have hq_mem (j : Fin (m + 1)) : q j.succ ∈ (hp.map π).corner := by
        rw [(hp.map π).mem_corner_iff, hp_eq, sub_mul, one_mul,
          hq_orth 0 j.succ (Fin.succ_ne_zero j).symm, sub_zero, mul_sub, mul_one,
          hq_orth j.succ 0 (Fin.succ_ne_zero j), sub_zero]
      let q_tail : Fin (m + 1) → (hp.map π).corner := fun j ↦ ⟨q j.succ, hq_mem j⟩
      have hq_tail_proj (j : Fin (m + 1)) : IsStarProjection (q_tail j) :=
        ⟨Subtype.ext (hq_proj j.succ).isIdempotentElem.eq,
         Subtype.ext (hq_proj j.succ).isSelfAdjoint.star_eq⟩
      have hq_tail_orth (i j : Fin (m + 1)) (hij : i ≠ j) : q_tail i * q_tail j = 0 :=
        Subtype.ext (hq_orth i.succ j.succ (Fin.succ_injective _ |>.ne hij))
      have hq_tail_sum : ∑ j, q_tail j = 1 := by
        apply Subtype.ext
        have hsum : ∑ j, (q_tail j : B) = 1 - q 0 := by
          have hsplit := Fin.sum_univ_succ (f := q)
          rw [hq_sum] at hsplit
          exact eq_sub_of_add_eq' hsplit.symm
        calc ((∑ j, q_tail j : (hp.map π).corner) : B)
            = (hp.map π).corner.subtype (∑ j, q_tail j) := rfl
          _ = ∑ j, (q_tail j : B) := map_sum (hp.map π).corner.subtype q_tail Finset.univ
          _ = 1 - q 0 := hsum
          _ = π p := hp_eq.symm
          _ = ((1 : (hp.map π).corner) : B) := (hp.map π).coe_one_corner.symm
      obtain ⟨R_tail, hRt_proj, hRt_orth, hRt_sum, hRt_lift⟩ :=
        exists_orthogonal_projection_lift_succ m hA_corner hπ' q_tail
          hq_tail_proj hq_tail_orth hq_tail_sum
      refine ⟨Fin.cons R₀ (fun j ↦ (R_tail j : A)), ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hR₀ (fun j ↦ ?_) i
        exact ⟨Subtype.ext_iff.mp (hRt_proj j).isIdempotentElem.eq,
          Subtype.ext_iff.mp (hRt_proj j).isSelfAdjoint.star_eq⟩
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j' =>
            have hm := hp.mem_corner_iff.mp (R_tail j').property
            calc R₀ * (R_tail j' : A) = R₀ * (p * (R_tail j' : A) * p) := by
                  conv_lhs => rw [← hm]
              _ = (R₀ * (1 - R₀)) * ((R_tail j' : A) * p) := by simp only [p, mul_assoc]
              _ = 0 := by rw [hR₀.mul_one_sub_self, zero_mul]
        | succ i' =>
          induction j using Fin.cases with
          | zero =>
            have hm := hp.mem_corner_iff.mp (R_tail i').property
            calc (R_tail i' : A) * R₀ = (p * (R_tail i' : A) * p) * R₀ := by
                  conv_lhs => rw [← hm]
              _ = p * (R_tail i' : A) * ((1 - R₀) * R₀) := by simp only [p, mul_assoc]
              _ = 0 := by rw [hR₀.one_sub_mul_self, mul_zero]
          | succ j' =>
            have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
            exact congrArg Subtype.val (hRt_orth i' j' hne)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hsum_val : (∑ j : Fin (m + 1), (R_tail j : A)) = p := by
          have h1 := congrArg hp.corner.subtype hRt_sum
          rw [map_sum] at h1
          simpa [hp.coe_one_corner] using h1
        rw [hsum_val]
        simp [p]
      · intro i
        refine Fin.cases hπR₀ (fun j ↦ ?_) i
        simpa [π', cornerStarAlgHom] using congrArg Subtype.val (hRt_lift j)

/-- **Orthogonal projection partition lifting:** if $A$ and $B$ are unital complex $C^*$-algebras
with $A$ of real rank zero, $\pi \colon A \to B$ is a surjective unital $*$-homomorphism, and
$n \ge 1$, then any finite family $q_0, \dots, q_{n-1} \in B$ of mutually orthogonal
$*$-projections summing to $1$ lifts to mutually orthogonal $*$-projections
$R_0, \dots, R_{n-1} \in A$ summing to $1$. -/
theorem exists_orthogonal_projection_lift_of_surjective {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] (hA : HasRealRankZero A) {π : A →⋆ₐ[ℂ] B} (hπ : Function.Surjective π)
    {n : ℕ} (hn : 1 ≤ n) (q : Fin n → B) (hq_proj : ∀ i, IsStarProjection (q i))
    (hq_orth : ∀ i j, i ≠ j → q i * q j = 0) (hq_sum : ∑ i, q i = 1) :
    ∃ R : Fin n → A,
      (∀ i, IsStarProjection (R i)) ∧
      (∀ i j, i ≠ j → R i * R j = 0) ∧
      ∑ i, R i = 1 ∧
      ∀ i, π (R i) = q i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact exists_orthogonal_projection_lift_succ m hA hπ q hq_proj hq_orth hq_sum

end ProjectionLifting

end CStarAlgebra

namespace ContinuousLinearMap

/-- **Calkin orthogonal projection lifting:** for any complex Hilbert space $H$ and $n \ge 1$,
any finite family of mutually orthogonal $*$-projections in the Calkin algebra $\mathcal{Q}(H)$
summing to $1$ lifts along `calkinStarAlgHom H` to mutually orthogonal $*$-projections in
$\mathcal{B}(H)$ summing to $1$. -/
theorem exists_orthogonal_projection_lift_calkin (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (hn : 1 ≤ n)
    (q : Fin n → CalkinAlgebra ℂ H) (hq_proj : ∀ i, IsStarProjection (q i))
    (hq_orth : ∀ i j, i ≠ j → q i * q j = 0) (hq_sum : ∑ i, q i = 1) :
    ∃ R : Fin n → (H →L[ℂ] H),
      (∀ i, IsStarProjection (R i)) ∧
      (∀ i j, i ≠ j → R i * R j = 0) ∧
      ∑ i, R i = 1 ∧
      ∀ i, calkinStarAlgHom H (R i) = q i := by
  have hsurj : Function.Surjective (calkinStarAlgHom H) := fun y ↦ by
    obtain ⟨T, rfl⟩ := calkinMk_surjective y
    exact ⟨T, calkinStarAlgHom_apply T⟩
  exact CStarAlgebra.exists_orthogonal_projection_lift_of_surjective
    (CStarAlgebra.hasRealRankZero_continuousLinearMap H) hsurj hn q hq_proj hq_orth hq_sum

end ContinuousLinearMap

/-! ### Section 3: Path-Connectedness of $\mathcal{U}(\mathcal{B}(H))$ -/

namespace Unitary

section UnitaryConnected

private lemma expUnitary_pi_smul_proj {A : Type*} [CStarAlgebra A] {P : A}
    (hP : IsStarProjection P) :
    (selfAdjoint.expUnitary (Real.pi • (⟨P, hP.isSelfAdjoint⟩ : selfAdjoint A)) : A) =
      (1 - P) - P := by
  have hpiP_sa : IsSelfAdjoint (Real.pi • P) := by
    rw [IsSelfAdjoint, star_smul, star_trivial, hP.isSelfAdjoint.star_eq]
  have _ : IsStarNormal (Real.pi • P) := hpiP_sa.isStarNormal
  have _ : IsStarNormal P := hP.isStarNormal
  rw [selfAdjoint.expUnitary_coe, ← CFC.complex_exp_eq_normedSpace_exp,
    show ((Real.pi • (⟨P, hP.isSelfAdjoint⟩ : selfAdjoint A) : selfAdjoint A) : A) =
      Real.pi • P from rfl,
    ← cfc_comp_smul Complex.I (fun z : ℂ ↦ Complex.exp z) (Real.pi • P) (by fun_prop),
    ← cfc_comp_smul Real.pi (fun t : ℂ ↦ Complex.exp (Complex.I • t)) P (by fun_prop)]
  have hrhs : (1 - P) - P = cfc (fun z : ℂ ↦ 1 - 2 * z) P := by
    rw [cfc_sub (fun _ : ℂ ↦ (1 : ℂ)) (fun z : ℂ ↦ 2 * z) P continuousOn_const
        (continuous_const.mul continuous_id).continuousOn,
      cfc_const_one ℂ P hP.isStarNormal,
      cfc_mul (fun _ : ℂ ↦ (2 : ℂ)) (fun z : ℂ ↦ z) P continuousOn_const continuousOn_id,
      cfc_const (2 : ℂ) P hP.isStarNormal, cfc_id' ℂ P hP.isStarNormal,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, two_smul]
    abel
  rw [hrhs]
  refine cfc_congr fun z hz ↦ ?_
  have hz01 : z = 0 ∨ z = 1 := by
    have hsub : z ^ 2 - z ∈ spectrum ℂ (P ^ 2 - P) := by
      have hpoly : P ^ 2 - P = cfc (fun w : ℂ ↦ w ^ 2 - w) P := by
        rw [cfc_sub (fun w : ℂ ↦ w ^ 2) (fun w : ℂ ↦ w) P
            (continuous_id.pow 2).continuousOn continuousOn_id,
          cfc_pow_id (R := ℂ) P 2 hP.isStarNormal, cfc_id' ℂ P hP.isStarNormal]
      rw [hpoly, cfc_map_spectrum (fun w : ℂ ↦ w ^ 2 - w) P hP.isStarNormal]
      exact ⟨z, hz, rfl⟩
    have hzero : P ^ 2 - P = 0 := by rw [sq, hP.isIdempotentElem.eq, sub_self]
    rw [hzero] at hsub
    have h0 : z ^ 2 - z = 0 := by
      by_cases hnt : Nontrivial A
      · simpa using hsub
      · exfalso
        have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
        simp at hz
    have hfac : z * (z - 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with hz0 | hz1
    · exact Or.inl hz0
    · exact Or.inr (sub_eq_zero.mp hz1)
  rcases hz01 with rfl | rfl
  · simp
  · rw [smul_eq_mul, mul_comm Complex.I, Complex.real_smul, mul_one, Complex.exp_pi_mul_I]
    norm_num

/-- Every unitary operator $u \in \mathcal{U}(\mathcal{B}(H))$ on a complex Hilbert space belongs
to the identity path component $\mathcal{U}_0(\mathcal{B}(H))$. -/
theorem unitary_mem_pathComponentOne_continuousLinearMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (u : unitary (H →L[ℂ] H)) :
    u ∈ Subgroup.pathComponentOne (unitary (H →L[ℂ] H)) := by
  let U : H →L[ℂ] H := (u : H →L[ℂ] H)
  have hU_mem : U ∈ unitary (H →L[ℂ] H) := u.property
  have hU_star_mul : star U * U = 1 := Unitary.star_mul_self_of_mem hU_mem
  have hU_mul_star : U * star U = 1 := Unitary.mul_star_self_of_mem hU_mem
  have hU_comm_star : Commute U (star U) := hU_mul_star.trans hU_star_mul.symm
  let A : H →L[ℂ] H := (2⁻¹ : ℂ) • (U + star U)
  have hA_sa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    simp [A]
  have hUA : Commute U A := ((Commute.refl U).add_right hU_comm_star).smul_right (2⁻¹ : ℂ)
  have hUsA : Commute (star U) A :=
    ((hU_comm_star.symm).add_right (Commute.refl (star U))).smul_right (2⁻¹ : ℂ)
  let f : ℝ → ℝ := fun t ↦ max 0 (t + 1 / 2)
  let g : ℝ → ℝ := fun t ↦ max 0 (-(t + 1 / 2))
  have hf_cont : Continuous f := continuous_const.max (continuous_id.add continuous_const)
  have hg_cont : Continuous g := continuous_const.max (continuous_id.add continuous_const).neg
  let F : H →L[ℂ] H := cfc f A
  let G : H →L[ℂ] H := cfc g A
  let P : H →L[ℂ] H := F.ker.starProjection
  have hG_sa : IsSelfAdjoint G := cfc_predicate g A
  have hP_proj : IsStarProjection P := isStarProjection_starProjection
  have hUF : Commute U F := (Commute.cfc_real hUA.symm f).symm
  have hUsF : Commute (star U) F := (Commute.cfc_real hUsA.symm f).symm
  have hPU : Commute P U := commute_ker_starProjection_of_commute hUF hUsF
  have hPUs : Commute P (star U) := by
    rw [commute_iff_eq]
    simpa [hP_proj.isSelfAdjoint.star_eq] using (congrArg star hPU.eq).symm
  have hPF : P * F = 0 := mul_ker_starProjection_of_isSelfAdjoint (cfc_predicate f A)
  have hFG : F * G = 0 := by
    refine cfc_mul_eq_zero_of_mul_eq_zero hA_sa hf_cont.continuousOn hg_cont.continuousOn
      fun t _ ↦ ?_
    rcases le_total (t + 1 / 2) 0 with ht | ht
    · rw [show f t = 0 from max_eq_left ht, zero_mul]
    · rw [show g t = 0 from max_eq_left (neg_nonpos.mpr ht), mul_zero]
  have h1PG : (1 - P) * G = 0 := one_sub_ker_starProjection_mul_of_mul_eq_zero hFG
  have hP_sq : P * P = P := hP_proj.isIdempotentElem.eq
  have h1P_sq : (1 - P) * (1 - P) = 1 - P := hP_proj.one_sub.isIdempotentElem.eq
  let U₁_val : H →L[ℂ] H := U * (1 - P) + 1 * P
  let U₂_val : H →L[ℂ] H := 1 * (1 - P) + (-U) * P
  let S_P : unitary (H →L[ℂ] H) := selfAdjoint.expUnitary (Real.pi • ⟨P, hP_proj.isSelfAdjoint⟩)
  have hS_P_val : (S_P : H →L[ℂ] H) = 1 * (1 - P) + (-1) * P := by
    rw [expUnitary_pi_smul_proj hP_proj, one_mul, neg_one_mul, sub_eq_add_neg]
  have hU₁_mem : U₁_val ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff]
    have hs := star_block_diag hP_proj.isSelfAdjoint hPU (Commute.one_right P)
    refine ⟨?_, ?_⟩
    · dsimp only [U₁_val]
      rw [hs, star_one, block_diag_mul hP_proj.isIdempotentElem hPU (Commute.one_right P),
        hU_star_mul]
      simp only [mul_one, one_mul, sub_add_cancel]
    · dsimp only [U₁_val]
      rw [hs, star_one, block_diag_mul hP_proj.isIdempotentElem hPUs (Commute.one_right P),
        hU_mul_star]
      simp only [mul_one, one_mul, sub_add_cancel]
  have hU₂_mem : U₂_val ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff]
    have hPU_neg : Commute P (-U) := hPU.neg_right
    have hPUs_neg : Commute P (star (-U)) := by rw [star_neg]; exact hPUs.neg_right
    have hs := star_block_diag hP_proj.isSelfAdjoint (Commute.one_right P) hPU_neg
    refine ⟨?_, ?_⟩
    · dsimp only [U₂_val]
      rw [hs, star_one, block_diag_mul hP_proj.isIdempotentElem (Commute.one_right P) hPU_neg,
        one_mul, star_neg, neg_mul_neg, hU_star_mul]
      simp only [one_mul, sub_add_cancel]
    · dsimp only [U₂_val]
      rw [hs, star_one, block_diag_mul hP_proj.isIdempotentElem (Commute.one_right P) hPUs_neg,
        one_mul, star_neg, neg_mul_neg, hU_mul_star]
      simp only [one_mul, sub_add_cancel]
  let U₁ : unitary (H →L[ℂ] H) := ⟨U₁_val, hU₁_mem⟩
  let U₂ : unitary (H →L[ℂ] H) := ⟨U₂_val, hU₂_mem⟩
  have hprod : U₁ * S_P * U₂ = u := by
    apply Subtype.ext
    change U₁_val * (S_P : H →L[ℂ] H) * U₂_val = U
    rw [hS_P_val]
    have hmid : U₁_val * (1 * (1 - P) + (-1) * P) = U * (1 - P) + (-1) * P := by
      dsimp only [U₁_val]
      rw [block_diag_mul hP_proj.isIdempotentElem (Commute.one_right P)
        (Commute.one_right P).neg_right, mul_one, one_mul]
    rw [hmid]
    dsimp only [U₂_val]
    rw [block_diag_mul hP_proj.isIdempotentElem (Commute.one_right P) hPU.neg_right,
      mul_one, neg_one_mul, neg_neg, ← mul_add, sub_add_cancel, mul_one]
  have hA_upper : A - F ≤ -(algebraMap ℝ (H →L[ℂ] H) (1 / 2)) := by
    have hsub_cont : ContinuousOn (fun t : ℝ ↦ t - f t) (spectrum ℝ A) :=
      (continuous_id.sub hf_cont).continuousOn
    have hcfc : A - F = cfc (fun t : ℝ ↦ t - f t) A := by
      rw [cfc_sub (fun t : ℝ ↦ t) f A continuousOn_id hf_cont.continuousOn, cfc_id' ℝ A hA_sa]
    rw [hcfc, ← map_neg, cfc_le_algebraMap_iff _ _ _ hsub_cont hA_sa]
    intro t _
    rcases le_total (t + 1 / 2) 0 with ht | ht
    · simp only [f, max_eq_left ht, sub_zero]; linarith
    · simp only [f, max_eq_right ht]; linarith
  have hA_lower : -(algebraMap ℝ (H →L[ℂ] H) (1 / 2)) ≤ A + G := by
    have hadd_cont : ContinuousOn (fun t : ℝ ↦ t + g t) (spectrum ℝ A) :=
      (continuous_id.add hg_cont).continuousOn
    have hcfc : A + G = cfc (fun t : ℝ ↦ t + g t) A := by
      rw [cfc_add A (fun t : ℝ ↦ t) g continuousOn_id hg_cont.continuousOn, cfc_id' ℝ A hA_sa]
    rw [← map_neg, hcfc, algebraMap_le_cfc_iff _ _ _ hadd_cont hA_sa]
    intro t _
    rcases le_total (t + 1 / 2) 0 with ht | ht
    · simp only [g, max_eq_right (neg_nonneg.mpr ht)]; linarith
    · simp only [g, max_eq_left (neg_nonpos.mpr ht), add_zero]; linarith
  have hU₁_norm : ‖U₁_val - 1‖ < 2 := by
    have hU₁_sub : U₁_val - 1 = (U - 1) * (1 - P) := by
      dsimp only [U₁_val]
      rw [one_mul, sub_mul, one_mul]
      abel
    have hcomp_ge : -(algebraMap ℝ (H →L[ℂ] H) (1 / 2)) * (1 - P) ≤ (1 - P) * A * (1 - P) := by
      have h1 := conjugate_le_conjugate_of_isSelfAdjoint hP_proj.one_sub.isSelfAdjoint hA_lower
      have hL : (1 - P) * (-(algebraMap ℝ (H →L[ℂ] H) (1 / 2))) * (1 - P) =
          -(algebraMap ℝ (H →L[ℂ] H) (1 / 2)) * (1 - P) := calc
        (1 - P) * (-(algebraMap ℝ (H →L[ℂ] H) (1 / 2))) * (1 - P)
            = -(algebraMap ℝ (H →L[ℂ] H) (1 / 2) * (1 - P) * (1 - P)) := by
              rw [mul_neg, neg_mul, ← Algebra.commutes]
        _ = -(algebraMap ℝ (H →L[ℂ] H) (1 / 2)) * (1 - P) := by
              rw [mul_assoc, h1P_sq, neg_mul]
      have hR : (1 - P) * (A + G) * (1 - P) = (1 - P) * A * (1 - P) := by
        rw [mul_add, add_mul, h1PG, zero_mul, add_zero]
      rwa [hL, hR] at h1
    have hsq_le : star (U₁_val - 1) * (U₁_val - 1) ≤ algebraMap ℝ (H →L[ℂ] H) 3 := by
      have h2A : U + star U = (2 : ℝ) • A := by
        dsimp only [A]
        rw [← Complex.coe_smul, smul_smul]
        norm_num
      have hid : star (U₁_val - 1) * (U₁_val - 1) =
          (2 : ℝ) • ((1 - P) - (1 - P) * A * (1 - P)) := by
        rw [hU₁_sub, star_mul, hP_proj.one_sub.isSelfAdjoint.star_eq, star_sub, star_one]
        have hexp : (1 - P) * (star U - 1) * ((U - 1) * (1 - P)) =
            (1 - P) * (star U * U + 1 - (U + star U)) * (1 - P) := by noncomm_ring
        rw [hexp, hU_star_mul, h2A]
        have hmid : (1 : H →L[ℂ] H) + 1 - (2 : ℝ) • A = (2 : ℝ) • (1 - A) := by
          rw [smul_sub, two_smul ℝ (1 : H →L[ℂ] H)]
        rw [hmid, mul_smul_comm, smul_mul_assoc]
        congr 1
        noncomm_ring [hP_sq]
      rw [hid]
      have hbound1 : (2 : ℝ) • ((1 - P) - (1 - P) * A * (1 - P)) ≤ (3 : ℝ) • (1 - P) := by
        have hdiff : (3 : ℝ) • (1 - P) - (2 : ℝ) • ((1 - P) - (1 - P) * A * (1 - P)) =
            (2 : ℝ) • ((1 - P) * A * (1 - P) -
              (-(algebraMap ℝ (H →L[ℂ] H) (1 / 2)) * (1 - P))) := by
          rw [Algebra.algebraMap_eq_smul_one, neg_mul, smul_mul_assoc, one_mul]
          module
        rw [← sub_nonneg, hdiff]
        exact smul_nonneg (by norm_num) (sub_nonneg.mpr hcomp_ge)
      have h1P_le : (3 : ℝ) • (1 - P) ≤ algebraMap ℝ (H →L[ℂ] H) 3 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact smul_le_smul_of_nonneg_left hP_proj.one_sub.le_one (by norm_num)
      exact hbound1.trans h1P_le
    have hnorm_sq : ‖U₁_val - 1‖ ^ 2 ≤ 3 := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num)
        (star_mul_self_nonneg _)).mpr hsq_le
    nlinarith [norm_nonneg (U₁_val - 1)]
  have hU₂_norm : ‖U₂_val - 1‖ < 2 := by
    have hU₂_sub : U₂_val - 1 = -(U + 1) * P := by
      dsimp only [U₂_val]
      noncomm_ring
    have hcomp_le : P * A * P ≤ -(algebraMap ℝ (H →L[ℂ] H) (1 / 2)) * P := by
      have h1 := conjugate_le_conjugate_of_isSelfAdjoint hP_proj.isSelfAdjoint hA_upper
      have hL : P * (A - F) * P = P * A * P := by
        rw [mul_sub, sub_mul, hPF, zero_mul, sub_zero]
      have hR : P * (-(algebraMap ℝ (H →L[ℂ] H) (1 / 2))) * P =
          -(algebraMap ℝ (H →L[ℂ] H) (1 / 2)) * P := calc
        P * (-(algebraMap ℝ (H →L[ℂ] H) (1 / 2))) * P
            = -(algebraMap ℝ (H →L[ℂ] H) (1 / 2) * P * P) := by
              rw [mul_neg, neg_mul, ← Algebra.commutes]
        _ = -(algebraMap ℝ (H →L[ℂ] H) (1 / 2)) * P := by
              rw [mul_assoc, hP_sq, neg_mul]
      rwa [hL, hR] at h1
    have hsq_le : star (U₂_val - 1) * (U₂_val - 1) ≤ algebraMap ℝ (H →L[ℂ] H) 1 := by
      have h2A : U + star U = (2 : ℝ) • A := by
        dsimp only [A]
        rw [← Complex.coe_smul, smul_smul]
        norm_num
      have hid : star (U₂_val - 1) * (U₂_val - 1) = (2 : ℝ) • (P + P * A * P) := by
        rw [hU₂_sub, star_mul, star_neg, hP_proj.isSelfAdjoint.star_eq, star_add, star_one]
        have hexp : P * -(star U + 1) * (-(U + 1) * P) =
            P * (star U * U + 1 + (U + star U)) * P := by noncomm_ring
        rw [hexp, hU_star_mul, h2A]
        have hmid : (1 : H →L[ℂ] H) + 1 + (2 : ℝ) • A = (2 : ℝ) • (1 + A) := by
          rw [smul_add, two_smul ℝ (1 : H →L[ℂ] H)]
        rw [hmid, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, hP_sq]
      rw [hid]
      have hbound2 : (2 : ℝ) • (P + P * A * P) ≤ P := by
        have hdiff : P - (2 : ℝ) • (P + P * A * P) =
            (2 : ℝ) • (-(algebraMap ℝ (H →L[ℂ] H) (1 / 2)) * P - P * A * P) := by
          rw [Algebra.algebraMap_eq_smul_one, neg_mul, smul_mul_assoc, one_mul]
          module
        rw [← sub_nonneg, hdiff]
        exact smul_nonneg (by norm_num) (sub_nonneg.mpr hcomp_le)
      exact hbound2.trans (by simpa using hP_proj.le_one)
    have hnorm_sq : ‖U₂_val - 1‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num)
        (star_mul_self_nonneg _)).mpr hsq_le
    nlinarith [norm_nonneg (U₂_val - 1)]
  have h1 : U₁ ∈ Subgroup.pathComponentOne (unitary (H →L[ℂ] H)) := by
    rw [← expUnitary_argSelfAdjoint (u := U₁) hU₁_norm]
    exact selfAdjoint.joined_one_expUnitary _
  have h2 : S_P ∈ Subgroup.pathComponentOne (unitary (H →L[ℂ] H)) :=
    selfAdjoint.joined_one_expUnitary _
  have h3 : U₂ ∈ Subgroup.pathComponentOne (unitary (H →L[ℂ] H)) := by
    rw [← expUnitary_argSelfAdjoint (u := U₂) hU₂_norm]
    exact selfAdjoint.joined_one_expUnitary _
  rw [← hprod]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) h3

/-- The unitary group $\mathcal{U}(\mathcal{B}(H))$ of any complex Hilbert space $H$ is
path-connected. -/
theorem pathConnectedSpace_continuousLinearMap (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    PathConnectedSpace (unitary (H →L[ℂ] H)) where
  nonempty := ⟨1⟩
  joined u v := by
    have hu : Joined (1 : unitary (H →L[ℂ] H)) u :=
      unitary_mem_pathComponentOne_continuousLinearMap u
    have hv : Joined (1 : unitary (H →L[ℂ] H)) v :=
      unitary_mem_pathComponentOne_continuousLinearMap v
    exact hu.symm.trans hv

/-- Scoped `PathConnectedSpace` instance for $\mathcal{U}(\mathcal{B}(H))$ on a complex Hilbert
space $H$. -/
scoped instance instPathConnectedSpaceUnitaryContinuousLinearMap (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    PathConnectedSpace (unitary (H →L[ℂ] H)) :=
  pathConnectedSpace_continuousLinearMap H

end UnitaryConnected

end Unitary

/-! ### Section 4: Separable Hilbert Space Partial Isometry Equivalence -/

namespace ContinuousLinearMap

section SeparablePartialIsometry

private lemma exists_hilbertBasis_nat_of_separable_not_finiteDimensional (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
    (hE : ¬ FiniteDimensional ℂ E) :
    ∃ _ : HilbertBasis ℕ ℂ E, True := by
  obtain ⟨w, bw, -⟩ := exists_hilbertBasis ℂ E
  have hw_cnt : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint
      (s := fun i : w ↦ Metric.ball (bw i) (1 / 2)) ?_
      (fun _ ↦ Metric.isOpen_ball)
      (fun i ↦ ⟨bw i, Metric.mem_ball_self (by norm_num)⟩)
    intro i j hij
    rw [Function.onFun, Set.disjoint_iff]
    rintro z ⟨hzi, hzj⟩
    have hdist : dist (bw i) (bw j) < 1 := by
      calc dist (bw i) (bw j) ≤ dist (bw i) z + dist z (bw j) := dist_triangle _ _ _
        _ = dist z (bw i) + dist z (bw j) := by rw [dist_comm (bw i) z]
        _ < 1 / 2 + 1 / 2 := add_lt_add hzi hzj
        _ = 1 := by norm_num
    have hsq : dist (bw i) (bw j) ^ 2 = 2 := by
      rw [dist_eq_norm, @norm_sub_sq ℂ, bw.orthonormal.1 i, bw.orthonormal.1 j,
        bw.orthonormal.2 hij, RCLike.zero_re]
      norm_num
    nlinarith [dist_nonneg (x := bw i) (y := bw j)]
  have hw_inf : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let _ : Fintype w := Fintype.ofFinite w
    exact hE (Module.Finite.of_basis bw.toOrthonormalBasis.toBasis)
  obtain ⟨e⟩ := (nonempty_equiv_of_countable (α := w) (β := ℕ) : Nonempty (w ≃ ℕ))
  refine ⟨HilbertBasis.mk (bw.orthonormal.comp e.symm e.symm.injective) ?_, trivial⟩
  rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
  exact bw.dense_span.ge

private lemma isCompactOperator_of_finiteDimensional_range {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (R : H →L[ℂ] H)
    (hfin : FiniteDimensional ℂ (LinearMap.range (R : H →ₗ[ℂ] H))) :
    IsCompactOperator R :=
  LinearMap.HasFiniteRange.isCompactOperator ((Submodule.fg_iff_finiteDimensional _).mpr hfin)

private lemma isClosed_range_of_isStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsStarProjection R) :
    IsClosed (LinearMap.range (R : H →ₗ[ℂ] H) : Set H) := by
  have hset : (LinearMap.range (R : H →ₗ[ℂ] H) : Set H) = {x : H | R x = x} := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
    rintro ⟨y, rfl⟩
    change (R * R) y = R y
    rw [hR.isIdempotentElem.eq]
  rw [hset]
  exact isClosed_eq R.continuous continuous_id

private lemma exists_hilbertBasis_nat_range {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] {R : H →L[ℂ] H}
    (hR : IsStarProjection R) (hnc : ¬ IsCompactOperator R) :
    ∃ _ : HilbertBasis ℕ ℂ (LinearMap.range (R : H →ₗ[ℂ] H)), True := by
  let U := LinearMap.range (R : H →ₗ[ℂ] H)
  have hU_closed : IsClosed (U : Set H) := isClosed_range_of_isStarProjection hR
  have _ : CompleteSpace U := hU_closed.completeSpace_coe
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have _ : SeparableSpace U := inferInstance
  have hU_inf : ¬ FiniteDimensional ℂ U :=
    fun hfin ↦ hnc (isCompactOperator_of_finiteDimensional_range R hfin)
  exact exists_hilbertBasis_nat_of_separable_not_finiteDimensional U hU_inf

/-- **Partial-isometry equivalence of non-compact projections:** on a separable complex Hilbert
space $H$, any two non-compact $*$-projections $R_1, R_2 \in \mathcal{B}(H)$ are Murray--von
Neumann equivalent: there exists a partial isometry $V \in \mathcal{B}(H)$ with $V^* V = R_1$ and
$V V^* = R_2$. -/
theorem exists_isPartialIsometry_of_not_isCompactOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] {R₁ R₂ : H →L[ℂ] H}
    (hR₁ : IsStarProjection R₁) (hR₂ : IsStarProjection R₂)
    (hnc₁ : ¬ IsCompactOperator R₁) (hnc₂ : ¬ IsCompactOperator R₂) :
    ∃ V : H →L[ℂ] H, star V * V = R₁ ∧ V * star V = R₂ := by
  let U₁ := LinearMap.range (R₁ : H →ₗ[ℂ] H)
  let U₂ := LinearMap.range (R₂ : H →ₗ[ℂ] H)
  obtain ⟨_, hU₁⟩ := isStarProjection_iff_eq_starProjection_range.mp hR₁
  obtain ⟨_, hU₂⟩ := isStarProjection_iff_eq_starProjection_range.mp hR₂
  have hU₁_closed : IsClosed (U₁ : Set H) := isClosed_range_of_isStarProjection hR₁
  have hU₂_closed : IsClosed (U₂ : Set H) := isClosed_range_of_isStarProjection hR₂
  have _ : CompleteSpace U₁ := hU₁_closed.completeSpace_coe
  have _ : CompleteSpace U₂ := hU₂_closed.completeSpace_coe
  obtain ⟨b₁, _⟩ := exists_hilbertBasis_nat_range hR₁ hnc₁
  obtain ⟨b₂, _⟩ := exists_hilbertBasis_nat_range hR₂ hnc₂
  let e : U₁ ≃ₗᵢ[ℂ] U₂ := b₁.repr.trans b₂.repr.symm
  let V : H →L[ℂ] H :=
    U₂.subtypeL ∘L e.toContinuousLinearEquiv.toContinuousLinearMap ∘L U₁.orthogonalProjectionOnto
  have hV_star (x : H) : star V x = (e.symm (U₂.orthogonalProjectionOnto x) : H) := by
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [star_eq_adjoint, adjoint_inner_left]
    change ⟪x, (e (U₁.orthogonalProjectionOnto y) : H)⟫_ℂ =
      ⟪(e.symm (U₂.orthogonalProjectionOnto x) : H), y⟫_ℂ
    calc ⟪x, (e (U₁.orthogonalProjectionOnto y) : H)⟫_ℂ
        = starRingEnd ℂ ⟪(e (U₁.orthogonalProjectionOnto y) : H), x⟫_ℂ :=
            (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪e (U₁.orthogonalProjectionOnto y), U₂.orthogonalProjectionOnto x⟫_ℂ := by
            rw [U₂.inner_orthogonalProjectionOnto_eq_of_mem_left]
      _ = ⟪U₂.orthogonalProjectionOnto x, e (U₁.orthogonalProjectionOnto y)⟫_ℂ :=
            inner_conj_symm _ _
      _ = ⟪e (e.symm (U₂.orthogonalProjectionOnto x)), e (U₁.orthogonalProjectionOnto y)⟫_ℂ := by
            rw [e.apply_symm_apply]
      _ = ⟪e.symm (U₂.orthogonalProjectionOnto x), U₁.orthogonalProjectionOnto y⟫_ℂ :=
            e.inner_map_map _ _
      _ = ⟪(e.symm (U₂.orthogonalProjectionOnto x) : H), y⟫_ℂ :=
            U₁.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  refine ⟨V, ?_, ?_⟩
  · refine ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [mul_def, comp_apply, star_eq_adjoint, adjoint_inner_right, hU₁]
    change ⟪(e (U₁.orthogonalProjectionOnto y) : H), (e (U₁.orthogonalProjectionOnto x) : H)⟫_ℂ =
      ⟪y, U₁.starProjection x⟫_ℂ
    calc ⟪(e (U₁.orthogonalProjectionOnto y) : H), (e (U₁.orthogonalProjectionOnto x) : H)⟫_ℂ
        = ⟪e (U₁.orthogonalProjectionOnto y), e (U₁.orthogonalProjectionOnto x)⟫_ℂ := rfl
      _ = ⟪U₁.orthogonalProjectionOnto y, U₁.orthogonalProjectionOnto x⟫_ℂ :=
            e.inner_map_map _ _
      _ = ⟪(U₁.orthogonalProjectionOnto y : H), (U₁.orthogonalProjectionOnto x : H)⟫_ℂ := rfl
      _ = ⟪U₁.starProjection y, U₁.starProjection x⟫_ℂ := by
            simp only [Submodule.coe_orthogonalProjectionOnto_apply]
      _ = ⟪y, U₁.starProjection (U₁.starProjection x)⟫_ℂ :=
            Submodule.inner_starProjection_left_eq_right U₁ y _
      _ = ⟪y, U₁.starProjection x⟫_ℂ := by
            rw [Submodule.starProjection_eq_self_iff.mpr (U₁.starProjection_apply_mem x)]
  · ext x
    rw [mul_def, comp_apply, hV_star, hU₂]
    change (e (U₁.orthogonalProjectionOnto (e.symm (U₂.orthogonalProjectionOnto x) : H)) : H) =
      U₂.starProjection x
    rw [U₁.orthogonalProjectionOnto_mem_subspace_eq_self, e.apply_symm_apply,
      Submodule.coe_orthogonalProjectionOnto_apply]

private noncomputable def modSeq (n : ℕ) (i : Fin n) : ℓ^∞(ℕ, ℂ) :=
  ⟨fun k ↦ if k % n = i.val then 1 else 0, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    change ‖if k % n = i.val then (1 : ℂ) else 0‖ ≤ 1
    by_cases h : k % n = i.val <;> simp [h]⟩⟩

private lemma modSeq_apply (n : ℕ) (i : Fin n) (k : ℕ) :
    modSeq n i k = if k % n = i.val then 1 else 0 := rfl

private lemma isStarProjection_diagonalCLM_modSeq (n : ℕ) (i : Fin n) :
    IsStarProjection (lp.diagonalCLM (p := 2) (modSeq n i)) where
  isIdempotentElem := by
    ext x k
    change (lp.diagonalCLM (p := 2) (modSeq n i)
      (lp.diagonalCLM (p := 2) (modSeq n i) x)) k =
      lp.diagonalCLM (p := 2) (modSeq n i) x k
    simp only [lp.diagonalCLM_apply, modSeq_apply]
    split_ifs <;> simp
  isSelfAdjoint := by
    rw [isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪lp.diagonalCLM (p := 2) (modSeq n i) x, y⟫_ℂ =
      ⟪x, lp.diagonalCLM (p := 2) (modSeq n i) y⟫_ℂ
    simp only [lp.inner_eq_tsum, lp.diagonalCLM_apply, modSeq_apply]
    refine tsum_congr fun k ↦ ?_
    split_ifs <;> simp

private lemma not_isCompactOperator_diagonalCLM_modSeq {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ¬ IsCompactOperator (lp.diagonalCLM (p := 2) (modSeq n i)) := by
  intro hK
  let v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun m ↦ lp.single 2 (m * n + i.val) 1
  have hv_ortho : Orthonormal ℂ v := by
    refine ⟨fun m ↦ ?_, fun {m₁ m₂} hm ↦ ?_⟩
    · dsimp only [v]
      rw [lp.norm_single (by norm_num), norm_one]
    · dsimp only [v]
      have hne : m₁ * n + i.val ≠ m₂ * n + i.val := by
        intro heq
        apply hm
        have h1 : (n * m₁ + i.val) / n = (n * m₂ + i.val) / n := by
          simpa [mul_comm] using congrArg (· / n) heq
        simp only [Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero] at h1
        exact h1
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hne, inner_zero_right]
  have hTv : ∀ m : ℕ, lp.diagonalCLM (p := 2) (modSeq n i) (v m) = (1 : ℂ) • v m := fun m ↦ by
    dsimp only [v]
    rw [lp.diagonalCLM_single, modSeq_apply,
      show (m * n + i.val) % n = i.val from by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]]
    simp
  have hfin := hK.finite_setOf_le_norm_of_orthonormal hv_ortho hTv (δ := 1) zero_lt_one
  have huniv : {m : ℕ | (1 : ℝ) ≤ ‖(1 : ℂ)‖} = Set.univ := by ext; simp
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- On an infinite-dimensional separable complex Hilbert space $H$, for every $n \ge 1$ there exist
$n$ mutually orthogonal non-compact $*$-projections summing to $1$. -/
theorem exists_orthogonal_noncompact_projections (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) {n : ℕ} (hn : 1 ≤ n) :
    ∃ R : Fin n → (H →L[ℂ] H),
      (∀ i, IsStarProjection (R i)) ∧
      (∀ i, ¬ IsCompactOperator (R i)) ∧
      (∀ i j, i ≠ j → R i * R j = 0) ∧
      ∑ i, R i = 1 := by
  obtain ⟨b, _⟩ := exists_hilbertBasis_nat_of_separable_not_finiteDimensional H hH
  let Φ := b.repr.symm.conjStarAlgEquiv
  let P : Fin n → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    fun i ↦ lp.diagonalCLM (p := 2) (modSeq n i)
  refine ⟨fun i ↦ Φ (P i), fun i ↦ (isStarProjection_diagonalCLM_modSeq n i).map Φ,
    fun i hK ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · have hback : P i = (b.repr : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∘L Φ (P i) ∘L
        (b.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H) := by
      ext x
      simp [Φ]
    have hK_P : IsCompactOperator (P i) := by
      rw [hback]
      exact (hK.clm_comp _).comp_clm _
    exact not_isCompactOperator_diagonalCLM_modSeq hn i hK_P
  · rw [← map_mul]
    have hmul : P i * P j = 0 := by
      ext x k
      rw [mul_def, comp_apply, lp.diagonalCLM_apply, lp.diagonalCLM_apply, modSeq_apply,
        modSeq_apply, zero_apply, FunLike.coe_zero, Pi.zero_apply]
      have hne : i.val ≠ j.val := Fin.val_injective.ne hij
      by_cases hi : k % n = i.val
      · simp [hi, hne]
      · simp [hi]
    rw [hmul, map_zero]
  · rw [← map_sum]
    have hsum : ∑ i : Fin n, P i = 1 := by
      ext x k
      simp only [sum_apply, P, lp.diagonalCLM_apply, modSeq_apply, one_apply_eq_self]
      have hklt : k % n < n := Nat.mod_lt k hn
      rw [Finset.sum_eq_single ⟨k % n, hklt⟩
        (fun j _ hj ↦ by
          have hjne : k % n ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
          simp [hjne])
        (by simp)]
      simp
    rw [hsum, map_one]

end SeparablePartialIsometry

end ContinuousLinearMap

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

open scoped Unitary

namespace CStarAlgebra

private noncomputable def projReflectionUnitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H}
    (hP : IsStarProjection P) : unitary (H →L[ℂ] H) :=
  selfAdjoint.expUnitary (Real.pi • (⟨P, hP.isSelfAdjoint⟩ : selfAdjoint (H →L[ℂ] H)))

private lemma coe_projReflectionUnitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    (projReflectionUnitary hP : H →L[ℂ] H) = (1 - P) - P :=
  Unitary.expUnitary_pi_smul_proj hP

private lemma joined_one_projReflectionUnitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    Joined (1 : unitary (H →L[ℂ] H)) (projReflectionUnitary hP) :=
  selfAdjoint.joined_one_expUnitary _

/-- Concrete `[Nontrivial]` witness on $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`):
1. $\mathcal{B}(\mathbb{C}^2)$ has real rank zero (`hasRealRankZero_continuousLinearMap`), with the
   non-invertible self-adjoint rank-one projection $e_0 \otimes e_0^*$ approximable within any
   $\varepsilon > 0$ by invertible self-adjoint operators.
2. The diagonal reflection unitary $\mathrm{diag}(1, -1)$ is distinct from $1$ and joined to $1$
   inside `unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))`, which is a
   `PathConnectedSpace` (`Unitary.instPathConnectedSpaceUnitaryContinuousLinearMap`). -/
theorem witness_fin_two_realRankZero_and_unitary_path :
    HasRealRankZero (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      PathConnectedSpace (unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      (∃ P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        IsSelfAdjoint P₀ ∧ ¬ IsUnit P₀ ∧
        ∀ ε : ℝ, 0 < ε → ∃ S, IsSelfAdjoint S ∧ IsUnit S ∧ ‖S - P₀‖ < ε) ∧
      (∃ u : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        u ≠ 1 ∧ Joined 1 u ∧
        u ∈ pathComponent
          (1 : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) := by
  let H₂ := EuclideanSpace ℂ (Fin 2)
  let e₀ : H₂ := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : H₂ := EuclideanSpace.single 1 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀, EuclideanSpace.single]
    rw [PiLp.norm_single, norm_one]
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁, EuclideanSpace.single]
    rw [PiLp.norm_single, norm_one]
  have he₁_ne : e₁ ≠ 0 := by intro h; rw [h, norm_zero] at he₁_norm; exact zero_ne_one he₁_norm
  have hinner01 : ⟪e₀, e₁⟫_ℂ = 0 := by
    dsimp only [e₀, e₁]
    rw [EuclideanSpace.inner_single_left]
    simp
  let P₀ : H₂ →L[ℂ] H₂ := InnerProductSpace.rankOne ℂ e₀ e₀
  let P₁ : H₂ →L[ℂ] H₂ := InnerProductSpace.rankOne ℂ e₁ e₁
  have hP₀ : IsStarProjection P₀ := InnerProductSpace.isStarProjection_rankOne_self he₀_norm
  have hP₁ : IsStarProjection P₁ := InnerProductSpace.isStarProjection_rankOne_self he₁_norm
  have hP₀_not_unit : ¬ IsUnit P₀ := by
    intro hu
    have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
    have h0 : P₀ e₁ = 0 := by simp [P₀, InnerProductSpace.rankOne_apply, hinner01]
    exact he₁_ne (hbij.1 (h0.trans (map_zero P₀).symm))
  have hRR : HasRealRankZero (H₂ →L[ℂ] H₂) := hasRealRankZero_continuousLinearMap H₂
  let u : unitary (H₂ →L[ℂ] H₂) := projReflectionUnitary hP₁
  have hu_val : (u : H₂ →L[ℂ] H₂) = (1 - P₁) - P₁ := coe_projReflectionUnitary hP₁
  have hu_ne : u ≠ 1 := by
    intro h1
    have hval := congrArg (fun v : unitary (H₂ →L[ℂ] H₂) ↦ (v : H₂ →L[ℂ] H₂) e₁) h1
    rw [hu_val] at hval
    have hP₁_self : P₁ e₁ = e₁ := by
      simp [P₁, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he₁_norm]
    have hneg : -e₁ = e₁ := by
      simpa [sub_apply, hP₁_self] using hval
    have h2 : (2 : ℂ) • e₁ = 0 := by
      calc (2 : ℂ) • e₁ = e₁ + e₁ := two_smul ℂ e₁
        _ = (-e₁) + e₁ := by nth_rw 1 [hneg]
        _ = 0 := neg_add_cancel e₁
    exact he₁_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hjoined : Joined (1 : unitary (H₂ →L[ℂ] H₂)) u := joined_one_projReflectionUnitary hP₁
  refine ⟨hRR, Unitary.pathConnectedSpace_continuousLinearMap H₂,
    ⟨P₀, hP₀.isSelfAdjoint, hP₀_not_unit,
      (hasRealRankZero_iff_unital (H₂ →L[ℂ] H₂)).mp hRR P₀ hP₀.isSelfAdjoint⟩,
    ⟨u, hu_ne, hjoined, hjoined⟩⟩

end CStarAlgebra

namespace ContinuousLinearMap

/-- Concrete `[Nontrivial]` witness on $\ell^2(\mathbb{N}, \mathbb{C})$:
1. There exist two mutually orthogonal non-compact $*$-projections $R_0, R_1$ summing to $1$
   (`exists_orthogonal_noncompact_projections`).
2. They are intertwined by a partial isometry $V$ with $V^* V = R_0$ and $V V^* = R_1$
   (`exists_isPartialIsometry_of_not_isCompactOperator`).
3. Their Calkin classes lift back along `calkinStarAlgHom` to orthogonal projections summing to $1$
   (`exists_orthogonal_projection_lift_calkin`). -/
theorem witness_lp_nat_two_noncompact_projections :
    Nontrivial (CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ∃ R : Fin 2 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
        (∀ i, IsStarProjection (R i)) ∧
        (∀ i, ¬ IsCompactOperator (R i)) ∧
        R 0 * R 1 = 0 ∧
        R 0 + R 1 = 1 ∧
        R 0 ≠ R 1 ∧
        (∃ V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
          star V * V = R 0 ∧ V * star V = R 1) ∧
        (∃ L : Fin 2 → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
          (∀ i, IsStarProjection (L i)) ∧
          (∀ i j, i ≠ j → L i * L j = 0) ∧
          ∑ i, L i = 1 ∧
          ∀ i, calkinStarAlgHom (lp (fun _ : ℕ ↦ ℂ) 2) (L i) =
            calkinStarAlgHom (lp (fun _ : ℕ ↦ ℂ) 2) (R i)) := by
  let L2 := lp (fun _ : ℕ ↦ ℂ) 2
  have _ : SeparableSpace L2 := lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hnt : Nontrivial (CalkinAlgebra ℂ L2) := inferInstance
  have hinf : ¬ FiniteDimensional ℂ L2 := nontrivial_calkinAlgebra_iff.mp hnt
  obtain ⟨R, hR_proj, hR_nc, hR_orth, hR_sum⟩ :=
    exists_orthogonal_noncompact_projections L2 hinf (n := 2) (by norm_num)
  have hR01 : R 0 * R 1 = 0 := hR_orth 0 1 (by decide)
  have hR_add : R 0 + R 1 = 1 := by simpa [Fin.sum_univ_two] using hR_sum
  have hR_ne : R 0 ≠ R 1 := fun heq ↦ by
    have h0 : R 0 = 0 := by
      have h1 : R 0 * R 0 = 0 := by rw [← hR01]; nth_rw 2 [heq]
      rwa [(hR_proj 0).isIdempotentElem.eq] at h1
    exact hR_nc 0 (h0.symm ▸ isCompactOperator_zero)
  obtain ⟨V, hV₁, hV₂⟩ :=
    exists_isPartialIsometry_of_not_isCompactOperator (hR_proj 0) (hR_proj 1) (hR_nc 0) (hR_nc 1)
  let q : Fin 2 → CalkinAlgebra ℂ L2 := fun i ↦ calkinStarAlgHom L2 (R i)
  obtain ⟨L, hL_proj, hL_orth, hL_sum, hL_lift⟩ :=
    exists_orthogonal_projection_lift_calkin L2 (n := 2) (by norm_num) q
      (fun i ↦ (hR_proj i).map _)
      (fun i j hij ↦ by dsimp only [q]; rw [← map_mul, hR_orth i j hij, map_zero])
      (by dsimp only [q]; rw [← map_sum, hR_sum, map_one])
  exact ⟨hnt, R, hR_proj, hR_nc, hR01, hR_add, hR_ne, ⟨V, hV₁, hV₂⟩, L, hL_proj, hL_orth, hL_sum,
    hL_lift⟩

end ContinuousLinearMap

end Witnesses
