module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.Matrix.Loewner.Integral
import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Realify

/-!
# Mendelson–Pajor Empirical Covariance Operator-Norm Concentration

This module proves the Mendelson–Pajor operator-norm tail inequality for empirical covariance
operators of independent, identically distributed, norm-bounded random vectors in a separable real
or complex Hilbert space under standard Lean axioms, derives scaled-moment and high-probability
sample-size corollaries, and provides numerical sample-size estimates, unconditional boundary/
zero-threshold cases, and a sharpness counterexample showing that mutual independence cannot be
omitted.

## Main declarations

* `ProbabilityTheory.mendelsonPajor_empiricalCovariance_tail`: the Mendelson–Pajor empirical
  covariance operator-norm concentration inequality.
* `ProbabilityTheory.mendelsonPajor_empiricalCovariance_tail_two_mul`: specialization to
  `M = 2 * m`.
* `ProbabilityTheory.mendelsonPajor_empiricalCovariance_tail_half_lt_half`: strict `< 1 / 2`
  failure-probability corollary at `t = 1 / 2` under an explicit exponential threshold.
* `ProbabilityTheory.natFloor_tenThousand_mul_log_props`: elementary logarithmic sample-size bounds
  for `n = ⌊10000 * m * log (m + 1)⌋₊` when `1 ≤ m`.
* `ProbabilityTheory.mendelsonPajor_empiricalCovariance_tail_zero`: unconditional `t = 0` base case.
* `ProbabilityTheory.mendelsonPajor_empiricalCovariance_tail_of_bound_lt`: unconditional
  trivial-tail case `M < t` via symmetry and polarization operator-norm bounds.
* `ProbabilityTheory.not_mendelsonPajor_without_iIndepFun`: finite two-point
  counterexample refuting the tail bound when mutual independence (`iIndepFun`) is dropped.

## References

* Matthieu Dolbeault, David Krieg, Mario Ullrich, *A sharp upper bound for sampling numbers in
  $L_{2}$*, arXiv:2204.12621 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Mendelson–Pajor Empirical Covariance Tail Theorem -/

section Helpers

open Filter
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma opNorm_comp3_le_mp {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {A : F →L[𝕜] G} {B : F →L[𝕜] F} {C : E →L[𝕜] F}
    (hA : ‖A‖ ≤ 1) (hC : ‖C‖ ≤ 1) : ‖A ∘L B ∘L C‖ ≤ ‖B‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul hA (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC (norm_nonneg _)) zero_le_one
        ).trans_eq (by ring)

private lemma subspace_iso_props_mp {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W] :
    let b := stdOrthonormalBasis 𝕜 W
    let ι : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W)) →L[𝕜] H :=
      (W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).toContinuousLinearMap
    ι.adjoint ∘L ι = ContinuousLinearMap.id 𝕜 _ ∧ ι ∘L ι.adjoint = W.starProjection ∧
      ‖ι‖ ≤ 1 ∧ ‖ι.adjoint‖ ≤ 1 := by
  intro b ι
  have hι : ‖ι‖ ≤ 1 := ι.opNorm_le_bound zero_le_one fun u ↦ by
    simpa only [one_mul, ι, LinearIsometry.coe_toContinuousLinearMap] using
      ((W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).norm_map u).le
  have hιs : ‖ι.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hleft : ι.adjoint ∘L ι = ContinuousLinearMap.id 𝕜 _ := by
    apply ContinuousLinearMap.ext; intro u; apply ext_inner_right 𝕜; intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.adjoint_inner_left]
    exact (W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).inner_map_map u v
  have hright : ι ∘L ι.adjoint = W.starProjection := by
    apply ContinuousLinearMap.ext; intro z
    have hmem_W (x : H) (hx : x ∈ W) : ι (ι.adjoint x) = x := by
      let u := b.repr ⟨x, hx⟩; have hιu : ι u = x := by simp [ι, u]
      rw [← hιu]; exact congrArg ι (DFunLike.congr_fun hleft u)
    have horth : ι.adjoint (Wᗮ.starProjection z) = 0 := by
      apply ext_inner_left 𝕜; intro u
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact (Submodule.mem_orthogonal W _).mp (Wᗮ.starProjection_apply_mem z) (ι u)
        (SetLike.coe_mem _)
    conv_lhs => rw [← W.starProjection_add_starProjection_orthogonal z]
    rw [ContinuousLinearMap.comp_apply, map_add, horth, add_zero,
      hmem_W _ (W.starProjection_apply_mem z)]
  exact ⟨hleft, hright, hι, hιs⟩

private lemma norm_starProjection_conj_eq_compress_mp {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W] (T : H →L[𝕜] H) :
    let b := stdOrthonormalBasis 𝕜 W
    let ι : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W)) →L[𝕜] H :=
      (W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).toContinuousLinearMap
    ‖W.starProjection ∘L T ∘L W.starProjection‖ = ‖ι.adjoint ∘L T ∘L ι‖ := by
  intro b ι
  obtain ⟨hleft, hright, hι, hιs⟩ := subspace_iso_props_mp W
  have hleft' (u : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W))) : ι.adjoint (ι u) = u :=
    DFunLike.congr_fun hleft u
  refine le_antisymm ?_ ?_
  · rw [← hright, show (ι ∘L ι.adjoint) ∘L T ∘L (ι ∘L ι.adjoint) =
      ι ∘L (ι.adjoint ∘L T ∘L ι) ∘L ι.adjoint from ContinuousLinearMap.ext fun _ ↦ rfl]
    exact opNorm_comp3_le_mp hι hιs
  · rw [show ι.adjoint ∘L T ∘L ι = ι.adjoint ∘L (W.starProjection ∘L T ∘L W.starProjection) ∘L ι by
      rw [← hright]; apply ContinuousLinearMap.ext; intro v
      change ι.adjoint (T (ι v)) = ι.adjoint (ι (ι.adjoint (T (ι (ι.adjoint (ι v))))))
      rw [hleft' v, hleft']]
    exact opNorm_comp3_le_mp hιs hι

private lemma opNorm_gt_iff_exists_starProjection_gt_mp {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (U : ℕ → Submodule 𝕜 H)
    [∀ n, (U n).HasOrthogonalProjection] (hU : Monotone U)
    (hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure) (T : H →L[𝕜] H) (s : ℝ) :
    s < ‖T‖ ↔ ∃ n : ℕ, s < ‖(U n).starProjection ∘L T ∘L (U n).starProjection‖ := by
  have hp (n : ℕ) : ‖(U n).starProjection‖ ≤ 1 :=
    (U n).starProjection.opNorm_le_bound zero_le_one fun x ↦ by
      simpa only [one_mul] using (U n).norm_starProjection_apply_le x
  refine ⟨fun hs ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_le (opNorm_comp3_le_mp (hp n) (hp n))⟩
  by_cases hs0 : s < 0
  · exact ⟨0, hs0.trans_le (norm_nonneg _)⟩
  · push Not at hs0
    obtain ⟨v, hv⟩ : ∃ v : H, s * ‖v‖ < ‖T v‖ := by
      by_contra hall; push Not at hall; exact hs.not_ge (T.opNorm_le_bound hs0 hall)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hv
    let w : H := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
    have hwn : ‖w‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hvn.le),
        inv_mul_cancel₀ hvn.ne']
    have hTw : s < ‖T w‖ := by
      rw [show T w = ((‖v‖⁻¹ : ℝ) : 𝕜) • T v from map_smul T _ v, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_eq_div, lt_div_iff₀ hvn]; exact hv
    have ht1 := Submodule.starProjection_tendsto_self U hU w hdense
    have ht2 := Submodule.starProjection_tendsto_self U hU (T w) hdense
    have ht3 : Tendsto (fun n ↦ (U n).starProjection (T ((U n).starProjection w)))
        atTop (𝓝 (T w)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ((T.continuous.tendsto w).comp ht1)) (ε / 2)
        (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ht2) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, show (U n).starProjection (T ((U n).starProjection w)) - T w =
        (U n).starProjection (T ((U n).starProjection w) - T w) +
          ((U n).starProjection (T w) - T w) by rw [map_sub]; abel]
      have h1 : ‖(U n).starProjection (T ((U n).starProjection w) - T w)‖ < ε / 2 :=
        ((U n).norm_starProjection_apply_le _).trans_lt
          (by simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn))
      have h2 : ‖(U n).starProjection (T w) - T w‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
      linarith [norm_add_le ((U n).starProjection (T ((U n).starProjection w) - T w))
        ((U n).starProjection (T w) - T w)]
    obtain ⟨n, hn⟩ := (ht3.norm.eventually (Ioi_mem_nhds hTw)).exists
    exact ⟨n, hn.trans_le (by
      simpa only [ContinuousLinearMap.comp_apply, hwn, mul_one] using
        ((U n).starProjection ∘L T ∘L (U n).starProjection).le_opNorm w)⟩

private lemma continuous_selfRankOne_mp {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] : Continuous (fun x : H ↦ InnerProductSpace.rankOne 𝕜 x x) := by
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨min 1 (ε / (2 * ‖x‖ + 2)), lt_min zero_lt_one (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hsplit : InnerProductSpace.rankOne 𝕜 y y - InnerProductSpace.rankOne 𝕜 x x =
      InnerProductSpace.rankOne 𝕜 (y - x) y + InnerProductSpace.rankOne 𝕜 x (y - x) := by
    simp only [map_sub, sub_apply]; abel
  have hny : ‖y‖ ≤ ‖x‖ + 1 := by linarith [norm_sub_norm_le y x, hy.trans_le (min_le_left _ _)]
  have hnorm : ‖InnerProductSpace.rankOne 𝕜 y y - InnerProductSpace.rankOne 𝕜 x x‖ ≤
      (‖y‖ + ‖x‖) * ‖y - x‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans_eq
      (by rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne]; ring)
  have hlt : (2 * ‖x‖ + 2) * ‖y - x‖ < ε := by
    have h2 := hy.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖x‖ + 2), mul_comm] at h2
  nlinarith [norm_nonneg (y - x)]

private lemma symm_toEuclideanCLM_rankOne_eq_mp {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    (x : EuclideanSpace 𝕜 d) :
    (Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)).symm (InnerProductSpace.rankOne 𝕜 x x) =
      Matrix.vecMulVec x.ofLp (star x.ofLp) := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜))
  rw [StarAlgEquiv.apply_symm_apply]; apply ContinuousLinearMap.ext; intro v
  have h := congrArg (fun M ↦ Matrix.toEuclideanLin M v)
    (InnerProductSpace.symm_toEuclideanLin_rankOne (𝕜 := 𝕜) x x)
  rw [LinearEquiv.apply_symm_apply] at h; simpa [Matrix.toEuclideanCLM_apply] using h

private lemma posSemidef_symm_toEuclideanCLM_rankOne_mp {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] (x : EuclideanSpace 𝕜 d) :
    ((Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)).symm
      (InnerProductSpace.rankOne 𝕜 x x)).PosSemidef := by
  rw [symm_toEuclideanCLM_rankOne_eq_mp]
  have hH : (Matrix.vecMulVec x.ofLp (star x.ofLp)).IsHermitian := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
  have hmul : star z ⬝ᵥ Matrix.vecMulVec x.ofLp (star x.ofLp) *ᵥ z =
      (starRingEnd 𝕜 (star x.ofLp ⬝ᵥ z)) * (star x.ofLp ⬝ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
      map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul, RCLike.conj_mul]; exact RCLike.nonneg_iff.mpr ⟨by simp, by simp⟩

private lemma re_trace_symm_toEuclideanCLM_rankOne_mp {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] (x : EuclideanSpace 𝕜 d) :
    RCLike.re ((Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)).symm
      (InnerProductSpace.rankOne 𝕜 x x)).trace = ‖x‖ ^ 2 := by
  rw [symm_toEuclideanCLM_rankOne_eq_mp]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, EuclideanSpace.norm_sq_eq,
    Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]

private lemma trace_realify_eq_two_mul_re_mp {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    (A : Matrix d d 𝕜) : A.realify.trace = 2 * RCLike.re A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.realify_apply_inl_inl,
    Matrix.realify_apply_inr_inr, map_sum]
  ring

private lemma le_realify_iff_mp {𝕜 d : Type*} [RCLike 𝕜] [Finite d] {A B : Matrix d d 𝕜} :
    A.realify ≤ B.realify ↔ A ≤ B := by
  rw [Matrix.le_iff, Matrix.le_iff, sub_eq_add_neg, ← Matrix.realify_neg, ← Matrix.realify_add,
    ← sub_eq_add_neg, Matrix.posSemidef_realify_iff]

private lemma posSemidef_norm_le_iff_le_smul_one_mp {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] [Nonempty d] {P : Matrix d d 𝕜} (hP : P.PosSemidef) (t : ℝ) :
    ‖P‖ ≤ t ↔ P ≤ t • (1 : Matrix d d 𝕜) := by
  have hPr : P.realify.PosSemidef := Matrix.posSemidef_realify_iff.mpr hP
  rw [← Matrix.l2_opNorm_realify, ← hPr.lambdaMax_eq_norm,
    (Matrix.isHermitian_iff_isSymm.mp hPr.isHermitian).lambdaMax_le_iff_le_smul_one,
    ← Matrix.realify_one (𝕜 := 𝕜), ← Matrix.realify_smul, le_realify_iff_mp]

private lemma norm_sub_le_of_posSemidef_norm_le_mp {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] {A B : Matrix d d 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) {M : ℝ}
    (hAn : ‖A‖ ≤ M) (hBn : ‖B‖ ≤ M) : ‖A - B‖ ≤ M := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have h1 : (A - B).realify ≤ M • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ) := by
      rw [← Matrix.realify_one (𝕜 := 𝕜), ← Matrix.realify_smul, le_realify_iff_mp]
      exact (Matrix.le_iff.mpr (by simpa using hB)).trans
        ((posSemidef_norm_le_iff_le_smul_one_mp hA M).mp hAn)
    have h2 : (-(A - B).realify) ≤ M • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ) := by
      rw [← Matrix.realify_neg, ← Matrix.realify_one (𝕜 := 𝕜), ← Matrix.realify_smul,
        le_realify_iff_mp]
      exact (Matrix.le_iff.mpr (by simpa [sub_eq_add_neg, add_comm] using hA)).trans
        ((posSemidef_norm_le_iff_le_smul_one_mp hB M).mp hBn)
    have hsym : (A - B).realify.IsSymm := (hA.isHermitian.sub hB.isHermitian).isSymm_realify
    rw [← Matrix.l2_opNorm_realify, hsym.norm_le_iff_lambdaMax_le,
      hsym.lambdaMax_le_iff_le_smul_one, hsym.neg.lambdaMax_le_iff_le_smul_one]
    exact ⟨h1, h2⟩
  · have : IsEmpty d := not_nonempty_iff.mp hd
    rw [show A - B = 0 from Subsingleton.elim _ _, norm_zero]; exact (norm_nonneg A).trans hAn

private lemma integral_rankOneMat_props_mp {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℝ}
    {Y : Ω → EuclideanSpace 𝕜 d} (hYm : AEMeasurable Y μ) (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ^ 2 ≤ M)
    {Smat : Matrix d d 𝕜}
    (hmean : ∫ ω, (Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)).symm
      (InnerProductSpace.rankOne 𝕜 (Y ω) (Y ω)) ∂μ = Smat) :
    Smat.PosSemidef ∧ ‖Smat‖ ≤ M ∧ RCLike.re Smat.trace ≤ M ∧
      ∫ ω, ((Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)).symm
        (InnerProductSpace.rankOne 𝕜 (Y ω) (Y ω)) - Smat) ^ 2 ∂μ ≤ M • Smat := by
  let e := Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)
  let R : EuclideanSpace 𝕜 d → Matrix d d 𝕜 := fun x ↦ e.symm (InnerProductSpace.rankOne 𝕜 x x)
  have hR_norm (x : EuclideanSpace 𝕜 d) : ‖R x‖ = ‖x‖ ^ 2 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, show Matrix.toEuclideanCLM (𝕜 := 𝕜) (R x) =
      InnerProductSpace.rankOne 𝕜 x x from e.apply_symm_apply _,
      InnerProductSpace.norm_rankOne, sq]
  have hR_cont : Continuous R :=
    Matrix.continuous_toEuclideanCLM_symm.comp continuous_selfRankOne_mp
  have hR_int : Integrable (fun ω ↦ R (Y ω)) μ :=
    Integrable.of_bound (hR_cont.measurable.comp_aemeasurable hYm).aestronglyMeasurable M
      (by filter_upwards [hYb] with ω hω; rwa [hR_norm])
  have hSmat_psd : Smat.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef, ← hmean]
    exact (integral_zero (μ := μ) (G := Matrix d d 𝕜)).symm ▸
      Matrix.integral_mono_loewner (integrable_const 0) hR_int
        (Filter.Eventually.of_forall fun _ ↦
          Matrix.nonneg_iff_posSemidef.mpr (posSemidef_symm_toEuclideanCLM_rankOne_mp _))
  have hSmat_norm : ‖Smat‖ ≤ M := by
    rw [← hmean]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae hR_int.norm
      (integrable_const M) (by filter_upwards [hYb] with ω hω; rwa [hR_norm])).trans_eq (by simp))
  have hSmat_tr : RCLike.re Smat.trace ≤ M := by
    let reTr : Matrix d d 𝕜 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ RCLike.re A.trace, map_add' := fun _ _ ↦ by simp [Matrix.trace_add],
        map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul, RCLike.smul_re] }
    have hcomm := reTr.integral_comp_comm hR_int; rw [hmean] at hcomm
    rw [show RCLike.re Smat.trace = reTr Smat from rfl, ← hcomm]
    exact (integral_mono_ae (reTr.integrable_comp hR_int) (integrable_const M) (by
      filter_upwards [hYb] with ω hω
      change RCLike.re (R (Y ω)).trace ≤ M
      rwa [show R (Y ω) = _ from rfl, re_trace_symm_toEuclideanCLM_rankOne_mp])).trans_eq (by simp)
  have hRsq_int : Integrable (fun ω ↦ (R (Y ω)) ^ 2) μ := Integrable.of_bound
    ((hR_cont.measurable.comp_aemeasurable hYm).pow_const 2).aestronglyMeasurable (M ^ 2) (by
      filter_upwards [hYb] with ω hω
      exact (norm_pow_le' _ (by decide)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (by rwa [hR_norm]) 2))
  let mulR : Matrix d d 𝕜 →L[ℝ] Matrix d d 𝕜 := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A * Smat, map_add' := fun _ _ ↦ add_mul _ _ _,
      map_smul' := fun _ _ ↦ smul_mul_assoc _ _ _ }
  let mulL : Matrix d d 𝕜 →L[ℝ] Matrix d d 𝕜 := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Smat * A, map_add' := fun _ _ ↦ mul_add _ _ _,
      map_smul' := fun _ _ ↦ mul_smul_comm _ _ _ }
  have h1 : Integrable (fun ω ↦ R (Y ω) * Smat) μ := mulR.integrable_comp hR_int
  have h2 : Integrable (fun ω ↦ Smat * R (Y ω)) μ := mulL.integrable_comp hR_int
  have hsub1 : Integrable (fun ω ↦ (R (Y ω)) ^ 2 - R (Y ω) * Smat) μ := hRsq_int.sub h1
  have hsub2 : Integrable (fun ω ↦ (R (Y ω)) ^ 2 - R (Y ω) * Smat - Smat * R (Y ω)) μ :=
    hsub1.sub h2
  have hcent : ∫ ω, (R (Y ω) - Smat) ^ 2 ∂μ = (∫ ω, (R (Y ω)) ^ 2 ∂μ) - Smat ^ 2 := by
    simp_rw [show ∀ ω, (R (Y ω) - Smat) ^ 2 =
      (R (Y ω)) ^ 2 - R (Y ω) * Smat - Smat * R (Y ω) + Smat ^ 2 from fun _ ↦ by
        simp only [sq, mul_sub, sub_mul]; abel]
    rw [integral_add hsub2 (integrable_const _), integral_sub hsub1 h2, integral_sub hRsq_int h1,
      integral_const, probReal_univ, one_smul]
    have hc1 : ∫ ω, R (Y ω) * Smat ∂μ = Smat ^ 2 := by
      change ∫ ω, mulR (R (Y ω)) ∂μ = _; rw [mulR.integral_comp_comm hR_int, hmean, sq]; rfl
    have hc2 : ∫ ω, Smat * R (Y ω) ∂μ = Smat ^ 2 := by
      change ∫ ω, mulL (R (Y ω)) ∂μ = _; rw [mulL.integral_comp_comm hR_int, hmean, sq]; rfl
    rw [hc1, hc2]; abel
  have hSsq_psd : (Smat ^ 2).PosSemidef := by
    rw [sq]; nth_rw 1 [← hSmat_psd.isHermitian.eq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hR_sq (x : EuclideanSpace 𝕜 d) : (R x) ^ 2 = (‖x‖ ^ 2 : ℝ) • R x := by
    apply EquivLike.injective e
    rw [sq, map_mul, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, StarAlgEquiv.apply_symm_apply]
    change InnerProductSpace.rankOne 𝕜 x x ∘L InnerProductSpace.rankOne 𝕜 x x = _
    rw [InnerProductSpace.rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  have hvar : ∫ ω, (R (Y ω) - Smat) ^ 2 ∂μ ≤ M • Smat := by
    refine (show ∫ ω, (R (Y ω) - Smat) ^ 2 ∂μ ≤ ∫ ω, (R (Y ω)) ^ 2 ∂μ by
      rw [hcent, Matrix.le_iff]; simpa using hSsq_psd).trans ?_
    rw [← hmean, ← integral_smul]
    refine Matrix.integral_mono_loewner hRsq_int (hR_int.smul M) ?_
    filter_upwards [hYb] with ω hω
    rw [hR_sq, Matrix.le_iff, ← sub_smul]
    exact (posSemidef_symm_toEuclideanCLM_rankOne_mp _).smul (sub_nonneg.mpr hω)
  exact ⟨hSmat_psd, hSmat_norm, hSmat_tr, hvar⟩

private lemma continuous_exp_real_mp {d : Type*} [Fintype d] [DecidableEq d] :
    Continuous (NormedSpace.exp : Matrix d d ℝ → Matrix d d ℝ) := by
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  exact NormedSpace.exp_continuous

private lemma trace_exp_sub_one_sub_eq_sum_mp {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • A) - 1 - θ • A).trace =
      ∑ i : d, (Real.exp (θ * hA.eigenvalues i) - 1 - θ * hA.eigenvalues i) := by
  have hθA : (θ • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]
  rw [Matrix.trace_sub, Matrix.trace_sub, ← CFC.real_exp_eq_normedSpace_exp hθA.isSelfAdjoint,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint,
    hA.trace_cfc, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul,
    hA.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rfl

private lemma exp_sub_one_sub_le_trace_mp {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) {θ s : ℝ}
    (hθ : 0 ≤ θ) (hs : 0 < s) (hlam : s ≤ A.lambdaMax) :
    Real.exp (θ * s) - 1 - θ * s ≤ (NormedSpace.exp (θ • A) - 1 - θ • A).trace := by
  have : Nonempty d := by
    by_contra h
    have : IsEmpty d := not_nonempty_iff.mp h
    rw [Matrix.lambdaMax_empty] at hlam
    linarith
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_sub_one_sub_eq_sum_mp hA θ]
  have h1 : Real.exp (θ * hA.eigenvalues i₀) =
      Real.exp (θ * s) * Real.exp (θ * hA.eigenvalues i₀ - θ * s) := by
    rw [← Real.exp_add, add_sub_cancel]
  exact (by nlinarith [Real.add_one_le_exp (θ * hA.eigenvalues i₀ - θ * s),
      Real.one_le_exp (mul_nonneg hθ hs.le),
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hlam) hθ)] :
    Real.exp (θ * s) - 1 - θ * s ≤
      Real.exp (θ * hA.eigenvalues i₀) - 1 - θ * hA.eigenvalues i₀).trans
    (Finset.single_le_sum
      (f := fun i ↦ Real.exp (θ * hA.eigenvalues i) - 1 - θ * hA.eigenvalues i)
      (fun i _ ↦ by linarith [Real.add_one_le_exp (θ * hA.eigenvalues i)])
      (Finset.mem_univ i₀))

private lemma norm_exp_le_of_symm_mp {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖NormedSpace.exp A‖ ≤ Real.exp r := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i : _ ≤ ‖A‖).trans hAr))

private lemma trace_exp_smul_sub_one_le_of_norm_le_mp {d : Type*} [Fintype d] [DecidableEq d]
    {V : Matrix d d ℝ} (hV : V.PosSemidef) {v : ℝ} (hv : 0 < v) (hVn : ‖V‖ ≤ v) (c : ℝ) :
    (NormedSpace.exp (c • V) - 1).trace ≤ (V.trace / v) * (Real.exp (c * v) - 1) := by
  by_cases hV0 : V = 0
  · subst hV0; simp [NormedSpace.exp_zero]
  · have hMpos : 0 < ‖V‖ := norm_pos_iff.mpr hV0
    have hstep := hV.trace_exp_smul_sub_one_le c
    have hdnn := hV.intrinsicDim_nonneg
    rw [Matrix.intrinsicDim_def] at hstep hdnn
    set t : ℝ := ‖V‖ / v
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (c * v))
      (sub_nonneg.mpr ((div_le_one hv).mpr hVn)) (div_nonneg hMpos.le hv.le) (by ring)
    rw [show (1 - t) • (0 : ℝ) + t • (c * v) = c * ‖V‖ by
      simp only [smul_eq_mul, mul_zero, zero_add, t]; field_simp [hv.ne'], Real.exp_zero] at hconv
    simp only [smul_eq_mul, mul_one] at hconv
    have hexp : Real.exp (c * ‖V‖) - 1 ≤ t * (Real.exp (c * v) - 1) := by linarith
    refine hstep.trans ((mul_le_mul_of_nonneg_left hexp hdnn).trans_eq ?_)
    simp only [t]; field_simp [hMpos.ne', hv.ne']

private lemma probReal_lambdaMax_ge_le_of_trace_exp_mgf_effective_mp {d Ω : Type*} [Fintype d]
    [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Matrix d d ℝ} (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) (hYmean : ∫ ω, Y ω ∂μ = 0)
    {b v d_eff : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (hd : 0 ≤ d_eff)
    (hmgf : ∀ θ : ℝ, 0 ≤ θ → θ * b < 3 →
      ∫ ω, (NormedSpace.exp (θ • Y ω) - 1).trace ∂μ ≤
        d_eff * (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * v) - 1))
    {s : ℝ} (hs : 0 < s) (hu : 2 / 5 ≤ (s ^ 2 / 2) / (v + b * s / 3)) :
    μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
      2 * d_eff * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) := by
  have hY_int : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable B hYb
  set denom : ℝ := v + b * s / 3
  have hdp : 0 < denom := by positivity
  set u : ℝ := (s ^ 2 / 2) / denom
  set θ : ℝ := s / denom
  have hθ : 0 ≤ θ := (div_pos hs hdp).le
  have hθb : θ * b < 3 := by
    rw [show θ * b = s * b / denom by simp [θ, div_mul_eq_mul_div], div_lt_iff₀ hdp]
    simp only [denom]; linarith
  let f : Ω → ℝ := fun ω ↦ (NormedSpace.exp (θ • Y ω) - 1 - θ • Y ω).trace
  have htr_cont : Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
    change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i
    fun_prop
  have hexp_int : Integrable (fun ω ↦ (NormedSpace.exp (θ • Y ω)).trace) μ :=
    Integrable.of_bound ((htr_cont.comp (continuous_exp_real_mp (d := d))).measurable
      |>.comp_aemeasurable (hYm.const_smul θ)).aestronglyMeasurable
      ((Fintype.card d : ℝ) * Real.exp (θ * B)) (by
        filter_upwards [hYs, hYb] with ω hsy hbd
        exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
          (norm_exp_le_of_symm_mp (hsy.smul θ) (by
            simpa only [norm_smul, Real.norm_of_nonneg hθ] using mul_le_mul_of_nonneg_left hbd hθ))
          (Nat.cast_nonneg _)))
  let trCLM : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := fun _ _ ↦ by simp }
  have htrY : Integrable (fun ω ↦ (θ • Y ω).trace) μ := trCLM.integrable_comp (hY_int.smul θ)
  have h1_int : Integrable (fun ω ↦ (NormedSpace.exp (θ • Y ω) - 1).trace) μ :=
    (hexp_int.sub (integrable_const (1 : Matrix d d ℝ).trace)).congr
      (Filter.Eventually.of_forall fun _ ↦ (Matrix.trace_sub _ _).symm)
  set ε : ℝ := Real.exp (θ * s) - 1 - θ * s
  have hsub : {ω | s ≤ (Y ω).lambdaMax} ⊆ {ω | ε ≤ f ω} ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
    if hsy : (Y ω).IsSymm then Or.inl (exp_sub_one_sub_le_trace_mp
      (Matrix.isHermitian_iff_isSymm.mpr hsy) hθ hs hω) else Or.inr hsy
  have hmarkov : ε * μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
      d_eff * (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * v) - 1) :=
    calc ε * μ.real {ω | s ≤ (Y ω).lambdaMax}
        ≤ ε * μ.real {ω | ε ≤ f ω} := mul_le_mul_of_nonneg_left
            ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
              (by simp [Measure.real, ae_iff.mp hYs]))) (by linarith [Real.add_one_le_exp (θ * s)])
      _ ≤ ∫ ω, f ω ∂μ := mul_meas_ge_le_integral_of_nonneg (by
            filter_upwards [hYs] with ω hω
            change 0 ≤ (NormedSpace.exp (θ • Y ω) - 1 - θ • Y ω).trace
            rw [trace_exp_sub_one_sub_eq_sum_mp (Matrix.isHermitian_iff_isSymm.mpr hω) θ]
            exact Finset.sum_nonneg fun i _ ↦ by
              linarith [Real.add_one_le_exp
                (θ * (Matrix.isHermitian_iff_isSymm.mpr hω).eigenvalues i)])
            ((h1_int.sub htrY).congr (Filter.Eventually.of_forall fun _ ↦
              (Matrix.trace_sub _ _).symm)) ε
      _ = ∫ ω, (NormedSpace.exp (θ • Y ω) - 1).trace ∂μ := by
            have htr0 := trCLM.integral_comp_comm (hY_int.smul θ)
            change ∫ ω, (θ • Y ω).trace ∂μ = (∫ ω, θ • Y ω ∂μ).trace at htr0
            rw [show f = fun ω ↦ (NormedSpace.exp (θ • Y ω) - 1).trace - (θ • Y ω).trace from
              funext fun _ ↦ Matrix.trace_sub _ _, integral_sub h1_int htrY, htr0, integral_smul,
              hYmean, smul_zero, Matrix.trace_zero, sub_zero]
      _ ≤ _ := hmgf θ hθ hθb
  have h1sub : 1 - θ * b / 3 = v / denom := by simp only [θ, denom]; field_simp [hdp.ne']; ring
  have hθs : θ * s = 2 * u := by simp only [θ, u]; field_simp [hdp.ne']
  rw [show ε = Real.exp (2 * u) - 1 - 2 * u by simp only [ε, hθs],
      show (θ ^ 2 / (2 * (1 - θ * b / 3))) * v = u by
        rw [h1sub]; simp only [θ, u]; field_simp [hdp.ne', hv.ne']] at hmarkov
  have hmul : Real.exp u - 1 ≤ 2 * Real.exp (-u) * (Real.exp (2 * u) - 1 - 2 * u) := by
    rw [Real.exp_neg]
    simpa only [div_eq_inv_mul, mul_assoc, mul_left_comm] using (le_div_iff₀'
      (Real.exp_pos u)).mpr (Matrix.exp_mul_exp_sub_one_le_two_mul_exp_two_mul hu)
  rw [neg_div denom (s ^ 2 / 2)]
  exact le_of_mul_le_mul_left (hmarkov.trans ((mul_le_mul_of_nonneg_left hmul hd).trans_eq
    (by ring))) (by linarith [Real.add_one_lt_exp (ne_of_gt (by linarith : 0 < 2 * u))])

private lemma isSymm_finsetSum_mp {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.IsSymm]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aemeasurable_finsetSum_mp {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [Finset.sum_insert ha]; exact (hZm a).add ih

private lemma intrinsic_matrix_bernstein_norm_effective_real_mp {d ι Ω : Type*} [Fintype d]
    [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d ℝ} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b) (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0) (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V : Matrix d d ℝ} (hV : V.PosSemidef) (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    {v s : ℝ} (hv : 0 < v) (hVn : ‖V‖ ≤ v) (hs : 0 < s)
    (hu : 2 / 5 ≤ (s ^ 2 / 2) / (v + b * s / 3)) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      4 * (V.trace / v) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) := by
  have hdnn : 0 ≤ V.trace / v := div_nonneg (by
    rw [hV.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hV.eigenvalues_nonneg i) hv.le
  have h_one {W : ι → Ω → Matrix d d ℝ} (hWi : iIndepFun W μ)
      (hWm : ∀ i, AEMeasurable (W i) μ) (hWs : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (W i ω).IsSymm)
      (hWmean : ∀ i ∈ s_idx, ∫ ω, W i ω ∂μ = 0) (hWb : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ b)
      (hWV : ∑ i ∈ s_idx, ∫ ω, (W i ω) ^ 2 ∂μ ≤ V) :
      μ.real {ω | s ≤ (∑ i ∈ s_idx, W i ω).lambdaMax} ≤
        2 * (V.trace / v) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) :=
    probReal_lambdaMax_ge_le_of_trace_exp_mgf_effective_mp (B := (s_idx.card : ℝ) * b)
      (aemeasurable_finsetSum_mp hWm s_idx)
      (by filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hWs] with ω hω
          exact isSymm_finsetSum_mp hω)
      (by filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hWb] with ω hω
          exact (norm_sum_le s_idx fun i ↦ W i ω).trans
            ((Finset.sum_le_sum fun i hi ↦ hω i hi).trans (by simp)))
      (by rw [integral_finsetSum s_idx fun i hi ↦
            Integrable.of_bound (hWm i).aestronglyMeasurable b (hWb i hi)]
          exact Finset.sum_eq_zero hWmean)
      hb hv hdnn
      (fun θ hθ hθb ↦ (Matrix.integral_trace_exp_sum_sub_one_le hWi hWm hWs hWmean hWb hWV
        hθ hθb).trans (trace_exp_smul_sub_one_le_of_norm_le_mp hV hv hVn _)) hs hu
  have hpos := h_one hZ_ind hZ_meas hZ_symm hZ_mean hZ_bdd hV_le
  have hneg := h_one (W := fun i ω ↦ -Z i ω)
    (hZ_ind.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)) (fun i ↦ (hZ_meas i).neg)
    (fun i hi ↦ by filter_upwards [hZ_symm i hi] with ω hω; exact hω.neg)
    (fun i hi ↦ by rw [integral_neg, hZ_mean i hi, neg_zero])
    (fun i hi ↦ by filter_upwards [hZ_bdd i hi] with ω hω; simpa only [norm_neg] using hω)
    (by simpa only [neg_sq] using hV_le)
  have hsym_sum : ∀ᵐ ω ∂μ, (∑ i ∈ s_idx, Z i ω).IsSymm := by
    filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hZ_symm] with ω hω
    exact isSymm_finsetSum_mp hω
  have hsub : {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ⊆
      ({ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ∪
        {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).lambdaMax}) ∪ {ω | ¬ (∑ i ∈ s_idx, Z i ω).IsSymm} :=
    fun ω hω ↦ if hsy : (∑ i ∈ s_idx, Z i ω).IsSymm then Or.inl (by
      dsimp only [Set.mem_ofPred_eq] at hω
      rw [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω
      exact hω.imp id (fun h ↦ by simpa only [Set.mem_ofPred_eq, Finset.sum_neg_distrib] using h))
    else Or.inr hsy
  have hunion : μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} +
        μ.real {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).lambdaMax} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((by simp [Measure.real, ae_iff.mp hsym_sum] : _ = _).trans_le
        (measureReal_union_le _ _)))
  linarith

private lemma intrinsic_matrix_bernstein_norm_effective_mp {𝕜 d ι Ω : Type*} [RCLike 𝕜]
    [Fintype d] [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d 𝕜} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {v s : ℝ} (hv : 0 < v) (hVn : ‖V‖ ≤ v)
    (hs : 0 < s) (hu : 2 / 5 ≤ (s ^ 2 / 2) / (v + b * s / 3)) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      8 * (RCLike.re V.trace / v) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) := by
  let R : Matrix d d 𝕜 →L[ℝ] Matrix (d ⊕ d) (d ⊕ d) ℝ :=
    (Matrix.realifyLinearMap d d 𝕜).mkContinuous 1 fun A ↦ by
      rw [Matrix.realifyLinearMap_apply, Matrix.l2_opNorm_realify, one_mul]
  have hR_apply (A : Matrix d d 𝕜) : R A = A.realify := by simp [R]
  let Z' : ι → Ω → Matrix (d ⊕ d) (d ⊕ d) ℝ := fun i ω ↦ R (Z i ω)
  have hV'_le : ∑ i ∈ s_idx, ∫ ω, (Z' i ω) ^ 2 ∂μ ≤ V.realify := by
    have hsq_eq (i : ι) (hi : i ∈ s_idx) :
        ∫ ω, (Z' i ω) ^ 2 ∂μ = R (∫ ω, (Z i ω) ^ 2 ∂μ) := by
      have hint : Integrable (fun ω ↦ (Z i ω) ^ 2) μ := Integrable.of_bound
        ((hZ_meas i).pow_const 2).aestronglyMeasurable (b ^ 2) (by
          filter_upwards [hZ_bdd i hi] with ω hω
          exact (norm_pow_le' _ (by decide)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
      rw [← R.integral_comp_comm hint]
      congr 1; ext ω; simp only [Z', hR_apply, sq, Matrix.realify_mul]
    rw [Finset.sum_congr rfl hsq_eq, ← map_sum, hR_apply, le_realify_iff_mp]
    exact hV_le
  have hres := intrinsic_matrix_bernstein_norm_effective_real_mp (Z := Z')
    (hZ_ind.comp (fun _ ↦ R) (fun _ ↦ R.continuous.measurable))
    (fun i ↦ R.continuous.measurable.comp_aemeasurable (hZ_meas i)) hb
    (fun i hi ↦ by
      filter_upwards [hZ_herm i hi] with ω hω
      simpa only [Z', hR_apply] using hω.isSymm_realify)
    (fun i hi ↦ by
      rw [R.integral_comp_comm (Integrable.of_bound (hZ_meas i).aestronglyMeasurable b
        (hZ_bdd i hi)), hZ_mean i hi, map_zero])
    (fun i hi ↦ by
      filter_upwards [hZ_bdd i hi] with ω hω
      simpa only [Z', hR_apply, Matrix.l2_opNorm_realify] using hω)
    (Matrix.posSemidef_realify_iff.mpr hV) hV'_le hv
    (by simpa only [Matrix.l2_opNorm_realify] using hVn) hs hu
  rw [show {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} = {ω | s ≤ ‖∑ i ∈ s_idx, Z' i ω‖} by
    ext ω; dsimp only [Set.mem_ofPred_eq, Z']
    rw [← map_sum R, hR_apply, Matrix.l2_opNorm_realify]]
  refine hres.trans_eq ?_; rw [trace_realify_eq_two_mul_re_mp]; ring

private lemma proj_tail_bound_euclidean_mp {Ω : Type u} {𝕜 : Type*} {H : Type v} {d : Type*}
    [RCLike 𝕜] [Fintype d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 3 ≤ n) {M t : ℝ} (hM : 0 < M) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (htail : (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * t ^ 2) / (21 * M)) < 1)
    {Y : Fin n → Ω → H} (hY_ind : iIndepFun Y μ)
    (hY_id : ∀ i j : Fin n, IdentDistrib (Y i) (Y j) μ μ)
    (hY_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖Y i ω‖ ^ 2 ≤ M)
    (E : H →L[𝕜] H) (hE_norm : ‖E‖ ≤ 1)
    (hE : ∀ (x y : H), ⟪x, E y⟫_𝕜 =
      ∫ ω, ⟪x, Y ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ ω⟫_𝕜 *
        ⟪Y ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ ω, y⟫_𝕜 ∂μ)
    (ι : EuclideanSpace 𝕜 d →L[𝕜] H) (hι : ‖ι‖ ≤ 1) (hιs : ‖ι.adjoint‖ ≤ 1) :
    μ.real {ω | t < ‖ι.adjoint ∘L (((n : 𝕜)⁻¹ •
      ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E) ∘L ι‖} ≤
      (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * t ^ 2) / (21 * M)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2rpow_gt1 : (1 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hexp_gt : (2 : ℝ) ^ (3 / 4 : ℝ) * n < Real.exp ((n * t ^ 2) / (21 * M)) := by
    have hmul : (2 : ℝ) ^ (3 / 4 : ℝ) * n * (Real.exp ((n * t ^ 2) / (21 * M)))⁻¹ < 1 := by
      simpa only [neg_div, Real.exp_neg] using htail
    have hexp_pos : 0 < Real.exp ((n * t ^ 2) / (21 * M)) := Real.exp_pos _
    have hdiv : (2 : ℝ) ^ (3 / 4 : ℝ) * n / Real.exp ((n * t ^ 2) / (21 * M)) < 1 := by
      simpa only [div_eq_mul_inv] using hmul
    exact (div_lt_one hexp_pos).mp hdiv
  have hnt_gt : (21 : ℝ) * M < (n : ℝ) * t ^ 2 := by
    have hexp1 : Real.exp 1 < Real.exp ((n * t ^ 2) / (21 * M)) := by
      have h3 : (3 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) * n := by nlinarith
      linarith [Real.exp_one_lt_d9]
    have hlog_gt : 1 < (n * t ^ 2) / (21 * M) := Real.exp_lt_exp.mp hexp1
    rwa [one_lt_div (by positivity)] at hlog_gt
  have ht_pos : 0 < t := by
    by_contra ht0
    have hteq0 : t = 0 := le_antisymm (not_lt.mp ht0) ht₀
    subst hteq0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hnt_gt
    linarith
  let e := Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)
  let R : EuclideanSpace 𝕜 d → Matrix d d 𝕜 :=
    fun x ↦ e.symm (InnerProductSpace.rankOne 𝕜 x x)
  have hR_cont : Continuous R :=
    Matrix.continuous_toEuclideanCLM_symm.comp continuous_selfRankOne_mp
  have hR_norm (x : EuclideanSpace 𝕜 d) : ‖R x‖ = ‖x‖ ^ 2 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, show Matrix.toEuclideanCLM (𝕜 := 𝕜) (R x) =
      InnerProductSpace.rankOne 𝕜 x x from e.apply_symm_apply _,
      InnerProductSpace.norm_rankOne, sq]
  let X : Fin n → Ω → EuclideanSpace 𝕜 d := fun i ω ↦ ι.adjoint (Y i ω)
  have hX_ind : iIndepFun X μ :=
    hY_ind.comp (fun _ ↦ ι.adjoint) (fun _ ↦ ι.adjoint.continuous.measurable)
  have hX_meas (i : Fin n) : AEMeasurable (X i) μ :=
    ι.adjoint.continuous.measurable.comp_aemeasurable (hY_id i i).aemeasurable_fst
  have hX_bdd (i : Fin n) : ∀ᵐ ω ∂μ, ‖X i ω‖ ^ 2 ≤ M := by
    filter_upwards [hY_bdd i] with ω hω
    have hnorm_le : ‖X i ω‖ ≤ ‖Y i ω‖ :=
      (ι.adjoint.le_opNorm (Y i ω)).trans (mul_le_of_le_one_left (norm_nonneg _) hιs)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hω
  let Smat : Matrix d d 𝕜 := e.symm (ι.adjoint ∘L E ∘L ι)
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩
  have hR_int (i : Fin n) : Integrable (fun ω ↦ R (X i ω)) μ :=
    Integrable.of_bound (hR_cont.measurable.comp_aemeasurable (hX_meas i)).aestronglyMeasurable M
      (by filter_upwards [hX_bdd i] with ω hω; rwa [hR_norm])
  have hR_mean (i : Fin n) : ∫ ω, R (X i ω) ∂μ = Smat := by
    ext p q
    let evalPQ := LinearMap.mkContinuous
      ({ toFun := fun (A : Matrix d d 𝕜) ↦ A p q
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : Matrix d d 𝕜 →ₗ[ℝ] 𝕜)
      1 (fun A ↦ by
        change ‖A p q‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A p q)
    have hcomm := evalPQ.integral_comp_comm (hR_int i)
    change ∫ ω, (R (X i ω)) p q ∂μ = (∫ ω, R (X i ω) ∂μ) p q at hcomm
    rw [← hcomm]
    have hentry (ω : Ω) :
        (R (X i ω)) p q = ⟪ι (EuclideanSpace.single p 1), Y i ω⟫_𝕜 *
          ⟪Y i ω, ι (EuclideanSpace.single q 1)⟫_𝕜 := by
      have hB : (R (X i ω)) p q =
          ⟪EuclideanSpace.single p (1 : 𝕜),
            InnerProductSpace.rankOne 𝕜 (X i ω) (X i ω) (EuclideanSpace.single q (1 : 𝕜))⟫_𝕜 := by
        rw [EuclideanSpace.inner_single_left, map_one, one_mul]
        have h_app := Matrix.toEuclideanCLM_apply_apply (𝕜 := 𝕜) (R (X i ω))
          (EuclideanSpace.single q (1 : 𝕜)) p
        have he_app : Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜) (R (X i ω)) =
            InnerProductSpace.rankOne 𝕜 (X i ω) (X i ω) := e.apply_symm_apply _
        rw [he_app] at h_app
        rw [h_app]
        simp [PiLp.single_apply]
      rw [hB, InnerProductSpace.inner_right_rankOne_apply,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
    simp_rw [hentry]
    let g : H → 𝕜 := fun v ↦ ⟪ι (EuclideanSpace.single p 1), v⟫_𝕜 *
      ⟪v, ι (EuclideanSpace.single q 1)⟫_𝕜
    have hg_cont : Continuous g :=
      ((innerSL 𝕜 (ι (EuclideanSpace.single p 1))).continuous).mul
        ((continuous_id.inner continuous_const))
    have hid_g := (hY_id i i₀).comp hg_cont.measurable
    rw [show (fun ω ↦ ⟪ι (EuclideanSpace.single p 1), Y i ω⟫_𝕜 *
        ⟪Y i ω, ι (EuclideanSpace.single q 1)⟫_𝕜) = g ∘ Y i from rfl, hid_g.integral_eq]
    change ∫ ω, ⟪ι (EuclideanSpace.single p 1), Y i₀ ω⟫_𝕜 *
      ⟪Y i₀ ω, ι (EuclideanSpace.single q 1)⟫_𝕜 ∂μ = _
    rw [← hE (ι (EuclideanSpace.single p 1)) (ι (EuclideanSpace.single q 1)),
      ← ContinuousLinearMap.adjoint_inner_right]
    have hS : Smat p q = ⟪EuclideanSpace.single p (1 : 𝕜),
        (ι.adjoint ∘L E ∘L ι) (EuclideanSpace.single q (1 : 𝕜))⟫_𝕜 := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      have h_app := Matrix.toEuclideanCLM_apply_apply (𝕜 := 𝕜) Smat
        (EuclideanSpace.single q (1 : 𝕜)) p
      have he_app : Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜) Smat = ι.adjoint ∘L E ∘L ι :=
        e.apply_symm_apply _
      rw [he_app] at h_app
      rw [h_app]
      simp [PiLp.single_apply]
    exact hS.symm
  have hprops (i : Fin n) := integral_rankOneMat_props_mp (hX_meas i) (hX_bdd i) (hR_mean i)
  obtain ⟨hSmat_psd, hSmat_norm, hSmat_tr, _⟩ := hprops i₀
  have hSmat_norm1 : ‖Smat‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM,
      show Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜) Smat = ι.adjoint ∘L E ∘L ι from
        e.apply_symm_apply _]
    exact (opNorm_comp3_le_mp hιs hι).trans hE_norm
  let Z : Fin n → Ω → Matrix d d 𝕜 := fun i ω ↦ (n : ℝ)⁻¹ • (R (X i ω) - Smat)
  let V : Matrix d d 𝕜 := (M / (n : ℝ)) • Smat
  let b : ℝ := M / (n : ℝ)
  let v : ℝ := M / (n : ℝ)
  have hb_nonneg : 0 ≤ b := by positivity
  have hv_pos : 0 < v := by positivity
  have hVn : ‖V‖ ≤ v := by
    simp only [V, v, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ M / n)]
    exact mul_le_of_le_one_right (by positivity) hSmat_norm1
  have hZ_cont : Continuous fun x : EuclideanSpace 𝕜 d ↦ (n : ℝ)⁻¹ • (R x - Smat) :=
    (hR_cont.sub continuous_const).const_smul (n : ℝ)⁻¹
  have hV_le : ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
    have hterm (i : Fin n) : ∫ ω, (Z i ω) ^ 2 ∂μ ≤ (M / (n : ℝ) ^ 2) • Smat := by
      have hZsq (ω : Ω) : (Z i ω) ^ 2 = ((n : ℝ) ^ 2)⁻¹ • (R (X i ω) - Smat) ^ 2 := by
        simp only [Z, sq, smul_mul_smul_comm, mul_inv]
      simp_rw [hZsq, integral_smul]
      rw [show (M / (n : ℝ) ^ 2) • Smat = ((n : ℝ) ^ 2)⁻¹ • (M • Smat) by
        rw [smul_smul, div_eq_inv_mul, mul_comm], Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp (hprops i).2.2.2).smul (inv_nonneg.mpr (sq_nonneg (n : ℝ)))
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
      congr 1; field_simp [hn_pos.ne'])
  have hu_ge_38 : (3 / 8 : ℝ) * ((n : ℝ) * t ^ 2 / M) ≤ (t ^ 2 / 2) / (v + b * t / 3) := by
    have hden_le : v + b * t / 3 ≤ (4 / 3 : ℝ) * (M / (n : ℝ)) := by
      simp only [v, b]
      have h1 : M / (n : ℝ) * t / 3 ≤ M / (n : ℝ) / 3 :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) ht₁) (by norm_num)
      linarith
    have hden_pos : 0 < v + b * t / 3 := by positivity
    calc (3 / 8 : ℝ) * ((n : ℝ) * t ^ 2 / M)
        = (t ^ 2 / 2) / ((4 / 3 : ℝ) * (M / (n : ℝ))) := by
          field_simp [hn_pos.ne', hM.ne']; ring
      _ ≤ (t ^ 2 / 2) / (v + b * t / 3) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hu_ge_25 : 2 / 5 ≤ (t ^ 2 / 2) / (v + b * t / 3) := by
    have h38 : (2 / 5 : ℝ) ≤ (3 / 8 : ℝ) * ((n : ℝ) * t ^ 2 / M) := by
      have h21 : (21 : ℝ) < (n : ℝ) * t ^ 2 / M := (lt_div_iff₀ hM).mpr (by linarith)
      linarith
    exact h38.trans hu_ge_38
  have hbern := intrinsic_matrix_bernstein_norm_effective_mp (Z := Z)
    (hX_ind.comp (fun _ x ↦ (n : ℝ)⁻¹ • (R x - Smat)) (fun _ ↦ hZ_cont.measurable))
    (fun i ↦ hZ_cont.measurable.comp_aemeasurable (hX_meas i)) hb_nonneg
    (fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        ((posSemidef_symm_toEuclideanCLM_rankOne_mp _).isHermitian.sub hSmat_psd.isHermitian).eq])
    (fun i _ ↦ by
      simp only [Z, integral_smul, integral_sub (hR_int i) (integrable_const Smat),
        integral_const, probReal_univ, one_smul, hR_mean i, sub_self, smul_zero])
    (fun i _ ↦ by
      filter_upwards [hX_bdd i] with ω hω
      simp only [Z, b, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_sub_le_of_posSemidef_norm_le_mp
        (posSemidef_symm_toEuclideanCLM_rankOne_mp _) hSmat_psd (by rwa [hR_norm]) hSmat_norm)
        (inv_nonneg.mpr hn_pos.le))
    (hSmat_psd.smul (by positivity)) hV_le hv_pos hVn ht_pos hu_ge_25
  have hnorm_eq (ω : Ω) :
      ‖ι.adjoint ∘L (((n : 𝕜)⁻¹ •
        ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E) ∘L ι‖ =
        ‖∑ i : Fin n, Z i ω‖ := by
    let Aop : H →L[𝕜] H := ((n : 𝕜)⁻¹ •
      ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    have hcomp : ι.adjoint ∘L Aop ∘L ι =
        (n : 𝕜)⁻¹ • (∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (X i ω) (X i ω)) -
          (ι.adjoint ∘L E ∘L ι) := by
      apply ContinuousLinearMap.ext; intro u
      simp only [Aop, X, ContinuousLinearMap.comp_apply, sub_apply,
        smul_apply, FunLike.coe_sum, Finset.sum_apply,
        map_sub, map_smul, map_sum, InnerProductSpace.rankOne_apply,
        ContinuousLinearMap.adjoint_inner_left]
    have he_eq : e.symm (ι.adjoint ∘L Aop ∘L ι) = ∑ i : Fin n, Z i ω := by
      rw [hcomp, map_sub, map_smul, map_sum]
      have hsmul : ((n : 𝕜)⁻¹ : 𝕜) • (∑ i : Fin n, R (X i ω)) =
          (n : ℝ)⁻¹ • (∑ i : Fin n, R (X i ω)) := by
        rw [show ((n : 𝕜)⁻¹ : 𝕜) = (((n : ℝ)⁻¹ : ℝ) : 𝕜) by push_cast; rfl,
          ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      have he_r (i : Fin n) :
          e.symm (InnerProductSpace.rankOne 𝕜 (X i ω) (X i ω)) = R (X i ω) := rfl
      simp_rw [he_r]
      rw [hsmul]
      change (n : ℝ)⁻¹ • (∑ i : Fin n, R (X i ω)) - Smat = ∑ i : Fin n, Z i ω
      simp only [Z, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ hn_pos.ne', one_smul]
    rw [← he_eq, e.apply_symm_apply]
  have htr_ratio : RCLike.re V.trace / v ≤ M := by
    have htrV : RCLike.re V.trace = (M / (n : ℝ)) * RCLike.re Smat.trace := by
      simp [V, Matrix.trace_smul, RCLike.smul_re]
    rw [htrV, show (M / (n : ℝ)) * RCLike.re Smat.trace / (M / (n : ℝ)) = RCLike.re Smat.trace by
      field_simp [hn_pos.ne', hM.ne']]
    exact hSmat_tr
  have h8M_le : 8 * (RCLike.re V.trace / v) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * n := by
    have h8M : 8 * (RCLike.re V.trace / v) ≤ 8 * M :=
      mul_le_mul_of_nonneg_left htr_ratio (by norm_num)
    have htsq_le1 : t ^ 2 ≤ 1 := by nlinarith [ht_pos, ht₁]
    have h21M_lt_n : 21 * M < (n : ℝ) := by
      have hnt_le : (n : ℝ) * t ^ 2 ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left htsq_le1 hn_pos.le
      linarith
    have h8Mn : 8 * M ≤ (n : ℝ) := by linarith
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * n := by nlinarith
    exact h8M.trans (h8Mn.trans hn_le)
  have hexp_le : Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)) ≤
      Real.exp (-(n * t ^ 2) / (21 * M)) := by
    rw [neg_div, neg_div]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h1 : (n : ℝ) * t ^ 2 / (21 * M) ≤ (3 / 8 : ℝ) * ((n : ℝ) * t ^ 2 / M) := by
      have h_eq1 : (n : ℝ) * t ^ 2 / (21 * M) = (1 / 21 : ℝ) * ((n : ℝ) * t ^ 2 / M) := by ring
      rw [h_eq1]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact h1.trans hu_ge_38
  calc μ.real {ω | t < ‖ι.adjoint ∘L (((n : 𝕜)⁻¹ •
        ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E) ∘L ι‖}
      ≤ μ.real {ω | t ≤ ‖∑ i : Fin n, Z i ω‖} :=
          measureReal_mono fun ω hω ↦ by
            dsimp only [Set.mem_ofPred_eq] at hω ⊢
            rw [← hnorm_eq ω]
            exact hω.le
    _ ≤ 8 * (RCLike.re V.trace / v) * Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)) := hbern
    _ ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * t ^ 2) / (21 * M)) :=
        mul_le_mul h8M_le hexp_le (Real.exp_nonneg _) (by positivity)

private lemma proj_tail_bound_mp {Ω : Type u} {𝕜 : Type*} {H : Type v} [RCLike 𝕜]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 3 ≤ n) {M t : ℝ} (hM : 0 < M) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (htail : (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * t ^ 2) / (21 * M)) < 1)
    {Y : Fin n → Ω → H} (hY_ind : iIndepFun Y μ)
    (hY_id : ∀ i j : Fin n, IdentDistrib (Y i) (Y j) μ μ)
    (hY_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖Y i ω‖ ^ 2 ≤ M)
    (E : H →L[𝕜] H) (hE_norm : ‖E‖ ≤ 1)
    (hE : ∀ (x y : H), ⟪x, E y⟫_𝕜 =
      ∫ ω, ⟪x, Y ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ ω⟫_𝕜 *
        ⟪Y ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ ω, y⟫_𝕜 ∂μ)
    (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W] :
    μ.real {ω | t < ‖W.starProjection ∘L (((n : 𝕜)⁻¹ •
      ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E) ∘L W.starProjection‖} ≤
      (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * t ^ 2) / (21 * M)) := by
  let ι : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W)) →L[𝕜] H :=
    (W.subtypeₗᵢ.comp (stdOrthonormalBasis 𝕜 W).repr.symm.toLinearIsometry).toContinuousLinearMap
  obtain ⟨_, _, hι, hιs⟩ := subspace_iso_props_mp W
  rw [show {ω | t < ‖W.starProjection ∘L (((n : 𝕜)⁻¹ •
      ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E) ∘L W.starProjection‖} =
      {ω | t < ‖ι.adjoint ∘L (((n : 𝕜)⁻¹ •
      ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E) ∘L ι‖} by
    ext ω; dsimp only [Set.mem_ofPred_eq, ι]; rw [norm_starProjection_conj_eq_compress_mp W]]
  exact proj_tail_bound_euclidean_mp hn hM ht₀ ht₁ htail hY_ind hY_id hY_bdd E hE_norm hE ι hι hιs

end Helpers

section MainTheorem

open Filter
open scoped Topology

/-- **Mendelson–Pajor Empirical Covariance Tail Inequality** (Mendelson–Pajor 2006, *Bernoulli*
12(5), 761–773). Let `Y : Fin n → Ω → H` (`3 ≤ n`) be mutually independent, identically
distributed random vectors in a separable Hilbert space `H` over `𝕜` (`ℝ` or `ℂ`) satisfying
`‖Y i ω‖ ^ 2 ≤ M` almost surely (`0 < M`), with covariance operator `E : H →L[𝕜] H` satisfying
`‖E‖ ≤ 1`. Then for every `t ∈ [0, 1]`, the empirical covariance operator deviates from `E` in
operator norm by more than `t` with probability at most
`(2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * t ^ 2) / (21 * M))`. -/
theorem mendelsonPajor_empiricalCovariance_tail
    {Ω : Type u} {𝕜 : Type*} {H : Type v} [RCLike 𝕜]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 3 ≤ n) {M t : ℝ} (hM : 0 < M) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {Y : Fin n → Ω → H} (hY_ind : iIndepFun Y μ)
    (hY_id : ∀ i j : Fin n, IdentDistrib (Y i) (Y j) μ μ)
    (hY_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖Y i ω‖ ^ 2 ≤ M)
    (E : H →L[𝕜] H) (hE_norm : ‖E‖ ≤ 1)
    (hE : ∀ (x y : H), ⟪x, E y⟫_𝕜 =
      ∫ ω, ⟪x, Y ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ ω⟫_𝕜 *
        ⟪Y ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ ω, y⟫_𝕜 ∂μ) :
    μ.real {ω | t < ‖((n : 𝕜)⁻¹ •
      ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E‖} ≤
      (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * t ^ 2) / (21 * M)) := by
  by_cases htriv : 1 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * t ^ 2) / (21 * M))
  · exact measureReal_le_one.trans htriv
  · push Not at htriv
    obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq H
    let W : ℕ → Submodule 𝕜 H := fun k ↦ Submodule.span 𝕜 (u '' (Finset.range k : Set ℕ))
    have hW_fd (k : ℕ) : FiniteDimensional 𝕜 (W k) :=
      FiniteDimensional.span_of_finite 𝕜 ((Finset.range k).finite_toSet.image u)
    have hW_proj (k : ℕ) : (W k).HasOrthogonalProjection :=
      have : FiniteDimensional 𝕜 (W k) := hW_fd k
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    have hW_mono : Monotone W := fun a b hab ↦ Submodule.span_mono (Set.image_mono (fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_range] at hj ⊢; omega))
    have hW_dense : ⊤ ≤ (⨆ k, W k).topologicalClosure := fun x _ ↦ by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      refine closure_mono (fun y hy ↦ ?_) (hu_dense x)
      obtain ⟨k, rfl⟩ := hy
      exact Submodule.mem_iSup_of_mem (k + 1) (Submodule.subset_span ⟨k, by simp, rfl⟩)
    let A : Ω → (H →L[𝕜] H) := fun ω ↦
      ((n : 𝕜)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E
    let S : ℕ → Set Ω := fun k ↦
      {ω | t < ‖(W k).starProjection ∘L A ω ∘L (W k).starProjection‖}
    have hS_union : {ω | t < ‖A ω‖} = ⋃ k : ℕ, S k := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
      exact opNorm_gt_iff_exists_starProjection_gt_mp W hW_mono hW_dense (A ω) t
    have hS_mono : Monotone S := fun a b hab ω hω ↦ by
      dsimp only [S, Set.mem_ofPred_eq] at hω ⊢
      have h1 : (W b).starProjection ∘L (W a).starProjection = (W a).starProjection :=
        ContinuousLinearMap.ext fun x ↦
          (W b).starProjection_eq_self_iff.mpr ((hW_mono hab) ((W a).starProjection_apply_mem x))
      have h2 : (W a).starProjection ∘L (W b).starProjection = (W a).starProjection :=
        Submodule.starProjection_comp_starProjection_of_le (hW_mono hab)
      have hp : ‖(W a).starProjection‖ ≤ 1 :=
        (W a).starProjection.opNorm_le_bound zero_le_one fun x ↦ by
          simpa only [one_mul] using (W a).norm_starProjection_apply_le x
      refine hω.trans_le (by
        rw [show (W a).starProjection ∘L A ω ∘L (W a).starProjection =
          (W a).starProjection ∘L ((W b).starProjection ∘L A ω ∘L (W b).starProjection) ∘L
            (W a).starProjection by
          apply ContinuousLinearMap.ext; intro v; simp only [ContinuousLinearMap.comp_apply]
          have h1' (x) : (W b).starProjection ((W a).starProjection x) = (W a).starProjection x :=
            DFunLike.congr_fun h1 x
          have h2' (x) : (W a).starProjection ((W b).starProjection x) = (W a).starProjection x :=
            DFunLike.congr_fun h2 x
          rw [h1' v, h2']]
        exact opNorm_comp3_le_mp hp hp)
    have hS_bound (k : ℕ) :
        μ.real (S k) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * t ^ 2) / (21 * M)) := by
      have _ : FiniteDimensional 𝕜 (W k) := hW_fd k
      exact proj_tail_bound_mp hn hM ht₀ ht₁ htriv hY_ind hY_id hY_bdd E hE_norm hE (W k)
    have htend : Tendsto (fun k ↦ μ.real (S k)) atTop (𝓝 (μ.real (⋃ k, S k))) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hS_mono)
    change μ.real {ω | t < ‖A ω‖} ≤ _
    rw [hS_union]
    exact le_of_tendsto htend (Filter.Eventually.of_forall hS_bound)

end MainTheorem

/-! ### 2. Corollaries of the Mendelson–Pajor Tail Bound -/

section Corollaries

/-- Scaled-bound specialization of `mendelsonPajor_empiricalCovariance_tail` at `M = 2 * m`,
replacing `21 * M` in the exponent denominator by `42 * m`. -/
theorem mendelsonPajor_empiricalCovariance_tail_two_mul
    {Ω : Type u} {𝕜 : Type*} {H : Type v} [RCLike 𝕜]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 3 ≤ n) {m t : ℝ} (hm : 0 < m) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {Y : Fin n → Ω → H} (hY_ind : iIndepFun Y μ)
    (hY_id : ∀ i j : Fin n, IdentDistrib (Y i) (Y j) μ μ)
    (hY_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖Y i ω‖ ^ 2 ≤ 2 * m)
    (E : H →L[𝕜] H) (hE_norm : ‖E‖ ≤ 1)
    (hE : ∀ (x y : H), ⟪x, E y⟫_𝕜 =
      ∫ ω, ⟪x, Y ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ ω⟫_𝕜 *
        ⟪Y ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ ω, y⟫_𝕜 ∂μ) :
    μ.real {ω | t < ‖((n : 𝕜)⁻¹ •
      ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E‖} ≤
      (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * t ^ 2) / (42 * m)) := by
  have h := mendelsonPajor_empiricalCovariance_tail hn (by positivity : 0 < 2 * m)
    ht₀ ht₁ hY_ind hY_id hY_bdd E hE_norm hE
  rwa [show 21 * (2 * m) = 42 * m by ring] at h

/-- Strict `< 1 / 2` deviation probability bound at `t = 1 / 2` under the threshold condition
`(2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n : ℝ) / (168 * m)) < 1 / 2`. -/
theorem mendelsonPajor_empiricalCovariance_tail_half_lt_half
    {Ω : Type u} {𝕜 : Type*} {H : Type v} [RCLike 𝕜]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 3 ≤ n) {m : ℝ} (hm : 0 < m)
    (hbound : (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n : ℝ) / (168 * m)) < 1 / 2)
    {Y : Fin n → Ω → H} (hY_ind : iIndepFun Y μ)
    (hY_id : ∀ i j : Fin n, IdentDistrib (Y i) (Y j) μ μ)
    (hY_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖Y i ω‖ ^ 2 ≤ 2 * m)
    (E : H →L[𝕜] H) (hE_norm : ‖E‖ ≤ 1)
    (hE : ∀ (x y : H), ⟪x, E y⟫_𝕜 =
      ∫ ω, ⟪x, Y ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ ω⟫_𝕜 *
        ⟪Y ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ ω, y⟫_𝕜 ∂μ) :
    μ.real {ω | (1 / 2 : ℝ) < ‖((n : 𝕜)⁻¹ •
      ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E‖} < 1 / 2 := by
  have h := mendelsonPajor_empiricalCovariance_tail_two_mul hn hm
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hY_ind hY_id hY_bdd E hE_norm hE
  rw [show -((n : ℝ) * (1 / 2 : ℝ) ^ 2) / (42 * m) = -(n : ℝ) / (168 * m) by ring] at h
  exact lt_of_le_of_lt h hbound

end Corollaries

/-! ### 3. Sample-Size Estimate, Unconditional Base Cases, and Sharpness Witness -/

section StandardAxiomResults

/-- Sample-size numerical helper: for `m : ℝ` with `1 ≤ m`, setting
`n := Nat.floor (10000 * m * Real.log (m + 1))` guarantees `3 ≤ n`, `400 * m < n`, and
`(2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n : ℝ) / (168 * m)) < 1 / 2`. -/
theorem natFloor_tenThousand_mul_log_props {m : ℝ} (hm : 1 ≤ m) :
    let n := Nat.floor (10000 * m * Real.log (m + 1))
    3 ≤ n ∧ 400 * m < (n : ℝ) ∧
      (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n : ℝ) / (168 * m)) < 1 / 2 := by
  intro n
  have hm_pos : 0 < m := by linarith
  have hm1_ge2 : (2 : ℝ) ≤ m + 1 := by linarith
  have hm1_pos : (0 : ℝ) < m + 1 := by linarith
  have hlog_ge : (0.69 : ℝ) < Real.log (m + 1) := by
    have h1 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) hm1_ge2)
  have hx_nonneg : 0 ≤ 10000 * m * Real.log (m + 1) := by positivity
  have hn_le : (n : ℝ) ≤ 10000 * m * Real.log (m + 1) := Nat.floor_le hx_nonneg
  have hn_gt : 10000 * m * Real.log (m + 1) - 1 < (n : ℝ) := by
    linarith [Nat.lt_floor_add_one (10000 * m * Real.log (m + 1))]
  have hmlog_ge : 0.69 ≤ m * Real.log (m + 1) := by nlinarith
  have hn_gt_400m : 400 * m < (n : ℝ) := by
    have h1 : 400 * m ≤ 10000 * m * Real.log (m + 1) - 1 := by nlinarith
    linarith
  have hn_ge_3 : 3 ≤ n := by
    have h3 : (3 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h3.le
  refine ⟨hn_ge_3, hn_gt_400m, ?_⟩
  have h_n_ge_8400 : 8400 * m * Real.log (m + 1) < (n : ℝ) := by
    have h1 : 1 < 1600 * m * Real.log (m + 1) := by nlinarith
    linarith
  have h_exp_arg : -(n : ℝ) / (168 * m) < -((50 : ℕ) : ℝ) * Real.log (m + 1) := by
    have hden : (0 : ℝ) < 168 * m := by positivity
    have hmul : ((50 : ℕ) : ℝ) * Real.log (m + 1) * (168 * m) =
        8400 * m * Real.log (m + 1) := by
      norm_num
      ring
    have hdiv : ((50 : ℕ) : ℝ) * Real.log (m + 1) < (n : ℝ) / (168 * m) :=
      (lt_div_iff₀ hden).mpr (by linarith)
    rw [neg_div]
    linarith
  have h_exp_lt : Real.exp (-(n : ℝ) / (168 * m)) < ((m + 1) ^ 50)⁻¹ := by
    have h1 : Real.exp (-(n : ℝ) / (168 * m)) <
        Real.exp (-((50 : ℕ) : ℝ) * Real.log (m + 1)) := Real.exp_lt_exp.mpr h_exp_arg
    have h2 : Real.exp (-((50 : ℕ) : ℝ) * Real.log (m + 1)) = ((m + 1) ^ 50)⁻¹ := by
      rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hm1_pos]
    exact h2 ▸ h1
  have hlog_le_m : Real.log (m + 1) ≤ m := by
    have h := Real.log_le_sub_one_of_pos hm1_pos
    linarith
  have hn_le_sq : (n : ℝ) ≤ 10000 * (m + 1) ^ 2 := by
    have h1 : m * Real.log (m + 1) ≤ (m + 1) ^ 2 := by
      calc m * Real.log (m + 1) ≤ (m + 1) * (m + 1) := by
            exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
        _ = (m + 1) ^ 2 := (sq (m + 1)).symm
    nlinarith
  have h2_rpow : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_prod : (2 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / (168 * m)) <
      2 * (10000 * (m + 1) ^ 2) * ((m + 1) ^ 50)⁻¹ := by
    have h_left : (2 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ≤ 2 * (10000 * (m + 1) ^ 2) :=
      mul_le_mul h2_rpow hn_le_sq hn_nonneg (by norm_num)
    have h_pos_pref : 0 < 2 * (10000 * (m + 1) ^ 2) := by positivity
    calc (2 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / (168 * m))
        ≤ 2 * (10000 * (m + 1) ^ 2) * Real.exp (-(n : ℝ) / (168 * m)) := by
          exact mul_le_mul_of_nonneg_right h_left (Real.exp_pos _).le
      _ < 2 * (10000 * (m + 1) ^ 2) * ((m + 1) ^ 50)⁻¹ := by
          exact mul_lt_mul_of_pos_left h_exp_lt h_pos_pref
  have h_pow_48 : (2 : ℝ) ^ 48 ≤ (m + 1) ^ 48 := by
    exact pow_le_pow_left₀ (by norm_num) hm1_ge2 48
  have h_rhs : 2 * (10000 * (m + 1) ^ 2) * ((m + 1) ^ 50)⁻¹ < 1 / 2 := by
    have h_eq : 2 * (10000 * (m + 1) ^ 2) * ((m + 1) ^ 50)⁻¹ = 20000 / (m + 1) ^ 48 := by
      have hm1_ne : m + 1 ≠ 0 := hm1_pos.ne'
      field_simp
      ring
    rw [h_eq]
    calc 20000 / (m + 1) ^ 48 ≤ 20000 / (2 : ℝ) ^ 48 := by
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h_pow_48
      _ < 1 / 2 := by norm_num
  exact h_prod.trans h_rhs

/-- Unconditional `t = 0` base case of the Mendelson–Pajor empirical covariance tail bound:
for any probability measure `μ`, any `n ≥ 1`, any `M : ℝ`, any `Y`, and any `E`, the tail
probability at threshold `0` is at most `1 ≤ 2 ^ (3 / 4) * n * exp (-(n * 0 ^ 2) / (21 * M))`. -/
theorem mendelsonPajor_empiricalCovariance_tail_zero
    {Ω : Type u} {𝕜 : Type*} {H : Type v} [RCLike 𝕜]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (Y : Fin n → Ω → H) (E : H →L[𝕜] H) :
    μ.real {ω | (0 : ℝ) < ‖((n : 𝕜)⁻¹ •
      ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E‖} ≤
      (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * (0 : ℝ) ^ 2) / (21 * M)) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp (-((n : ℝ) * (0 : ℝ) ^ 2) / (21 * M)) = 1 := by simp
  calc μ.real {ω | (0 : ℝ) < ‖((n : 𝕜)⁻¹ •
        ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E‖}
      ≤ 1 := measureReal_le_one
    _ ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * n := by nlinarith
    _ = (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * (0 : ℝ) ^ 2) / (21 * M)) := by
        rw [hexp, mul_one]

private lemma opNorm_le_of_isSymmetric_abs_re_inner_le
    {𝕜 : Type*} {H : Type v} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {T : H →L[𝕜] H} (hT : (T : H →ₗ[𝕜] H).IsSymmetric) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : H, |RCLike.re (inner 𝕜 (T x) x)| ≤ C * ‖x‖ ^ 2) :
    ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hC fun x y hx hy ↦ ?_
  have hexpand : 2 * RCLike.re (inner 𝕜 (T x) y) =
      (RCLike.re (inner 𝕜 (T (x + y)) (x + y)) -
        RCLike.re (inner 𝕜 (T (x - y)) (x - y))) / 2 := by
    have hsym : RCLike.re (inner 𝕜 (T y) x) = RCLike.re (inner 𝕜 (T x) y) := by
      rw [hT.apply_clm y x, inner_re_symm]
    have h1r : RCLike.re (inner 𝕜 (T (x + y)) (x + y)) =
        RCLike.re (inner 𝕜 (T x) x) + RCLike.re (inner 𝕜 (T x) y) +
          (RCLike.re (inner 𝕜 (T y) x) + RCLike.re (inner 𝕜 (T y) y)) := by
      simp only [map_add, inner_add_left, inner_add_right]
      ring
    have h2r : RCLike.re (inner 𝕜 (T (x - y)) (x - y)) =
        RCLike.re (inner 𝕜 (T x) x) - RCLike.re (inner 𝕜 (T x) y) -
          (RCLike.re (inner 𝕜 (T y) x) - RCLike.re (inner 𝕜 (T y) y)) := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      ring
    linarith
  have hplus := (abs_le.mp (hbound (x + y))).2
  have hminus := (abs_le.mp (hbound (x - y))).1
  have hquad : RCLike.re (inner 𝕜 (T x) y) ≤ C * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 4 := by
    linarith
  rw [parallelogram_law_with_norm 𝕜 x y, hx, hy] at hquad
  linarith

/-- Unconditional trivial-tail case of the Mendelson–Pajor bound when `M < t` (`0 < M`): since
both the empirical covariance operator and `E` are symmetric positive operators bounded by `M` in
quadratic form (almost surely), their difference is symmetric with `|re ⟪(avg - E) x, x⟫| ≤
M * ‖x‖ ^ 2` a.s., whence `‖avg - E‖ ≤ M < t` a.s. and the tail probability is `0`. -/
theorem mendelsonPajor_empiricalCovariance_tail_of_bound_lt
    {Ω : Type u} {𝕜 : Type*} {H : Type v} [RCLike 𝕜]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {n : ℕ} (hn : 1 ≤ n) {M t : ℝ} (hM : 0 < M) (hMt : M < t)
    {Y : Fin n → Ω → H} (hY_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖Y i ω‖ ^ 2 ≤ M)
    (E : H →L[𝕜] H)
    (hE : ∀ (x y : H), ⟪x, E y⟫_𝕜 =
      ∫ ω, ⟪x, Y ⟨0, hn⟩ ω⟫_𝕜 * ⟪Y ⟨0, hn⟩ ω, y⟫_𝕜 ∂μ) :
    μ.real {ω | t < ‖((n : 𝕜)⁻¹ •
      ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E‖} ≤
      (2 : ℝ) ^ (3 / 4 : ℝ) * n * Real.exp (-(n * t ^ 2) / (21 * M)) := by
  have hE_symm : (E : H →ₗ[𝕜] H).IsSymmetric := by
    intro x y
    calc ⟪E x, y⟫_𝕜 = starRingEnd 𝕜 ⟪y, E x⟫_𝕜 := (inner_conj_symm _ _).symm
      _ = starRingEnd 𝕜 (∫ ω, ⟪y, Y ⟨0, hn⟩ ω⟫_𝕜 * ⟪Y ⟨0, hn⟩ ω, x⟫_𝕜 ∂μ) := by
          rw [hE y x]
      _ = ∫ ω, starRingEnd 𝕜 (⟪y, Y ⟨0, hn⟩ ω⟫_𝕜 * ⟪Y ⟨0, hn⟩ ω, x⟫_𝕜) ∂μ :=
          integral_conj.symm
      _ = ∫ ω, ⟪x, Y ⟨0, hn⟩ ω⟫_𝕜 * ⟪Y ⟨0, hn⟩ ω, y⟫_𝕜 ∂μ := by
          refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
          dsimp only
          rw [map_mul, inner_conj_symm, inner_conj_symm, mul_comm]
      _ = ⟪x, E y⟫_𝕜 := (hE x y).symm
  have hE_quad : ∀ x : H,
      0 ≤ RCLike.re (⟪E x, x⟫_𝕜) ∧ RCLike.re (⟪E x, x⟫_𝕜) ≤ M * ‖x‖ ^ 2 := by
    intro x
    let f : Ω → ℝ := fun ω ↦ ‖⟪x, Y ⟨0, hn⟩ ω⟫_𝕜‖ ^ 2
    have hEx : ⟪E x, x⟫_𝕜 = ((∫ ω, f ω ∂μ : ℝ) : 𝕜) := by
      rw [hE_symm.apply_clm x x, hE x x, ← integral_ofReal]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      dsimp only
      rw [← inner_conj_symm (Y ⟨0, hn⟩ ω) x, RCLike.mul_conj]
      dsimp only [f]
      norm_cast
    rw [hEx, RCLike.ofReal_re]
    by_cases hf : Integrable f μ
    · refine ⟨integral_nonneg fun ω ↦ sq_nonneg _, ?_⟩
      have hle : f ≤ᵐ[μ] fun _ ↦ M * ‖x‖ ^ 2 := by
        filter_upwards [hY_bdd ⟨0, hn⟩] with ω hω
        have hcs : ‖⟪x, Y ⟨0, hn⟩ ω⟫_𝕜‖ ≤ ‖x‖ * ‖Y ⟨0, hn⟩ ω‖ := norm_inner_le_norm _ _
        calc f ω = ‖⟪x, Y ⟨0, hn⟩ ω⟫_𝕜‖ ^ 2 := rfl
          _ ≤ (‖x‖ * ‖Y ⟨0, hn⟩ ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
          _ = ‖Y ⟨0, hn⟩ ω‖ ^ 2 * ‖x‖ ^ 2 := by ring
          _ ≤ M * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hω (sq_nonneg _)
      have hint : ∫ ω, f ω ∂μ ≤ ∫ _ : Ω, M * ‖x‖ ^ 2 ∂μ :=
        integral_mono_ae hf (integrable_const _) hle
      simpa using hint
    · rw [integral_undef hf]
      exact ⟨le_rfl, by positivity⟩
  have h_ae_bdd : ∀ᵐ ω ∂μ, ∀ i : Fin n, ‖Y i ω‖ ^ 2 ≤ M := ae_all_iff.mpr hY_bdd
  have h_ae_norm : ∀ᵐ ω ∂μ,
      ‖((n : 𝕜)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E‖ ≤ M := by
    filter_upwards [h_ae_bdd] with ω hω
    let A : H →L[𝕜] H := (n : 𝕜)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)
    have hA_symm : (A : H →ₗ[𝕜] H).IsSymmetric := by
      have hconj : starRingEnd 𝕜 ((n : 𝕜)⁻¹) = (n : 𝕜)⁻¹ := by simp
      refine LinearMap.IsSymmetric.smul hconj ?_
      rw [ContinuousLinearMap.toLinearMap_sum]
      exact LinearMap.isSymmetric_sum Finset.univ fun i _ ↦
        InnerProductSpace.isSymmetric_rankOne_self (Y i ω)
    have hA_quad : ∀ x : H,
        0 ≤ RCLike.re (⟪A x, x⟫_𝕜) ∧ RCLike.re (⟪A x, x⟫_𝕜) ≤ M * ‖x‖ ^ 2 := by
      intro x
      have hAx : RCLike.re (⟪A x, x⟫_𝕜) = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖⟪Y i ω, x⟫_𝕜‖ ^ 2 := by
        have hc : ⟪A x, x⟫_𝕜 =
            (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖⟪Y i ω, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
          simp only [A, smul_apply, FunLike.coe_sum, Finset.sum_apply,
            InnerProductSpace.rankOne_apply, inner_smul_left, map_inv₀, map_natCast]
          rw [sum_inner]
          push_cast
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_left, mul_comm (starRingEnd 𝕜 ⟪Y i ω, x⟫_𝕜), RCLike.mul_conj]
        rw [hc, RCLike.ofReal_re]
      rw [hAx]
      refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ?_⟩
      have hsum : ∑ i : Fin n, ‖⟪Y i ω, x⟫_𝕜‖ ^ 2 ≤ ∑ _i : Fin n, M * ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcs : ‖⟪Y i ω, x⟫_𝕜‖ ≤ ‖Y i ω‖ * ‖x‖ := norm_inner_le_norm _ _
        calc ‖⟪Y i ω, x⟫_𝕜‖ ^ 2 ≤ (‖Y i ω‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
          _ = ‖Y i ω‖ ^ 2 * ‖x‖ ^ 2 := by ring
          _ ≤ M * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (hω i) (sq_nonneg _)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖⟪Y i ω, x⟫_𝕜‖ ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, M * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
        _ = (n : ℝ)⁻¹ * ((n : ℝ) * (M * ‖x‖ ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = M * ‖x‖ ^ 2 := inv_mul_cancel_left₀ hn_pos.ne' _
    refine opNorm_le_of_isSymmetric_abs_re_inner_le (hA_symm.sub hE_symm) hM.le fun x ↦ ?_
    rw [sub_apply, inner_sub_left, map_sub]
    obtain ⟨hA0, hAM⟩ := hA_quad x
    obtain ⟨hE0, hEM⟩ := hE_quad x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hset_eq : {ω | t < ‖((n : 𝕜)⁻¹ •
      ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E‖} =
      {ω | ¬ ‖((n : 𝕜)⁻¹ •
        ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E‖ ≤ t} := by
    ext ω
    simp [not_le]
  have hnull : μ {ω | t < ‖((n : 𝕜)⁻¹ •
      ∑ i : Fin n, InnerProductSpace.rankOne 𝕜 (Y i ω) (Y i ω)) - E‖} = 0 := by
    rw [hset_eq, ← ae_iff]
    filter_upwards [h_ae_norm] with ω hω
    exact hω.trans hMt.le
  rw [measureReal_def, hnull, ENNReal.toReal_zero]
  positivity

/-- Sharpness counterexample showing that mutual independence (`iIndepFun`) cannot be dropped from
`mendelsonPajor_empiricalCovariance_tail`: on the two-point uniform probability space `Fin 2`,
taking `n = 1500` identical copies of `Y _ ω = if ω = 0 then 0 else single 0 √2` in
`EuclideanSpace ℂ (Fin 1)` satisfies `IdentDistrib`, `‖Y i ω‖ ^ 2 ≤ 2`, `‖id‖ ≤ 1`, and
`E = id`, yet `iIndepFun Y μ` fails and the tail event at `t = 1 / 2` has probability `1`,
strictly exceeding the Mendelson–Pajor bound. -/
theorem not_mendelsonPajor_without_iIndepFun :
    let μ : Measure (Fin 2) := Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))
    let H := EuclideanSpace ℂ (Fin 1)
    let Y : Fin 1500 → Fin 2 → H :=
      fun _ ω ↦ if ω = 0 then 0 else EuclideanSpace.single 0 (Real.sqrt 2 : ℂ)
    let E : H →L[ℂ] H := ContinuousLinearMap.id ℂ H
    IsProbabilityMeasure μ ∧
      (∀ i j : Fin 1500, IdentDistrib (Y i) (Y j) μ μ) ∧
      (∀ i : Fin 1500, ∀ᵐ ω ∂μ, ‖Y i ω‖ ^ 2 ≤ (2 : ℝ)) ∧
      ‖E‖ ≤ 1 ∧
      (∀ x y : H, ⟪x, E y⟫_ℂ =
        ∫ ω, ⟪x, Y 0 ω⟫_ℂ * ⟪Y 0 ω, y⟫_ℂ ∂μ) ∧
      ¬ iIndepFun Y μ ∧
      μ.real {ω | (1 / 2 : ℝ) <
        ‖(((1500 : ℕ) : ℂ)⁻¹ •
          ∑ i : Fin 1500, InnerProductSpace.rankOne ℂ (Y i ω) (Y i ω)) - E‖} = 1 ∧
      (2 : ℝ) ^ (3 / 4 : ℝ) * (1500 : ℕ) *
          Real.exp (-((1500 : ℕ) * (1 / 2 : ℝ) ^ 2) / (21 * 2)) < 1 := by
  classical
  intro μ H Y E
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, Measure.uniformOfFinset_apply, Set.mem_univ, Finset.filter_true,
      Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hμ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hY_meas : ∀ i : Fin 1500, Measurable (Y i) := fun _ ↦ measurable_of_finite _
  have hY_id : ∀ i j : Fin 1500, IdentDistrib (Y i) (Y j) μ μ := fun i j ↦ by
    have h_eq : Y i = Y j := rfl
    rw [h_eq]
    exact IdentDistrib.refl (hY_meas j).aemeasurable
  have hY_bdd : ∀ i : Fin 1500, ∀ᵐ ω ∂μ, ‖Y i ω‖ ^ 2 ≤ (2 : ℝ) := by
    intro i
    refine ae_of_all μ fun ω ↦ ?_
    by_cases hω : ω = 0
    · simp [Y, hω]
    · simp only [Y, hω, ↓reduceIte]
      rw [PiLp.norm_single]
      simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hE_norm : ‖E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hμ_zero : μ {0} = (2 : ℝ≥0∞)⁻¹ := by
    simp [μ, Measure.uniformOfFinset_apply_singleton]
  have hμ_one : μ {1} = (2 : ℝ≥0∞)⁻¹ := by
    simp [μ, Measure.uniformOfFinset_apply_singleton]
  have hE : ∀ x y : H, ⟪x, E y⟫_ℂ = ∫ ω, ⟪x, Y 0 ω⟫_ℂ * ⟪Y 0 ω, y⟫_ℂ ∂μ := by
    intro x y
    have h_int_sum :
        ∫ ω, ⟪x, Y 0 ω⟫_ℂ * ⟪Y 0 ω, y⟫_ℂ ∂μ =
          ∑ ω : Fin 2, μ.real {ω} • (⟪x, Y 0 ω⟫_ℂ * ⟪Y 0 ω, y⟫_ℂ) :=
      integral_fintype Integrable.of_finite
    rw [h_int_sum, Fin.sum_univ_two]
    have h0_eq : Y 0 0 = 0 := by simp [Y]
    have h1_eq : Y 0 1 = EuclideanSpace.single (0 : Fin 1) (Real.sqrt 2 : ℂ) := by
      simp [Y]
    rw [h0_eq, h1_eq, inner_zero_right, inner_zero_left, zero_mul, smul_zero, zero_add]
    rw [measureReal_def, hμ_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
      Complex.conj_ofReal, Complex.real_smul]
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hinner : ⟪x, y⟫_ℂ = starRingEnd ℂ (x 0) * y 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply']
    dsimp only [E]
    rw [ContinuousLinearMap.id_apply, hinner]
    calc starRingEnd ℂ (x 0) * y 0
        = ((2⁻¹ : ℝ) : ℂ) * (2 * (starRingEnd ℂ (x 0) * y 0)) := by push_cast; ring
      _ = ((2⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) *
            (starRingEnd ℂ (x 0) * y 0)) := by rw [hsq]
      _ = ((2⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℂ) * starRingEnd ℂ (x 0) *
            ((Real.sqrt 2 : ℂ) * y 0)) := by ring
  have h_not_ind : ¬ iIndepFun Y μ := by
    intro h_ind
    have h01 := h_ind.indepFun (by decide : (0 : Fin 1500) ≠ 1)
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at h01
    have hpre : ∀ i : Fin 1500, Y i ⁻¹' {(0 : H)} = {(0 : Fin 2)} := by
      intro i
      ext ω
      fin_cases ω
      · simp [Y]
      · have hne : EuclideanSpace.single (0 : Fin 1) (Real.sqrt 2 : ℂ) ≠ 0 := by
          intro h0
          have := congrArg (fun v : H ↦ v 0) h0
          simp only [PiLp.single_apply, ↓reduceIte, PiLp.zero_apply] at this
          have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          exact hpos.ne' (Complex.ofReal_eq_zero.mp this)
        simp [Y, hne]
    have hm := h01 {(0 : H)} {(0 : H)} (measurableSet_singleton 0) (measurableSet_singleton 0)
    rw [hpre 0, Set.inter_self, hμ_zero] at hm
    have h_real := congrArg ENNReal.toReal hm
    norm_num at h_real
  have h_avg_eq : ∀ ω : Fin 2,
      (((1500 : ℕ) : ℂ)⁻¹ •
        ∑ i : Fin 1500, InnerProductSpace.rankOne ℂ (Y i ω) (Y i ω)) =
        InnerProductSpace.rankOne ℂ (Y 0 ω) (Y 0 ω) := by
    intro ω
    have hfun : (fun i : Fin 1500 ↦ InnerProductSpace.rankOne ℂ (Y i ω) (Y i ω)) =
        fun _ ↦ InnerProductSpace.rankOne ℂ (Y 0 ω) (Y 0 ω) := rfl
    rw [hfun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by norm_num)]
  have h_rhs_lt : (2 : ℝ) ^ (3 / 4 : ℝ) * (1500 : ℕ) *
      Real.exp (-((1500 : ℕ) * (1 / 2 : ℝ) ^ 2) / (21 * 2)) < 1 := by
    have h2_lt : (2 : ℝ) ^ (3 / 4 : ℝ) < 17 / 10 := by
      have hpow4 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) < (17 / 10 : ℝ) ^ (4 : ℕ) := by
        have h_eq : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = 8 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h_eq]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow4
    have hexp_le : Real.exp (-((1500 : ℕ) * (1 / 2 : ℝ) ^ 2) / (21 * 2)) < (0.368 : ℝ) ^ 8 := by
      have h_arg : -(((1500 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) / (21 * 2) ≤ -(8 : ℕ) := by
        norm_num
      have h1 : Real.exp (-(((1500 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) / (21 * 2)) ≤
          Real.exp (-((8 : ℕ) : ℝ)) := Real.exp_le_exp.mpr h_arg
      have h2 : Real.exp (-((8 : ℕ) : ℝ)) = (Real.exp (-1)) ^ 8 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      have h3 : (Real.exp (-1)) ^ 8 < (0.368 : ℝ) ^ 8 := by
        exact pow_lt_pow_left₀ (lt_trans Real.exp_neg_one_lt_d9 (by norm_num))
          (Real.exp_pos (-1)).le (by norm_num)
      exact lt_of_le_of_lt (h2 ▸ h1) h3
    calc (2 : ℝ) ^ (3 / 4 : ℝ) * (1500 : ℕ) *
          Real.exp (-((1500 : ℕ) * (1 / 2 : ℝ) ^ 2) / (21 * 2))
        < (17 / 10 : ℝ) * 1500 * (0.368 : ℝ) ^ 8 := by
          refine mul_lt_mul ?_ hexp_le.le (Real.exp_pos _) (by norm_num)
          exact mul_lt_mul_of_pos_right h2_lt (by norm_num)
      _ < 1 := by norm_num
  refine ⟨hμ, hY_id, hY_bdd, hE_norm, hE, h_not_ind, ?_, h_rhs_lt⟩
  simp_rw [h_avg_eq]
  have h_set_univ :
      {ω : Fin 2 | (1 / 2 : ℝ) < ‖InnerProductSpace.rankOne ℂ (Y 0 ω) (Y 0 ω) - E‖} =
        Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hEnorm : ‖E‖ = 1 := ContinuousLinearMap.norm_id (𝕜 := ℂ) (E := H)
    rcases (by decide : ∀ z : Fin 2, z = 0 ∨ z = 1) ω with rfl | rfl
    · simp only [Y, ↓reduceIte, map_zero, zero_sub, norm_neg, hEnorm]
      norm_num
    · have hrk : InnerProductSpace.rankOne ℂ (Y 0 1) (Y 0 1) = (2 : ℂ) • E := by
        ext z i
        rcases (by decide : ∀ j : Fin 1, j = 0) i with rfl
        have h1_eq : Y 0 1 = EuclideanSpace.single (0 : Fin 1) (Real.sqrt 2 : ℂ) := by
          simp [Y]
        rw [h1_eq, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left,
          Complex.conj_ofReal]
        dsimp only [E]
        simp only [smul_apply, ContinuousLinearMap.id_apply]
        calc (Real.sqrt 2 : ℂ) * z 0 * (Real.sqrt 2 : ℂ)
            = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * z 0 := by ring
          _ = 2 * z 0 := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
              norm_num
      rw [hrk, two_smul, add_sub_cancel_right, hEnorm]
      norm_num
  rw [h_set_univ, measureReal_def, hμ_univ, ENNReal.toReal_one]

end StandardAxiomResults

end ProbabilityTheory
