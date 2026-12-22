module

public import PaperLib.Dynamics.Ergodic.BilateralExtension
public import PaperLib.Dynamics.Ergodic.PlanarCocycle

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Measure.Count

/-!
# Two-Dimensional Measurable Oseledets Splitting

Deterministic two-dimensional Ruelle–Oseledets filtration, measurable two-dimensional Oseledets
splitting for invertible planar linear cocycles over finite-measure-preserving automorphisms, and
concrete hyperbolic/identity witnesses on `(Bool, uniformBoolMeasure)`.

## Main declarations

- `MeasureTheory.planarProduct`, `MeasureTheory.tendsto_log_norm_symm_step_div_zero`,
  `MeasureTheory.existsUnique_planar_oseledets_line`,
  `MeasureTheory.eq_of_tendsto_log_norm_planarProduct_bot`: deterministic 2D Ruelle–Oseledets
  filtration.
- `MeasureTheory.oseledetsStableDir`, `MeasureTheory.oseledetsUnstableDir`,
  `MeasureTheory.oseledetsStableDir_congr_orbit`, `MeasureTheory.oseledetsStableDir_semiconj`,
  `MeasureTheory.oseledetsStableDir_bilateralShift`, `MeasureTheory.measurable_oseledetsStableDir`,
  `MeasureTheory.aemeasurable_oseledetsStableDir`, `MeasureTheory.measurable_oseledetsUnstableDir`,
  `MeasureTheory.aemeasurable_oseledetsUnstableDir`, `MeasureTheory.ae_oseledets_regular_set`,
  `MeasureTheory.ae_oseledetsStableDir_equivariant`,
  `MeasureTheory.ae_oseledetsUnstableDir_equivariant`,
  `MeasureTheory.ae_oseledetsStableDir_ne_oseledetsUnstableDir`,
  `MeasureTheory.ae_isCompl_oseledets_submodules`, `MeasureTheory.ae_tendsto_oseledets_forward`,
  `MeasureTheory.ae_tendsto_oseledets_backward`, `MeasureTheory.ae_tendsto_oseledets_bidirectional`:
  measurable Oseledets splitting.
- `MeasureTheory.boolNotMeasurableEquiv`, `MeasureTheory.hyperbolicBoolCocycle`,
  `MeasureTheory.exists_nontrivial_two_dim_oseledets_witnesses`: nontrivial hyperbolic and identity
  witnesses.

## References

* Martin Andersson, Pablo D. Carrasco, Radu Saghin, *Non-uniformly hyperbolic endomorphisms*,
  arXiv:2206.08295 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace LinearAlgebra.Projectivization Matrix

namespace MeasureTheory

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Deterministic two-dimensional Ruelle–Oseledets lemma -/

section DeterministicPlanarOseledets

/-- Recursive left-product `P_0 = id`, `P_{n+1} = M_n ∘ P_n` of `M : ℕ → V ≃L[ℝ] V`. -/
@[expose] def planarProduct {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ℕ → V ≃L[ℝ] V) : ℕ → V ≃L[ℝ] V
  | 0 => ContinuousLinearEquiv.refl ℝ V
  | n + 1 => (planarProduct M n).trans (M n)

/-- Definitional recursion expansion of `planarProduct`. -/
theorem planarProduct_def {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ℕ → V ≃L[ℝ] V) (n : ℕ) :
    planarProduct M n = Nat.rec (motive := fun _ ↦ V ≃L[ℝ] V)
      (ContinuousLinearEquiv.refl ℝ V) (fun k ih ↦ ih.trans (M k)) n := by
  induction n with | zero => rfl | succ k ih => rw [planarProduct, ih]

/-- At step `0`, `planarProduct M 0` is the identity equivalence. -/
@[simp, grind =]
theorem planarProduct_zero {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ℕ → V ≃L[ℝ] V) : planarProduct M 0 = ContinuousLinearEquiv.refl ℝ V := rfl

/-- One-step recursion `planarProduct M (n + 1) = (planarProduct M n).trans (M n)`. -/
@[simp, grind =]
theorem planarProduct_succ {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ℕ → V ≃L[ℝ] V) (n : ℕ) :
    planarProduct M (n + 1) = (planarProduct M n).trans (M n) := rfl

/-- Along `k ↦ A (T^[k] ω)`, `planarProduct` coincides with `linearEquivCocycle T A n ω`. -/
@[simp]
theorem planarProduct_orbit_eq_linearEquivCocycle {Ω V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (n : ℕ) (ω : Ω) :
    planarProduct (fun k ↦ A (T^[k] ω)) n = linearEquivCocycle T A n ω := by
  induction n with
  | zero => rfl
  | succ n ih => simp [planarProduct_succ, linearEquivCocycle_succ, ih]

private lemma tendsto_succ_div_nat {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ f (n + 1) / (n : ℝ)) atTop (𝓝 L) := by
  have h1 : Tendsto (fun n : ℕ ↦ f (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 L) :=
    hf.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hadd
    refine hadd.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; rw [add_div, div_self hn0]
  have hmul := h1.mul hratio; rw [mul_one] at hmul
  refine hmul.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  dsimp only; rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : ((n + 1 : ℕ) : ℝ) ≠ 0)]

private lemma veronese_dist_bounds {u w : E2} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hu0 : u ≠ 0) (hw0 : w ≠ 0) :
    |⟪u, Projectivization.e2Rot90 w⟫_ℝ| ≤
      dist (Projectivization.planarVeronese (Projectivization.mk ℝ u hu0))
        (Projectivization.planarVeronese (Projectivization.mk ℝ w hw0)) ∧
    dist (Projectivization.planarVeronese (Projectivization.mk ℝ u hu0))
      (Projectivization.planarVeronese (Projectivization.mk ℝ w hw0)) ≤
      2 * |⟪u, Projectivization.e2Rot90 w⟫_ℝ| := by
  set z₁ := Projectivization.planarVeronese (Projectivization.mk ℝ u hu0)
  set z₂ := Projectivization.planarVeronese (Projectivization.mk ℝ w hw0)
  have hsq := Projectivization.veronese_sq_dist_unit hu hw hu0 hw0
  constructor
  · have hd1 : (z₁.1 - z₂.1) ^ 2 ≤ dist z₁ z₂ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rw [Prod.dist_eq]; exact le_max_left _ _) 2
    have hd2 : (z₁.2 - z₂.2) ^ 2 ≤ dist z₁ z₂ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rw [Prod.dist_eq]; exact le_max_right _ _) 2
    have hs := Real.sqrt_le_sqrt (show |⟪u, Projectivization.e2Rot90 w⟫_ℝ| ^ 2 ≤ dist z₁ z₂ ^ 2 by
      rw [sq_abs]; nlinarith [sq_nonneg (dist z₁ z₂)])
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq dist_nonneg] at hs
  · rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    have hb : ∀ t : ℝ, t ^ 2 ≤ (2 * |⟪u, Projectivization.e2Rot90 w⟫_ℝ|) ^ 2 →
        |t| ≤ 2 * |⟪u, Projectivization.e2Rot90 w⟫_ℝ| := fun t ht ↦ by
      rw [← sq_abs] at ht
      have hs := Real.sqrt_le_sqrt ht
      rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by positivity)] at hs
    refine ⟨hb _ ?_, hb _ ?_⟩ <;>
      (rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (z₁.1 - z₂.1), sq_nonneg (z₁.2 - z₂.2)])

/-- In dimension two, when `n⁻¹ log ‖P_n‖ → λ⁺` and `-n⁻¹ log ‖P_n⁻¹‖ → λ⁻`, single-step inverse
temperedness `n⁻¹ log ‖M_n⁻¹‖ → 0` is equivalent to forward temperedness `n⁻¹ log ‖M_n‖ → 0`. -/
theorem tendsto_log_norm_symm_step_div_zero
    {M : ℕ → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)} {lamTop lamBot : ℝ}
    (hP_top : Tendsto
      (fun n : ℕ ↦ Real.log ‖(planarProduct M n :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ)) atTop (𝓝 lamTop))
    (hP_bot : Tendsto
      (fun n : ℕ ↦ -Real.log ‖((planarProduct M n).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ)) atTop (𝓝 lamBot)) :
    Tendsto
      (fun n : ℕ ↦ Real.log ‖((M n).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ)) atTop (𝓝 0) ↔
      Tendsto
        (fun n : ℕ ↦ Real.log ‖(M n :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ)) atTop (𝓝 0) := by
  have hdetP : Tendsto
      (fun n : ℕ ↦ Real.log |LinearMap.det (planarProduct M n : E2 →ₗ[ℝ] E2)| / (n : ℝ))
      atTop (𝓝 (lamTop + lamBot)) :=
    (hP_top.add hP_bot).congr fun n ↦ by
      rw [ContinuousLinearEquiv.log_abs_det_euclidean_fin_two (planarProduct M n), sub_eq_add_neg,
        add_div, neg_div]
  have hdetM : Tendsto
      (fun n : ℕ ↦ Real.log |LinearMap.det (M n : E2 →ₗ[ℝ] E2)| / (n : ℝ)) atTop (𝓝 0) := by
    have hdiff := (tendsto_succ_div_nat hdetP).sub hdetP; rw [sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    have hmul : LinearMap.det (planarProduct M (n + 1) : E2 →ₗ[ℝ] E2) =
        LinearMap.det (M n : E2 →ₗ[ℝ] E2) * LinearMap.det (planarProduct M n : E2 →ₗ[ℝ] E2) := by
      have hcomp : (planarProduct M (n + 1) : E2 →ₗ[ℝ] E2) =
          (M n : E2 →ₗ[ℝ] E2).comp (planarProduct M n : E2 →ₗ[ℝ] E2) := by ext x; rfl
      rw [hcomp, LinearMap.det_comp]
    rw [hmul, abs_mul, Real.log_mul (abs_ne_zero.mpr (M n).toLinearEquiv.isUnit_det'.ne_zero)
      (abs_ne_zero.mpr (planarProduct M n).toLinearEquiv.isUnit_det'.ne_zero),
      ← sub_div, add_sub_cancel_right]
  have hrel : ∀ n : ℕ, Real.log ‖((M n).symm : E2 →L[ℝ] E2)‖ / (n : ℝ) =
      Real.log ‖(M n : E2 →L[ℝ] E2)‖ / (n : ℝ) -
        Real.log |LinearMap.det (M n : E2 →ₗ[ℝ] E2)| / (n : ℝ) := fun n ↦ by
    have h := ContinuousLinearEquiv.log_abs_det_euclidean_fin_two (M n)
    rw [← sub_div]; congr 1; linarith
  exact ⟨fun hs ↦ (add_zero (0 : ℝ) ▸ hs.add hdetM).congr fun n ↦ by rw [hrel n, sub_add_cancel],
    fun hf ↦ (sub_zero (0 : ℝ) ▸ hf.sub hdetM).congr fun n ↦ (hrel n).symm⟩

/-- **Deterministic two-dimensional Ruelle–Oseledets lemma.** If `M : ℕ → E2 ≃L[ℝ] E2` satisfies
`n⁻¹ log ‖P_n‖ → λ⁺`, `-n⁻¹ log ‖P_n⁻¹‖ → λ⁻` with `λ⁻ < λ⁺`, and `n⁻¹ log ‖M_n‖ → 0`, then there
exists a unique projective line `p ∈ ℙ ℝ (EuclideanSpace ℝ (Fin 2))` such that
`planarMinSingDir (P_n) → p`, `n⁻¹ log ‖P_n v‖ → λ⁻` for `[v] = p`, and `n⁻¹ log ‖P_n v‖ → λ⁺` for
`[v] ≠ p`. -/
theorem existsUnique_planar_oseledets_line
    {M : ℕ → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)} {lamTop lamBot : ℝ}
    (hP_top : Tendsto
      (fun n : ℕ ↦ Real.log ‖(planarProduct M n :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ)) atTop (𝓝 lamTop))
    (hP_bot : Tendsto
      (fun n : ℕ ↦ -Real.log ‖((planarProduct M n).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ)) atTop (𝓝 lamBot))
    (hgap : lamBot < lamTop)
    (hM : Tendsto
      (fun n : ℕ ↦ Real.log ‖(M n :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ)) atTop (𝓝 0)) :
    ∃! p : ℙ ℝ (EuclideanSpace ℝ (Fin 2)),
      Tendsto
        (fun n : ℕ ↦ Projectivization.planarMinSingDir
          (planarProduct M n : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
        atTop (𝓝 p) ∧
      (∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
        Projectivization.mk ℝ v hv = p →
          Tendsto (fun n : ℕ ↦ Real.log ‖planarProduct M n v‖ / (n : ℝ)) atTop (𝓝 lamBot)) ∧
      (∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
        Projectivization.mk ℝ v hv ≠ p →
          Tendsto (fun n : ℕ ↦ Real.log ‖planarProduct M n v‖ / (n : ℝ)) atTop (𝓝 lamTop)) := by
  set P := planarProduct M
  let u : ℕ → E2 := fun n ↦ Projectivization.planarMinUnitVec (P n : E2 →L[ℝ] E2)
  let pSeq : ℕ → ℙ ℝ E2 := fun n ↦ Projectivization.planarMinSingDir (P n : E2 →L[ℝ] E2)
  let z : ℕ → ℝ × ℝ := fun n ↦ Projectivization.planarVeronese (pSeq n)
  have hstep_rate : ∀ {ε : ℝ}, 0 < ε → ε < (lamTop - lamBot) / 4 →
      ∀ᶠ k : ℕ in atTop,
        dist (z k) (z (k + 1)) ≤ 2 * (Real.exp (lamBot - lamTop + 3 * ε)) ^ k := by
    intro ε hε _
    have hcomb := (hM.add hP_bot).sub (tendsto_succ_div_nat hP_top)
    refine (((tendsto_order.mp hcomb).2 (lamBot - lamTop + 3 * ε) (by linarith)).and
      (eventually_ge_atTop 1)).mono fun k ⟨hlt, hk1⟩ ↦ ?_
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    obtain ⟨hu_k, hPu_k, -⟩ := (P k).planar_svd
    obtain ⟨hu_k1, -, hpyth_k1⟩ := (P (k + 1)).planar_svd
    have hPk1_uk : ‖P (k + 1) (u k)‖ ≤
        ‖(M k : E2 →L[ℝ] E2)‖ * ‖((P k).symm : E2 →L[ℝ] E2)‖⁻¹ :=
      ((M k : E2 →L[ℝ] E2).le_opNorm (P k (u k))).trans_eq (by rw [hPu_k])
    have hsTop_pos : 0 < ‖(P (k + 1) : E2 →L[ℝ] E2)‖ := (P (k + 1)).norm_pos
    have hinner_le : |⟪u k, Projectivization.e2Rot90 (u (k + 1))⟫_ℝ| ≤
        ‖(M k : E2 →L[ℝ] E2)‖ * ‖((P k).symm : E2 →L[ℝ] E2)‖⁻¹ /
          ‖(P (k + 1) : E2 →L[ℝ] E2)‖ := by
      have hsq : ‖(P (k + 1) : E2 →L[ℝ] E2)‖ ^ 2 *
          ⟪u k, Projectivization.e2Rot90 (u (k + 1))⟫_ℝ ^ 2 ≤ ‖P (k + 1) (u k)‖ ^ 2 := by
        rw [hpyth_k1 (u k)]
        nlinarith [sq_nonneg (‖((P (k + 1)).symm : E2 →L[ℝ] E2)‖⁻¹ * ⟪u k, u (k + 1)⟫_ℝ)]
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsTop_pos.le, Real.sqrt_sq_eq_abs,
        Real.sqrt_sq (norm_nonneg _)] at h1
      exact (le_div_iff₀' hsTop_pos).mpr (h1.trans hPk1_uk)
    have hM_pos := (M k).norm_pos; have hPs_pos := (P k).symm.norm_pos
    have hexp : ‖(M k : E2 →L[ℝ] E2)‖ * ‖((P k).symm : E2 →L[ℝ] E2)‖⁻¹ /
        ‖(P (k + 1) : E2 →L[ℝ] E2)‖ ≤ (Real.exp (lamBot - lamTop + 3 * ε)) ^ k := by
      rw [← Real.exp_natCast_mul, mul_comm (k : ℝ)]
      refine (Real.exp_log (div_pos (mul_pos hM_pos (inv_pos.mpr hPs_pos)) hsTop_pos)).symm.trans_le
        (Real.exp_le_exp.mpr ?_)
      rw [Real.log_div (mul_pos hM_pos (inv_pos.mpr hPs_pos)).ne' hsTop_pos.ne',
        Real.log_mul hM_pos.ne' (inv_ne_zero hPs_pos.ne'), Real.log_inv]
      exact ((div_lt_iff₀ hk_pos).mp (by rwa [sub_div, add_div])).le
    have hv_dist : dist (z k) (z (k + 1)) ≤
        2 * |⟪u k, Projectivization.e2Rot90 (u (k + 1))⟫_ℝ| := by
      dsimp only [z, pSeq, u]
      rw [← Projectivization.mk_planarMinUnitVec (P k : E2 →L[ℝ] E2),
        ← Projectivization.mk_planarMinUnitVec (P (k + 1) : E2 →L[ℝ] E2)]
      exact (veronese_dist_bounds hu_k hu_k1 _ _).2
    exact hv_dist.trans (mul_le_mul_of_nonneg_left (hinner_le.trans hexp) zero_le_two)
  obtain ⟨p, hp_lim⟩ : ∃ p : ℙ ℝ E2, Tendsto pSeq atTop (𝓝 p) := by
    let ε₀ := (lamTop - lamBot) / 8
    have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hstep_rate hε₀ (by dsimp only [ε₀]; linarith))
    let r₀ := Real.exp (lamBot - lamTop + 3 * ε₀)
    have hr₀_lt : r₀ < 1 := Real.exp_lt_one_iff.mpr (by dsimp only [ε₀]; linarith)
    have hcauchy : CauchySeq (fun m : ℕ ↦ z (m + N₀)) :=
      cauchySeq_of_le_geometric r₀ (2 * r₀ ^ N₀) hr₀_lt fun m ↦ by
        have hstep : dist (z (m + N₀)) (z (m + N₀ + 1)) ≤ 2 * r₀ ^ (m + N₀) :=
          hN₀ (m + N₀) (Nat.le_add_left N₀ m)
        rw [Nat.add_right_comm]; exact hstep.trans_eq (by rw [pow_add]; ring)
    obtain ⟨zStar, hz_shift⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hz_lim : Tendsto z atTop (𝓝 zStar) := (tendsto_add_atTop_iff_nat N₀).mp hz_shift
    obtain ⟨p, hp_eq⟩ :=
      Projectivization.isClosedEmbedding_planarVeronese.isClosed_range.mem_of_tendsto
        hz_lim (Eventually.of_forall fun n ↦ ⟨pSeq n, rfl⟩)
    rw [← hp_eq] at hz_lim
    exact ⟨p,
      Projectivization.isClosedEmbedding_planarVeronese.isInducing.tendsto_nhds_iff.mpr hz_lim⟩
  obtain ⟨uStar, huStar_ne, huStar_norm, huStar_mk⟩ := Projectivization.exists_norm_eq_one_mk_eq p
  have hz_lim : Tendsto z atTop (𝓝 (Projectivization.planarVeronese p)) :=
    Projectivization.continuous_planarVeronese.continuousAt.tendsto.comp hp_lim
  have huStar_bot : Tendsto (fun n : ℕ ↦ Real.log ‖P n uStar‖ / (n : ℝ)) atTop (𝓝 lamBot) := by
    rw [tendsto_order]
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · refine ((tendsto_order.mp hP_bot).1 b hb |>.and (eventually_ge_atTop 1)).mono
        fun n ⟨hbn, hn1⟩ ↦ ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have h1 : 1 ≤ ‖((P n).symm : E2 →L[ℝ] E2)‖ * ‖P n uStar‖ :=
        calc (1 : ℝ) = ‖uStar‖ := huStar_norm.symm
          _ = ‖(P n).symm (P n uStar)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
          _ ≤ _ := ((P n).symm : E2 →L[ℝ] E2).le_opNorm _
      have hPn_pos : 0 < ‖P n uStar‖ := norm_pos_iff.mpr ((P n).map_ne_zero_iff.mpr huStar_ne)
      have hlog := Real.log_le_log zero_lt_one h1
      rw [Real.log_one, Real.log_mul (P n).symm.norm_pos.ne' hPn_pos.ne'] at hlog
      exact hbn.trans_le (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
    · let ε := min ((b - lamBot) / 8) ((lamTop - lamBot) / 8)
      have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hstep_rate hε_pos (lt_of_le_of_lt (min_le_right _ _) (by linarith)))
      let r := Real.exp (lamBot - lamTop + 3 * ε)
      have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by
        have := min_le_right ((b - lamBot) / 8) ((lamTop - lamBot) / 8); linarith)
      have htail : ∀ n ≥ N,
          dist (z n) (Projectivization.planarVeronese p) ≤ (2 / (1 - r)) * r ^ n := by
        intro n hn
        have hd := dist_le_of_le_geometric_of_tendsto r (2 * r ^ N) hr_lt
          (fun m ↦ by
            have hstep : dist (z (m + N)) (z (m + N + 1)) ≤ 2 * r ^ (m + N) :=
              hN (m + N) (Nat.le_add_left N m)
            rw [Nat.add_right_comm]; exact hstep.trans_eq (by rw [pow_add]; ring))
          ((tendsto_add_atTop_iff_nat N).mpr hz_lim) (n - N)
        rw [Nat.sub_add_cancel hn] at hd
        refine hd.trans_eq ?_
        have hpow : r ^ N * r ^ (n - N) = r ^ n := by rw [← pow_add, Nat.add_sub_cancel' hn]
        rw [mul_assoc, hpow, div_mul_eq_mul_div]
      let C : ℝ := 2 / (1 - r)
      have hconst_ev : ∀ᶠ n : ℕ in atTop,
          Real.log (1 + C ^ 2) / (2 * (n : ℝ)) < (b - lamBot) / 4 := by
        have h0 : Tendsto (fun n : ℕ ↦ (Real.log (1 + C ^ 2) / 2) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        exact (tendsto_order.mp h0).2 ((b - lamBot) / 4) (by linarith) |>.mono fun n hn ↦ by
          simpa [div_div] using hn
      refine (eventually_ge_atTop (max N 1) |>.and (((tendsto_order.mp hP_top).2 (lamTop + ε)
          (by linarith)).and (((tendsto_order.mp hP_bot).2 (lamBot + ε) (by linarith)).and
          hconst_ev))).mono fun n ⟨hnN, htn, hbn, hcn⟩ ↦ ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N 1).trans hnN)
      obtain ⟨hu_n, -, hpyth_n⟩ := (P n).planar_svd
      have hrot_le : |⟪uStar, Projectivization.e2Rot90 (u n)⟫_ℝ| ≤ C * r ^ n := by
        have h1 : |⟪uStar, Projectivization.e2Rot90 (u n)⟫_ℝ| ≤
            dist (Projectivization.planarVeronese p) (z n) := by
          dsimp only [z, pSeq, u]
          rw [← huStar_mk, ← Projectivization.mk_planarMinUnitVec (P n : E2 →L[ℝ] E2)]
          exact (veronese_dist_bounds huStar_norm hu_n _ _).1
        rw [dist_comm] at h1; exact h1.trans (htail n ((le_max_left N 1).trans hnN))
      have hsTop_le : ‖(P n : E2 →L[ℝ] E2)‖ ≤ Real.exp ((lamTop + ε) * (n : ℝ)) := by
        rw [← Real.exp_log (P n).norm_pos, Real.exp_le_exp]
        exact ((div_lt_iff₀ hn_pos).mp htn).le
      have hsBot_le : ‖((P n).symm : E2 →L[ℝ] E2)‖⁻¹ ≤ Real.exp ((lamBot + 4 * ε) * (n : ℝ)) := by
        rw [← Real.exp_log (inv_pos.mpr (P n).symm.norm_pos), Real.log_inv, Real.exp_le_exp]
        have hbn' := ((div_lt_iff₀ hn_pos).mp hbn).le; nlinarith
      have hterm2 : ‖(P n : E2 →L[ℝ] E2)‖ * |⟪uStar, Projectivization.e2Rot90 (u n)⟫_ℝ| ≤
          C * Real.exp ((lamBot + 4 * ε) * (n : ℝ)) :=
        (mul_le_mul hsTop_le hrot_le (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by
          dsimp only [r]; rw [← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]; congr 2; ring)
      have hsq_bound : ‖P n uStar‖ ^ 2 ≤
          (1 + C ^ 2) * (Real.exp ((lamBot + 4 * ε) * (n : ℝ))) ^ 2 := by
        rw [hpyth_n uStar]
        have hc2 : ⟪uStar, u n⟫_ℝ ^ 2 ≤ 1 := by
          have hcs : |⟪uStar, u n⟫_ℝ| ≤ 1 :=
            (abs_real_inner_le_norm _ _).trans_eq (by rw [huStar_norm, hu_n, mul_one])
          rw [← sq_abs]; nlinarith [abs_nonneg ⟪uStar, u n⟫_ℝ]
        have hs2 := pow_le_pow_left₀ (by positivity) hsBot_le 2
        have ht2 := pow_le_pow_left₀ (by positivity) hterm2 2
        rw [mul_pow, sq_abs, mul_pow] at ht2
        nlinarith [sq_nonneg ⟪uStar, u n⟫_ℝ, sq_nonneg ‖((P n).symm : E2 →L[ℝ] E2)‖⁻¹]
      have hPn_pos : 0 < ‖P n uStar‖ := norm_pos_iff.mpr ((P n).map_ne_zero_iff.mpr huStar_ne)
      have hlog_sq := Real.log_le_log (sq_pos_of_pos hPn_pos) hsq_bound
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_exp] at hlog_sq
      have hlog_sq' : 2 * Real.log ‖P n uStar‖ ≤
          Real.log (1 + C ^ 2) + 2 * ((lamBot + 4 * ε) * (n : ℝ)) := by
        simpa only [Nat.cast_ofNat] using hlog_sq
      have hdiv : Real.log ‖P n uStar‖ / (n : ℝ) ≤
          Real.log (1 + C ^ 2) / (2 * (n : ℝ)) + (lamBot + 4 * ε) := by
        rw [div_le_iff₀ hn_pos, add_mul]
        have hmul_c : Real.log (1 + C ^ 2) / (2 * (n : ℝ)) * (n : ℝ) =
            Real.log (1 + C ^ 2) / 2 := by field_simp [hn_pos.ne']
        linarith
      linarith [min_le_left ((b - lamBot) / 8) ((lamTop - lamBot) / 8)]
  have h_on_p : ∀ (v : E2) (hv : v ≠ 0), Projectivization.mk ℝ v hv = p →
      Tendsto (fun n : ℕ ↦ Real.log ‖P n v‖ / (n : ℝ)) atTop (𝓝 lamBot) := by
    intro v hv hvp
    rw [← huStar_mk, Projectivization.mk_eq_mk_iff' ℝ _ _ hv huStar_ne] at hvp
    obtain ⟨c, rfl⟩ := hvp
    have hc : c ≠ 0 := fun h0 ↦ hv (by simp [h0])
    have hadd := (tendsto_const_nhds (x := Real.log |c|) |>.div_atTop
      tendsto_natCast_atTop_atTop).add huStar_bot
    rw [zero_add] at hadd
    refine hadd.congr fun n ↦ ?_
    have hpu : ‖P n uStar‖ ≠ 0 := norm_ne_zero_iff.mpr ((P n).map_ne_zero_iff.mpr huStar_ne)
    rw [map_smul, norm_smul, Real.norm_eq_abs, Real.log_mul (abs_ne_zero.mpr hc) hpu, add_div]
  have h_off_p : ∀ (v : E2) (hv : v ≠ 0), Projectivization.mk ℝ v hv ≠ p →
      Tendsto (fun n : ℕ ↦ Real.log ‖P n v‖ / (n : ℝ)) atTop (𝓝 lamTop) := by
    intro v hv hv_ne
    let w : E2 := ‖v‖⁻¹ • v
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
    have hmk_w : Projectivization.mk ℝ w hw_ne = Projectivization.mk ℝ v hv :=
      (Projectivization.mk_eq_mk_iff' ℝ _ _ hw_ne hv).mpr ⟨‖v‖⁻¹, rfl⟩
    let d0 := dist (Projectivization.planarVeronese (Projectivization.mk ℝ w hw_ne))
      (Projectivization.planarVeronese p)
    have hd0_pos : 0 < d0 := dist_pos.mpr fun heq ↦
      hv_ne (hmk_w ▸ Function.LeftInverse.injective Projectivization.veroneseRetract_veronese heq)
    have hev_d : ∀ᶠ n : ℕ in atTop,
        d0 / 2 ≤ dist (Projectivization.planarVeronese (Projectivization.mk ℝ w hw_ne)) (z n) :=
      (Metric.tendsto_nhds.mp hz_lim (d0 / 2) (half_pos hd0_pos)).mono fun n hn ↦ by
        linarith [dist_triangle (Projectivization.planarVeronese (Projectivization.mk ℝ w hw_ne))
          (z n) (Projectivization.planarVeronese p)]
    have hlo_v : Tendsto (fun n : ℕ ↦ Real.log ‖v‖ / (n : ℝ) + (Real.log (d0 / 4) / (n : ℝ) +
        Real.log ‖(P n : E2 →L[ℝ] E2)‖ / (n : ℝ))) atTop (𝓝 (0 + (0 + lamTop))) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hP_top)
    have hhi : Tendsto (fun n : ℕ ↦ Real.log ‖v‖ / (n : ℝ) +
        Real.log ‖(P n : E2 →L[ℝ] E2)‖ / (n : ℝ)) atTop (𝓝 (0 + lamTop)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hP_top
    rw [zero_add, zero_add] at hlo_v; rw [zero_add] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_v hhi
      ((hev_d.and (eventually_ge_atTop 1)).mono fun n ⟨hdn, hn1⟩ ↦ ?_)
      (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      obtain ⟨hu_n, -, hpyth_n⟩ := (P n).planar_svd
      have hdist_le : dist (Projectivization.planarVeronese (Projectivization.mk ℝ w hw_ne)) (z n) ≤
          2 * |⟪w, Projectivization.e2Rot90 (u n)⟫_ℝ| := by
        dsimp only [z, pSeq, u]
        rw [← Projectivization.mk_planarMinUnitVec (P n : E2 →L[ℝ] E2)]
        exact (veronese_dist_bounds hw_norm hu_n _ _).2
      have hrot_ge : d0 / 4 ≤ |⟪w, Projectivization.e2Rot90 (u n)⟫_ℝ| := by linarith
      have hPn_pos := (P n).norm_pos
      have hPw_ge : (d0 / 4) * ‖(P n : E2 →L[ℝ] E2)‖ ≤ ‖P n w‖ := by
        have h1 : (‖(P n : E2 →L[ℝ] E2)‖ * |⟪w, Projectivization.e2Rot90 (u n)⟫_ℝ|) ^ 2 ≤
            ‖P n w‖ ^ 2 := by
          rw [hpyth_n w, mul_pow, sq_abs]
          nlinarith [sq_nonneg (‖((P n).symm : E2 →L[ℝ] E2)‖⁻¹ * ⟪w, u n⟫_ℝ)]
        have hs := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at hs
        linarith [mul_le_mul_of_nonneg_left hrot_ge hPn_pos.le]
      have hPv_ge : ‖v‖ * ((d0 / 4) * ‖(P n : E2 →L[ℝ] E2)‖) ≤ ‖P n v‖ := by
        have hv_eq : v = ‖v‖ • w := by
          dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
        conv_rhs => rw [hv_eq, map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le]
        exact mul_le_mul_of_nonneg_left hPw_ge hv_pos.le
      have hlog := Real.log_le_log (by positivity) hPv_ge
      rw [Real.log_mul hv_pos.ne' (by positivity),
        Real.log_mul (by positivity) hPn_pos.ne'] at hlog
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right hlog hn_pos.le
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hle : ‖P n v‖ ≤ ‖v‖ * ‖(P n : E2 →L[ℝ] E2)‖ := by
        rw [mul_comm]; exact (P n : E2 →L[ℝ] E2).le_opNorm v
      have hlog := Real.log_le_log (norm_pos_iff.mpr ((P n).map_ne_zero_iff.mpr hv)) hle
      rw [Real.log_mul hv_pos.ne' (P n).norm_pos.ne'] at hlog
      rw [← add_div]; exact div_le_div_of_nonneg_right hlog hn_pos.le
  refine ⟨p, ⟨hp_lim, h_on_p, h_off_p⟩, fun q ⟨_, hq_on, _⟩ ↦ ?_⟩
  by_contra hqp
  exact hgap.ne (tendsto_nhds_unique (hq_on q.rep q.rep_ne_zero q.mk_rep)
    (h_off_p q.rep q.rep_ne_zero (by rwa [q.mk_rep])))

/-- Uniqueness of the contracting Oseledets line from `λ⁻` vector convergence: if `M` satisfies
the hypotheses of `existsUnique_planar_oseledets_line` and `v ≠ 0` has growth rate `λ⁻`, then
`[v]` equals the Veronese-retracted limit of `planarMinSingDir (planarProduct M n)`. -/
theorem eq_of_tendsto_log_norm_planarProduct_bot
    {M : ℕ → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)} {lamTop lamBot : ℝ}
    (hP_top : Tendsto
      (fun n : ℕ ↦ Real.log ‖(planarProduct M n :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ)) atTop (𝓝 lamTop))
    (hP_bot : Tendsto
      (fun n : ℕ ↦ -Real.log ‖((planarProduct M n).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ)) atTop (𝓝 lamBot))
    (hgap : lamBot < lamTop)
    (hM : Tendsto
      (fun n : ℕ ↦ Real.log ‖(M n :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ)) atTop (𝓝 0))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hv_lim : Tendsto (fun n : ℕ ↦ Real.log ‖planarProduct M n v‖ / (n : ℝ)) atTop (𝓝 lamBot)) :
    Projectivization.mk ℝ v hv =
      Projectivization.veroneseRetract
        (limUnder atTop fun n : ℕ ↦
          Projectivization.planarVeronese
            (Projectivization.planarMinSingDir
              (planarProduct M n :
                EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨p, ⟨hp_lim, _, hp_off⟩, _⟩ := existsUnique_planar_oseledets_line hP_top hP_bot hgap hM
  have hv_lim_ver : Tendsto (fun n : ℕ ↦ Projectivization.planarVeronese
      (Projectivization.planarMinSingDir (planarProduct M n : E2 →L[ℝ] E2)))
      atTop (𝓝 (Projectivization.planarVeronese p)) :=
    Projectivization.continuous_planarVeronese.continuousAt.tendsto.comp hp_lim
  rw [hv_lim_ver.limUnder_eq, Projectivization.veroneseRetract_veronese]
  by_contra hne
  exact hgap.ne (tendsto_nhds_unique hv_lim (hp_off v hv hne))

end DeterministicPlanarOseledets

/-! ### 2. Measurable two-dimensional Oseledets splitting -/

section MeasurableOseledetsSplitting

/-- Oseledets stable (contracting) projective direction `E⁻(ω) ∈ ℙ ℝ (EuclideanSpace ℝ (Fin 2))`
defined via the Veronese limit of `planarMinSingDir (linearEquivCocycle T A n ω)`. -/
@[expose] noncomputable def oseledetsStableDir {Ω : Type*} (T : Ω → Ω)
    (A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    ℙ ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Projectivization.veroneseRetract
    (limUnder atTop fun n : ℕ ↦ Projectivization.planarVeronese (Projectivization.planarMinSingDir
      (linearEquivCocycle T A n ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))))

/-- Definitional expansion of `oseledetsStableDir`. -/
theorem oseledetsStableDir_def {Ω : Type*} (T : Ω → Ω)
    (A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    oseledetsStableDir T A ω =
      Projectivization.veroneseRetract
        (limUnder atTop fun n : ℕ ↦
          Projectivization.planarVeronese (Projectivization.planarMinSingDir
            (linearEquivCocycle T A n ω :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))) := rfl

/-- Oseledets unstable (expanding) projective direction `E⁺(ω) = E⁻_{T⁻¹, A_inv}(ω)`. -/
@[expose] noncomputable def oseledetsUnstableDir {Ω : Type*} [MeasurableSpace Ω] (T : Ω ≃ᵐ Ω)
    (A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    ℙ ℝ (EuclideanSpace ℝ (Fin 2)) :=
  oseledetsStableDir T.symm (invCocycle T A) ω

/-- Definitional expansion of `oseledetsUnstableDir`. -/
theorem oseledetsUnstableDir_def {Ω : Type*} [MeasurableSpace Ω] (T : Ω ≃ᵐ Ω)
    (A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    oseledetsUnstableDir T A ω = oseledetsStableDir T.symm (invCocycle T A) ω := rfl

/-- Time-reversal symmetry of Oseledets projective directions. -/
@[simp, grind =]
theorem oseledetsUnstableDir_invCocycle {Ω : Type*} [MeasurableSpace Ω] (T : Ω ≃ᵐ Ω)
    (A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    oseledetsUnstableDir T.symm (invCocycle T A) ω = oseledetsStableDir T A ω := by
  simp [oseledetsUnstableDir_def, invCocycle_invCocycle]

/-- Forward-orbit invariance: `oseledetsStableDir T A ω` depends solely on `k ↦ A (T^[k] ω)`. -/
theorem oseledetsStableDir_congr_orbit {Ω₁ Ω₂ : Type*}
    {T₁ : Ω₁ → Ω₁} {A₁ : Ω₁ → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)} {ω₁ : Ω₁}
    {T₂ : Ω₂ → Ω₂} {A₂ : Ω₂ → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)} {ω₂ : Ω₂}
    (horb : ∀ k : ℕ, A₁ (T₁^[k] ω₁) = A₂ (T₂^[k] ω₂)) :
    oseledetsStableDir T₁ A₁ ω₁ = oseledetsStableDir T₂ A₂ ω₂ := by
  have horb' : (fun k ↦ A₁ (T₁^[k] ω₁)) = fun k ↦ A₂ (T₂^[k] ω₂) := funext horb
  simp only [oseledetsStableDir_def, ← planarProduct_orbit_eq_linearEquivCocycle, horb']

/-- Factor semiconjugacy invariance of `oseledetsStableDir`. -/
theorem oseledetsStableDir_semiconj {Ω₁ Ω₂ : Type*}
    {π : Ω₁ → Ω₂} {T₁ : Ω₁ → Ω₁} {T₂ : Ω₂ → Ω₂} (hπ : Semiconj π T₁ T₂)
    (A : Ω₂ → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (ω : Ω₁) :
    oseledetsStableDir T₁ (A ∘ π) ω = oseledetsStableDir T₂ A (π ω) :=
  oseledetsStableDir_congr_orbit fun k ↦ by rw [Function.comp_apply, hπ.iterate_right k ω]

/-- Rokhlin natural-extension invariance of `oseledetsStableDir` on `BilateralExtension f`. -/
theorem oseledetsStableDir_bilateralShift {X : Type*} (f : X → X)
    (A : X → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (x : BilateralExtension f) :
    oseledetsStableDir (bilateralShift f) (A ∘ bilateralProj f 0) x =
      oseledetsStableDir f A (bilateralProj f 0 x) :=
  oseledetsStableDir_semiconj (bilateralProj_semiconj f 0) A x

/-- Almost-everywhere measurability of `oseledetsStableDir T A`. -/
theorem aemeasurable_oseledetsStableDir {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : QuasiMeasurePreserving T μ μ)
    {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : AEStronglyMeasurable
      (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) μ) :
    AEMeasurable (oseledetsStableDir T A) μ := by
  let g : ℕ → Ω → ℝ × ℝ := fun n ω ↦
    Projectivization.planarVeronese (Projectivization.planarMinSingDir (operatorCocycle T A n ω))
  have hg_aesm : ∀ n : ℕ, AEStronglyMeasurable (g n) μ := fun n ↦
    (Projectivization.continuous_planarVeronese.measurable.comp_aemeasurable
      (Projectivization.aemeasurable_planarMinSingDir
        (hA.operatorCocycle hT n))).aestronglyMeasurable
  let g' : ℕ → Ω → ℝ × ℝ := fun n ↦ (hg_aesm n).mk (g n)
  have hlim_sm : StronglyMeasurable (fun ω ↦ limUnder atTop (fun n ↦ g' n ω)) :=
    StronglyMeasurable.limUnder fun n ↦ (hg_aesm n).stronglyMeasurable_mk
  have hae_eq : (fun ω ↦ limUnder atTop (fun n ↦ g n ω)) =ᵐ[μ]
      fun ω ↦ limUnder atTop (fun n ↦ g' n ω) := by
    filter_upwards [ae_all_iff.mpr fun n ↦ (hg_aesm n).ae_eq_mk] with ω hω
    rw [show (fun n ↦ g n ω) = fun n ↦ g' n ω from funext hω]
  exact Projectivization.measurable_veroneseRetract.comp_aemeasurable
    (hlim_sm.measurable.aemeasurable.congr hae_eq.symm)

/-- Borel measurability of `oseledetsStableDir T A`. -/
theorem measurable_oseledetsStableDir {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω}
    (hT : Measurable T)
    {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : StronglyMeasurable
      (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))) :
    Measurable (oseledetsStableDir T A) := by
  let g : ℕ → Ω → ℝ × ℝ := fun n ω ↦
    Projectivization.planarVeronese (Projectivization.planarMinSingDir (operatorCocycle T A n ω))
  have hg_sm : ∀ n : ℕ, StronglyMeasurable (g n) := fun n ↦ by
    have haesm : AEStronglyMeasurable (g n) Measure.count :=
      (Projectivization.continuous_planarVeronese.measurable.comp_aemeasurable
        (Projectivization.aemeasurable_planarMinSingDir
          (hA.operatorCocycle hT n).aestronglyMeasurable)).aestronglyMeasurable
    rw [show g n = haesm.mk (g n) from funext (Measure.ae_count_iff.mp haesm.ae_eq_mk)]
    exact haesm.stronglyMeasurable_mk
  exact Projectivization.measurable_veroneseRetract.comp
    (StronglyMeasurable.limUnder hg_sm).measurable

/-- Almost-everywhere measurability of `oseledetsUnstableDir T A`. -/
theorem aemeasurable_oseledetsUnstableDir {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω ≃ᵐ Ω} (hT : QuasiMeasurePreserving T.symm μ μ)
    {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : AEStronglyMeasurable
      (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) μ) :
    AEMeasurable (oseledetsUnstableDir T A) μ :=
  aemeasurable_oseledetsStableDir hT
    ((aestronglyMeasurable_symm_euclidean_fin_two hA).comp_quasiMeasurePreserving hT)

/-- Borel measurability of `oseledetsUnstableDir T A`. -/
theorem measurable_oseledetsUnstableDir {Ω : Type*} [MeasurableSpace Ω] (T : Ω ≃ᵐ Ω)
    {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : StronglyMeasurable
      (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))) :
    Measurable (oseledetsUnstableDir T A) := by
  have hsymm_aesm : AEStronglyMeasurable (fun ω ↦ ((A ω).symm : E2 →L[ℝ] E2)) Measure.count :=
    aestronglyMeasurable_symm_euclidean_fin_two hA.aestronglyMeasurable
  have hsymm_sm : StronglyMeasurable (fun ω ↦ ((A ω).symm : E2 →L[ℝ] E2)) := by
    rw [show (fun ω ↦ ((A ω).symm : E2 →L[ℝ] E2)) = hsymm_aesm.mk _ from
      funext (Measure.ae_count_iff.mp hsymm_aesm.ae_eq_mk)]
    exact hsymm_aesm.stronglyMeasurable_mk
  exact measurable_oseledetsStableDir T.symm.measurable (hsymm_sm.comp_measurable T.symm.measurable)

private lemma ae_tendsto_comp_iterate_div_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f (T^[n] ω) / (n : ℝ)) atTop (𝓝 0) := by
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hf] with ω havg
  have hsum : Tendsto (fun n : ℕ ↦ birkhoffSum T f n ω / (n : ℝ)) atTop
      (𝓝 (μ[f | MeasurableSpace.invariants T] ω)) :=
    havg.congr fun n ↦ by simp [birkhoffAverage, smul_eq_mul, div_eq_inv_mul]
  have hdiff := (tendsto_succ_div_nat hsum).sub hsum; rw [sub_self] at hdiff
  exact hdiff.congr fun n ↦ by rw [birkhoffSum_succ_apply, add_div, add_sub_cancel_left]

private def zpowMeasEquiv {Ω : Type*} [MeasurableSpace Ω] (T : Ω ≃ᵐ Ω) : ℤ → Ω → Ω
  | Int.ofNat n => (T : Ω → Ω)^[n]
  | Int.negSucc m => (T.symm : Ω → Ω)^[m + 1]

private lemma exists_measurableSet_invariant_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω) :
    ∃ Ω_reg : Set Ω, MeasurableSet Ω_reg ∧ (∀ ω : Ω, T ω ∈ Ω_reg ↔ ω ∈ Ω_reg) ∧
      μ Ω_regᶜ = 0 ∧ ∀ ω ∈ Ω_reg, P ω := by
  let N₀ : Set Ω := toMeasurable μ {ω | ¬ P ω}
  have hN₀_meas : MeasurableSet N₀ := measurableSet_toMeasurable μ _
  have hN₀_null : μ N₀ = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hP
  have hmp : ∀ k : ℤ, MeasurePreserving (zpowMeasEquiv T k) μ μ := fun k ↦ by
    cases k with | ofNat n => exact hT.iterate n | negSucc m => exact (hT.symm T).iterate (m + 1)
  have hstep : ∀ k : ℤ, ∀ ω : Ω, zpowMeasEquiv T k (T ω) = zpowMeasEquiv T (k + 1) ω := by
    intro k ω; cases k with
    | ofNat n => exact (Function.iterate_succ_apply (T : Ω → Ω) n ω).symm
    | negSucc m => cases m with
      | zero => change T.symm (T ω) = ω; simp
      | succ m =>
        rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
        change (T.symm : Ω → Ω)^[m + 2] (T ω) = (T.symm : Ω → Ω)^[m + 1] ω
        rw [Function.iterate_succ_apply (T.symm : Ω → Ω) (m + 1) (T ω), T.symm_apply_apply]
  let N : Set Ω := ⋃ k : ℤ, zpowMeasEquiv T k ⁻¹' N₀
  have hN_meas : MeasurableSet N :=
    MeasurableSet.iUnion fun k ↦ hN₀_meas.preimage (hmp k).measurable
  have hN_null : μ N = 0 := measure_iUnion_null fun k ↦ by
    rw [(hmp k).measure_preimage hN₀_meas.nullMeasurableSet, hN₀_null]
  have hN_inv : ∀ ω : Ω, T ω ∈ N ↔ ω ∈ N := fun ω ↦ by
    simp only [N, Set.mem_iUnion, Set.mem_preimage, hstep _ ω]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k - 1, by simpa using hk⟩⟩
  refine ⟨Nᶜ, hN_meas.compl, fun ω ↦ not_congr (hN_inv ω), by rwa [compl_compl], fun ω hω ↦ ?_⟩
  by_contra hnot
  exact hω (Set.mem_iUnion.mpr ⟨0, subset_toMeasurable μ {ω | ¬ P ω} hnot⟩)

private lemma isCompl_submodule_of_ne {p q : ℙ ℝ E2} (hpq : p ≠ q) :
    IsCompl p.submodule q.submodule := by
  have hdisj : Disjoint p.submodule q.submodule := by
    rw [disjoint_iff, eq_bot_iff]; intro x ⟨hxp, hxq⟩
    have hxp' : x ∈ ℝ ∙ p.rep := by rwa [← Projectivization.submodule_eq]
    have hxq' : x ∈ ℝ ∙ q.rep := by rwa [← Projectivization.submodule_eq]
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxp'
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxq'
    by_cases ha : a = 0
    · simp [ha]
    · exfalso; apply hpq
      rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff' ℝ _ _ p.rep_ne_zero q.rep_ne_zero]
      exact ⟨a⁻¹ * b, by rw [mul_smul, hb, inv_smul_smul₀ ha]⟩
  have hcodisj : Codisjoint p.submodule q.submodule := by
    rw [codisjoint_iff]; refine Submodule.eq_top_of_finrank_eq ?_
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq p.submodule q.submodule
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, Projectivization.finrank_submodule,
      Projectivization.finrank_submodule] at hadd
    simpa [finrank_euclideanSpace_fin] using hadd
  exact ⟨hdisj, hcodisj⟩

private lemma oseledets_at_point {Ω : Type*} {T : Ω → Ω} {A : Ω → E2 ≃L[ℝ] E2}
    {lamTop lamBot : ℝ} {ω : Ω} (hgap : lamBot < lamTop)
    (hnorm : Tendsto (fun n : ℕ ↦ Real.log ‖operatorCocycle T A n ω‖ / (n : ℝ)) atTop (𝓝 lamTop))
    (hconorm : Tendsto
      (fun n : ℕ ↦ -Real.log ‖((linearEquivCocycle T A n ω).symm : E2 →L[ℝ] E2)‖ / (n : ℝ))
      atTop (𝓝 lamBot))
    (hstep : Tendsto (fun n : ℕ ↦ Real.log ‖(A (T^[n] ω) : E2 →L[ℝ] E2)‖ / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Projectivization.planarMinSingDir
        (linearEquivCocycle T A n ω : E2 →L[ℝ] E2)) atTop (𝓝 (oseledetsStableDir T A ω)) ∧
    (∀ (v : E2) (hv : v ≠ 0), Projectivization.mk ℝ v hv = oseledetsStableDir T A ω →
      Tendsto (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T A n ω v‖ / (n : ℝ)) atTop (𝓝 lamBot)) ∧
    (∀ (v : E2) (hv : v ≠ 0), Projectivization.mk ℝ v hv ≠ oseledetsStableDir T A ω →
      Tendsto (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T A n ω v‖ / (n : ℝ))
        atTop (𝓝 lamTop)) := by
  have hP_top : Tendsto
      (fun n : ℕ ↦ Real.log ‖(planarProduct (fun k ↦ A (T^[k] ω)) n : E2 →L[ℝ] E2)‖ / (n : ℝ))
      atTop (𝓝 lamTop) := by
    simpa only [planarProduct_orbit_eq_linearEquivCocycle, ← operatorCocycle_def] using hnorm
  have hP_bot : Tendsto
      (fun n : ℕ ↦ -Real.log ‖((planarProduct (fun k ↦ A (T^[k] ω)) n).symm : E2 →L[ℝ] E2)‖ /
        (n : ℝ)) atTop (𝓝 lamBot) := by
    simpa only [planarProduct_orbit_eq_linearEquivCocycle] using hconorm
  obtain ⟨p₀, ⟨hp₀_lim, hp₀_on, hp₀_off⟩, _⟩ :=
    existsUnique_planar_oseledets_line hP_top hP_bot hgap hstep
  have hp₀_lim' : Tendsto (fun n : ℕ ↦ Projectivization.planarMinSingDir
      (linearEquivCocycle T A n ω : E2 →L[ℝ] E2)) atTop (𝓝 p₀) := by
    simpa only [planarProduct_orbit_eq_linearEquivCocycle] using hp₀_lim
  have hver : Tendsto (fun n : ℕ ↦ Projectivization.planarVeronese
      (Projectivization.planarMinSingDir (linearEquivCocycle T A n ω : E2 →L[ℝ] E2)))
      atTop (𝓝 (Projectivization.planarVeronese p₀)) :=
    Projectivization.continuous_planarVeronese.continuousAt.tendsto.comp hp₀_lim'
  rw [show oseledetsStableDir T A ω = p₀ by
    rw [oseledetsStableDir_def, hver.limUnder_eq, Projectivization.veroneseRetract_veronese]]
  refine ⟨hp₀_lim', fun v hv hvp ↦ ?_, fun v hv hvp ↦ ?_⟩
  · simpa only [planarProduct_orbit_eq_linearEquivCocycle] using hp₀_on v hv hvp
  · simpa only [planarProduct_orbit_eq_linearEquivCocycle] using hp₀_off v hv hvp

private lemma stableDir_equivariant_at_point {Ω : Type*} {T : Ω → Ω} {A : Ω → E2 ≃L[ℝ] E2}
    {lamTop lamBot : ℝ} {ω : Ω} (hgap : lamBot < lamTop)
    (h1 : Tendsto (fun n : ℕ ↦ Real.log ‖operatorCocycle T A n ω‖ / (n : ℝ)) atTop (𝓝 lamTop))
    (h2 : Tendsto
      (fun n : ℕ ↦ -Real.log ‖((linearEquivCocycle T A n ω).symm : E2 →L[ℝ] E2)‖ / (n : ℝ))
      atTop (𝓝 lamBot))
    (h3 : Tendsto (fun n : ℕ ↦ Real.log ‖(A (T^[n] ω) : E2 →L[ℝ] E2)‖ / (n : ℝ)) atTop (𝓝 0))
    (h4 : Tendsto (fun n : ℕ ↦ Real.log ‖operatorCocycle T A n (T ω)‖ / (n : ℝ)) atTop (𝓝 lamTop))
    (h5 : Tendsto
      (fun n : ℕ ↦ -Real.log ‖((linearEquivCocycle T A n (T ω)).symm : E2 →L[ℝ] E2)‖ / (n : ℝ))
      atTop (𝓝 lamBot))
    (h6 : Tendsto
      (fun n : ℕ ↦ Real.log ‖(A (T^[n] (T ω)) : E2 →L[ℝ] E2)‖ / (n : ℝ)) atTop (𝓝 0)) :
    Projectivization.map (A ω : E2 →ₗ[ℝ] E2) (A ω).injective (oseledetsStableDir T A ω) =
      oseledetsStableDir T A (T ω) := by
  set p := oseledetsStableDir T A ω
  have hv_bot := (oseledets_at_point hgap h1 h2 h3).2.1 p.rep p.rep_ne_zero p.mk_rep
  let w : E2 := A ω p.rep
  have hw : w ≠ 0 := (A ω).map_ne_zero_iff.mpr p.rep_ne_zero
  have hw_bot : Tendsto (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T A n (T ω) w‖ / (n : ℝ))
      atTop (𝓝 lamBot) :=
    (tendsto_succ_div_nat hv_bot).congr fun n ↦ by
      dsimp only [w]; rw [← ContinuousLinearEquiv.trans_apply, ← linearEquivCocycle_succ_right]
  have hmk_eq : Projectivization.mk ℝ w hw = oseledetsStableDir T A (T ω) := by
    by_contra hne
    exact hgap.ne (tendsto_nhds_unique hw_bot ((oseledets_at_point hgap h4 h5 h6).2.2 w hw hne))
  calc Projectivization.map (A ω : E2 →ₗ[ℝ] E2) (A ω).injective p
      = Projectivization.map (A ω : E2 →ₗ[ℝ] E2) (A ω).injective
          (Projectivization.mk ℝ p.rep p.rep_ne_zero) := by rw [p.mk_rep]
    _ = Projectivization.mk ℝ w hw := rfl
    _ = oseledetsStableDir T A (T ω) := hmk_eq

private def IsInitialOseledetsRegular {Ω : Type*} [MeasurableSpace Ω] (T : Ω ≃ᵐ Ω)
    (A : Ω → E2 ≃L[ℝ] E2) (μ : Measure Ω) (ω : Ω) : Prop :=
  Tendsto (fun n : ℕ ↦ Real.log ‖operatorCocycle T A n ω‖ / (n : ℝ)) atTop (𝓝 (chiTop T A μ ω)) ∧
  Tendsto (fun n : ℕ ↦ -Real.log ‖((linearEquivCocycle T A n ω).symm : E2 →L[ℝ] E2)‖ / (n : ℝ))
    atTop (𝓝 (chiBot T A μ ω)) ∧
  Tendsto (fun n : ℕ ↦ Real.log ‖(A ((T : Ω → Ω)^[n] ω) : E2 →L[ℝ] E2)‖ / (n : ℝ)) atTop (𝓝 0) ∧
  Tendsto (fun n : ℕ ↦ Real.log ‖operatorCocycle T.symm (invCocycle T A) n ω‖ / (n : ℝ))
    atTop (𝓝 (-chiBot T A μ ω)) ∧
  Tendsto (fun n : ℕ ↦
      -Real.log ‖((linearEquivCocycle T.symm (invCocycle T A) n ω).symm : E2 →L[ℝ] E2)‖ / (n : ℝ))
    atTop (𝓝 (-chiTop T A μ ω)) ∧
  Tendsto (fun n : ℕ ↦
      Real.log ‖(invCocycle T A ((T.symm : Ω → Ω)^[n] ω) : E2 →L[ℝ] E2)‖ / (n : ℝ)) atTop (𝓝 0) ∧
  chiBot T A μ ω ≤ chiTop T A μ ω

private lemma equivariant_on_initial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω ≃ᵐ Ω} {A : Ω → E2 ≃L[ℝ] E2} {ω : Ω}
    (hω : IsInitialOseledetsRegular T A μ ω) (hTω : IsInitialOseledetsRegular T A μ (T ω))
    (hgap : chiBot T A μ ω < chiTop T A μ ω) :
    Projectivization.map (A ω : E2 →ₗ[ℝ] E2) (A ω).injective (oseledetsStableDir T A ω) =
      oseledetsStableDir T A (T ω) ∧
    Projectivization.map (A ω : E2 →ₗ[ℝ] E2) (A ω).injective (oseledetsUnstableDir T A ω) =
      oseledetsUnstableDir T A (T ω) := by
  have hT1 := hTω.1; rw [chiTop_comp_apply] at hT1
  have hT2 := hTω.2.1; rw [chiBot_comp_apply] at hT2
  refine ⟨stableDir_equivariant_at_point hgap hω.1 hω.2.1 hω.2.2.1 hT1 hT2 hTω.2.2.1, ?_⟩
  have hT4 := hTω.2.2.2.1; rw [chiBot_comp_apply] at hT4
  have hT5 := hTω.2.2.2.2.1; rw [chiTop_comp_apply] at hT5
  have hinv_eq := stableDir_equivariant_at_point (T := T.symm) (A := invCocycle T A) (ω := T ω)
    (neg_lt_neg hgap) hT4 hT5 hTω.2.2.2.2.2.1
    (by simpa only [T.symm_apply_apply] using hω.2.2.2.1)
    (by simpa only [T.symm_apply_apply] using hω.2.2.2.2.1)
    (by simpa only [T.symm_apply_apply] using hω.2.2.2.2.2.1)
  simp only [T.symm_apply_apply, ← oseledetsUnstableDir_def] at hinv_eq
  set p := oseledetsUnstableDir T A (T ω)
  have hinv_rep : invCocycle T A (T ω) p.rep = (A ω).symm p.rep := by
    rw [invCocycle_def, T.symm_apply_apply]
  have hinv_mk : Projectivization.map (invCocycle T A (T ω) : E2 →ₗ[ℝ] E2)
      (invCocycle T A (T ω)).injective p =
      Projectivization.mk ℝ ((A ω).symm p.rep) ((A ω).symm.map_ne_zero_iff.mpr p.rep_ne_zero) := by
    conv_lhs => rw [← p.mk_rep]
    rw [Projectivization.map_mk]; congr 1
  rw [← hinv_eq, hinv_mk, Projectivization.map_mk]
  have hsimp : (A ω : E2 →ₗ[ℝ] E2) ((A ω).symm p.rep) = p.rep :=
    ContinuousLinearEquiv.apply_symm_apply (A ω) p.rep
  exact (show Projectivization.mk ℝ _ _ = Projectivization.mk ℝ p.rep p.rep_ne_zero by
    congr 1).trans p.mk_rep

section PlanarSplittingTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {T : Ω ≃ᵐ Ω} {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
  (hT : MeasurePreserving T μ μ)
  (hA : AEStronglyMeasurable
    (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) μ)
  (hint_A : Integrable
    (fun ω ↦ Real.log ‖(A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ)
  (hint_symm : Integrable
    (fun ω ↦
      Real.log ‖((A ω).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ)

include hT hA hint_A hint_symm

private lemma measure_oseledets_coincide_eq_zero {Ω₀ : Set Ω}
    (hΩ₀_meas : MeasurableSet Ω₀) (hΩ₀_inv : ∀ ω : Ω, T ω ∈ Ω₀ ↔ ω ∈ Ω₀)
    (hΩ₀_reg : ∀ ω ∈ Ω₀, IsInitialOseledetsRegular T A μ ω) :
    μ {ω ∈ Ω₀ | chiBot T A μ ω < chiTop T A μ ω ∧
      oseledetsStableDir T A ω = oseledetsUnstableDir T A ω} = 0 := by
  obtain ⟨hTs, hinvA, -, -⟩ := invCocycle_hypotheses hT hA hint_A hint_symm
  have hEm := aemeasurable_oseledetsStableDir hT.quasiMeasurePreserving hA
  have hEp := aemeasurable_oseledetsUnstableDir hTs.quasiMeasurePreserving hA
  have htop_meas : Measurable (chiTop T A μ) :=
    (measurable_invariants_topLyapunovExponent T A μ).mono (MeasurableSpace.invariants_le T) le_rfl
  have hbot_meas : Measurable (chiBot T A μ) :=
    (measurable_invariants_topLyapunovExponent T.symm (invCocycle T A) μ).neg.mono
      (MeasurableSpace.invariants_le T.symm) le_rfl
  let s : Set Ω := {ω ∈ Ω₀ | chiBot T A μ ω < chiTop T A μ ω}
  have hs_meas : MeasurableSet s := hΩ₀_meas.inter (measurableSet_lt hbot_meas htop_meas)
  let D : Set Ω := s ∩ {ω | oseledetsStableDir T A ω = oseledetsUnstableDir T A ω}
  have hD_nm : NullMeasurableSet D μ := by
    refine hs_meas.nullMeasurableSet.inter (NullMeasurableSet.congr
      (measurableSet_eq_fun hEm.measurable_mk hEp.measurable_mk).nullMeasurableSet ?_)
    filter_upwards [hEm.ae_eq_mk, hEp.ae_eq_mk] with ω hm hp
    rw [hm, hp]
  rw [show {ω ∈ Ω₀ | chiBot T A μ ω < chiTop T A μ ω ∧
      oseledetsStableDir T A ω = oseledetsUnstableDir T A ω} = D by
    ext ω; exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩]
  by_contra hD_ne
  let f : ℕ → Ω → ℝ := fun n ω ↦
    Real.log (Projectivization.rayleighNorm
      (operatorCocycle T.symm (invCocycle T A) n ω) (oseledetsUnstableDir T A ω)) / (n : ℝ)
  let g : Ω → ℝ := fun ω ↦ -chiTop T A μ ω
  have hed_aem : ∀ n : ℕ, AEMeasurable (fun ω ↦ edist (f n ω) (g ω)) μ := fun n ↦ by
    have hpair :=
      (hinvA.operatorCocycle hTs.quasiMeasurePreserving n).prodMk hEp.aestronglyMeasurable
    have hray :=
      (Projectivization.continuous_rayleighNorm.comp_aestronglyMeasurable hpair).aemeasurable
    exact ((Real.measurable_log.comp_aemeasurable hray).div_const _).edist
      htop_meas.neg.aemeasurable
  have hfg : ∀ᵐ ω ∂μ, ω ∈ s → Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (g ω)) := by
    refine Eventually.of_forall fun ω ⟨hω₀, hgap⟩ ↦ ?_
    have hr := hΩ₀_reg ω hω₀
    have hbwd := oseledets_at_point (neg_lt_neg hgap) hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1
    set v := (oseledetsUnstableDir T A ω).rep
    have hv : v ≠ 0 := (oseledetsUnstableDir T A ω).rep_ne_zero
    have hsub := (hbwd.2.1 v hv (oseledetsUnstableDir T A ω).mk_rep).sub
      (tendsto_const_nhds (x := Real.log ‖v‖) |>.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    dsimp only [f]
    have hray_eq : Projectivization.rayleighNorm (operatorCocycle T.symm (invCocycle T A) n ω)
        (oseledetsUnstableDir T A ω) =
        ‖linearEquivCocycle T.symm (invCocycle T A) n ω v‖ / ‖v‖ := by
      conv_lhs => rw [← (oseledetsUnstableDir T A ω).mk_rep]
      rw [Projectivization.rayleighNorm_mk, operatorCocycle_apply]
    have hnum_pos : 0 < ‖linearEquivCocycle T.symm (invCocycle T A) n ω v‖ :=
      norm_pos_iff.mpr ((linearEquivCocycle T.symm (invCocycle T A) n ω).map_ne_zero_iff.mpr hv)
    rw [hray_eq, Real.log_div hnum_pos.ne' (norm_pos_iff.mpr hv).ne', sub_div]
  have hε_pos : (0 : ℝ≥0∞) < μ D / 2 := by
    rw [div_eq_mul_inv]; exact ENNReal.mul_pos hD_ne (ENNReal.inv_ne_zero.mpr (by norm_num))
  obtain ⟨t, -, ht_nm, ht_le, hunif⟩ :=
    tendstoUniformlyOn_of_ae_tendsto_of_aemeasurable_edist hed_aem hs_meas.nullMeasurableSet
      (measure_ne_top μ s) hfg hε_pos
  let K : Set Ω := D \ t
  have hK_ne : μ K ≠ 0 := fun hK0 ↦ by
    have hsub : D ⊆ K ∪ t := fun ω hω ↦ by
      by_cases ht : ω ∈ t
      · exact Or.inr ht
      · exact Or.inl ⟨hω, ht⟩
    have hle : μ D ≤ μ D / 2 :=
      calc μ D ≤ μ (K ∪ t) := measure_mono hsub
        _ ≤ μ K + μ t := measure_union_le K t
        _ = μ t := by rw [hK0, zero_add]
        _ ≤ μ D / 2 := ht_le
    exact (ENNReal.half_lt_self hD_ne (measure_ne_top μ D)).not_ge hle
  obtain ⟨ω, hωK, hfreq⟩ : ∃ ω ∈ K, ∃ᶠ n : ℕ in atTop, (T : Ω → Ω)^[n] ω ∈ K := by
    have hae_rec := hT.conservative.ae_mem_imp_frequently_image_mem (hD_nm.diff ht_nm)
    by_contra hnot; push Not at hnot
    have hae_not : ∀ᵐ ω ∂μ, ω ∉ K := hae_rec.mono fun ω hω hmem ↦
      (Filter.not_frequently.mpr (hnot ω hmem)) (hω hmem)
    exact hK_ne (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae_not)
  obtain ⟨⟨⟨hω₀, hgap⟩, hEE⟩, -⟩ := hωK
  obtain ⟨v₀, hv₀_ne, hv₀_norm, hv₀_mk⟩ :=
    Projectivization.exists_norm_eq_one_mk_eq (oseledetsStableDir T A ω)
  have hωr := hΩ₀_reg ω hω₀
  have hv₀_bot := (oseledets_at_point hgap hωr.1 hωr.2.1 hωr.2.2.1).2.1 v₀ hv₀_ne hv₀_mk
  have horb_inv : ∀ n : ℕ, (T : Ω → Ω)^[n] ω ∈ Ω₀ ∧
      chiBot T A μ ((T : Ω → Ω)^[n] ω) < chiTop T A μ ((T : Ω → Ω)^[n] ω) ∧
      oseledetsStableDir T A ((T : Ω → Ω)^[n] ω) =
        oseledetsUnstableDir T A ((T : Ω → Ω)^[n] ω) ∧
      Projectivization.mk ℝ (linearEquivCocycle T A n ω v₀)
        ((linearEquivCocycle T A n ω).map_ne_zero_iff.mpr hv₀_ne) =
        oseledetsStableDir T A ((T : Ω → Ω)^[n] ω) := fun n ↦ by
    induction n with
    | zero => exact ⟨hω₀, hgap, hEE, hv₀_mk⟩
    | succ k ih =>
      have heq := equivariant_on_initial (hΩ₀_reg _ ih.1) (hΩ₀_reg _ ((hΩ₀_inv _).mpr ih.1)) ih.2.1
      rw [Function.iterate_succ_apply']
      refine ⟨(hΩ₀_inv _).mpr ih.1,
        by simp only [chiBot_comp_apply, chiTop_comp_apply]; exact ih.2.1,
        by rw [← heq.1, ← heq.2, ih.2.2.1], ?_⟩
      rw [← heq.1, ← ih.2.2.2]
      exact (Projectivization.map_mk (A ((T : Ω → Ω)^[k] ω) : E2 →ₗ[ℝ] E2)
        (A ((T : Ω → Ω)^[k] ω)).injective (linearEquivCocycle T A k ω v₀)
        ((linearEquivCocycle T A k ω).map_ne_zero_iff.mpr hv₀_ne)).symm
  have hf_bot : Tendsto (fun n : ℕ ↦ f n ((T : Ω → Ω)^[n] ω)) atTop (𝓝 (-chiBot T A μ ω)) := by
    refine hv₀_bot.neg.congr fun n ↦ ?_
    dsimp only [f]
    have hvn_mk := (horb_inv n).2.2.2.trans (horb_inv n).2.2.1
    have hray_eq : Projectivization.rayleighNorm
        (operatorCocycle T.symm (invCocycle T A) n ((T : Ω → Ω)^[n] ω))
        (oseledetsUnstableDir T A ((T : Ω → Ω)^[n] ω)) = 1 / ‖linearEquivCocycle T A n ω v₀‖ := by
      rw [← hvn_mk, Projectivization.rayleighNorm_mk, operatorCocycle_apply,
        linearEquivCocycle_invCocycle_iterate]
      change ‖(linearEquivCocycle T A n ω).symm (linearEquivCocycle T A n ω v₀)‖ / _ = _
      rw [ContinuousLinearEquiv.symm_apply_apply, hv₀_norm]
    rw [hray_eq, one_div, Real.log_inv, neg_div]
  have hK_sub : K ⊆ s \ t := fun y hy ↦ ⟨hy.1.1, hy.2⟩
  have hunif_K := Metric.tendstoUniformlyOn_iff.mp (hunif.mono hK_sub)
  have heq_neg : -chiBot T A μ ω = -chiTop T A μ ω := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨n, ⟨hn1, hn2⟩, hnK⟩ :=
      (((Metric.tendsto_nhds.mp hf_bot (ε / 2) (half_pos hε)).and
        (hunif_K (ε / 2) (half_pos hε))).and_frequently hfreq).exists
    have hg_eq : g ((T : Ω → Ω)^[n] ω) = -chiTop T A μ ω := by
      dsimp only [g]; congr 1
      clear hn1 hn2 hnK hfreq hunif_K hunif
      induction n with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', chiTop_comp_apply, ih]
    have hd1 : dist (-chiBot T A μ ω) (f n ((T : Ω → Ω)^[n] ω)) < ε / 2 := by rwa [dist_comm]
    have hd2 : dist (f n ((T : Ω → Ω)^[n] ω)) (-chiTop T A μ ω) < ε / 2 := by
      rw [dist_comm]; simpa only [hg_eq] using hn2 ((T : Ω → Ω)^[n] ω) hnK
    exact ((dist_triangle _ _ _).trans_lt (add_lt_add hd1 hd2)).le.trans_eq (add_halves ε)
  linarith

/-- **Oseledets full-measure completely `T`-invariant regular set.** Packages a measurable
`T`-invariant full-measure set `Ω_reg ⊆ Ω` on which norm/conorm convergence, `chiBot ≤ chiTop`,
and (whenever `chiBot ω < chiTop ω`) singular-direction convergence, cocycle equivariance,
transversality, direct-sum splitting, and bidirectional Lyapunov growth rates hold pointwise. -/
theorem ae_oseledets_regular_set :
    ∃ Ω_reg : Set Ω,
      MeasurableSet Ω_reg ∧
      (∀ ω : Ω, T ω ∈ Ω_reg ↔ ω ∈ Ω_reg) ∧
      μ Ω_regᶜ = 0 ∧
      ∀ ω ∈ Ω_reg,
        Tendsto (fun n : ℕ ↦ Real.log ‖operatorCocycle T A n ω‖ / (n : ℝ))
          atTop (𝓝 (chiTop T A μ ω)) ∧
        Tendsto
          (fun n : ℕ ↦ -Real.log ‖((linearEquivCocycle T A n ω).symm :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ))
          atTop (𝓝 (chiBot T A μ ω)) ∧
        chiBot T A μ ω ≤ chiTop T A μ ω ∧
        (chiBot T A μ ω < chiTop T A μ ω →
          Tendsto
            (fun n : ℕ ↦ Projectivization.planarMinSingDir
              (linearEquivCocycle T A n ω :
                EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
            atTop (𝓝 (oseledetsStableDir T A ω)) ∧
          Tendsto
            (fun n : ℕ ↦ Projectivization.planarMinSingDir
              (linearEquivCocycle T.symm (invCocycle T A) n ω :
                EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
            atTop (𝓝 (oseledetsUnstableDir T A ω)) ∧
          Projectivization.map
            (A ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
            (A ω).injective (oseledetsStableDir T A ω) = oseledetsStableDir T A (T ω) ∧
          Projectivization.map
            (A ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
            (A ω).injective (oseledetsUnstableDir T A ω) = oseledetsUnstableDir T A (T ω) ∧
          oseledetsStableDir T A ω ≠ oseledetsUnstableDir T A ω ∧
          IsCompl (oseledetsStableDir T A ω).submodule (oseledetsUnstableDir T A ω).submodule ∧
          (∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
            Projectivization.mk ℝ v hv = oseledetsStableDir T A ω →
              Tendsto (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T A n ω v‖ / (n : ℝ))
                atTop (𝓝 (chiBot T A μ ω))) ∧
          (∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
            Projectivization.mk ℝ v hv ≠ oseledetsStableDir T A ω →
              Tendsto (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T A n ω v‖ / (n : ℝ))
                atTop (𝓝 (chiTop T A μ ω))) ∧
          (∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
            Projectivization.mk ℝ v hv = oseledetsUnstableDir T A ω →
              Tendsto
                (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T.symm (invCocycle T A) n ω v‖ / (n : ℝ))
                atTop (𝓝 (-chiTop T A μ ω))) ∧
          (∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
            Projectivization.mk ℝ v hv ≠ oseledetsUnstableDir T A ω →
              Tendsto
                (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T.symm (invCocycle T A) n ω v‖ / (n : ℝ))
                atTop (𝓝 (-chiBot T A μ ω)))) := by
  obtain ⟨hTs, hinvA, hint_inv, hint_inv_s⟩ := invCocycle_hypotheses hT hA hint_A hint_symm
  have hinit_ae : ∀ᵐ ω ∂μ, IsInitialOseledetsRegular T A μ ω := by
    filter_upwards [ae_tendsto_log_norm_cocycle_div hT hA hint_A hint_symm,
      ae_tendsto_log_conorm_cocycle_div hT hA hint_A hint_symm,
      ae_tendsto_comp_iterate_div_zero hT hint_A,
      ae_tendsto_log_norm_cocycle_div hTs hinvA hint_inv hint_inv_s,
      ae_tendsto_log_conorm_cocycle_div hTs hinvA hint_inv hint_inv_s,
      ae_tendsto_comp_iterate_div_zero hTs hint_inv,
      chiBot_le_chiTop_ae hT hA hint_A hint_symm] with ω h1 h2 h3 h4 h5 h6 h7
    rw [chiTop_invCocycle] at h4; rw [chiBot_invCocycle] at h5
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨Ω₀, hΩ₀_meas, hΩ₀_inv, hΩ₀_null, hΩ₀_reg⟩ :=
    exists_measurableSet_invariant_of_ae hT hinit_ae
  have hcoinc_null := measure_oseledets_coincide_eq_zero hT hA hint_A hint_symm
    hΩ₀_meas hΩ₀_inv hΩ₀_reg
  have hB_ae : ∀ᵐ ω ∂μ, ω ∈ Ω₀ ∧ ¬ (chiBot T A μ ω < chiTop T A μ ω ∧
      oseledetsStableDir T A ω = oseledetsUnstableDir T A ω) := by
    have h2 : ∀ᵐ ω ∂μ, ¬ (ω ∈ Ω₀ ∧ chiBot T A μ ω < chiTop T A μ ω ∧
        oseledetsStableDir T A ω = oseledetsUnstableDir T A ω) :=
      ae_iff.mpr (by simpa only [not_not] using hcoinc_null)
    filter_upwards [mem_ae_iff.mpr hΩ₀_null, h2] with ω hω₁ hω₂
    exact ⟨hω₁, fun h ↦ hω₂ ⟨hω₁, h⟩⟩
  obtain ⟨Ω_reg, hΩ_meas, hΩ_inv, hΩ_null, hΩ_prop⟩ := exists_measurableSet_invariant_of_ae hT hB_ae
  refine ⟨Ω_reg, hΩ_meas, hΩ_inv, hΩ_null, fun ω hω ↦ ?_⟩
  obtain ⟨hω₀, hnot_coinc⟩ := hΩ_prop ω hω
  have hr := hΩ₀_reg ω hω₀
  refine ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2, fun hgap ↦ ?_⟩
  have hfwd := oseledets_at_point hgap hr.1 hr.2.1 hr.2.2.1
  have hbwd := oseledets_at_point (neg_lt_neg hgap) hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1
  have heqv := equivariant_on_initial hr (hΩ₀_reg (T ω) ((hΩ₀_inv ω).mpr hω₀)) hgap
  have hne : oseledetsStableDir T A ω ≠ oseledetsUnstableDir T A ω :=
    fun heq ↦ hnot_coinc ⟨hgap, heq⟩
  exact ⟨hfwd.1, hbwd.1, heqv.1, heqv.2, hne, isCompl_submodule_of_ne hne,
    hfwd.2.1, hfwd.2.2, hbwd.2.1, hbwd.2.2⟩

/-- Almost-everywhere cocycle equivariance of `oseledetsStableDir` on `{ω | chiBot < chiTop}`. -/
theorem ae_oseledetsStableDir_equivariant :
    ∀ᵐ ω ∂μ, chiBot T A μ ω < chiTop T A μ ω →
      Projectivization.map
        (A ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        (A ω).injective (oseledetsStableDir T A ω) = oseledetsStableDir T A (T ω) := by
  obtain ⟨Ω_reg, -, -, hΩ_null, hΩ_reg⟩ := ae_oseledets_regular_set hT hA hint_A hint_symm
  filter_upwards [mem_ae_iff.mpr hΩ_null] with ω hω hgap
  exact ((hΩ_reg ω hω).2.2.2 hgap).2.2.1

/-- Almost-everywhere cocycle equivariance of `oseledetsUnstableDir` on `{ω | chiBot < chiTop}`. -/
theorem ae_oseledetsUnstableDir_equivariant :
    ∀ᵐ ω ∂μ, chiBot T A μ ω < chiTop T A μ ω →
      Projectivization.map
        (A ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        (A ω).injective (oseledetsUnstableDir T A ω) = oseledetsUnstableDir T A (T ω) := by
  obtain ⟨Ω_reg, -, -, hΩ_null, hΩ_reg⟩ := ae_oseledets_regular_set hT hA hint_A hint_symm
  filter_upwards [mem_ae_iff.mpr hΩ_null] with ω hω hgap
  exact ((hΩ_reg ω hω).2.2.2 hgap).2.2.2.1

/-- Egorov–Poincaré transversality: `E⁻(ω) ≠ E⁺(ω)` `μ`-a.e. on `{ω | chiBot < chiTop}`. -/
theorem ae_oseledetsStableDir_ne_oseledetsUnstableDir :
    ∀ᵐ ω ∂μ, chiBot T A μ ω < chiTop T A μ ω →
      oseledetsStableDir T A ω ≠ oseledetsUnstableDir T A ω := by
  obtain ⟨Ω_reg, -, -, hΩ_null, hΩ_reg⟩ := ae_oseledets_regular_set hT hA hint_A hint_symm
  filter_upwards [mem_ae_iff.mpr hΩ_null] with ω hω hgap
  exact ((hΩ_reg ω hω).2.2.2 hgap).2.2.2.2.1

/-- Oseledets direct-sum splitting: `E⁻(ω)` and `E⁺(ω)` are complementary `μ`-a.e. on
`{ω | chiBot < chiTop}`. -/
theorem ae_isCompl_oseledets_submodules :
    ∀ᵐ ω ∂μ, chiBot T A μ ω < chiTop T A μ ω →
      IsCompl (oseledetsStableDir T A ω).submodule (oseledetsUnstableDir T A ω).submodule := by
  obtain ⟨Ω_reg, -, -, hΩ_null, hΩ_reg⟩ := ae_oseledets_regular_set hT hA hint_A hint_symm
  filter_upwards [mem_ae_iff.mpr hΩ_null] with ω hω hgap
  exact ((hΩ_reg ω hω).2.2.2 hgap).2.2.2.2.2.1

/-- Almost-everywhere forward Oseledets Lyapunov limits on `{ω | chiBot < chiTop}`. -/
theorem ae_tendsto_oseledets_forward :
    ∀ᵐ ω ∂μ, chiBot T A μ ω < chiTop T A μ ω →
      (∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
        Projectivization.mk ℝ v hv = oseledetsStableDir T A ω →
          Tendsto (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T A n ω v‖ / (n : ℝ))
            atTop (𝓝 (chiBot T A μ ω))) ∧
      (∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
        Projectivization.mk ℝ v hv ≠ oseledetsStableDir T A ω →
          Tendsto (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T A n ω v‖ / (n : ℝ))
            atTop (𝓝 (chiTop T A μ ω))) := by
  obtain ⟨Ω_reg, -, -, hΩ_null, hΩ_reg⟩ := ae_oseledets_regular_set hT hA hint_A hint_symm
  filter_upwards [mem_ae_iff.mpr hΩ_null] with ω hω hgap
  have h := (hΩ_reg ω hω).2.2.2 hgap
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Almost-everywhere backward Oseledets Lyapunov limits on `{ω | chiBot < chiTop}`. -/
theorem ae_tendsto_oseledets_backward :
    ∀ᵐ ω ∂μ, chiBot T A μ ω < chiTop T A μ ω →
      (∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
        Projectivization.mk ℝ v hv = oseledetsUnstableDir T A ω →
          Tendsto
            (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T.symm (invCocycle T A) n ω v‖ / (n : ℝ))
            atTop (𝓝 (-chiTop T A μ ω))) ∧
      (∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
        Projectivization.mk ℝ v hv ≠ oseledetsUnstableDir T A ω →
          Tendsto
            (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T.symm (invCocycle T A) n ω v‖ / (n : ℝ))
            atTop (𝓝 (-chiBot T A μ ω))) := by
  obtain ⟨Ω_reg, -, -, hΩ_null, hΩ_reg⟩ := ae_oseledets_regular_set hT hA hint_A hint_symm
  filter_upwards [mem_ae_iff.mpr hΩ_null] with ω hω hgap
  have h := (hΩ_reg ω hω).2.2.2 hgap
  exact ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Bidirectional three-case Oseledets Lyapunov dichotomy on `{ω | chiBot < chiTop}`. -/
theorem ae_tendsto_oseledets_bidirectional :
    ∀ᵐ ω ∂μ, chiBot T A μ ω < chiTop T A μ ω →
      ∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
        (Projectivization.mk ℝ v hv = oseledetsStableDir T A ω →
          Tendsto (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T A n ω v‖ / (n : ℝ))
            atTop (𝓝 (chiBot T A μ ω)) ∧
          Tendsto
            (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T.symm (invCocycle T A) n ω v‖ / (n : ℝ))
            atTop (𝓝 (-chiBot T A μ ω))) ∧
        (Projectivization.mk ℝ v hv = oseledetsUnstableDir T A ω →
          Tendsto (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T A n ω v‖ / (n : ℝ))
            atTop (𝓝 (chiTop T A μ ω)) ∧
          Tendsto
            (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T.symm (invCocycle T A) n ω v‖ / (n : ℝ))
            atTop (𝓝 (-chiTop T A μ ω))) ∧
        (Projectivization.mk ℝ v hv ≠ oseledetsStableDir T A ω →
          Projectivization.mk ℝ v hv ≠ oseledetsUnstableDir T A ω →
          Tendsto (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T A n ω v‖ / (n : ℝ))
            atTop (𝓝 (chiTop T A μ ω)) ∧
          Tendsto
            (fun n : ℕ ↦ Real.log ‖linearEquivCocycle T.symm (invCocycle T A) n ω v‖ / (n : ℝ))
            atTop (𝓝 (-chiBot T A μ ω))) := by
  obtain ⟨Ω_reg, -, -, hΩ_null, hΩ_reg⟩ := ae_oseledets_regular_set hT hA hint_A hint_symm
  filter_upwards [mem_ae_iff.mpr hΩ_null] with ω hω hgap
  obtain ⟨-, -, -, -, hne, -, hfb, hft, hbt, hbb⟩ := (hΩ_reg ω hω).2.2.2 hgap
  intro v hv
  exact ⟨fun h1 ↦ ⟨hfb v hv h1, hbb v hv (h1 ▸ hne)⟩,
    fun h2 ↦ ⟨hft v hv (h2 ▸ hne.symm), hbt v hv h2⟩,
    fun h1 h2 ↦ ⟨hft v hv h1, hbb v hv h2⟩⟩

end PlanarSplittingTheorems

end MeasurableOseledetsSplitting

/-! ### 3. Concrete `[Nontrivial]` positive and negative witnesses -/

section OseledetsWitnesses

/-- Boolean negation `(!·)` as a measurable equivalence `Bool ≃ᵐ Bool`. -/
@[expose] def boolNotMeasurableEquiv : Bool ≃ᵐ Bool where
  toFun := (!·)
  invFun := (!·)
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  measurable_toFun := .of_discrete
  measurable_invFun := .of_discrete

/-- Definitional expansion of `boolNotMeasurableEquiv`. -/
theorem boolNotMeasurableEquiv_def : (boolNotMeasurableEquiv : Bool → Bool) = (!·) := rfl

/-- Pointwise forward evaluation of `boolNotMeasurableEquiv`. -/
@[simp, grind =]
theorem boolNotMeasurableEquiv_apply (b : Bool) : boolNotMeasurableEquiv b = !b := rfl

/-- Pointwise inverse evaluation of `boolNotMeasurableEquiv`. -/
@[simp, grind =]
theorem boolNotMeasurableEquiv_symm_apply (b : Bool) : boolNotMeasurableEquiv.symm b = !b := rfl

/-- `boolNotMeasurableEquiv` preserves `uniformBoolMeasure`. -/
theorem measurePreserving_boolNotMeasurableEquiv :
    MeasurePreserving boolNotMeasurableEquiv uniformBoolMeasure uniformBoolMeasure :=
  measurePreserving_not_uniformBoolMeasure

/-- `boolNotMeasurableEquiv` is ergodic with respect to `uniformBoolMeasure`. -/
theorem ergodic_boolNotMeasurableEquiv : Ergodic boolNotMeasurableEquiv uniformBoolMeasure :=
  ergodic_not_uniformBoolMeasure

/-- Hyperbolic diagonal planar cocycle `b ↦ diag(2, 2⁻¹)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def hyperbolicBoolCocycle (_ : Bool) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 ![2 * x 0, 2⁻¹ * x 1]
      invFun := fun x ↦ WithLp.toLp 2 ![2⁻¹ * x 0, 2 * x 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Definitional expansion of `hyperbolicBoolCocycle`. -/
theorem hyperbolicBoolCocycle_def (b : Bool) :
    hyperbolicBoolCocycle b =
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * x 0, 2⁻¹ * x 1]
          invFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2⁻¹ * x 0, 2 * x 1]
          left_inv := fun x ↦ by ext i; fin_cases i <;> simp
          right_inv := fun x ↦ by ext i; fin_cases i <;> simp
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring } := rfl

/-- First coordinate of `hyperbolicBoolCocycle b x`. -/
@[simp, grind =]
theorem hyperbolicBoolCocycle_apply_zero (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicBoolCocycle b x 0 = 2 * x 0 := rfl

/-- Second coordinate of `hyperbolicBoolCocycle b x`. -/
@[simp, grind =]
theorem hyperbolicBoolCocycle_apply_one (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicBoolCocycle b x 1 = 2⁻¹ * x 1 := rfl

/-- First coordinate of `(hyperbolicBoolCocycle b).symm x`. -/
@[simp, grind =]
theorem hyperbolicBoolCocycle_symm_apply_zero (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    (hyperbolicBoolCocycle b).symm x 0 = 2⁻¹ * x 0 := rfl

/-- Second coordinate of `(hyperbolicBoolCocycle b).symm x`. -/
@[simp, grind =]
theorem hyperbolicBoolCocycle_symm_apply_one (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    (hyperbolicBoolCocycle b).symm x 1 = 2 * x 1 := rfl

private lemma e2_norm_sq_witness (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma ae_uniformBoolMeasure_forall {P : Bool → Prop}
    (h : ∀ᵐ b ∂uniformBoolMeasure, P b) : ∀ b : Bool, P b := fun b ↦ by
  by_contra hb
  have hle : (2 : ℝ≥0∞)⁻¹ ≤ 0 :=
    calc (2 : ℝ≥0∞)⁻¹ = uniformBoolMeasure {b} := (uniformBoolMeasure_singleton b).symm
      _ ≤ uniformBoolMeasure {x | ¬ P x} := measure_mono fun x hx ↦ by
          rw [Set.mem_singleton_iff.mp hx]; exact hb
      _ = 0 := ae_iff.mp h
  norm_num at hle

private lemma diag_iter_coords {T : Bool → Bool} {C : Bool → E2 ≃L[ℝ] E2} {a c : ℝ}
    (h0 : ∀ b x, C b x 0 = a * x 0) (h1 : ∀ b x, C b x 1 = c * x 1) (n : ℕ) (b : Bool) (x : E2) :
    linearEquivCocycle T C n b x 0 = a ^ n * x 0 ∧
    linearEquivCocycle T C n b x 1 = c ^ n * x 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [linearEquivCocycle_succ, ContinuousLinearEquiv.trans_apply, h0, h1, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

private lemma diag_symm_iter_coords {T : Bool → Bool} {C : Bool → E2 ≃L[ℝ] E2} {a c : ℝ}
    (h0 : ∀ b x, (C b).symm x 0 = a * x 0) (h1 : ∀ b x, (C b).symm x 1 = c * x 1)
    (n : ℕ) (b : Bool) :
    ∀ x : E2, (linearEquivCocycle T C n b).symm x 0 = a ^ n * x 0 ∧
      (linearEquivCocycle T C n b).symm x 1 = c ^ n * x 1 := by
  induction n with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [linearEquivCocycle_succ, ContinuousLinearEquiv.symm_trans_apply, (ih _).1, (ih _).2, h0, h1]
    exact ⟨by ring, by ring⟩

private lemma norm_diag_two_pow_gen (L : E2 ≃L[ℝ] E2) (n : ℕ) (a c : ℝ)
    (h0 : ∀ x : E2, L x 0 = a * x 0) (h1 : ∀ x : E2, L x 1 = c * x 1)
    (ha : a = 2 ^ n ∧ c = (2⁻¹ : ℝ) ^ n ∨ a = (2⁻¹ : ℝ) ^ n ∧ c = 2 ^ n) :
    ‖(L : E2 →L[ℝ] E2)‖ = 2 ^ n := by
  have hpow : ((2⁻¹ : ℝ) ^ n) ^ 2 ≤ (2 ^ n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) n) 2
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound (L : E2 →L[ℝ] E2) (by positivity) fun x ↦ ?_
    have hsq : ‖L x‖ ^ 2 ≤ (2 ^ n * ‖x‖) ^ 2 := by
      rw [e2_norm_sq_witness (L x), h0 x, h1 x, mul_pow, mul_pow, mul_pow, e2_norm_sq_witness x]
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hs
  · rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let e₀ : E2 := WithLp.toLp 2 ![1, 0]
      have he₀ : ‖e₀‖ = 1 := by
        nlinarith [norm_nonneg e₀, show ‖e₀‖ ^ 2 = 1 by rw [e2_norm_sq_witness]; simp [e₀]]
      have hLe₀ : ‖L e₀‖ = 2 ^ n := by
        nlinarith [norm_nonneg (L e₀), pow_pos (by norm_num : (0 : ℝ) < 2) n,
          show ‖L e₀‖ ^ 2 = (2 ^ n) ^ 2 by rw [e2_norm_sq_witness, h0 e₀, h1 e₀]; simp [e₀]]
      simpa [he₀, hLe₀] using (L : E2 →L[ℝ] E2).le_opNorm e₀
    · let e₁ : E2 := WithLp.toLp 2 ![0, 1]
      have he₁ : ‖e₁‖ = 1 := by
        nlinarith [norm_nonneg e₁, show ‖e₁‖ ^ 2 = 1 by rw [e2_norm_sq_witness]; simp [e₁]]
      have hLe₁ : ‖L e₁‖ = 2 ^ n := by
        nlinarith [norm_nonneg (L e₁), pow_pos (by norm_num : (0 : ℝ) < 2) n,
          show ‖L e₁‖ ^ 2 = (2 ^ n) ^ 2 by rw [e2_norm_sq_witness, h0 e₁, h1 e₁]; simp [e₁]]
      simpa [he₁, hLe₁] using (L : E2 →L[ℝ] E2).le_opNorm e₁

private lemma tendsto_log_two_pow_div :
    Tendsto (fun n : ℕ ↦ Real.log ((2 : ℝ) ^ n) / (n : ℝ)) atTop (𝓝 (Real.log 2)) := by
  refine tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  dsimp only; rw [Real.log_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma oseledetsStableDir_diag_bool {T : Bool → Bool} {C : Bool → E2 ≃L[ℝ] E2} {a c : ℝ}
    (h0 : ∀ b x, C b x 0 = a * x 0) (h1 : ∀ b x, C b x 1 = c * x 1)
    (hs0 : ∀ b x, (C b).symm x 0 = c * x 0) (hs1 : ∀ b x, (C b).symm x 1 = a * x 1)
    (ha : a = 2 ∧ c = 2⁻¹ ∨ a = 2⁻¹ ∧ c = 2) (b : Bool) {v : E2} (hv : v ≠ 0)
    (hv_norm : ∀ n : ℕ, ‖linearEquivCocycle T C n b v‖ = (2 ^ n)⁻¹) :
    oseledetsStableDir T C b = Projectivization.mk ℝ v hv := by
  have hgap : -Real.log 2 < Real.log 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hP_top : Tendsto (fun n : ℕ ↦ Real.log ‖(planarProduct (fun k ↦ C (T^[k] b)) n :
      E2 →L[ℝ] E2)‖ / (n : ℝ)) atTop (𝓝 (Real.log 2)) :=
    tendsto_log_two_pow_div.congr fun n ↦ by
      have hc := diag_iter_coords (T := T) h0 h1 n b
      rw [planarProduct_orbit_eq_linearEquivCocycle, norm_diag_two_pow_gen _ n _ _
        (fun x ↦ (hc x).1) (fun x ↦ (hc x).2)
        (by rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl ⟨rfl, rfl⟩;
          exact Or.inr ⟨rfl, rfl⟩])]
  have hP_bot : Tendsto (fun n : ℕ ↦ -Real.log ‖((planarProduct (fun k ↦ C (T^[k] b)) n).symm :
      E2 →L[ℝ] E2)‖ / (n : ℝ)) atTop (𝓝 (-Real.log 2)) :=
    tendsto_log_two_pow_div.neg.congr fun n ↦ by
      have hc := diag_symm_iter_coords (T := T) hs0 hs1 n b
      rw [planarProduct_orbit_eq_linearEquivCocycle, norm_diag_two_pow_gen _ n _ _
        (fun x ↦ (hc x).1) (fun x ↦ (hc x).2)
        (by rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr ⟨rfl, rfl⟩;
          exact Or.inl ⟨rfl, rfl⟩]), neg_div]
  have hM : Tendsto (fun n : ℕ ↦ Real.log ‖(C (T^[n] b) : E2 →L[ℝ] E2)‖ / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := Real.log 2) |>.div_atTop tendsto_natCast_atTop_atTop).congr fun n ↦ by
      have hnorm : ‖(C (T^[n] b) : E2 →L[ℝ] E2)‖ = 2 := by
        simpa using norm_diag_two_pow_gen (C (T^[n] b)) 1 a c (h0 _) (h1 _)
          (by rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl ⟨by norm_num, by norm_num⟩;
            exact Or.inr ⟨by norm_num, by norm_num⟩])
      rw [hnorm]
  have hv_lim : Tendsto (fun n : ℕ ↦
      Real.log ‖planarProduct (fun k ↦ C (T^[k] b)) n v‖ / (n : ℝ)) atTop (𝓝 (-Real.log 2)) :=
    tendsto_log_two_pow_div.neg.congr fun n ↦ by
      rw [planarProduct_orbit_eq_linearEquivCocycle, hv_norm n, Real.log_inv, neg_div]
  have heq := eq_of_tendsto_log_norm_planarProduct_bot hP_top hP_bot hgap hM hv hv_lim
  simpa only [planarProduct_orbit_eq_linearEquivCocycle, ← oseledetsStableDir_def] using heq.symm

/-- Top Lyapunov exponent of `hyperbolicBoolCocycle` equals `Real.log 2` everywhere on `Bool`. -/
theorem chiTop_hyperbolicBoolCocycle (b : Bool) :
    chiTop boolNotMeasurableEquiv hyperbolicBoolCocycle uniformBoolMeasure b = Real.log 2 := by
  have hae := ae_uniformBoolMeasure_forall
    (ae_tendsto_log_norm_cocycle_div measurePreserving_boolNotMeasurableEquiv
      (StronglyMeasurable.of_discrete (f := fun x : Bool ↦
        (hyperbolicBoolCocycle x : E2 →L[ℝ] E2))).aestronglyMeasurable
      Integrable.of_finite Integrable.of_finite) b
  refine tendsto_nhds_unique hae (tendsto_log_two_pow_div.congr fun n ↦ ?_)
  have hc := diag_iter_coords (T := boolNotMeasurableEquiv)
    hyperbolicBoolCocycle_apply_zero hyperbolicBoolCocycle_apply_one n b
  rw [operatorCocycle_def, norm_diag_two_pow_gen _ n _ _ (fun x ↦ (hc x).1) (fun x ↦ (hc x).2)
    (Or.inl ⟨rfl, rfl⟩)]

/-- Bottom Lyapunov exponent of `hyperbolicBoolCocycle` equals `-Real.log 2` everywhere on `Bool`.
-/
theorem chiBot_hyperbolicBoolCocycle (b : Bool) :
    chiBot boolNotMeasurableEquiv hyperbolicBoolCocycle uniformBoolMeasure b = -Real.log 2 := by
  have hae := ae_uniformBoolMeasure_forall
    (ae_tendsto_log_conorm_cocycle_div measurePreserving_boolNotMeasurableEquiv
      (StronglyMeasurable.of_discrete (f := fun x : Bool ↦
        (hyperbolicBoolCocycle x : E2 →L[ℝ] E2))).aestronglyMeasurable
      Integrable.of_finite Integrable.of_finite) b
  refine tendsto_nhds_unique hae (tendsto_log_two_pow_div.neg.congr fun n ↦ ?_)
  have hc := diag_symm_iter_coords (T := boolNotMeasurableEquiv)
    hyperbolicBoolCocycle_symm_apply_zero hyperbolicBoolCocycle_symm_apply_one n b
  rw [norm_diag_two_pow_gen _ n _ _ (fun x ↦ (hc x).1) (fun x ↦ (hc x).2) (Or.inr ⟨rfl, rfl⟩),
    neg_div]

/-- Stable Oseledets direction of `hyperbolicBoolCocycle` equals `[(0, 1)]` everywhere. -/
theorem oseledetsStableDir_hyperbolicBoolCocycle (b : Bool)
    (he₁ : (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    oseledetsStableDir boolNotMeasurableEquiv hyperbolicBoolCocycle b =
      Projectivization.mk ℝ (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) he₁ :=
  oseledetsStableDir_diag_bool hyperbolicBoolCocycle_apply_zero hyperbolicBoolCocycle_apply_one
    hyperbolicBoolCocycle_symm_apply_zero hyperbolicBoolCocycle_symm_apply_one
    (Or.inl ⟨rfl, rfl⟩) b he₁ fun n ↦ by
      set e₁ : E2 := WithLp.toLp 2 ![0, 1]
      set wn := linearEquivCocycle boolNotMeasurableEquiv hyperbolicBoolCocycle n b e₁
      have hc := diag_iter_coords (T := boolNotMeasurableEquiv)
        hyperbolicBoolCocycle_apply_zero hyperbolicBoolCocycle_apply_one n b e₁
      have hsq : ‖wn‖ ^ 2 = ((2 ^ n)⁻¹) ^ 2 := by
        rw [e2_norm_sq_witness, hc.1, hc.2]; simp [e₁, inv_pow]
      nlinarith [norm_nonneg wn, inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) n)]

/-- Unstable Oseledets direction of `hyperbolicBoolCocycle` equals `[(1, 0)]` everywhere. -/
theorem oseledetsUnstableDir_hyperbolicBoolCocycle (b : Bool)
    (he₀ : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    oseledetsUnstableDir boolNotMeasurableEquiv hyperbolicBoolCocycle b =
      Projectivization.mk ℝ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) he₀ := by
  have hinv0 : ∀ b' x, invCocycle boolNotMeasurableEquiv hyperbolicBoolCocycle b' x 0 =
      2⁻¹ * x 0 := fun b' x ↦ by
    rw [invCocycle_def]; exact hyperbolicBoolCocycle_symm_apply_zero _ x
  have hinv1 : ∀ b' x, invCocycle boolNotMeasurableEquiv hyperbolicBoolCocycle b' x 1 =
      2 * x 1 := fun b' x ↦ by rw [invCocycle_def]; exact hyperbolicBoolCocycle_symm_apply_one _ x
  have hinvs0 : ∀ b' x, (invCocycle boolNotMeasurableEquiv hyperbolicBoolCocycle b').symm x 0 =
      2 * x 0 := fun b' x ↦ by
    rw [invCocycle_def, ContinuousLinearEquiv.symm_symm]; exact hyperbolicBoolCocycle_apply_zero _ x
  have hinvs1 : ∀ b' x, (invCocycle boolNotMeasurableEquiv hyperbolicBoolCocycle b').symm x 1 =
      2⁻¹ * x 1 := fun b' x ↦ by
    rw [invCocycle_def, ContinuousLinearEquiv.symm_symm]; exact hyperbolicBoolCocycle_apply_one _ x
  rw [oseledetsUnstableDir_def]
  exact oseledetsStableDir_diag_bool hinv0 hinv1 hinvs0 hinvs1 (Or.inr ⟨rfl, rfl⟩) b he₀ fun n ↦ by
    set e₀ : E2 := WithLp.toLp 2 ![1, 0]
    set wn := linearEquivCocycle boolNotMeasurableEquiv.symm
      (invCocycle boolNotMeasurableEquiv hyperbolicBoolCocycle) n b e₀
    have hc := diag_iter_coords (T := boolNotMeasurableEquiv.symm) hinv0 hinv1 n b e₀
    have hsq : ‖wn‖ ^ 2 = ((2 ^ n)⁻¹) ^ 2 := by
      rw [e2_norm_sq_witness, hc.1, hc.2]; simp [e₀, inv_pow]
    nlinarith [norm_nonneg wn, inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) n)]

/-- Transversality and direct-sum splitting of `hyperbolicBoolCocycle` everywhere on `Bool`. -/
theorem isCompl_oseledets_hyperbolicBoolCocycle (b : Bool) :
    oseledetsStableDir boolNotMeasurableEquiv hyperbolicBoolCocycle b ≠
      oseledetsUnstableDir boolNotMeasurableEquiv hyperbolicBoolCocycle b ∧
    IsCompl
      (oseledetsStableDir boolNotMeasurableEquiv hyperbolicBoolCocycle b).submodule
      (oseledetsUnstableDir boolNotMeasurableEquiv hyperbolicBoolCocycle b).submodule := by
  have he₁ : (WithLp.toLp 2 ![0, 1] : E2) ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun x : E2 ↦ x 1) h; simp at h1
  have he₀ : (WithLp.toLp 2 ![1, 0] : E2) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : E2 ↦ x 0) h; simp at h0
  rw [oseledetsStableDir_hyperbolicBoolCocycle b he₁,
    oseledetsUnstableDir_hyperbolicBoolCocycle b he₀]
  have hne : Projectivization.mk ℝ (WithLp.toLp 2 ![0, 1] : E2) he₁ ≠
      Projectivization.mk ℝ (WithLp.toLp 2 ![1, 0] : E2) he₀ := by
    rw [ne_eq, Projectivization.mk_eq_mk_iff']
    rintro ⟨c, hc⟩; have h1 := congrArg (fun x : E2 ↦ x 1) hc; simp at h1
  exact ⟨hne, isCompl_submodule_of_ne hne⟩

/-- Top Lyapunov exponent of the identity cocycle over `boolNotMeasurableEquiv` is `0`. -/
theorem chiTop_refl_bool (b : Bool) :
    chiTop boolNotMeasurableEquiv
      (fun _ ↦ ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
      uniformBoolMeasure b = 0 := by
  have hsm : StronglyMeasurable
      (fun _ : Bool ↦ (ContinuousLinearEquiv.refl ℝ E2 : E2 →L[ℝ] E2)) := stronglyMeasurable_const
  have hae := ae_uniformBoolMeasure_forall
    (ae_tendsto_log_norm_cocycle_div measurePreserving_boolNotMeasurableEquiv
      hsm.aestronglyMeasurable Integrable.of_finite Integrable.of_finite) b
  exact tendsto_nhds_unique hae (tendsto_const_nhds.congr fun n ↦ by
    rw [operatorCocycle_refl, ContinuousLinearMap.norm_id, Real.log_one, zero_div])

/-- Bottom Lyapunov exponent of the identity cocycle over `boolNotMeasurableEquiv` is `0`. -/
theorem chiBot_refl_bool (b : Bool) :
    chiBot boolNotMeasurableEquiv
      (fun _ ↦ ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
      uniformBoolMeasure b = 0 := by
  have hsm : StronglyMeasurable
      (fun _ : Bool ↦ (ContinuousLinearEquiv.refl ℝ E2 : E2 →L[ℝ] E2)) := stronglyMeasurable_const
  have hae := ae_uniformBoolMeasure_forall
    (ae_tendsto_log_conorm_cocycle_div measurePreserving_boolNotMeasurableEquiv
      hsm.aestronglyMeasurable Integrable.of_finite Integrable.of_finite) b
  exact tendsto_nhds_unique hae (tendsto_const_nhds.congr fun n ↦ by
    rw [linearEquivCocycle_refl, ContinuousLinearEquiv.refl_symm,
      ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.norm_id, Real.log_one, neg_zero,
      zero_div])

/-- Negative witness: for the identity cocycle on `Bool`, `chiBot < chiTop` fails everywhere. -/
theorem not_chiBot_lt_chiTop_refl_bool (b : Bool) :
    ¬ (chiBot boolNotMeasurableEquiv
        (fun _ ↦ ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) uniformBoolMeasure b <
      chiTop boolNotMeasurableEquiv
        (fun _ ↦ ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
        uniformBoolMeasure b) := by
  rw [chiBot_refl_bool b, chiTop_refl_bool b]; exact lt_irrefl 0

/-- **Concrete `[Nontrivial]` Oseledets splitting and zero-gap witnesses** on
`(Bool, uniformBoolMeasure, boolNotMeasurableEquiv)` and `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_two_dim_oseledets_witnesses :
    ∃ (μ : Measure Bool) (T : Bool ≃ᵐ Bool)
      (A_hyp A_id : Bool → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)),
      Nontrivial Bool ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      IsProbabilityMeasure μ ∧ Ergodic T μ ∧
      (∀ b : Bool, chiBot T A_hyp μ b < chiTop T A_hyp μ b ∧
        oseledetsStableDir T A_hyp b ≠ oseledetsUnstableDir T A_hyp b ∧
        IsCompl (oseledetsStableDir T A_hyp b).submodule
          (oseledetsUnstableDir T A_hyp b).submodule) ∧
      (∀ b : Bool, chiBot T A_id μ b = 0 ∧ chiTop T A_id μ b = 0 ∧
        ¬ (chiBot T A_id μ b < chiTop T A_id μ b)) := by
  refine ⟨uniformBoolMeasure, boolNotMeasurableEquiv, hyperbolicBoolCocycle,
    fun _ ↦ ContinuousLinearEquiv.refl ℝ E2, inferInstance, inferInstance, inferInstance,
    ergodic_boolNotMeasurableEquiv,
    fun b ↦ ⟨?_, (isCompl_oseledets_hyperbolicBoolCocycle b).1,
      (isCompl_oseledets_hyperbolicBoolCocycle b).2⟩,
    fun b ↦ ⟨chiBot_refl_bool b, chiTop_refl_bool b, not_chiBot_lt_chiTop_refl_bool b⟩⟩
  rw [chiBot_hyperbolicBoolCocycle b, chiTop_hyperbolicBoolCocycle b]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
end OseledetsWitnesses
end MeasureTheory
