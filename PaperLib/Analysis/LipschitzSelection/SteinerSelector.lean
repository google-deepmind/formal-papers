module

public import PaperLib.Analysis.LipschitzSelection.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.BanachLocalTheory.Auerbach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Higher-Dimensional Euclidean Steiner Point and Finite-Subfamily Selectors

Construction (under standard Lean axioms) of Hausdorff-Lipschitz selectors in arbitrary finite
dimension and on bounded-cardinality subfamilies of `Metric.compactConvexDimLe m X` in arbitrary
real normed vector spaces:

1. **Euclidean ball Steiner point (`Metric.steinerPointEuclidean`)**: for any dimension `d : ℕ` and
   any nonempty compact convex subset `K ⊆ EuclideanSpace ℝ (Fin d)`, the normalized unit-ball
   support-function integral
   `((d : ℝ) / ∫ u in closedBall 0 1, ‖u‖ ^ 2) • ∫ u in closedBall 0 1, h_K(u) • u`
   belongs to `K` (`Metric.steinerPointEuclidean_mem`, proved elementarily via Householder
   reflection invariance of Lebesgue measure on the unit ball, sublinearity of `h_K`, and geometric
   Hahn–Banach separation without smooth mollification) and is `d`-Lipschitz with respect to
   extended and real Hausdorff distance (`Metric.edist_steinerPointEuclidean_le`,
   `Metric.dist_steinerPointEuclidean_le`).
2. **Auerbach-transferred selector on finite-dimensional normed spaces**: combining
   `Metric.steinerPointEuclidean` with Auerbach bases (`TauCeti.exists_isAuerbach_basis`) produces a
   `max (d ^ 3) 1`-Hausdorff-Lipschitz selector on all nonempty compact convex subsets (and in
   particular on `Metric.compactConvexDimLe m X`) of any real normed vector space `X` with
   `Module.finrank ℝ X ≤ d` (`Metric.exists_lipschitz_selector_of_finrank_le`), together with a
   corresponding selection theorem for `γ`-cores
   (`Metric.exists_lipschitzSelection_of_isGammaCore_of_finrank_le`).
3. **Finite-subfamily Lipschitz selection in arbitrary real normed spaces**: for any real normed
   vector space `X` (possibly infinite-dimensional and not necessarily complete), any `m N : ℕ`, and
   any finite subfamily `S : Finset {K : Set X // K ∈ compactConvexDimLe m X}` with `S.card ≤ N`,
   translating by a basepoint and pulling back to a common finite-dimensional subspace of dimension
   at most `N * (m + 1)` yields a `max ((N * (m + 1)) ^ 3) 1`-Hausdorff-Lipschitz selection on `S`
   (`Metric.exists_finset_lipschitz_selector_compactConvexDimLe`).

## Main declarations

* `Metric.steinerPointEuclidean`, `Metric.steinerPointEuclidean_def`,
  `Metric.steinerPointEuclidean_eq_integral`, `Metric.steinerPointEuclidean_empty`,
  `Metric.steinerPointEuclidean_mem`, `Metric.steinerPointEuclidean_singleton`,
  `Metric.edist_steinerPointEuclidean_le`, `Metric.dist_steinerPointEuclidean_le`.
* `Metric.exists_lipschitz_selector_of_finrank_le`,
  `Metric.exists_lipschitzSelection_of_isGammaCore_of_finrank_le`.
* `Metric.exists_finset_lipschitz_selector_compactConvexDimLe`.

## References

* Pavel Shvartsman, *On the Core of a Low Dimensional Set-Valued Mapping*, arXiv:2102.07609
  (2021) (source licensed under CC0 1.0).
-/

public section

open Set MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Metric

/-! ### 1. Euclidean ball Steiner point in arbitrary dimension `d` -/

section EuclideanBallSteiner

private noncomputable abbrev unitClosedBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1

private lemma isCompact_unitClosedBall (d : ℕ) : IsCompact (unitClosedBall d) :=
  isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1

private noncomputable def supportFunEuclidean {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x u) '' K)

private lemma supportFunEuclidean_attained {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (u : EuclideanSpace ℝ (Fin d)) :
    ∃ x ∈ K, inner ℝ x u = supportFunEuclidean K u := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x u) :=
    (innerSL ℝ u).continuous.congr fun x ↦ by simp [real_inner_comm]
  exact (hKcomp.image hcont).sSup_mem (hKne.image _)

private lemma le_supportFunEuclidean {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKcomp : IsCompact K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K)
    (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x u ≤ supportFunEuclidean K u := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ y u) :=
    (innerSL ℝ u).continuous.congr fun y ↦ by simp [real_inner_comm]
  exact le_csSup (hKcomp.image hcont).bddAbove ⟨x, hx, rfl⟩

private lemma supportFunEuclidean_add_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (u v : EuclideanSpace ℝ (Fin d)) :
    supportFunEuclidean K (u + v) ≤ supportFunEuclidean K u + supportFunEuclidean K v := by
  refine csSup_le (hKne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [inner_add_right]
  exact add_le_add (le_supportFunEuclidean hKcomp hx u) (le_supportFunEuclidean hKcomp hx v)

private lemma supportFunEuclidean_smul_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) {c : ℝ} (hc : 0 ≤ c)
    (u : EuclideanSpace ℝ (Fin d)) :
    supportFunEuclidean K (c • u) ≤ c * supportFunEuclidean K u := by
  refine csSup_le (hKne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (le_supportFunEuclidean hKcomp hx u) hc

private lemma continuous_supportFunEuclidean {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) : Continuous (supportFunEuclidean K) := by
  rcases hKcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d)) with ⟨R, hR⟩
  set M : ℝ≥0 := ⟨max R 0, le_max_right R 0⟩
  have hlip : LipschitzWith M (supportFunEuclidean K) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    have hstep : ∀ a b : EuclideanSpace ℝ (Fin d),
        supportFunEuclidean K a - supportFunEuclidean K b ≤ (M : ℝ) * ‖a - b‖ := by
      intro a b
      obtain ⟨x, hxK, hxeq⟩ := supportFunEuclidean_attained hKne hKcomp a
      have hxnorm : ‖x‖ ≤ (M : ℝ) :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxK : ‖x‖ ≤ R).trans
          (le_max_left R 0)
      have hxb := le_supportFunEuclidean hKcomp hxK b
      have hdiff : inner ℝ x a - inner ℝ x b ≤ (M : ℝ) * ‖a - b‖ :=
        calc
          inner ℝ x a - inner ℝ x b = inner ℝ x (a - b) := (inner_sub_right x a b).symm
          _ ≤ ‖inner ℝ x (a - b)‖ := le_abs_self _
          _ ≤ ‖x‖ * ‖a - b‖ := norm_inner_le_norm x (a - b)
          _ ≤ (M : ℝ) * ‖a - b‖ := by gcongr
      linarith
    rw [Real.dist_eq, abs_le, dist_eq_norm]
    exact ⟨by have h := hstep v u; rw [norm_sub_rev] at h; linarith, hstep u v⟩
  exact hlip.continuous

/-- Householder reflection across `zᗮ` for a unit vector `z ∈ EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def householderEquiv {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun u := u - (2 * inner ℝ u z) • z
  map_add' u₁ u₂ := by
    simp only [inner_add_left, mul_add, add_smul]
    abel
  map_smul' r u := by
    simp only [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]
    congr 1
    ring_nf
  invFun u := u - (2 * inner ℝ u z) • z
  left_inv u := by
    dsimp only
    have hzz : inner ℝ z z = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
    have hinner : inner ℝ (u - (2 * inner ℝ u z) • z) z = -inner ℝ u z := by
      rw [inner_sub_left, real_inner_smul_left, hzz]
      ring
    rw [hinner]
    simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv u := by
    dsimp only
    have hzz : inner ℝ z z = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
    have hinner : inner ℝ (u - (2 * inner ℝ u z) • z) z = -inner ℝ u z := by
      rw [inner_sub_left, real_inner_smul_left, hzz]
      ring
    rw [hinner]
    simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  norm_map' u := by
    change ‖u - (2 * inner ℝ u z) • z‖ = ‖u‖
    have hsq : ‖u - (2 * inner ℝ u z) • z‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hz, mul_one, sq_abs,
        real_inner_smul_right]
      ring
    nlinarith [norm_nonneg (u - (2 * inner ℝ u z) • z), norm_nonneg u]

private lemma inner_householderEquiv_self {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ = 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (householderEquiv hz u) z = -inner ℝ u z := by
  have hzz : inner ℝ z z = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
  change inner ℝ (u - (2 * inner ℝ u z) • z) z = -inner ℝ u z
  rw [inner_sub_left, real_inner_smul_left, hzz]
  ring

private lemma exists_linearIsometryEquiv_unit_eq {d : ℕ} {v w : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), U w = v := by
  by_cases hvw : v = w
  · exact ⟨LinearIsometryEquiv.refl ℝ _, hvw.symm⟩
  · have hsub_ne : v - w ≠ 0 := sub_ne_zero.mpr hvw
    have hsub_pos : 0 < ‖v - w‖ := norm_pos_iff.mpr hsub_ne
    set z : EuclideanSpace ℝ (Fin d) := ‖v - w‖⁻¹ • (v - w)
    have hz : ‖z‖ = 1 := by simp [z, norm_smul, inv_mul_cancel₀ hsub_pos.ne']
    refine ⟨householderEquiv hz, ?_⟩
    change w - (2 * inner ℝ w z) • z = v
    have hnorm_sq : ‖v - w‖ ^ 2 = -2 * inner ℝ w (v - w) := by
      rw [norm_sub_sq_real, hv, hw, inner_sub_right, real_inner_self_eq_norm_sq, hw,
        real_inner_comm w v]
      ring
    have hcoef : 2 * inner ℝ w z * ‖v - w‖⁻¹ = -1 := by
      dsimp only [z]
      rw [real_inner_smul_right]
      have hne2 : ‖v - w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hsub_pos.ne'
      calc
        2 * (‖v - w‖⁻¹ * inner ℝ w (v - w)) * ‖v - w‖⁻¹
          = (2 * inner ℝ w (v - w)) / (‖v - w‖ ^ 2) := by ring
        _ = -(‖v - w‖ ^ 2) / (‖v - w‖ ^ 2) := by congr 1; linarith
        _ = -1 := by rw [neg_div, div_self hne2]
    calc
      w - (2 * inner ℝ w z) • z
        = w - (2 * inner ℝ w z * ‖v - w‖⁻¹) • (v - w) := by simp [z, smul_smul]
      _ = w - (-1 : ℝ) • (v - w) := by rw [hcoef]
      _ = v := by simp

private lemma setIntegral_unitClosedBall_comp_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ u in unitClosedBall d, g (U u) = ∫ u in unitClosedBall d, g u := by
  have hpre : U ⁻¹' unitClosedBall d = unitClosedBall d := by
    ext u
    simp [unitClosedBall, Metric.mem_closedBall, dist_zero_right]
  have hmp := U.measurePreserving.setIntegral_preimage_emb
    U.toMeasurableEquiv.measurableEmbedding g (unitClosedBall d)
  rwa [hpre] at hmp

private lemma setIntegral_norm_sq_unitClosedBall_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < ∫ u in unitClosedBall d, ‖u‖ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ((1 / 2 : ℝ) • e₀) (1 / 4)
  have hU_sub : U ⊆ unitClosedBall d := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm] at hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hhalf : ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2 := by rw [norm_smul, he₀]; norm_num
    have htri : ‖u‖ ≤ ‖u - (1 / 2 : ℝ) • e₀‖ + ‖(1 / 2 : ℝ) • e₀‖ := by
      simpa using norm_add_le (u - (1 / 2 : ℝ) • e₀) ((1 / 2 : ℝ) • e₀)
    linarith
  have hU_lower : ∀ u ∈ U, (1 : ℝ) ≤ 16 * ‖u‖ ^ 2 := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hhalf : ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2 := by rw [norm_smul, he₀]; norm_num
    have htri : ‖(1 / 2 : ℝ) • e₀‖ ≤ ‖(1 / 2 : ℝ) • e₀ - u‖ + ‖u‖ := by
      simpa using norm_add_le ((1 / 2 : ℝ) • e₀ - u) u
    rw [norm_sub_rev] at htri
    have hquarter : (1 / 4 : ℝ) ≤ ‖u‖ := by linarith
    nlinarith
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (unitClosedBall d)
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ 16 * ‖u‖ ^ 2) μ :=
    (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ 16 * ‖u‖ ^ 2)
      |>.continuousOn.integrableOn_compact (isCompact_unitClosedBall d)
  have hmeas_pos : 0 < μ U := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_eq_left.mpr hU_sub]
    exact Metric.measure_ball_pos volume _ (by norm_num)
  have hle := hint.measure_le_integral (Filter.Eventually.of_forall fun u ↦ by positivity) hU_lower
  have hpos16 : 0 < ∫ u in unitClosedBall d, 16 * ‖u‖ ^ 2 :=
    ENNReal.ofReal_pos.mp (hmeas_pos.trans_le hle)
  rw [integral_const_mul] at hpos16
  linarith

private lemma setIntegral_inner_sq_unitClosedBall {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ∫ u in unitClosedBall d, (inner ℝ u v) ^ 2 =
      (∫ u in unitClosedBall d, ‖u‖ ^ 2) / (d : ℝ) := by
  have hcoord : ∀ i : Fin d,
      ∫ u in unitClosedBall d, (u i) ^ 2 = ∫ u in unitClosedBall d, (inner ℝ u v) ^ 2 := by
    intro i
    let eᵢ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have heᵢ : ‖eᵢ‖ = 1 := by simp [eᵢ]
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_unit_eq hv heᵢ
    have hpt : ∀ u : EuclideanSpace ℝ (Fin d), (inner ℝ (U u) v) ^ 2 = (u i) ^ 2 := fun u ↦ by
      rw [← hU, U.inner_map_map]
      have hsingle : inner ℝ u eᵢ = u i := by simp [eᵢ, EuclideanSpace.inner_single_right]
      rw [hsingle]
    calc
      ∫ u in unitClosedBall d, (u i) ^ 2
        = ∫ u in unitClosedBall d, (inner ℝ (U u) v) ^ 2 := by simp_rw [hpt]
      _ = ∫ u in unitClosedBall d, (inner ℝ u v) ^ 2 :=
          setIntegral_unitClosedBall_comp_linearIsometryEquiv U (fun w ↦ (inner ℝ w v) ^ 2)
  have hsum : (d : ℝ) * ∫ u in unitClosedBall d, (inner ℝ u v) ^ 2 =
      ∫ u in unitClosedBall d, ‖u‖ ^ 2 := by
    calc
      (d : ℝ) * ∫ u in unitClosedBall d, (inner ℝ u v) ^ 2
        = ∑ _i : Fin d, ∫ u in unitClosedBall d, (inner ℝ u v) ^ 2 := by simp [nsmul_eq_mul]
      _ = ∑ i : Fin d, ∫ u in unitClosedBall d, (u i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (hcoord i).symm
      _ = ∫ u in unitClosedBall d, ∑ i : Fin d, (u i) ^ 2 := by
          refine (integral_finsetSum Finset.univ fun i _ ↦ ?_).symm
          exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).pow 2)
            |>.continuousOn.integrableOn_compact (isCompact_unitClosedBall d)
      _ = ∫ u in unitClosedBall d, ‖u‖ ^ 2 := by
          refine setIntegral_congr_fun isClosed_closedBall.measurableSet fun u _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact eq_div_of_mul_eq hd_ne (by linarith)

/-- The `d`-dimensional Euclidean Steiner-type point `steinerPointEuclidean d K` of a nonempty
compact convex subset `K ⊆ EuclideanSpace ℝ (Fin d)`, defined via the normalized unit-ball
support-function integral (and `0` outside nonempty compact convex subsets). -/
noncomputable def steinerPointEuclidean (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  have := Classical.propDecidable (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K)
  if K.Nonempty ∧ IsCompact K ∧ Convex ℝ K then
    ((d : ℝ) / ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖u‖ ^ 2) •
      ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x u) '' K) • u
  else 0

/-- Definitional expansion of `Metric.steinerPointEuclidean`. -/
theorem steinerPointEuclidean_def (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    steinerPointEuclidean d K =
      let _ := Classical.propDecidable (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K)
      if K.Nonempty ∧ IsCompact K ∧ Convex ℝ K then
        ((d : ℝ) / ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖u‖ ^ 2) •
          ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
            sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x u) '' K) • u
      else 0 := by
  unfold steinerPointEuclidean
  rfl

/-- On any nonempty compact convex subset `K ⊆ EuclideanSpace ℝ (Fin d)`,
`steinerPointEuclidean d K` equals its normalized unit-ball support-function integral. -/
theorem steinerPointEuclidean_eq_integral {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) :
    steinerPointEuclidean d K =
      ((d : ℝ) / ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖u‖ ^ 2) •
        ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x u) '' K) • u := by
  rw [steinerPointEuclidean_def]
  simp only [hKne, hKcomp, hKconv, and_self, ↓reduceIte]

@[simp, grind =]
theorem steinerPointEuclidean_empty (d : ℕ) :
    steinerPointEuclidean d (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [steinerPointEuclidean_def]
  simp only [Set.not_nonempty_empty, false_and, ↓reduceIte]

private lemma inner_steinerPointEuclidean_le_supportFun {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    inner ℝ (steinerPointEuclidean d K) v ≤ supportFunEuclidean K v := by
  set M₂ : ℝ := ∫ u in unitClosedBall d, ‖u‖ ^ 2
  have hM₂_pos : 0 < M₂ := setIntegral_norm_sq_unitClosedBall_pos hd
  have hst : steinerPointEuclidean d K =
      ((d : ℝ) / M₂) • ∫ u in unitClosedBall d, supportFunEuclidean K u • u :=
    steinerPointEuclidean_eq_integral hKne hKcomp hKconv
  have hcont_sup : Continuous (supportFunEuclidean K) := continuous_supportFunEuclidean hKne hKcomp
  have hint_vec : IntegrableOn (fun u ↦ supportFunEuclidean K u • u) (unitClosedBall d) volume :=
    (hcont_sup.smul continuous_id).continuousOn.integrableOn_compact (isCompact_unitClosedBall d)
  have hinner_eq : inner ℝ (steinerPointEuclidean d K) v =
      ((d : ℝ) / M₂) * ∫ u in unitClosedBall d, supportFunEuclidean K u * inner ℝ u v := by
    rw [hst, real_inner_smul_left]
    congr 1
    have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint_vec
    rw [real_inner_comm]
    refine hcomm.symm.trans (setIntegral_congr_fun isClosed_closedBall.measurableSet fun u _ ↦ ?_)
    simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm v]
  let R := householderEquiv hv
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ supportFunEuclidean K u * inner ℝ u v
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ supportFunEuclidean K (R u) * inner ℝ u v
  have hφ_int : IntegrableOn φ (unitClosedBall d) volume :=
    (hcont_sup.mul ((innerSL ℝ v).continuous.congr fun u ↦ by simp [real_inner_comm]))
      |>.continuousOn.integrableOn_compact (isCompact_unitClosedBall d)
  have hψ_int : IntegrableOn ψ (unitClosedBall d) volume :=
    ((hcont_sup.comp R.continuous).mul
      ((innerSL ℝ v).continuous.congr fun u ↦ by simp [real_inner_comm]))
      |>.continuousOn.integrableOn_compact (isCompact_unitClosedBall d)
  have hrefl : ∫ u in unitClosedBall d, φ u = -(∫ u in unitClosedBall d, ψ u) := by
    calc
      ∫ u in unitClosedBall d, φ u
        = ∫ u in unitClosedBall d, φ (R u) :=
          (setIntegral_unitClosedBall_comp_linearIsometryEquiv R φ).symm
      _ = ∫ u in unitClosedBall d, -(ψ u) := by
          refine setIntegral_congr_fun isClosed_closedBall.measurableSet fun u _ ↦ ?_
          dsimp only [φ, ψ, R]
          rw [inner_householderEquiv_self hv u, mul_neg]
      _ = -(∫ u in unitClosedBall d, ψ u) := integral_neg ψ
  have htwo_int : 2 * ∫ u in unitClosedBall d, φ u =
      ∫ u in unitClosedBall d, (supportFunEuclidean K u - supportFunEuclidean K (R u)) *
        inner ℝ u v := by
    have hsub : (∫ u in unitClosedBall d, φ u) - (∫ u in unitClosedBall d, ψ u) =
        ∫ u in unitClosedBall d, (φ u - ψ u) := (integral_sub hφ_int hψ_int).symm
    have h2 : 2 * ∫ u in unitClosedBall d, φ u =
        (∫ u in unitClosedBall d, φ u) - (∫ u in unitClosedBall d, ψ u) := by linarith
    rw [h2, hsub]
    exact setIntegral_congr_fun isClosed_closedBall.measurableSet fun u _ ↦ by simp [φ, ψ]; ring
  have hpt : ∀ u : EuclideanSpace ℝ (Fin d),
      (supportFunEuclidean K u - supportFunEuclidean K (R u)) * inner ℝ u v ≤
        2 * supportFunEuclidean K v * (inner ℝ u v) ^ 2 := by
    intro u
    rcases le_total 0 (inner ℝ u v) with huv | huv
    · have hu_eq : u = R u + (2 * inner ℝ u v) • v := by
        change u = (u - (2 * inner ℝ u v) • v) + (2 * inner ℝ u v) • v
        exact (sub_add_cancel u _).symm
      have hsublin : supportFunEuclidean K u ≤
          supportFunEuclidean K (R u) + (2 * inner ℝ u v) * supportFunEuclidean K v :=
        calc
          supportFunEuclidean K u
            = supportFunEuclidean K (R u + (2 * inner ℝ u v) • v) := by rw [← hu_eq]
          _ ≤ supportFunEuclidean K (R u) + supportFunEuclidean K ((2 * inner ℝ u v) • v) :=
              supportFunEuclidean_add_le hKne hKcomp _ _
          _ ≤ supportFunEuclidean K (R u) + (2 * inner ℝ u v) * supportFunEuclidean K v := by
              gcongr
              exact supportFunEuclidean_smul_le hKne hKcomp (by linarith) v
      have hdiff : supportFunEuclidean K u - supportFunEuclidean K (R u) ≤
          (2 * inner ℝ u v) * supportFunEuclidean K v := by linarith
      calc
        (supportFunEuclidean K u - supportFunEuclidean K (R u)) * inner ℝ u v
          ≤ ((2 * inner ℝ u v) * supportFunEuclidean K v) * inner ℝ u v :=
            mul_le_mul_of_nonneg_right hdiff huv
        _ = 2 * supportFunEuclidean K v * (inner ℝ u v) ^ 2 := by ring
    · have hRu_eq : R u = u + (-2 * inner ℝ u v) • v := by
        change u - (2 * inner ℝ u v) • v = u + (-2 * inner ℝ u v) • v
        rw [neg_mul, neg_smul, sub_eq_add_neg]
      have hsublin : supportFunEuclidean K (R u) ≤
          supportFunEuclidean K u + (-2 * inner ℝ u v) * supportFunEuclidean K v :=
        calc
          supportFunEuclidean K (R u)
            = supportFunEuclidean K (u + (-2 * inner ℝ u v) • v) := by rw [hRu_eq]
          _ ≤ supportFunEuclidean K u + supportFunEuclidean K ((-2 * inner ℝ u v) • v) :=
              supportFunEuclidean_add_le hKne hKcomp _ _
          _ ≤ supportFunEuclidean K u + (-2 * inner ℝ u v) * supportFunEuclidean K v := by
              gcongr
              exact supportFunEuclidean_smul_le hKne hKcomp (by linarith) v
      have hdiff : supportFunEuclidean K (R u) - supportFunEuclidean K u ≤
          (-2 * inner ℝ u v) * supportFunEuclidean K v := by linarith
      have hmul := mul_le_mul_of_nonneg_right hdiff (neg_nonneg.mpr huv)
      linarith [show (supportFunEuclidean K (R u) - supportFunEuclidean K u) * (-inner ℝ u v) =
        (supportFunEuclidean K u - supportFunEuclidean K (R u)) * inner ℝ u v by ring,
        show ((-2 * inner ℝ u v) * supportFunEuclidean K v) * (-inner ℝ u v) =
          2 * supportFunEuclidean K v * (inner ℝ u v) ^ 2 by ring]
  have hrhs_int : IntegrableOn
      (fun u : EuclideanSpace ℝ (Fin d) ↦ 2 * supportFunEuclidean K v * (inner ℝ u v) ^ 2)
      (unitClosedBall d) volume :=
    (continuous_const.mul
      (((innerSL ℝ v).continuous.congr fun u ↦ by simp [real_inner_comm]).pow 2))
      |>.continuousOn.integrableOn_compact (isCompact_unitClosedBall d)
  have hint_diff : IntegrableOn
      (fun u ↦ (supportFunEuclidean K u - supportFunEuclidean K (R u)) * inner ℝ u v)
      (unitClosedBall d) volume := by
    have heq : (fun u ↦ (supportFunEuclidean K u - supportFunEuclidean K (R u)) * inner ℝ u v) =
        fun u ↦ φ u - ψ u := funext fun u ↦ by simp [φ, ψ]; ring
    rw [heq]
    exact hφ_int.sub hψ_int
  have hmono : 2 * ∫ u in unitClosedBall d, φ u ≤
      2 * supportFunEuclidean K v * (M₂ / (d : ℝ)) := by
    rw [htwo_int]
    calc
      ∫ u in unitClosedBall d,
          (supportFunEuclidean K u - supportFunEuclidean K (R u)) * inner ℝ u v
        ≤ ∫ u in unitClosedBall d, 2 * supportFunEuclidean K v * (inner ℝ u v) ^ 2 :=
          setIntegral_mono hint_diff hrhs_int hpt
      _ = (2 * supportFunEuclidean K v) * ∫ u in unitClosedBall d, (inner ℝ u v) ^ 2 :=
          integral_const_mul _ _
      _ = 2 * supportFunEuclidean K v * (M₂ / (d : ℝ)) := by
          rw [setIntegral_inner_sq_unitClosedBall hd hv]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hscale_nn : 0 ≤ (d : ℝ) / (2 * M₂) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmono hscale_nn
  rw [hinner_eq]
  change ((d : ℝ) / M₂) * ∫ u in unitClosedBall d, φ u ≤ supportFunEuclidean K v
  have hlhs : ((d : ℝ) / (2 * M₂)) * (2 * ∫ u in unitClosedBall d, φ u) =
      ((d : ℝ) / M₂) * ∫ u in unitClosedBall d, φ u := by
    field_simp [hM₂_pos.ne']
  have hrhs : ((d : ℝ) / (2 * M₂)) * (2 * supportFunEuclidean K v * (M₂ / (d : ℝ))) =
      supportFunEuclidean K v := by
    field_simp [hM₂_pos.ne', hd_pos.ne']
  linarith

/-- For every dimension `d : ℕ` and every nonempty compact convex subset
`K ⊆ EuclideanSpace ℝ (Fin d)`, `steinerPointEuclidean d K` belongs to `K`. -/
theorem steinerPointEuclidean_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) :
    steinerPointEuclidean d K ∈ K := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨x₀, hx₀⟩ := hKne
    exact Subsingleton.elim x₀ (steinerPointEuclidean 0 K) ▸ hx₀
  · by_contra hnot
    obtain ⟨f, t, hfK, hfp⟩ := geometric_hahn_banach_closed_point hKconv hKcomp.isClosed hnot
    set w : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
    have hfw : ∀ y : EuclideanSpace ℝ (Fin d), f y = inner ℝ y w := fun y ↦ by
      rw [real_inner_comm]
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).symm
    have hw_ne : w ≠ 0 := by
      intro hw0
      rcases hKne with ⟨x₀, hx₀⟩
      have h1 := hfK x₀ hx₀
      rw [hfw, hw0, inner_zero_right] at h1
      rw [hfw, hw0, inner_zero_right] at hfp
      linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    set v : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hw_pos.ne']
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := supportFunEuclidean_attained hKne hKcomp v
    have hlt1 : supportFunEuclidean K v < ‖w‖⁻¹ * t := by
      rw [← hx₀_eq, real_inner_smul_right, ← hfw x₀]
      exact mul_lt_mul_of_pos_left (hfK x₀ hx₀) (inv_pos.mpr hw_pos)
    have hlt2 : ‖w‖⁻¹ * t < inner ℝ (steinerPointEuclidean d K) v := by
      rw [real_inner_smul_right, ← hfw (steinerPointEuclidean d K)]
      exact mul_lt_mul_of_pos_left hfp (inv_pos.mpr hw_pos)
    linarith [inner_steinerPointEuclidean_le_supportFun hd hKne hKcomp hKconv hv_norm]

@[simp, grind =]
theorem steinerPointEuclidean_singleton {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    steinerPointEuclidean d {a} = a :=
  Set.mem_singleton_iff.mp
    (steinerPointEuclidean_mem (Set.singleton_nonempty a) isCompact_singleton (convex_singleton a))

/-- The Euclidean ball Steiner point `steinerPointEuclidean d` is `d`-Lipschitz with respect to
extended Hausdorff distance on nonempty compact convex subsets of `EuclideanSpace ℝ (Fin d)`. -/
theorem edist_steinerPointEuclidean_le {d : ℕ} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hK₁ne : K₁.Nonempty) (hK₁comp : IsCompact K₁) (hK₁conv : Convex ℝ K₁)
    (hK₂ne : K₂.Nonempty) (hK₂comp : IsCompact K₂) (hK₂conv : Convex ℝ K₂) :
    edist (steinerPointEuclidean d K₁) (steinerPointEuclidean d K₂) ≤
      (d : ℝ≥0∞) * hausdorffEDist K₁ K₂ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim (steinerPointEuclidean 0 K₁) (steinerPointEuclidean 0 K₂), edist_self]
    exact zero_le
  · rcases eq_or_ne (hausdorffEDist K₁ K₂) ⊤ with htop | hfin
    · have hd_ne : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [htop, ENNReal.mul_top hd_ne]
      exact le_top
    lift hausdorffEDist K₁ K₂ to ℝ≥0 using hfin with r hr
    have hinc := (hausdorffEDist_le_iff_closedThickening hK₁ne hK₁comp hK₂ne hK₂comp).mp hr.symm.le
    have hsup_diff : ∀ u : EuclideanSpace ℝ (Fin d),
        |supportFunEuclidean K₁ u - supportFunEuclidean K₂ u| ≤ (r : ℝ) * ‖u‖ := by
      intro u
      have hstep : ∀ {A B : Set (EuclideanSpace ℝ (Fin d))}, A.Nonempty → IsCompact A →
          IsCompact B → A ⊆ closedThickening B (r : ℝ≥0∞) →
          supportFunEuclidean A u - supportFunEuclidean B u ≤ (r : ℝ) * ‖u‖ := by
        intro A B hAne hAcomp hBcomp hAB
        obtain ⟨x, hxA, hxeq⟩ := supportFunEuclidean_attained hAne hAcomp u
        rcases mem_closedThickening_iff.mp (hAB hxA) with ⟨y, hyB, hxy⟩
        rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal] at hxy
        have hxy_norm : ‖x - y‖ ≤ (r : ℝ) :=
          (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg r)).mp hxy
        have hdiff : inner ℝ x u - inner ℝ y u ≤ (r : ℝ) * ‖u‖ :=
          calc
            inner ℝ x u - inner ℝ y u = inner ℝ (x - y) u := (inner_sub_left x y u).symm
            _ ≤ ‖inner ℝ (x - y) u‖ := le_abs_self _
            _ ≤ ‖x - y‖ * ‖u‖ := norm_inner_le_norm _ _
            _ ≤ (r : ℝ) * ‖u‖ := by gcongr
        linarith [le_supportFunEuclidean hBcomp hyB u]
      rw [abs_le]
      exact ⟨by linarith [hstep hK₂ne hK₂comp hK₁comp hinc.2],
        hstep hK₁ne hK₁comp hK₂comp hinc.1⟩
    set M₂ : ℝ := ∫ u in unitClosedBall d, ‖u‖ ^ 2
    have hM₂_pos : 0 < M₂ := setIntegral_norm_sq_unitClosedBall_pos hd
    have hcont₁ : Continuous (supportFunEuclidean K₁) :=
      continuous_supportFunEuclidean hK₁ne hK₁comp
    have hcont₂ : Continuous (supportFunEuclidean K₂) :=
      continuous_supportFunEuclidean hK₂ne hK₂comp
    have hint₁ : IntegrableOn (fun u ↦ supportFunEuclidean K₁ u • u) (unitClosedBall d) volume :=
      (hcont₁.smul continuous_id).continuousOn.integrableOn_compact (isCompact_unitClosedBall d)
    have hint₂ : IntegrableOn (fun u ↦ supportFunEuclidean K₂ u • u) (unitClosedBall d) volume :=
      (hcont₂.smul continuous_id).continuousOn.integrableOn_compact (isCompact_unitClosedBall d)
    have hsub_eq : steinerPointEuclidean d K₁ - steinerPointEuclidean d K₂ =
        ((d : ℝ) / M₂) • ∫ u in unitClosedBall d,
          (supportFunEuclidean K₁ u - supportFunEuclidean K₂ u) • u := by
      rw [steinerPointEuclidean_eq_integral hK₁ne hK₁comp hK₁conv,
        steinerPointEuclidean_eq_integral hK₂ne hK₂comp hK₂conv, ← smul_sub]
      congr 1
      change (∫ u in unitClosedBall d, supportFunEuclidean K₁ u • u) -
          (∫ u in unitClosedBall d, supportFunEuclidean K₂ u • u) = _
      rw [← integral_sub hint₁ hint₂]
      exact setIntegral_congr_fun isClosed_closedBall.measurableSet fun u _ ↦ (sub_smul _ _ _).symm
    have hint_norm : IntegrableOn
        (fun u ↦ ‖(supportFunEuclidean K₁ u - supportFunEuclidean K₂ u) • u‖)
        (unitClosedBall d) volume :=
      (((hcont₁.sub hcont₂).smul continuous_id).norm).continuousOn.integrableOn_compact
        (isCompact_unitClosedBall d)
    have hint_r : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ (r : ℝ) * ‖u‖ ^ 2)
        (unitClosedBall d) volume :=
      (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ (r : ℝ) * ‖u‖ ^ 2)
        |>.continuousOn.integrableOn_compact (isCompact_unitClosedBall d)
    have hnorm_int : ‖∫ u in unitClosedBall d,
        (supportFunEuclidean K₁ u - supportFunEuclidean K₂ u) • u‖ ≤ (r : ℝ) * M₂ := by
      calc
        ‖∫ u in unitClosedBall d, (supportFunEuclidean K₁ u - supportFunEuclidean K₂ u) • u‖
          ≤ ∫ u in unitClosedBall d,
              ‖(supportFunEuclidean K₁ u - supportFunEuclidean K₂ u) • u‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u in unitClosedBall d, (r : ℝ) * ‖u‖ ^ 2 := by
            refine setIntegral_mono hint_norm hint_r fun u ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            calc
              |supportFunEuclidean K₁ u - supportFunEuclidean K₂ u| * ‖u‖
                ≤ ((r : ℝ) * ‖u‖) * ‖u‖ :=
                  mul_le_mul_of_nonneg_right (hsup_diff u) (norm_nonneg u)
              _ = (r : ℝ) * ‖u‖ ^ 2 := by ring
        _ = (r : ℝ) * M₂ := integral_const_mul (r : ℝ) _
    have hnorm_le : ‖steinerPointEuclidean d K₁ - steinerPointEuclidean d K₂‖ ≤
        (d : ℝ) * (r : ℝ) := by
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc
        ((d : ℝ) / M₂) * ‖∫ u in unitClosedBall d,
            (supportFunEuclidean K₁ u - supportFunEuclidean K₂ u) • u‖
          ≤ ((d : ℝ) / M₂) * ((r : ℝ) * M₂) :=
            mul_le_mul_of_nonneg_left hnorm_int (by positivity)
        _ = (d : ℝ) * (r : ℝ) := by field_simp [hM₂_pos.ne']
    calc
      edist (steinerPointEuclidean d K₁) (steinerPointEuclidean d K₂)
        = ENNReal.ofReal ‖steinerPointEuclidean d K₁ - steinerPointEuclidean d K₂‖ := by
          rw [edist_dist, dist_eq_norm]
      _ ≤ ENNReal.ofReal ((d : ℝ) * (r : ℝ)) := ENNReal.ofReal_le_ofReal hnorm_le
      _ = (d : ℝ≥0∞) * (r : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast,
            ENNReal.ofReal_coe_nnreal]

/-- Real-valued corollary: `steinerPointEuclidean d` is `d`-Lipschitz with respect to
`Metric.hausdorffDist` on nonempty compact convex subsets of `EuclideanSpace ℝ (Fin d)`. -/
theorem dist_steinerPointEuclidean_le {d : ℕ} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hK₁ne : K₁.Nonempty) (hK₁comp : IsCompact K₁) (hK₁conv : Convex ℝ K₁)
    (hK₂ne : K₂.Nonempty) (hK₂comp : IsCompact K₂) (hK₂conv : Convex ℝ K₂) :
    dist (steinerPointEuclidean d K₁) (steinerPointEuclidean d K₂) ≤
      (d : ℝ) * hausdorffDist K₁ K₂ := by
  have hfin : hausdorffEDist K₁ K₂ ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hK₁ne hK₂ne hK₁comp.isBounded hK₂comp.isBounded
  have hdfin : (d : ℝ≥0∞) * hausdorffEDist K₁ K₂ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) hfin
  rw [dist_edist]
  calc
    (edist (steinerPointEuclidean d K₁) (steinerPointEuclidean d K₂)).toReal
      ≤ ((d : ℝ≥0∞) * hausdorffEDist K₁ K₂).toReal :=
        ENNReal.toReal_mono hdfin
          (edist_steinerPointEuclidean_le hK₁ne hK₁comp hK₁conv hK₂ne hK₂comp hK₂conv)
    _ = (d : ℝ) * hausdorffDist K₁ K₂ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl

end EuclideanBallSteiner

/-! ### 2. Auerbach-transferred selector on finite-dimensional normed spaces -/

section FiniteDimensionalBanachSelector

private lemma hausdorffEDist_image_le_of_lipschitzWith {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : X → Y} {C : ℝ≥0}
    (hf : LipschitzWith C f) {s t : Set X} (hsne : s.Nonempty) (hs : IsCompact s)
    (htne : t.Nonempty) (ht : IsCompact t) :
    hausdorffEDist (f '' s) (f '' t) ≤ (C : ℝ≥0∞) * hausdorffEDist s t := by
  have hfin : hausdorffEDist s t ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hsne htne hs.isBounded ht.isBounded
  lift hausdorffEDist s t to ℝ≥0 using hfin with r hr
  have hinc := (hausdorffEDist_le_iff_closedThickening hsne hs htne ht).mp hr.symm.le
  refine hausdorffEDist_le_of_closedThickening ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rcases mem_closedThickening_iff.mp (hinc.1 hx) with ⟨y, hy, hxy⟩
    exact mem_closedThickening_iff.mpr ⟨f y, ⟨y, hy, rfl⟩, (hf x y).trans (by gcongr)⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases mem_closedThickening_iff.mp (hinc.2 hy) with ⟨x, hx, hyx⟩
    exact mem_closedThickening_iff.mpr ⟨f x, ⟨x, hx, rfl⟩, (hf y x).trans (by gcongr)⟩

/-- Every finite-dimensional real normed space `X` with `Module.finrank ℝ X ≤ d` admits a
`max (d ^ 3) 1`-Hausdorff-Lipschitz selector on all nonempty compact convex subsets of `X`
(under standard Lean axioms), obtained by transporting `steinerPointEuclidean` along an Auerbach
basis isomorphism `X ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X))`. -/
theorem exists_lipschitz_selector_of_finrank_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {d : ℕ} (hdim : Module.finrank ℝ X ≤ d) :
    ∃ st : Set X → X,
      (∀ K : Set X, K.Nonempty → IsCompact K → Convex ℝ K → st K ∈ K) ∧
      ∀ K₁ : Set X, K₁.Nonempty → IsCompact K₁ → Convex ℝ K₁ →
        ∀ K₂ : Set X, K₂.Nonempty → IsCompact K₂ → Convex ℝ K₂ →
          edist (st K₁) (st K₂) ≤
            ((max (d ^ 3) 1 : ℕ) : ℝ≥0∞) * hausdorffEDist K₁ K₂ := by
  set n : ℕ := Module.finrank ℝ X
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · have hsub : Subsingleton X := Module.finrank_zero_iff.mp hn0
    refine ⟨fun _ ↦ 0, fun K hKne _ _ ↦ ?_, fun _ _ _ _ _ _ _ _ ↦ by simp⟩
    obtain ⟨x₀, hx₀⟩ := hKne
    exact hsub.elim x₀ 0 ▸ hx₀
  · obtain ⟨b, hb⟩ := TauCeti.exists_isAuerbach_basis (𝕜 := ℝ) (E := X)
    let T : X ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).toContinuousLinearEquiv
    have hT_norm : ∀ x : X, ‖T x‖ ≤ (n : ℝ) * ‖x‖ := fun x ↦ by
      have hsq : ‖T x‖ ^ 2 ≤ ((n : ℝ) * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow]
        have hsum_le : ∑ i : Fin n, ‖T x i‖ ^ 2 ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : ‖T x i‖ ≤ ‖x‖ := hb.norm_repr_le x i
          nlinarith [norm_nonneg (T x i), norm_nonneg x]
        have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
          nlinarith
        calc
          ∑ i : Fin n, ‖T x i‖ ^ 2 ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := hsum_le
          _ = (n : ℝ) * ‖x‖ ^ 2 := by simp [nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hn_le_sq (sq_nonneg ‖x‖)
      nlinarith [norm_nonneg (T x), show 0 ≤ (n : ℝ) * ‖x‖ by positivity]
    have hTsymm_norm : ∀ y : EuclideanSpace ℝ (Fin n), ‖T.symm y‖ ≤ (n : ℝ) * ‖y‖ := fun y ↦ by
      set x : X := T.symm y
      have hrepr : ∀ i : Fin n, b.repr x i = y i := fun i ↦
        congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (T.apply_symm_apply y)
      calc
        ‖x‖ ≤ ∑ i : Fin n, ‖b.repr x i‖ := hb.norm_le_sum_norm_repr x
        _ = ∑ i : Fin n, ‖y i‖ := Finset.sum_congr rfl fun i _ ↦ by rw [hrepr i]
        _ ≤ ∑ _i : Fin n, ‖y‖ := Finset.sum_le_sum fun i _ ↦ PiLp.norm_apply_le y i
        _ = (n : ℝ) * ‖y‖ := by simp [nsmul_eq_mul]
    have hT_lip : LipschitzWith (n : ℝ≥0) T := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [NNReal.coe_natCast, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hT_norm (x₁ - x₂)
    have hTsymm_lip : LipschitzWith (n : ℝ≥0) T.symm := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [NNReal.coe_natCast, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hTsymm_norm (y₁ - y₂)
    refine ⟨fun K ↦ T.symm (steinerPointEuclidean n (T '' K)),
      fun K hKne hKcomp hKconv ↦ ?_,
      fun K₁ hK₁ne hK₁comp hK₁conv K₂ hK₂ne hK₂comp hK₂conv ↦ ?_⟩
    · dsimp only
      rcases steinerPointEuclidean_mem (hKne.image T) (hKcomp.image T.continuous)
        (hKconv.linear_image T.toLinearMap) with ⟨x, hx, hx_eq⟩
      rw [← hx_eq, T.symm_apply_apply]
      exact hx
    · have hst := edist_steinerPointEuclidean_le (hK₁ne.image T) (hK₁comp.image T.continuous)
        (hK₁conv.linear_image T.toLinearMap) (hK₂ne.image T) (hK₂comp.image T.continuous)
        (hK₂conv.linear_image T.toLinearMap)
      have hn3_le : n ^ 3 ≤ max (d ^ 3) 1 := (Nat.pow_le_pow_left hdim 3).trans (le_max_left _ _)
      calc
        edist (T.symm (steinerPointEuclidean n (T '' K₁)))
            (T.symm (steinerPointEuclidean n (T '' K₂)))
          ≤ ((n : ℝ≥0) : ℝ≥0∞) *
              edist (steinerPointEuclidean n (T '' K₁)) (steinerPointEuclidean n (T '' K₂)) :=
            hTsymm_lip _ _
        _ ≤ (n : ℝ≥0∞) * ((n : ℝ≥0∞) * hausdorffEDist (T '' K₁) (T '' K₂)) := by
            rw [ENNReal.coe_natCast]; gcongr
        _ ≤ (n : ℝ≥0∞) * ((n : ℝ≥0∞) * (((n : ℝ≥0) : ℝ≥0∞) * hausdorffEDist K₁ K₂)) := by
            gcongr
            exact hausdorffEDist_image_le_of_lipschitzWith hT_lip hK₁ne hK₁comp hK₂ne hK₂comp
        _ = ((n ^ 3 : ℕ) : ℝ≥0∞) * hausdorffEDist K₁ K₂ := by
            rw [ENNReal.coe_natCast]; push_cast; ring
        _ ≤ ((max (d ^ 3) 1 : ℕ) : ℝ≥0∞) * hausdorffEDist K₁ K₂ := by
            gcongr

/-- Selection theorem (under standard Lean axioms) for `γ`-cores in any finite-dimensional real
normed vector space `X` with `Module.finrank ℝ X ≤ d`, achieving global Lipschitz constant
`((max (d ^ 3) 1 : ℕ) : ℝ≥0) * γ`. -/
theorem exists_lipschitzSelection_of_isGammaCore_of_finrank_le {M X : Type*}
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {d m : ℕ} (hdim : Module.finrank ℝ X ≤ d) {γ : ℝ≥0} {F G : M → Set X}
    (hcore : IsGammaCore m γ F G) :
    HasLipschitzSelection F (((max (d ^ 3) 1 : ℕ) : ℝ≥0) * γ) := by
  obtain ⟨st, hst_mem, hst_lip⟩ := exists_lipschitz_selector_of_finrank_le hdim
  obtain ⟨-, hG_mem, hGF, hG_lip⟩ := hcore
  refine ⟨fun x ↦ st (G x),
    fun x ↦ hGF x (hst_mem _ (hG_mem x).1 (hG_mem x).2.1 (hG_mem x).2.2.1), fun x y ↦ ?_⟩
  calc
    edist (st (G x)) (st (G y))
      ≤ ((max (d ^ 3) 1 : ℕ) : ℝ≥0∞) * hausdorffEDist (G x) (G y) :=
        hst_lip _ (hG_mem x).1 (hG_mem x).2.1 (hG_mem x).2.2.1
          _ (hG_mem y).1 (hG_mem y).2.1 (hG_mem y).2.2.1
    _ ≤ ((max (d ^ 3) 1 : ℕ) : ℝ≥0∞) * ((γ : ℝ≥0∞) * edist x y) := by gcongr; exact hG_lip x y
    _ = ((((max (d ^ 3) 1 : ℕ) : ℝ≥0) * γ : ℝ≥0) : ℝ≥0∞) * edist x y := by
        rw [ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc]

end FiniteDimensionalBanachSelector

/-! ### 3. Finite-subfamily Hausdorff-Lipschitz selection in arbitrary normed spaces -/

section FinsetSelector

private lemma finrank_finsetSup_le {α X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : Finset α) (W : α → Submodule ℝ X) [∀ a, FiniteDimensional ℝ (W a)] (k : ℕ)
    (hle : ∀ a ∈ S, Module.finrank ℝ (W a) ≤ k) :
    Module.finrank ℝ (S.sup W : Submodule ℝ X) ≤ S.card * k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.card_empty, zero_mul]
    simp
  | @insert a s ha ih =>
    have ha_le : Module.finrank ℝ (W a) ≤ k := hle a (Finset.mem_insert_self a s)
    have hs_le : Module.finrank ℝ (s.sup W : Submodule ℝ X) ≤ s.card * k :=
      ih fun b hb ↦ hle b (Finset.mem_insert_of_mem hb)
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul]
    exact (Submodule.finrank_add_le_finrank_add_finrank (W a) (s.sup W)).trans (by omega)

/-- **Finite-subfamily Hausdorff-Lipschitz selector (under standard Lean axioms).** For every
dimension bound `m : ℕ`, every cardinality bound `N : ℕ`, every real normed vector space `X`
(possibly infinite-dimensional), and every finite subfamily
`S : Finset {K : Set X // K ∈ compactConvexDimLe m X}` of cardinality `S.card ≤ N`, there exists a
selection `f : S → X` satisfying `f s ∈ s.val.val` for all `s : S` and
`edist (f s) (f t) ≤ max ((N * (m + 1)) ^ 3) 1 * hausdorffEDist s.val.val t.val.val` for all
`s, t : S`. -/
theorem exists_finset_lipschitz_selector_compactConvexDimLe (m N : ℕ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Finset {K : Set X // K ∈ compactConvexDimLe m X}) (hS : S.card ≤ N) :
    ∃ f : S → X, (∀ s : S, f s ∈ s.val.val) ∧
      ∀ s t : S, edist (f s) (f t) ≤
        ((max ((N * (m + 1)) ^ 3) 1 : ℕ) : ℝ≥0∞) * hausdorffEDist s.val.val t.val.val := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨K₀, hK₀⟩
  · exact ⟨fun s ↦ (Finset.notMem_empty s.val s.property).elim,
      fun s ↦ (Finset.notMem_empty s.val s.property).elim,
      fun s _ ↦ (Finset.notMem_empty s.val s.property).elim⟩
  · obtain ⟨x₀, hx₀⟩ := K₀.property.1
    let y : {K : Set X // K ∈ compactConvexDimLe m X} → X := fun K ↦ K.property.1.choose
    have hy : ∀ K : {K : Set X // K ∈ compactConvexDimLe m X}, y K ∈ K.val :=
      fun K ↦ K.property.1.choose_spec
    let W : {K : Set X // K ∈ compactConvexDimLe m X} → Submodule ℝ X :=
      fun K ↦ vectorSpan ℝ K.val ⊔ Submodule.span ℝ ({y K - x₀} : Set X)
    have hW_fin : ∀ K : {K : Set X // K ∈ compactConvexDimLe m X},
        FiniteDimensional ℝ (W K) ∧ Module.finrank ℝ (W K) ≤ m + 1 := by
      intro K
      have hrk : Module.rank ℝ (vectorSpan ℝ K.val) ≤ (m : Cardinal) := by
        rw [← direction_affineSpan]
        exact K.property.2.2.2
      have : FiniteDimensional ℝ (vectorSpan ℝ K.val) :=
        Module.rank_lt_aleph0_iff.mp (hrk.trans_lt Cardinal.natCast_lt_aleph0)
      have hvs_le : Module.finrank ℝ (vectorSpan ℝ K.val) ≤ m := by
        have hcast :
            ((Module.finrank ℝ (vectorSpan ℝ K.val) : ℕ) : Cardinal) ≤ (m : Cardinal) := by
          rw [Module.finrank_eq_rank]
          exact hrk
        exact Nat.cast_le.mp hcast
      have : FiniteDimensional ℝ (Submodule.span ℝ ({y K - x₀} : Set X)) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
      have hsp_le : Module.finrank ℝ (Submodule.span ℝ ({y K - x₀} : Set X)) ≤ 1 := by
        simpa using finrank_span_le_card ({y K - x₀} : Set X)
      refine ⟨Submodule.finiteDimensional_sup _ _, ?_⟩
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)
    have : ∀ K : {K : Set X // K ∈ compactConvexDimLe m X}, FiniteDimensional ℝ (W K) :=
      fun K ↦ (hW_fin K).1
    let V : Submodule ℝ X := S.sup W
    have hV_le : Module.finrank ℝ V ≤ S.card * (m + 1) :=
      finrank_finsetSup_le S W (m + 1) fun K _ ↦ (hW_fin K).2
    have hV_dim : Module.finrank ℝ V ≤ N * (m + 1) :=
      hV_le.trans (Nat.mul_le_mul_right (m + 1) hS)
    let ι : V → X := fun v ↦ x₀ + v.val
    have hι_isom : Isometry ι := fun v₁ v₂ ↦ by
      change edist (x₀ + v₁.val) (x₀ + v₂.val) = edist v₁ v₂
      rw [edist_add_left, Subtype.edist_eq]
    have hsub_mem : ∀ (s : S) {z : X}, z ∈ s.val.val → z - x₀ ∈ V := by
      intro s z hz
      have hzW : z - x₀ ∈ W s.val := by
        have hdecomp : z - x₀ = (z - y s.val) + (y s.val - x₀) := by abel
        rw [hdecomp]
        exact (W s.val).add_mem
          (Submodule.mem_sup_left
            (by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hz (hy s.val)))
          (Submodule.mem_sup_right (Submodule.subset_span rfl))
      exact (Finset.le_sup (f := W) s.property) hzW
    let L : S → Set V := fun s ↦ ι ⁻¹' s.val.val
    have hL_image : ∀ s : S, ι '' L s = s.val.val := by
      intro s
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact hv
      · intro hz
        refine ⟨⟨z - x₀, hsub_mem s hz⟩, ?_, add_sub_cancel x₀ z⟩
        change x₀ + (z - x₀) ∈ s.val.val
        rwa [add_sub_cancel]
    have hL_ne : ∀ s : S, (L s).Nonempty := by
      intro s
      obtain ⟨z, hz⟩ := s.val.property.1
      refine ⟨⟨z - x₀, hsub_mem s hz⟩, ?_⟩
      change x₀ + (z - x₀) ∈ s.val.val
      rwa [add_sub_cancel]
    have hL_comp : ∀ s : S, IsCompact (L s) := by
      intro s
      let g : s.val.val → V := fun z ↦ ⟨z.val - x₀, hsub_mem s z.property⟩
      have hg_cont : Continuous g :=
        (continuous_subtypeVal.sub continuous_const).subtype_mk fun z ↦ hsub_mem s z.property
      have hcomp_dom : CompactSpace s.val.val := isCompact_iff_compactSpace.mp s.val.property.2.1
      have hrange : Set.range g = L s := by
        ext v
        constructor
        · rintro ⟨⟨z, hz⟩, rfl⟩
          change x₀ + (z - x₀) ∈ s.val.val
          rwa [add_sub_cancel]
        · intro hv
          refine ⟨⟨x₀ + v.val, hv⟩, Subtype.ext ?_⟩
          simp [g]
      rw [← hrange]
      exact isCompact_range hg_cont
    have hL_conv : ∀ s : S, Convex ℝ (L s) := by
      intro s v₁ hv₁ v₂ hv₂ a b ha hb hab
      change x₀ + (a • v₁.val + b • v₂.val) ∈ s.val.val
      have hlin : x₀ + (a • v₁.val + b • v₂.val) = a • (x₀ + v₁.val) + b • (x₀ + v₂.val) := by
        have h1 : x₀ = (a + b) • x₀ := by rw [hab, one_smul]
        conv_lhs => rw [h1]
        rw [add_smul, smul_add, smul_add]
        abel
      rw [hlin]
      exact s.val.property.2.2.1 hv₁ hv₂ ha hb hab
    obtain ⟨stV, hstV_mem, hstV_lip⟩ := exists_lipschitz_selector_of_finrank_le (X := V) hV_dim
    refine ⟨fun s ↦ ι (stV (L s)),
      fun s ↦ hstV_mem (L s) (hL_ne s) (hL_comp s) (hL_conv s), fun s t ↦ ?_⟩
    rw [hι_isom.edist_eq]
    calc
      edist (stV (L s)) (stV (L t))
        ≤ ((max ((N * (m + 1)) ^ 3) 1 : ℕ) : ℝ≥0∞) * hausdorffEDist (L s) (L t) :=
          hstV_lip (L s) (hL_ne s) (hL_comp s) (hL_conv s)
            (L t) (hL_ne t) (hL_comp t) (hL_conv t)
      _ = ((max ((N * (m + 1)) ^ 3) 1 : ℕ) : ℝ≥0∞) * hausdorffEDist s.val.val t.val.val := by
          rw [← hausdorffEDist_image hι_isom, hL_image s, hL_image t]

end FinsetSelector

end Metric
