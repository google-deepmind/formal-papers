module

public import PaperLib.Analysis.FunctionSpace.ContDiffSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Compactness of `C^{m+1}` Balls in `C^m`

On the symmetric unit interval `PaperLib.ContDiffCompactMap.symmUnitInterval`
(`U = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1) 1}`) and any radius `R ≥ 3`, the image of
the closed ball of radius `R` in `PaperLib.ContDiffCompactMap (m + 1) U ℝ` inside
`PaperLib.ContDiffCompactMap m U ℝ` is neither closed nor compact
(`PaperLib.ContDiffCompactMap.not_isClosed_cSucc_ball`,
`PaperLib.ContDiffCompactMap.not_isCompact_cSucc_ball`), witnessed by rescaled `m`-fold iterated
antiderivatives of `u ↦ Real.sqrt (u 0 ^ 2 + (n + 1 : ℝ)⁻¹)` converging in `C^m` to the `m`-fold
antiderivative of `u ↦ |u 0|`.

## Main definitions

* `PaperLib.ContDiffCompactMap.symmUnitInterval`: canonical symmetric unit interval
  `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1) 1}`.
* `PaperLib.ContDiffCompactMap.instCompactSpaceSymmUnitInterval`,
  `PaperLib.ContDiffCompactMap.instFactConvexSymmUnitInterval`,
  `PaperLib.ContDiffCompactMap.instFactNonemptyInteriorSymmUnitInterval`,
  `PaperLib.ContDiffCompactMap.instFactUniqueDiffOnSymmUnitInterval`: compactness and scoped
  convexity, nonempty-interior, and unique-differentiability instances for
  `PaperLib.ContDiffCompactMap.symmUnitInterval`.

## Main results

* `PaperLib.ContDiffCompactMap.symmUnitInterval_def`,
  `PaperLib.ContDiffCompactMap.mem_symmUnitInterval_iff`: definitional and membership
  characterizations of `PaperLib.ContDiffCompactMap.symmUnitInterval`.
* `PaperLib.ContDiffCompactMap.not_isClosed_cSucc_ball`,
  `PaperLib.ContDiffCompactMap.not_isCompact_cSucc_ball`,
  `PaperLib.ContDiffCompactMap.not_isCompact_cSucc_ball_symmUnitInterval`: non-closedness and
  non-compactness of the `C^{m+1}` closed ball inside `C^m`.

## References

* S. Lang, *Real and Functional Analysis*, Springer, 1993,
  doi:10.1007/978-1-4612-0897-6.
* J. B. Conway, *A Course in Functional Analysis*, Springer, 1985,
  doi:10.1007/978-1-4757-3828-5.
* M. Fabian, P. Habala, P. Hájek, V. Montesinos, and V. Zizler, *Banach Space Theory*, Springer,
  2010, doi:10.1007/978-1-4419-7515-7.
* Jochen Schmid, Miltiadis Poursanidis, *Approximate solutions of convex semi-infinite
  optimization problems in finitely many iterations*, arXiv:2105.08417 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff

namespace PaperLib

namespace ContDiffCompactMap

open scoped PaperLib.ContDiffCompactMap

section NonCompactness

private def euclidFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rfl

private lemma euclidFinOneEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclidFinOneEquiv x = x 0 :=
  rfl

private lemma euclidFinOneEquiv_symm_apply_zero (t : ℝ) : (euclidFinOneEquiv.symm t) 0 = t :=
  rfl

private lemma isCompact_interval_preimage :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  have heq : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1} =
      euclidFinOneEquiv.symm '' Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hx ↦ ⟨x 0, hx, euclidFinOneEquiv.symm_apply_apply x⟩,
      fun ⟨t, ht, htx⟩ ↦ by subst htx; exact ht⟩
  rw [heq]
  exact isCompact_Icc.image euclidFinOneEquiv.symm.continuous

private lemma convex_interval_preimage :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1} :=
  (convex_Icc (-1 : ℝ) 1).linear_preimage euclidFinOneEquiv.toLinearMap

private lemma nonempty_interior_interval_preimage :
    (interior {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1}).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨euclidFinOneEquiv ⁻¹' Set.Ioo (-1 : ℝ) 1, ?_,
    isOpen_Ioo.preimage euclidFinOneEquiv.continuous, by norm_num [euclidFinOneEquiv]⟩⟩
  intro x hx
  exact Set.Ioo_subset_Icc_self hx

/-- Canonical compact convex interval domain `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ [-1, 1]}`. -/
@[expose] def symmUnitInterval : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional expansion of `PaperLib.ContDiffCompactMap.symmUnitInterval`. -/
theorem symmUnitInterval_def :
    symmUnitInterval = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1} :=
  rfl

/-- Membership characterization for `PaperLib.ContDiffCompactMap.symmUnitInterval`. -/
@[simp, grind =]
theorem mem_symmUnitInterval_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ symmUnitInterval ↔ -1 ≤ x 0 ∧ x 0 ≤ 1 :=
  Iff.rfl

/-- Compactness of `PaperLib.ContDiffCompactMap.symmUnitInterval`. -/
instance instCompactSpaceSymmUnitInterval : CompactSpace symmUnitInterval :=
  isCompact_iff_compactSpace.mp isCompact_interval_preimage

/-- Convexity `Fact` instance for `PaperLib.ContDiffCompactMap.symmUnitInterval`. -/
scoped instance instFactConvexSymmUnitInterval : Fact (Convex ℝ symmUnitInterval) :=
  ⟨convex_interval_preimage⟩

/-- Nonempty-interior `Fact` instance for `PaperLib.ContDiffCompactMap.symmUnitInterval`. -/
scoped instance instFactNonemptyInteriorSymmUnitInterval :
    Fact (interior symmUnitInterval).Nonempty :=
  ⟨nonempty_interior_interval_preimage⟩

/-- Unique-differentiability `Fact` instance for `PaperLib.ContDiffCompactMap.symmUnitInterval`. -/
scoped instance instFactUniqueDiffOnSymmUnitInterval : Fact (UniqueDiffOn ℝ symmUnitInterval) :=
  ⟨uniqueDiffOn_convex convex_interval_preimage nonempty_interior_interval_preimage⟩

private def iterAntideriv (δ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t ↦ Real.sqrt (t ^ 2 + δ)
  | k + 1 => fun t ↦ ∫ s in (0 : ℝ)..t, iterAntideriv δ k s

private lemma continuous_and_hasDerivAt_iterAntideriv {δ : ℝ} :
    ∀ k : ℕ, Continuous (iterAntideriv δ k) ∧
      ∀ t : ℝ, HasDerivAt (iterAntideriv δ (k + 1)) (iterAntideriv δ k t) t := by
  intro k
  induction k with
  | zero =>
    have hc : Continuous (iterAntideriv δ 0) := by
      change Continuous fun t : ℝ ↦ Real.sqrt (t ^ 2 + δ)
      fun_prop
    refine ⟨hc, fun t ↦ ?_⟩
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  | succ k ih =>
    have hc : Continuous (iterAntideriv δ (k + 1)) :=
      continuous_iff_continuousAt.mpr fun t ↦ (ih.2 t).continuousAt
    refine ⟨hc, fun t ↦ ?_⟩
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma continuous_iterAntideriv (δ : ℝ) (k : ℕ) : Continuous (iterAntideriv δ k) :=
  (continuous_and_hasDerivAt_iterAntideriv k).1

private lemma hasDerivAt_iterAntideriv (δ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (iterAntideriv δ (k + 1)) (iterAntideriv δ k t) t :=
  (continuous_and_hasDerivAt_iterAntideriv k).2 t

private lemma contDiff_iterAntideriv_pos {δ : ℝ} (hδ : 0 < δ) :
    ∀ k : ℕ, ContDiff ℝ (k + 1 : ℕ) (iterAntideriv δ k) := by
  intro k
  induction k with
  | zero =>
    have h0 : ContDiff ℝ ∞ (iterAntideriv δ 0) :=
      ((contDiff_id.pow 2).add contDiff_const).sqrt fun t ↦ by positivity
    exact h0.of_le (WithTop.coe_le_coe.mpr le_top)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun t ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ 1 (iterAntideriv δ k t),
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ 1).contDiff.comp ih, fun t ↦ ?_⟩
    convert (hasDerivAt_iterAntideriv δ k t).hasFDerivAt using 1
    ext; simp

private lemma contDiff_iterAntideriv_zero :
    ∀ k : ℕ, ContDiff ℝ k (iterAntideriv 0 k) := by
  intro k
  induction k with
  | zero => exact contDiff_zero.mpr (continuous_iterAntideriv 0 0)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun t ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ 1 (iterAntideriv 0 k t),
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ 1).contDiff.comp ih, fun t ↦ ?_⟩
    convert (hasDerivAt_iterAntideriv 0 k t).hasFDerivAt using 1
    ext; simp

private lemma iteratedDeriv_iterAntideriv (δ : ℝ) :
    ∀ j k : ℕ, j ≤ k → iteratedDeriv j (iterAntideriv δ k) = iterAntideriv δ (k - j) := by
  intro j
  induction j with
  | zero => intro k _; simp
  | succ j ih =>
    intro k hjk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hjk)
    rw [iteratedDeriv_succ', funext fun t ↦ (hasDerivAt_iterAntideriv δ k' t).deriv]
    simpa [Nat.succ_sub_succ_eq_sub] using ih k' (Nat.le_of_succ_le_succ hjk)

private lemma abs_deriv_iterAntideriv_zero_le_one {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |deriv (iterAntideriv δ 0) t| ≤ 1 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + δ) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const δ)
  have hpos : 0 < t ^ 2 + δ := by positivity
  have hsq : HasDerivAt (iterAntideriv δ 0) (2 * t / (2 * Real.sqrt (t ^ 2 + δ))) t :=
    h1.sqrt hpos.ne'
  rw [hsq.deriv, show 2 * t / (2 * Real.sqrt (t ^ 2 + δ)) = t / Real.sqrt (t ^ 2 + δ) by ring,
    abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos)]
  refine (div_le_one (Real.sqrt_pos.mpr hpos)).mpr ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hδ.le)

private lemma abs_iterAntideriv_le_sqrt_two {δ : ℝ} (hδ1 : δ ≤ 1) :
    ∀ k : ℕ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iterAntideriv δ k t| ≤ Real.sqrt 2 := by
  intro k
  induction k with
  | zero =>
    intro t ht
    have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    rw [iterAntideriv, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  | succ k ih =>
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.Icc (-1 : ℝ) 1 := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨hs0, hst⟩ | ⟨hst, hs0⟩
      · exact ⟨by linarith, hst.trans ht.2⟩
      · exact ⟨ht.1.trans hst, by linarith⟩
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := iterAntideriv δ k) (C := Real.sqrt 2) fun s hs ↦ by
        simpa only [Real.norm_eq_abs] using ih s (hsub (Set.uIoc_subset_uIcc hs))
    rw [sub_zero, Real.norm_eq_abs] at hint
    have ht1 : |t| ≤ 1 := abs_le.mpr ht
    exact hint.trans (mul_le_of_le_one_right (Real.sqrt_nonneg 2) ht1)

private lemma abs_iterAntideriv_sub_le {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ∀ k : ℕ, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |iterAntideriv δ k t - iterAntideriv 0 k t| ≤ Real.sqrt δ := by
  intro k
  induction k with
  | zero =>
    intro t _
    change |Real.sqrt (t ^ 2 + δ) - Real.sqrt (t ^ 2 + 0)| ≤ Real.sqrt δ
    rw [add_zero]
    have hle : Real.sqrt (t ^ 2) ≤ Real.sqrt (t ^ 2 + δ) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right hδ0)
    have hadd : Real.sqrt (t ^ 2 + δ) ≤ Real.sqrt (t ^ 2) + Real.sqrt δ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [Real.mul_self_sqrt (sq_nonneg t), Real.mul_self_sqrt hδ0,
          Real.sqrt_nonneg (t ^ 2), Real.sqrt_nonneg δ]⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  | succ k ih =>
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.Icc (-1 : ℝ) 1 := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨hs0, hst⟩ | ⟨hst, hs0⟩
      · exact ⟨by linarith, hst.trans ht.2⟩
      · exact ⟨ht.1.trans hst, by linarith⟩
    change |(∫ s in (0 : ℝ)..t, iterAntideriv δ k s) -
        (∫ s in (0 : ℝ)..t, iterAntideriv 0 k s)| ≤ Real.sqrt δ
    rw [← intervalIntegral.integral_sub
      ((continuous_iterAntideriv δ k).intervalIntegrable 0 t)
      ((continuous_iterAntideriv 0 k).intervalIntegrable 0 t)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s ↦ iterAntideriv δ k s - iterAntideriv 0 k s) (C := Real.sqrt δ) fun s hs ↦ by
        simpa only [Real.norm_eq_abs] using ih s (hsub (Set.uIoc_subset_uIcc hs))
    rw [sub_zero, Real.norm_eq_abs] at hint
    exact hint.trans (mul_le_of_le_one_right (Real.sqrt_nonneg δ) (abs_le.mpr ht))

private def cSuccApproxScale (m : ℕ) : ℝ :=
  if m = 0 then 1 else (m + 2 : ℝ)⁻¹

private lemma cSuccApproxScale_pos (m : ℕ) : 0 < cSuccApproxScale m := by
  dsimp [cSuccApproxScale]; split_ifs <;> positivity

private def cSuccApproxSeq (m n : ℕ) : ContDiffCompactMap (m + 1) symmUnitInterval ℝ :=
  mkOfContDiff (m + 1) symmUnitInterval
    (g := fun x : EuclideanSpace ℝ (Fin 1) ↦
      cSuccApproxScale m * iterAntideriv ((n + 1 : ℝ)⁻¹) m (x 0))
    (contDiff_const.mul ((contDiff_iterAntideriv_pos (by positivity) m).comp
      euclidFinOneEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff))

private def cSuccApproxLim (m : ℕ) : ContDiffCompactMap m symmUnitInterval ℝ :=
  mkOfContDiff m symmUnitInterval
    (g := fun x : EuclideanSpace ℝ (Fin 1) ↦ cSuccApproxScale m * iterAntideriv 0 m (x 0))
    (contDiff_const.mul ((contDiff_iterAntideriv_zero m).comp
      euclidFinOneEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff))

private lemma cSuccApproxSeq_mem_closedBall (m : ℕ) {R : ℝ} (hR : 3 ≤ R) (n : ℕ) :
    cSuccApproxSeq m n ∈
      Metric.closedBall (0 : ContDiffCompactMap (m + 1) symmUnitInterval ℝ) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  let c := cSuccApproxScale m
  have hc_pos : 0 < c := cSuccApproxScale_pos m
  have hδ0 : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  have hδ1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hnorm_deriv : ∀ j ≤ m + 1, ∀ u : symmUnitInterval,
      ‖(cSuccApproxSeq m n).derivWithin j u‖ =
        |c| * |iteratedDeriv j (iterAntideriv ((n + 1 : ℝ)⁻¹) m) (u.val 0)| :=
    fun j hj u ↦ by
      dsimp only [cSuccApproxSeq]
      rw [derivWithin_mkOfContDiff hj]
      have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦
          c * iterAntideriv ((n + 1 : ℝ)⁻¹) m (x 0)) =
          (fun t : ℝ ↦ c * iterAntideriv ((n + 1 : ℝ)⁻¹) m t) ∘ euclidFinOneEquiv := rfl
      rw [hcomp, euclidFinOneEquiv.norm_iteratedFDeriv_comp_right,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      change ‖iteratedDeriv j (c • iterAntideriv ((n + 1 : ℝ)⁻¹) m) (u.val 0)‖ = _
      rw [iteratedDeriv_const_smul_field, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsqrt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  by_cases hm0 : m = 0
  · subst hm0
    have hc1 : c = 1 := rfl
    have hbound : ‖cSuccApproxSeq 0 n‖ ≤ Real.sqrt 2 + 1 := by
      refine (norm_le_sum_bound (cSuccApproxSeq 0 n) (C := fun j ↦ if j = 0 then Real.sqrt 2 else 1)
        (fun j _ ↦ by split_ifs <;> positivity) fun j hj u ↦ ?_).trans_eq
        (by simp [Finset.sum_range_succ])
      rw [hnorm_deriv j hj u, hc1, abs_one, one_mul]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · simpa using abs_iterAntideriv_le_sqrt_two hδ1 0 (u.val 0) u.property
      · simpa using abs_deriv_iterAntideriv_zero_le_one hδ0 (u.val 0)
    linarith
  · have hcm : c = (m + 2 : ℝ)⁻¹ := by simp [c, cSuccApproxScale, hm0]
    have hbound : ‖cSuccApproxSeq m n‖ ≤ ∑ _j ∈ Finset.range (m + 2), c * Real.sqrt 2 := by
      refine norm_le_sum_bound (cSuccApproxSeq m n) (fun _ _ ↦ by positivity) fun j hj u ↦ ?_
      rw [hnorm_deriv j hj u, abs_of_pos hc_pos]
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      rcases lt_or_eq_of_le hj with hj_lt | rfl
      · rw [iteratedDeriv_iterAntideriv _ j m (Nat.lt_succ_iff.mp hj_lt)]
        exact abs_iterAntideriv_le_sqrt_two hδ1 _ (u.val 0) u.property
      · rw [iteratedDeriv_succ, iteratedDeriv_iterAntideriv _ m m le_rfl, Nat.sub_self]
        exact (abs_deriv_iterAntideriv_zero_le_one hδ0 (u.val 0)).trans
          (Real.one_le_sqrt.mpr (by norm_num))
    have hsum : (∑ _j ∈ Finset.range (m + 2), c * Real.sqrt 2) = Real.sqrt 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcm, Nat.cast_add,
        Nat.cast_ofNat]
      field_simp
    linarith

private lemma tendsto_cSuccApproxSeq (m : ℕ) :
    Tendsto (fun n ↦ ofLeCLM (Nat.le_succ m) (cSuccApproxSeq m n))
      atTop (𝓝 (cSuccApproxLim m)) := by
  let c := cSuccApproxScale m
  have hc_pos : 0 < c := cSuccApproxScale_pos m
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n : ℕ, ‖ofLeCLM (Nat.le_succ m) (cSuccApproxSeq m n) - cSuccApproxLim m‖ ≤
      (m + 1 : ℝ) * c * Real.sqrt ((n + 1 : ℝ)⁻¹) := fun n ↦ by
    refine (norm_le_sum_bound (ofLeCLM (Nat.le_succ m) (cSuccApproxSeq m n) - cSuccApproxLim m)
      (C := fun _ ↦ c * Real.sqrt ((n + 1 : ℝ)⁻¹))
      (fun _ _ ↦ by positivity) fun j hj u ↦ ?_).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])
    dsimp only [cSuccApproxSeq, cSuccApproxLim]
    rw [derivWithin_sub hj, ofLeCLM_apply, derivWithin_ofLe,
      derivWithin_mkOfContDiff (hj.trans (Nat.le_succ m)), derivWithin_mkOfContDiff hj]
    have heq : iteratedFDeriv ℝ j (fun x : EuclideanSpace ℝ (Fin 1) ↦
          c * iterAntideriv ((n + 1 : ℝ)⁻¹) m (x 0)) u.val -
        iteratedFDeriv ℝ j (fun x : EuclideanSpace ℝ (Fin 1) ↦
          c * iterAntideriv 0 m (x 0)) u.val =
        iteratedFDeriv ℝ j (fun x : EuclideanSpace ℝ (Fin 1) ↦
          (c * iterAntideriv ((n + 1 : ℝ)⁻¹) m (x 0) -
            c * iterAntideriv 0 m (x 0))) u.val := by
      have h1 : ContDiff ℝ j (fun x : EuclideanSpace ℝ (Fin 1) ↦
          c * iterAntideriv ((n + 1 : ℝ)⁻¹) m (x 0)) :=
        (contDiff_const.mul ((contDiff_iterAntideriv_pos (by positivity) m).comp
          (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) (𝕜 := ℝ) 0).contDiff)).of_le
          (by exact_mod_cast hj.trans (Nat.le_succ m))
      have h2 : ContDiff ℝ j (fun x : EuclideanSpace ℝ (Fin 1) ↦
          c * iterAntideriv 0 m (x 0)) :=
        (contDiff_const.mul ((contDiff_iterAntideriv_zero m).comp
          (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) (𝕜 := ℝ) 0).contDiff)).of_le
          (by exact_mod_cast hj)
      exact (iteratedFDeriv_sub_apply h1.contDiffAt h2.contDiffAt).symm
    rw [heq]
    have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦
          c * iterAntideriv ((n + 1 : ℝ)⁻¹) m (x 0) - c * iterAntideriv 0 m (x 0)) =
        (fun t : ℝ ↦ c * (iterAntideriv ((n + 1 : ℝ)⁻¹) m t - iterAntideriv 0 m t)) ∘
          euclidFinOneEquiv := by
      ext x
      simp only [Function.comp_apply, euclidFinOneEquiv_apply, mul_sub]
    rw [hcomp, euclidFinOneEquiv.norm_iteratedFDeriv_comp_right,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedDeriv j (c • (iterAntideriv ((n + 1 : ℝ)⁻¹) m -
        iterAntideriv 0 m)) (u.val 0)‖ ≤ _
    rw [iteratedDeriv_const_smul_field, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
      iteratedDeriv_sub
        ((contDiff_iterAntideriv_pos (by positivity) m).of_le
          (by exact_mod_cast hj.trans (Nat.le_succ m))).contDiffAt
        ((contDiff_iterAntideriv_zero m).of_le (by exact_mod_cast hj)).contDiffAt,
      iteratedDeriv_iterAntideriv _ j m hj, iteratedDeriv_iterAntideriv _ j m hj,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (abs_iterAntideriv_sub_le (by positivity) (m - j) (u.val 0) u.property) hc_pos.le
  have hsqrt_tend : Tendsto (fun n : ℕ ↦ (m + 1 : ℝ) * c * Real.sqrt ((n + 1 : ℝ)⁻¹))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.mul (hinv.sqrt)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hsqrt_tend

/-- **Non-closedness of the `C^{m+1}` ball in `C^m`.** On
`U = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1) 1}` and any `R ≥ 3`, the image of the
`ContDiffCompactMap (m + 1) U ℝ` closed ball of radius `R` inside `ContDiffCompactMap m U ℝ` is
not closed. -/
theorem not_isClosed_cSucc_ball (m : ℕ) {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU : U = {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}) {R : ℝ} (hR : 3 ≤ R)
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    [Fact (m + 1 = 0 ∨ UniqueDiffOn ℝ U)] :
    ¬ IsClosed (ofLeCLM (U := U) (F := ℝ) (Nat.le_succ m) ''
      Metric.closedBall (0 : ContDiffCompactMap (m + 1) U ℝ) R) := by
  have hU_symm : U = symmUnitInterval := hU
  subst hU_symm
  rcases Subsingleton.elim ‹CompactSpace symmUnitInterval› instCompactSpaceSymmUnitInterval with rfl
  intro hclosed
  let c := cSuccApproxScale m
  have hc_pos : 0 < c := cSuccApproxScale_pos m
  have hvLim_mem : cSuccApproxLim m ∈ ofLeCLM (U := symmUnitInterval) (F := ℝ) (Nat.le_succ m) ''
      Metric.closedBall (0 : ContDiffCompactMap (m + 1) symmUnitInterval ℝ) R := by
    have hcl := hclosed.mem_of_tendsto (tendsto_cSuccApproxSeq m)
      (Eventually.of_forall fun n ↦ ⟨cSuccApproxSeq m n, cSuccApproxSeq_mem_closedBall m hR n, rfl⟩)
    convert hcl using 2
  obtain ⟨h, -, hh_eq⟩ := hvLim_mem
  let φ : ℝ → ℝ := fun t ↦ Function.extend Subtype.val h 0 (euclidFinOneEquiv.symm t)
  have hφ_cd : ContDiffOn ℝ (m + 1 : ℕ) φ (Set.Ioo (-1 : ℝ) 1) := by
    refine h.contDiffOn.comp
      euclidFinOneEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn ?_
    intro t ht
    change (euclidFinOneEquiv.symm t) 0 ∈ Set.Icc (-1 : ℝ) 1
    rw [euclidFinOneEquiv_symm_apply_zero]
    exact Set.Ioo_subset_Icc_self ht
  have hφ_at0 : ContDiffAt ℝ (m + 1 : ℕ) φ 0 :=
    hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num))
  have hdiff_iter : DifferentiableAt ℝ (iteratedDeriv m φ) 0 := by
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m φ) 0 :=
      hφ_at0.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)
    have heq : iteratedDeriv m φ =
        fun t ↦ ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ) ℝ (fun _ ↦ 1)
          (iteratedFDeriv ℝ m φ t) := rfl
    rw [heq]
    exact (ContinuousLinearMap.differentiableAt _).comp 0 hd
  have hφ_ev : φ =ᶠ[𝓝 0] fun t ↦ c * iterAntideriv 0 m t := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)] with t ht
    have hmem : euclidFinOneEquiv.symm t ∈ symmUnitInterval := by
      change (euclidFinOneEquiv.symm t) 0 ∈ Set.Icc (-1 : ℝ) 1
      rw [euclidFinOneEquiv_symm_apply_zero]
      exact Set.Ioo_subset_Icc_self ht
    change Function.extend Subtype.val h 0 (euclidFinOneEquiv.symm t) = _
    rw [Subtype.val_injective.extend_apply _ _ ⟨_, hmem⟩]
    have hval := DFunLike.congr_fun hh_eq ⟨euclidFinOneEquiv.symm t, hmem⟩
    rw [ofLeCLM_apply, ofLe_apply] at hval
    dsimp only [cSuccApproxLim] at hval
    rw [mkOfContDiff_apply, euclidFinOneEquiv_symm_apply_zero] at hval
    exact hval
  have hiter_ev : iteratedDeriv m φ =ᶠ[𝓝 0] fun t ↦ c * |t| := by
    refine (hφ_ev.iteratedFDeriv ℝ m).mono fun t ht ↦ ?_
    have hpt : iteratedDeriv m φ t = iteratedDeriv m (fun s ↦ c * iterAntideriv 0 m s) t := by
      simp only [iteratedDeriv, ht]
    rw [hpt]
    change iteratedDeriv m (c • iterAntideriv 0 m) t = c * |t|
    rw [iteratedDeriv_const_smul_field, iteratedDeriv_iterAntideriv 0 m m le_rfl, Nat.sub_self m]
    change c * Real.sqrt (t ^ 2 + 0) = c * |t|
    rw [add_zero, Real.sqrt_sq_eq_abs]
  have hdiff_abs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hinv := (hdiff_iter.congr_of_eventuallyEq hiter_ev.symm).const_mul c⁻¹
    have hfun : (fun x : ℝ ↦ c⁻¹ * (c * |x|)) = (abs : ℝ → ℝ) := by ext x; simp [hc_pos.ne']
    rwa [hfun] at hinv
  exact not_differentiableAt_abs_zero hdiff_abs

/-- **Non-compactness of the `C^{m+1}` ball in `C^m`.** On
`U = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1) 1}` and any `R ≥ 3`, the image of the
`ContDiffCompactMap (m + 1) U ℝ` closed ball of radius `R` inside `ContDiffCompactMap m U ℝ` is
not compact. -/
theorem not_isCompact_cSucc_ball (m : ℕ) {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU : U = {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}) {R : ℝ} (hR : 3 ≤ R)
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    [Fact (m + 1 = 0 ∨ UniqueDiffOn ℝ U)] :
    ¬ IsCompact (ofLeCLM (U := U) (F := ℝ) (Nat.le_succ m) ''
      Metric.closedBall (0 : ContDiffCompactMap (m + 1) U ℝ) R) :=
  fun hcomp ↦ not_isClosed_cSucc_ball m hU hR hcomp.isClosed

/-- Specialization of `not_isCompact_cSucc_ball` to `symmUnitInterval`. -/
theorem not_isCompact_cSucc_ball_symmUnitInterval (m : ℕ) {R : ℝ} (hR : 3 ≤ R) :
    ¬ IsCompact (ofLeCLM (U := symmUnitInterval) (F := ℝ) (Nat.le_succ m) ''
      Metric.closedBall (0 : ContDiffCompactMap (m + 1) symmUnitInterval ℝ) R) :=
  not_isCompact_cSucc_ball m (U := symmUnitInterval) rfl hR

end NonCompactness

end ContDiffCompactMap

end PaperLib
