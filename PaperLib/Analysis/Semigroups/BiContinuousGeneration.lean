module

public import PaperLib.Analysis.Semigroups.BiContinuous
public import TauCeti.Analysis.Normed.Operator.LinearPMap.Yosida

import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generator Theory and Dyadic Riemann Integral for Bi-Continuous Semigroups

This module develops the dyadic Riemann integral on sequentially `S.Mixed`-complete Saks spaces
and the infinitesimal generator of a bi-continuous semigroup, all proved under standard Lean axioms.

## Main declarations

* `LocallyConvex.SaksSpace.seqIntervalIntegral`: dyadic Riemann integral of a norm-bounded
  `S.coarseTopology`-continuous curve in a sequentially `S.Mixed`-complete Saks space, with
  `LocallyConvex.SaksSpace.strongDual_coarse_seqIntervalIntegral`, norm and seminorm bounds,
  linearity, additivity, change-of-variables, and improper-integral Cauchy tail criterion.
* `LocallyConvex.BiContinuousSemigroup.generator`: the infinitesimal generator, with
  `LocallyConvex.BiContinuousSemigroup.mem_generator_domain_iff_tendsto_mixed`,
  `LocallyConvex.BiContinuousSemigroup.mem_generator_domain_iff_tendsto_of_seqEq`,
  `LocallyConvex.BiContinuousSemigroup.integral_orbit_mem_generator_domain`,
  `LocallyConvex.BiContinuousSemigroup.sub_eq_seqIntervalIntegral_generator`,
  `LocallyConvex.BiContinuousSemigroup.isBiClosed_generator`, and
  `LocallyConvex.BiContinuousSemigroup.isBiDenseDomain_generator`.

## References

* Karsten Kruse, Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous
  semigroups*, arXiv:2206.00887 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped NNReal

universe u v

namespace LocallyConvex

/-! ### 1. Dyadic Riemann Integral on Sequentially `S.Mixed`-Complete Saks Spaces -/

section SeqRiemannIntegral

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

private lemma seminorm_sum_le {ι R M : Type*} [NormedField R] [AddCommGroup M] [Module R M]
    (p : Seminorm R M) (s : Finset ι) (f : ι → M) : p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)

private lemma sum_range_mul {M : Type*} [AddCommMonoid M] (a k : ℕ) (g : ℕ → M) :
    ∑ i ∈ Finset.range (a * k), g i = ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range k, g (x * k + y) :=
  by induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma dyadicPt_mem {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hk : k ≤ 2 ^ n) :
    a + (k : ℝ) * ((b - a) / 2 ^ n) ∈ Icc a b := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have hle : (k : ℝ) * ((b - a) / (2 : ℝ) ^ n) ≤ b - a := by
    rw [mul_div_assoc', div_le_iff₀ h2, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (sub_nonneg.mpr hab)
  linarith

private def seqRiemannSum (f : ℝ → X) (a b : ℝ) (n : ℕ) : X :=
  algebraMap ℝ 𝕜 ((b - a) / 2 ^ n) •
    ∑ k ∈ Finset.range (2 ^ n), f (a + (k : ℝ) * ((b - a) / 2 ^ n))

private def realRiemannSum (g : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / 2 ^ n) * ∑ k ∈ Finset.range (2 ^ n), g (a + (k : ℝ) * ((b - a) / 2 ^ n))

omit [CompleteSpace X] in
private lemma norm_seqRiemannSum_le {f : ℝ → X} {a b M : ℝ} (hab : a ≤ b)
    (hbd : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) (n : ℕ) :
    ‖seqRiemannSum (𝕜 := 𝕜) f a b n‖ ≤ (b - a) * M := by
  have hpos : 0 ≤ (b - a) / (2 : ℝ) ^ n := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  rw [seqRiemannSum, norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg hpos]
  have hsum : ‖∑ k ∈ Finset.range (2 ^ n), f (a + (k : ℝ) * ((b - a) / 2 ^ n))‖ ≤
      (2 ^ n : ℝ) * M := (norm_sum_le _ _).trans <| by
    have hconst : ∑ _k ∈ Finset.range (2 ^ n), M = (2 ^ n : ℝ) * M := by
      simp [Finset.sum_const, nsmul_eq_mul]
    exact (Finset.sum_le_sum fun k hk ↦
      hbd _ (dyadicPt_mem hab (Finset.mem_range.mp hk).le)).trans_eq hconst
  exact (mul_le_mul_of_nonneg_left hsum hpos).trans_eq (by field_simp)

omit [CompleteSpace X] in
private lemma nsmul_two_pow_eq (d : ℕ) (y : X) :
    (2 ^ d : ℕ) • y = algebraMap ℝ 𝕜 (2 ^ d : ℝ) • y := by
  rw [← Nat.cast_smul_eq_nsmul 𝕜 (2 ^ d) y]
  congr 1; norm_cast

omit [CompleteSpace X] in
private lemma seqRiemannSum_sub_seminorm_le {f : ℝ → X} {a b ε : ℝ} (hab : a ≤ b)
    (p : Seminorm 𝕜 X) {n m : ℕ} (hnm : n ≤ m)
    (hosc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u - v| ≤ (b - a) / 2 ^ n → p (f u - f v) ≤ ε) :
    p (seqRiemannSum (𝕜 := 𝕜) f a b m - seqRiemannSum (𝕜 := 𝕜) f a b n) ≤ (b - a) * ε := by
  set d := m - n
  have hm : 2 ^ m = 2 ^ n * 2 ^ d := by rw [← pow_add, Nat.add_sub_cancel' hnm]
  have hstep_m : 0 ≤ (b - a) / 2 ^ m := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hscale : (b - a) / (2 ^ m : ℝ) * (2 ^ d : ℝ) = (b - a) / 2 ^ n := by
    rw [show (2 ^ m : ℝ) = (2 ^ n : ℝ) * (2 ^ d : ℝ) by exact_mod_cast hm]; field_simp
  have hn_eq : seqRiemannSum (𝕜 := 𝕜) f a b n =
      algebraMap ℝ 𝕜 ((b - a) / 2 ^ m) • ∑ k ∈ Finset.range (2 ^ n),
        ∑ _j ∈ Finset.range (2 ^ d), f (a + (k : ℝ) * ((b - a) / 2 ^ n)) := by
    dsimp only [seqRiemannSum]
    simp only [Finset.sum_const, Finset.card_range, ← Finset.smul_sum]
    have hsm : (2 ^ d : ℕ) • ∑ k ∈ Finset.range (2 ^ n), f (a + (k : ℝ) * ((b - a) / 2 ^ n)) =
        algebraMap ℝ 𝕜 (2 ^ d : ℝ) •
          ∑ k ∈ Finset.range (2 ^ n), f (a + (k : ℝ) * ((b - a) / 2 ^ n)) :=
      nsmul_two_pow_eq d _
    rw [hsm, smul_smul, ← RingHom.map_mul, hscale]
  have hm_eq : seqRiemannSum (𝕜 := 𝕜) f a b m =
      algebraMap ℝ 𝕜 ((b - a) / 2 ^ m) • ∑ k ∈ Finset.range (2 ^ n),
        ∑ j ∈ Finset.range (2 ^ d), f (a + ((k * 2 ^ d + j : ℕ) : ℝ) * ((b - a) / 2 ^ m)) := by
    dsimp only [seqRiemannSum]; conv_lhs => rw [hm, sum_range_mul]
  rw [hm_eq, hn_eq, ← smul_sub, ← Finset.sum_sub_distrib, map_smul_eq_mul, norm_algebraMap',
    Real.norm_eq_abs, abs_of_nonneg hstep_m]
  have hterm : ∀ k ∈ Finset.range (2 ^ n), p (∑ j ∈ Finset.range (2 ^ d),
      f (a + ((k * 2 ^ d + j : ℕ) : ℝ) * ((b - a) / 2 ^ m)) -
      ∑ _j ∈ Finset.range (2 ^ d), f (a + (k : ℝ) * ((b - a) / 2 ^ n))) ≤ (2 ^ d : ℝ) * ε := by
    intro k hk; rw [Finset.mem_range] at hk; rw [← Finset.sum_sub_distrib]
    have hterm2 : ∀ j ∈ Finset.range (2 ^ d),
        p (f (a + ((k * 2 ^ d + j : ℕ) : ℝ) * ((b - a) / 2 ^ m)) -
          f (a + (k : ℝ) * ((b - a) / 2 ^ n))) ≤ ε := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hk_le : k * 2 ^ d + j ≤ 2 ^ m := by
        rw [hm]; nlinarith [Nat.le_sub_one_of_lt hk, Nat.one_le_two_pow (n := d)]
      refine hosc _ (dyadicPt_mem hab hk_le) _ (dyadicPt_mem hab hk.le) ?_
      rw [show (a + ((k * 2 ^ d + j : ℕ) : ℝ) * ((b - a) / 2 ^ m)) -
          (a + (k : ℝ) * ((b - a) / 2 ^ n)) = (j : ℝ) * ((b - a) / 2 ^ m) by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_mul, ← hscale]; ring,
        abs_of_nonneg (mul_nonneg j.cast_nonneg hstep_m), ← hscale]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hstep_m).trans_eq (mul_comm _ _)
    exact (seminorm_sum_le p _ _).trans ((Finset.sum_le_sum hterm2).trans_eq (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]))
  have hsum : p (∑ k ∈ Finset.range (2 ^ n), (∑ j ∈ Finset.range (2 ^ d),
      f (a + ((k * 2 ^ d + j : ℕ) : ℝ) * ((b - a) / 2 ^ m)) -
      ∑ _j ∈ Finset.range (2 ^ d), f (a + (k : ℝ) * ((b - a) / 2 ^ n)))) ≤ (2 ^ m : ℝ) * ε :=
    (seminorm_sum_le p _ _).trans ((Finset.sum_le_sum hterm).trans_eq
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]; rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnm]))
  exact (mul_le_mul_of_nonneg_left hsum hstep_m).trans_eq (by field_simp)

private lemma tendsto_realRiemannSum {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    Tendsto (realRiemannSum g a b) atTop (𝓝 (∫ s in a..b, g s)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by simp [realRiemannSum])
  · have hba : 0 < b - a := sub_pos.mpr hlt
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / (2 * (b - a))) (by positivity)
    obtain ⟨N, hN⟩ := tendsto_atTop_nhds.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (b - a))
      (Iio δ) (by simpa using hδ) isOpen_Iio
    refine ⟨N, fun n hn ↦ ?_⟩
    let pt : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / 2 ^ n)
    have hpt_sub (k : ℕ) : pt (k + 1) - pt k = (b - a) / 2 ^ n := by
      dsimp only [pt]; push_cast; ring
    have hpt_le (k : ℕ) : pt k ≤ pt (k + 1) := by
      linarith [hpt_sub k, show 0 < (b - a) / (2 : ℝ) ^ n by positivity]
    have hint : ∀ k < 2 ^ n, IntervalIntegrable g MeasureTheory.volume (pt k) (pt (k + 1)) :=
      fun k hk ↦ (hg.mono (uIcc_of_le (hpt_le k) ▸ Icc_subset_Icc (dyadicPt_mem hab hk.le).1
        (dyadicPt_mem hab hk).2)).intervalIntegrable
    have hsum_int : ∫ s in a..b, g s =
        ∑ k ∈ Finset.range (2 ^ n), ∫ s in pt k..pt (k + 1), g s := by
      rw [← show pt 0 = a by simp [pt], ← show pt (2 ^ n) = b by
        dsimp only [pt]; push_cast
        rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0), add_sub_cancel],
        ← intervalIntegral.sum_integral_adjacent_intervals hint]
    have hsum_rs : realRiemannSum g a b n =
        ∑ k ∈ Finset.range (2 ^ n), ∫ _s in pt k..pt (k + 1), g (pt k) := by
      simp only [intervalIntegral.integral_const, hpt_sub, smul_eq_mul, ← Finset.mul_sum,
        realRiemannSum, pt]
    rw [Real.dist_eq, hsum_rs, hsum_int, ← Finset.sum_sub_distrib]
    have hlt_δ : (b - a) / 2 ^ n < δ := by
      have hN' := hN n hn; rwa [one_div, inv_pow, ← div_eq_mul_inv] at hN'
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        |(∫ _s in pt k..pt (k + 1), g (pt k)) - ∫ s in pt k..pt (k + 1), g s| ≤
          ε / (2 * (b - a)) * ((b - a) / 2 ^ n) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk), ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
        (by rw [hpt_sub, abs_of_nonneg (by positivity)])
      rw [uIoc_of_le (hpt_le k)] at hs
      refine (huc (pt k) (dyadicPt_mem hab hk.le) s
        ⟨(dyadicPt_mem hab hk.le).1.trans hs.1.le, hs.2.trans (dyadicPt_mem hab hk).2⟩ ?_).le
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.1]), neg_sub]
      exact (sub_le_sub_right hs.2 _).trans_lt (by rwa [hpt_sub])
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hterm).trans_lt
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]; field_simp; linarith))

private lemma tendsto_realRiemannSum_𝕜 {g : ℝ → 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun n ↦ algebraMap ℝ 𝕜 ((b - a) / 2 ^ n) •
      ∑ k ∈ Finset.range (2 ^ n), g (a + (k : ℝ) * ((b - a) / 2 ^ n)))
      atTop (𝓝 (∫ s in a..b, g s)) := by
  have hint_ioc : IntegrableOn g (Ioc a b) volume := by
    have hi : IntervalIntegrable g MeasureTheory.volume a b :=
      (hg.mono (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
    have hdef := hi.def'
    rwa [uIoc_of_le hab] at hdef
  have hre : Tendsto (fun n ↦ (((realRiemannSum (fun s ↦ RCLike.re (g s)) a b n : ℝ) : 𝕜)))
      atTop (𝓝 (((∫ s in a..b, RCLike.re (g s) : ℝ) : 𝕜))) :=
    (RCLike.continuous_ofReal.tendsto _).comp
      (tendsto_realRiemannSum hab (RCLike.continuous_re.comp_continuousOn hg))
  have him : Tendsto (fun n ↦ (((realRiemannSum (fun s ↦ RCLike.im (g s)) a b n : ℝ) : 𝕜) *
      (RCLike.I : 𝕜))) atTop (𝓝 (((∫ s in a..b, RCLike.im (g s) : ℝ) : 𝕜) * (RCLike.I : 𝕜))) :=
    ((RCLike.continuous_ofReal.tendsto _).comp
      (tendsto_realRiemannSum hab (RCLike.continuous_im.comp_continuousOn hg))).mul_const _
  have hsum := hre.add him
  have hre_int : ((∫ s in a..b, RCLike.re (g s) : ℝ) : 𝕜) =
      ((RCLike.re (∫ s in a..b, g s) : ℝ) : 𝕜) := by
    congr 1; simp only [intervalIntegral.integral_of_le hab]; exact _root_.integral_re hint_ioc
  have him_int : ((∫ s in a..b, RCLike.im (g s) : ℝ) : 𝕜) =
      ((RCLike.im (∫ s in a..b, g s) : ℝ) : 𝕜) := by
    congr 1; simp only [intervalIntegral.integral_of_le hab]; exact _root_.integral_im hint_ioc
  rw [hre_int, him_int, RCLike.re_add_im] at hsum
  refine hsum.congr fun n ↦ ?_
  dsimp only [realRiemannSum]
  rw [← RCLike.re_add_im (algebraMap ℝ 𝕜 ((b - a) / 2 ^ n) •
    ∑ k ∈ Finset.range (2 ^ n), g (a + (k : ℝ) * ((b - a) / 2 ^ n)))]
  simp only [smul_eq_mul, map_mul, map_sum, RCLike.algebraMap_eq_ofReal, RCLike.mul_re,
    RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, RCLike.mul_im, add_zero]

/-- Hahn--Banach point separation for `S.Coarse` via `StrongDual 𝕜 S.Coarse`. -/
theorem SaksSpace.eq_of_forall_strongDual_coarse_eq (S : SaksSpace 𝕜 X) {x y : X}
    (h : ∀ φ : StrongDual 𝕜 S.Coarse,
      φ (toWithLinTop 𝕜 S.coarseTopology x) = φ (toWithLinTop 𝕜 S.coarseTopology y)) : x = y := by
  let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
  let _ : IsScalarTower ℝ 𝕜 X := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : SMul ℝ S.Coarse := SMul.comp S.Coarse (algebraMap ℝ 𝕜)
  let _ : Module ℝ S.Coarse := Module.compHom S.Coarse (algebraMap ℝ 𝕜)
  let _ : IsScalarTower ℝ 𝕜 S.Coarse := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hreal : IsHausdorffLCS ℝ S.coarseTopology := S.isHausdorffLCS_coarse.toReal
  let _ : ContinuousSMul ℝ S.Coarse := hreal.toContinuousSMul
  let _ : PolynormableSpace ℝ S.Coarse := hreal.toPolynormableSpace
  let _ : LocallyConvexSpace ℝ S.Coarse :=
    (PolynormableSpace.withSeminorms ℝ S.Coarse).toLocallyConvexSpace
  let _ : T2Space S.Coarse := hreal.toT2Space
  by_contra hne
  have hne' : toWithLinTop 𝕜 S.coarseTopology x ≠ toWithLinTop 𝕜 S.coarseTopology y :=
    fun heq ↦ hne (congrArg (toWithLinTop 𝕜 S.coarseTopology).symm heq)
  obtain ⟨fr, hfr⟩ := geometric_hahn_banach_point_point (E := S.Coarse) hne'
  have heq := congrArg RCLike.re (h (fr.extendRCLike))
  rw [StrongDual.re_extendRCLike_apply, StrongDual.re_extendRCLike_apply] at heq
  exact hfr.ne heq

/-- Dyadic Riemann integral on `[a, b]` in a sequentially `S.Mixed`-complete Saks space `S`.
Whenever `f` is `S.coarseTopology`-continuous and norm-bounded on `[a, b]`, the dyadic Riemann
sums converge in `S.Mixed` to `S.seqIntervalIntegral f a b`. -/
def SaksSpace.seqIntervalIntegral (S : SaksSpace 𝕜 X) (f : ℝ → X) (a b : ℝ) : X :=
  (toWithLinTop 𝕜 S.mixedTopology).symm
    (limUnder atTop (fun n ↦ toWithLinTop 𝕜 S.mixedTopology (seqRiemannSum (𝕜 := 𝕜) f a b n)))

private lemma tendsto_seqRiemannSum_mixed (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {f : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a b))
    (hf_bdd : Bornology.IsBounded (f '' Icc a b)) :
    Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology (seqRiemannSum (𝕜 := 𝕜) f a b n))
      atTop (𝓝 (toWithLinTop 𝕜 S.mixedTopology (S.seqIntervalIntegral f a b))) := by
  let _ : IsTopologicalAddGroup S.Coarse := S.isHausdorffLCS_coarse.toIsTopologicalAddGroup
  obtain ⟨M₀, hM₀⟩ := hf_bdd.exists_norm_le
  let M : ℝ := max M₀ 0
  have hbd : ∀ s ∈ Icc a b, ‖f s‖ ≤ M := fun s hs ↦
    (hM₀ (f s) (mem_image_of_mem f hs)).trans (le_max_left M₀ 0)
  have hcauchy_coarse : CauchySeq (fun n ↦ toWithLinTop 𝕜 S.coarseTopology
      (seqRiemannSum (𝕜 := 𝕜) f a b n)) := by
    have hws := PolynormableSpace.withSeminorms 𝕜 S.Coarse
    rw [CauchySeq, cauchy_map_iff, uniformity_eq_comap_nhds_zero S.Coarse, tendsto_comap_iff]
    refine ⟨inferInstance, (hws.tendsto_nhds _ 0).mpr fun p ε hε ↦ ?_⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact Eventually.of_forall fun ⟨m, n⟩ ↦ by simp [seqRiemannSum, hε]
    · have hba : 0 < b - a := sub_pos.mpr hlt
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
      rw [UniformContinuousOn, uniformity_eq_comap_nhds_zero S.Coarse, tendsto_comap_iff] at huc
      obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.mp (Filter.mem_inf_principal.mp
        ((hws.tendsto_nhds _ 0).mp huc p (ε / (2 * (b - a))) (by positivity)))
      obtain ⟨N, hN⟩ := tendsto_atTop_nhds.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (b - a))
        (Iio δ) (by simpa using hδ) isOpen_Iio
      filter_upwards [prod_mem_prod (eventually_ge_atTop N) (eventually_ge_atTop N)] with ⟨m, n⟩
        ⟨hm, hn⟩
      dsimp only [Function.comp_apply] at hm hn ⊢; rw [sub_zero, map_sub_rev]
      let p₀ : Seminorm 𝕜 X := p.val.comp (toWithLinTop 𝕜 S.coarseTopology).toLinearMap
      have hosc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u - v| ≤ (b - a) / 2 ^ min m n →
          p₀ (f u - f v) ≤ ε / (2 * (b - a)) := fun u hu v hv huv ↦ by
        have hlt_δ : (b - a) / 2 ^ min m n < δ := by
          have hN' : (b - a) * (1 / 2 : ℝ) ^ min m n < δ := hN (min m n) (le_min hm hn)
          rwa [one_div, inv_pow, ← div_eq_mul_inv] at hN'
        have hd : dist v u < δ := by simpa [Real.dist_eq, abs_sub_comm] using huv.trans_lt hlt_δ
        have hmem : p.val (toWithLinTop 𝕜 S.coarseTopology (f u) -
            toWithLinTop 𝕜 S.coarseTopology (f v) - 0) < ε / (2 * (b - a)) := @hδU v u hd ⟨hv, hu⟩
        rw [sub_zero] at hmem; exact le_of_lt hmem
      have hbound : p₀ (seqRiemannSum (𝕜 := 𝕜) f a b m - seqRiemannSum (𝕜 := 𝕜) f a b n) ≤
          (b - a) * (ε / (2 * (b - a))) := by
        rcases le_total n m with hnm | hmn
        · exact seqRiemannSum_sub_seminorm_le hab p₀ hnm (by simpa [min_eq_right hnm] using hosc)
        · rw [map_sub_rev]
          exact seqRiemannSum_sub_seminorm_le hab p₀ hmn (by simpa [min_eq_left hmn] using hosc)
      exact hbound.trans_lt (by field_simp; linarith)
  have hcauchy_mix : CauchySeq (fun n ↦ toWithLinTop 𝕜 S.mixedTopology
      (seqRiemannSum (𝕜 := 𝕜) f a b n)) := by
    let _ : IsTopologicalAddGroup S.Mixed := S.isHausdorffLCS_mixed.toIsTopologicalAddGroup
    have hws := (isSeminormSystem_mixedSeminorms 𝕜 S.coarseTopology).withSeminorms
    rw [CauchySeq, cauchy_map_iff, uniformity_eq_comap_nhds_zero S.Mixed, tendsto_comap_iff]
    refine ⟨inferInstance, (hws.tendsto_nhds _ 0).mpr fun q ε hε ↦ ?_⟩
    let R : ℝ := (b - a) * M + 1
    have hR_pos : 0 < R := by
      have hM_nn : 0 ≤ M := le_max_right M₀ 0
      have := sub_nonneg.mpr hab; positivity
    obtain ⟨p, hp_cont, hp_le⟩ :=
      (mem_mixedSeminorms_iff.mp q.property) (ε / (4 * R)) (by positivity)
    let p_c : Seminorm 𝕜 S.Coarse := p.comp (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap
    rw [CauchySeq, cauchy_map_iff, uniformity_eq_comap_nhds_zero S.Coarse,
      tendsto_comap_iff] at hcauchy_coarse
    have hmem := ((PolynormableSpace.withSeminorms 𝕜 S.Coarse).tendsto_nhds _ 0).mp
      hcauchy_coarse.2 ⟨p_c, hp_cont⟩ (ε / 2) (half_pos hε)
    filter_upwards [hmem] with ⟨m, n⟩ hmn
    dsimp only [Function.comp_apply] at hmn ⊢; rw [sub_zero, map_sub_rev] at hmn
    have hnorm_diff :
        ‖seqRiemannSum (𝕜 := 𝕜) f a b m - seqRiemannSum (𝕜 := 𝕜) f a b n‖ ≤ 2 * R := by
      have h1 := norm_seqRiemannSum_le (𝕜 := 𝕜) hab hbd m
      have h2 := norm_seqRiemannSum_le (𝕜 := 𝕜) hab hbd n
      exact (norm_sub_le _ _).trans (by linarith)
    have h1 : p (seqRiemannSum (𝕜 := 𝕜) f a b m - seqRiemannSum (𝕜 := 𝕜) f a b n) < ε / 2 := by
      simpa [p_c] using hmn
    have h2 : (ε / (4 * R)) *
        ‖seqRiemannSum (𝕜 := 𝕜) f a b m - seqRiemannSum (𝕜 := 𝕜) f a b n‖ ≤ ε / 2 := by
      calc (ε / (4 * R)) * ‖seqRiemannSum (𝕜 := 𝕜) f a b m - seqRiemannSum (𝕜 := 𝕜) f a b n‖
          ≤ (ε / (4 * R)) * (2 * R) := mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
        _ = ε / 2 := by field_simp [hR_pos.ne']; norm_num
    have hlt : q.val (seqRiemannSum (𝕜 := 𝕜) f a b m - seqRiemannSum (𝕜 := 𝕜) f a b n) < ε := by
      linarith [hp_le (seqRiemannSum (𝕜 := 𝕜) f a b m - seqRiemannSum (𝕜 := 𝕜) f a b n)]
    rw [sub_zero]
    change q.val (seqRiemannSum (𝕜 := 𝕜) f a b n - seqRiemannSum (𝕜 := 𝕜) f a b m) < ε
    rw [map_sub_rev]
    exact hlt
  obtain ⟨z, hz⟩ := IsSeqComplete.cauchySeq_tendsto _ hcauchy_mix
  rw [SaksSpace.seqIntervalIntegral, toWithLinTop_apply_symm, hz.limUnder_eq]
  exact hz

private lemma tendsto_seqRiemannSum_coarse (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {f : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a b))
    (hf_bdd : Bornology.IsBounded (f '' Icc a b)) :
    Tendsto (fun n ↦ toWithLinTop 𝕜 S.coarseTopology (seqRiemannSum (𝕜 := 𝕜) f a b n))
      atTop (𝓝 (toWithLinTop 𝕜 S.coarseTopology (S.seqIntervalIntegral f a b))) :=
  (S.tendsto_mixedTopology_iff.mp (tendsto_seqRiemannSum_mixed S hab hf_cont hf_bdd)).2

/-- Strong-dual evaluation of `S.seqIntervalIntegral`:
`φ (∫ₐᵇ f(s) ds) = ∫ₐᵇ φ(f(s)) ds` for every `φ : StrongDual 𝕜 S.Coarse`. -/
theorem SaksSpace.strongDual_coarse_seqIntervalIntegral (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {f : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a b))
    (hf_bdd : Bornology.IsBounded (f '' Icc a b)) (φ : StrongDual 𝕜 S.Coarse) :
    φ (toWithLinTop 𝕜 S.coarseTopology (S.seqIntervalIntegral f a b)) =
      ∫ s in a..b, φ (toWithLinTop 𝕜 S.coarseTopology (f s)) :=
  tendsto_nhds_unique (((φ.continuous.tendsto _).comp
      (tendsto_seqRiemannSum_coarse S hab hf_cont hf_bdd)).congr fun n ↦ by
    simp [seqRiemannSum, _root_.map_smul, _root_.map_sum])
    (tendsto_realRiemannSum_𝕜 hab (φ.continuous.comp_continuousOn hf_cont))

/-- Uniform norm bound for `S.seqIntervalIntegral` on `[a, b]`. -/
theorem SaksSpace.norm_seqIntervalIntegral_le (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {f : ℝ → X} {a b M : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a b))
    (hbd : ∀ s ∈ Icc a b, ‖f s‖ ≤ M) :
    ‖S.seqIntervalIntegral f a b‖ ≤ (b - a) * M := by
  have hf_bdd : Bornology.IsBounded (f '' Icc a b) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hbd s hs⟩
  have hcl : IsClosed ((toWithLinTop 𝕜 S.coarseTopology).symm ⁻¹'
      Metric.closedBall (0 : X) ((b - a) * M)) :=
    S.isClosed_closedBall_coarse _
  have hmem : ∀ n : ℕ, toWithLinTop 𝕜 S.coarseTopology (seqRiemannSum (𝕜 := 𝕜) f a b n) ∈
      (toWithLinTop 𝕜 S.coarseTopology).symm ⁻¹' Metric.closedBall (0 : X) ((b - a) * M) :=
    fun n ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using norm_seqRiemannSum_le hab hbd n
  have hball := hcl.mem_of_tendsto (tendsto_seqRiemannSum_coarse S hab hf_cont hf_bdd)
    (Eventually.of_forall hmem)
  simpa [Metric.mem_closedBall, dist_zero_right] using hball

/-- Dyadic Riemann integral of a constant curve on `[a, b]`. -/
theorem SaksSpace.seqIntervalIntegral_const (S : SaksSpace 𝕜 X) (c : X) {a b : ℝ} (_hab : a ≤ b) :
    S.seqIntervalIntegral (fun _ ↦ c) a b = algebraMap ℝ 𝕜 (b - a) • c := by
  have hlim : Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology
      (seqRiemannSum (𝕜 := 𝕜) (fun _ ↦ c) a b n)) atTop
      (𝓝 (toWithLinTop 𝕜 S.mixedTopology (algebraMap ℝ 𝕜 (b - a) • c))) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
      dsimp only [seqRiemannSum]
      rw [Finset.sum_const, Finset.card_range, nsmul_two_pow_eq (𝕜 := 𝕜), smul_smul,
        ← RingHom.map_mul, div_mul_cancel₀ _ (by positivity)])
  dsimp only [SaksSpace.seqIntervalIntegral]
  rw [hlim.limUnder_eq, toWithLinTop_symm_apply]

/-- Congruence of `S.seqIntervalIntegral` for curves agreeing on `Icc a b`. -/
theorem SaksSpace.seqIntervalIntegral_congr (S : SaksSpace 𝕜 X)
    {f g : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hfg : ∀ s ∈ Icc a b, f s = g s) :
    S.seqIntervalIntegral f a b = S.seqIntervalIntegral g a b := by
  have hsum : (fun n ↦ toWithLinTop 𝕜 S.mixedTopology (seqRiemannSum (𝕜 := 𝕜) f a b n)) =
      fun n ↦ toWithLinTop 𝕜 S.mixedTopology (seqRiemannSum (𝕜 := 𝕜) g a b n) := by
    funext n; congr 1; simp only [seqRiemannSum]; congr 1
    exact Finset.sum_congr rfl fun k hk ↦ hfg _ (dyadicPt_mem hab (Finset.mem_range.mp hk).le)
  dsimp only [SaksSpace.seqIntervalIntegral]
  rw [hsum]

/-- Additivity of `S.seqIntervalIntegral` in the integrand. -/
theorem SaksSpace.seqIntervalIntegral_add (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {f g : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a b))
    (hf_bdd : Bornology.IsBounded (f '' Icc a b))
    (hg_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (g s)) (Icc a b))
    (hg_bdd : Bornology.IsBounded (g '' Icc a b)) :
    S.seqIntervalIntegral (fun s ↦ f s + g s) a b =
      S.seqIntervalIntegral f a b + S.seqIntervalIntegral g a b := by
  let _ : IsTopologicalAddGroup S.Coarse := S.isHausdorffLCS_coarse.toIsTopologicalAddGroup
  have hadd_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s + g s)) (Icc a b) :=
    (hf_cont.add hg_cont).congr fun s _ ↦ by rw [map_add]; rfl
  have hadd_bdd : Bornology.IsBounded ((fun s ↦ f s + g s) '' Icc a b) := by
    obtain ⟨Mf, hMf⟩ := hf_bdd.exists_norm_le; obtain ⟨Mg, hMg⟩ := hg_bdd.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨Mf + Mg, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hMf _ (mem_image_of_mem f hs))
      (hMg _ (mem_image_of_mem g hs)))
  refine S.eq_of_forall_strongDual_coarse_eq fun φ ↦ ?_
  have hint_f : IntervalIntegrable (fun s ↦ φ (toWithLinTop 𝕜 S.coarseTopology (f s))) volume a b :=
    ((φ.continuous.comp_continuousOn hf_cont).mono (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have hint_g : IntervalIntegrable (fun s ↦ φ (toWithLinTop 𝕜 S.coarseTopology (g s))) volume a b :=
    ((φ.continuous.comp_continuousOn hg_cont).mono (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  rw [map_add, _root_.map_add,
    S.strongDual_coarse_seqIntervalIntegral hab hadd_cont hadd_bdd φ,
    S.strongDual_coarse_seqIntervalIntegral hab hf_cont hf_bdd φ,
    S.strongDual_coarse_seqIntervalIntegral hab hg_cont hg_bdd φ,
    ← intervalIntegral.integral_add hint_f hint_g]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [map_add, _root_.map_add]

/-- Scalar homogeneity of `S.seqIntervalIntegral`. -/
theorem SaksSpace.seqIntervalIntegral_smul (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    (c : 𝕜) {f : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a b))
    (hf_bdd : Bornology.IsBounded (f '' Icc a b)) :
    S.seqIntervalIntegral (fun s ↦ c • f s) a b = c • S.seqIntervalIntegral f a b := by
  have hc_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (c • f s)) (Icc a b) := by
    let _ : ContinuousSMul 𝕜 S.Coarse := S.isHausdorffLCS_coarse.toContinuousSMul
    exact ((continuous_const_smul c :
      Continuous fun y : S.Coarse ↦ c • y).comp_continuousOn hf_cont).congr fun s _ ↦
        (map_smul (toWithLinTop 𝕜 S.coarseTopology) c (f s)).symm
  have hc_bdd : Bornology.IsBounded ((fun s ↦ c • f s) '' Icc a b) := by
    obtain ⟨M, hM⟩ := hf_bdd.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖ * M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hM _ (mem_image_of_mem f hs)) (norm_nonneg c)
  refine S.eq_of_forall_strongDual_coarse_eq fun φ ↦ ?_
  rw [S.strongDual_coarse_seqIntervalIntegral hab hc_cont hc_bdd φ,
    map_smul, _root_.map_smul,
    S.strongDual_coarse_seqIntervalIntegral hab hf_cont hf_bdd φ,
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change φ (c • toWithLinTop 𝕜 S.coarseTopology (f s)) = _
  rw [_root_.map_smul, smul_eq_mul]

/-- Subtractivity of `S.seqIntervalIntegral` in the integrand. -/
theorem SaksSpace.seqIntervalIntegral_sub (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {f g : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a b))
    (hf_bdd : Bornology.IsBounded (f '' Icc a b))
    (hg_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (g s)) (Icc a b))
    (hg_bdd : Bornology.IsBounded (g '' Icc a b)) :
    S.seqIntervalIntegral (fun s ↦ f s - g s) a b =
      S.seqIntervalIntegral f a b - S.seqIntervalIntegral g a b := by
  let _ : ContinuousSMul 𝕜 S.Coarse := S.isHausdorffLCS_coarse.toContinuousSMul
  have hneg_cont :
      ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology ((-1 : 𝕜) • g s)) (Icc a b) :=
    ((continuous_const_smul (-1 : 𝕜) :
      Continuous fun y : S.Coarse ↦ (-1 : 𝕜) • y).comp_continuousOn hg_cont).congr fun s _ ↦
        (map_smul (toWithLinTop 𝕜 S.coarseTopology) (-1 : 𝕜) (g s)).symm
  have hneg_bdd : Bornology.IsBounded ((fun s ↦ (-1 : 𝕜) • g s) '' Icc a b) := by
    obtain ⟨M, hM⟩ := hg_bdd.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩; simpa using hM _ (mem_image_of_mem g hs)
  have hadd := S.seqIntervalIntegral_add hab hf_cont hf_bdd hneg_cont hneg_bdd
  have hsmul := S.seqIntervalIntegral_smul (-1 : 𝕜) hab hg_cont hg_bdd
  simpa [sub_eq_add_neg, neg_one_smul] using hadd.trans (by rw [hsmul, neg_one_smul])

/-- Domain additivity of `S.seqIntervalIntegral` over adjacent intervals `[a, b]` and `[b, c]`. -/
theorem SaksSpace.seqIntervalIntegral_add_adjacent (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {f : ℝ → X} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a c))
    (hf_bdd : Bornology.IsBounded (f '' Icc a c)) :
    S.seqIntervalIntegral f a b + S.seqIntervalIntegral f b c = S.seqIntervalIntegral f a c := by
  have hfab := hf_cont.mono (Icc_subset_Icc_right hbc)
  have hfbc := hf_cont.mono (Icc_subset_Icc_left hab)
  have hbab := hf_bdd.subset (image_mono (Icc_subset_Icc_right hbc))
  have hbbc := hf_bdd.subset (image_mono (Icc_subset_Icc_left hab))
  refine S.eq_of_forall_strongDual_coarse_eq fun φ ↦ ?_
  have hi₁ : IntervalIntegrable (fun s ↦ φ (toWithLinTop 𝕜 S.coarseTopology (f s))) volume a b :=
    (uIcc_of_le hab ▸ φ.continuous.comp_continuousOn hfab :
      ContinuousOn _ (uIcc a b)).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun s ↦ φ (toWithLinTop 𝕜 S.coarseTopology (f s))) volume b c :=
    (uIcc_of_le hbc ▸ φ.continuous.comp_continuousOn hfbc :
      ContinuousOn _ (uIcc b c)).intervalIntegrable
  rw [map_add, _root_.map_add,
    S.strongDual_coarse_seqIntervalIntegral hab hfab hbab φ,
    S.strongDual_coarse_seqIntervalIntegral hbc hfbc hbbc φ,
    S.strongDual_coarse_seqIntervalIntegral (hab.trans hbc) hf_cont hf_bdd φ,
    intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]

/-- Translation invariance of `S.seqIntervalIntegral`. -/
theorem SaksSpace.seqIntervalIntegral_comp_add_right (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {f : ℝ → X} {a b d : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc (a + d) (b + d)))
    (hf_bdd : Bornology.IsBounded (f '' Icc (a + d) (b + d))) :
    S.seqIntervalIntegral (fun s ↦ f (s + d)) a b = S.seqIntervalIntegral f (a + d) (b + d) := by
  have hfd_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f (s + d))) (Icc a b) :=
    hf_cont.comp (continuous_id.add continuous_const).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfd_bdd : Bornology.IsBounded ((fun s ↦ f (s + d)) '' Icc a b) :=
    hf_bdd.subset (by
      rintro _ ⟨s, hs, rfl⟩; exact ⟨s + d, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩)
  refine S.eq_of_forall_strongDual_coarse_eq fun φ ↦ ?_
  rw [S.strongDual_coarse_seqIntervalIntegral hab hfd_cont hfd_bdd φ,
    S.strongDual_coarse_seqIntervalIntegral (by linarith) hf_cont hf_bdd φ]
  exact intervalIntegral.integral_comp_add_right
    (fun s ↦ φ (toWithLinTop 𝕜 S.coarseTopology (f s))) d

/-- Commutation of a sequentially `S.mixedTopology`-continuous bounded linear operator with
`S.seqIntervalIntegral`. -/
theorem SaksSpace.clm_seqIntervalIntegral_of_seqContinuous (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] (L : X →L[𝕜] X)
    (hL_seq : ∀ (u : ℕ → X) (x : X), Tendsto u atTop (@nhds X S.mixedTopology x) →
      Tendsto (fun n ↦ L (u n)) atTop (@nhds X S.mixedTopology (L x)))
    {f : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a b))
    (hf_bdd : Bornology.IsBounded (f '' Icc a b))
    (hLf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (L (f s))) (Icc a b)) :
    L (S.seqIntervalIntegral f a b) = S.seqIntervalIntegral (fun s ↦ L (f s)) a b := by
  have hLf_bdd : Bornology.IsBounded ((fun s ↦ L (f s)) '' Icc a b) := by
    obtain ⟨M, hM⟩ := hf_bdd.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨‖L‖ * M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM _ (mem_image_of_mem f hs))
      (norm_nonneg _))
  have h1 : Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology
      (L (seqRiemannSum (𝕜 := 𝕜) f a b n))) atTop
      (𝓝 (toWithLinTop 𝕜 S.mixedTopology (L (S.seqIntervalIntegral f a b)))) :=
    hL_seq _ _ (tendsto_seqRiemannSum_mixed S hab hf_cont hf_bdd)
  have h2 : Tendsto (fun n ↦ toWithLinTop 𝕜 S.mixedTopology
      (seqRiemannSum (𝕜 := 𝕜) (fun s ↦ L (f s)) a b n)) atTop
      (𝓝 (toWithLinTop 𝕜 S.mixedTopology (S.seqIntervalIntegral (fun s ↦ L (f s)) a b))) :=
    tendsto_seqRiemannSum_mixed S hab hLf_cont hLf_bdd
  have heq : (fun n ↦ toWithLinTop 𝕜 S.mixedTopology (L (seqRiemannSum (𝕜 := 𝕜) f a b n))) =
      (fun n ↦ toWithLinTop 𝕜 S.mixedTopology
        (seqRiemannSum (𝕜 := 𝕜) (fun s ↦ L (f s)) a b n)) := by
    funext n; congr 1
    simp [seqRiemannSum, _root_.map_smul, _root_.map_sum]
  rw [heq] at h1
  let _ : T2Space S.Mixed := S.isHausdorffLCS_mixed.toT2Space
  exact congrArg (toWithLinTop 𝕜 S.mixedTopology).symm (tendsto_nhds_unique h1 h2)

/-- Seminorm triangle inequality for `S.seqIntervalIntegral` for any sequentially
`S.mixedTopology`-continuous seminorm `p` whose composition `p ∘ f` is continuous on `[a, b]`. -/
theorem SaksSpace.seminorm_seqIntervalIntegral_le_of_seqContinuous (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] {f : ℝ → X} {a b : ℝ} (hab : a ≤ b) (p : Seminorm 𝕜 X)
    (hp_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X S.mixedTopology x) → Tendsto (fun n ↦ p (u n)) atTop (𝓝 (p x)))
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a b))
    (hf_bdd : Bornology.IsBounded (f '' Icc a b))
    (hp_cont : ContinuousOn (fun s ↦ p (f s)) (Icc a b)) :
    p (S.seqIntervalIntegral f a b) ≤ ∫ s in a..b, p (f s) := by
  have hlim_lhs : Tendsto (fun n ↦ p (seqRiemannSum (𝕜 := 𝕜) f a b n)) atTop
      (𝓝 (p (S.seqIntervalIntegral f a b))) :=
    hp_seq _ _ (tendsto_seqRiemannSum_mixed S hab hf_cont hf_bdd)
  refine le_of_tendsto_of_tendsto hlim_lhs (tendsto_realRiemannSum hab hp_cont)
    (Eventually.of_forall fun n ↦ ?_)
  have hpos : 0 ≤ (b - a) / (2 : ℝ) ^ n := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  dsimp only [seqRiemannSum, realRiemannSum]
  rw [map_smul_eq_mul, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left (seminorm_sum_le p _ _) hpos

/-- Seminorm triangle inequality for `S.seqIntervalIntegral` for every
`S.coarseTopology`-continuous seminorm `p`. -/
theorem SaksSpace.seminorm_seqIntervalIntegral_le (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {f : ℝ → X} {a b : ℝ} (hab : a ≤ b) (p : Seminorm 𝕜 X)
    (hp_cont : @Continuous X ℝ S.coarseTopology _ p)
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a b))
    (hf_bdd : Bornology.IsBounded (f '' Icc a b)) :
    p (S.seqIntervalIntegral f a b) ≤ ∫ s in a..b, p (f s) :=
  have hp_c : Continuous (p.comp (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap) := hp_cont
  S.seminorm_seqIntervalIntegral_le_of_seqContinuous hab p
    (fun _ _ hu ↦ (hp_c.tendsto _).comp (S.tendsto_mixedTopology_iff.mp hu).2)
    hf_cont hf_bdd (hp_c.comp_continuousOn hf_cont)

/-- Integral norm domination for `S.seqIntervalIntegral` by a continuous real majorant. -/
theorem SaksSpace.norm_seqIntervalIntegral_le_integral_bound (S : SaksSpace 𝕜 X)
    [IsSeqComplete S.Mixed] {f : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Icc a b))
    {bound : ℝ → ℝ} (hbd : ∀ s ∈ Icc a b, ‖f s‖ ≤ bound s)
    (hbound_cont : ContinuousOn bound (Icc a b)) :
    ‖S.seqIntervalIntegral f a b‖ ≤ ∫ s in a..b, bound s := by
  have hf_bdd : Bornology.IsBounded (f '' Icc a b) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hbound_cont
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (hbd s hs).trans (hC (mem_image_of_mem bound hs))
  have hr_sum_le (n : ℕ) : ‖seqRiemannSum (𝕜 := 𝕜) f a b n‖ ≤ realRiemannSum bound a b n := by
    have hpos : 0 ≤ (b - a) / (2 : ℝ) ^ n := div_nonneg (sub_nonneg.mpr hab) (by positivity)
    dsimp only [seqRiemannSum, realRiemannSum]
    rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg hpos]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_))
      hpos
    exact hbd _ (dyadicPt_mem hab (Finset.mem_range.mp hk).le)
  let M : ℝ := ∫ s in a..b, bound s
  have hr_lim : Tendsto (fun n ↦ realRiemannSum bound a b n) atTop (𝓝 M) :=
    tendsto_realRiemannSum hab hbound_cont
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hclε : IsClosed ((toWithLinTop 𝕜 S.coarseTopology).symm ⁻¹'
      Metric.closedBall (0 : X) (M + ε)) := S.isClosed_closedBall_coarse (M + ε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hr_lim).2 (M + ε) (by linarith))
  have hmem : ∀ᶠ n in atTop, toWithLinTop 𝕜 S.coarseTopology
      (seqRiemannSum (𝕜 := 𝕜) f a b n) ∈
      (toWithLinTop 𝕜 S.coarseTopology).symm ⁻¹' Metric.closedBall (0 : X) (M + ε) :=
    eventually_atTop.mpr ⟨N, fun n hn ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hr_sum_le n).trans (hN n hn).le⟩
  have hball := hclε.mem_of_tendsto (tendsto_seqRiemannSum_coarse S hab hf_cont hf_bdd) hmem
  simpa [Metric.mem_closedBall, dist_zero_right] using hball

/-- Norm Cauchy criterion for improper dyadic Riemann integrals on `[0, ∞)` dominated by an
integrable continuous real function. -/
theorem SaksSpace.isCauchySeq_seqIntervalIntegral_tail (S : SaksSpace 𝕜 X) [IsSeqComplete S.Mixed]
    {f : ℝ → X}
    (hf_cont : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (f s)) (Ici 0))
    {bound : ℝ → ℝ} (hbd : ∀ s ∈ Ici (0 : ℝ), ‖f s‖ ≤ bound s)
    (hbound_cont : ContinuousOn bound (Ici 0))
    (hbdd_loc : ∀ N : ℝ, 0 ≤ N → Bornology.IsBounded (f '' Icc 0 N))
    (hint : IntegrableOn bound (Ici (0 : ℝ)) volume) :
    CauchySeq (fun N : ℕ ↦ S.seqIntervalIntegral f 0 N) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have htend : Tendsto (fun N : ℝ ↦ ∫ s in (0 : ℝ)..N, bound s) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), bound s)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (hint.mono Ioi_subset_Ici_self le_rfl) tendsto_id
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp
    ((htend.comp tendsto_natCast_atTop_atTop).cauchySeq) ε hε
  have hle : ∀ m n : ℕ, N₀ ≤ m → N₀ ≤ n → m ≤ n →
      dist (S.seqIntervalIntegral f 0 m) (S.seqIntervalIntegral f 0 n) < ε := by
    intro m n hm hn hmn
    have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have hadj := S.seqIntervalIntegral_add_adjacent h0m hmn'
      (hf_cont.mono Icc_subset_Ici_self) (hbdd_loc n (Nat.cast_nonneg n))
    have hdiff : S.seqIntervalIntegral f 0 (n : ℝ) - S.seqIntervalIntegral f 0 (m : ℝ) =
        S.seqIntervalIntegral f (m : ℝ) (n : ℝ) := by rw [← hadj]; abel
    rw [dist_eq_norm, norm_sub_rev, hdiff]
    have hnorm_le := S.norm_seqIntervalIntegral_le_integral_bound hmn'
      (hf_cont.mono fun _ hs ↦ h0m.trans hs.1) (fun s hs ↦ hbd s (h0m.trans hs.1))
      (hbound_cont.mono fun _ hs ↦ h0m.trans hs.1)
    have hbound_pos : ∀ s ∈ Icc (m : ℝ) n, 0 ≤ bound s := fun s hs ↦
      (norm_nonneg (f s)).trans (hbd s (h0m.trans hs.1))
    have hint_m : IntervalIntegrable bound volume 0 (m : ℝ) :=
      (hbound_cont.mono (by rw [uIcc_of_le h0m]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hint_mn : IntervalIntegrable bound volume (m : ℝ) n :=
      (hbound_cont.mono (by rw [uIcc_of_le hmn']; exact fun _ hs ↦ h0m.trans hs.1))
        |>.intervalIntegrable
    have hsub_int : ∫ s in (m : ℝ)..n, bound s =
        (∫ s in (0 : ℝ)..n, bound s) - ∫ s in (0 : ℝ)..m, bound s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_mn]; ring
    refine lt_of_le_of_lt (hnorm_le.trans_eq ?_) (hN₀ n hn m hm)
    rw [Function.comp_apply, Function.comp_apply, Real.dist_eq, ← hsub_int,
      abs_of_nonneg (intervalIntegral.integral_nonneg hmn' hbound_pos)]
  refine ⟨N₀, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact hle m n hm hn hmn
  · rw [dist_comm]; exact hle n m hn hm hnm

end SeqRiemannIntegral

/-! ### 2. Infinitesimal Generator of a Bi-Continuous Semigroup -/

section Generator

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] {S : SaksSpace 𝕜 X}

private def generatorDomain (T : BiContinuousSemigroup S) : Submodule 𝕜 X where
  carrier := {x : X |
    (∃ y : X, Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x))
      (𝓝[>] 0) (@nhds X S.coarseTopology y)) ∧
    Bornology.IsBounded ((fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x)) '' Ioc 0 1)}
  zero_mem' := by
    let e := toWithLinTop 𝕜 S.coarseTopology
    refine ⟨⟨0, (tendsto_const_nhds (x := e 0)).congr fun t ↦ by
      rw [(T _).map_zero, sub_self, smul_zero, e.map_zero]; rfl⟩,
      isBounded_iff_forall_norm_le.mpr ⟨0, by rintro _ ⟨t, _, rfl⟩; simp⟩⟩
  add_mem' := by
    let _ : ContinuousAdd S.Coarse :=
      S.isHausdorffLCS_coarse.toIsTopologicalAddGroup.toContinuousAdd
    let e := toWithLinTop 𝕜 S.coarseTopology
    rintro x₁ x₂ ⟨⟨y₁, hy₁⟩, hb₁⟩ ⟨⟨y₂, hy₂⟩, hb₂⟩
    refine ⟨⟨y₁ + y₂, ?_⟩, ?_⟩
    · have h1 : Tendsto (fun t : ℝ ↦ e (algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x₁ - x₁)))
          (𝓝[>] 0) (𝓝 (e y₁)) := hy₁
      have h2 : Tendsto (fun t : ℝ ↦ e (algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x₂ - x₂)))
          (𝓝[>] 0) (𝓝 (e y₂)) := hy₂
      refine (h1.add h2).congr fun t ↦ ?_
      change e _ + e _ = e _
      rw [← e.map_add, ← smul_add, (T _).map_add]; congr 2; abel
    · obtain ⟨C₁, hC₁⟩ := hb₁.exists_norm_le; obtain ⟨C₂, hC₂⟩ := hb₂.exists_norm_le
      refine isBounded_iff_forall_norm_le.mpr ⟨C₁ + C₂, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have heq : algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (x₁ + x₂) - (x₁ + x₂)) =
          algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x₁ - x₁) +
            algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x₂ - x₂) := by
        rw [← smul_add, (T _).map_add]; congr 1; abel
      dsimp only; rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (hC₁ _ (mem_image_of_mem _ ht))
        (hC₂ _ (mem_image_of_mem _ ht)))
  smul_mem' := by
    let _ : ContinuousSMul 𝕜 S.Coarse := S.isHausdorffLCS_coarse.toContinuousSMul
    let e := toWithLinTop 𝕜 S.coarseTopology
    rintro c x ⟨⟨y, hy⟩, hb⟩
    refine ⟨⟨c • y, ?_⟩, ?_⟩
    · have h1 : Tendsto (fun t : ℝ ↦ e (algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x)))
          (𝓝[>] 0) (𝓝 (e y)) := hy
      refine (h1.const_smul c).congr fun t ↦ ?_
      change c • e _ = e _
      rw [← e.map_smul, (T _).map_smul, ← smul_sub, smul_comm c]; rfl
    · obtain ⟨C, hC⟩ := hb.exists_norm_le
      refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖ * C, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      dsimp only; rw [(T _).map_smul, ← smul_sub, smul_comm _ c, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _ (mem_image_of_mem _ ht)) (norm_nonneg c)

namespace BiContinuousSemigroup

/-- The **infinitesimal generator** `A : X →ₗ.[𝕜] X` of a bi-continuous semigroup `T` on `S`:
`x ∈ D(A)` iff `t⁻¹ • (T(t) x - x)` has an `S.coarseTopology`-limit as `t → 0+` and remains
norm-bounded for `t ∈ (0, 1]`. -/
def generator (T : BiContinuousSemigroup S) : X →ₗ.[𝕜] X where
  domain := generatorDomain T
  toFun :=
    let _ : ContinuousAdd S.Coarse :=
      S.isHausdorffLCS_coarse.toIsTopologicalAddGroup.toContinuousAdd
    let _ : ContinuousSMul 𝕜 S.Coarse := S.isHausdorffLCS_coarse.toContinuousSMul
    let _ : T2Space S.Coarse := S.isHausdorffLCS_coarse.toT2Space
    let e := toWithLinTop 𝕜 S.coarseTopology
    { toFun := fun x ↦ x.property.1.choose
      map_add' := fun x₁ x₂ ↦ by
        have hsum : Tendsto (fun t : ℝ ↦
            e (algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (x₁ + x₂ : X) - (x₁ + x₂ : X))))
            (𝓝[>] 0) (𝓝 (e (x₁.property.1.choose + x₂.property.1.choose))) := by
          have h1 : Tendsto (fun t : ℝ ↦
              e (algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (x₁ : X) - (x₁ : X))))
              (𝓝[>] 0) (𝓝 (e x₁.property.1.choose)) := x₁.property.1.choose_spec
          have h2 : Tendsto (fun t : ℝ ↦
              e (algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (x₂ : X) - (x₂ : X))))
              (𝓝[>] 0) (𝓝 (e x₂.property.1.choose)) := x₂.property.1.choose_spec
          refine (h1.add h2).congr fun t ↦ ?_
          rw [← e.map_add, ← smul_add, (T _).map_add]; congr 2; abel
        exact congrArg e.symm (tendsto_nhds_unique (x₁ + x₂).property.1.choose_spec hsum)
      map_smul' := fun c x ↦ by
        have hsm : Tendsto (fun t : ℝ ↦
            e (algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal ((c • x : generatorDomain T) : X) -
              ((c • x : generatorDomain T) : X))))
            (𝓝[>] 0) (𝓝 (e (c • x.property.1.choose))) := by
          have h1 : Tendsto (fun t : ℝ ↦
              e (algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (x : X) - (x : X))))
              (𝓝[>] 0) (𝓝 (e x.property.1.choose)) := x.property.1.choose_spec
          refine (h1.const_smul c).congr fun t ↦ ?_
          rw [← e.map_smul, SetLike.val_smul, (T _).map_smul, ← smul_sub, smul_comm c]
        exact congrArg e.symm (tendsto_nhds_unique (c • x).property.1.choose_spec hsm) }

theorem generator_def (T : BiContinuousSemigroup S) (x : X) :
    x ∈ T.generator.domain ↔
      (∃ y : X, Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x))
        (𝓝[>] 0) (@nhds X S.coarseTopology y)) ∧
      Bornology.IsBounded
        ((fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x)) '' Ioc 0 1) := Iff.rfl

@[simp] theorem mem_generator_domain_iff (T : BiContinuousSemigroup S) (x : X) :
    x ∈ T.generator.domain ↔
      (∃ y : X, Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x))
        (𝓝[>] 0) (@nhds X S.coarseTopology y)) ∧
      Bornology.IsBounded
        ((fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x)) '' Ioc 0 1) := Iff.rfl

theorem tendsto_generator (T : BiContinuousSemigroup S) (x : T.generator.domain) :
    Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (x : X) - (x : X)))
      (𝓝[>] 0) (@nhds X S.coarseTopology (T.generator x)) := x.property.1.choose_spec

theorem generator_eq_iff (T : BiContinuousSemigroup S) (x : T.generator.domain) (y : X) :
    T.generator x = y ↔
      Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (x : X) - (x : X)))
        (𝓝[>] 0) (@nhds X S.coarseTopology y) := by
  let _ : T2Space S.Coarse := S.isHausdorffLCS_coarse.toT2Space
  exact ⟨by rintro rfl; exact T.tendsto_generator x, fun hy ↦
    congrArg (toWithLinTop 𝕜 S.coarseTopology).symm
      (tendsto_nhds_unique (T.tendsto_generator x) hy)⟩

theorem isBounded_quotient_of_mem_generator_domain (T : BiContinuousSemigroup S)
    (x : T.generator.domain) :
    Bornology.IsBounded
      ((fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (x : X) - (x : X))) '' Ioc 0 1) :=
  x.property.2

/-- A vector `x` lies in `D(T.generator)` iff the difference quotient `t⁻¹ • (T(t) x - x)`
converges in `S.mixedTopology` as `t → 0+`, and in that case the limit equals `T.generator x`. -/
theorem mem_generator_domain_iff_tendsto_mixed (T : BiContinuousSemigroup S) (x : X) :
    x ∈ T.generator.domain ↔
      ∃ y : X, Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x))
        (𝓝[>] 0) (@nhds X S.mixedTopology y) := by
  constructor
  · rintro ⟨⟨y, hy_tau⟩, hy_bdd⟩
    refine ⟨y, ?_⟩
    let B : Set X :=
      insert y ((fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x)) '' Ioc 0 1)
    let q : ℝ → B := fun t ↦
      if ht : t ∈ Ioc (0 : ℝ) 1 then
        ⟨algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x), mem_insert_of_mem y (mem_image_of_mem _ ht)⟩
      else ⟨y, mem_insert y _⟩
    let yB : B := ⟨y, mem_insert y _⟩
    have hq_tau : Tendsto q (𝓝[>] 0)
        (@nhds B (TopologicalSpace.induced Subtype.val S.coarseTopology) yB) := by
      rw [@nhds_induced X B S.coarseTopology Subtype.val yB, tendsto_comap_iff]
      refine hy_tau.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
      change algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x) = (q t : X)
      simp only [q, ht, ↓reduceDIte]
    rw [← S.induced_mixedTopology_eq_coarse_of_isBounded (hy_bdd.insert y),
      @nhds_induced X B S.mixedTopology Subtype.val yB, tendsto_comap_iff] at hq_tau
    refine hq_tau.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    change (q t : X) = algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x)
    simp only [q, ht, ↓reduceDIte]
  · rintro ⟨y, hy_mix⟩
    refine ⟨⟨y, hy_mix.mono_right (nhds_mono S.mixed_le_coarse)⟩, ?_⟩
    by_contra hnot_bdd
    have hfail (n : ℕ) : ∃ t ∈ Ioc (0 : ℝ) (1 / (n + 1 : ℝ)),
        (n + 1 : ℝ) < ‖algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x)‖ := by
      by_contra h_all; push Not at h_all
      obtain ⟨M, ω, _, hexp⟩ := T.exp_bounded
      let δ : ℝ := 1 / (n + 1 : ℝ)
      have hδ : 0 < δ := by positivity
      let R : ℝ := max (n + 1 : ℝ) ((M * Real.exp (max ω 0 * 1) + 1) * ‖x‖ / δ)
      apply hnot_bdd
      refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      by_cases ht_le : t ≤ δ
      · exact (h_all t ⟨ht.1, ht_le⟩).trans (le_max_left _ _)
      · push Not at ht_le
        have hTt : ‖T t.toNNReal‖ ≤ M * Real.exp (max ω 0 * 1) := by
          refine (hexp t.toNNReal).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (by positivity))
          rw [Real.coe_toNNReal t ht.1.le]
          exact mul_le_mul (le_max_left ω 0) ht.2 ht.1.le (le_max_right ω 0)
        calc ‖algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x)‖
            = t⁻¹ * ‖T t.toNNReal x - x‖ := by
              rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)]
          _ ≤ δ⁻¹ * (‖T t.toNNReal x‖ + ‖x‖) := mul_le_mul (inv_anti₀ hδ ht_le.le)
              (norm_sub_le _ _) (norm_nonneg _) (inv_nonneg.mpr hδ.le)
          _ ≤ δ⁻¹ * ((M * Real.exp (max ω 0 * 1) + 1) * ‖x‖) := by
              gcongr; nlinarith [(T t.toNNReal).le_opNorm x, norm_nonneg x]
          _ ≤ R := by rw [← div_eq_inv_mul]; exact le_max_right _ _
    choose t ht_mem ht_norm using hfail
    have ht_lim : Tendsto t atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n ↦ (ht_mem n).1.le) (fun n ↦ (ht_mem n).2)
        ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).congr fun n ↦ by simp [one_div]),
        Eventually.of_forall fun n ↦ (ht_mem n).1⟩
    obtain ⟨B, hB⟩ := (S.tendsto_mixedTopology_iff.mp (hy_mix.comp ht_lim)).1.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have hBn := hB _ (mem_range_self n)
    have hgt := ht_norm n
    dsimp only [Function.comp_apply] at hBn; linarith

theorem tendsto_generator_mixed (T : BiContinuousSemigroup S) (x : T.generator.domain) :
    Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (x : X) - (x : X)))
      (𝓝[>] 0) (@nhds X S.mixedTopology (T.generator x)) := by
  obtain ⟨y, hy⟩ := (T.mem_generator_domain_iff_tendsto_mixed (x : X)).mp x.property
  have heq : y = T.generator x :=
    ((T.generator_eq_iff x y).mpr (hy.mono_right (nhds_mono S.mixed_le_coarse))).symm
  rwa [heq] at hy

/-- For any topology `υ` on `X` sharing its convergent sequences with `S.mixedTopology` (including
`S.mixedTopology` and submixed topologies), `x ∈ D(T.generator)` iff the difference quotient
converges in `υ` as `t → 0+`, with the same limit `T.generator x`. -/
theorem mem_generator_domain_iff_tendsto_of_seqEq (T : BiContinuousSemigroup S)
    {υ : TopologicalSpace X}
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X υ x) ↔ Tendsto u atTop (@nhds X S.mixedTopology x)) (x : X) :
    x ∈ T.generator.domain ↔
      ∃ y : X, Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x))
        (𝓝[>] 0) (@nhds X υ y) := by
  rw [T.mem_generator_domain_iff_tendsto_mixed x]
  refine exists_congr fun y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact tendsto_of_seq_tendsto fun _ ht ↦ (h_seq _ _).mpr (h.comp ht)
  · exact tendsto_of_seq_tendsto fun _ ht ↦ (h_seq _ _).mp (h.comp ht)

theorem tendsto_generator_of_seqEq (T : BiContinuousSemigroup S) {υ : TopologicalSpace X}
    (h_seq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (@nhds X υ x) ↔ Tendsto u atTop (@nhds X S.mixedTopology x))
    (x : T.generator.domain) :
    Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (x : X) - (x : X)))
      (𝓝[>] 0) (@nhds X υ (T.generator x)) :=
  tendsto_of_seq_tendsto fun _ ht ↦ (h_seq _ _).mpr ((T.tendsto_generator_mixed x).comp ht)

/-- Every semigroup orbit `s ↦ T s.toNNReal x` is `S.coarseTopology`-continuous on `[a, b]`. -/
theorem continuousOn_orbit_coarse (T : BiContinuousSemigroup S) (x : X) {a b : ℝ} :
    ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology (T s.toNNReal x)) (Icc a b) :=
  ((T.continuous_coarse_orbit x).comp continuous_real_toNNReal).continuousOn

/-- Every semigroup orbit image `{T s.toNNReal x | s ∈ [a, b]}` is norm-bounded for `0 ≤ b`. -/
theorem isBounded_orbit_image (T : BiContinuousSemigroup S) (x : X) {a b : ℝ} (hb : 0 ≤ b) :
    Bornology.IsBounded ((fun s ↦ T s.toNNReal x) '' Icc a b) := by
  obtain ⟨M, ω, _, hexp⟩ := T.exp_bounded
  refine isBounded_iff_forall_norm_le.mpr ⟨M * Real.exp (max ω 0 * b) * ‖x‖, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs_le : (s.toNNReal : ℝ) ≤ b := by
    by_cases hs0 : 0 ≤ s
    · rw [Real.coe_toNNReal s hs0]; exact hs.2
    · rw [Real.toNNReal_of_nonpos (le_of_not_ge hs0)]; exact hb
  have hTs : ‖T s.toNNReal‖ ≤ M * Real.exp (max ω 0 * b) :=
    (hexp s.toNNReal).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul (le_max_left ω 0) hs_le s.toNNReal.val_nonneg (le_max_right ω 0)))
      (by positivity))
  exact ((T _).le_opNorm x).trans (mul_le_mul_of_nonneg_right hTs (norm_nonneg x))

/-- Every semigroup operator `T h` is sequentially `S.mixedTopology`-continuous. -/
theorem op_seqContinuous_mixed (T : BiContinuousSemigroup S) (h : ℝ≥0) :
    ∀ (u : ℕ → X) (x : X), Tendsto u atTop (@nhds X S.mixedTopology x) →
      Tendsto (fun n ↦ T h (u n)) atTop (@nhds X S.mixedTopology (T h x)) := by
  intro u x hu
  let e := toWithLinTop 𝕜 S.mixedTopology
  have hsub0 : Tendsto (fun n ↦ e (u n - x)) atTop (𝓝 (0 : S.Mixed)) := by
    have hu' : Tendsto (fun n ↦ e (u n)) atTop (𝓝 (e x)) := hu
    simpa [e, sub_self] using hu'.sub_const (e x)
  have hsub := ((T.continuous_and_seqEquicontinuous_of_seqEq
    S.isHausdorffLCS_mixed.toIsTopologicalAddGroup (fun _ _ ↦ Iff.rfl)).2 h (fun n ↦ u n - x)
    hsub0).tendsto_at ⟨h.val_nonneg, le_rfl⟩
  have h1 : Tendsto (fun n ↦ e (T h (u n)) - e (T h x)) atTop (𝓝 (0 : S.Mixed)) :=
    hsub.congr fun n ↦ by
      change e (T h (u n - x)) = e (T h (u n)) - e (T h x)
      rw [(T h).map_sub, map_sub]
  change Tendsto (fun n ↦ e (T h (u n))) atTop (𝓝 (e (T h x)))
  simpa [zero_add, sub_add_cancel] using h1.add_const (e (T h x))

/-- **Invariance of `D(T.generator)`**: if `x ∈ D(T.generator)` then `T(s) x ∈ D(T.generator)`
and `A (T(s) x) = T(s) (A x)` for all `s : ℝ≥0`. -/
theorem map_mem_generator_domain (T : BiContinuousSemigroup S) (s : ℝ≥0)
    (x : T.generator.domain) :
    ∃ h : T s (x : X) ∈ T.generator.domain,
      T.generator ⟨T s (x : X), h⟩ = T s (T.generator x) := by
  have ht : Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (T s (x : X)) - T s (x : X)))
      (𝓝[>] 0) (@nhds X S.mixedTopology (T s (T.generator x))) :=
    tendsto_of_seq_tendsto fun u hu ↦ by
      refine (T.op_seqContinuous_mixed s _ _ ((T.tendsto_generator_mixed x).comp hu)).congr
        fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [(T s).map_smul, (T s).map_sub, ← T.map_add_apply, add_comm, T.map_add_apply]
  have hdom : T s (x : X) ∈ T.generator.domain :=
    (T.mem_generator_domain_iff_tendsto_mixed _).mpr ⟨T s (T.generator x), ht⟩
  exact ⟨hdom, (T.generator_eq_iff ⟨T s (x : X), hdom⟩ _).mpr
    (ht.mono_right (nhds_mono S.mixed_le_coarse))⟩

private lemma toNNReal_add_comm {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    h.toNNReal + s.toNNReal = (s + h).toNNReal := by
  ext; rw [NNReal.coe_add, Real.coe_toNNReal _ hh, Real.coe_toNNReal _ hs,
    Real.coe_toNNReal _ (by linarith), add_comm]

private lemma seqIntervalIntegral_orbit_shift [IsSeqComplete S.Mixed]
    (T : BiContinuousSemigroup S) (x : X) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    T h.toNNReal (S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) 0 t) -
      S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) 0 t =
        S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) t (t + h) -
          S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) 0 h := by
  have hcont_h : ContinuousOn (fun s ↦ toWithLinTop 𝕜 S.coarseTopology
      (T h.toNNReal (T s.toNNReal x))) (Icc 0 t) :=
    ((T.continuousOn_orbit_coarse x (a := h) (b := t + h)).comp
      ((continuous_id.add (continuous_const (y := h))).continuousOn)
      fun s hs ↦ show s + h ∈ Icc h (t + h) from ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr
      fun s hs ↦ by
        change toWithLinTop 𝕜 S.coarseTopology (T h.toNNReal (T s.toNNReal x)) =
          toWithLinTop 𝕜 S.coarseTopology (T (s + h).toNNReal x)
        rw [← T.map_add_apply, toNNReal_add_comm hs.1 hh]
  rw [S.clm_seqIntervalIntegral_of_seqContinuous (T h.toNNReal) (T.op_seqContinuous_mixed _)
    ht (T.continuousOn_orbit_coarse x) (T.isBounded_orbit_image x ht) hcont_h]
  have hcomp_eq : S.seqIntervalIntegral (fun s ↦ T h.toNNReal (T s.toNNReal x)) 0 t =
      S.seqIntervalIntegral (fun s ↦ T (s + h).toNNReal x) 0 t :=
    S.seqIntervalIntegral_congr ht fun s hs ↦ by rw [← T.map_add_apply, toNNReal_add_comm hs.1 hh]
  have hsub1 := S.seqIntervalIntegral_comp_add_right ht (T.continuousOn_orbit_coarse x)
    (T.isBounded_orbit_image x (a := 0 + h) (b := t + h) (by linarith))
  have hadj1 := S.seqIntervalIntegral_add_adjacent hh (by linarith : h ≤ t + h)
    (T.continuousOn_orbit_coarse x) (T.isBounded_orbit_image x (a := 0) (b := t + h) (by linarith))
  have hadj2 := S.seqIntervalIntegral_add_adjacent ht (by linarith : t ≤ t + h)
    (T.continuousOn_orbit_coarse x) (T.isBounded_orbit_image x (a := 0) (b := t + h) (by linarith))
  rw [hcomp_eq, hsub1, zero_add]
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    rw [add_comm _ (S.seqIntervalIntegral _ 0 h), hadj1, ← hadj2, add_comm])

private lemma tendsto_avg_seqIntervalIntegral_orbit_coarse [IsSeqComplete S.Mixed]
    (T : BiContinuousSemigroup S) (x : X) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun h : ℝ ↦ algebraMap ℝ 𝕜 h⁻¹ •
        S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) t (t + h))
      (𝓝[>] 0) (@nhds X S.coarseTopology (T t.toNNReal x)) := by
  let e := toWithLinTop 𝕜 S.coarseTopology
  have hws := PolynormableSpace.withSeminorms 𝕜 S.Coarse
  rw [show (@nhds X S.coarseTopology (T t.toNNReal x)) = 𝓝 (e (T t.toNNReal x)) from rfl]
  refine (hws.tendsto_nhds _ (e (T t.toNNReal x))).mpr fun p ε hε ↦ ?_
  let p₀ : Seminorm 𝕜 X := p.val.comp e.toLinearMap
  have hp₀ : @Continuous X ℝ S.coarseTopology _ p₀ := p.property
  have hsub_t : Tendsto (fun s : ℝ ↦ e (T s.toNNReal x) - e (T t.toNNReal x)) (𝓝 t) (𝓝 0) := by
    simpa [e, sub_self] using
      (((T.continuous_coarse_orbit x).comp continuous_real_toNNReal).continuousAt (x := t)
        |>.sub_const (e (T t.toNNReal x)))
  have hcont_p : Tendsto (fun s : ℝ ↦ p₀ (T s.toNNReal x - T t.toNNReal x)) (𝓝 t) (𝓝 0) := by
    have h1 := (p.property.tendsto 0).comp hsub_t; rw [_root_.map_zero] at h1
    refine h1.congr' (Eventually.of_forall fun s ↦ ?_)
    change p.val (e (T s.toNNReal x) - e (T t.toNNReal x)) = p₀ (T s.toNNReal x - T t.toNNReal x)
    rw [← map_sub]; rfl
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp ((tendsto_order.mp hcont_p).2 ε hε)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
  have hh_pos : 0 < h := hh.1
  have hdiff_int : S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) t (t + h) -
      algebraMap ℝ 𝕜 h • T t.toNNReal x =
      S.seqIntervalIntegral (fun s ↦ T s.toNNReal x - T t.toNNReal x) t (t + h) := by
    have hconst : S.seqIntervalIntegral (fun _ ↦ T t.toNNReal x) t (t + h) =
        algebraMap ℝ 𝕜 h • T t.toNNReal x := by
      simpa [add_sub_cancel_left] using
        S.seqIntervalIntegral_const (T t.toNNReal x) (by linarith : t ≤ t + h)
    have hsub := S.seqIntervalIntegral_sub (by linarith : t ≤ t + h)
      (T.continuousOn_orbit_coarse x)
      (T.isBounded_orbit_image x (a := t) (b := t + h) (by linarith)) continuousOn_const
      (isBounded_iff_forall_norm_le.mpr ⟨‖T t.toNNReal x‖, by rintro _ ⟨_, _, rfl⟩; rfl⟩)
    rw [← hconst, ← hsub]
  have heq : algebraMap ℝ 𝕜 h⁻¹ • S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) t (t + h) -
      T t.toNNReal x = algebraMap ℝ 𝕜 h⁻¹ •
        S.seqIntervalIntegral (fun s ↦ T s.toNNReal x - T t.toNNReal x) t (t + h) := by
    rw [← hdiff_int, smul_sub, smul_smul, ← RingHom.map_mul, inv_mul_cancel₀ hh_pos.ne',
      RingHom.map_one, one_smul]
  change p.val (e (algebraMap ℝ 𝕜 h⁻¹ • S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) t (t + h)) -
    e (T t.toNNReal x)) < ε
  rw [← map_sub, heq]
  change p₀ (algebraMap ℝ 𝕜 h⁻¹ •
    S.seqIntervalIntegral (fun s ↦ T s.toNNReal x - T t.toNNReal x) t (t + h)) < ε
  rw [map_smul_eq_mul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)]
  have hsub_cont : ContinuousOn (fun s ↦ e (T s.toNNReal x - T t.toNNReal x)) (Icc t (t + h)) := by
    let _ : IsTopologicalAddGroup S.Coarse := S.isHausdorffLCS_coarse.toIsTopologicalAddGroup
    exact ((T.continuousOn_orbit_coarse x).sub continuousOn_const).congr fun s _ ↦ by
      rw [map_sub]; rfl
  have hsub_bdd :
      Bornology.IsBounded ((fun s ↦ T s.toNNReal x - T t.toNNReal x) '' Icc t (t + h)) := by
    obtain ⟨M, hM⟩ := (T.isBounded_orbit_image x (a := t) (b := t + h) (by linarith)).exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨M + ‖T t.toNNReal x‖, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hM _ (mem_image_of_mem _ hs)) le_rfl)
  have hp_int := S.seminorm_seqIntervalIntegral_le (by linarith : t ≤ t + h) p₀ hp₀ hsub_cont
    hsub_bdd
  obtain ⟨s₀, hs₀, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t, left_mem_Icc.mpr (by linarith)⟩
    ((show Continuous (p₀.comp e.symm.toLinearMap) from hp₀).comp_continuousOn hsub_cont)
  let M : ℝ := p₀ (T s₀.toNNReal x - T t.toNNReal x)
  have hM_lt : M < ε := by
    rcases eq_or_lt_of_le hs₀.1 with hst | hgt
    · simpa [M, ← hst] using hε
    · refine hδ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
      linarith [hs₀.2, hh.2]
  have hi : IntervalIntegrable (fun s ↦ p₀ (T s.toNNReal x - T t.toNNReal x)) volume t (t + h) :=
    ((show Continuous (p₀.comp e.symm.toLinearMap) from hp₀).comp_continuousOn
      (hsub_cont.mono (uIcc_of_le (by linarith : t ≤ t + h)).subset)).intervalIntegrable
  have hconst_le : ∫ s in t..(t + h), p₀ (T s.toNNReal x - T t.toNNReal x) ≤ h * M :=
    (intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
      fun s hs ↦ hs₀_max hs).trans_eq (by simp [M])
  calc h⁻¹ * p₀ (S.seqIntervalIntegral (fun s ↦ T s.toNNReal x - T t.toNNReal x) t (t + h))
      ≤ h⁻¹ * (h * M) := mul_le_mul_of_nonneg_left (hp_int.trans hconst_le)
        (inv_nonneg.mpr hh_pos.le)
    _ = M := inv_mul_cancel_left₀ hh_pos.ne' _
    _ < ε := hM_lt

/-- For any `x ∈ X` and `t ≥ 0`, the dyadic Riemann integral `∫₀ᵗ T(s) x ds` lies in
`D(T.generator)` and `A (∫₀ᵗ T(s) x ds) = T(t) x - x`. -/
theorem integral_orbit_mem_generator_domain [IsSeqComplete S.Mixed]
    (T : BiContinuousSemigroup S) (x : X) (t : ℝ) (ht : 0 ≤ t) :
    ∃ h : S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) 0 t ∈ T.generator.domain,
      T.generator ⟨S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) 0 t, h⟩ =
        T t.toNNReal x - x := by
  let _ : IsTopologicalAddGroup S.Coarse := S.isHausdorffLCS_coarse.toIsTopologicalAddGroup
  let I : X := S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) 0 t
  have hlim : Tendsto (fun h : ℝ ↦ algebraMap ℝ 𝕜 h⁻¹ • (T h.toNNReal I - I))
      (𝓝[>] 0) (@nhds X S.coarseTopology (T t.toNNReal x - x)) := by
    let e := toWithLinTop 𝕜 S.coarseTopology
    have ht1 : Tendsto (fun h : ℝ ↦ e (algebraMap ℝ 𝕜 h⁻¹ •
        S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) t (t + h)))
        (𝓝[>] 0) (𝓝 (e (T t.toNNReal x))) :=
      tendsto_avg_seqIntervalIntegral_orbit_coarse T x t ht
    have h0 : Tendsto (fun h : ℝ ↦ e (algebraMap ℝ 𝕜 h⁻¹ •
        S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) 0 (0 + h)))
        (𝓝[>] 0) (𝓝 (e (T (0 : ℝ).toNNReal x))) :=
      tendsto_avg_seqIntervalIntegral_orbit_coarse T x 0 le_rfl
    have ht0 : Tendsto (fun h : ℝ ↦ e (algebraMap ℝ 𝕜 h⁻¹ •
        S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) 0 (0 + h)))
        (𝓝[>] 0) (𝓝 (e x)) := by simpa [Real.toNNReal_zero, T.map_zero_apply] using h0
    refine (ht1.sub ht0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    change e _ - e _ = e _
    dsimp only [I]
    rw [← map_sub, zero_add, seqIntervalIntegral_orbit_shift T x ht hh.le, ← smul_sub]; rfl
  have hbdd : Bornology.IsBounded
      ((fun h : ℝ ↦ algebraMap ℝ 𝕜 h⁻¹ • (T h.toNNReal I - I)) '' Ioc 0 1) := by
    obtain ⟨M, ω, _, hexp⟩ := T.exp_bounded
    let R : ℝ := M * Real.exp (max ω 0 * (t + 1)) * ‖x‖
    refine isBounded_iff_forall_norm_le.mpr ⟨2 * R, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    dsimp only [I]
    rw [seqIntervalIntegral_orbit_shift T x ht hh.1.le, norm_smul, norm_algebraMap',
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh.1)]
    have hbd : ∀ s ∈ Icc 0 (t + 1), ‖T s.toNNReal x‖ ≤ R := fun s hs ↦ by
      have hs_nn : (s.toNNReal : ℝ) ≤ t + 1 := by rw [Real.coe_toNNReal s hs.1]; exact hs.2
      exact ((T _).le_opNorm x).trans (mul_le_mul_of_nonneg_right ((hexp _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul (le_max_left ω 0) hs_nn s.toNNReal.val_nonneg (le_max_right ω 0)))
            (by positivity)))
        (norm_nonneg x))
    have h1 := S.norm_seqIntervalIntegral_le (by linarith [hh.1] : t ≤ t + h)
      (T.continuousOn_orbit_coarse x)
      fun s hs ↦ hbd s ⟨ht.trans hs.1, hs.2.trans (by linarith [hh.2])⟩
    have h2 := S.norm_seqIntervalIntegral_le hh.1.le (T.continuousOn_orbit_coarse x)
      fun s hs ↦ hbd s ⟨hs.1, hs.2.trans (by linarith [hh.2])⟩
    calc h⁻¹ * ‖S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) t (t + h) -
          S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) 0 h‖
        ≤ h⁻¹ * (h * R + h * R) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith))
            (inv_nonneg.mpr hh.1.le)
      _ = 2 * R := by field_simp [hh.1.ne']; ring
  have hdom : I ∈ T.generator.domain := ⟨⟨T t.toNNReal x - x, hlim⟩, hbdd⟩
  exact ⟨hdom, (T.generator_eq_iff ⟨I, hdom⟩ _).mpr hlim⟩

/-- **Fundamental identity on `D(T.generator)`**: for `x ∈ D(T.generator)` and `t ≥ 0`,
`T(t) x - x = ∫₀ᵗ T(s) (A x) ds`. -/
theorem sub_eq_seqIntervalIntegral_generator [IsSeqComplete S.Mixed]
    (T : BiContinuousSemigroup S) (x : T.generator.domain) (t : ℝ) (ht : 0 ≤ t) :
    T t.toNNReal (x : X) - (x : X) =
      S.seqIntervalIntegral (fun s ↦ T s.toNNReal (T.generator x)) 0 t := by
  refine S.eq_of_forall_strongDual_coarse_eq fun φ ↦ ?_
  have hcont := T.continuousOn_orbit_coarse (a := 0) (b := t) (T.generator x)
  rw [S.strongDual_coarse_seqIntervalIntegral ht hcont
    (T.isBounded_orbit_image (T.generator x) ht) φ]
  let g : ℝ → 𝕜 := fun s ↦ φ (toWithLinTop 𝕜 S.coarseTopology (T s.toNNReal (x : X)))
  let g' : ℝ → 𝕜 := fun s ↦ φ (toWithLinTop 𝕜 S.coarseTopology (T s.toNNReal (T.generator x)))
  have hderiv_r : ∀ s ∈ Ioo (min 0 t) (max 0 t), HasDerivWithinAt g (g' s) (Ioi s) s := by
    intro s hs
    rw [min_eq_left ht, max_eq_right ht] at hs
    obtain ⟨hdom_s, hAs⟩ := T.map_mem_generator_domain s.toNNReal x
    have hlim_s := T.tendsto_generator ⟨T s.toNNReal (x : X), hdom_s⟩
    rw [hAs] at hlim_s
    have hlim_φ : Tendsto (fun h : ℝ ↦ (h : 𝕜)⁻¹ * (g (s + h) - g s)) (𝓝[>] 0) (𝓝 (g' s)) := by
      have h1 : Tendsto (fun h : ℝ ↦ φ (toWithLinTop 𝕜 S.coarseTopology
          (algebraMap ℝ 𝕜 h⁻¹ • (T h.toNNReal (T s.toNNReal (x : X)) - T s.toNNReal (x : X)))))
          (𝓝[>] 0) (𝓝 (g' s)) := (φ.continuous.tendsto _).comp hlim_s
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have harg : T h.toNNReal (T s.toNNReal (x : X)) = T (s + h).toNNReal (x : X) := by
        rw [← T.map_add_apply, toNNReal_add_comm hs.1.le hh.le]
      dsimp only [g]
      rw [map_smul, _root_.map_smul, map_sub, _root_.map_sub, smul_eq_mul,
        map_inv₀ (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal, harg]
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hshift : Tendsto (fun y : ℝ ↦ y - s) (𝓝[>] s) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(((continuous_sub_right s).tendsto s).mono_left nhdsWithin_le_nhds).trans_eq (by simp),
          eventually_nhdsWithin_of_forall fun _ hy ↦ sub_pos.mpr hy⟩
    rw [Set.sdiff_singleton_eq_self (lt_irrefl s)]
    exact (hlim_φ.comp hshift).congr' (eventually_nhdsWithin_of_forall fun y _ ↦ by
      dsimp only [Function.comp_apply, slope]
      rw [vsub_eq_sub, add_sub_cancel, ← algebraMap_smul 𝕜, smul_eq_mul,
        map_inv₀ (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((φ.continuous.comp_continuousOn (T.continuousOn_orbit_coarse (x : X))).mono
      (uIcc_of_le ht).subset) hderiv_r
    ((φ.continuous.comp_continuousOn hcont).mono (uIcc_of_le ht).subset).intervalIntegrable
  have hsub : g t - g 0 = φ (toWithLinTop 𝕜 S.coarseTopology (T t.toNNReal (x : X) - (x : X))) := by
    simp [g, Real.toNNReal_zero, map_sub, _root_.map_sub]
  rw [← hsub]; exact hftc.symm

/-- `T.generator` is bi-densely defined on `S`. -/
theorem isBiDenseDomain_generator [IsSeqComplete S.Mixed] (T : BiContinuousSemigroup S) :
    S.IsBiDenseDomain T.generator := by
  rw [SaksSpace.isBiDenseDomain_iff]
  intro x
  let u : ℕ → T.generator.domain := fun n ↦
    ⟨algebraMap ℝ 𝕜 (n + 1 : ℝ) •
        S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) 0 (1 / (n + 1 : ℝ)),
      Submodule.smul_mem _ _ (T.integral_orbit_mem_generator_domain x _ (by positivity)).1⟩
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨M, ω, _, hexp⟩ := T.exp_bounded
    let R : ℝ := M * Real.exp (max ω 0 * 1) * ‖x‖
    refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn_pos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hbd : ∀ s ∈ Icc (0 : ℝ) (1 / (n + 1 : ℝ)), ‖T s.toNNReal x‖ ≤ R := fun s hs ↦ by
      have hs_le : (s.toNNReal : ℝ) ≤ 1 := by
        rw [Real.coe_toNNReal s hs.1]
        exact hs.2.trans (div_le_one_of_le₀ (by linarith) (by positivity))
      exact ((T _).le_opNorm x).trans (mul_le_mul_of_nonneg_right ((hexp _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul (le_max_left ω 0) hs_le s.toNNReal.val_nonneg (le_max_right ω 0)))
            (by positivity)))
        (norm_nonneg x))
    have hnorm := S.norm_seqIntervalIntegral_le hn_pos.le (T.continuousOn_orbit_coarse x) hbd
    dsimp only [u, Submodule.coe_smul]
    rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (n + 1 : ℝ) * ‖S.seqIntervalIntegral (fun s ↦ T s.toNNReal x) 0 (1 / (n + 1 : ℝ))‖
        ≤ (n + 1 : ℝ) * ((1 / (n + 1 : ℝ) - 0) * R) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = R := by rw [sub_zero]; field_simp
  · have hlim := tendsto_avg_seqIntervalIntegral_orbit_coarse T x 0 le_rfl
    rw [Real.toNNReal_zero, T.map_zero_apply] at hlim
    have ht_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))),
        Eventually.of_forall fun n ↦ div_pos one_pos (by positivity)⟩
    exact (hlim.comp ht_inv).congr fun n ↦ by simp [u, Function.comp_apply, zero_add]

/-- `T.generator` is bi-closed on `S`. -/
theorem isBiClosed_generator [IsSeqComplete S.Mixed] (T : BiContinuousSemigroup S) :
    S.IsBiClosed T.generator := by
  rw [SaksSpace.isBiClosed_iff]
  intro u x y hbx hby hx_tau hy_tau
  have hx_mix : Tendsto (fun n ↦ (u n : X)) atTop (@nhds X S.mixedTopology x) :=
    S.tendsto_mixedTopology_iff.mpr ⟨hbx, hx_tau⟩
  have hy_mix : Tendsto (fun n ↦ T.generator (u n)) atTop (@nhds X S.mixedTopology y) :=
    S.tendsto_mixedTopology_iff.mpr ⟨hby, hy_tau⟩
  have hid (t : ℝ) (ht : 0 ≤ t) :
      T t.toNNReal x - x = S.seqIntervalIntegral (fun s ↦ T s.toNNReal y) 0 t := by
    refine S.eq_of_forall_strongDual_coarse_eq fun φ ↦ ?_
    have hcont := T.continuousOn_orbit_coarse (a := 0) (b := t) y
    rw [S.strongDual_coarse_seqIntervalIntegral ht hcont (T.isBounded_orbit_image y ht) φ]
    have hlim_lhs : Tendsto (fun n ↦ φ (toWithLinTop 𝕜 S.coarseTopology
        (T t.toNNReal (u n : X) - (u n : X)))) atTop
        (𝓝 (φ (toWithLinTop 𝕜 S.coarseTopology (T t.toNNReal x - x)))) := by
      let _ : IsTopologicalAddGroup S.Coarse := S.isHausdorffLCS_coarse.toIsTopologicalAddGroup
      let e := toWithLinTop 𝕜 S.coarseTopology
      have hTun : Tendsto (fun n ↦ e (T t.toNNReal (u n : X))) atTop (𝓝 (e (T t.toNNReal x))) :=
        (T.op_seqContinuous_mixed t.toNNReal _ _ hx_mix).mono_right
          (nhds_mono S.mixed_le_coarse)
      have hx_tau' : Tendsto (fun n ↦ e (u n : X)) atTop (𝓝 (e x)) := hx_tau
      exact (φ.continuous.tendsto _).comp ((hTun.sub hx_tau').congr fun n ↦ by rw [map_sub])
    have hlim_rhs : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t,
        φ (toWithLinTop 𝕜 S.coarseTopology (T s.toNNReal (T.generator (u n))))) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, φ (toWithLinTop 𝕜 S.coarseTopology (T s.toNNReal y)))) := by
      have hu := T.tendstoUniformlyOn_mixed_of_tendsto_mixed t.toNNReal hy_mix
      rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero S.Mixed,
        tendsto_comap_iff] at hu
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hV := (φ.comp S.mixedToCoarseCLM).continuous.tendsto 0
        (show Metric.ball (0 : 𝕜) (ε / (t + 1)) ∈ 𝓝 ((φ.comp S.mixedToCoarseCLM) 0) by
          rw [_root_.map_zero]
          exact Metric.ball_mem_nhds 0 (div_pos hε (by linarith [ht])))
      obtain ⟨S₁, hS₁, S₂, hS₂, hsub⟩ := mem_prod_iff.mp (hu hV)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hS₁
      refine ⟨N, fun n hn ↦ ?_⟩
      have hi1 := ((φ.continuous.comp_continuousOn
        (T.continuousOn_orbit_coarse (a := 0) (b := t) (T.generator (u n)))).mono
        (uIcc_of_le ht).subset).intervalIntegrable (μ := volume)
      have hi2 := ((φ.continuous.comp_continuousOn hcont).mono
        (uIcc_of_le ht).subset).intervalIntegrable (μ := volume)
      have hsub_int := intervalIntegral.integral_sub hi1 hi2
      dsimp only [Function.comp_apply] at hsub_int
      rw [dist_eq_norm, ← hsub_int]
      have hle : ‖∫ s in (0 : ℝ)..t,
          (φ (toWithLinTop 𝕜 S.coarseTopology (T s.toNNReal (T.generator (u n)))) -
            φ (toWithLinTop 𝕜 S.coarseTopology (T s.toNNReal y)))‖ ≤ (ε / (t + 1)) * |t - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [uIoc_of_le ht] at hs
        have hmem := hsub (mk_mem_prod (hN n hn)
          (hS₂ ⟨s.toNNReal.val_nonneg, Real.toNNReal_le_toNNReal hs.2⟩))
        simp only [Set.mem_preimage, Function.comp_apply, Metric.mem_ball, dist_zero_right,
          ContinuousLinearMap.coe_comp, SaksSpace.mixedToCoarseCLM_apply] at hmem
        change ‖φ (toWithLinTop 𝕜 S.coarseTopology
            ((toWithLinTop 𝕜 S.mixedTopology).symm
              (toWithLinTop 𝕜 S.mixedTopology (T s.toNNReal (T.generator (u n) - y)) - 0)))‖ <
          ε / (t + 1) at hmem
        rw [sub_zero, toWithLinTop_symm_apply, (T s.toNNReal).map_sub, map_sub, map_sub] at hmem
        exact hmem.le
      rw [sub_zero, abs_of_nonneg ht] at hle
      calc ‖_‖ ≤ (ε / (t + 1)) * t := hle
        _ < (ε / (t + 1)) * (t + 1) := mul_lt_mul_of_pos_left (lt_add_one t) (by positivity)
        _ = ε := div_mul_cancel₀ _ (by linarith)
    refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ ?_)
    rw [← S.strongDual_coarse_seqIntervalIntegral ht (T.continuousOn_orbit_coarse _)
      (T.isBounded_orbit_image _ ht) φ, ← T.sub_eq_seqIntervalIntegral_generator (u n) t ht]
  have hlim_q : Tendsto (fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x))
      (𝓝[>] 0) (@nhds X S.coarseTopology y) := by
    have hlim := tendsto_avg_seqIntervalIntegral_orbit_coarse T y 0 le_rfl
    rw [Real.toNNReal_zero, T.map_zero_apply] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, hid t ht.le]
  have hbdd_q : Bornology.IsBounded
      ((fun t : ℝ ↦ algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal x - x)) '' Ioc 0 1) := by
    obtain ⟨M, ω, _, hexp⟩ := T.exp_bounded
    let R : ℝ := M * Real.exp (max ω 0 * 1) * ‖y‖
    refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [hid t ht.1.le, norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)]
    have hbd : ∀ s ∈ Icc 0 t, ‖T s.toNNReal y‖ ≤ R := fun s hs ↦ by
      have hs_le : (s.toNNReal : ℝ) ≤ 1 := by rw [Real.coe_toNNReal s hs.1]; exact hs.2.trans ht.2
      exact ((T _).le_opNorm y).trans (mul_le_mul_of_nonneg_right ((hexp _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul (le_max_left ω 0) hs_le s.toNNReal.val_nonneg (le_max_right ω 0)))
            (by positivity)))
        (norm_nonneg y))
    have hnorm := S.norm_seqIntervalIntegral_le ht.1.le (T.continuousOn_orbit_coarse y) hbd
    calc t⁻¹ * ‖S.seqIntervalIntegral (fun s ↦ T s.toNNReal y) 0 t‖
        ≤ t⁻¹ * ((t - 0) * R) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr ht.1.le)
      _ = R := by rw [sub_zero]; field_simp [ht.1.ne']
  have hdom : x ∈ T.generator.domain := ⟨⟨y, hlim_q⟩, hbdd_q⟩
  exact ⟨hdom, (T.generator_eq_iff ⟨x, hdom⟩ y).mpr hlim_q⟩

/-- When `S.Mixed` is C-sequential, `T.generator` agrees (via `toWithLinTop 𝕜 S.mixedTopology`)
with the locally convex generator `T.toLCSemigroupMixed.lcGenerator`. -/
theorem generator_conj_eq_lcGenerator_toLCSemigroupMixed [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsCSequential S.Mixed] (T : BiContinuousSemigroup S) :
    PaperLib.LinearPMap.conj (toWithLinTop 𝕜 S.mixedTopology) T.generator =
      T.toLCSemigroupMixed.lcGenerator := by
  let e := toWithLinTop 𝕜 S.mixedTopology
  have hpt (x : WithLinTop S.mixedTopology) (t : ℝ) :
      e (algebraMap ℝ 𝕜 t⁻¹ • (T t.toNNReal (e.symm x) - e.symm x)) =
        t⁻¹ • (T.toLCSemigroupMixed t.toNNReal x - x) := by
    rw [map_smul, map_sub, algebraMap_smul, toWithLinTop_apply_symm, ← T.toLCSemigroupMixed_apply]
  ext x
  · simp only [PaperLib.LinearPMap.mem_conj_domain,
      T.mem_generator_domain_iff_tendsto_mixed, LCSemigroup.mem_lcGenerator_domain_iff]
    exact exists_congr fun y ↦ ⟨fun h ↦ h.congr (hpt x), fun h ↦ h.congr fun t ↦ (hpt x t).symm⟩
  · rename_i hx₁ hx₂
    rw [PaperLib.LinearPMap.conj_apply]
    refine ((T.toLCSemigroupMixed.lcGenerator_eq_iff ⟨x, hx₂⟩ _).mpr ?_).symm
    exact (T.tendsto_generator_mixed
      ⟨e.symm x, PaperLib.LinearPMap.mem_conj_domain.mp hx₁⟩).congr (hpt x)

end BiContinuousSemigroup
end Generator
end LocallyConvex
