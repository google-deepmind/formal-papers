module

public import Mathlib.Algebra.Order.Group.PosPart
public import PaperLib.Probability.SublinearExpectation.Inequality
public import PaperLib.Probability.SublinearExpectation.Maximal

/-!
# Peng's Quantitative Weak Law of Large Numbers and Knightian Sharpness

This module establishes Peng's quantitative $O(n^{-1/2})$ Weak Law of Large Numbers on the Banach
algebra `Ω →ᵇ ℝ` of bounded continuous observables via one-sided quadratic hinge induction,
including $O(1/n)$ mean-square distance decay to `[a, b]`, nonasymptotic Lipschitz upper and lower
expectation bounds, guarded `limsup` and `liminf` asymptotic laws, tightened mean-certain `Tendsto`
convergence, and the Tychonoff product sharpness theorem demonstrating persistent fluctuation across
the entire Knightian interval `[a, b]` whenever `a < b`.

## Main declarations

* `ProbabilityTheory.max_add_zero_sq_le`, `ProbabilityTheory.bcfDistIcc`,
  `ProbabilityTheory.IsSeqSublinearIndep.map_max_empiricalMean_sub_sq_le`,
  `ProbabilityTheory.IsSeqSublinearIndep.map_sublinearDistIcc_sq_empiricalMean_le`: quadratic hinge
  inequality and $O(1/n)$ empirical mean-square distance decay to `[a, b]`.
* `ProbabilityTheory.IsSeqSublinearIndep.lowerExpectation_and_apply_empiricalMean_lipschitz`,
  `ProbabilityTheory.IsSeqSublinearIndep.limsup_apply_empiricalMean_le`,
  `ProbabilityTheory.IsSeqSublinearIndep.sInf_le_liminf_lowerExpectation_empiricalMean`,
  `ProbabilityTheory.IsSeqSublinearIndep.tendsto_empiricalMean_of_mean_certain`: quantitative
  $O(n^{-1/2})$ Lipschitz sandwich, asymptotic upper/lower Peng WLLN, and mean-certain limit law.
* `ProbabilityTheory.tendsto_iccSeqMaximalExp_empiricalMean_coordIccBCF`,
  `ProbabilityTheory.exists_sharp_strict_gap_seqSublinearIndep_wlln`,
  `ProbabilityTheory.exists_nontrivial_seqSublinearIndep_wlln_witness`: sharpness under strict
  Knightian ambiguity `a < b` and active WLLN witnesses.
-/

public section

open Set Filter Topology
open scoped BoundedContinuousFunction NNReal Pointwise

namespace ProbabilityTheory

/-! ### 1. Peng's quantitative Weak Law of Large Numbers on `Ω →ᵇ ℝ` -/

section QuantitativePengWLLN
variable {Ω : Type*} [TopologicalSpace Ω]

/-- Point-to-interval distance observable `ω ↦ sublinearDistIcc a b (Z ω)` in `Ω →ᵇ ℝ`. -/
noncomputable def bcfDistIcc (a b : ℝ) (Z : Ω →ᵇ ℝ) : Ω →ᵇ ℝ :=
  bcfCompContinuous (sublinearDistIcc a b) (continuous_sublinearDistIcc a b) Z

/-- Definitional equation unfolding `bcfDistIcc a b Z` via `bcfCompContinuous`. -/
theorem bcfDistIcc_def (a b : ℝ) (Z : Ω →ᵇ ℝ) :
    bcfDistIcc a b Z =
      bcfCompContinuous (sublinearDistIcc a b) (continuous_sublinearDistIcc a b) Z := by rfl

/-- Pointwise evaluation of `bcfDistIcc a b Z` at `ω : Ω` as `sublinearDistIcc a b (Z ω)`. -/
@[simp, grind =] theorem bcfDistIcc_apply (a b : ℝ) (Z : Ω →ᵇ ℝ) (ω : Ω) :
    bcfDistIcc a b Z ω = sublinearDistIcc a b (Z ω) := by
  rw [bcfDistIcc_def, bcfCompContinuous_apply]

private lemma indep_sum_sub_bcf {ε : (Ω →ᵇ ℝ) → ℝ} {X : ℕ → Ω →ᵇ ℝ}
    (hind : IsSeqSublinearIndep ε X) (c : ℝ) {k : ℕ} (hk1 : 1 ≤ k) :
    IsSublinearIndep ε
      (∑ i ∈ Finset.range k, (X i - c • (1 : Ω →ᵇ ℝ))).toContinuousMap
      (X k - c • (1 : Ω →ᵇ ℝ)).toContinuousMap := by
  let sumSub : C(Fin k → ℝ, ℝ) :=
    ⟨fun v ↦ ∑ i : Fin k, (v i - c),
      continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).sub continuous_const⟩
  have hc := (isSeqSublinearIndep_iff.mp hind k hk1).comp_continuous sumSub
    ⟨fun y : ℝ ↦ y - c, continuous_id.sub continuous_const⟩
  have hT : sumSub.comp (bcfTuple fun i : Fin k ↦ X i.val).toContinuousMap =
      (∑ i ∈ Finset.range k, (X i - c • (1 : Ω →ᵇ ℝ))).toContinuousMap := by
    ext ω
    simp only [sumSub, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      BoundedContinuousFunction.coe_toContinuousMap, bcfTuple_apply, FunLike.coe_sum,
      Finset.sum_apply, sub_apply, smul_apply, one_apply, smul_eq_mul, mul_one]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ X j ω - c) k
  have hY : (ContinuousMap.mk (fun y : ℝ ↦ y - c) (continuous_id.sub continuous_const)).comp
      (X k).toContinuousMap = (X k - c • (1 : Ω →ᵇ ℝ)).toContinuousMap := by ext ω; simp
  rwa [hT, hY] at hc

/-- **Pointwise quadratic hinge inequality**: `max (s + y) 0 ^ 2 ≤ max s 0 ^ 2 + 2 * max s 0 * y +
y ^ 2` for all `s, y : ℝ`. -/
theorem max_add_zero_sq_le (s y : ℝ) :
    max (s + y) 0 ^ 2 ≤ max s 0 ^ 2 + 2 * max s 0 * y + y ^ 2 := by
  rcases le_or_gt (s + y) 0 with hsy | hsy
  · rw [max_eq_right hsy]; nlinarith [sq_nonneg (max s 0 + y)]
  · rw [max_eq_left hsy.le]
    rcases le_or_gt 0 s with hs | hs
    · rw [max_eq_left hs]; ring_nf; exact le_rfl
    · rw [max_eq_right hs.le]; nlinarith

private lemma map_le_sqrt_map_sq_bcf {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) (Z : Ω →ᵇ ℝ) :
    ε Z ≤ Real.sqrt (ε (Z ^ 2)) := by
  have hnn : 0 ≤ ε (Z ^ 2) := by
    have h0 : (0 : Ω →ᵇ ℝ) ≤ Z ^ 2 := fun ω ↦ sq_nonneg (Z ω)
    simpa only [hε.map_zero] using hε.monotone h0
  exact (le_abs_self (ε Z)).trans
    ((Real.le_sqrt (abs_nonneg _) hnn).mpr (by simpa [sq_abs] using hε.bcf_sq_apply_le_apply_sq Z))

/-- Inductive partial-sum upper hinge bound `ε (((∑_{i<n} (X_i - b • 1))⁺) ^ 2) ≤ n * C_pos`
on `Ω →ᵇ ℝ`. -/
theorem IsSeqSublinearIndep.map_max_sum_sub_sq_le {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {b C_pos : ℝ} {X : ℕ → Ω →ᵇ ℝ}
    (hind : IsSeqSublinearIndep ε X) (hmean_hi : ∀ i, ε (X i) ≤ b)
    (hvar_pos : ∀ i, ε ((X i - b • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C_pos) (n : ℕ) :
    ε ((∑ i ∈ Finset.range n, (X i - b • (1 : Ω →ᵇ ℝ)))⁺ ^ 2) ≤ (n : ℝ) * C_pos := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, posPart_zero, zero_pow (by norm_num : 2 ≠ 0),
      hε.map_zero, Nat.cast_zero, zero_mul, le_rfl]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_one, one_mul]
      refine (hε.monotone fun ω ↦ ?_).trans (hvar_pos 0)
      change ((X 0 - b • (1 : Ω →ᵇ ℝ))⁺ ^ 2) ω ≤ ((X 0 - b • (1 : Ω →ᵇ ℝ)) ^ 2) ω
      simp only [pow_apply, posPart_def, BoundedContinuousFunction.coe_sup, Pi.sup_apply,
        FunLike.coe_zero, Pi.zero_apply]
      rcases le_or_gt ((X 0 - b • (1 : Ω →ᵇ ℝ)) ω) 0 with h | h
      · rw [sup_eq_right.mpr h]; norm_num; exact sq_nonneg _
      · rw [sup_eq_left.mpr h.le]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let T : Ω →ᵇ ℝ := ∑ i ∈ Finset.range k, (X i - b • (1 : Ω →ᵇ ℝ))
      let Y : Ω →ᵇ ℝ := X k - b • (1 : Ω →ᵇ ℝ)
      let Tp : Ω →ᵇ ℝ := T⁺
      have hstep_pw : (∑ i ∈ Finset.range (k + 1), (X i - b • (1 : Ω →ᵇ ℝ)))⁺ ^ 2 ≤
          Tp ^ 2 + ((2 : ℝ) • (Tp * Y) + Y ^ 2) := fun ω ↦ by
        rw [Finset.sum_range_succ]
        change ((T + Y)⁺ ^ 2) ω ≤ (Tp ^ 2 + ((2 : ℝ) • (Tp * Y) + Y ^ 2)) ω
        simp only [pow_apply, posPart_def, BoundedContinuousFunction.coe_sup, Pi.sup_apply,
          FunLike.coe_zero, Pi.zero_apply, add_apply, smul_apply, mul_apply,
          smul_eq_mul, Tp]
        linarith [max_add_zero_sq_le (T ω) (Y ω)]
      have h1 := (hε.monotone hstep_pw).trans
        ((hε.map_add_le _ _).trans (add_le_add le_rfl (hε.map_add_le _ _)))
      have hind_TpY : IsSublinearIndep ε Tp.toContinuousMap Y.toContinuousMap := by
        have hc := (indep_sum_sub_bcf hind b hk1).comp_continuous_left
          ⟨fun t : ℝ ↦ max t 0, continuous_id.max continuous_const⟩
        have heq : (ContinuousMap.mk (fun t : ℝ ↦ max t 0)
              (continuous_id.max continuous_const)).comp T.toContinuousMap = Tp.toContinuousMap :=
          by ext ω; simp [Tp, posPart_def]
        rwa [heq] at hc
      have hTp_nn : (0 : Ω →ᵇ ℝ) ≤ Tp := posPart_nonneg T
      have hY_mean : ε Y ≤ 0 := by rw [hε.map_sub_smul]; linarith [hmean_hi k]
      have hcross : ε ((2 : ℝ) • (Tp * Y)) ≤ 0 := by
        rw [hε.map_smul_of_nonneg zero_le_two,
          hind_TpY.map_mul_of_nonneg_of_nonpos hε hTp_nn hY_mean]
        have hlo_nn : 0 ≤ lowerExpectation ε Tp := by
          simpa only [hε.lowerExpectation_zero] using hε.lowerExpectation_mono hTp_nn
        exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
          (mul_nonpos_of_nonneg_of_nonpos hlo_nn hY_mean)
      linarith [hvar_pos k, show ((k + 1 : ℕ) : ℝ) * C_pos = (k : ℝ) * C_pos + C_pos by
        push_cast; ring]

/-- Upper empirical excess bound `ε (((S̄_n - b • 1)⁺) ^ 2) ≤ C_pos / n` (`n ≥ 1`). -/
theorem IsSeqSublinearIndep.map_max_empiricalMean_sub_sq_le {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {b C_pos : ℝ} {X : ℕ → Ω →ᵇ ℝ}
    (hind : IsSeqSublinearIndep ε X) (hmean_hi : ∀ i, ε (X i) ≤ b)
    (hvar_pos : ∀ i, ε ((X i - b • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C_pos) {n : ℕ} (hn : 1 ≤ n) :
    ε ((bcfEmpiricalMean X n - b • (1 : Ω →ᵇ ℝ))⁺ ^ 2) ≤ C_pos / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hrew : (bcfEmpiricalMean X n - b • (1 : Ω →ᵇ ℝ))⁺ ^ 2 =
      ((n : ℝ) ^ 2)⁻¹ • ((∑ i ∈ Finset.range n, (X i - b • (1 : Ω →ᵇ ℝ)))⁺ ^ 2) := by
    ext ω
    simp only [pow_apply, posPart_def, BoundedContinuousFunction.coe_sup, Pi.sup_apply,
      FunLike.coe_zero, Pi.zero_apply, sub_apply, bcfEmpiricalMean_apply,
      smul_apply, one_apply, smul_eq_mul, mul_one, FunLike.coe_sum, Finset.sum_apply]
    have hdiff : (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - b =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω - b) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [hdiff, ← mul_zero (n : ℝ)⁻¹, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hn_pos.le), mul_zero,
      mul_pow, inv_pow]
  rw [hrew, hε.map_smul_of_nonneg (inv_nonneg.mpr (sq_nonneg (n : ℝ)))]
  calc ((n : ℝ) ^ 2)⁻¹ * ε ((∑ i ∈ Finset.range n, (X i - b • (1 : Ω →ᵇ ℝ)))⁺ ^ 2)
      ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * C_pos) :=
        mul_le_mul_of_nonneg_left (hind.map_max_sum_sub_sq_le hε hmean_hi hvar_pos n)
          (inv_nonneg.mpr (sq_nonneg _))
    _ = C_pos / (n : ℝ) := by field_simp [hn_pos.ne']

/-- Lower empirical shortfall bound `ε (((a • 1 - S̄_n)⁺) ^ 2) ≤ C_neg / n` (`n ≥ 1`). -/
theorem IsSeqSublinearIndep.map_max_sub_empiricalMean_sq_le {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {a C_neg : ℝ} {X : ℕ → Ω →ᵇ ℝ}
    (hind : IsSeqSublinearIndep ε X) (hmean_lo : ∀ i, a ≤ lowerExpectation ε (X i))
    (hvar_neg : ∀ i, ε ((a • (1 : Ω →ᵇ ℝ) - X i) ^ 2) ≤ C_neg) {n : ℕ} (hn : 1 ≤ n) :
    ε ((a • (1 : Ω →ᵇ ℝ) - bcfEmpiricalMean X n)⁺ ^ 2) ≤ C_neg / (n : ℝ) := by
  have hneg_mean : ∀ i, ε (-X i) ≤ -a := fun i ↦ by
    have h := hmean_lo i; rw [lowerExpectation_apply] at h; linarith
  have hneg_var : ∀ i, ε ((-X i - (-a) • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C_neg := fun i ↦ by
    simpa only [show (-X i - (-a) • (1 : Ω →ᵇ ℝ)) ^ 2 = (a • (1 : Ω →ᵇ ℝ) - X i) ^ 2 by
      ext; simp; ring] using hvar_neg i
  have hbound := hind.neg.map_max_empiricalMean_sub_sq_le hε hneg_mean hneg_var hn
  rwa [show bcfEmpiricalMean (fun i ↦ -X i) n - (-a) • (1 : Ω →ᵇ ℝ) =
    a • (1 : Ω →ᵇ ℝ) - bcfEmpiricalMean X n by
      ext ω; simp [bcfEmpiricalMean_apply, Finset.sum_neg_distrib, neg_div]; ring] at hbound

/-- **$O(1/n)$ mean-square distance decay** `ε (bcfDistIcc a b (S̄_n) ^ 2) ≤ (C_pos + C_neg) / n`
to `[a, b]` (`a ≤ b`, `n ≥ 1`). -/
theorem IsSeqSublinearIndep.map_sublinearDistIcc_sq_empiricalMean_le {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {a b C_pos C_neg : ℝ} (hab : a ≤ b)
    {X : ℕ → Ω →ᵇ ℝ} (hind : IsSeqSublinearIndep ε X)
    (hmean_lo : ∀ i, a ≤ lowerExpectation ε (X i)) (hmean_hi : ∀ i, ε (X i) ≤ b)
    (hvar_pos : ∀ i, ε ((X i - b • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C_pos)
    (hvar_neg : ∀ i, ε ((a • (1 : Ω →ᵇ ℝ) - X i) ^ 2) ≤ C_neg) {n : ℕ} (hn : 1 ≤ n) :
    ε (bcfDistIcc a b (bcfEmpiricalMean X n) ^ 2) ≤ (C_pos + C_neg) / (n : ℝ) := by
  have hdecomp : bcfDistIcc a b (bcfEmpiricalMean X n) ^ 2 =
      (bcfEmpiricalMean X n - b • (1 : Ω →ᵇ ℝ))⁺ ^ 2 +
      (a • (1 : Ω →ᵇ ℝ) - bcfEmpiricalMean X n)⁺ ^ 2 := by
    ext ω
    simp only [pow_apply, bcfDistIcc_apply, add_apply, posPart_def,
      BoundedContinuousFunction.coe_sup, Pi.sup_apply, FunLike.coe_zero,
      Pi.zero_apply, sub_apply, smul_apply, one_apply, smul_eq_mul, mul_one]
    exact sublinearDistIcc_sq_eq_add_sq hab _
  rw [hdecomp, add_div]
  exact (hε.map_add_le _ _).trans
    (add_le_add (hind.map_max_empiricalMean_sub_sq_le hε hmean_hi hvar_pos hn)
      (hind.map_max_sub_empiricalMean_sq_le hε hmean_lo hvar_neg hn))

/-- Nonasymptotic $O(n^{-1/2})$ upper bound `ε (φ ∘ S̄_n) ≤ sSup (φ '' [a, b]) +
K * √((C_pos + C_neg) / n)` for any `K`-Lipschitz `φ : ℝ →ᵇ ℝ`. -/
theorem IsSeqSublinearIndep.apply_empiricalMean_le_sSup_add {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {a b C_pos C_neg : ℝ} (hab : a ≤ b)
    {X : ℕ → Ω →ᵇ ℝ} (hind : IsSeqSublinearIndep ε X)
    (hmean_lo : ∀ i, a ≤ lowerExpectation ε (X i)) (hmean_hi : ∀ i, ε (X i) ≤ b)
    (hvar_pos : ∀ i, ε ((X i - b • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C_pos)
    (hvar_neg : ∀ i, ε ((a • (1 : Ω →ᵇ ℝ) - X i) ^ 2) ≤ C_neg)
    {K : ℝ≥0} {φ : ℝ →ᵇ ℝ} (hφ : LipschitzWith K φ) {n : ℕ} (hn : 1 ≤ n) :
    ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) ≤
      sSup ((⇑φ) '' Set.Icc a b) + (K : ℝ) * Real.sqrt ((C_pos + C_neg) / (n : ℝ)) := by
  let Sbar : Ω →ᵇ ℝ := bcfEmpiricalMean X n
  let D : Ω →ᵇ ℝ := bcfDistIcc a b Sbar
  have hpw : φ.compContinuous Sbar.toContinuousMap ≤
      (K : ℝ) • D + (sSup ((⇑φ) '' Set.Icc a b)) • (1 : Ω →ᵇ ℝ) := fun ω ↦ by
    change (φ.compContinuous Sbar.toContinuousMap) ω ≤
      ((K : ℝ) • D + (sSup ((⇑φ) '' Set.Icc a b)) • (1 : Ω →ᵇ ℝ)) ω
    simp only [BoundedContinuousFunction.compContinuous_apply,
      BoundedContinuousFunction.coe_toContinuousMap, add_apply, smul_apply, one_apply, smul_eq_mul,
      mul_one, D, bcfDistIcc_apply]
    let p : ℝ := max a (min b (Sbar ω))
    have hp_le : φ p ≤ sSup ((⇑φ) '' Set.Icc a b) :=
      le_csSup (φ.isBounded_image _).bddAbove
        ⟨p, ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, rfl⟩
    have hlip : |φ (Sbar ω) - φ p| ≤ (K : ℝ) * sublinearDistIcc a b (Sbar ω) := by
      have hd := hφ.dist_le_mul (Sbar ω) p
      rwa [Real.dist_eq, Real.dist_eq, abs_sub_clamp_eq_sublinearDistIcc hab (Sbar ω)] at hd
    linarith [(abs_le.mp hlip).2]
  have hm := hε.monotone hpw
  rw [hε.map_add_smul, hε.map_smul_of_nonneg (NNReal.coe_nonneg K)] at hm
  have hD : ε D ≤ Real.sqrt ((C_pos + C_neg) / (n : ℝ)) :=
    (map_le_sqrt_map_sq_bcf hε D).trans
      (Real.sqrt_le_sqrt
        (hind.map_sublinearDistIcc_sq_empiricalMean_le hε hab hmean_lo hmean_hi
          hvar_pos hvar_neg hn))
  linarith [mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg K)]

/-- Nonasymptotic $O(n^{-1/2})$ lower bound `sInf (φ '' [a, b]) - K * √((C_pos + C_neg) / n) ≤
lowerExpectation ε (φ ∘ S̄_n)` for any `K`-Lipschitz `φ : ℝ →ᵇ ℝ`. -/
theorem IsSeqSublinearIndep.sInf_sub_le_lowerExpectation_empiricalMean {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {a b C_pos C_neg : ℝ} (hab : a ≤ b)
    {X : ℕ → Ω →ᵇ ℝ} (hind : IsSeqSublinearIndep ε X)
    (hmean_lo : ∀ i, a ≤ lowerExpectation ε (X i)) (hmean_hi : ∀ i, ε (X i) ≤ b)
    (hvar_pos : ∀ i, ε ((X i - b • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C_pos)
    (hvar_neg : ∀ i, ε ((a • (1 : Ω →ᵇ ℝ) - X i) ^ 2) ≤ C_neg)
    {K : ℝ≥0} {φ : ℝ →ᵇ ℝ} (hφ : LipschitzWith K φ) {n : ℕ} (hn : 1 ≤ n) :
    sInf ((⇑φ) '' Set.Icc a b) - (K : ℝ) * Real.sqrt ((C_pos + C_neg) / (n : ℝ)) ≤
      lowerExpectation ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) := by
  have hup := hind.apply_empiricalMean_le_sSup_add hε hab hmean_lo hmean_hi hvar_pos hvar_neg
    (show LipschitzWith K (-φ) by simpa only [FunLike.coe_neg] using hφ.neg) hn
  rw [show (⇑(-φ)) '' Set.Icc a b = -((⇑φ) '' Set.Icc a b) by
      rw [FunLike.coe_neg, ← Set.image_neg_eq_neg, ← Set.image_comp]; rfl,
    Real.sSup_neg] at hup
  have hneg : -(φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) =
      (-φ).compContinuous (bcfEmpiricalMean X n).toContinuousMap := by ext; rfl
  rw [lowerExpectation_apply, hneg]; linarith

/-- **Quantitative two-sided Peng Weak Law of Large Numbers**: complete $O(n^{-1/2})$ Lipschitz
sandwich on `[a, b]` (`a ≤ b`, `n ≥ 1`). -/
theorem IsSeqSublinearIndep.lowerExpectation_and_apply_empiricalMean_lipschitz {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {a b C_pos C_neg : ℝ} (hab : a ≤ b)
    {X : ℕ → Ω →ᵇ ℝ} (hind : IsSeqSublinearIndep ε X)
    (hmean_lo : ∀ i, a ≤ lowerExpectation ε (X i)) (hmean_hi : ∀ i, ε (X i) ≤ b)
    (hvar_pos : ∀ i, ε ((X i - b • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C_pos)
    (hvar_neg : ∀ i, ε ((a • (1 : Ω →ᵇ ℝ) - X i) ^ 2) ≤ C_neg)
    {K : ℝ≥0} {φ : ℝ →ᵇ ℝ} (hφ : LipschitzWith K φ) {n : ℕ} (hn : 1 ≤ n) :
    sInf ((⇑φ) '' Set.Icc a b) - (K : ℝ) * Real.sqrt ((C_pos + C_neg) / (n : ℝ)) ≤
      lowerExpectation ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) ∧
    lowerExpectation ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) ≤
      ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) ∧
    ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) ≤
      sSup ((⇑φ) '' Set.Icc a b) + (K : ℝ) * Real.sqrt ((C_pos + C_neg) / (n : ℝ)) :=
  ⟨hind.sInf_sub_le_lowerExpectation_empiricalMean hε hab hmean_lo hmean_hi hvar_pos hvar_neg
    hφ hn,
   hε.lowerExpectation_le _,
   hind.apply_empiricalMean_le_sSup_add hε hab hmean_lo hmean_hi hvar_pos hvar_neg hφ hn⟩

private lemma tendsto_const_mul_sqrt_div_atTop_zero (K C : ℝ) :
    Tendsto (fun n : ℕ ↦ K * Real.sqrt (C / (n : ℝ))) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (C / (n : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [Real.sqrt_zero] at hsqrt
  simpa only [mul_zero] using tendsto_const_nhds.mul hsqrt

/-- **Asymptotic upper Peng WLLN**: `limsup_{n → ∞} ε (φ ∘ S̄_n) ≤ sSup (φ '' Set.Icc a b)` with
explicit boundedness/coboundedness verification on `atTop`. -/
theorem IsSeqSublinearIndep.limsup_apply_empiricalMean_le {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {a b C_pos C_neg : ℝ} (hab : a ≤ b)
    {X : ℕ → Ω →ᵇ ℝ} (hind : IsSeqSublinearIndep ε X)
    (hmean_lo : ∀ i, a ≤ lowerExpectation ε (X i)) (hmean_hi : ∀ i, ε (X i) ≤ b)
    (hvar_pos : ∀ i, ε ((X i - b • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C_pos)
    (hvar_neg : ∀ i, ε ((a • (1 : Ω →ᵇ ℝ) - X i) ^ 2) ≤ C_neg)
    {K : ℝ≥0} {φ : ℝ →ᵇ ℝ} (hφ : LipschitzWith K φ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap)) ∧
    IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap)) ∧
    limsup (fun n : ℕ ↦ ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap)) atTop ≤
      sSup ((⇑φ) '' Set.Icc a b) := by
  let u : ℕ → ℝ := fun n ↦ ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap)
  have hbdd_u : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨‖φ‖, fun n ↦
    (hε.monotone fun ω ↦ by
      change (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) ω ≤ (‖φ‖ • (1 : Ω →ᵇ ℝ)) ω
      simpa using φ.apply_le_norm _).trans_eq (hε.map_smul_unit ‖φ‖)⟩
  have hcobdd_u : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun n ↦
      (hε.map_smul_unit (-‖φ‖)).symm.trans_le (hε.monotone fun ω ↦ by
        change (-‖φ‖ • (1 : Ω →ᵇ ℝ)) ω ≤ (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) ω
        simpa using φ.neg_norm_le_apply _))
  have hv : Tendsto (fun n : ℕ ↦ sSup ((⇑φ) '' Set.Icc a b) +
      (K : ℝ) * Real.sqrt ((C_pos + C_neg) / (n : ℝ))) atTop (𝓝 (sSup ((⇑φ) '' Set.Icc a b))) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_mul_sqrt_div_atTop_zero (K : ℝ) (C_pos + C_neg))
  refine ⟨hbdd_u, hcobdd_u, (limsup_le_limsup (eventually_atTop.mpr ⟨1, fun n hn ↦
    hind.apply_empiricalMean_le_sSup_add hε hab hmean_lo hmean_hi hvar_pos hvar_neg hφ hn⟩)
    hcobdd_u hv.isBoundedUnder_le).trans_eq hv.limsup_eq⟩

/-- **Asymptotic lower Peng WLLN**: `sInf (φ '' Set.Icc a b) ≤ liminf_{n → ∞}
lowerExpectation ε (φ ∘ S̄_n)` with explicit boundedness/coboundedness verification on `atTop`. -/
theorem IsSeqSublinearIndep.sInf_le_liminf_lowerExpectation_empiricalMean {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {a b C_pos C_neg : ℝ} (hab : a ≤ b)
    {X : ℕ → Ω →ᵇ ℝ} (hind : IsSeqSublinearIndep ε X)
    (hmean_lo : ∀ i, a ≤ lowerExpectation ε (X i)) (hmean_hi : ∀ i, ε (X i) ≤ b)
    (hvar_pos : ∀ i, ε ((X i - b • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C_pos)
    (hvar_neg : ∀ i, ε ((a • (1 : Ω →ᵇ ℝ) - X i) ^ 2) ≤ C_neg)
    {K : ℝ≥0} {φ : ℝ →ᵇ ℝ} (hφ : LipschitzWith K φ) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ lowerExpectation ε
        (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap)) ∧
    IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ lowerExpectation ε
        (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap)) ∧
    sInf ((⇑φ) '' Set.Icc a b) ≤
      liminf (fun n : ℕ ↦ lowerExpectation ε
        (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap)) atTop := by
  let u : ℕ → ℝ := fun n ↦
    lowerExpectation ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap)
  have hbdd_u : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨-‖φ‖, fun n ↦
    (hε.lowerExpectation_smul_unit (-‖φ‖)).symm.trans_le (hε.lowerExpectation_mono fun ω ↦ by
      change (-‖φ‖ • (1 : Ω →ᵇ ℝ)) ω ≤ (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) ω
      simpa using φ.neg_norm_le_apply _)⟩
  have hcobdd_u : IsCoboundedUnder (· ≥ ·) atTop u :=
    isCoboundedUnder_ge_of_eventually_le atTop (Eventually.of_forall fun n ↦
      (hε.lowerExpectation_mono fun ω ↦ by
        change (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) ω ≤ (‖φ‖ • (1 : Ω →ᵇ ℝ)) ω
        simpa using φ.apply_le_norm _).trans_eq (hε.lowerExpectation_smul_unit ‖φ‖))
  have hv : Tendsto (fun n : ℕ ↦ sInf ((⇑φ) '' Set.Icc a b) -
      (K : ℝ) * Real.sqrt ((C_pos + C_neg) / (n : ℝ))) atTop (𝓝 (sInf ((⇑φ) '' Set.Icc a b))) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_mul_sqrt_div_atTop_zero (K : ℝ) (C_pos + C_neg))
  refine ⟨hbdd_u, hcobdd_u, hv.liminf_eq.symm.trans_le (liminf_le_liminf
    (eventually_atTop.mpr ⟨1, fun n hn ↦
      hind.sInf_sub_le_lowerExpectation_empiricalMean hε hab hmean_lo hmean_hi hvar_pos
        hvar_neg hφ hn⟩) hv.isBoundedUnder_ge hcobdd_u)⟩

/-- **Tightened mean-certain $O(n^{-1/2})$ rate**: when `lowerExpectation ε (X i) = ε (X i) = μ`
and `ε ((X i - μ • 1)^2) ≤ C`, exact second-moment additivity gives
`|ε (φ ∘ S̄_n) - φ μ| ≤ K * √(C / n)` for every `n ≥ 1`. -/
theorem IsSeqSublinearIndep.abs_apply_empiricalMean_sub_le_of_mean_certain {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {μ C : ℝ} {X : ℕ → Ω →ᵇ ℝ}
    (hind : IsSeqSublinearIndep ε X)
    (hlo : ∀ i, lowerExpectation ε (X i) = μ) (hhi : ∀ i, ε (X i) = μ)
    (hvar : ∀ i, ε ((X i - μ • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C)
    {K : ℝ≥0} {φ : ℝ →ᵇ ℝ} (hφ : LipschitzWith K φ) {n : ℕ} (hn : 1 ≤ n) :
    |ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) - φ μ| ≤
      (K : ℝ) * Real.sqrt (C / (n : ℝ)) := by
  have hsum_sq : ∀ m : ℕ,
      ε ((∑ i ∈ Finset.range m, (X i - μ • (1 : Ω →ᵇ ℝ))) ^ 2) ≤ (m : ℝ) * C := by
    intro m; induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_pow (by norm_num : 2 ≠ 0),
        hε.map_zero, Nat.cast_zero, zero_mul, le_rfl]
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_one,
          one_mul] using hvar 0
      · let Y : Ω →ᵇ ℝ := X k - μ • (1 : Ω →ᵇ ℝ)
        have hind_TY := indep_sum_sub_bcf hind μ (Nat.pos_of_ne_zero hk0)
        have hY_pos : ε Y = 0 := by rw [hε.map_sub_smul, hhi k, sub_self]
        have hY_neg : ε (-Y) = 0 := by
          have hl := hlo k; rw [lowerExpectation_apply] at hl
          rw [show -Y = -X k + μ • (1 : Ω →ᵇ ℝ) by ext; simp [Y]; ring, hε.map_add_smul]; linarith
        rw [Finset.sum_range_succ, hind_TY.map_add_sq_of_map_zero hε hY_pos hY_neg]
        linarith [hvar k, show ((k + 1 : ℕ) : ℝ) * C = (k : ℝ) * C + C by push_cast; ring]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let Sbar : Ω →ᵇ ℝ := bcfEmpiricalMean X n
  have hmean_sq : ε ((Sbar - μ • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C / (n : ℝ) := by
    have hrew : (Sbar - μ • (1 : Ω →ᵇ ℝ)) ^ 2 =
        ((n : ℝ) ^ 2)⁻¹ • (∑ i ∈ Finset.range n, (X i - μ • (1 : Ω →ᵇ ℝ))) ^ 2 := by
      ext ω
      simp only [pow_apply, sub_apply, smul_apply, one_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_eq_mul, mul_one, Sbar, bcfEmpiricalMean_apply]
      have hd : (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - μ =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω - μ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [hd, mul_pow, inv_pow]
    rw [hrew, hε.map_smul_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    calc ((n : ℝ) ^ 2)⁻¹ * ε ((∑ i ∈ Finset.range n, (X i - μ • (1 : Ω →ᵇ ℝ))) ^ 2)
        ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * C) :=
          mul_le_mul_of_nonneg_left (hsum_sq n) (inv_nonneg.mpr (sq_nonneg _))
      _ = C / (n : ℝ) := by field_simp [hn_pos.ne']
  let A : Ω →ᵇ ℝ := bcfCompContinuous abs continuous_abs (Sbar - μ • (1 : Ω →ᵇ ℝ))
  have hA_sq : A ^ 2 = (Sbar - μ • (1 : Ω →ᵇ ℝ)) ^ 2 := by ext ω; simp [A, sq_abs]
  have habs_le : ε A ≤ Real.sqrt (C / (n : ℝ)) :=
    (map_le_sqrt_map_sq_bcf hε A).trans (Real.sqrt_le_sqrt (hA_sq ▸ hmean_sq))
  have hmul := mul_le_mul_of_nonneg_left habs_le (NNReal.coe_nonneg K)
  have hup : ε (φ.compContinuous Sbar.toContinuousMap) - φ μ ≤
      (K : ℝ) * Real.sqrt (C / (n : ℝ)) := by
    have hpw : φ.compContinuous Sbar.toContinuousMap ≤
        (K : ℝ) • A + (φ μ) • (1 : Ω →ᵇ ℝ) := fun ω ↦ by
      change (φ.compContinuous Sbar.toContinuousMap) ω ≤
        ((K : ℝ) • A + (φ μ) • (1 : Ω →ᵇ ℝ)) ω
      simp only [BoundedContinuousFunction.compContinuous_apply,
        BoundedContinuousFunction.coe_toContinuousMap, add_apply, smul_apply, one_apply,
        smul_eq_mul, mul_one, A, bcfCompContinuous_apply, sub_apply]
      have hd := hφ.dist_le_mul (Sbar ω) μ; rw [Real.dist_eq, Real.dist_eq] at hd
      linarith [(abs_le.mp hd).2]
    have hm := hε.monotone hpw
    rw [hε.map_add_smul, hε.map_smul_of_nonneg (NNReal.coe_nonneg K)] at hm; linarith
  have hlo_bound : φ μ - ε (φ.compContinuous Sbar.toContinuousMap) ≤
      (K : ℝ) * Real.sqrt (C / (n : ℝ)) := by
    have hpw : (φ μ) • (1 : Ω →ᵇ ℝ) ≤
        φ.compContinuous Sbar.toContinuousMap + (K : ℝ) • A := fun ω ↦ by
      change ((φ μ) • (1 : Ω →ᵇ ℝ)) ω ≤
        (φ.compContinuous Sbar.toContinuousMap + (K : ℝ) • A) ω
      simp only [BoundedContinuousFunction.compContinuous_apply,
        BoundedContinuousFunction.coe_toContinuousMap, add_apply, smul_apply, one_apply,
        smul_eq_mul, mul_one, A, bcfCompContinuous_apply, sub_apply]
      have hd := hφ.dist_le_mul (Sbar ω) μ; rw [Real.dist_eq, Real.dist_eq] at hd
      linarith [(abs_le.mp hd).1]
    have hm := (hε.map_smul_unit (φ μ)).symm.trans_le
      ((hε.monotone hpw).trans (hε.map_add_le _ _))
    rw [hε.map_smul_of_nonneg (NNReal.coe_nonneg K)] at hm; linarith
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- **Mean-certain Peng Weak Law of Large Numbers** (upper expectation): when
`lowerExpectation ε (X i) = ε (X i) = μ` and `ε ((X i - μ • 1)^2) ≤ C`,
`ε (φ ∘ S̄_n) → φ μ` as `n → ∞` for every Lipschitz `φ : ℝ →ᵇ ℝ`. -/
theorem IsSeqSublinearIndep.tendsto_empiricalMean_of_mean_certain {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {μ C : ℝ} {X : ℕ → Ω →ᵇ ℝ}
    (hind : IsSeqSublinearIndep ε X)
    (hlo : ∀ i, lowerExpectation ε (X i) = μ) (hhi : ∀ i, ε (X i) = μ)
    (hvar : ∀ i, ε ((X i - μ • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C)
    {K : ℝ≥0} {φ : ℝ →ᵇ ℝ} (hφ : LipschitzWith K φ) :
    Tendsto (fun n : ℕ ↦ ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap))
      atTop (𝓝 (φ μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_mul_sqrt_div_atTop_zero (K : ℝ) C)
  exact eventually_atTop.mpr ⟨1, fun n hn ↦ by
    rw [Real.norm_eq_abs]
    exact hind.abs_apply_empiricalMean_sub_le_of_mean_certain hε hlo hhi hvar hφ hn⟩

/-- **Mean-certain Peng Weak Law of Large Numbers** (conjugate lower expectation): when
`lowerExpectation ε (X i) = ε (X i) = μ` and `ε ((X i - μ • 1)^2) ≤ C`,
`lowerExpectation ε (φ ∘ S̄_n) → φ μ` as `n → ∞` for every Lipschitz `φ : ℝ →ᵇ ℝ`. -/
theorem IsSeqSublinearIndep.tendsto_lowerExpectation_empiricalMean_of_mean_certain
    {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε) {μ C : ℝ} {X : ℕ → Ω →ᵇ ℝ}
    (hind : IsSeqSublinearIndep ε X)
    (hlo : ∀ i, lowerExpectation ε (X i) = μ) (hhi : ∀ i, ε (X i) = μ)
    (hvar : ∀ i, ε ((X i - μ • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ C)
    {K : ℝ≥0} {φ : ℝ →ᵇ ℝ} (hφ : LipschitzWith K φ) :
    Tendsto (fun n : ℕ ↦ lowerExpectation ε
      (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap)) atTop (𝓝 (φ μ)) := by
  have ht := (hind.tendsto_empiricalMean_of_mean_certain hε hlo hhi hvar
    (show LipschitzWith K (-φ) by simpa only [FunLike.coe_neg] using hφ.neg)).neg
  have hnhds : 𝓝 (-(-φ) μ) = 𝓝 (φ μ) := by rw [neg_apply, neg_neg]
  rw [hnhds] at ht
  exact ht.congr fun n ↦ by
    rw [lowerExpectation_apply]; congr 1

end QuantitativePengWLLN

/-! ### 2. Sharpness under strict Knightian ambiguity (`a < b`) and active WLLN witnesses -/

section SharpnessAndWitnesses

/-- Exact asymptotic attainment on `ℕ → Set.Icc a b` (`a ≤ b`): for every `φ : ℝ →ᵇ ℝ`,
`iccSeqMaximalExp a b (φ ∘ S̄_n) = sSup (φ '' [a, b])` for all `n ≥ 1`, hence converges to
`sSup (φ '' [a, b])`. -/
theorem tendsto_iccSeqMaximalExp_empiricalMean_coordIccBCF {a b : ℝ} (hab : a ≤ b) (φ : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ iccSeqMaximalExp a b
        (φ.compContinuous (bcfEmpiricalMean (coordIccBCF a b) n).toContinuousMap))
      atTop (𝓝 (sSup ((⇑φ) '' Set.Icc a b))) := by
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  exact ((((isSeqSublinearIndep_coordIccBCF hab).isMaximalDistributed_empiricalMean hab
      (isMaximalDistributed_coordIccBCF hab) hn).compContinuous_eq φ).trans
      (maximalExpectation_apply a b φ)).symm

/-- **Sharpness of Peng's Quantitative WLLN under strict Knightian ambiguity (`a < b`)**: for any
`a < b`, the product realization `(iccSeqMaximalExp a b, coordIccBCF a b)` on
`(ℕ → Set.Icc a b) →ᵇ ℝ` simultaneously satisfies `IsSublinearExpectation 1`,
`IsSeqSublinearIndep`, `IsMaximalDistributed` on `[a, b]` with strict ambiguity gap
`lowerExpectation ε (X i) = a < b = ε (X i)` for every `i`, all quadratic excess hypotheses of the
Quantitative Peng WLLN with `C_+ = C_- = (b - a) ^ 2`, AND achieves exact equality
`ε (φ ∘ S̄_n) = sSup (φ '' [a, b])` and `lowerExpectation ε (φ ∘ S̄_n) = sInf (φ '' [a, b])` for
every `φ : ℝ →ᵇ ℝ` and every `n ≥ 1`. -/
theorem exists_sharp_strict_gap_seqSublinearIndep_wlln {a b : ℝ} (hab : a < b) :
    ∃ (ε : ((ℕ → Set.Icc a b) →ᵇ ℝ) → ℝ) (X : ℕ → (ℕ → Set.Icc a b) →ᵇ ℝ),
      IsSublinearExpectation 1 ε ∧
      IsSeqSublinearIndep ε X ∧
      (∀ i, IsMaximalDistributed ε a b (X i)) ∧
      (∀ i, lowerExpectation ε (X i) = a ∧ ε (X i) = b ∧ lowerExpectation ε (X i) < ε (X i)) ∧
      (∀ i, ε ((X i - b • (1 : (ℕ → Set.Icc a b) →ᵇ ℝ)) ^ 2) ≤ (b - a) ^ 2) ∧
      (∀ i, ε ((a • (1 : (ℕ → Set.Icc a b) →ᵇ ℝ) - X i) ^ 2) ≤ (b - a) ^ 2) ∧
      (∀ (φ : ℝ →ᵇ ℝ) {n : ℕ}, 1 ≤ n →
        ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) =
          sSup ((⇑φ) '' Set.Icc a b) ∧
        lowerExpectation ε (φ.compContinuous (bcfEmpiricalMean X n).toContinuousMap) =
          sInf ((⇑φ) '' Set.Icc a b)) := by
  let ε := iccSeqMaximalExp a b
  let X := coordIccBCF a b
  have hε := isSublinearExpectation_iccSeqMaximalExp hab.le
  have hind := isSeqSublinearIndep_coordIccBCF hab.le
  have hmax := isMaximalDistributed_coordIccBCF hab.le
  have hsq (i : ℕ) (Z : (ℕ → Set.Icc a b) →ᵇ ℝ) (hZ : ∀ ω, Z ω ^ 2 ≤ (b - a) ^ 2) :
      ε (Z ^ 2) ≤ (b - a) ^ 2 :=
    (hε.monotone fun ω ↦ by
      change (Z ^ 2) ω ≤ (((b - a) ^ 2) • (1 : (ℕ → Set.Icc a b) →ᵇ ℝ)) ω
      simpa using hZ ω).trans_eq (hε.map_smul_unit ((b - a) ^ 2))
  refine ⟨ε, X, hε, hind, hmax,
    fun i ↦ ⟨(hmax i).lowerExpectation_eq hab.le, (hmax i).apply_eq hab.le,
      by linarith [(hmax i).lowerExpectation_eq hab.le, (hmax i).apply_eq hab.le]⟩,
    fun i ↦ hsq i _ fun ω ↦ by
      rcases (ω i).property with ⟨h1, h2⟩
      simp only [X, coordIccBCF_apply, sub_apply, smul_apply, one_apply, smul_eq_mul, mul_one]
      nlinarith,
    fun i ↦ hsq i _ fun ω ↦ by
      rcases (ω i).property with ⟨h1, h2⟩
      simp only [X, coordIccBCF_apply, sub_apply, smul_apply, one_apply, smul_eq_mul, mul_one]
      nlinarith,
    fun φ _ hn ↦
      let hm := hind.isMaximalDistributed_empiricalMean hab.le hmax hn
      ⟨(hm.compContinuous_eq φ).trans (maximalExpectation_apply a b φ),
       hm.lowerExpectation_comp_eq_sInf hab.le φ⟩⟩

/-- Concrete `[0, 1]` specialization of `exists_sharp_strict_gap_seqSublinearIndep_wlln` providing
an active strict-ambiguity WLLN witness with persistent gap `0 < 1` at every index `i : ℕ`. -/
theorem exists_nontrivial_seqSublinearIndep_wlln_witness :
    ∃ (ε : ((ℕ → Set.Icc (0 : ℝ) 1) →ᵇ ℝ) → ℝ) (X : ℕ → (ℕ → Set.Icc (0 : ℝ) 1) →ᵇ ℝ),
      IsSublinearExpectation 1 ε ∧
      IsSeqSublinearIndep ε X ∧
      (∀ i, IsMaximalDistributed ε 0 1 (X i)) ∧
      (∀ i, lowerExpectation ε (X i) = 0 ∧ ε (X i) = 1 ∧ lowerExpectation ε (X i) < ε (X i)) ∧
      (∀ i, ε ((X i - (1 : ℝ) • (1 : (ℕ → Set.Icc (0 : ℝ) 1) →ᵇ ℝ)) ^ 2) ≤ 1) ∧
      (∀ i, ε (((0 : ℝ) • (1 : (ℕ → Set.Icc (0 : ℝ) 1) →ᵇ ℝ) - X i) ^ 2) ≤ 1) := by
  obtain ⟨ε, X, hε, hind, hmax, hgap, hv1, hv2, _⟩ :=
    exists_sharp_strict_gap_seqSublinearIndep_wlln zero_lt_one
  exact ⟨ε, X, hε, hind, hmax, hgap, by simpa using hv1, by simpa using hv2⟩

end SharpnessAndWitnesses

end ProbabilityTheory
