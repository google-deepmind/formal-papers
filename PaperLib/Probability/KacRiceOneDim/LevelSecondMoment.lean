module

public import PaperLib.Probability.KacRiceOneDim.LevelSeparatedMoment
public import PaperLib.Probability.KacRiceOneDim.Moments

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# One-Dimensional Arbitrary-Level Kac–Rice Second-Moment and Variance Formulas

Reusable foundations in Lean with standard axioms for one-dimensional Kac–Rice second-moment,
factorial second-moment, and variance formulas at an arbitrary threshold level `u : ℝ` under `C¹`
sample-path and `C²` covariance regularity, publicly re-exporting
`PaperLib.Probability.KacRiceOneDim.LevelSeparatedMoment` and
`PaperLib.Probability.KacRiceOneDim.LevelSecondDensity`:
1. **Monotone dyadic off-diagonal exhaustion (`C¹` paths)**:
   unconditional Tonelli factorial second moments `lintegral_ncard_upcrossing_mul_sub_one_Icc_eq`
   and `lintegral_ncard_levelSet_mul_sub_one_Icc_eq` over `[a, b] ×ˢ [a, b]`.
2. **`L²` integrability, Bochner factorial second moment, and variance**:
   under `IntegrableOn` of `upcrossingDensity2 r u` (or `levelCrossingDensity2 r u`) on
   `[a, b] ×ˢ [a, b]`, establishes `MemLp ... 2 P` (`memLp_two_ncard_upcrossing_Icc`,
   `memLp_two_ncard_levelSet_Icc`), Bochner factorial second moments
   (`integral_ncard_upcrossing_sq_sub_Icc_eq`, `integral_ncard_levelSet_sq_sub_Icc_eq`), and exact
   Kac–Rice variance identities on `[a, b]` and `(a, b]` in both iterated and product-box
   integral forms (`variance_ncard_upcrossing_Icc_eq`, `variance_ncard_upcrossing_Icc_eq_prod`,
   `variance_ncard_upcrossing_Ioc_eq`, `variance_ncard_levelSet_Icc_eq`,
   `variance_ncard_levelSet_Icc_eq_prod`, `variance_ncard_levelSet_Ioc_eq`).
3. **Nonzero-level non-vacuity witness**: `exists_variance_ncard_upcrossing_cubic_witness` for the
   4D Gaussian cubic polynomial on `[0, 1]` at level `u = 1`.

## Main declarations

- `ProbabilityTheory`: `lintegral_ncard_upcrossing_mul_sub_one_Icc_eq`,
  `lintegral_ncard_levelSet_mul_sub_one_Icc_eq`,
  `memLp_two_ncard_upcrossing_Icc`, `integral_ncard_upcrossing_sq_sub_Icc_eq`,
  `variance_ncard_upcrossing_Icc_eq`, `variance_ncard_upcrossing_Icc_eq_prod`,
  `variance_ncard_upcrossing_Ioc_eq`, `memLp_two_ncard_levelSet_Icc`,
  `integral_ncard_levelSet_sq_sub_Icc_eq`, `variance_ncard_levelSet_Icc_eq`,
  `variance_ncard_levelSet_Icc_eq_prod`, `variance_ncard_levelSet_Ioc_eq`,
  `exists_variance_ncard_upcrossing_cubic_witness`

## References

* Shivang Rawat, Flaviano Morone, David J. Heeger, Stefano Martiniani, *Exact Variance and Fano
  Factor for Arbitrary Level Crossings in Stationary Gaussian Processes*, arXiv:2605.25278
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix Polynomial

namespace ProbabilityTheory

/-! ### Step B: Monotone Dyadic Off-Diagonal Exhaustion (`C¹` Sample Paths) -/

section GlobalSecondMoment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℝ → Ω → ℝ}
  {r : ℝ → ℝ → ℝ} {U : Set ℝ}

private lemma exists_var_lower_bound_lvl2 {a b : ℝ} (hab : a ≤ b)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∃ c > 0, ∀ t ∈ Set.Icc a b, c ≤ Var[Y t; P] := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  have hvar_eq : ∀ t, Var[Y t; P] = r t t := fun t ↦ by
    rw [variance_eq_sub (hY.hasGaussianLaw_eval t).memLp_two, hmean t, zero_pow two_ne_zero,
      sub_zero, hr t t]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ sq (Y t ω))
  obtain ⟨_, _, _, _, hcr, _, _, _⟩ := hasDerivAt_and_continuousOn_r10_r01_r11 hU hr_symm hcov_reg
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hab⟩⟩
    (hcr.comp (continuous_id.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hab_U hs, hab_U hs⟩)
  have ht₀_pos : 0 < r t₀ t₀ :=
    lt_of_le_of_ne (by rw [hr t₀ t₀]; exact integral_nonneg fun ω ↦ mul_self_nonneg (Y t₀ ω))
      fun h0 ↦ by
        have hd := hdet t₀ ht₀
        rw [det_kacCovPair, ← h0, zero_mul, zero_sub] at hd; linarith [sq_nonneg (r10 r t₀ t₀)]
  exact ⟨r t₀ t₀, ht₀_pos, fun t ht ↦ by rw [hvar_eq t]; exact hmin ht⟩


private def dyadicSepLvl (j k : ℕ) : Prop := j + 2 ≤ k ∨ k + 2 ≤ j

private instance instDecidableDyadicSepLvl (j k : ℕ) : Decidable (dyadicSepLvl j k) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def dyadicSubCountLvl (a b u : ℝ) (Q : (ℝ → ℝ) → ℝ → Prop) (p j : ℕ) (f : ℝ → ℝ) : ℕ :=
  Set.ncard {t ∈ Set.Icc (Real.dyadicGridPoint a b p j) (Real.dyadicGridPoint a b p (j + 1)) |
    f t = u ∧ Q f t}

private def dyadicOffDiagPairsLvl (a b u : ℝ) (Q : (ℝ → ℝ) → ℝ → Prop) (p : ℕ) (f : ℝ → ℝ) :
    ℕ :=
  ∑ j ∈ Finset.range (2 ^ p), ∑ k ∈ Finset.range (2 ^ p),
    if dyadicSepLvl j k then dyadicSubCountLvl a b u Q p j f * dyadicSubCountLvl a b u Q p k f
    else 0

private lemma sum_range_two_mul_lvl {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ m ∈ Finset.range (2 * n), g m = ∑ j ∈ Finset.range n, (g (2 * j) + g (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

private lemma dyadicSubCountLvl_split {a b u : ℝ} (hab : a < b) (Q : (ℝ → ℝ) → ℝ → Prop)
    {f : ℝ → ℝ} (hZ_fin : {t ∈ Set.Icc a b | f t = u ∧ Q f t}.Finite)
    (hgrid : ∀ p k, k ≤ 2 ^ p → f (Real.dyadicGridPoint a b p k) ≠ u) (p : ℕ) {j : ℕ}
    (hj : j < 2 ^ p) :
    dyadicSubCountLvl a b u Q p j f =
      dyadicSubCountLvl a b u Q (p + 1) (2 * j) f +
        dyadicSubCountLvl a b u Q (p + 1) (2 * j + 1) f := by
  let t₀ := Real.dyadicGridPoint a b (p + 1) (2 * j)
  let t₁ := Real.dyadicGridPoint a b (p + 1) (2 * j + 1)
  let t₂ := Real.dyadicGridPoint a b (p + 1) (2 * j + 1 + 1)
  have ht₀ : t₀ = Real.dyadicGridPoint a b p j := Real.dyadicGridPoint_succ_two_mul a b p j
  have ht₂ : t₂ = Real.dyadicGridPoint a b p (j + 1) := by
    change Real.dyadicGridPoint a b (p + 1) (2 * j + 1 + 1) = _
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
    exact Real.dyadicGridPoint_succ_two_mul a b p (j + 1)
  have ht₀₁ : t₀ ≤ t₁ := (Real.dyadicGridPoint_strictMono hab (p + 1) (by omega)).le
  have ht₁₂ : t₁ ≤ t₂ := (Real.dyadicGridPoint_strictMono hab (p + 1) (by omega)).le
  let S₀ := {t ∈ Set.Icc t₀ t₁ | f t = u ∧ Q f t}
  let S₁ := {t ∈ Set.Icc t₁ t₂ | f t = u ∧ Q f t}
  have hS₀_fin : S₀.Finite := hZ_fin.subset fun t ht ↦ ⟨⟨(Real.dyadicGridPoint_mem_Icc hab.le
    (p + 1) (by omega)).1.trans ht.1.1, ht.1.2.trans (Real.dyadicGridPoint_mem_Icc hab.le (p + 1)
      (by omega)).2⟩, ht.2⟩
  have hS₁_fin : S₁.Finite := hZ_fin.subset fun t ht ↦ ⟨⟨(Real.dyadicGridPoint_mem_Icc hab.le
    (p + 1) (by omega)).1.trans ht.1.1, ht.1.2.trans (Real.dyadicGridPoint_mem_Icc hab.le (p + 1)
      (by omega)).2⟩, ht.2⟩
  have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.2 fun t ht0 ht1 ↦ by
    have heq : Real.dyadicGridPoint a b (p + 1) (2 * j + 1) = t := by linarith [ht0.1.2, ht1.1.1]
    exact hgrid (p + 1) (2 * j + 1) (by omega) (by rw [heq]; exact ht0.2.1)
  have hunion : {t ∈ Set.Icc (Real.dyadicGridPoint a b p j) (Real.dyadicGridPoint a b p (j + 1)) |
      f t = u ∧ Q f t} = S₀ ∪ S₁ := by
    rw [← ht₀, ← ht₂, ← Set.Icc_union_Icc_eq_Icc ht₀₁ ht₁₂]
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, S₀, S₁]; tauto
  dsimp only [dyadicSubCountLvl]
  rw [hunion, Set.ncard_union_eq hdisj hS₀_fin hS₁_fin]

private lemma dyadicOffDiagPairsLvl_mono {a b u : ℝ} (hab : a < b) (Q : (ℝ → ℝ) → ℝ → Prop)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (hndz : ∀ t ∈ Set.Icc a b, f t = u → deriv f t ≠ 0)
    (hgrid : ∀ p k, k ≤ 2 ^ p → f (Real.dyadicGridPoint a b p k) ≠ u) :
    Monotone (fun p ↦ dyadicOffDiagPairsLvl a b u Q p f) := by
  have hZ_fin : {t ∈ Set.Icc a b | f t = u ∧ Q f t}.Finite :=
    (Real.finite_levelSet_of_no_tangential hf_cont hndz).1.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩
  refine monotone_nat_of_le_succ fun p ↦ ?_
  dsimp only [dyadicOffDiagPairsLvl]
  rw [show 2 ^ (p + 1) = 2 * 2 ^ p by ring, sum_range_two_mul_lvl]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_lt := Finset.mem_range.1 hj
  have h1 := dyadicSubCountLvl_split hab Q hZ_fin hgrid p hj_lt
  rw [← Finset.sum_add_distrib, sum_range_two_mul_lvl]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_lt := Finset.mem_range.1 hk
  have h2 := dyadicSubCountLvl_split hab Q hZ_fin hgrid p hk_lt
  by_cases hsep : dyadicSepLvl j k
  · have hs00 : dyadicSepLvl (2 * j) (2 * k) := by dsimp [dyadicSepLvl] at hsep ⊢; omega
    have hs01 : dyadicSepLvl (2 * j) (2 * k + 1) := by dsimp [dyadicSepLvl] at hsep ⊢; omega
    have hs10 : dyadicSepLvl (2 * j + 1) (2 * k) := by dsimp [dyadicSepLvl] at hsep ⊢; omega
    have hs11 : dyadicSepLvl (2 * j + 1) (2 * k + 1) := by dsimp [dyadicSepLvl] at hsep ⊢; omega
    simp only [hsep, hs00, hs01, hs10, hs11, ↓reduceIte, h1, h2]; linarith
  · simp only [hsep, ↓reduceIte]; exact Nat.zero_le _

private lemma sum_dyadicSubCountLvl_eq {a b u : ℝ} (hab : a < b) (Q : (ℝ → ℝ) → ℝ → Prop)
    {f : ℝ → ℝ} (hZ_fin : {t ∈ Set.Icc a b | f t = u ∧ Q f t}.Finite)
    (hgrid : ∀ p k, k ≤ 2 ^ p → f (Real.dyadicGridPoint a b p k) ≠ u) (p : ℕ) :
    ∑ j ∈ Finset.range (2 ^ p), dyadicSubCountLvl a b u Q p j f =
      Set.ncard {t ∈ Set.Icc a b | f t = u ∧ Q f t} := by
  induction p with
  | zero =>
    rw [pow_zero, Finset.sum_range_one, dyadicSubCountLvl, Real.dyadicGridPoint_zero,
      show (0 : ℕ) + 1 = 2 ^ 0 from rfl, Real.dyadicGridPoint_pow_two]
  | succ p ih =>
    rw [show 2 ^ (p + 1) = 2 * 2 ^ p by ring, sum_range_two_mul_lvl, ← ih]
    exact Finset.sum_congr rfl fun j hj ↦
      (dyadicSubCountLvl_split hab Q hZ_fin hgrid p (Finset.mem_range.1 hj)).symm

private lemma eventually_dyadicOffDiagPairsLvl_eq {a b u : ℝ} (hab : a < b)
    (Q : (ℝ → ℝ) → ℝ → Prop) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (hndz : ∀ t ∈ Set.Icc a b, f t = u → deriv f t ≠ 0)
    (hgrid : ∀ p k, k ≤ 2 ^ p → f (Real.dyadicGridPoint a b p k) ≠ u) :
    ∃ p₀, ∀ p ≥ p₀, dyadicOffDiagPairsLvl a b u Q p f =
      Set.ncard {t ∈ Set.Icc a b | f t = u ∧ Q f t} *
        (Set.ncard {t ∈ Set.Icc a b | f t = u ∧ Q f t} - 1) := by
  classical
  let Z : Set ℝ := {t ∈ Set.Icc a b | f t = u ∧ Q f t}
  have hZ_fin : Z.Finite :=
    (Real.finite_levelSet_of_no_tangential hf_cont hndz).1.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩
  let pairs := (hZ_fin.toFinset ×ˢ hZ_fin.toFinset).filter fun x : ℝ × ℝ ↦ x.1 ≠ x.2
  let T := pairs.image fun x : ℝ × ℝ ↦ |x.1 - x.2|
  by_cases hT : T.Nonempty
  · let δ_sep := T.min' hT
    have hsep_z : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → δ_sep ≤ |x - y| := fun x hx y hy hne ↦
      T.min'_le _ (Finset.mem_image.2 ⟨(x, y),
        Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨hZ_fin.mem_toFinset.2 hx, hZ_fin.mem_toFinset.2 hy⟩, hne⟩, rfl⟩)
    have hδ_pos : 0 < δ_sep := by
      have hmin : δ_sep ∈ T := T.min'_mem hT
      obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.1 hmin
      rw [← heq]; exact abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hxy).2)
    obtain ⟨p₀, hp₀⟩ := exists_pow_lt_of_lt_one
      (div_pos (div_pos hδ_pos (by norm_num : (0 : ℝ) < 3)) (sub_pos.2 hab))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨p₀, fun p hp ↦ ?_⟩
    let step := (b - a) / (2 ^ p : ℝ)
    have hstep_lt : step < δ_sep / 3 := by
      have hba : 0 < b - a := sub_pos.2 hab
      have hpow : (2 ^ p₀ : ℝ) ≤ (2 ^ p : ℝ) :=
        by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hp
      have hle := div_le_div_of_nonneg_left hba.le (by positivity : (0 : ℝ) < 2 ^ p₀) hpow
      have hm := (mul_lt_mul_of_pos_left hp₀ hba).trans_eq (mul_div_cancel₀ (δ_sep / 3) hba.ne')
      exact hle.trans_lt (by simpa [one_div_pow, div_eq_mul_inv] using hm)
    have hle_one : ∀ j < 2 ^ p, dyadicSubCountLvl a b u Q p j f ≤ 1 := fun j hj ↦ by
      by_contra hgt
      obtain ⟨⟨x, hx, y, hy, hxy⟩, _⟩ :=
        Set.one_lt_ncard_iff_nontrivial_and_finite.1 (Nat.lt_of_not_ge hgt)
      have hxZ : x ∈ Z := ⟨Set.Icc_subset_Icc (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).1
        (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).2 hx.1, hx.2⟩
      have hyZ : y ∈ Z := ⟨Set.Icc_subset_Icc (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).1
        (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).2 hy.1, hy.2⟩
      have hdist : |x - y| ≤ step := abs_le.2
        ⟨by linarith [hx.1.1, hy.1.2, Real.dyadicGridPoint_sub a b p j],
         by linarith [hx.1.2, hy.1.1, Real.dyadicGridPoint_sub a b p j]⟩
      linarith [hsep_z x hxZ y hyZ hxy]
    have hadj_zero : ∀ j < 2 ^ p, ∀ k < 2 ^ p, j ≠ k → ¬ dyadicSepLvl j k →
        dyadicSubCountLvl a b u Q p j f * dyadicSubCountLvl a b u Q p k f = 0 := by
      intro j hj k hk hne hnot
      by_contra hmul_ne
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (mul_ne_zero_iff.1 hmul_ne).1
      obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (mul_ne_zero_iff.1 hmul_ne).2
      have hxZ : x ∈ Z := ⟨Set.Icc_subset_Icc (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).1
        (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).2 hx.1, hx.2⟩
      have hyZ : y ∈ Z := ⟨Set.Icc_subset_Icc (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).1
        (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).2 hy.1, hy.2⟩
      have hxy_ne : x ≠ y := fun heq ↦ by
        subst heq
        rcases (by dsimp [dyadicSepLvl] at hnot; omega : k = j + 1 ∨ j = k + 1) with rfl | rfl
        · have hpt : Real.dyadicGridPoint a b p (j + 1) = x := by linarith [hx.1.2, hy.1.1]
          exact hgrid p (j + 1) (by omega) (by rw [hpt]; exact hx.2.1)
        · have hpt : Real.dyadicGridPoint a b p (k + 1) = x := by linarith [hy.1.2, hx.1.1]
          exact hgrid p (k + 1) (by omega) (by rw [hpt]; exact hx.2.1)
      have hdist : |x - y| ≤ 2 * step := by
        dsimp only [step]
        have hstep_pos : 0 < (b - a) / (2 ^ p : ℝ) := div_pos (sub_pos.2 hab) (by positivity)
        rcases (by dsimp [dyadicSepLvl] at hnot; omega : k = j + 1 ∨ j = k + 1) with rfl | rfl
        · exact abs_le.2
            ⟨by linarith [hx.1.1, hy.1.2, Real.dyadicGridPoint_sub a b p j,
                Real.dyadicGridPoint_sub a b p (j + 1)],
             by linarith [hx.1.2, hy.1.1, hstep_pos]⟩
        · exact abs_le.2
            ⟨by linarith [hx.1.1, hy.1.2, hstep_pos],
             by linarith [hx.1.2, hy.1.1, Real.dyadicGridPoint_sub a b p k,
                Real.dyadicGridPoint_sub a b p (k + 1)]⟩
      linarith [hsep_z x hxZ y hyZ hxy_ne]
    have hsq : Set.ncard Z * Set.ncard Z = Set.ncard Z + dyadicOffDiagPairsLvl a b u Q p f := by
      rw [← sum_dyadicSubCountLvl_eq hab Q hZ_fin hgrid p, Finset.sum_mul_sum,
        dyadicOffDiagPairsLvl]
      have hrow : ∀ j ∈ Finset.range (2 ^ p),
          ∑ k ∈ Finset.range (2 ^ p),
              dyadicSubCountLvl a b u Q p j f * dyadicSubCountLvl a b u Q p k f =
            dyadicSubCountLvl a b u Q p j f +
              ∑ k ∈ Finset.range (2 ^ p),
                if dyadicSepLvl j k then
                  dyadicSubCountLvl a b u Q p j f * dyadicSubCountLvl a b u Q p k f
                else 0 := fun j hj ↦ by
        have hj_lt := Finset.mem_range.1 hj
        have hdiag_j : dyadicSubCountLvl a b u Q p j f * dyadicSubCountLvl a b u Q p j f =
            dyadicSubCountLvl a b u Q p j f := by
          have := hle_one j hj_lt; interval_cases dyadicSubCountLvl a b u Q p j f <;> rfl
        rw [← Finset.add_sum_erase _ _ hj, hdiag_j]; congr 1
        rw [← Finset.add_sum_erase (Finset.range (2 ^ p)) _ hj]
        have hns_jj : ¬ dyadicSepLvl j j := by dsimp [dyadicSepLvl]; omega
        simp only [hns_jj, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_ne := (Finset.mem_erase.1 hk).1
        have hk_lt := Finset.mem_range.1 (Finset.mem_erase.1 hk).2
        by_cases hs : dyadicSepLvl j k
        · simp [hs]
        · simp [hs, hadj_zero j hj_lt k hk_lt hk_ne.symm hs]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
    have hmul_sub : Set.ncard Z * (Set.ncard Z - 1) + Set.ncard Z = Set.ncard Z * Set.ncard Z := by
      cases Set.ncard Z with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    dsimp only [Z] at hsq hmul_sub; linarith
  · refine ⟨0, fun p _ ↦ ?_⟩
    have hZ_le_one : Set.ncard Z ≤ 1 := by
      by_contra hgt
      obtain ⟨⟨x, hx, y, hy, hxy⟩, _⟩ :=
        Set.one_lt_ncard_iff_nontrivial_and_finite.1 (Nat.lt_of_not_ge hgt)
      exact hT ⟨|x - y|, Finset.mem_image.2 ⟨(x, y),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hZ_fin.mem_toFinset.2 hx,
          hZ_fin.mem_toFinset.2 hy⟩, hxy⟩, rfl⟩⟩
    have hrhs : Set.ncard Z * (Set.ncard Z - 1) = 0 := by
      interval_cases Set.ncard Z <;> rfl
    dsimp only [Z] at hrhs
    rw [hrhs, dyadicOffDiagPairsLvl]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    by_cases hs : dyadicSepLvl j k
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hs h]
      by_contra hmul_ne
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (mul_ne_zero_iff.1 hmul_ne).1
      obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (mul_ne_zero_iff.1 hmul_ne).2
      have hxZ : x ∈ Z := ⟨Set.Icc_subset_Icc (Real.dyadicGridPoint_mem_Icc hab.le p
        (by linarith [Finset.mem_range.1 hj])).1 (Real.dyadicGridPoint_mem_Icc hab.le p
        (by linarith [Finset.mem_range.1 hj])).2 hx.1, hx.2⟩
      have hyZ : y ∈ Z := ⟨Set.Icc_subset_Icc (Real.dyadicGridPoint_mem_Icc hab.le p
        (by linarith [Finset.mem_range.1 hk])).1 (Real.dyadicGridPoint_mem_Icc hab.le p
        (by linarith [Finset.mem_range.1 hk])).2 hy.1, hy.2⟩
      have hxy_ne : x ≠ y := by
        rcases hs with hjk | hkj
        · have hlt := Real.dyadicGridPoint_strictMono hab p (show j + 1 < k by omega)
          linarith [hx.1.2, hy.1.1]
        · have hlt := Real.dyadicGridPoint_strictMono hab p (show k + 1 < j by omega)
          linarith [hy.1.2, hx.1.1]
      exact hT ⟨|x - y|, Finset.mem_image.2 ⟨(x, y),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hZ_fin.mem_toFinset.2 hxZ,
          hZ_fin.mem_toFinset.2 hyZ⟩, hxy_ne⟩, rfl⟩⟩
    · simp [hs]

private def dyadicOffDiagIdxLvl (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 ^ p) ×ˢ Finset.range (2 ^ p)).filter fun x ↦ dyadicSepLvl x.1 x.2

private def dyadicRectIocLvl (a b : ℝ) (p : ℕ) (x : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Set.Ioc (Real.dyadicGridPoint a b p x.1) (Real.dyadicGridPoint a b p (x.1 + 1)) ×ˢ
    Set.Ioc (Real.dyadicGridPoint a b p x.2) (Real.dyadicGridPoint a b p (x.2 + 1))

private def dyadicOffDiagUnionLvl (a b : ℝ) (p : ℕ) : Set (ℝ × ℝ) :=
  ⋃ x ∈ dyadicOffDiagIdxLvl p, dyadicRectIocLvl a b p x

private lemma dyadicOffDiagUnionLvl_props {a b : ℝ} (hab : a < b) :
    (∀ p, MeasurableSet (dyadicOffDiagUnionLvl a b p)) ∧
      Monotone (dyadicOffDiagUnionLvl a b) ∧
      (⋃ p : ℕ, dyadicOffDiagUnionLvl a b p) = (Set.Ioc a b ×ˢ Set.Ioc a b) \ {x | x.1 = x.2} := by
  have hmeas : ∀ p, MeasurableSet (dyadicOffDiagUnionLvl a b p) := fun p ↦
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc
  have h1d_split : ∀ p k,
      Set.Ioc (Real.dyadicGridPoint a b p k) (Real.dyadicGridPoint a b p (k + 1)) =
        Set.Ioc (Real.dyadicGridPoint a b (p + 1) (2 * k))
            (Real.dyadicGridPoint a b (p + 1) (2 * k + 1)) ∪
          Set.Ioc (Real.dyadicGridPoint a b (p + 1) (2 * k + 1))
            (Real.dyadicGridPoint a b (p + 1) (2 * k + 1 + 1)) := fun p k ↦ by
    have h0 := Real.dyadicGridPoint_succ_two_mul a b p k
    have h2 : Real.dyadicGridPoint a b (p + 1) (2 * k + 1 + 1) =
        Real.dyadicGridPoint a b p (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      exact Real.dyadicGridPoint_succ_two_mul a b p (k + 1)
    rw [← h0, ← h2]
    exact (Set.Ioc_union_Ioc_eq_Ioc
      (Real.dyadicGridPoint_strictMono hab (p + 1) (by omega)).le
      (Real.dyadicGridPoint_strictMono hab (p + 1) (by omega)).le).symm
  have hmono : Monotone (dyadicOffDiagUnionLvl a b) := monotone_nat_of_le_succ fun p y hy ↦ by
    rcases Set.mem_iUnion₂.1 hy with ⟨⟨j, k⟩, hjk, hs, ht⟩
    have hj_lt : j < 2 ^ p :=
      Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjk).1).1
    have hk_lt : k < 2 ^ p :=
      Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjk).1).2
    have hsep : dyadicSepLvl j k := (Finset.mem_filter.1 hjk).2
    dsimp only [dyadicRectIocLvl] at hs ht
    rw [h1d_split p j] at hs; rw [h1d_split p k] at ht
    rcases hs with hs0 | hs1 <;> rcases ht with ht0 | ht1
    · exact Set.mem_iUnion₂.2 ⟨(2 * j, 2 * k), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (by rw [pow_succ]; omega),
         Finset.mem_range.2 (by rw [pow_succ]; omega)⟩,
        by dsimp [dyadicSepLvl] at hsep ⊢; omega⟩, hs0, ht0⟩
    · exact Set.mem_iUnion₂.2 ⟨(2 * j, 2 * k + 1), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (by rw [pow_succ]; omega),
         Finset.mem_range.2 (by rw [pow_succ]; omega)⟩,
        by dsimp [dyadicSepLvl] at hsep ⊢; omega⟩, hs0, ht1⟩
    · exact Set.mem_iUnion₂.2 ⟨(2 * j + 1, 2 * k), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (by rw [pow_succ]; omega),
         Finset.mem_range.2 (by rw [pow_succ]; omega)⟩,
        by dsimp [dyadicSepLvl] at hsep ⊢; omega⟩, hs1, ht0⟩
    · exact Set.mem_iUnion₂.2 ⟨(2 * j + 1, 2 * k + 1), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (by rw [pow_succ]; omega),
         Finset.mem_range.2 (by rw [pow_succ]; omega)⟩,
        by dsimp [dyadicSepLvl] at hsep ⊢; omega⟩, hs1, ht1⟩
  refine ⟨hmeas, hmono, Set.Subset.antisymm ?_ ?_⟩
  · refine Set.iUnion_subset fun p ↦ Set.iUnion₂_subset fun ⟨j, k⟩ hjk y ⟨hs, ht⟩ ↦ ?_
    have hj_lt : j < 2 ^ p :=
      Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjk).1).1
    have hk_lt : k < 2 ^ p :=
      Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjk).1).2
    have hsep : dyadicSepLvl j k := (Finset.mem_filter.1 hjk).2
    refine ⟨⟨⟨lt_of_le_of_lt (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).1 hs.1,
      hs.2.trans (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).2⟩,
      ⟨lt_of_le_of_lt (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).1 ht.1,
      ht.2.trans (Real.dyadicGridPoint_mem_Icc hab.le p (by omega)).2⟩⟩, fun hst ↦ ?_⟩
    change y.1 = y.2 at hst
    rcases hsep with hjk2 | hkj2
    · have hlt := (Real.dyadicGridPoint_strictMono hab p).monotone (show j + 1 ≤ k by omega)
      linarith [hs.2, ht.1]
    · have hlt := (Real.dyadicGridPoint_strictMono hab p).monotone (show k + 1 ≤ j by omega)
      linarith [ht.2, hs.1]
  · rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hne⟩
    change s ≠ t at hne
    have hdiff_pos : 0 < |s - t| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
    obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (div_pos hdiff_pos (sub_pos.2 hab))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hstep_lt : (b - a) / (2 ^ p : ℝ) < |s - t| / 2 := by
      have hba : 0 < b - a := sub_pos.2 hab
      simpa [one_div_pow, div_eq_mul_inv] using
        (mul_lt_mul_of_pos_left hp hba).trans_eq (mul_div_cancel₀ (|s - t| / 2) hba.ne')
    have h1d_cov : ∀ x ∈ Set.Ioc a b, ∃ j < 2 ^ p,
        x ∈ Set.Ioc (Real.dyadicGridPoint a b p j) (Real.dyadicGridPoint a b p (j + 1)) :=
      fun x hx ↦ by
        have hcov : ∀ n : ℕ, x ∈ Set.Ioc (Real.dyadicGridPoint a b p 0)
            (Real.dyadicGridPoint a b p n) →
            ∃ j < n, x ∈ Set.Ioc (Real.dyadicGridPoint a b p j)
              (Real.dyadicGridPoint a b p (j + 1)) := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [← Set.Ioc_union_Ioc_eq_Ioc
              ((Real.dyadicGridPoint_strictMono hab p).monotone (Nat.zero_le n))
              (Real.dyadicGridPoint_strictMono hab p (Nat.lt_succ_self n)).le]
            rintro (h1 | h2)
            · obtain ⟨j, hj, hju⟩ := ih h1; exact ⟨j, Nat.lt_succ_of_lt hj, hju⟩
            · exact ⟨n, Nat.lt_succ_self n, h2⟩
        exact hcov (2 ^ p) (by rwa [Real.dyadicGridPoint_zero, Real.dyadicGridPoint_pow_two])
    obtain ⟨j, hj, hs_j⟩ := h1d_cov s hs
    obtain ⟨k, hk, ht_k⟩ := h1d_cov t ht
    have hsep : dyadicSepLvl j k := by
      by_contra hnot
      have hjk_le : j ≤ k + 1 ∧ k ≤ j + 1 := by dsimp [dyadicSepLvl] at hnot; omega
      have hle1 : Real.dyadicGridPoint a b p j ≤ Real.dyadicGridPoint a b p (k + 1) :=
        (Real.dyadicGridPoint_strictMono hab p).monotone hjk_le.1
      have hle2 : Real.dyadicGridPoint a b p k ≤ Real.dyadicGridPoint a b p (j + 1) :=
        (Real.dyadicGridPoint_strictMono hab p).monotone hjk_le.2
      have hbound : |s - t| ≤ 2 * ((b - a) / (2 ^ p : ℝ)) := abs_le.2
        ⟨by linarith [hs_j.1, ht_k.2, hle2, Real.dyadicGridPoint_sub a b p j,
            Real.dyadicGridPoint_sub a b p k],
         by linarith [hs_j.2, ht_k.1, hle1, Real.dyadicGridPoint_sub a b p j,
            Real.dyadicGridPoint_sub a b p k]⟩
      linarith
    exact Set.mem_iUnion.2 ⟨p, Set.mem_iUnion₂.2 ⟨(j, k),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hj, Finset.mem_range.2 hk⟩,
        hsep⟩, hs_j, ht_k⟩⟩

private lemma lintegral_ncard_mul_sub_one_Icc_lvl {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (Q : (ℝ → ℝ) → ℝ → Prop) (dens : ℝ → ℝ → ℝ)
    (hdens_diag : ∀ s, dens s s = 0)
    (hdens_aemeas : AEStronglyMeasurable (Function.uncurry dens)
      (volume.restrict (Set.Icc a b ×ˢ Set.Icc a b)))
    (hcount_meas : ∀ lo hi, a ≤ lo → lo ≤ hi → hi ≤ b →
      AEMeasurable (fun ω ↦ Set.ncard {t ∈ Set.Icc lo hi | Y t ω = u ∧ Q (Y · ω) t}) P)
    (hstepA : ∀ {a₁ b₁ a₂ b₂ : ℝ},
      a ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ b → a ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ b →
      Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) →
      ∫⁻ ω, ((Set.ncard {t ∈ Set.Icc a₁ b₁ | Y t ω = u ∧ Q (Y · ω) t} *
          Set.ncard {t ∈ Set.Icc a₂ b₂ | Y t ω = u ∧ Q (Y · ω) t} : ℕ) : ℝ≥0∞) ∂P =
        ∫⁻ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, ENNReal.ofReal (dens x.1 x.2)) :
    ∫⁻ ω, ((Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ Q (Y · ω) t} *
        (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ Q (Y · ω) t} - 1) : ℕ) : ℝ≥0∞) ∂P =
      ∫⁻ x in Set.Icc a b ×ˢ Set.Icc a b, ENNReal.ofReal (dens x.1 x.2) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hgauss : ∀ t ∈ Set.Icc a b, HasGaussianLaw (Y t) P := fun t _ ↦ hY.hasGaussianLaw_eval t
  have hvar := exists_var_lower_bound_lvl2 hab hY hmean hr hU hab_U hcov_reg hdet
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hae := ae_no_tangential_and_ne_level_countable_Icc le_rfl u hU hab_U hpath hgauss hvar
      (Set.countable_singleton a) (by simp)
    have hlhs : ∫⁻ ω, ((Set.ncard {t ∈ Set.Icc a a | Y t ω = u ∧ Q (Y · ω) t} *
        (Set.ncard {t ∈ Set.Icc a a | Y t ω = u ∧ Q (Y · ω) t} - 1) : ℕ) : ℝ≥0∞) ∂P = 0 := by
      rw [lintegral_congr_ae (hae.mono fun ω hω ↦ ?_), lintegral_zero]
      have hemp : {t ∈ Set.Icc a a | Y t ω = u ∧ Q (Y · ω) t} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ hω.2 t (by simpa using ht.1) ht.2.1
      rw [hemp, Set.ncard_empty, zero_mul, Nat.cast_zero]
    have hvol0 : volume (Set.Icc a a ×ˢ Set.Icc a a : Set (ℝ × ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Set.Icc_self, Real.volume_singleton, zero_mul]
    rw [hlhs, Measure.restrict_eq_zero.2 hvol0, lintegral_zero_measure]
  let D : Set ℝ := ⋃ p : ℕ, (fun k ↦ Real.dyadicGridPoint a b p k) '' {k | k ≤ 2 ^ p}
  have hD_cnt : D.Countable :=
    Set.countable_iUnion fun p ↦ ((Set.finite_le_nat (2 ^ p)).countable).image _
  have hD_sub : D ⊆ Set.Icc a b := Set.iUnion_subset fun p ↦ by
    rintro _ ⟨k, hk, rfl⟩; exact Real.dyadicGridPoint_mem_Icc hab p hk
  have hae := ae_no_tangential_and_ne_level_countable_Icc hab u hU hab_U hpath hgauss hvar
    hD_cnt hD_sub
  let A_seq : ℕ → Ω → ℝ≥0∞ := fun p ω ↦ (dyadicOffDiagPairsLvl a b u Q p (Y · ω) : ℝ≥0∞)
  have hsub_meas : ∀ p, ∀ j < 2 ^ p,
      AEMeasurable (fun ω ↦ dyadicSubCountLvl a b u Q p j (Y · ω)) P := fun p j hj ↦
    hcount_meas _ _ (Real.dyadicGridPoint_mem_Icc hab p (by omega)).1
      (Real.dyadicGridPoint_strictMono hab_lt p (Nat.lt_succ_self j)).le
      (Real.dyadicGridPoint_mem_Icc hab p (by omega)).2
  have hA_meas : ∀ p, AEMeasurable (A_seq p) P := fun p ↦ by
    refine (by fun_prop : Measurable fun n : ℕ ↦ (n : ℝ≥0∞)).comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun j hj ↦ Finset.aemeasurable_fun_sum _ fun k hk ↦ ?_)
    by_cases hs : dyadicSepLvl j k
    · simp only [hs, ↓reduceIte]
      exact (hsub_meas p j (Finset.mem_range.1 hj)).mul (hsub_meas p k (Finset.mem_range.1 hk))
    · simp only [hs, ↓reduceIte]; exact aemeasurable_const
  have hA_mono : ∀ᵐ ω ∂P, Monotone fun p ↦ A_seq p ω := hae.mono fun ω ⟨hndz, hgrid⟩ ↦
    fun p q hpq ↦ Nat.cast_le.2 (dyadicOffDiagPairsLvl_mono hab_lt Q
      ((hpath ω).continuousOn.mono hab_U) hndz
      (fun m k hk ↦ hgrid _ (Set.mem_iUnion.2 ⟨m, k, hk, rfl⟩)) hpq)
  have hA_tend : ∀ᵐ ω ∂P, Tendsto (fun p ↦ A_seq p ω) atTop
      (𝓝 ((Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ Q (Y · ω) t} *
        (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ Q (Y · ω) t} - 1) : ℕ) : ℝ≥0∞)) :=
    hae.mono fun ω ⟨hndz, hgrid⟩ ↦ by
      obtain ⟨p₀, hp₀⟩ := eventually_dyadicOffDiagPairsLvl_eq hab_lt Q
        ((hpath ω).continuousOn.mono hab_U) hndz
        (fun m k hk ↦ hgrid _ (Set.mem_iUnion.2 ⟨m, k, hk, rfl⟩))
      exact tendsto_const_nhds.congr'
        (eventually_atTop.2 ⟨p₀, fun p hp ↦ by simp [A_seq, hp₀ p hp]⟩)
  have hmct_lhs := lintegral_tendsto_of_tendsto_of_monotone hA_meas hA_mono hA_tend
  let g_enn : ℝ × ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (dens x.1 x.2)
  obtain ⟨hU_meas, hU_mono, hU_eq⟩ := dyadicOffDiagUnionLvl_props hab_lt
  let K_box : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
  have hK_meas : MeasurableSet K_box := measurableSet_Icc.prod measurableSet_Icc
  have hg_aemeas : AEMeasurable g_enn (volume.restrict K_box) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hdens_aemeas.aemeasurable
  have hind_meas : ∀ p, AEMeasurable ((dyadicOffDiagUnionLvl a b p).indicator g_enn) volume :=
    fun p ↦ by
    have hsub_K : dyadicOffDiagUnionLvl a b p ⊆ K_box := by
      refine (Set.subset_iUnion (dyadicOffDiagUnionLvl a b) p).trans ?_
      rw [hU_eq]
      exact Set.sdiff_subset.trans (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have h_eq : (dyadicOffDiagUnionLvl a b p).indicator g_enn =
        K_box.indicator ((dyadicOffDiagUnionLvl a b p).indicator g_enn) := by
      ext x
      by_cases hx : x ∈ dyadicOffDiagUnionLvl a b p
      · rw [Set.indicator_of_mem (hsub_K hx)]
      · by_cases hK : x ∈ K_box
        · rw [Set.indicator_of_mem hK]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hK]
    rw [h_eq]
    exact (aemeasurable_indicator_iff hK_meas).2 (hg_aemeas.indicator (hU_meas p))
  have hind_mono : ∀ᵐ x ∂volume,
      Monotone fun p ↦ (dyadicOffDiagUnionLvl a b p).indicator g_enn x :=
    Eventually.of_forall fun x _ _ hpq ↦
      Set.indicator_le_indicator_of_subset (hU_mono hpq) zero_le x
  have hind_tend : ∀ᵐ x ∂volume, Tendsto
      (fun p ↦ (dyadicOffDiagUnionLvl a b p).indicator g_enn x)
      atTop (𝓝 ((⋃ p, dyadicOffDiagUnionLvl a b p).indicator g_enn x)) :=
    Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ ⋃ p, dyadicOffDiagUnionLvl a b p
      · rcases Set.mem_iUnion.1 hx with ⟨p₀, hp₀⟩
        rw [Set.indicator_of_mem hx]
        exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨p₀, fun p hp ↦
          (Set.indicator_of_mem (hU_mono hp hp₀) g_enn).symm⟩)
      · rw [Set.indicator_of_notMem hx]
        exact tendsto_const_nhds.congr fun p ↦
          (Set.indicator_of_notMem (fun hp ↦ hx (Set.mem_iUnion.2 ⟨p, hp⟩)) g_enn).symm
  have hmct_rhs := lintegral_tendsto_of_tendsto_of_monotone hind_meas hind_mono hind_tend
  simp_rw [lintegral_indicator (hU_meas _)] at hmct_rhs
  rw [lintegral_indicator (MeasurableSet.iUnion hU_meas)] at hmct_rhs
  have hunion_eq : ∫⁻ x in ⋃ p, dyadicOffDiagUnionLvl a b p, g_enn x =
      ∫⁻ x in K_box, g_enn x := by
    rw [hU_eq]
    let Ioc_box : Set (ℝ × ℝ) := Set.Ioc a b ×ˢ Set.Ioc a b
    have hIoc_meas : MeasurableSet Ioc_box := measurableSet_Ioc.prod measurableSet_Ioc
    have hdiag_meas : MeasurableSet ({x : ℝ × ℝ | x.1 = x.2}) :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    rw [← lintegral_indicator (hIoc_meas.diff hdiag_meas)]
    have hpt : (Ioc_box \ {x : ℝ × ℝ | x.1 = x.2}).indicator g_enn =
        Ioc_box.indicator g_enn := by
      ext ⟨s, t⟩
      by_cases hst : s = t
      · subst hst
        have hnot : (s, s) ∉ Ioc_box \ {x : ℝ × ℝ | x.1 = x.2} := fun h ↦ h.2 rfl
        rw [Set.indicator_of_notMem hnot]
        by_cases hm : (s, s) ∈ Ioc_box
        · rw [Set.indicator_of_mem hm]; simp [g_enn, hdens_diag]
        · rw [Set.indicator_of_notMem hm]
      · by_cases hm : (s, t) ∈ Ioc_box
        · have hmem : (s, t) ∈ Ioc_box \ {x : ℝ × ℝ | x.1 = x.2} := ⟨hm, hst⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hm]
        · have hnot : (s, t) ∉ Ioc_box \ {x : ℝ × ℝ | x.1 = x.2} := fun h ↦ hm h.1
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hm]
    have hrest_box : (volume : Measure (ℝ × ℝ)).restrict Ioc_box = volume.restrict K_box := by
      dsimp only [Ioc_box, K_box]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
        restrict_Ioc_eq_restrict_Icc]
    rw [hpt, lintegral_indicator hIoc_meas, hrest_box]
  rw [hunion_eq] at hmct_rhs
  have hlevel_eq : ∀ p, ∫⁻ ω, A_seq p ω ∂P =
      ∫⁻ x in dyadicOffDiagUnionLvl a b p, g_enn x := fun p ↦ by
    have hdisj_rect : Set.PairwiseDisjoint (↑(dyadicOffDiagIdxLvl p) : Set (ℕ × ℕ))
        (dyadicRectIocLvl a b p) := by
      rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ hne
      change Disjoint (dyadicRectIocLvl a b p (j₁, k₁)) (dyadicRectIocLvl a b p (j₂, k₂))
      rw [dyadicRectIocLvl, dyadicRectIocLvl, Set.disjoint_prod]
      by_cases hj : j₁ = j₂
      · subst hj; right; rw [Set.disjoint_iff]; rintro t ⟨ht1, ht2⟩
        rcases lt_or_gt_of_ne (fun hk ↦ hne (Prod.ext rfl hk)) with hlt | hgt
        · linarith [ht1.2, ht2.1, (Real.dyadicGridPoint_strictMono hab_lt p).monotone hlt]
        · linarith [ht2.2, ht1.1, (Real.dyadicGridPoint_strictMono hab_lt p).monotone hgt]
      · left; rw [Set.disjoint_iff]; rintro s ⟨hs1, hs2⟩
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · linarith [hs1.2, hs2.1, (Real.dyadicGridPoint_strictMono hab_lt p).monotone hlt]
        · linarith [hs2.2, hs1.1, (Real.dyadicGridPoint_strictMono hab_lt p).monotone hgt]
    rw [dyadicOffDiagUnionLvl, lintegral_biUnion_finset hdisj_rect
      (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc)]
    have hsum_A : ∫⁻ ω, A_seq p ω ∂P =
        ∑ x ∈ dyadicOffDiagIdxLvl p,
          ∫⁻ ω, ((dyadicSubCountLvl a b u Q p x.1 (Y · ω) *
            dyadicSubCountLvl a b u Q p x.2 (Y · ω) : ℕ) : ℝ≥0∞) ∂P := by
      have hpt : ∀ ω, A_seq p ω = ∑ x ∈ dyadicOffDiagIdxLvl p,
          ((dyadicSubCountLvl a b u Q p x.1 (Y · ω) *
            dyadicSubCountLvl a b u Q p x.2 (Y · ω) : ℕ) : ℝ≥0∞) := fun ω ↦ by
        simp only [A_seq, dyadicOffDiagPairsLvl, dyadicOffDiagIdxLvl, Finset.sum_filter,
          Finset.sum_product, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp
      simp_rw [hpt]
      exact lintegral_finsetSum' _ fun x hx ↦
        (by fun_prop : Measurable fun n : ℕ ↦ (n : ℝ≥0∞)).comp_aemeasurable
          ((hsub_meas p x.1
            (Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1)).mul
           (hsub_meas p x.2
            (Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).2)))
    rw [hsum_A]
    refine Finset.sum_congr rfl fun ⟨j, k⟩ hjk ↦ ?_
    have hj_lt : j < 2 ^ p :=
      Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjk).1).1
    have hk_lt : k < 2 ^ p :=
      Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjk).1).2
    have hsep : dyadicSepLvl j k := (Finset.mem_filter.1 hjk).2
    have hdisj_Icc : Disjoint
        (Set.Icc (Real.dyadicGridPoint a b p j) (Real.dyadicGridPoint a b p (j + 1)))
        (Set.Icc (Real.dyadicGridPoint a b p k) (Real.dyadicGridPoint a b p (k + 1))) := by
      rw [Set.disjoint_iff]; rintro x ⟨hx1, hx2⟩
      rcases hsep with hjk2 | hkj2
      · have hlt := Real.dyadicGridPoint_strictMono hab_lt p (show j + 1 < k by omega)
        linarith [hx1.2, hx2.1]
      · have hlt := Real.dyadicGridPoint_strictMono hab_lt p (show k + 1 < j by omega)
        linarith [hx2.2, hx1.1]
    have hrest_eq : (volume : Measure (ℝ × ℝ)).restrict (dyadicRectIocLvl a b p (j, k)) =
        volume.restrict
          (Set.Icc (Real.dyadicGridPoint a b p j) (Real.dyadicGridPoint a b p (j + 1)) ×ˢ
            Set.Icc (Real.dyadicGridPoint a b p k) (Real.dyadicGridPoint a b p (k + 1))) := by
      rw [dyadicRectIocLvl, Measure.volume_eq_prod, ← Measure.prod_restrict,
        ← Measure.prod_restrict, restrict_Ioc_eq_restrict_Icc, restrict_Ioc_eq_restrict_Icc]
    rw [hrest_eq]
    exact hstepA (Real.dyadicGridPoint_mem_Icc hab p (by omega)).1
      (Real.dyadicGridPoint_strictMono hab_lt p (Nat.lt_succ_self j)).le
      (Real.dyadicGridPoint_mem_Icc hab p (by omega)).2
      (Real.dyadicGridPoint_mem_Icc hab p (by omega)).1
      (Real.dyadicGridPoint_strictMono hab_lt p (Nat.lt_succ_self k)).le
      (Real.dyadicGridPoint_mem_Icc hab p (by omega)).2 hdisj_Icc
  exact tendsto_nhds_unique hmct_lhs (hmct_rhs.congr fun p ↦ (hlevel_eq p).symm)

/-- **Step B (Unconditional factorial second-moment 1D Kac–Rice Tonelli identity for strict
upcrossings at level `u` under `C¹` paths)**: without assuming prior integrability of
`upcrossingDensity2 r u`, `∫⁻ ω, N_up(ω) (N_up(ω) - 1) ∂P` equals the Lebesgue integral of
`upcrossingDensity2 r u` over `[a, b] ×ˢ [a, b]`. -/
theorem lintegral_ncard_upcrossing_mul_sub_one_Icc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    ∫⁻ ω, ((Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} *
        (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} - 1) : ℕ) : ℝ≥0∞) ∂P =
      ∫⁻ x in Set.Icc a b ×ˢ Set.Icc a b, ENNReal.ofReal (upcrossingDensity2 r u x.1 x.2) := by
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  have hvar := exists_var_lower_bound_lvl2 hab hY hmean hr hU hab_U hcov_reg hdet
  exact lintegral_ncard_mul_sub_one_Icc_lvl hab u hY hmean hr hU hab_U hpath hcov_reg hdet
    (fun f t ↦ 0 < deriv f t) (upcrossingDensity2 r u) (upcrossingDensity2_diag r u)
    (aestronglyMeasurable_upcrossingDensity2_Icc hU hab_U hr_symm hcov_reg hpos)
    (fun lo hi hlo hlohi hhi ↦ aemeasurable_ncard_upcrossing_Icc hlohi u hU
      ((Set.Icc_subset_Icc hlo hhi).trans hab_U) hpath (fun t _ ↦ hY.hasGaussianLaw_eval t)
      ⟨hvar.choose, hvar.choose_spec.1, fun t ht ↦
        hvar.choose_spec.2 t (Set.Icc_subset_Icc hlo hhi ht)⟩)
    (fun ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj ↦
      lintegral_ncard_upcrossing_mul_Icc_disjoint_eq ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj u
        hY hmean hr hU hab_U hpath hcov_reg hdet hpos)

/-- **Step B (Unconditional factorial second-moment 1D Kac–Rice Tonelli identity for total
level-`u` crossings under `C¹` paths)**: without assuming prior integrability of
`levelCrossingDensity2 r u`, `∫⁻ ω, N_u(ω) (N_u(ω) - 1) ∂P` equals the Lebesgue integral of
`levelCrossingDensity2 r u` over `[a, b] ×ˢ [a, b]`. -/
theorem lintegral_ncard_levelSet_mul_sub_one_Icc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    ∫⁻ ω, ((Set.ncard {t ∈ Set.Icc a b | Y t ω = u} *
        (Set.ncard {t ∈ Set.Icc a b | Y t ω = u} - 1) : ℕ) : ℝ≥0∞) ∂P =
      ∫⁻ x in Set.Icc a b ×ˢ Set.Icc a b, ENNReal.ofReal (levelCrossingDensity2 r u x.1 x.2) := by
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  have hvar := exists_var_lower_bound_lvl2 hab hY hmean hr hU hab_U hcov_reg hdet
  have heq := lintegral_ncard_mul_sub_one_Icc_lvl hab u hY hmean hr hU hab_U hpath hcov_reg hdet
    (fun _ _ ↦ True) (levelCrossingDensity2 r u) (levelCrossingDensity2_diag r u)
    (aestronglyMeasurable_levelCrossingDensity2_Icc hU hab_U hr_symm hcov_reg hpos)
    (fun lo hi hlo hlohi hhi ↦ by
      simpa only [and_true] using aemeasurable_ncard_levelSet_Icc hlohi u hU
        ((Set.Icc_subset_Icc hlo hhi).trans hab_U) hpath (fun t _ ↦ hY.hasGaussianLaw_eval t)
        ⟨hvar.choose, hvar.choose_spec.1, fun t ht ↦
          hvar.choose_spec.2 t (Set.Icc_subset_Icc hlo hhi ht)⟩)
    (fun ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj ↦ by
      simpa only [and_true] using lintegral_ncard_levelSet_mul_Icc_disjoint_eq
        ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj u hY hmean hr hU hab_U hpath hcov_reg hdet hpos)
  simpa only [and_true] using heq

end GlobalSecondMoment

/-! ### Bochner Second-Moment and Variance 1D Kac–Rice Formulas at Level `u` -/

section VarianceAndMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℝ → Ω → ℝ}
  {r : ℝ → ℝ → ℝ} {U : Set ℝ}

private lemma nat_cast_sq_eq_mul_sub_one_add_lvl (n : ℕ) :
    (n : ℝ) ^ 2 = ((n * (n - 1) : ℕ) : ℝ) + (n : ℝ) := by
  cases n with
  | zero => simp
  | succ m => push_cast; ring

private lemma memLp_two_ncard_lvl {N : Ω → ℕ} {dens : ℝ → ℝ → ℝ} {a b : ℝ}
    (hN_meas : AEMeasurable N P) (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P)
    (hdens_nn : ∀ s t, 0 ≤ dens s t)
    (hint₂ : IntegrableOn (Function.uncurry dens) (Set.Icc a b ×ˢ Set.Icc a b) volume)
    (hlint : ∫⁻ ω, ((N ω * (N ω - 1) : ℕ) : ℝ≥0∞) ∂P =
      ∫⁻ x in Set.Icc a b ×ˢ Set.Icc a b, ENNReal.ofReal (dens x.1 x.2)) :
    MemLp (fun ω ↦ (N ω : ℝ)) 2 P := by
  have hN_aesm : AEStronglyMeasurable (fun ω ↦ (N ω : ℝ)) P :=
    ((by fun_prop : Measurable fun n : ℕ ↦ (n : ℝ)).comp_aemeasurable hN_meas).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hN_aesm]
  have hZ2_int : Integrable (fun ω ↦ ((N ω * (N ω - 1) : ℕ) : ℝ)) P := by
    refine ⟨((by fun_prop : Measurable fun n : ℕ ↦ ((n * (n - 1) : ℕ) : ℝ)).comp_aemeasurable
      hN_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [show ∀ n : ℕ, ‖(n : ℝ)‖ₑ = (n : ℝ≥0∞) from fun _ ↦ by simp]
    rw [hlint]
    have hfin := hint₂.2
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    exact (lintegral_congr fun x : ℝ × ℝ ↦
      (Real.eNorm_eq_ofReal (hdens_nn x.1 x.2)).symm).trans_lt hfin
  exact (hZ2_int.add hN_int).congr (Eventually.of_forall fun ω ↦
    (nat_cast_sq_eq_mul_sub_one_add_lvl _).symm)

private lemma integral_ncard_sq_sub_lvl {N : Ω → ℕ} {dens : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmem2 : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P)
    (hdens_nn : ∀ s t, 0 ≤ dens s t)
    (hint₂ : IntegrableOn (Function.uncurry dens) (Set.Icc a b ×ˢ Set.Icc a b) volume)
    (hlint : ∫⁻ ω, ((N ω * (N ω - 1) : ℕ) : ℝ≥0∞) ∂P =
      ∫⁻ x in Set.Icc a b ×ˢ Set.Icc a b, ENNReal.ofReal (dens x.1 x.2)) :
    ∫ ω, ((N ω : ℝ) ^ 2 - (N ω : ℝ)) ∂P =
      ∫ s in a..b, ∫ t in a..b, dens s t := by
  let Z₂ : Ω → ℝ := fun ω ↦ ((N ω * (N ω - 1) : ℕ) : ℝ)
  have hpt : ∀ ω, (N ω : ℝ) ^ 2 - (N ω : ℝ) = Z₂ ω := fun ω ↦ by
    linarith [nat_cast_sq_eq_mul_sub_one_add_lvl (N ω)]
  simp_rw [hpt]
  have hZ2_int : Integrable Z₂ P :=
    (((memLp_two_iff_integrable_sq hmem2.aestronglyMeasurable).1 hmem2).sub hN_int).congr
      (Eventually.of_forall hpt)
  have hofReal : ENNReal.ofReal (∫ ω, Z₂ ω ∂P) = ENNReal.ofReal
      (∫ x in Set.Icc a b ×ˢ Set.Icc a b, Function.uncurry dens x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hZ2_int
        (Eventually.of_forall fun ω ↦ by dsimp only [Z₂]; exact Nat.cast_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint₂
        (Eventually.of_forall fun x : ℝ × ℝ ↦ hdens_nn x.1 x.2)]
    dsimp only [Function.uncurry]; rw [← hlint]
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_natCast _
  have hbox_eq : ∫ ω, Z₂ ω ∂P =
      ∫ x in Set.Icc a b ×ˢ Set.Icc a b, Function.uncurry dens x := by
    have hc := congrArg ENNReal.toReal hofReal
    have hnn1 : 0 ≤ ∫ ω, Z₂ ω ∂P :=
      integral_nonneg fun ω ↦ by dsimp only [Z₂]; exact Nat.cast_nonneg _
    have hnn2 : 0 ≤ ∫ x in Set.Icc a b ×ˢ Set.Icc a b, Function.uncurry dens x :=
      integral_nonneg fun x : ℝ × ℝ ↦ hdens_nn x.1 x.2
    rwa [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] at hc
  rw [hbox_eq]
  have hmeas_prod : (volume : Measure (ℝ × ℝ)).restrict (Set.Icc a b ×ˢ Set.Icc a b) =
      (volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint_prod : Integrable (Function.uncurry dens)
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) := by
    rwa [IntegrableOn, hmeas_prod] at hint₂
  rw [hmeas_prod, integral_prod _ hint_prod]
  simp_rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc, Function.uncurry]

private lemma variance_ncard_lvl {N : Ω → ℕ} {dens₁ : ℝ → ℝ} {dens₂ : ℝ → ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hP : IsProbabilityMeasure P)
    (hmem2 : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P)
    (hE1 : ∫ ω, (N ω : ℝ) ∂P = ∫ s in a..b, dens₁ s)
    (hE2 : ∫ ω, ((N ω : ℝ) ^ 2 - (N ω : ℝ)) ∂P = ∫ s in a..b, ∫ t in a..b, dens₂ s t)
    (hint₁ : ContinuousOn dens₁ (Set.Icc a b))
    (hint₂ : IntegrableOn (Function.uncurry dens₂) (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    Var[fun ω ↦ (N ω : ℝ); P] =
      (∫ s in a..b, ∫ t in a..b, (dens₂ s t - dens₁ s * dens₁ t)) + ∫ s in a..b, dens₁ s := by
  let Z : Ω → ℝ := fun ω ↦ (N ω : ℝ)
  have hZsq_int : Integrable (fun ω ↦ Z ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hmem2.aestronglyMeasurable).1 hmem2
  have hsub_int : Integrable (fun ω ↦ Z ω ^ 2 - Z ω) P := hZsq_int.sub hN_int
  have hsq_split : ∫ ω, Z ω ^ 2 ∂P = ∫ ω, (Z ω ^ 2 - Z ω) ∂P + ∫ ω, Z ω ∂P := by
    rw [← integral_add hsub_int hN_int]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
  rw [variance_eq_sub hmem2]
  change ∫ ω, Z ω ^ 2 ∂P - (∫ ω, Z ω ∂P) ^ 2 = _
  rw [hsq_split, hE2, hE1]
  let μ_ab : Measure ℝ := volume.restrict (Set.Icc a b)
  have hmeas_prod : (volume : Measure (ℝ × ℝ)).restrict (Set.Icc a b ×ˢ Set.Icc a b) =
      μ_ab.prod μ_ab := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint_k2 : Integrable (Function.uncurry dens₂) (μ_ab.prod μ_ab) := by
    rwa [IntegrableOn, hmeas_prod] at hint₂
  have hint_k1 : Integrable dens₁ μ_ab := hint₁.integrableOn_compact isCompact_Icc
  have hint_prod_k1 : Integrable (fun p : ℝ × ℝ ↦ dens₁ p.1 * dens₁ p.2) (μ_ab.prod μ_ab) := by
    simpa using hint_k1.smul_prod hint_k1
  simp_rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc]
  change (∫ s, ∫ t, dens₂ s t ∂μ_ab ∂μ_ab) + (∫ s, dens₁ s ∂μ_ab) - (∫ s, dens₁ s ∂μ_ab) ^ 2 =
    (∫ s, ∫ t, (dens₂ s t - dens₁ s * dens₁ t) ∂μ_ab ∂μ_ab) + ∫ s, dens₁ s ∂μ_ab
  have hprod_sq : (∫ s, dens₁ s ∂μ_ab) ^ 2 = ∫ s, ∫ t, dens₁ s * dens₁ t ∂μ_ab ∂μ_ab := by
    rw [sq, ← integral_prod_mul (μ := μ_ab) (ν := μ_ab), integral_prod _ hint_prod_k1]
  have hsub_iter := integral_integral_sub (μ := μ_ab) (ν := μ_ab)
    (f := Function.uncurry dens₂) (g := fun p : ℝ × ℝ ↦ dens₁ p.1 * dens₁ p.2)
    hint_k2 hint_prod_k1
  dsimp only [Function.uncurry] at hsub_iter
  linarith [hprod_sq, hsub_iter]

private lemma prod_eq_iterated_variance_lvl {dens₁ : ℝ → ℝ} {dens₂ : ℝ → ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hint₁ : ContinuousOn dens₁ (Set.Icc a b))
    (hint₂ : IntegrableOn (Function.uncurry dens₂) (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    (∫ x in Set.Icc a b ×ˢ Set.Icc a b, (dens₂ x.1 x.2 - dens₁ x.1 * dens₁ x.2)) =
      ∫ s in a..b, ∫ t in a..b, (dens₂ s t - dens₁ s * dens₁ t) := by
  let μ_ab : Measure ℝ := volume.restrict (Set.Icc a b)
  have hmeas_prod : (volume : Measure (ℝ × ℝ)).restrict (Set.Icc a b ×ˢ Set.Icc a b) =
      μ_ab.prod μ_ab := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint_k2 : Integrable (Function.uncurry dens₂) (μ_ab.prod μ_ab) := by
    rwa [IntegrableOn, hmeas_prod] at hint₂
  have hint_k1 : Integrable dens₁ μ_ab := hint₁.integrableOn_compact isCompact_Icc
  have hint_prod_k1 : Integrable (fun p : ℝ × ℝ ↦ dens₁ p.1 * dens₁ p.2) (μ_ab.prod μ_ab) := by
    simpa using hint_k1.smul_prod hint_k1
  have hdiff_int : Integrable (fun p : ℝ × ℝ ↦ dens₂ p.1 p.2 - dens₁ p.1 * dens₁ p.2)
      (μ_ab.prod μ_ab) := hint_k2.sub hint_prod_k1
  rw [hmeas_prod, integral_prod _ hdiff_int]
  simp_rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc]; rfl

private lemma symm_and_pos_diag_of_det_pos_lvl {a b : ℝ}
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P)
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    (∀ s t, r s t = r t s) ∧ (∀ s ∈ Set.Icc a b, 0 < r s s) := by
  refine ⟨fun s t ↦ by simp_rw [hr, mul_comm], fun s hs ↦ ?_⟩
  have hnn : 0 ≤ r s s := by rw [hr s s]; exact integral_nonneg fun _ ↦ mul_self_nonneg _
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hd := hdet s hs
  rw [det_kacCovPair, ← h0, zero_mul, zero_sub] at hd; linarith [sq_nonneg (r10 r s s)]

private lemma ae_ne_level_left_lvl {a b : ℝ} (hab : a ≤ b) (u : ℝ) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P)
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det) :
    ∀ᵐ ω ∂P, Y a ω ≠ u := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have ha_var : 0 < Var[Y a; P] := by
    rw [variance_eq_sub (hY.hasGaussianLaw_eval a).memLp_two, hmean a, zero_pow two_ne_zero,
      sub_zero]
    have hsq_eq : (∫ ω, (Y a ^ 2) ω ∂P) = r a a := by
      rw [hr a a]; exact integral_congr_ae (Eventually.of_forall fun ω ↦ sq (Y a ω))
    rw [hsq_eq]
    have hnn : 0 ≤ r a a := by rw [← hsq_eq]; exact integral_nonneg fun ω ↦ sq_nonneg (Y a ω)
    have hne : r a a ≠ 0 := fun h0 ↦ by
      have hd := hdet a ⟨le_rfl, hab⟩
      rw [det_kacCovPair, h0, zero_mul, zero_sub] at hd; linarith [sq_nonneg (r10 r a a)]
    exact lt_of_le_of_ne hnn hne.symm
  have h := ae_ne_level_countable (Y := Y) (D := {a}) u (Set.countable_singleton a)
    (fun t ht ↦ by rw [Set.mem_singleton_iff.1 ht]; exact hY.hasGaussianLaw_eval a)
    (fun t ht ↦ by rw [Set.mem_singleton_iff.1 ht]; exact ha_var)
  exact h.mono fun ω hω ↦ hω a rfl

/-- **`L²` integrability of the level-`u` strict upcrossing count under `C¹` paths**. -/
theorem memLp_two_ncard_upcrossing_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (upcrossingDensity2 r u))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    MemLp (fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ)) 2 P := by
  have hvar := exists_var_lower_bound_lvl2 hab hY hmean hr hU hab_U hcov_reg hdet
  exact memLp_two_ncard_lvl
    (aemeasurable_ncard_upcrossing_Icc hab u hU hab_U hpath (fun t _ ↦ hY.hasGaussianLaw_eval t)
      hvar)
    (integrable_ncard_upcrossing_Icc hab u hY hmean hr hU hab_U hpath hcov_reg hdet)
    (upcrossingDensity2_nonneg r u) hint₂
    (lintegral_ncard_upcrossing_mul_sub_one_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet
      hpos)

/-- **Factorial second-moment 1D Kac–Rice theorem for strict upcrossings at level `u` under `C¹`
paths**. -/
theorem integral_ncard_upcrossing_sq_sub_Icc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (upcrossingDensity2 r u))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    ∫ ω, ((Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ) ^ 2 -
        Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t}) ∂P =
      ∫ s in a..b, ∫ t in a..b, upcrossingDensity2 r u s t :=
  integral_ncard_sq_sub_lvl hab
    (memLp_two_ncard_upcrossing_Icc hab u hY hmean hr hU hab_U hpath hcov_reg hdet hpos hint₂)
    (integrable_ncard_upcrossing_Icc hab u hY hmean hr hU hab_U hpath hcov_reg hdet)
    (upcrossingDensity2_nonneg r u) hint₂
    (lintegral_ncard_upcrossing_mul_sub_one_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet
      hpos)

/-- **Variance 1D Kac–Rice theorem for strict upcrossings at level `u` on `[a, b]` under `C¹`
paths**. -/
theorem variance_ncard_upcrossing_Icc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (upcrossingDensity2 r u))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ); P] =
      (∫ s in a..b, ∫ t in a..b,
        (upcrossingDensity2 r u s t -
          upcrossingDensity1 r u s * upcrossingDensity1 r u t)) +
      ∫ s in a..b, upcrossingDensity1 r u s := by
  obtain ⟨hr_symm, hr_pos⟩ := symm_and_pos_diag_of_det_pos_lvl hr hdet
  exact variance_ncard_lvl hab hY.isProbabilityMeasure
    (memLp_two_ncard_upcrossing_Icc hab u hY hmean hr hU hab_U hpath hcov_reg hdet hpos hint₂)
    (integrable_ncard_upcrossing_Icc hab u hY hmean hr hU hab_U hpath hcov_reg hdet)
    (integral_ncard_upcrossing_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet)
    (integral_ncard_upcrossing_sq_sub_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet hpos
      hint₂)
    (continuousOn_upcrossingDensity1 hU hab_U hr_symm hcov_reg hr_pos hdet) hint₂

/-- **Variance 1D Kac–Rice theorem for strict upcrossings at level `u` on `[a, b]` (product-box
integral form)**. -/
theorem variance_ncard_upcrossing_Icc_eq_prod {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (upcrossingDensity2 r u))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ); P] =
      (∫ x in Set.Icc a b ×ˢ Set.Icc a b,
        (upcrossingDensity2 r u x.1 x.2 -
          upcrossingDensity1 r u x.1 * upcrossingDensity1 r u x.2)) +
      ∫ s in a..b, upcrossingDensity1 r u s := by
  obtain ⟨hr_symm, hr_pos⟩ := symm_and_pos_diag_of_det_pos_lvl hr hdet
  rw [variance_ncard_upcrossing_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet hpos hint₂,
    prod_eq_iterated_variance_lvl hab
      (continuousOn_upcrossingDensity1 hU hab_U hr_symm hcov_reg hr_pos hdet) hint₂]

/-- **Variance 1D Kac–Rice theorem for strict upcrossings at level `u` on `(a, b]` under `C¹`
paths**. -/
theorem variance_ncard_upcrossing_Ioc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (upcrossingDensity2 r u))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc a b | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℝ); P] =
      (∫ s in a..b, ∫ t in a..b,
        (upcrossingDensity2 r u s t -
          upcrossingDensity1 r u s * upcrossingDensity1 r u t)) +
      ∫ s in a..b, upcrossingDensity1 r u s := by
  have hae := ae_ne_level_left_lvl hab u hY hmean hr hdet
  rw [variance_congr (hae.mono fun ω hω ↦ by rw [Real.ncard_upcrossing_Ioc_eq_Icc hω])]
  exact variance_ncard_upcrossing_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet hpos hint₂

/-- **`L²` integrability of the total level-`u` crossing count under `C¹` paths**. -/
theorem memLp_two_ncard_levelSet_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (levelCrossingDensity2 r u))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    MemLp (fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = u} : ℝ)) 2 P := by
  have hvar := exists_var_lower_bound_lvl2 hab hY hmean hr hU hab_U hcov_reg hdet
  exact memLp_two_ncard_lvl
    (aemeasurable_ncard_levelSet_Icc hab u hU hab_U hpath (fun t _ ↦ hY.hasGaussianLaw_eval t)
      hvar)
    (integrable_ncard_levelSet_Icc hab u hY hmean hr hU hab_U hpath hcov_reg hdet)
    (levelCrossingDensity2_nonneg r u) hint₂
    (lintegral_ncard_levelSet_mul_sub_one_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet
      hpos)

/-- **Factorial second-moment 1D Kac–Rice theorem for total level-`u` crossings under `C¹`
paths**. -/
theorem integral_ncard_levelSet_sq_sub_Icc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (levelCrossingDensity2 r u))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    ∫ ω, ((Set.ncard {t ∈ Set.Icc a b | Y t ω = u} : ℝ) ^ 2 -
        Set.ncard {t ∈ Set.Icc a b | Y t ω = u}) ∂P =
      ∫ s in a..b, ∫ t in a..b, levelCrossingDensity2 r u s t :=
  integral_ncard_sq_sub_lvl hab
    (memLp_two_ncard_levelSet_Icc hab u hY hmean hr hU hab_U hpath hcov_reg hdet hpos hint₂)
    (integrable_ncard_levelSet_Icc hab u hY hmean hr hU hab_U hpath hcov_reg hdet)
    (levelCrossingDensity2_nonneg r u) hint₂
    (lintegral_ncard_levelSet_mul_sub_one_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet
      hpos)

/-- **Variance 1D Kac–Rice theorem for total level-`u` crossings on `[a, b]` under `C¹`
paths**. -/
theorem variance_ncard_levelSet_Icc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (levelCrossingDensity2 r u))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = u} : ℝ); P] =
      (∫ s in a..b, ∫ t in a..b,
        (levelCrossingDensity2 r u s t -
          levelCrossingDensity1 r u s * levelCrossingDensity1 r u t)) +
      ∫ s in a..b, levelCrossingDensity1 r u s := by
  obtain ⟨hr_symm, hr_pos⟩ := symm_and_pos_diag_of_det_pos_lvl hr hdet
  exact variance_ncard_lvl hab hY.isProbabilityMeasure
    (memLp_two_ncard_levelSet_Icc hab u hY hmean hr hU hab_U hpath hcov_reg hdet hpos hint₂)
    (integrable_ncard_levelSet_Icc hab u hY hmean hr hU hab_U hpath hcov_reg hdet)
    (integral_ncard_levelSet_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet)
    (integral_ncard_levelSet_sq_sub_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet hpos
      hint₂)
    (continuousOn_levelCrossingDensity1 hU hab_U hr_symm hcov_reg hr_pos hdet) hint₂

/-- **Variance 1D Kac–Rice theorem for total level-`u` crossings on `[a, b]` (product-box integral
form)**. -/
theorem variance_ncard_levelSet_Icc_eq_prod {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (levelCrossingDensity2 r u))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Icc a b | Y t ω = u} : ℝ); P] =
      (∫ x in Set.Icc a b ×ˢ Set.Icc a b,
        (levelCrossingDensity2 r u x.1 x.2 -
          levelCrossingDensity1 r u x.1 * levelCrossingDensity1 r u x.2)) +
      ∫ s in a..b, levelCrossingDensity1 r u s := by
  obtain ⟨hr_symm, hr_pos⟩ := symm_and_pos_diag_of_det_pos_lvl hr hdet
  rw [variance_ncard_levelSet_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet hpos hint₂,
    prod_eq_iterated_variance_lvl hab
      (continuousOn_levelCrossingDensity1 hU hab_U hr_symm hcov_reg hr_pos hdet) hint₂]

/-- **Variance 1D Kac–Rice theorem for total level-`u` crossings on `(a, b]` under `C¹`
paths**. -/
theorem variance_ncard_levelSet_Ioc_eq {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (hint₂ : IntegrableOn (Function.uncurry (levelCrossingDensity2 r u))
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc a b | Y t ω = u} : ℝ); P] =
      (∫ s in a..b, ∫ t in a..b,
        (levelCrossingDensity2 r u s t -
          levelCrossingDensity1 r u s * levelCrossingDensity1 r u t)) +
      ∫ s in a..b, levelCrossingDensity1 r u s := by
  have hae := ae_ne_level_left_lvl hab u hY hmean hr hdet
  rw [variance_congr (hae.mono fun ω hω ↦ by rw [Real.ncard_levelSet_Ioc_eq_Icc hω])]
  exact variance_ncard_levelSet_Icc_eq hab u hY hmean hr hU hab_U hpath hcov_reg hdet hpos hint₂

end VarianceAndMoments

/-! ### Nonzero-Level Non-Vacuity Witness: 4D Random Cubic Polynomial on `[0, 1]` -/

private def cubicCovKernelLvl (s t : ℝ) : ℝ :=
  1 + s * t + (s * t) ^ 2 + (s * t) ^ 3

private lemma cubicCovKernelLvl_jets :
    (∀ s, (kacCovPair cubicCovKernelLvl s).det = 1 + 4 * s ^ 2 + 10 * s ^ 4 + 4 * s ^ 6 + s ^ 8) ∧
      (∀ s t : ℝ, s ≠ t → (kacCovQuad cubicCovKernelLvl s t).PosDef) := by
  have hr01 : ∀ s t, r01 cubicCovKernelLvl s t = s + 2 * s ^ 2 * t + 3 * s ^ 3 * t ^ 2 :=
    fun s t ↦ by
      have hd : HasDerivAt (fun v ↦ 1 + s * v + (s * v) ^ 2 + (s * v) ^ 3)
          (s + 2 * s ^ 2 * t + 3 * s ^ 3 * t ^ 2) t := by
        have h1 := HasDerivAt.add (hasDerivAt_const t (1 : ℝ))
          (HasDerivAt.const_mul s (hasDerivAt_id t))
        have h2 := HasDerivAt.const_mul (s ^ 2) (hasDerivAt_pow 2 t)
        have h3 := HasDerivAt.const_mul (s ^ 3) (hasDerivAt_pow 3 t)
        convert HasDerivAt.add (HasDerivAt.add h1 h2) h3 using 1
        · ext v; simp only [Pi.add_apply, id_eq]; ring
        · norm_num; ring
      rw [r01_def]; exact hd.deriv
  have hr10 : ∀ s t, r10 cubicCovKernelLvl s t = t + 2 * s * t ^ 2 + 3 * s ^ 2 * t ^ 3 :=
    fun s t ↦ by
      have heq : (fun u ↦ cubicCovKernelLvl u t) = fun u ↦ cubicCovKernelLvl t u := by
        ext u; dsimp [cubicCovKernelLvl]; ring
      rw [r10_def, heq, ← r01_def, hr01]; ring
  have hr11 : ∀ s t, r11 cubicCovKernelLvl s t = 1 + 4 * s * t + 9 * s ^ 2 * t ^ 2 :=
    fun s t ↦ by
      have hd : HasDerivAt (fun u ↦ u + 2 * u ^ 2 * t + 3 * u ^ 3 * t ^ 2)
          (1 + 4 * s * t + 9 * s ^ 2 * t ^ 2) s := by
        have h1 := hasDerivAt_id s
        have h2 := HasDerivAt.const_mul (2 * t) (hasDerivAt_pow 2 s)
        have h3 := HasDerivAt.const_mul (3 * t ^ 2) (hasDerivAt_pow 3 s)
        convert HasDerivAt.add (HasDerivAt.add h1 h2) h3 using 1
        · ext u; simp only [Pi.add_apply, id_eq]; ring
        · norm_num; ring
      rw [r11_def]; simp_rw [← r01_def, hr01]; exact hd.deriv
  refine ⟨fun s ↦ by rw [det_kacCovPair, hr10, hr11]; dsimp [cubicCovKernelLvl]; ring,
    fun s t hst ↦ ?_⟩
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 4) ℝ := Matrix.of fun α ↦
    match α with
    | Sum.inl 0 => ![1, s, s ^ 2, s ^ 3]
    | Sum.inl 1 => ![1, t, t ^ 2, t ^ 3]
    | Sum.inr 0 => ![0, 1, 2 * s, 3 * s ^ 2]
    | Sum.inr 1 => ![0, 1, 2 * t, 3 * t ^ 2]
  have hQ : kacCovQuad cubicCovKernelLvl s t = A * Aᵀ := by
    ext α β; rw [Matrix.mul_apply, Fin.sum_univ_four]
    rcases α with i | i <;> rcases β with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [kacCovQuad_def, kacCovBlock11_def, kacCovBlock12_def, kacCovBlock22_def,
        A, cubicCovKernelLvl, hr01, hr11] <;> ring
  rw [hQ]
  have hHerm : (A * Aᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  change 0 < v ⬝ᵥ (A * Aᵀ) *ᵥ v
  have hnorm : v ⬝ᵥ (A * Aᵀ) *ᵥ v = (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hnorm]
  have hu_ne : Aᵀ *ᵥ v ≠ 0 := fun hu0 ↦ hv <| by
    have htest : ∀ c : Fin 4 → ℝ, (A *ᵥ c) ⬝ᵥ v = 0 := fun c ↦ by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu0,
        zero_dotProduct]
    have hts : t - s ≠ 0 := sub_ne_zero.2 hst.symm
    have hr0 : v (Sum.inr 0) = 0 := by
      have h' : (t - s) ^ 2 * v (Sum.inr 0) =
          (A *ᵥ ![-s * t ^ 2, t ^ 2 + 2 * s * t, -(2 * t + s), 1]) ⬝ᵥ v := by
        simp only [A, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [htest] at h'; exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hts)
    have hr1 : v (Sum.inr 1) = 0 := by
      have h' : (t - s) ^ 2 * v (Sum.inr 1) =
          (A *ᵥ ![-t * s ^ 2, s ^ 2 + 2 * t * s, -(2 * s + t), 1]) ⬝ᵥ v := by
        simp only [A, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [htest] at h'; exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hts)
    have hl0 : v (Sum.inl 0) = 0 := by
      have h' : (s - t) * v (Sum.inl 0) = (A *ᵥ ![-t, 1, 0, 0]) ⬝ᵥ v := by
        simp only [A, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hr0, hr1]; ring
      rw [htest] at h'; exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hst)
    have hl1 : v (Sum.inl 1) = 0 := by
      have h' : (t - s) * v (Sum.inl 1) = (A *ᵥ ![-s, 1, 0, 0]) ⬝ᵥ v := by
        simp only [A, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hr0, hr1]; ring
      rw [htest] at h'; exact (mul_eq_zero.1 h').resolve_left hts
    ext (i | j)
    · fin_cases i <;> [exact hl0; exact hl1]
    · fin_cases j <;> [exact hr0; exact hr1]
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu_ne
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_self_pos.2 hk⟩

/-- Concrete `[Nontrivial]` non-vacuity witness for `variance_ncard_upcrossing_Icc_eq` at
nonzero level `u = 1` on `[0, 1]`: the 4D centered Gaussian cubic polynomial
`Y t ω = ω₀ + ω₁ t + ω₂ t² + ω₃ t³` under `stdGaussian (EuclideanSpace ℝ (Fin 4))` satisfies all
smoothness, 1-jet nondegeneracy, off-diagonal 2-jet positive-definiteness, and `IntegrableOn`
hypotheses, with strictly positive expected upcrossing count on `[0, 1]`. -/
theorem exists_variance_ncard_upcrossing_cubic_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (Y : ℝ → Ω → ℝ)
      (r : ℝ → ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsGaussianProcess Y P ∧ (∀ t, ∫ ω, Y t ω ∂P = 0) ∧
        (∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (kacCovPair r s).det) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≠ t → (kacCovQuad r s t).PosDef) ∧
        IntegrableOn (Function.uncurry (upcrossingDensity2 r 1))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
        0 < (∫ ω, (Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 |
          Y t ω = 1 ∧ 0 < deriv (Y · ω) t} : ℝ) ∂P) ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 |
          Y t ω = 1 ∧ 0 < deriv (Y · ω) t} : ℝ); P] =
          (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
            (upcrossingDensity2 r 1 s t -
              upcrossingDensity1 r 1 s * upcrossingDensity1 r 1 t)) +
          ∫ s in (0 : ℝ)..1, upcrossingDensity1 r 1 s := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ WithLp.toLp 2 ![1, t, t ^ 2, t ^ 3]
  let Y : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ := fun t ω ↦ ⟪φ t, ω⟫
  obtain ⟨hgp, hmean, hinner⟩ := isGaussianProcess_inner_stdGaussian φ
  have hr : ∀ s t, cubicCovKernelLvl s t =
      ∫ ω, Y s ω * Y t ω ∂stdGaussian (EuclideanSpace ℝ (Fin 4)) := fun s t ↦ by
    rw [← hinner s t]
    simp only [φ, PiLp.inner_apply, Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply,
      conj_trivial, cubicCovKernelLvl]; ring
  obtain ⟨hdet_eq, hpos⟩ := cubicCovKernelLvl_jets
  have hdet : ∀ s, 0 < (kacCovPair cubicCovKernelLvl s).det := fun s ↦ by
    rw [hdet_eq s]; positivity
  have hpath : ∀ ω : EuclideanSpace ℝ (Fin 4), ContDiffOn ℝ 1 (Y · ω) Set.univ := fun ω ↦ by
    have heq : (Y · ω) = fun t ↦ ω 0 + ω 1 * t + ω 2 * t ^ 2 + ω 3 * t ^ 3 := by
      ext t
      simp only [Y, φ, PiLp.inner_apply, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply,
        conj_trivial]
      exact (by ring : ω.ofLp 0 * 1 + ω.ofLp 1 * t + ω.ofLp 2 * t ^ 2 + ω.ofLp 3 * t ^ 3 =
        ω 0 + ω 1 * t + ω 2 * t ^ 2 + ω 3 * t ^ 3)
    rw [heq]; exact ContDiff.contDiffOn (by fun_prop)
  have hcov_reg : ContDiffOn ℝ 2 (Function.uncurry cubicCovKernelLvl) (Set.univ ×ˢ Set.univ) := by
    have heq : Function.uncurry cubicCovKernelLvl =
        fun p : ℝ × ℝ ↦ 1 + p.1 * p.2 + (p.1 * p.2) ^ 2 + (p.1 * p.2) ^ 3 := by
      ext ⟨s, t⟩; rfl
    rw [heq]; exact ContDiff.contDiffOn (by fun_prop)
  have hr_symm : ∀ s t, cubicCovKernelLvl s t = cubicCovKernelLvl t s := fun s t ↦ by
    dsimp [cubicCovKernelLvl]; ring
  have hint₂ : IntegrableOn (Function.uncurry (upcrossingDensity2 cubicCovKernelLvl 1))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume := by
    refine ⟨aestronglyMeasurable_upcrossingDensity2_Icc isOpen_univ (Set.subset_univ _) hr_symm
      hcov_reg (fun s _ t _ hst ↦ hpos s t hst), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have henorm : ∫⁻ x in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ‖Function.uncurry (upcrossingDensity2 cubicCovKernelLvl 1) x‖ₑ =
        ∫⁻ x in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal (upcrossingDensity2 cubicCovKernelLvl 1 x.1 x.2) :=
      lintegral_congr fun _ ↦
        Real.eNorm_eq_ofReal (upcrossingDensity2_nonneg cubicCovKernelLvl 1 _ _)
    rw [henorm, ← lintegral_ncard_upcrossing_mul_sub_one_Icc_eq zero_le_one 1 hgp hmean hr
      isOpen_univ (Set.subset_univ _) hpath hcov_reg (fun s _ ↦ hdet s)
      (fun s _ t _ hst ↦ hpos s t hst)]
    have hae0 := ae_ne_level_countable (Y := Y) (D := {(0 : ℝ)}) 1
      (Set.countable_singleton 0)
      (fun t ht ↦ by rw [Set.mem_singleton_iff.1 ht]; exact hgp.hasGaussianLaw_eval 0)
      (fun t ht ↦ by
        rw [Set.mem_singleton_iff.1 ht, variance_eq_sub (hgp.hasGaussianLaw_eval 0).memLp_two,
          hmean 0, zero_pow two_ne_zero, sub_zero]
        have h00 : cubicCovKernelLvl 0 0 = 1 := by dsimp [cubicCovKernelLvl]; norm_num
        rw [show (∫ ω, (Y 0 ^ 2) ω ∂stdGaussian (EuclideanSpace ℝ (Fin 4))) =
          cubicCovKernelLvl 0 0 from by
            rw [hr 0 0]; exact integral_congr_ae (Eventually.of_forall fun ω ↦ sq (Y 0 ω))]
        rw [h00]; exact one_pos)
    have hae_le : ∀ᵐ ω ∂stdGaussian (EuclideanSpace ℝ (Fin 4)),
        ((Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 1 ∧ 0 < deriv (Y · ω) t} *
          (Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 1 ∧ 0 < deriv (Y · ω) t} - 1) : ℕ) :
          ℝ≥0∞) ≤ 6 :=
      hae0.mono fun ω h0 ↦ by
        have hY0 : Y 0 ω ≠ 1 := h0 0 (Set.mem_singleton 0)
        let P_ω : ℝ[X] := Polynomial.C (ω 0 - 1) + Polynomial.C (ω 1) * Polynomial.X +
          Polynomial.C (ω 2) * Polynomial.X ^ 2 + Polynomial.C (ω 3) * Polynomial.X ^ 3
        have heval : ∀ t, Polynomial.eval t P_ω = Y t ω - 1 := fun t ↦ by
          simp only [P_ω, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, Y, φ, PiLp.inner_apply, Fin.sum_univ_four,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            RCLike.inner_apply, conj_trivial]
          exact (by ring : (ω 0 - 1) + ω 1 * t + ω 2 * t ^ 2 + ω 3 * t ^ 3 =
            ω.ofLp 0 * 1 + ω.ofLp 1 * t + ω.ofLp 2 * t ^ 2 + ω.ofLp 3 * t ^ 3 - 1)
        have hP_ne : P_ω ≠ 0 := fun hp0 ↦
          hY0 (sub_eq_zero.1 (by rw [← heval 0, hp0, Polynomial.eval_zero]))
        have hdeg : P_ω.natDegree ≤ 3 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
            (Polynomial.natDegree_C_mul_X_pow_le (ω 3) 3))
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
            ((Polynomial.natDegree_C_mul_X_pow_le (ω 2) 2).trans (by norm_num)))
          exact (Polynomial.natDegree_add_le _ _).trans (max_le
            (by rw [Polynomial.natDegree_C]; norm_num)
            ((Polynomial.natDegree_C_mul_le (ω 1) Polynomial.X).trans
              (Polynomial.natDegree_X_le.trans (by norm_num))))
        have hsub_roots : {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 1 ∧ 0 < deriv (Y · ω) t} ⊆
            (P_ω.roots.toFinset : Set ℝ) := fun t ht ↦ Multiset.mem_toFinset.2
          ((Polynomial.mem_roots hP_ne).2
            (by rw [Polynomial.IsRoot.def, heval, ht.2.1, sub_self]))
        have hncard_le : Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 1 ∧ 0 < deriv (Y · ω) t} ≤
            3 :=
          (Set.ncard_le_ncard hsub_roots P_ω.roots.toFinset.finite_toSet).trans
            (by rw [Set.ncard_coe_finset]
                exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P_ω).trans hdeg))
        have h6 : Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 1 ∧ 0 < deriv (Y · ω) t} *
            (Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 1 ∧ 0 < deriv (Y · ω) t} - 1) ≤ 6 := by
          interval_cases Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | Y t ω = 1 ∧ 0 < deriv (Y · ω) t} <;>
            omega
        exact_mod_cast h6
    exact (lintegral_mono_ae hae_le).trans_lt (by simp)
  have hexp_pos : 0 < ∫ ω, (Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 |
      Y t ω = 1 ∧ 0 < deriv (Y · ω) t} : ℝ) ∂stdGaussian (EuclideanSpace ℝ (Fin 4)) := by
    rw [integral_ncard_upcrossing_Icc_eq zero_le_one 1 hgp hmean hr isOpen_univ
      (Set.subset_univ _) hpath hcov_reg (fun s _ ↦ hdet s)]
    have hr_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < cubicCovKernelLvl s s := fun s _ ↦ by
      have hss : cubicCovKernelLvl s s = 1 + s ^ 2 + s ^ 4 + s ^ 6 := by
        dsimp [cubicCovKernelLvl]; ring
      rw [hss]; positivity
    have hcont := continuousOn_upcrossingDensity1 (u := 1) isOpen_univ (Set.subset_univ _)
      hr_symm hcov_reg hr_pos (fun s _ ↦ hdet s)
    have hr10_0 : r10 cubicCovKernelLvl 0 0 = 0 := by
      have hd : HasDerivAt (fun u ↦ cubicCovKernelLvl u 0) 0 0 := by
        simpa [cubicCovKernelLvl] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      rw [r10_def]; exact hd.deriv
    have hr11_0 : r11 cubicCovKernelLvl 0 0 = 1 := by
      have hd01 : ∀ u, deriv (fun v ↦ cubicCovKernelLvl u v) 0 = u := fun u ↦ by
        have hd : HasDerivAt (fun v ↦ 1 + u * v + (u * v) ^ 2 + (u * v) ^ 3) u 0 := by
          have h1 := HasDerivAt.add (hasDerivAt_const (0 : ℝ) (1 : ℝ))
            (HasDerivAt.const_mul u (hasDerivAt_id 0))
          have h2 := HasDerivAt.const_mul (u ^ 2) (hasDerivAt_pow 2 (0 : ℝ))
          have h3 := HasDerivAt.const_mul (u ^ 3) (hasDerivAt_pow 3 (0 : ℝ))
          convert HasDerivAt.add (HasDerivAt.add h1 h2) h3 using 1
          · ext v; simp only [Pi.add_apply, id_eq]; ring
          · norm_num
        exact hd.deriv
      rw [r11_def]; simp_rw [hd01]; exact (hasDerivAt_id 0).deriv
    have hpos0 : 0 < upcrossingDensity1 cubicCovKernelLvl 1 0 := by
      rw [upcrossingDensity1_eq_of_r10_eq_zero hr10_0
        (hr_pos 0 ⟨le_rfl, zero_le_one⟩) (by rw [hr11_0]; exact one_pos), hr11_0,
        show cubicCovKernelLvl 0 0 = 1 from by dsimp [cubicCovKernelLvl]; norm_num]
      positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
      (hcont 0 ⟨le_rfl, zero_le_one⟩) (upcrossingDensity1 cubicCovKernelLvl 1 0 / 2)
      (half_pos hpos0)
    let δ' := min δ 1
    have hδ'_pos : 0 < δ' := lt_min hδ_pos one_pos
    have hlo : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Set.indicator (Set.Ioo 0 δ') (fun _ ↦ upcrossingDensity1 cubicCovKernelLvl 1 0 / 2) s ≤
          upcrossingDensity1 cubicCovKernelLvl 1 s := fun s hs ↦ by
      by_cases hs' : s ∈ Set.Ioo 0 δ'
      · rw [Set.indicator_of_mem hs']
        have hmem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs'.1.le, hs'.2.le.trans (min_le_right _ _)⟩
        have hdist : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs'.1]
          exact hs'.2.trans_le (min_le_left _ _)
        have hlt := hδ hmem hdist
        rw [Real.dist_eq, abs_lt] at hlt; linarith
      · rw [Set.indicator_of_notMem hs']; exact upcrossingDensity1_nonneg cubicCovKernelLvl 1 s
    have hint_g : IntervalIntegrable (Set.indicator (Set.Ioo 0 δ')
        (fun _ ↦ upcrossingDensity1 cubicCovKernelLvl 1 0 / 2)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (integrableOn_const (by simp : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤)).indicator
        measurableSet_Ioo
    have hint_f : IntervalIntegrable (upcrossingDensity1 cubicCovKernelLvl 1) volume 0 1 :=
      hcont.intervalIntegrable_of_Icc zero_le_one
    have hmono_int := intervalIntegral.integral_mono_on zero_le_one hint_g hint_f hlo
    have hpos_g : 0 < ∫ s in (0 : ℝ)..1, Set.indicator (Set.Ioo 0 δ')
        (fun _ ↦ upcrossingDensity1 cubicCovKernelLvl 1 0 / 2) s := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_indicator measurableSet_Ioo,
        show Set.Ioc (0 : ℝ) 1 ∩ Set.Ioo 0 δ' = Set.Ioo 0 δ' from
          Set.inter_eq_right.2 fun s hs ↦ ⟨hs.1, hs.2.le.trans (min_le_right _ _)⟩,
        setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hδ'_pos.le, smul_eq_mul]
      exact mul_pos hδ'_pos (half_pos hpos0)
    exact lt_of_lt_of_le hpos_g hmono_int
  exact ⟨EuclideanSpace ℝ (Fin 4), inferInstance, inferInstance,
    stdGaussian (EuclideanSpace ℝ (Fin 4)), Y, cubicCovKernelLvl, inferInstance, hgp, hmean, hr,
    fun s _ ↦ hdet s, fun s _ t _ hst ↦ hpos s t hst, hint₂, hexp_pos,
    variance_ncard_upcrossing_Icc_eq zero_le_one 1 hgp hmean hr isOpen_univ (Set.subset_univ _)
      hpath hcov_reg (fun s _ ↦ hdet s) (fun s _ t _ hst ↦ hpos s t hst) hint₂⟩

end ProbabilityTheory

end
