module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.MultipleZeta.MotivicEulerSum
public import Mathlib.Data.Fintype.Perm

import PaperLib.NumberTheory.MultipleZeta.Duality
import PaperLib.NumberTheory.MultipleZeta.OneTwoEval
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Deligne--Brown Motivic Euler Sum Pillar and Descent Interface

This module declares the canonical missing-pillar `megatheorem` for the Deligne--Brown motivic
Euler sum algebra $\mathcal{H}^2$ (Deligne 2010; Brown 2012) satisfying
`MultipleZeta.IsCanonicalMotivicEulerSumRing` in every universe `w`, proves Zhao's
$(1, \overline{2})$ evaluation (Borwein--Bradley--Broadhurst 1997; Zhao 2010) unconditionally under
standard Lean axioms, provides `@[megatheorem_corollary]` interfaces for motivic iterated
integrals, motivic Euler sums $\zeta_a^{\mathfrak{m}}(s)$, motivic MZVs, Goncharov infinitesimal
derivations $D_r$, the unramified descent criterion, Brown's rigidity theorem, and the
Hirose--Sato unramified permutation-sum conjecture, and proves unmarked base-case and sharpness
theorems under standard Lean axioms.

## Main declarations

- `PaperLib.MultipleZeta.exists_canonical_motivicEulerSumRing`: universe-polymorphic canonical
  `megatheorem` pillar for the Deligne--Brown motivic Euler sum algebra $\mathcal{H}^2$.
- `@[megatheorem_corollary]` interfaces: `PaperLib.MultipleZeta.motivicEulerSumRing`,
  `PaperLib.MultipleZeta.isCanonical_motivicEulerSumRing`,
  `PaperLib.MultipleZeta.MotivicEulerSum`, `PaperLib.MultipleZeta.motivicIterInt`,
  `PaperLib.MultipleZeta.motivicEulerSum`, `PaperLib.MultipleZeta.motivicMZV`,
  `PaperLib.MultipleZeta.motivicZeta`, `PaperLib.MultipleZeta.motivicDeriv`,
  `PaperLib.MultipleZeta.motivicPeriod`, `PaperLib.MultipleZeta.IsUnramified`,
  `PaperLib.MultipleZeta.isUnramified_iff_deriv`,
  `PaperLib.MultipleZeta.exists_rat_smul_motivicZeta`,
  `PaperLib.MultipleZeta.eq_of_motivicDeriv_eq_of_period_eq`,
  `PaperLib.MultipleZeta.motivicDeriv_one_eq_zero_of_not_mem_neg_one`,
  `PaperLib.MultipleZeta.not_isUnramified_motivicEulerSum_neg_one`,
  `PaperLib.MultipleZeta.motivicPeriod_zhao_one_neg_two`,
  `PaperLib.MultipleZeta.HiroseSatoUnramifiedConjectureFor`,
  `PaperLib.MultipleZeta.HiroseSatoUnramifiedConjecture`.
- Unmarked declarations under standard Lean axioms:
  `PaperLib.MultipleZeta.SignedIndex.isAlternatingParity`,
  `PaperLib.MultipleZeta.levelTwoShuffleReg_neg_one_ne_zero`,
  `PaperLib.MultipleZeta.not_exists_pos_period_zetaWord_one`,
  `PaperLib.MultipleZeta.motivicEulerSum_levelOne_unramified_abstract`,
  `PaperLib.MultipleZeta.zhao_one_neg_two_eval_zero`,
  `PaperLib.MultipleZeta.zhao_one_neg_two_eval_one`,
  `PaperLib.MultipleZeta.zhao_one_neg_two_eval`,
  `PaperLib.MultipleZeta.not_zhao_one_pos_two_eval`.

## References

* Ce Xu, Jianqiang Zhao, *On Some Unramified Families of Motivic Euler Sums*, arXiv:2309.06925
  (2023) (source licensed under CC BY 4.0).
-/

public section

open MultipleZeta

namespace PaperLib.MultipleZeta

open Filter Set TensorProduct
open scoped Topology

universe u

/-! ### Section 1: Unmarked Theorems under Standard Lean Axioms (Base Cases & Sharpness) -/

section AlternatingParity

/-- Parity-alternating membership predicate for the set $X = \{1, \overline{2}, 3,
\overline{4}, \dots\}$: odd weights carry positive sign (`+1`) and even weights carry negative
sign (`-1`). -/
@[expose]
def SignedIndex.isAlternatingParity (x : SignedIndex) : Bool :=
  decide (x.abs % 2 = 1) == signedIndexBool x

/-- Definitional characterization of `PaperLib.MultipleZeta.SignedIndex.isAlternatingParity`. -/
theorem SignedIndex.isAlternatingParity_def (x : SignedIndex) :
    SignedIndex.isAlternatingParity x = (decide (x.abs % 2 = 1) == signedIndexBool x) := rfl

@[simp, grind =]
theorem SignedIndex.isAlternatingParity_pos (s : ℕ+) :
    SignedIndex.isAlternatingParity (SignedIndex.pos s) = decide ((s : ℕ) % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with h | h <;>
    simp [SignedIndex.isAlternatingParity, h]

@[simp, grind =]
theorem SignedIndex.isAlternatingParity_neg (s : ℕ+) :
    SignedIndex.isAlternatingParity (SignedIndex.neg s) = decide ((s : ℕ) % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with h | h <;>
    simp [SignedIndex.isAlternatingParity, h]

end AlternatingParity

section StandardAxiomWitnesses

/-- Nonvanishing base-case witness under standard Lean axioms: the real period of
$\zeta^{\mathfrak{m}}(\overline{1})$ is $-\log 2 \ne 0$. -/
theorem levelTwoShuffleReg_neg_one_ne_zero :
    levelTwoShuffleReg [.neg] ≠ 0 := by
  rw [levelTwoShuffleReg_singleton_neg, neg_ne_zero]
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- Weight-sharpness witness under standard Lean axioms: unlike $k \ge 2$ where
`levelTwoShuffleReg (zetaWord k) = mzv [k] > 0`, at $k = 1$ the shuffle-regularized period
vanishes (`levelTwoShuffleReg (zetaWord 1) = 0`), illustrating why period rigidity requires
$k \ge 2$. -/
theorem not_exists_pos_period_zetaWord_one :
    ¬ (0 < levelTwoShuffleReg (zetaWord 1)) := by
  rw [zetaWord_of_pos le_rfl]
  simp [levelTwoShuffleReg_singleton_pos]

/-- Unconditional level-one base case under standard Lean axioms: in any canonical motivic Euler
sum ring $H$, every positive composition $k$ yields an unramified element
$\zeta_a^{\mathfrak{m}}(k) \in \mathcal{H}^1_{a + |k|}$. -/
theorem motivicEulerSum_levelOne_unramified_abstract (H : MotivicEulerSumRing.{u})
    (hH : IsCanonicalMotivicEulerSumRing H) (a : ℕ) (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) :
    H.zetaNat a k hk ∈ H.unramifiedPiece (a + SignedIndex.weight (SignedIndex.ofPosList k hk)) :=
  hH.zetaNat_mem_unramifiedPiece a k hk

private lemma hasDerivAt_polylog_three {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasDerivAt (polylog 3) (polylog 2 x / x) x := by
  have hc := hasDerivAt_multiplePolylog_ofReal_cons_replicate_one (k := 2) (by omega) 0 hx hx0
  have heq : (fun t : ℝ ↦ (multiplePolylog [3] (t : ℂ)).re) = polylog 3 := by
    funext t; rw [multiplePolylog_singleton_ofReal 3 t, Complex.ofReal_re]
  have hderiv : ((multiplePolylog [2] (x : ℂ) / (x : ℂ))).re = polylog 2 x / x := by
    rw [multiplePolylog_singleton_ofReal 2 x, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [← heq, ← hderiv]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc

private lemma hasDerivAt_re_multiplePolylog_two_one {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasDerivAt (fun t : ℝ ↦ (multiplePolylog [2, 1] (t : ℂ)).re)
      (Real.log (1 - x) ^ 2 / (2 * x)) x := by
  have hc := hasDerivAt_multiplePolylog_ofReal_cons_replicate_one (k := 1) le_rfl 1 hx hx0
  have hnorm : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h11 : multiplePolylog (1 :: List.replicate 1 1) (x : ℂ) =
      ((Real.log (1 - x) ^ 2 / 2 : ℝ) : ℂ) := by
    have hrep : (1 :: List.replicate 1 1 : List ℕ) = List.replicate 2 1 := rfl
    rw [hrep, multiplePolylog_replicate_one 2 hnorm]
    have h1x : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
    have hlog : Complex.log (1 - (x : ℂ)) = (Real.log (1 - x) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log h1x.le]
    rw [hlog]
    push_cast
    simp [Nat.factorial]
  have hderiv : (multiplePolylog (1 :: List.replicate 1 1) (x : ℂ) / (x : ℂ)).re =
      Real.log (1 - x) ^ 2 / (2 * x) := by
    rw [h11, ← Complex.ofReal_div, Complex.ofReal_re]
    ring
  rw [← hderiv]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc

private lemma polylog_three_one : polylog 3 1 = mzv [3] := by
  apply Complex.ofReal_injective
  rw [← multiplePolylog_singleton_ofReal 3 1, Complex.ofReal_one, multiplePolylog_one, mzv_def,
    List.reverse_singleton]

private lemma polylog_three_neg_one : polylog 3 (-1) = (-3 / 4 : ℝ) * mzv [3] := by
  have hs : polylog 3 (-1) = ascEulerSum [.neg 3] := by
    rw [ascEulerSum_singleton, eulerSum_eq_tsum (by simp), polylog_def]
    dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [← strictAntiFinOneEquiv.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [eulerSumTerm_def]
    dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [Fin.prod_univ_one]
    simp only [strictAntiFinOneEquiv_apply, Fin.isValue, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, SignedIndex.neg_sgn, SignedIndex.neg_abs]
    rw [show ((3 : ℕ+) : ℕ) = 3 from rfl]
  rw [hs]
  have h : ascEulerSum [.neg 3] =
      ((2 : ℝ) ^ (1 - (3 : ℤ)) - 1) * (riemannZeta (3 : ℂ)).re :=
    ascEulerSum_neg_of_two_le (s := 3) (by omega)
  rw [h, mzv_singleton_eq_riemannZeta_re (k := 3) (by omega)]
  norm_num [zpow_neg, zpow_ofNat]

private lemma tendsto_log_mul_log_one_sub_sq_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.log t * Real.log (1 - t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuous_mul_log.continuousAt (x := 0)
    rw [ContinuousAt, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[>] 0) (𝓝 (-1)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).log (by norm_num)
      exact h.congr_deriv (by norm_num)
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    exact hs.congr fun t ↦ by simp [div_eq_inv_mul]
  have hlog1 : Tendsto (fun t : ℝ ↦ Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t)) 0 :=
      (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
    simpa only [ContinuousAt, sub_zero, Real.log_one] using hc.mono_left nhdsWithin_le_nhds
  have hprod := (hmul.mul hslope).mul hlog1
  rw [zero_mul, zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  rw [sq]
  field_simp [ht0]

private lemma abs_neg_div_one_sub_lt_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    |-t / (1 - t)| < 1 := by
  have h1t_pos : 0 < 1 - t := by linarith [ht.2]
  rw [abs_div, abs_neg, abs_of_pos ht.1, abs_of_pos h1t_pos, div_lt_one h1t_pos]
  linarith [ht.2]

private lemma hasDerivAt_one_sub_local (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
  ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)

private lemma hasDerivAt_neg_div_one_sub_local {t : ℝ} (h1t : 1 - t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ -x / (1 - x)) (-1 / (1 - t) ^ 2) t := by
  refine ((hasDerivAt_neg t).div (hasDerivAt_one_sub_local t) h1t).congr_deriv ?_
  field_simp [h1t]; ring

private lemma hasDerivAt_log_one_sub_local {t : ℝ} (h1t : 1 - t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t :=
  ((hasDerivAt_one_sub_local t).log h1t).congr_deriv (by ring)

private lemma polylog_two_neg_div_one_sub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    polylog 2 (-u / (1 - u)) + polylog 2 u + Real.log (1 - u) ^ 2 / 2 = 0 := by
  let L : ℝ → ℝ := fun t ↦ polylog 2 (-t / (1 - t)) + polylog 2 t + Real.log (1 - t) ^ 2 / 2
  have hL_deriv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt L 0 t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hv_ne : -t / (1 - t) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht0) h1t
    have h1 := (hasDerivAt_polylog_two hv_ne (abs_neg_div_one_sub_lt_one ht)).comp t
      (hasDerivAt_neg_div_one_sub_local h1t)
    have h2 := hasDerivAt_polylog_two ht0 ht_abs
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x) ^ 2 / 2)
        (-Real.log (1 - t) / (1 - t)) t := by
      refine (((hasDerivAt_log_one_sub_local h1t).pow 2).div_const 2).congr_deriv ?_
      norm_num; ring
    have h1_sub : 1 - -t / (1 - t) = (1 - t)⁻¹ := by field_simp [h1t]; ring
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [h1_sub, Real.log_inv]
    field_simp [ht0, h1t]; ring
  have hL_const : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), L t = L u := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx ↦ (hL_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hL_deriv x hx).deriv) ht ⟨hu0, hu1⟩
  have hlim_const : Tendsto L (𝓝[>] 0) (𝓝 (L u)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact (hL_const t ht).symm
  have hcont2 := continuousOn_polylog_of_two_le (k := 2) le_rfl
  have hlim1 : Tendsto (fun t : ℝ ↦ polylog 2 (-t / (1 - t))) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (polylog 2) 0 :=
      hcont2.continuousAt (Icc_mem_nhds (a := (-1 : ℝ)) (b := 1) (by norm_num) (by norm_num))
    rw [ContinuousAt, polylog_two_zero] at h0
    have hmap : Tendsto (fun t : ℝ ↦ -t / (1 - t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ -t / (1 - t)) 0 :=
        ContinuousAt.div (continuous_id.neg.continuousAt)
          ((continuous_const.sub continuous_id).continuousAt) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact h0.comp hmap
  have hlim2 : Tendsto (polylog 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (polylog 2) 0 :=
      hcont2.continuousAt (Icc_mem_nhds (a := (-1 : ℝ)) (b := 1) (by norm_num) (by norm_num))
    rw [ContinuousAt, polylog_two_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim3 : Tendsto (fun t : ℝ ↦ Real.log (1 - t) ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t) ^ 2 / 2) 0 :=
      (((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).pow 2).div_const 2
    simpa only [ContinuousAt, sub_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_zero : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, add_zero] using (hlim1.add hlim2).add hlim3
  exact tendsto_nhds_unique hlim_const hlim_zero

private lemma polylog_three_one_half :
    polylog 3 (1 / 2) =
      7 / 8 * mzv [3] - Real.pi ^ 2 / 12 * Real.log 2 + Real.log 2 ^ 3 / 6 := by
  let H : ℝ → ℝ := fun t ↦
    polylog 3 t + polylog 3 (1 - t) + polylog 3 (-t / (1 - t)) -
      Real.pi ^ 2 / 6 * Real.log (1 - t) +
      Real.log t * Real.log (1 - t) ^ 2 / 2 - Real.log (1 - t) ^ 3 / 6
  have hH_deriv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt H 0 t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1t_abs : |1 - t| < 1 := abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hv_ne : -t / (1 - t) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht0) h1t
    have hd1 := hasDerivAt_polylog_three ht0 ht_abs
    have hd2 := (hasDerivAt_polylog_three h1t h1t_abs).comp t (hasDerivAt_one_sub_local t)
    have hd3 := (hasDerivAt_polylog_three hv_ne (abs_neg_div_one_sub_lt_one ht)).comp t
      (hasDerivAt_neg_div_one_sub_local h1t)
    have hlog1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have hlog2 := hasDerivAt_log_one_sub_local h1t
    have hd4 := hlog2.const_mul (Real.pi ^ 2 / 6)
    have hd5 := (hlog1.mul (hlog2.pow 2)).div_const 2
    have hd6 := (hlog2.pow 3).div_const 6
    refine (((((hd1.add hd2).add hd3).sub hd4).add hd5).sub hd6).congr_deriv ?_
    have hlan := polylog_two_neg_div_one_sub ht.1 ht.2
    have href := polylog_two_add_polylog_two_one_sub ht.1 (by linarith [ht.2])
    have hL2v : polylog 2 (-t / (1 - t)) = -polylog 2 t - Real.log (1 - t) ^ 2 / 2 := by linarith
    have hL2s : polylog 2 (1 - t) =
        Real.pi ^ 2 / 6 - polylog 2 t - Real.log t * Real.log (1 - t) := by linarith
    rw [hL2v, hL2s]
    norm_num
    field_simp [ht0, h1t]
    ring
  have hH_const : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), H t = H (1 / 4) := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx ↦ (hH_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hH_deriv x hx).deriv) ht ⟨by norm_num, by norm_num⟩
  have hcont3 := continuousOn_polylog_of_two_le (k := 3) (by omega)
  have hlim0 : Tendsto H (𝓝[>] 0) (𝓝 (mzv [3])) := by
    have hl1 : Tendsto (polylog 3) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt (polylog 3) 0 :=
        hcont3.continuousAt (Icc_mem_nhds (a := (-1 : ℝ)) (b := 1) (by norm_num) (by norm_num))
      rw [ContinuousAt, polylog_zero_right] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hl2 : Tendsto (fun t : ℝ ↦ polylog 3 (1 - t)) (𝓝[>] 0) (𝓝 (mzv [3])) := by
      have h1 := hcont3 1 ⟨by norm_num, le_rfl⟩
      rw [ContinuousWithinAt, polylog_three_one] at h1
      have hc : ContinuousAt (fun t : ℝ ↦ 1 - t) 0 := by fun_prop
      refine h1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hl3 : Tendsto (fun t : ℝ ↦ polylog 3 (-t / (1 - t))) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt (polylog 3) 0 :=
        hcont3.continuousAt (Icc_mem_nhds (a := (-1 : ℝ)) (b := 1) (by norm_num) (by norm_num))
      rw [ContinuousAt, polylog_zero_right] at h0
      have hc : ContinuousAt (fun t : ℝ ↦ -t / (1 - t)) 0 :=
        ContinuousAt.div continuous_id.neg.continuousAt (by fun_prop) (by norm_num)
      exact h0.comp (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
    have hl4 : Tendsto (fun t : ℝ ↦ Real.pi ^ 2 / 6 * Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ Real.pi ^ 2 / 6 * Real.log (1 - t)) 0 :=
        ((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).const_mul _
      simpa [ContinuousAt] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hl5 : Tendsto (fun t : ℝ ↦ Real.log t * Real.log (1 - t) ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_log_one_sub_sq_nhdsGT_zero.div_const 2
    have hl6 : Tendsto (fun t : ℝ ↦ Real.log (1 - t) ^ 3 / 6) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t) ^ 3 / 6) 0 :=
        (((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).pow 3).div_const 6
      simpa [ContinuousAt] using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_add, add_zero, sub_zero] using
      ((((hl1.add hl2).add hl3).sub hl4).add hl5).sub hl6
  have hlim_c0 : Tendsto H (𝓝[>] 0) (𝓝 (H (1 / 4))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact (hH_const t ht).symm
  have hH_quarter : H (1 / 4) = mzv [3] := tendsto_nhds_unique hlim_c0 hlim0
  have hlim_half : Tendsto H (𝓝[<] (1 / 2)) (𝓝 (H (1 / 2))) := by
    have hl1 : Tendsto (polylog 3) (𝓝[<] (1 / 2)) (𝓝 (polylog 3 (1 / 2))) :=
      (hcont3.continuousAt (Icc_mem_nhds (a := (-1 : ℝ)) (b := 1)
        (by norm_num) (by norm_num))).mono_left nhdsWithin_le_nhds
    have hl2 : Tendsto (fun t : ℝ ↦ polylog 3 (1 - t)) (𝓝[<] (1 / 2))
        (𝓝 (polylog 3 (1 - 1 / 2))) :=
      ((hcont3.continuousAt (Icc_mem_nhds (a := (-1 : ℝ)) (b := 1)
        (by norm_num) (by norm_num))).comp
        (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousAt).mono_left nhdsWithin_le_nhds
    have hl3 : Tendsto (fun t : ℝ ↦ polylog 3 (-t / (1 - t))) (𝓝[<] (1 / 2))
        (𝓝 (polylog 3 (-1))) := by
      have hneg1 : ContinuousWithinAt (polylog 3) (Icc (-1) 1) (-1) :=
        hcont3 (-1) ⟨le_rfl, by norm_num⟩
      refine hneg1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · have hc : ContinuousAt (fun t : ℝ ↦ -t / (1 - t)) (1 / 2) :=
          ContinuousAt.div continuous_id.neg.continuousAt (by fun_prop) (by norm_num)
        have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 / 2)))
        rwa [show -(1 / 2 : ℝ) / (1 - 1 / 2) = -1 by norm_num] at hlim
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
        have h1t : 0 < 1 - t := by linarith [ht.2]
        exact ⟨by rw [le_div_iff₀ h1t]; linarith [ht.2],
          by rw [div_le_iff₀ h1t]; linarith [ht.1, ht.2]⟩
    have hl4 : Tendsto (fun t : ℝ ↦ Real.pi ^ 2 / 6 * Real.log (1 - t)) (𝓝[<] (1 / 2))
        (𝓝 (Real.pi ^ 2 / 6 * Real.log (1 - 1 / 2))) :=
      (((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).const_mul _).tendsto.mono_left
        nhdsWithin_le_nhds
    have hl5 : Tendsto (fun t : ℝ ↦ Real.log t * Real.log (1 - t) ^ 2 / 2) (𝓝[<] (1 / 2))
        (𝓝 (Real.log (1 / 2) * Real.log (1 - 1 / 2) ^ 2 / 2)) :=
      (((Real.continuousAt_log (by norm_num)).mul
        (((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).pow 2)).div_const
          2).tendsto.mono_left nhdsWithin_le_nhds
    have hl6 : Tendsto (fun t : ℝ ↦ Real.log (1 - t) ^ 3 / 6) (𝓝[<] (1 / 2))
        (𝓝 (Real.log (1 - 1 / 2) ^ 3 / 6)) :=
      ((((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).pow 3).div_const
        6).tendsto.mono_left nhdsWithin_le_nhds
    have hval_half :
        polylog 3 (1 / 2) + polylog 3 (1 - 1 / 2) + polylog 3 (-1) -
          Real.pi ^ 2 / 6 * Real.log (1 - 1 / 2) +
          Real.log (1 / 2) * Real.log (1 - 1 / 2) ^ 2 / 2 -
          Real.log (1 - 1 / 2) ^ 3 / 6 = H (1 / 2) := by
      dsimp only [H]
      rw [show -(1 / 2 : ℝ) / (1 - 1 / 2) = -1 by norm_num]
    rw [← hval_half]
    exact ((((hl1.add hl2).add hl3).sub hl4).add hl5).sub hl6
  have hlim_chalf : Tendsto H (𝓝[<] (1 / 2)) (𝓝 (H (1 / 4))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact (hH_const t ht).symm
  have hH_half : H (1 / 2) = mzv [3] :=
    (tendsto_nhds_unique hlim_half hlim_chalf).trans hH_quarter
  dsimp only [H] at hH_half
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show -(1 / 2 : ℝ) / (1 / 2) = -1 by norm_num, one_div, Real.log_inv, polylog_three_neg_one]
    at hH_half
  linarith

/-- Base case ($\ell = 0$) of Zhao's evaluation under standard Lean axioms. -/
theorem zhao_one_neg_two_eval_zero :
    (8 : ℝ) ^ 0 * ascEulerSum (List.flatten (List.replicate 0 [.pos 1, .neg 2])) =
      mzv (List.replicate 0 3) := by
  simp

/-- Base case ($\ell = 1$) of Zhao's evaluation under standard Lean axioms:
$8\,\zeta(1, \overline{2}) = \zeta(3)$. -/
theorem zhao_one_neg_two_eval_one :
    (8 : ℝ) ^ 1 * ascEulerSum (List.flatten (List.replicate 1 [.pos 1, .neg 2])) =
      mzv (List.replicate 1 3) := by
  let M : ℝ → ℝ := fun t ↦
    (multiplePolylog [2, 1] ((-t / (1 - t) : ℝ) : ℂ)).re + polylog 3 (1 - t) -
      Real.log (1 - t) * polylog 2 (1 - t) -
      Real.log t * Real.log (1 - t) ^ 2 / 2 + Real.log (1 - t) ^ 3 / 6
  have hM_deriv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt M 0 t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have h1t_abs : |1 - t| < 1 := abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hv_ne : -t / (1 - t) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht0) h1t
    have hd1 := (hasDerivAt_re_multiplePolylog_two_one hv_ne (abs_neg_div_one_sub_lt_one ht)).comp
      t (hasDerivAt_neg_div_one_sub_local h1t)
    have hd2 := (hasDerivAt_polylog_three h1t h1t_abs).comp t (hasDerivAt_one_sub_local t)
    have hlog1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have hlog2 := hasDerivAt_log_one_sub_local h1t
    have hd_l2 := (hasDerivAt_polylog_two h1t h1t_abs).comp t (hasDerivAt_one_sub_local t)
    have hd3 := hlog2.mul hd_l2
    have hd4 := (hlog1.mul (hlog2.pow 2)).div_const 2
    have hd5 := (hlog2.pow 3).div_const 6
    refine ((((hd1.add hd2).sub hd3).sub hd4).add hd5).congr_deriv ?_
    have h1_sub : 1 - -t / (1 - t) = (1 - t)⁻¹ := by field_simp [h1t]; ring
    have h1_sub2 : 1 - (1 - t) = t := by ring
    rw [h1_sub, h1_sub2, Real.log_inv]
    norm_num
    field_simp [ht0, h1t]
    ring
  have hM_const : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), M t = M (1 / 4) := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx ↦ (hM_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hM_deriv x hx).deriv) ht ⟨by norm_num, by norm_num⟩
  have hcont21 := continuousOn_multiplePolylog_cons_replicate_one (k := 2) le_rfl 1
  have hcont3 := continuousOn_polylog_of_two_le (k := 3) (by omega)
  have hcont2 := continuousOn_polylog_of_two_le (k := 2) le_rfl
  have hlim0 : Tendsto M (𝓝[>] 0) (𝓝 (mzv [3])) := by
    have hl1 : Tendsto (fun t : ℝ ↦ (multiplePolylog [2, 1] ((-t / (1 - t) : ℝ) : ℂ)).re)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun z : ℂ ↦ (multiplePolylog [2, 1] z).re) 0 :=
        (Complex.continuous_re.continuousWithinAt.comp
          (hcont21 (0 : ℂ) (Metric.mem_closedBall_self zero_le_one))
          (fun _ _ ↦ Set.mem_univ _)).continuousAt
          (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)
      rw [ContinuousAt, multiplePolylog_zero, Complex.zero_re] at h0
      have hc : ContinuousAt (fun t : ℝ ↦ ((-t / (1 - t) : ℝ) : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div continuous_id.neg.continuousAt (by fun_prop) (by norm_num))
      exact h0.comp (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
    have hl2 : Tendsto (fun t : ℝ ↦ polylog 3 (1 - t)) (𝓝[>] 0) (𝓝 (mzv [3])) := by
      have h1 := hcont3 1 ⟨by norm_num, le_rfl⟩
      rw [ContinuousWithinAt, polylog_three_one] at h1
      have hc : ContinuousAt (fun t : ℝ ↦ 1 - t) 0 := by fun_prop
      refine h1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hl3 : Tendsto (fun t : ℝ ↦ Real.log (1 - t) * polylog 2 (1 - t)) (𝓝[>] 0) (𝓝 0) := by
      have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t)) 0 :=
          (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
        simpa [ContinuousAt] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hli : Tendsto (fun t : ℝ ↦ polylog 2 (1 - t)) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
        have h1 := hcont2 1 ⟨by norm_num, le_rfl⟩
        rw [ContinuousWithinAt, polylog_two_one] at h1
        have hc : ContinuousAt (fun t : ℝ ↦ 1 - t) 0 := by fun_prop
        refine h1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
        · simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa using hlog.mul hli
    have hl4 : Tendsto (fun t : ℝ ↦ Real.log t * Real.log (1 - t) ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_log_one_sub_sq_nhdsGT_zero.div_const 2
    have hl5 : Tendsto (fun t : ℝ ↦ Real.log (1 - t) ^ 3 / 6) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t) ^ 3 / 6) 0 :=
        (((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).pow 3).div_const 6
      simpa [ContinuousAt] using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_add, sub_zero, add_zero] using (((hl1.add hl2).sub hl3).sub hl4).add hl5
  have hlim_c0 : Tendsto M (𝓝[>] 0) (𝓝 (M (1 / 4))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact (hM_const t ht).symm
  have hM_quarter : M (1 / 4) = mzv [3] := tendsto_nhds_unique hlim_c0 hlim0
  have hlim_half : Tendsto M (𝓝[<] (1 / 2)) (𝓝 (M (1 / 2))) := by
    have hl1 : Tendsto (fun t : ℝ ↦ (multiplePolylog [2, 1] ((-t / (1 - t) : ℝ) : ℂ)).re)
        (𝓝[<] (1 / 2)) (𝓝 ((multiplePolylog [2, 1] (-1 : ℂ)).re)) := by
      have hneg1 := Complex.continuous_re.continuousWithinAt.comp
        (hcont21 (-1 : ℂ) (by simp)) (fun _ _ ↦ Set.mem_univ _)
      change ContinuousWithinAt (fun z : ℂ ↦ (multiplePolylog [2, 1] z).re)
        (Metric.closedBall 0 1) (-1) at hneg1
      refine hneg1.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · have hc : ContinuousAt (fun t : ℝ ↦ ((-t / (1 - t) : ℝ) : ℂ)) (1 / 2) :=
          Complex.continuous_ofReal.continuousAt.comp
            (ContinuousAt.div continuous_id.neg.continuousAt (by fun_prop) (by norm_num))
        have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 / 2)))
        have heq : ((-(1 / 2 : ℝ) / (1 - 1 / 2) : ℝ) : ℂ) = (-1 : ℂ) := by push_cast; norm_num
        rwa [heq] at hlim
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
        have h1t : 0 < 1 - t := by linarith [ht.2]
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_neg, abs_of_pos ht.1, abs_of_pos h1t, div_le_one h1t]
        linarith [ht.2]
    have hl2 : Tendsto (fun t : ℝ ↦ polylog 3 (1 - t)) (𝓝[<] (1 / 2))
        (𝓝 (polylog 3 (1 - 1 / 2))) :=
      ((hcont3.continuousAt (Icc_mem_nhds (a := (-1 : ℝ)) (b := 1)
        (by norm_num) (by norm_num))).comp
        (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousAt).mono_left nhdsWithin_le_nhds
    have hl3 : Tendsto (fun t : ℝ ↦ Real.log (1 - t) * polylog 2 (1 - t)) (𝓝[<] (1 / 2))
        (𝓝 (Real.log (1 - 1 / 2) * polylog 2 (1 - 1 / 2))) :=
      (((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).mul
        ((hcont2.continuousAt (Icc_mem_nhds (a := (-1 : ℝ)) (b := 1)
          (by norm_num) (by norm_num))).comp
          (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousAt)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hl4 : Tendsto (fun t : ℝ ↦ Real.log t * Real.log (1 - t) ^ 2 / 2) (𝓝[<] (1 / 2))
        (𝓝 (Real.log (1 / 2) * Real.log (1 - 1 / 2) ^ 2 / 2)) :=
      (((Real.continuousAt_log (by norm_num)).mul
        (((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).pow 2)).div_const
          2).tendsto.mono_left nhdsWithin_le_nhds
    have hl5 : Tendsto (fun t : ℝ ↦ Real.log (1 - t) ^ 3 / 6) (𝓝[<] (1 / 2))
        (𝓝 (Real.log (1 - 1 / 2) ^ 3 / 6)) :=
      ((((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).pow 3).div_const
        6).tendsto.mono_left nhdsWithin_le_nhds
    have hval_half :
        (multiplePolylog [2, 1] (-1 : ℂ)).re + polylog 3 (1 - 1 / 2) -
          Real.log (1 - 1 / 2) * polylog 2 (1 - 1 / 2) -
          Real.log (1 / 2) * Real.log (1 - 1 / 2) ^ 2 / 2 +
          Real.log (1 - 1 / 2) ^ 3 / 6 = M (1 / 2) := by
      dsimp only [M]
      rw [show ((-(1 / 2 : ℝ) / (1 - 1 / 2) : ℝ) : ℂ) = (-1 : ℂ) by push_cast; norm_num]
    rw [← hval_half]
    exact (((hl1.add hl2).sub hl3).sub hl4).add hl5
  have hlim_chalf : Tendsto M (𝓝[<] (1 / 2)) (𝓝 (M (1 / 4))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact (hM_const t ht).symm
  have hM_half : M (1 / 2) = mzv [3] :=
    (tendsto_nhds_unique hlim_half hlim_chalf).trans hM_quarter
  dsimp only [M] at hM_half
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show ((-(1 / 2 : ℝ) / (1 / 2) : ℝ) : ℂ) = (-1 : ℂ) by push_cast; norm_num,
    polylog_two_one_half, polylog_three_one_half, one_div, Real.log_inv] at hM_half
  have hli21 : (multiplePolylog [2, 1] (-1 : ℂ)).re = mzv [3] / 8 := by linarith
  have heuler : ((ascEulerSum [.pos 1, .neg 2] : ℝ) : ℂ) = multiplePolylog [2, 1] (-1 : ℂ) := by
    rw [ascEulerSum_def, show ([SignedIndex.pos 1, SignedIndex.neg 2] : List SignedIndex).reverse =
        [.neg 2, .pos 1] by rfl,
      eulerSum_eq_tsum (by simp), Complex.ofReal_tsum, multiplePolylog_cons]
    refine tsum_congr fun k ↦ ?_
    rw [eulerSumTerm_def]
    dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.getElem_fin, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ, SignedIndex.neg_sgn, SignedIndex.neg_abs, SignedIndex.pos_sgn,
      SignedIndex.pos_abs, one_pow, pow_one, one_div]
    push_cast
    ring
  have heuler_re : ascEulerSum [.pos 1, .neg 2] = (multiplePolylog [2, 1] (-1 : ℂ)).re := by
    rw [← Complex.ofReal_re (ascEulerSum [.pos 1, .neg 2]), heuler]
  simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil, pow_one]
  rw [heuler_re, hli21]
  ring

/-- Sign-sharpness witness under standard Lean axioms: dropping the alternating sign on
$\overline{2}$ breaks Zhao's identity, since $8\,\zeta(1, 2) = 8\,\zeta(3) \ne \zeta(3)$. -/
theorem not_zhao_one_pos_two_eval :
    (8 : ℝ) * ascEulerSum [.pos 1, .pos 2] ≠ mzv [3] := by
  have hk : ∀ c ∈ ([1, 2] : List ℕ), 1 ≤ c := by decide
  have hpos : ([.pos 1, .pos 2] : List SignedIndex) = SignedIndex.ofPosList [1, 2] hk := rfl
  have hasc : ascEulerSum (SignedIndex.ofPosList [1, 2] hk) = mzv [1, 2] :=
    ascEulerSum_ofPosList hk fun _ ↦ by simp
  have hmzv12 : mzv [1, 2] = mzv [3] := by
    rw [mzv_def, show ([1, 2] : List ℕ).reverse = [2, 1] from rfl,
      multipleZeta_two_one_eq_three, mzv_def, List.reverse_singleton]
  rw [hpos, hasc, hmzv12]
  have hlt : 0 < mzv [3] := mzv_singleton_pos (k := 3) (by omega)
  linarith

end StandardAxiomWitnesses

/-! ### Section 2: Canonical Deligne--Brown Megatheorem Pillar -/

section MegatheoremPillar

/-- **Existence of the canonical Deligne--Brown motivic Euler sum algebra $\mathcal{H}^2$**
(Deligne 2010, *Publ. Math. IHÉS* 112, 101--141; Brown 2012, *Ann. Math.* 175(2), 949--976,
Thm. 3.3).

Constructs the graded Hopf comodule algebra $\mathcal{H}^2 = \bigoplus_{w \ge 0} \mathcal{H}^2_w$
of motivic periods of the fundamental groupoid of $\mathbb{P}^1 \setminus \{0, \pm 1, \infty\}$
in the Tannakian category $\mathcal{MT}(\mathbb{Z}[1/2])$ of mixed Tate motives over
$\mathbb{Z}[1/2]$, together with its unramified (motivic MZV) subalgebra $\mathcal{H}^1 \le
\mathcal{H}^2$, motivic iterated integrals satisfying (I1)--(I8), the Goncharov infinitesimal
coaction derivations $D_r$, the unramified descent criterion, Brown's rigidity theorem, and the
real shuffle-regularized period homomorphism. -/
megatheorem exists_canonical_motivicEulerSumRing.{w} :
    ∃ H : MotivicEulerSumRing.{w}, IsCanonicalMotivicEulerSumRing H

end MegatheoremPillar

section ZhaoEvaluation

/-- **Zhao's $(1, \overline{2})$-Euler sum evaluation** (Borwein--Bradley--Broadhurst 1997;
Zhao 2010, *J. Reine Angew. Math.* 639, 223--233, Thm. 1.1): for every $\ell \in \mathbb{N}$,
$$8^\ell \zeta(\{1, \overline{2}\}_\ell) = \zeta(3_\ell).$$
Proved unconditionally under standard Lean axioms via
`MultipleZeta.eight_pow_mul_ascEulerSum_one_neg_two`. -/
theorem zhao_one_neg_two_eval (l : ℕ) :
    (8 : ℝ) ^ l * ascEulerSum (List.flatten (List.replicate l [.pos 1, .neg 2])) =
      mzv (List.replicate l 3) := by
  rw [← altOneTwoList_def]
  exact eight_pow_mul_ascEulerSum_one_neg_two l

end ZhaoEvaluation

/-! ### Section 3: Ergonomic `@[megatheorem_corollary]` Interface -/

section Interface

/-- The canonical countable-dimensional Deligne--Brown motivic Euler sum $\mathbb{Q}$-algebra
$\mathcal{H}^2$ (`MotivicEulerSumRing.{0}`). -/
@[megatheorem_corollary]
noncomputable def motivicEulerSumRing : MotivicEulerSumRing.{0} :=
  Classical.choose exists_canonical_motivicEulerSumRing.{0}

/-- The canonical motivic Euler sum algebra satisfies `IsCanonicalMotivicEulerSumRing`. -/
@[megatheorem_corollary]
theorem isCanonical_motivicEulerSumRing :
    IsCanonicalMotivicEulerSumRing motivicEulerSumRing :=
  Classical.choose_spec exists_canonical_motivicEulerSumRing.{0}

/-- Carrier type of the canonical motivic Euler sum $\mathbb{Q}$-algebra $\mathcal{H}^2$. -/
@[megatheorem_corollary]
abbrev MotivicEulerSum : Type := motivicEulerSumRing.carrier

/-- Weight-$w$ homogeneous piece $\mathcal{H}^2_w \le \mathcal{H}^2$. -/
@[expose, megatheorem_corollary]
noncomputable def motivicWeightPiece (w : ℕ) : Submodule ℚ MotivicEulerSum :=
  motivicEulerSumRing.weightPiece w

/-- Unramified (motivic MZV) weight-$w$ subspace $\mathcal{H}^1_w \le \mathcal{H}^2_w$. -/
@[expose, megatheorem_corollary]
noncomputable def motivicUnramifiedPiece (w : ℕ) : Submodule ℚ MotivicEulerSum :=
  motivicEulerSumRing.unramifiedPiece w

/-- Predicate asserting that a motivic Euler sum $x \in \mathcal{H}^2_w$ is unramified
(i.e. lies in the motivic MZV space $\mathcal{H}^1_w$). -/
@[expose, megatheorem_corollary]
def IsUnramified (w : ℕ) (x : MotivicEulerSum) : Prop :=
  x ∈ motivicEulerSumRing.unramifiedPiece w

/-- Motivic iterated integral $I^{\mathfrak{m}}(a_0; w; a_1) \in \mathcal{H}^2_{|w|}$. -/
@[expose, megatheorem_corollary]
noncomputable def motivicIterInt (a₀ : LevelTwoLetter) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) : MotivicEulerSum :=
  motivicEulerSumRing.iterInt a₀ w a₁

/-- Shuffle-regularized motivic Euler sum $\zeta_a^{\mathfrak{m}}(s) =
I^{\mathfrak{m}}(0; \rho_a(s); 1)$. -/
@[expose, megatheorem_corollary]
noncomputable def motivicEulerSum (a : ℕ) (s : List SignedIndex) : MotivicEulerSum :=
  motivicEulerSumRing.zeta a s

/-- Shuffle-regularized motivic multiple zeta value $\zeta_a^{\mathfrak{m}}(k_1, \dots, k_d)$
for a composition of positive integers. -/
@[expose, megatheorem_corollary]
noncomputable def motivicMZV (a : ℕ) (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) : MotivicEulerSum :=
  motivicEulerSumRing.zetaNat a k hk

/-- Motivic Riemann zeta value $\zeta^{\mathfrak{m}}(k)$ ($k \ge 1$, and $1$ at $k = 0$). -/
@[expose, megatheorem_corollary]
noncomputable def motivicZeta (k : ℕ) : MotivicEulerSum :=
  motivicEulerSumRing.riemannZeta k

/-- Lie-coalgebra piece $\mathcal{L}^2_r$ of the canonical motivic Euler sum algebra. -/
@[megatheorem_corollary]
abbrev motivicLiePiece (r : ℕ) : Type :=
  motivicEulerSumRing.liePiece r

/-- Unramified Lie-coalgebra subspace $\mathcal{L}^1_r \le \mathcal{L}^2_r$. -/
@[expose, megatheorem_corollary]
noncomputable def motivicUnramifiedLiePiece (r : ℕ) : Submodule ℚ (motivicLiePiece r) :=
  motivicEulerSumRing.unramifiedLiePiece r

/-- Lie-coalgebra projection $I^{\mathfrak{l}} : \mathcal{H}^2 \to \mathcal{L}^2_r$. -/
@[expose, megatheorem_corollary]
noncomputable def motivicProjLie (r : ℕ) : MotivicEulerSum →ₗ[ℚ] motivicLiePiece r :=
  motivicEulerSumRing.projLie r

/-- Lie-coalgebra iterated integral $I^{\mathfrak{l}}(a_0; w; a_1) \in \mathcal{L}^2_{|w|}$. -/
@[expose, megatheorem_corollary]
noncomputable def motivicIterLie (a₀ : LevelTwoLetter) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) : motivicLiePiece w.length :=
  motivicProjLie w.length (motivicIterInt a₀ w a₁)

/-- Infinitesimal coaction derivation $D_r : \mathcal{H}^2 \to \mathcal{L}^2_r \otimes_{\mathbb{Q}}
\mathcal{H}^2$. -/
@[expose, megatheorem_corollary]
noncomputable def motivicDeriv (r : ℕ) :
    MotivicEulerSum →ₗ[ℚ] TensorProduct ℚ (motivicLiePiece r) MotivicEulerSum :=
  motivicEulerSumRing.deriv r

/-- Real period algebra homomorphism $\mathrm{per} : \mathcal{H}^2 \to \mathbb{R}$. -/
@[expose, megatheorem_corollary]
noncomputable def motivicPeriod : MotivicEulerSum →ₐ[ℚ] ℝ :=
  motivicEulerSumRing.period

/-- Characterization of `PaperLib.MultipleZeta.IsUnramified`. -/
@[simp, megatheorem_corollary]
theorem isUnramified_iff (w : ℕ) (x : MotivicEulerSum) :
    IsUnramified w x ↔ x ∈ motivicUnramifiedPiece w := Iff.rfl

/-- Explicit definition of `PaperLib.MultipleZeta.motivicWeightPiece`. -/
@[megatheorem_corollary]
theorem motivicWeightPiece_def (w : ℕ) :
    motivicWeightPiece w = motivicEulerSumRing.weightPiece w := rfl

/-- Explicit definition of `PaperLib.MultipleZeta.motivicUnramifiedPiece`. -/
@[megatheorem_corollary]
theorem motivicUnramifiedPiece_def (w : ℕ) :
    motivicUnramifiedPiece w = motivicEulerSumRing.unramifiedPiece w := rfl

/-- Explicit definition of `PaperLib.MultipleZeta.motivicIterInt`. -/
@[megatheorem_corollary]
theorem motivicIterInt_def (a₀ : LevelTwoLetter) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) :
    motivicIterInt a₀ w a₁ = motivicEulerSumRing.iterInt a₀ w a₁ := rfl

/-- Explicit definition of `PaperLib.MultipleZeta.motivicEulerSum`. -/
@[megatheorem_corollary]
theorem motivicEulerSum_def (a : ℕ) (s : List SignedIndex) :
    motivicEulerSum a s = motivicEulerSumRing.zeta a s := rfl

/-- Explicit definition of `PaperLib.MultipleZeta.motivicMZV`. -/
@[megatheorem_corollary]
theorem motivicMZV_def (a : ℕ) (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) :
    motivicMZV a k hk = motivicEulerSumRing.zetaNat a k hk := rfl

/-- Explicit definition of `PaperLib.MultipleZeta.motivicZeta`. -/
@[megatheorem_corollary]
theorem motivicZeta_def (k : ℕ) :
    motivicZeta k = motivicEulerSumRing.riemannZeta k := rfl

/-- `PaperLib.MultipleZeta.motivicEulerSum` in terms of `PaperLib.MultipleZeta.motivicIterInt`. -/
@[megatheorem_corollary]
theorem motivicEulerSum_eq_iterInt (a : ℕ) (s : List SignedIndex) :
    motivicEulerSum a s = motivicIterInt .zero (eulerWord a s) .pos := rfl

/-- `PaperLib.MultipleZeta.motivicMZV` in terms of `PaperLib.MultipleZeta.motivicEulerSum`. -/
@[megatheorem_corollary]
theorem motivicMZV_eq_eulerSum (a : ℕ) (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) :
    motivicMZV a k hk = motivicEulerSum a (SignedIndex.ofPosList k hk) := rfl

/-- `PaperLib.MultipleZeta.motivicZeta` in terms of `PaperLib.MultipleZeta.motivicIterInt`. -/
@[megatheorem_corollary]
theorem motivicZeta_eq_iterInt (k : ℕ) :
    motivicZeta k = motivicIterInt .zero (zetaWord k) .pos := rfl

/-- **(I1) Empty word**: $I^{\mathfrak{m}}(a_0; \emptyset; a_1) = 1$. -/
@[simp, megatheorem_corollary]
theorem motivicIterInt_nil (a₀ a₁ : LevelTwoLetter) :
    motivicIterInt a₀ [] a₁ = 1 :=
  isCanonical_motivicEulerSumRing.iterInt_nil a₀ a₁

/-- Empty shuffle-regularized motivic Euler sum with shift $0$ equals $1$. -/
@[simp, megatheorem_corollary]
theorem motivicEulerSum_zero_nil : motivicEulerSum 0 [] = 1 := by
  rw [motivicEulerSum_eq_iterInt, eulerWord_zero_nil, motivicIterInt_nil]

/-- Empty shuffle-regularized motivic MZV with shift $0$ equals $1$. -/
@[simp, megatheorem_corollary]
theorem motivicMZV_zero_nil (hk : ∀ c ∈ ([] : List ℕ), 1 ≤ c) :
    motivicMZV 0 [] hk = 1 := by
  rw [motivicMZV_eq_eulerSum, SignedIndex.ofPosList_nil, motivicEulerSum_zero_nil]

/-- $\zeta^{\mathfrak{m}}(0) = 1$. -/
@[simp, megatheorem_corollary]
theorem motivicZeta_zero : motivicZeta 0 = 1 := by
  rw [motivicZeta_eq_iterInt, zetaWord_zero, motivicIterInt_nil]

/-- $\zeta^{\mathfrak{m}}(1) = 0$ under shuffle regularization. -/
@[simp, megatheorem_corollary]
theorem motivicZeta_one : motivicZeta 1 = 0 := by
  rw [motivicZeta_eq_iterInt, zetaWord_of_pos le_rfl, List.replicate_zero]
  exact isCanonical_motivicEulerSumRing.iterInt_replicate_eq_zero 1 .pos le_rfl
    LevelTwoLetter.isLevelOne_pos

/-- **(I2) Trivial path**: $I^{\mathfrak{m}}(a_0; w; a_0) = 0$ for nonempty $w$. -/
@[megatheorem_corollary]
theorem motivicIterInt_self (a₀ : LevelTwoLetter) {w : List LevelTwoLetter} (hw : w ≠ []) :
    motivicIterInt a₀ w a₀ = 0 :=
  isCanonical_motivicEulerSumRing.iterInt_self a₀ w hw

/-- **(I3) Shuffle product** for `PaperLib.MultipleZeta.motivicIterInt`. -/
@[megatheorem_corollary]
theorem motivicIterInt_mul_eq_shuffle (a₀ : LevelTwoLetter) (u v : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) :
    motivicIterInt a₀ u a₁ * motivicIterInt a₀ v a₁ =
      ((List.shuffleWords u v).map (fun w ↦ motivicIterInt a₀ w a₁)).sum :=
  isCanonical_motivicEulerSumRing.iterInt_mul_eq_shuffle a₀ u v a₁

/-- **(I4) Regularization**: $I^{\mathfrak{m}}(0; a^n; 1) = 0$ for $n \ge 1$ and
$a \in \{0, 1\}$. -/
@[megatheorem_corollary]
theorem motivicIterInt_replicate_eq_zero {n : ℕ} (hn : 1 ≤ n) {a : LevelTwoLetter}
    (ha : a.IsLevelOne) :
    motivicIterInt .zero (List.replicate n a) .pos = 0 :=
  isCanonical_motivicEulerSumRing.iterInt_replicate_eq_zero n a hn ha

/-- **(I5) Path reversal** for `PaperLib.MultipleZeta.motivicIterInt`. -/
@[megatheorem_corollary]
theorem motivicIterInt_reverse (a₀ : LevelTwoLetter) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) :
    motivicIterInt a₀ w a₁ = (-1 : ℚ) ^ w.length • motivicIterInt a₁ w.reverse a₀ :=
  isCanonical_motivicEulerSumRing.iterInt_reverse a₀ w a₁

/-- **(I6) Homothety ($\alpha = -1$)** for `PaperLib.MultipleZeta.motivicIterInt`. -/
@[megatheorem_corollary]
theorem motivicIterInt_negate (a₀ : LevelTwoLetter) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) :
    motivicIterInt a₀.negate (LevelTwoLetter.negateWord w) a₁.negate = motivicIterInt a₀ w a₁ :=
  isCanonical_motivicEulerSumRing.iterInt_negate a₀ w a₁

/-- **(I7) Change of variable $t \mapsto 1 - t$** on $\{0, 1\}$ for
`PaperLib.MultipleZeta.motivicIterInt`. -/
@[megatheorem_corollary]
theorem motivicIterInt_oneSub {w : List LevelTwoLetter} (hw : ∀ c ∈ w, c.IsLevelOne) :
    motivicIterInt .zero w .pos =
      motivicIterInt .zero (w.reverse.map LevelTwoLetter.oneSub) .pos :=
  isCanonical_motivicEulerSumRing.iterInt_oneSub w hw

/-- **(I8) Path composition** for `PaperLib.MultipleZeta.motivicIterInt`. -/
@[megatheorem_corollary]
theorem motivicIterInt_path_comp (a b x : LevelTwoLetter) (w : List LevelTwoLetter) :
    motivicIterInt a w b =
      ∑ i ∈ Finset.range (w.length + 1),
        motivicIterInt a (w.take i) x * motivicIterInt x (w.drop i) b :=
  isCanonical_motivicEulerSumRing.iterInt_path_comp a b x w

/-- Endpoint normalization $I^{\mathfrak{m}}(0; w; -1) = I^{\mathfrak{m}}(0; -w; 1)$. -/
@[megatheorem_corollary]
theorem motivicIterInt_zero_neg (w : List LevelTwoLetter) :
    motivicIterInt .zero w .neg = motivicIterInt .zero (LevelTwoLetter.negateWord w) .pos :=
  isCanonical_motivicEulerSumRing.iterInt_zero_neg w

/-- Endpoint normalization $I^{\mathfrak{m}}(1; w; 0) = (-1)^{|w|}
I^{\mathfrak{m}}(0; w^{\mathrm{rev}}; 1)$. -/
@[megatheorem_corollary]
theorem motivicIterInt_pos_zero (w : List LevelTwoLetter) :
    motivicIterInt .pos w .zero =
      (-1 : ℚ) ^ w.length • motivicIterInt .zero w.reverse .pos :=
  isCanonical_motivicEulerSumRing.iterInt_pos_zero w

/-- Endpoint normalization $I^{\mathfrak{m}}(-1; w; 0) = (-1)^{|w|}
I^{\mathfrak{m}}(0; -w^{\mathrm{rev}}; 1)$. -/
@[megatheorem_corollary]
theorem motivicIterInt_neg_zero (w : List LevelTwoLetter) :
    motivicIterInt .neg w .zero =
      (-1 : ℚ) ^ w.length • motivicIterInt .zero (LevelTwoLetter.negateWord w.reverse) .pos :=
  isCanonical_motivicEulerSumRing.iterInt_neg_zero w

/-- Odd-weight antisymmetric vanishing for `PaperLib.MultipleZeta.motivicIterInt`. -/
@[megatheorem_corollary]
theorem motivicIterInt_antisymm_eq_zero {a₀ : LevelTwoLetter} {w : List LevelTwoLetter}
    (hodd : Odd w.length) (hsym : LevelTwoLetter.negateWord w.reverse = w) :
    motivicIterInt a₀ w a₀.negate = 0 :=
  isCanonical_motivicEulerSumRing.iterInt_antisymm_eq_zero hodd hsym

/-- Odd-weight path-reversal cancellation for `PaperLib.MultipleZeta.motivicIterInt`. -/
@[megatheorem_corollary]
theorem motivicIterInt_add_reverse_eq_zero {a₀ a₁ : LevelTwoLetter} {w : List LevelTwoLetter}
    (hodd : Odd w.length) :
    motivicIterInt a₀ w a₁ + motivicIterInt a₁ w.reverse a₀ = 0 :=
  isCanonical_motivicEulerSumRing.iterInt_add_reverse_eq_zero hodd

/-- Odd-weight path-reversal and homothety cancellation for
`PaperLib.MultipleZeta.motivicIterInt`. -/
@[megatheorem_corollary]
theorem motivicIterInt_add_negate_reverse_eq_zero {a₀ a₁ : LevelTwoLetter}
    {w : List LevelTwoLetter} (hodd : Odd w.length) :
    motivicIterInt a₀ w a₁ +
      motivicIterInt a₁.negate (LevelTwoLetter.negateWord w.reverse) a₀.negate = 0 :=
  isCanonical_motivicEulerSumRing.iterInt_add_negate_reverse_eq_zero hodd

/-- Every length-$1$ motivic integral without adjacent opposite nonzero entries vanishes. -/
@[megatheorem_corollary]
theorem motivicIterInt_singleton_eq_zero_of_no_adj_opp {a b c : LevelTwoLetter}
    (h1 : ¬ (a = .pos ∧ b = .neg)) (h2 : ¬ (a = .neg ∧ b = .pos))
    (h3 : ¬ (b = .pos ∧ c = .neg)) (h4 : ¬ (b = .neg ∧ c = .pos)) :
    motivicIterInt a [b] c = 0 :=
  isCanonical_motivicEulerSumRing.iterInt_singleton_eq_zero_of_no_adj_opp h1 h2 h3 h4

/-- Weight membership of `PaperLib.MultipleZeta.motivicIterInt`. -/
@[megatheorem_corollary]
theorem motivicIterInt_mem_weightPiece (a₀ : LevelTwoLetter) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) :
    motivicIterInt a₀ w a₁ ∈ motivicWeightPiece w.length :=
  isCanonical_motivicEulerSumRing.iterInt_mem_weightPiece a₀ w a₁

/-- Weight membership of `PaperLib.MultipleZeta.motivicEulerSum`. -/
@[megatheorem_corollary]
theorem motivicEulerSum_mem_weightPiece (a : ℕ) (s : List SignedIndex) :
    motivicEulerSum a s ∈ motivicWeightPiece (a + SignedIndex.weight s) :=
  isCanonical_motivicEulerSumRing.zeta_mem_weightPiece a s

/-- Weight membership of `PaperLib.MultipleZeta.motivicZeta`. -/
@[megatheorem_corollary]
theorem motivicZeta_mem_weightPiece (k : ℕ) :
    motivicZeta k ∈ motivicWeightPiece k := by
  simpa only [motivicZeta_eq_iterInt, length_zetaWord] using
    motivicIterInt_mem_weightPiece .zero (zetaWord k) .pos

/-- Unramifiedness of level-one motivic iterated integrals. -/
@[megatheorem_corollary]
theorem isUnramified_iterInt_of_levelOne {a₀ : LevelTwoLetter} {w : List LevelTwoLetter}
    {a₁ : LevelTwoLetter} (ha₀ : a₀.IsLevelOne) (hw : ∀ c ∈ w, c.IsLevelOne)
    (ha₁ : a₁.IsLevelOne) :
    IsUnramified w.length (motivicIterInt a₀ w a₁) :=
  isCanonical_motivicEulerSumRing.iterInt_mem_unramifiedPiece_of_levelOne a₀ w a₁ ha₀ hw ha₁

/-- Every motivic MZV $\zeta_a^{\mathfrak{m}}(k_1, \dots, k_d)$ is unramified. -/
@[megatheorem_corollary]
theorem isUnramified_motivicMZV (a : ℕ) (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) :
    IsUnramified (a + SignedIndex.weight (SignedIndex.ofPosList k hk)) (motivicMZV a k hk) :=
  isCanonical_motivicEulerSumRing.zetaNat_mem_unramifiedPiece a k hk

/-- Every motivic Riemann zeta value $\zeta^{\mathfrak{m}}(k)$ is unramified. -/
@[megatheorem_corollary]
theorem isUnramified_motivicZeta (k : ℕ) : IsUnramified k (motivicZeta k) := by
  rw [motivicZeta_eq_iterInt]
  conv_lhs => rw [← length_zetaWord k]
  exact isUnramified_iterInt_of_levelOne LevelTwoLetter.isLevelOne_zero
    (isLevelOne_mem_zetaWord k) LevelTwoLetter.isLevelOne_pos

/-- Unramified elements lie in the ambient weight piece. -/
@[megatheorem_corollary]
theorem mem_weightPiece_of_isUnramified {w : ℕ} {x : MotivicEulerSum}
    (hx : IsUnramified w x) : x ∈ motivicWeightPiece w :=
  isCanonical_motivicEulerSumRing.unramifiedPiece_le_weightPiece w hx

/-- Zero is unramified in every weight. -/
@[megatheorem_corollary]
theorem isUnramified_zero (w : ℕ) : IsUnramified w 0 :=
  Submodule.zero_mem _

/-- Sums of unramified elements of the same weight are unramified. -/
@[megatheorem_corollary]
theorem isUnramified_add {w : ℕ} {x y : MotivicEulerSum} (hx : IsUnramified w x)
    (hy : IsUnramified w y) : IsUnramified w (x + y) :=
  Submodule.add_mem _ hx hy

/-- Differences of unramified elements of the same weight are unramified. -/
@[megatheorem_corollary]
theorem isUnramified_sub {w : ℕ} {x y : MotivicEulerSum} (hx : IsUnramified w x)
    (hy : IsUnramified w y) : IsUnramified w (x - y) :=
  Submodule.sub_mem _ hx hy

/-- Negations of unramified elements are unramified. -/
@[megatheorem_corollary]
theorem isUnramified_neg {w : ℕ} {x : MotivicEulerSum} (hx : IsUnramified w x) :
    IsUnramified w (-x) :=
  Submodule.neg_mem _ hx

/-- Rational scalar multiples of unramified elements are unramified. -/
@[megatheorem_corollary]
theorem isUnramified_smul {w : ℕ} (c : ℚ) {x : MotivicEulerSum} (hx : IsUnramified w x) :
    IsUnramified w (c • x) :=
  Submodule.smul_mem _ c hx

/-- Products of unramified elements respect the weight grading. -/
@[megatheorem_corollary]
theorem isUnramified_mul {w₁ w₂ : ℕ} {x y : MotivicEulerSum} (hx : IsUnramified w₁ x)
    (hy : IsUnramified w₂ y) : IsUnramified (w₁ + w₂) (x * y) :=
  isCanonical_motivicEulerSumRing.mul_mem_unramifiedPiece hx hy

/-- Pure tensors of unramified Lie and motivic factors lie in `unramifiedTensor`. -/
@[megatheorem_corollary]
theorem tmul_mem_unramifiedTensor_of_isUnramified {r w : ℕ} {x y : MotivicEulerSum}
    (hx : IsUnramified r x) (hy : IsUnramified w y) :
    motivicProjLie r x ⊗ₜ[ℚ] y ∈ motivicEulerSumRing.unramifiedTensor r w :=
  motivicEulerSumRing.tmul_mem_unramifiedTensor
    (isCanonical_motivicEulerSumRing.projLie_mem_unramifiedLiePiece r hx) hy

/-- Goncharov's infinitesimal coaction formula for `PaperLib.MultipleZeta.motivicDeriv`. -/
@[megatheorem_corollary]
theorem motivicDeriv_iterInt {r : ℕ} (hr : Odd r) (a₀ : LevelTwoLetter)
    (w : List LevelTwoLetter) (a₁ : LevelTwoLetter) (hle : r ≤ w.length) :
    motivicDeriv r (motivicIterInt a₀ w a₁) =
      motivicEulerSumRing.goncharovCutSum r a₀ w a₁ :=
  isCanonical_motivicEulerSumRing.deriv_iterInt r hr a₀ w a₁ hle

/-- Vanishing of `PaperLib.MultipleZeta.motivicDeriv` below the weight. -/
@[megatheorem_corollary]
theorem motivicDeriv_eq_zero_of_lt {r w : ℕ} (hr : Odd r) (hlt : w < r)
    {x : MotivicEulerSum} (hx : x ∈ motivicWeightPiece w) :
    motivicDeriv r x = 0 :=
  isCanonical_motivicEulerSumRing.deriv_eq_zero_of_lt r w hr hlt x hx

/-- Unramified descent criterion for `motivicEulerSumRing`. -/
@[megatheorem_corollary]
theorem isUnramified_iff_deriv {k : ℕ} {x : MotivicEulerSum}
    (hx : x ∈ motivicWeightPiece k) :
    IsUnramified k x ↔
      motivicDeriv 1 x = 0 ∧
        ∀ r, Odd r → r < k → motivicDeriv r x ∈ motivicEulerSumRing.unramifiedTensor r (k - r) :=
  isCanonical_motivicEulerSumRing.mem_unramifiedPiece_iff k x hx

/-- Brown's rigidity theorem for `motivicEulerSumRing`. -/
@[megatheorem_corollary]
theorem exists_rat_smul_motivicZeta {k : ℕ} (hk : 1 ≤ k) {x : MotivicEulerSum}
    (hx : x ∈ motivicWeightPiece k) (hd1 : motivicDeriv 1 x = 0)
    (hdr : ∀ r, Odd r → r < k → motivicDeriv r x = 0) :
    ∃ c : ℚ, x = c • motivicZeta k :=
  isCanonical_motivicEulerSumRing.exists_rat_smul_riemannZeta k hk x hx hd1 hdr

/-- Period-uniqueness equality criterion for `motivicEulerSumRing`. -/
@[megatheorem_corollary]
theorem eq_of_motivicDeriv_eq_of_period_eq {k : ℕ} (hk : 2 ≤ k) {x y : MotivicEulerSum}
    (hx : x ∈ motivicWeightPiece k) (hy : y ∈ motivicWeightPiece k)
    (hderiv : ∀ r, Odd r → r < k → motivicDeriv r x = motivicDeriv r y)
    (hper : motivicPeriod x = motivicPeriod y) : x = y :=
  isCanonical_motivicEulerSumRing.eq_of_deriv_eq_of_period_eq hk hx hy hderiv hper

/-- $D_1$-vanishing criterion for $\overline{1}$-free compositions in `motivicEulerSumRing`. -/
@[megatheorem_corollary]
theorem motivicDeriv_one_eq_zero_of_not_mem_neg_one {a : ℕ} {s : List SignedIndex}
    (hs : SignedIndex.neg 1 ∉ s) :
    motivicDeriv 1 (motivicEulerSum a s) = 0 :=
  isCanonical_motivicEulerSumRing.deriv_one_zeta_eq_zero hs

/-- $\zeta^{\mathfrak{m}}(\overline{1})$ is ramified in `motivicEulerSumRing`. -/
@[megatheorem_corollary]
theorem not_isUnramified_motivicEulerSum_neg_one :
    ¬ IsUnramified 1 (motivicEulerSum 0 [.neg 1]) :=
  isCanonical_motivicEulerSumRing.not_mem_unramifiedPiece_zeta_neg_one

/-- Real period evaluation of `PaperLib.MultipleZeta.motivicIterInt` on $(0; w; 1)$. -/
@[simp, megatheorem_corollary]
theorem motivicPeriod_iterInt_zero_pos (w : List LevelTwoLetter) :
    motivicPeriod (motivicIterInt .zero w .pos) = levelTwoShuffleReg w :=
  isCanonical_motivicEulerSumRing.period_iterInt w

/-- Real period evaluation of `PaperLib.MultipleZeta.motivicEulerSum`. -/
@[simp, megatheorem_corollary]
theorem motivicPeriod_eulerSum (a : ℕ) (s : List SignedIndex) :
    motivicPeriod (motivicEulerSum a s) = ascEulerSumReg a s := by
  rw [motivicEulerSum_eq_iterInt, motivicPeriod_iterInt_zero_pos, ascEulerSumReg_def]

/-- Real period evaluation of `PaperLib.MultipleZeta.motivicZeta` for $k \ge 2$. -/
@[megatheorem_corollary]
theorem motivicPeriod_zeta {k : ℕ} (hk : 2 ≤ k) :
    motivicPeriod (motivicZeta k) = mzv [k] := by
  rw [motivicZeta_eq_iterInt, motivicPeriod_iterInt_zero_pos, levelTwoShuffleReg_zetaWord hk]

/-- Real period evaluation of `PaperLib.MultipleZeta.motivicZeta` for $k = 1$. -/
@[megatheorem_corollary]
theorem motivicPeriod_zeta_one : motivicPeriod (motivicZeta 1) = 0 := by
  rw [motivicZeta_one, map_zero]

private lemma getLast?_flatten_replicate_ne_pos_one {l : ℕ} (hl : 1 ≤ l) :
    (List.flatten (List.replicate l ([SignedIndex.pos 1, .neg 2]))).getLast? ≠
      some (.pos 1) := by
  induction l with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have ih' := ih (by omega)
      have hne : List.flatten (List.replicate (m + 1) ([SignedIndex.pos 1, .neg 2])) ≠ [] := by
        simp
      rw [List.replicate_succ, List.flatten_cons, List.getLast?_append_of_ne_nil _ hne]
      exact ih'

private lemma isAdmissibleEuler_ofPosList_replicate_three (n : ℕ)
    (hk : ∀ c ∈ List.replicate (n + 1) 3, 1 ≤ c) :
    IsAdmissibleEuler (SignedIndex.ofPosList (List.replicate (n + 1) 3) hk) := by
  induction n with
  | zero =>
    change IsAdmissibleEuler [SignedIndex.ofPos (hk 3 List.mem_cons_self)]
    rw [isAdmissibleEuler_singleton]
    simp [SignedIndex.ofPos_def]
  | succ m ih =>
    have hm : ∀ c ∈ List.replicate (m + 1) 3, 1 ≤ c := fun c hc ↦
      hk c (List.mem_cons_of_mem 3 hc)
    have hne : SignedIndex.ofPosList (List.replicate (m + 1) 3) hm ≠ [] := by
      intro hlen
      have hlen' := congrArg List.length hlen
      simp at hlen'
    have hcons : SignedIndex.ofPosList (List.replicate (m + 1 + 1) 3) hk =
        SignedIndex.ofPos (hk 3 (List.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩)) ::
          SignedIndex.ofPosList (List.replicate (m + 1) 3) hm := rfl
    rw [hcons, isAdmissibleEuler_cons hne]
    exact ih hm

/-- Motivic period matching for Zhao's $(1, \overline{2})$ identity: for every
$\ell \in \mathbb{N}$,
$\mathrm{per}(2^{3\ell} \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_\ell)) =
\mathrm{per}(\zeta^{\mathfrak{m}}(3_\ell))$. -/
@[megatheorem_corollary]
theorem motivicPeriod_zhao_one_neg_two (l : ℕ) :
    motivicPeriod ((2 : ℚ) ^ (3 * l) •
        motivicEulerSum 0 (List.flatten (List.replicate l [.pos 1, .neg 2]))) =
      motivicPeriod (motivicMZV 0 (List.replicate l 3) (fun c hc ↦ by
        rcases List.mem_replicate.mp hc with ⟨_, rfl⟩; decide)) := by
  have hk : ∀ c ∈ List.replicate l 3, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_replicate.mp hc with ⟨_, rfl⟩; decide
  rw [map_smul, Rat.smul_def, Rat.cast_pow, Rat.cast_ofNat, motivicPeriod_eulerSum,
    motivicMZV_eq_eulerSum, motivicPeriod_eulerSum]
  have h8 : ((2 : ℝ) ^ (3 * l)) = (8 : ℝ) ^ l := by
    rw [pow_mul]; norm_num
  rw [h8]
  cases l with
  | zero => simp
  | succ n =>
    have hadm1 : IsAdmissibleEuler (List.flatten (List.replicate (n + 1) [.pos 1, .neg 2])) :=
      (isAdmissibleEuler_iff _).mpr (getLast?_flatten_replicate_ne_pos_one (by omega))
    have hadm2 : IsAdmissibleEuler (SignedIndex.ofPosList (List.replicate (n + 1) 3) hk) :=
      isAdmissibleEuler_ofPosList_replicate_three n hk
    have hasc : ascEulerSum (SignedIndex.ofPosList (List.replicate (n + 1) 3) hk) =
        mzv (List.replicate (n + 1) 3) :=
      ascEulerSum_ofPosList hk fun hne ↦ by
        rcases List.mem_replicate.mp (List.getLast_mem hne) with ⟨_, heq⟩
        omega
    rw [ascEulerSumReg_zero_of_admissible hadm1, ascEulerSumReg_zero_of_admissible hadm2, hasc]
    exact zhao_one_neg_two_eval (n + 1)

end Interface

/-! ### Section 4: Canonical Open Conjecture on Alternating-Parity Permutation Sums -/

section OpenConjectures

/-- Unramifiedness of the even- and odd-depth alternating-parity permutation sums for fixed
$(a, \ell, u, v)$ (Hirose--Sato 2019):
1. $\sum_{\sigma, \tau \in \mathfrak{S}_\ell}
   \zeta_a^{\mathfrak{m}}(u_{\sigma(1)}, v_{\tau(1)}, \dots, u_{\sigma(\ell)}, v_{\tau(\ell)})
   \in \mathcal{H}^1$,
2. $\sum_{\sigma \in \mathfrak{S}_\ell, \tau \in \mathfrak{S}_{\ell-1}}
   \zeta_a^{\mathfrak{m}}(u_{\sigma(1)}, v_{\tau(1)}, \dots, v_{\tau(\ell-1)}, u_{\sigma(\ell)})
   \in \mathcal{H}^1$. -/
@[expose, megatheorem_corollary]
def HiroseSatoUnramifiedConjectureFor (a l : ℕ) (hl : 1 ≤ l)
    (u v : Fin l → SignedIndex) : Prop :=
  IsUnramified (a + (∑ j : Fin l, (u j).abs) + ∑ j : Fin l, (v j).abs)
      (∑ σ : Equiv.Perm (Fin l), ∑ τ : Equiv.Perm (Fin l),
        motivicEulerSum a ((List.ofFn fun j : Fin l ↦ [u (σ j), v (τ j)]).flatten)) ∧
    IsUnramified
      (a + (∑ j : Fin l, (u j).abs) +
        ∑ j : Fin (l - 1), (v (j.castSucc.cast (Nat.sub_add_cancel hl))).abs)
      (∑ σ : Equiv.Perm (Fin l), ∑ τ : Equiv.Perm (Fin (l - 1)),
        motivicEulerSum a
          ((List.ofFn fun j : Fin (l - 1) ↦
              [u (σ (j.castSucc.cast (Nat.sub_add_cancel hl))),
                v ((τ j).castSucc.cast (Nat.sub_add_cancel hl))]).flatten ++
            [u (σ ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩)]))

/-- Definitional unfolding of `PaperLib.MultipleZeta.HiroseSatoUnramifiedConjectureFor`. -/
@[megatheorem_corollary]
theorem hiroseSatoUnramifiedConjectureFor_def (a l : ℕ) (hl : 1 ≤ l)
    (u v : Fin l → SignedIndex) :
    HiroseSatoUnramifiedConjectureFor a l hl u v ↔
      IsUnramified (a + (∑ j : Fin l, (u j).abs) + ∑ j : Fin l, (v j).abs)
          (∑ σ : Equiv.Perm (Fin l), ∑ τ : Equiv.Perm (Fin l),
            motivicEulerSum a ((List.ofFn fun j : Fin l ↦ [u (σ j), v (τ j)]).flatten)) ∧
        IsUnramified
          (a + (∑ j : Fin l, (u j).abs) +
            ∑ j : Fin (l - 1), (v (j.castSucc.cast (Nat.sub_add_cancel hl))).abs)
          (∑ σ : Equiv.Perm (Fin l), ∑ τ : Equiv.Perm (Fin (l - 1)),
            motivicEulerSum a
              ((List.ofFn fun j : Fin (l - 1) ↦
                  [u (σ (j.castSucc.cast (Nat.sub_add_cancel hl))),
                    v ((τ j).castSucc.cast (Nat.sub_add_cancel hl))]).flatten ++
                [u (σ ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩)])) :=
  Iff.rfl

/-- **Hirose--Sato unramified permutation-sum conjecture** (Hirose--Sato 2019): for all
$a \in \mathbb{N}$, $\ell \ge 1$, and tuples $u, v : \mathrm{Fin}\,\ell \to \{1, \overline{2}, 3,
\overline{4}, \dots\}$ with $1 \notin \{u_j\} \cap \{v_j\}$, both the even-depth and odd-depth
permutation sums of $\zeta_a^{\mathfrak{m}}$ are unramified. -/
@[expose, megatheorem_corollary]
def HiroseSatoUnramifiedConjecture : Prop :=
  ∀ (a l : ℕ) (hl : 1 ≤ l) (u v : Fin l → SignedIndex),
    (∀ j, SignedIndex.isAlternatingParity (u j) = true) →
    (∀ j, SignedIndex.isAlternatingParity (v j) = true) →
    ¬ (SignedIndex.pos 1 ∈ Set.range u ∧ SignedIndex.pos 1 ∈ Set.range v) →
    HiroseSatoUnramifiedConjectureFor a l hl u v

/-- Definitional unfolding of `PaperLib.MultipleZeta.HiroseSatoUnramifiedConjecture`. -/
@[megatheorem_corollary]
theorem hiroseSatoUnramifiedConjecture_def :
    HiroseSatoUnramifiedConjecture ↔
      ∀ (a l : ℕ) (hl : 1 ≤ l) (u v : Fin l → SignedIndex),
        (∀ j, SignedIndex.isAlternatingParity (u j) = true) →
        (∀ j, SignedIndex.isAlternatingParity (v j) = true) →
        ¬ (SignedIndex.pos 1 ∈ Set.range u ∧ SignedIndex.pos 1 ∈ Set.range v) →
        HiroseSatoUnramifiedConjectureFor a l hl u v :=
  Iff.rfl

end OpenConjectures

end PaperLib.MultipleZeta
