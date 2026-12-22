module

public import PaperLib.Analysis.Fourier.Modulus
public import PaperLib.Analysis.Fourier.WienerAlgebra

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial

/-!
# Bernstein's Theorem for Hölder Functions, Power Composition, and Even Cosine Series

This module establishes three foundational results in periodic Fourier analysis on `AddCircle T`
(`[Fact (0 < T)]`):

1. **Hölder composition with complex powers on positive ranges**: if `f : AddCircle T → ℝ` is
   continuous, strictly positive everywhere, and $\alpha$-Hölder continuous, then for any
   `s : ℂ` the composition `θ ↦ (f θ : ℂ) ^ s` is $\alpha$-Hölder continuous (both in the
   real-exponent `∀ x y, ...` formulation and in Mathlib's `HolderWith` formulation), proved via
   compactness of `AddCircle T` and the mean-value theorem on `[m, M] ⊂ (0, ∞)`.
2. **Bernstein's Theorem on `AddCircle T`**: if `f : AddCircle T → ℂ` is $\alpha$-Hölder
   continuous with `1 / 2 < α`, then its Fourier series is absolutely summable
   (`AddCircle.HasAbsSummableFourier f`), lies in the Wiener algebra `AddCircle.wienerSubalgebra T`,
   and converges unconditionally (both uniformly and pointwise) to `f`. The proof uses dyadic
   frequency blocks $2^k \le |n| < 2^{k+1}$, the lower bound `TauCeti.one_le_norm_fourier_sub_one`
   at spatial step $T / (6 \cdot 2^k)$, Parseval's identity, and Cauchy–Schwarz.
3. **Even functions and cosine series on `AddCircle (2 * π)`**: even functions satisfy
   `fourierCoeff f (-n) = fourierCoeff f n`, their Fourier coefficients on `AddCircle (2 * π)`
   reduce to cosine integrals over `[0, 2π]`, and absolutely summable Fourier series of even
   continuous functions collapse to unconditionally convergent cosine series indexed by `ℕ`.

## Main declarations

* `AddCircle.exists_lipschitzOnWith_ofReal_cpow`: Lipschitz bound for `t ↦ (t : ℂ) ^ s` on
  `Set.Icc m M` (`0 < m`).
* `AddCircle.exists_norm_ofReal_cpow_sub_le_of_holder`, `AddCircle.holderWith_ofReal_cpow`:
  $\alpha$-Hölder regularity of `θ ↦ (f θ : ℂ) ^ s` for strictly positive $\alpha$-Hölder
  `f : AddCircle T → ℝ`.
* `AddCircle.hasAbsSummableFourier_of_holder`, `AddCircle.hasAbsSummableFourier_of_holderWith`,
  `AddCircle.wienerNorm_le_of_holder`, `AddCircle.hasSum_fourier_of_holder`,
  `AddCircle.hasSum_fourier_of_holderWith`: Bernstein's theorem on `AddCircle T` for `1 / 2 < α`.
* `AddCircle.fourierCoeff_neg_of_even`, `AddCircle.fourierCoeff_eq_integral_cos_of_even`,
  `AddCircle.hasSum_cos_of_even_of_hasAbsSummableFourier`,
  `AddCircle.hasSum_cos_of_even_of_holder`: even Fourier symmetry and cosine series expansion on
  `AddCircle (2 * Real.pi)`.
* `AddCircle.holderWith_two_add_re_fourier_one`,
  `AddCircle.hasSum_cos_two_add_re_fourier_one_cpow`: nontrivial witness combining Hölder power
  composition, Bernstein's theorem, and even cosine series.

## References

* Michael Montoro, *The Hlawka Zeta Function as a Respectable Object*, arXiv:1810.00382 (2018)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal Real Topology

namespace AddCircle

/-! ### 1. Hölder Composition of Complex Powers on Positive Ranges -/

section HolderComposition

private lemma hasDerivAt_ofReal_cpow_const_pos {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t := by
  by_cases hs : s = 0
  · subst hs
    simpa only [Complex.cpow_zero, zero_mul] using hasDerivAt_const t (1 : ℂ)
  · exact hasDerivAt_ofReal_cpow_const ht.ne' hs

/-- On any compact positive interval `Set.Icc m M` (`0 < m`), the map `t ↦ (t : ℂ) ^ s`
(`s : ℂ`) is Lipschitz continuous. -/
theorem exists_lipschitzOnWith_ofReal_cpow {m M : ℝ} (hm : 0 < m) (s : ℂ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t : ℝ ↦ (t : ℂ) ^ s) (Set.Icc m M) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ s * (t : ℂ) ^ (s - 1)) (Set.Icc m M) := by
    refine ContinuousOn.mul continuousOn_const ?_
    intro t ht
    have ht_pos : 0 < t := hm.trans_le ht.1
    exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht_pos.ne')).continuousWithinAt)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let K0 : ℝ≥0 := ⟨max 0 K, le_max_left 0 K⟩
  refine ⟨K0, ?_⟩
  refine (convex_Icc m M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun t ht ↦ (hasDerivAt_ofReal_cpow_const_pos (hm.trans_le ht.1) s).hasDerivWithinAt)
    fun t ht ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hK t ht).trans (le_max_right 0 K)

private lemma exists_pos_range_Icc {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf : Continuous f) (hpos : ∀ θ : AddCircle T, 0 < f θ) :
    ∃ m M : ℝ, 0 < m ∧ ∀ θ : AddCircle T, f θ ∈ Set.Icc m M := by
  obtain ⟨θ_min, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  obtain ⟨θ_max, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  exact ⟨f θ_min, f θ_max, hpos θ_min, fun θ ↦ ⟨hmin (Set.mem_univ θ), hmax (Set.mem_univ θ)⟩⟩

private lemma nonneg_const_of_holder_gen {T : ℝ} [hT : Fact (0 < T)] {E : Type*}
    [NormedAddCommGroup E] {f : AddCircle T → E} {C α : ℝ}
    (hH : ∀ x y : AddCircle T, ‖f x - f y‖ ≤ C * dist x y ^ α) : 0 ≤ C := by
  have hT_pos : 0 < T := hT.out
  have habs : |T / 2| ≤ |T| / 2 := by
    rw [abs_of_pos hT_pos, abs_of_pos (half_pos hT_pos)]
  have hhalf_norm : ‖(↑(T / 2) : AddCircle T)‖ = T / 2 := by
    rw [(norm_coe_eq_abs_iff (p := T) hT_pos.ne').mpr habs, abs_of_pos (half_pos hT_pos)]
  have hdist_pos : 0 < dist (0 : AddCircle T) (↑(T / 2)) := by
    rw [dist_zero_left, hhalf_norm]; exact half_pos hT_pos
  have h0 := (norm_nonneg (f 0 - f ↑(T / 2))).trans (hH 0 ↑(T / 2))
  exact nonneg_of_mul_nonneg_left h0 (Real.rpow_pos_of_pos hdist_pos α)

/-- **Hölder composition with complex powers (real-exponent form)**: if `f : AddCircle T → ℝ`
(`[Fact (0 < T)]`) is continuous, strictly positive everywhere, and satisfies
`|f x - f y| ≤ C * dist x y ^ α` for all `x, y : AddCircle T`, then for any `s : ℂ` the map
`θ ↦ (f θ : ℂ) ^ s` satisfies a Hölder bound `‖(f x : ℂ) ^ s - (f y : ℂ) ^ s‖ ≤ C' * dist x y ^ α`
with `0 ≤ C'`. -/
theorem exists_norm_ofReal_cpow_sub_le_of_holder {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T → ℝ} (hf : Continuous f) (hpos : ∀ θ : AddCircle T, 0 < f θ)
    {C α : ℝ} (hH : ∀ x y : AddCircle T, |f x - f y| ≤ C * dist x y ^ α) (s : ℂ) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ x y : AddCircle T, ‖(f x : ℂ) ^ s - (f y : ℂ) ^ s‖ ≤ C' * dist x y ^ α := by
  obtain ⟨m, M, hm, hmem⟩ := exists_pos_range_Icc hf hpos
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_ofReal_cpow (M := M) hm s
  have hK_dist : ∀ x y : AddCircle T,
      ‖(f x : ℂ) ^ s - (f y : ℂ) ^ s‖ ≤ (K : ℝ) * |f x - f y| := fun x y ↦ by
    simpa only [dist_eq_norm, Real.dist_eq, Real.norm_eq_abs] using
      hK.dist_le_mul (f x) (hmem x) (f y) (hmem y)
  have hC : 0 ≤ C := nonneg_const_of_holder_gen (f := f) fun x y ↦ by
    simpa only [Real.norm_eq_abs] using hH x y
  refine ⟨(K : ℝ) * C, mul_nonneg K.coe_nonneg hC, fun x y ↦ ?_⟩
  calc
    ‖(f x : ℂ) ^ s - (f y : ℂ) ^ s‖ ≤ (K : ℝ) * |f x - f y| := hK_dist x y
    _ ≤ (K : ℝ) * (C * dist x y ^ α) := mul_le_mul_of_nonneg_left (hH x y) K.coe_nonneg
    _ = ((K : ℝ) * C) * dist x y ^ α := by ring

/-- **Hölder composition with complex powers (`HolderWith` form)**: if `f : AddCircle T → ℝ`
(`[Fact (0 < T)]`) satisfies `HolderWith C α f` with `0 < α` and `∀ θ, 0 < f θ`, then for any
`s : ℂ` there exists `C' : ℝ≥0` such that `HolderWith C' α (fun θ ↦ (f θ : ℂ) ^ s)`. -/
theorem holderWith_ofReal_cpow {T : ℝ} [Fact (0 < T)] {C α : ℝ≥0} (hα : 0 < α)
    {f : AddCircle T → ℝ} (hf : HolderWith C α f) (hpos : ∀ θ : AddCircle T, 0 < f θ)
    (s : ℂ) : ∃ C' : ℝ≥0, HolderWith C' α (fun θ : AddCircle T ↦ (f θ : ℂ) ^ s) := by
  obtain ⟨m, M, hm, hmem⟩ := exists_pos_range_Icc (hf.continuous hα) hpos
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_ofReal_cpow (M := M) hm s
  refine ⟨K * C, ?_⟩
  convert (hK.holderOnWith).comp_holderWith hf hmem
  · simp
  · simp
  · rfl

end HolderComposition

/-! ### 2. Bernstein's Absolute Convergence Theorem on `AddCircle T` -/

section BernsteinTheorem

/-- A map `f : AddCircle T → E` satisfying a positive-exponent Hölder estimate
`‖f x - f y‖ ≤ C * dist x y ^ α` (`0 < α`) is continuous. -/
theorem continuous_of_norm_sub_le_mul_dist_rpow {T : ℝ} [Fact (0 < T)] {E : Type*}
    [NormedAddCommGroup E] {f : AddCircle T → E} {C α : ℝ} (hα : 0 < α)
    (hH : ∀ x y : AddCircle T, ‖f x - f y‖ ≤ C * dist x y ^ α) : Continuous f := by
  have hC : 0 ≤ C := nonneg_const_of_holder_gen hH
  rw [continuous_iff_continuousAt]
  intro x
  have hdist : Tendsto (fun y : AddCircle T ↦ dist x y) (𝓝 x) (𝓝 0) := by
    rw [← dist_self x]
    exact continuous_const.dist continuous_id |>.continuousAt
  have hbound : Tendsto (fun y : AddCircle T ↦ C * dist x y ^ α) (𝓝 x) (𝓝 (C * (0 : ℝ) ^ α)) :=
    tendsto_const_nhds.mul (hdist.rpow_const (Or.inr hα.le))
  rw [Real.zero_rpow hα.ne', mul_zero] at hbound
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hbound (Iio_mem_nhds hε)] with y hy
  rw [dist_comm, dist_eq_norm]
  exact (hH x y).trans_lt hy

private def dyadicBlock (k : ℕ) : Finset ℤ :=
  (Finset.Ico (2 ^ k) (2 ^ (k + 1))).image Int.ofNat ∪
    (Finset.Ico (2 ^ k) (2 ^ (k + 1))).image (fun m : ℕ ↦ -(m : ℤ))

private lemma mem_dyadicBlock_iff {k : ℕ} {n : ℤ} :
    n ∈ dyadicBlock k ↔ 2 ^ k ≤ n.natAbs ∧ n.natAbs < 2 ^ (k + 1) := by
  simp only [dyadicBlock, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    · simpa using hm
    · simpa using hm
  · intro hn
    rcases le_or_gt 0 n with hn0 | hn0
    · left
      refine ⟨n.natAbs, hn, ?_⟩
      simp [Int.natAbs_of_nonneg hn0]
    · right
      refine ⟨n.natAbs, hn, ?_⟩
      simp [Int.ofNat_natAbs_of_nonpos hn0.le]

private lemma card_dyadicBlock_le (k : ℕ) : (dyadicBlock k).card ≤ 2 * 2 ^ k := by
  calc
    (dyadicBlock k).card
        ≤ ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).image Int.ofNat).card +
            ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).image (fun m : ℕ ↦ -(m : ℤ))).card :=
          Finset.card_union_le _ _
    _ ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card + (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * 2 ^ k := by rw [Nat.card_Ico]; omega

private lemma dyadicBlock_sum_le {T : ℝ} [hT : Fact (0 < T)] {f : AddCircle T → ℂ} {C α : ℝ}
    (hα : 1 / 2 < α) (hH : ∀ x y : AddCircle T, ‖f x - f y‖ ≤ C * dist x y ^ α) (k : ℕ) :
    ∑ n ∈ dyadicBlock k, ‖fourierCoeff f n‖ ≤
      (Real.sqrt 2 * C * (T / 6) ^ α) * ((2 : ℝ) ^ (1 / 2 - α)) ^ k := by
  have hT_pos : 0 < T := hT.out
  have hC : 0 ≤ C := nonneg_const_of_holder_gen hH
  have hf_cont : Continuous f := continuous_of_norm_sub_le_mul_dist_rpow (by linarith) hH
  set x : ℝ := T / (6 * (2 : ℝ) ^ k)
  have hx_pos : 0 < x := by positivity
  set h : AddCircle T := (x : AddCircle T)
  have hh_norm : ‖h‖ = x := by
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hx_le : |x| ≤ |T| / 2 := by
      rw [abs_of_pos hx_pos, abs_of_pos hT_pos]
      exact div_le_div_of_nonneg_left hT_pos.le (by positivity) (by linarith)
    exact (norm_coe_eq_abs_iff (p := T) hT_pos.ne').mpr hx_le |>.trans (abs_of_pos hx_pos)
  set g : AddCircle T → ℂ := fun t ↦ f (t + h) - f t
  have hg_cont : Continuous g := (hf_cont.comp (continuous_id.add continuous_const)).sub hf_cont
  set gMap : C(AddCircle T, ℂ) := ⟨g, hg_cont⟩
  set G : Lp ℂ 2 (haarAddCircle (T := T)) := ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ gMap
  have hG_coeff (n : ℤ) : fourierCoeff G n = (fourier n h - 1) * fourierCoeff f n := by
    rw [fourierCoeff_toLp]
    have h1 : Integrable (fun t : AddCircle T ↦ f (t + h)) haarAddCircle :=
      (hf_cont.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have h2 : Integrable f haarAddCircle :=
      hf_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hsub : (gMap : AddCircle T → ℂ) = (fun t ↦ f (t + h)) + -f := by
      ext t; simp [gMap, g, sub_eq_add_neg]
    have hneg : fourierCoeff (-f) n = -fourierCoeff f n := by
      simpa using fourierCoeff_const_smul f (-1 : ℂ) n
    rw [hsub, congrFun (fourierCoeff_add h1 h2.neg) n, Pi.add_apply, hneg,
      fourierCoeff_comp_add_right, smul_eq_mul, ← sub_eq_add_neg, sub_one_mul]
  have hG_l2 : ∑' n : ℤ, ‖fourierCoeff G n‖ ^ 2 ≤ (C * x ^ α) ^ 2 := by
    rw [tsum_sq_fourierCoeff G]
    have hae : (fun t : AddCircle T ↦ ‖G t‖ ^ 2) =ᵐ[haarAddCircle]
        (fun t : AddCircle T ↦ ‖g t‖ ^ 2) := by
      filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle gMap] with t ht
      rw [show G t = (ContinuousMap.toAEEqFun haarAddCircle gMap) t from rfl, ht]
      rfl
    rw [integral_congr_ae hae]
    have hpt (t : AddCircle T) : ‖g t‖ ^ 2 ≤ (C * x ^ α) ^ 2 := by
      have hgt : ‖g t‖ ≤ C * x ^ α := by
        calc
          ‖g t‖ = ‖f (t + h) - f t‖ := rfl
          _ ≤ C * dist (t + h) t ^ α := hH (t + h) t
          _ = C * x ^ α := by simp [dist_eq_norm, hh_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) hgt 2
    have hint_g2 : Integrable (fun t : AddCircle T ↦ ‖g t‖ ^ 2) haarAddCircle :=
      (hg_cont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    exact (integral_mono hint_g2 (integrable_const _) hpt).trans_eq (by simp)
  have hblock_sq : ∑ n ∈ dyadicBlock k, ‖fourierCoeff f n‖ ^ 2 ≤ (C * x ^ α) ^ 2 := by
    have hterm_le : ∀ n ∈ dyadicBlock k, ‖fourierCoeff f n‖ ^ 2 ≤ ‖fourierCoeff G n‖ ^ 2 := by
      intro n hn
      rw [mem_dyadicBlock_iff] at hn
      have hn_ne : n ≠ 0 := by
        have : 0 < n.natAbs := lt_of_lt_of_le (by positivity) hn.1
        exact Int.natAbs_ne_zero.mp this.ne'
      have hn_lo : (2 : ℝ) ^ k ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast hn.1
      have hn_hi : |(n : ℝ)| ≤ 2 * (2 : ℝ) ^ k := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        have hlt : n.natAbs ≤ 2 * 2 ^ k := by rw [pow_succ'] at hn; exact hn.2.le
        exact_mod_cast hlt
      have hx₁ : T / (6 * |(n : ℝ)|) ≤ x := by
        dsimp only [x]; gcongr
      have hx₂ : x ≤ T / (3 * |(n : ℝ)|) := by
        dsimp only [x]
        refine div_le_div_of_nonneg_left hT_pos.le (by positivity) (by linarith)
      have hone : 1 ≤ ‖fourier n h - 1‖ :=
        TauCeti.one_le_norm_fourier_sub_one hT_pos hn_ne hx₁ hx₂
      have hmul : ‖fourierCoeff f n‖ ≤ ‖fourierCoeff G n‖ := by
        rw [hG_coeff, norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) hone
      exact pow_le_pow_left₀ (norm_nonneg _) hmul 2
    refine (Finset.sum_le_sum hterm_le).trans ?_
    exact ((hasSum_sq_fourierCoeff G).summable.sum_le_tsum (dyadicBlock k)
      (fun _ _ ↦ sq_nonneg _)).trans hG_l2
  have hcs : (∑ n ∈ dyadicBlock k, ‖fourierCoeff f n‖) ^ 2 ≤
      ((dyadicBlock k).card : ℝ) * ∑ n ∈ dyadicBlock k, ‖fourierCoeff f n‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := dyadicBlock k) (f := fun n ↦ ‖fourierCoeff f n‖)
  have hcs_bd : (∑ n ∈ dyadicBlock k, ‖fourierCoeff f n‖) ^ 2 ≤
      (2 * (2 : ℝ) ^ k) * (C * x ^ α) ^ 2 := by
    refine hcs.trans (mul_le_mul ?_ hblock_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity))
    exact_mod_cast card_dyadicBlock_le k
  have hsqrt : ∑ n ∈ dyadicBlock k, ‖fourierCoeff f n‖ ≤
      Real.sqrt (2 * (2 : ℝ) ^ k) * (C * x ^ α) := by
    have hnonneg : 0 ≤ Real.sqrt (2 * (2 : ℝ) ^ k) * (C * x ^ α) := by positivity
    refine le_of_sq_le_sq ?_ hnonneg
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hcs_bd
  refine hsqrt.trans_eq ?_
  have hsqrt_eq : Real.sqrt (2 * (2 : ℝ) ^ k) =
      Real.sqrt 2 * (2 : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)) := by
    have h2 : Real.sqrt ((2 : ℝ) ^ k) = (2 : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [Real.sqrt_mul (by norm_num), h2]
  have hx_eq : x ^ α = (T / 6) ^ α * (2 : ℝ) ^ (-(k : ℝ) * α) := by
    have hx_split : x = (T / 6) * ((2 : ℝ) ^ k)⁻¹ := by dsimp only [x]; ring
    rw [hx_split, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hpow_comb : (2 : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) * α) =
      ((2 : ℝ) ^ (1 / 2 - α)) ^ k := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hsqrt_eq, hx_eq]
  calc
    Real.sqrt 2 * (2 : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)) *
        (C * ((T / 6) ^ α * (2 : ℝ) ^ (-(k : ℝ) * α)))
        = (Real.sqrt 2 * C * (T / 6) ^ α) *
            ((2 : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) * α)) := by ring
    _ = (Real.sqrt 2 * C * (T / 6) ^ α) * ((2 : ℝ) ^ (1 / 2 - α)) ^ k := by rw [hpow_comb]

/-- **Quantitative Wiener-norm bound in Bernstein's theorem**: if `f : AddCircle T → ℂ`
(`[Fact (0 < T)]`) satisfies `‖f x - f y‖ ≤ C * dist x y ^ α` with `1 / 2 < α`, then
`wienerNorm f ≤ ‖fourierCoeff f 0‖ + (Real.sqrt 2 * C * (T / 6) ^ α) / (1 - (2 : ℝ) ^ (1 / 2 - α))`.
-/
theorem wienerNorm_le_of_holder {T : ℝ} [hT : Fact (0 < T)] {f : AddCircle T → ℂ} {C α : ℝ}
    (hα : 1 / 2 < α) (hH : ∀ x y : AddCircle T, ‖f x - f y‖ ≤ C * dist x y ^ α) :
    HasAbsSummableFourier f ∧
      wienerNorm f ≤
        ‖fourierCoeff f 0‖ +
          (Real.sqrt 2 * C * (T / 6) ^ α) / (1 - (2 : ℝ) ^ (1 / 2 - α)) := by
  have hT_pos : 0 < T := hT.out
  have hC : 0 ≤ C := nonneg_const_of_holder_gen hH
  set A : ℝ := Real.sqrt 2 * C * (T / 6) ^ α
  set r : ℝ := (2 : ℝ) ^ (1 / 2 - α)
  have hA0 : 0 ≤ A := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : HasSum (fun k : ℕ ↦ A * r ^ k) (A / (1 - r)) := by
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left A
  have hfin_bound : ∀ s : Finset ℤ,
      ∑ n ∈ s, ‖fourierCoeff f n‖ ≤ ‖fourierCoeff f 0‖ + A / (1 - r) := by
    intro s
    set K : ℕ := s.sup (fun n ↦ n.natAbs + 1)
    have hsub : s ⊆ insert 0 ((Finset.range K).biUnion dyadicBlock) := by
      intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Finset.mem_insert_self 0 _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ?_)
        refine ⟨Nat.log 2 n.natAbs, Finset.mem_range.2 ?_, mem_dyadicBlock_iff.2 ?_⟩
        · have hlog_le : 2 ^ Nat.log 2 n.natAbs ≤ n.natAbs :=
            Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hn0)
          have hlt_K : n.natAbs < K :=
            lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := fun m ↦ m.natAbs + 1) hn)
          have hk_lt : Nat.log 2 n.natAbs < 2 ^ Nat.log 2 n.natAbs :=
            Nat.lt_pow_self (by norm_num)
          exact lt_trans (lt_of_lt_of_le hk_lt hlog_le) hlt_K
        · exact ⟨Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hn0),
            Nat.lt_pow_succ_log_self (by norm_num) n.natAbs⟩
    have hle1 : ∑ n ∈ s, ‖fourierCoeff f n‖ ≤
        ∑ n ∈ insert 0 ((Finset.range K).biUnion dyadicBlock), ‖fourierCoeff f n‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    have hle2 : ∑ n ∈ insert 0 ((Finset.range K).biUnion dyadicBlock), ‖fourierCoeff f n‖ ≤
        ‖fourierCoeff f 0‖ + ∑ k ∈ Finset.range K, ∑ n ∈ dyadicBlock k, ‖fourierCoeff f n‖ := by
      have hbi : ∑ n ∈ (Finset.range K).biUnion dyadicBlock, ‖fourierCoeff f n‖ ≤
          ∑ k ∈ Finset.range K, ∑ n ∈ dyadicBlock k, ‖fourierCoeff f n‖ := by
        induction K with
        | zero => simp
        | succ m ih =>
          rw [Finset.range_add_one, Finset.biUnion_insert,
            Finset.sum_insert Finset.notMem_range_self]
          have hunion :
              ∑ n ∈ dyadicBlock m ∪ (Finset.range m).biUnion dyadicBlock, ‖fourierCoeff f n‖ ≤
                (∑ n ∈ dyadicBlock m, ‖fourierCoeff f n‖) +
                  ∑ n ∈ (Finset.range m).biUnion dyadicBlock, ‖fourierCoeff f n‖ := by
            have h0 : 0 ≤ ∑ n ∈ dyadicBlock m ∩ (Finset.range m).biUnion dyadicBlock,
                ‖fourierCoeff f n‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            linarith [Finset.sum_union_inter (s₁ := dyadicBlock m)
              (s₂ := (Finset.range m).biUnion dyadicBlock) (f := fun n ↦ ‖fourierCoeff f n‖)]
          linarith
      by_cases h0 : (0 : ℤ) ∈ (Finset.range K).biUnion dyadicBlock
      · rw [Finset.insert_eq_of_mem h0]
        linarith [norm_nonneg (fourierCoeff f 0)]
      · rw [Finset.sum_insert h0]
        linarith
    have hle3 : ∑ k ∈ Finset.range K, ∑ n ∈ dyadicBlock k, ‖fourierCoeff f n‖ ≤ A / (1 - r) := by
      calc
        ∑ k ∈ Finset.range K, ∑ n ∈ dyadicBlock k, ‖fourierCoeff f n‖
            ≤ ∑ k ∈ Finset.range K, A * r ^ k :=
              Finset.sum_le_sum fun k _ ↦ dyadicBlock_sum_le hα hH k
        _ ≤ A / (1 - r) := by
              rw [← hgeom.tsum_eq]
              exact hgeom.summable.sum_le_tsum (Finset.range K) fun k _ ↦ by positivity
    exact hle1.trans (by linarith)
  have hsum : Summable fun n : ℤ ↦ ‖fourierCoeff f n‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_bound
  refine ⟨(hasAbsSummableFourier_iff f).2 hsum, ?_⟩
  rw [wienerNorm_def]
  exact hsum.tsum_le_of_sum_le hfin_bound

/-- **Bernstein's Theorem on `AddCircle T` (real-exponent form)**: if `f : AddCircle T → ℂ`
(`[Fact (0 < T)]`) satisfies `‖f x - f y‖ ≤ C * dist x y ^ α` with `1 / 2 < α`, then `f` has an
absolutely summable Fourier series (`AddCircle.HasAbsSummableFourier f`). -/
theorem hasAbsSummableFourier_of_holder {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ} {C α : ℝ}
    (hα : 1 / 2 < α) (hH : ∀ x y : AddCircle T, ‖f x - f y‖ ≤ C * dist x y ^ α) :
    HasAbsSummableFourier f :=
  (wienerNorm_le_of_holder hα hH).1

/-- **Bernstein's Theorem on `AddCircle T` (`HolderWith` form)**: if `HolderWith C α f` holds on
`AddCircle T` (`[Fact (0 < T)]`) with `(1 / 2 : ℝ) < α`, then `f` has an absolutely summable
Fourier series (`AddCircle.HasAbsSummableFourier f`). -/
theorem hasAbsSummableFourier_of_holderWith {T : ℝ} [Fact (0 < T)] {C α : ℝ≥0}
    (hα : (1 / 2 : ℝ) < α) {f : AddCircle T → ℂ} (hf : HolderWith C α f) :
    HasAbsSummableFourier f :=
  hasAbsSummableFourier_of_holder hα fun x y ↦ by
    simpa only [dist_eq_norm] using hf.dist_le x y

/-- Under the hypotheses of Bernstein's theorem (`1 / 2 < α`), `f` belongs to the Wiener
$\star$-subalgebra `AddCircle.wienerSubalgebra T`. -/
theorem mem_wienerSubalgebra_of_holder {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ} {C α : ℝ}
    (hα : 1 / 2 < α) (hH : ∀ x y : AddCircle T, ‖f x - f y‖ ≤ C * dist x y ^ α) :
    (⟨f, continuous_of_norm_sub_le_mul_dist_rpow (by linarith) hH⟩ : C(AddCircle T, ℂ)) ∈
      wienerSubalgebra T :=
  (mem_wienerSubalgebra_iff _).2 (hasAbsSummableFourier_of_holder hα hH)

/-- **Uniform Fourier series convergence in Bernstein's theorem**: if `f : AddCircle T → ℂ`
satisfies `‖f x - f y‖ ≤ C * dist x y ^ α` with `1 / 2 < α`, then
`n ↦ fourierCoeff f n • fourier n` converges unconditionally in `C(AddCircle T, ℂ)` to `f`. -/
theorem hasSum_fourier_continuousMap_of_holder {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ}
    {C α : ℝ} (hα : 1 / 2 < α) (hH : ∀ x y : AddCircle T, ‖f x - f y‖ ≤ C * dist x y ^ α) :
    HasSum (fun n : ℤ ↦ fourierCoeff f n • fourier n)
      (⟨f, continuous_of_norm_sub_le_mul_dist_rpow (by linarith) hH⟩ : C(AddCircle T, ℂ)) :=
  hasSum_fourier_series_of_summable
    (((hasAbsSummableFourier_iff f).1 (hasAbsSummableFourier_of_holder hα hH)).of_norm)

/-- **Pointwise unconditional convergence in Bernstein's theorem (real-exponent form)**: if
`f : AddCircle T → ℂ` (`[Fact (0 < T)]`) satisfies `‖f x - f y‖ ≤ C * dist x y ^ α` with
`1 / 2 < α`, then `HasSum (fun n : ℤ ↦ fourierCoeff f n • fourier n t) (f t)` for every
`t : AddCircle T`. -/
theorem hasSum_fourier_of_holder {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ} {C α : ℝ}
    (hα : 1 / 2 < α) (hH : ∀ x y : AddCircle T, ‖f x - f y‖ ≤ C * dist x y ^ α)
    (t : AddCircle T) :
    HasSum (fun n : ℤ ↦ fourierCoeff f n • fourier n t) (f t) :=
  hasSum_fourier_series_apply_of_summable
    (f := ⟨f, continuous_of_norm_sub_le_mul_dist_rpow (by linarith) hH⟩)
    (((hasAbsSummableFourier_iff f).1 (hasAbsSummableFourier_of_holder hα hH)).of_norm) t

/-- **Pointwise unconditional convergence in Bernstein's theorem (`HolderWith` form)**: if
`HolderWith C α f` holds on `AddCircle T` (`[Fact (0 < T)]`) with `(1 / 2 : ℝ) < α`, then
`HasSum (fun n : ℤ ↦ fourierCoeff f n • fourier n t) (f t)` for every `t : AddCircle T`. -/
theorem hasSum_fourier_of_holderWith {T : ℝ} [Fact (0 < T)] {C α : ℝ≥0} (hα : (1 / 2 : ℝ) < α)
    {f : AddCircle T → ℂ} (hf : HolderWith C α f) (t : AddCircle T) :
    HasSum (fun n : ℤ ↦ fourierCoeff f n • fourier n t) (f t) :=
  hasSum_fourier_of_holder hα (fun x y ↦ by simpa only [dist_eq_norm] using hf.dist_le x y) t

end BernsteinTheorem

/-! ### 3. Even Functions and Cosine Series on `AddCircle (2 * π)` -/

section EvenCosineSeries

local instance factTwoPiPosBernstein : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- If `f : AddCircle T → E` is even (`∀ x, f (-x) = f x`), then its Fourier coefficients are
symmetric under frequency negation: `fourierCoeff f (-n) = fourierCoeff f n`. -/
theorem fourierCoeff_neg_of_even {T : ℝ} [Fact (0 < T)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : AddCircle T → E} (heven : ∀ x : AddCircle T, f (-x) = f x) (n : ℤ) :
    fourierCoeff f (-n) = fourierCoeff f n := by
  have hcomp : (fun x : AddCircle T ↦ f (-x)) = f := funext heven
  rw [← TauCeti.fourierCoeff_comp_neg f n, hcomp]

private lemma fourier_two_pi_add_neg (n : ℤ) (θ : ℝ) :
    fourier (T := 2 * π) (-n) (θ : AddCircle (2 * π)) +
        fourier (T := 2 * π) n (θ : AddCircle (2 * π)) =
      2 * (Real.cos ((n : ℝ) * θ) : ℂ) := by
  have h1 : 2 * (π : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) / ((2 * π : ℝ) : ℂ) =
      -(((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have h2 : 2 * (π : ℂ) * Complex.I * (n : ℂ) * (θ : ℂ) / ((2 * π : ℝ) : ℂ) =
      (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  rw [fourier_coe_apply, fourier_coe_apply, h1, h2, Complex.ofReal_cos, Complex.cos]
  have hexp : Complex.exp (-(((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
    congr 1; ring
  rw [hexp]
  ring

/-- On `AddCircle (2 * π)`, the `n`-th Fourier coefficient of an even continuous function `f`
equals `(2 * π)⁻¹ * ∫ θ in 0..2 * π, f (θ : AddCircle (2 * π)) * Real.cos (n * θ)`. -/
theorem fourierCoeff_eq_integral_cos_of_even
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : Continuous f)
    (heven : ∀ x : AddCircle (2 * Real.pi), f (-x) = f x) (n : ℤ) :
    fourierCoeff f n =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (θ : AddCircle (2 * Real.pi)) * (Real.cos ((n : ℝ) * θ) : ℂ) := by
  have hf_lift : Continuous fun θ : ℝ ↦ f (θ : AddCircle (2 * π)) :=
    hf.comp (AddCircle.continuous_mk' (2 * π))
  have hi (k : ℤ) : IntervalIntegrable
      (fun θ : ℝ ↦ fourier k (θ : AddCircle (2 * π)) * f (θ : AddCircle (2 * π)))
      volume 0 (2 * π) :=
    (((fourier k).continuous.comp
      (AddCircle.continuous_mk' (2 * π))).mul hf_lift).intervalIntegrable 0 (2 * π)
  have hneg := fourierCoeff_neg_of_even heven n
  have hc1 : fourierCoeff f n = (2 * π : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * π),
        fourier (-n) (θ : AddCircle (2 * π)) * f (θ : AddCircle (2 * π)) := by
    simpa [Complex.real_smul, zero_add] using fourierCoeff_eq_intervalIntegral f n 0
  have hc2 : fourierCoeff f (-n) = (2 * π : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * π),
        fourier n (θ : AddCircle (2 * π)) * f (θ : AddCircle (2 * π)) := by
    simpa [Complex.real_smul, zero_add, neg_neg] using fourierCoeff_eq_intervalIntegral f (-n) 0
  have havg : fourierCoeff f n = (2 : ℂ)⁻¹ * (fourierCoeff f n + fourierCoeff f (-n)) := by
    rw [hneg]; ring
  rw [havg, hc1, hc2, ← mul_add, ← intervalIntegral.integral_add (hi (-n)) (hi n)]
  have hcongr :
      ∫ θ in (0 : ℝ)..(2 * π),
          (fourier (-n) (θ : AddCircle (2 * π)) * f (θ : AddCircle (2 * π)) +
            fourier n (θ : AddCircle (2 * π)) * f (θ : AddCircle (2 * π))) =
        (2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
          f (θ : AddCircle (2 * π)) * (Real.cos ((n : ℝ) * θ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← add_mul, fourier_two_pi_add_neg]
    ring
  rw [hcongr]
  ring

/-- **Cosine series expansion of an even function in the Wiener algebra**: if
`f : AddCircle (2 * π) → ℂ` is even, continuous, and satisfies `HasAbsSummableFourier f`, then for
every `t : ℝ`,
`HasSum (fun q : ℕ ↦ if q = 0 then fourierCoeff f 0 else 2 * fourierCoeff f q * Real.cos (q * t))`
has sum `f (t : AddCircle (2 * π))`. -/
theorem hasSum_cos_of_even_of_hasAbsSummableFourier
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : Continuous f)
    (heven : ∀ x : AddCircle (2 * Real.pi), f (-x) = f x)
    (habs : HasAbsSummableFourier f) (t : ℝ) :
    HasSum
      (fun q : ℕ ↦
        if q = 0 then fourierCoeff f 0 else 2 * fourierCoeff f q * (Real.cos ((q : ℝ) * t) : ℂ))
      (f (t : AddCircle (2 * Real.pi))) := by
  let g : ℤ → ℂ := fun n ↦ fourierCoeff f n * fourier n (t : AddCircle (2 * π))
  have hg_sum : HasSum g (f (t : AddCircle (2 * π))) := by
    have hpt := hasSum_fourier_series_apply_of_summable (f := ⟨f, hf⟩)
      ((hasAbsSummableFourier_iff f).1 habs).of_norm (t : AddCircle (2 * π))
    simpa [g, smul_eq_mul] using hpt
  have hg_summable : Summable g := hg_sum.summable
  have hg_pos : Summable fun q : ℕ ↦ g ((q + 1 : ℕ) : ℤ) :=
    hg_summable.comp_injective fun a b h ↦ by omega
  have hg_neg : Summable fun q : ℕ ↦ g (-((q + 1 : ℕ) : ℤ)) :=
    hg_summable.comp_injective fun a b h ↦ by omega
  have hsum_add : HasSum (fun q : ℕ ↦ g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ)))
      ((∑' q : ℕ, g ((q + 1 : ℕ) : ℤ)) + ∑' q : ℕ, g (-((q + 1 : ℕ) : ℤ))) :=
    hg_pos.hasSum.add hg_neg.hasSum
  have htotal : (∑' q : ℕ, g ((q + 1 : ℕ) : ℤ)) + g 0 +
      (∑' q : ℕ, g (-((q + 1 : ℕ) : ℤ))) = f (t : AddCircle (2 * π)) :=
    (hg_pos.hasSum.of_add_one_of_neg_add_one hg_neg.hasSum).unique hg_sum
  let F : ℕ → ℂ := fun q ↦
    if q = 0 then fourierCoeff f 0 else 2 * fourierCoeff f q * (Real.cos ((q : ℝ) * t) : ℂ)
  have hF0 : F 0 = g 0 := by simp [F, g]
  have hF_succ (q : ℕ) : F (q + 1) = g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ)) := by
    simp only [F, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, g]
    have hev : fourierCoeff f (-((q + 1 : ℕ) : ℤ)) = fourierCoeff f ((q + 1 : ℕ) : ℤ) :=
      fourierCoeff_neg_of_even heven ((q + 1 : ℕ) : ℤ)
    have hcos : fourier (T := 2 * π) (-((q + 1 : ℕ) : ℤ)) (t : AddCircle (2 * π)) +
        fourier (T := 2 * π) ((q + 1 : ℕ) : ℤ) (t : AddCircle (2 * π)) =
        2 * (Real.cos (((q + 1 : ℕ) : ℝ) * t) : ℂ) := by
      simpa using fourier_two_pi_add_neg ((q + 1 : ℕ) : ℤ) t
    rw [hev]
    have hcast2 : (((q + 1 : ℕ) : ℝ) * t) = (((q : ℝ) + 1) * t) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hcast2] at hcos
    have hmul1 : (2 * fourierCoeff f (((q + 1 : ℕ) : ℤ)) *
        (Real.cos (((q : ℝ) + 1) * t) : ℂ)) =
        fourierCoeff f (((q + 1 : ℕ) : ℤ)) * (2 * (Real.cos (((q : ℝ) + 1) * t) : ℂ)) := by
      ring
    rw [show (((q + 1 : ℕ) : ℝ) * t) = (((q : ℝ) + 1) * t) by rw [Nat.cast_add, Nat.cast_one]]
    rw [hmul1, ← hcos]
    ring
  have hsumF := (hasSum_nat_add_iff (f := F) 1).1 (hsum_add.congr_fun fun q ↦ hF_succ q)
  have heq : ((∑' q : ℕ, g ((q + 1 : ℕ) : ℤ)) + ∑' q : ℕ, g (-((q + 1 : ℕ) : ℤ))) +
      ∑ i ∈ Finset.range 1, F i = f (t : AddCircle (2 * π)) := by
    rw [Finset.sum_range_one, hF0, ← htotal]; ring
  rw [heq] at hsumF
  exact hsumF

/-- **Bernstein cosine series theorem for even Hölder functions**: if `f : AddCircle (2 * π) → ℂ`
is even and satisfies `‖f x - f y‖ ≤ C * dist x y ^ α` with `1 / 2 < α`, then its cosine series
converges unconditionally to `f (t : AddCircle (2 * π))` for every `t : ℝ`. -/
theorem hasSum_cos_of_even_of_holder
    {f : AddCircle (2 * Real.pi) → ℂ} {C α : ℝ} (hα : 1 / 2 < α)
    (hH : ∀ x y : AddCircle (2 * Real.pi), ‖f x - f y‖ ≤ C * dist x y ^ α)
    (heven : ∀ x : AddCircle (2 * Real.pi), f (-x) = f x) (t : ℝ) :
    HasSum
      (fun q : ℕ ↦
        if q = 0 then fourierCoeff f 0 else 2 * fourierCoeff f q * (Real.cos ((q : ℝ) * t) : ℂ))
      (f (t : AddCircle (2 * Real.pi))) :=
  hasSum_cos_of_even_of_hasAbsSummableFourier
    (continuous_of_norm_sub_le_mul_dist_rpow (by linarith) hH) heven
    (hasAbsSummableFourier_of_holder hα hH) t

end EvenCosineSeries

/-! ### 4. Nontrivial Witness on `AddCircle (2 * π)` -/

section Witness

local instance factTwoPiPosBernsteinWitness : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma norm_fourier_one_two_pi_sub_le (x y : AddCircle (2 * Real.pi)) :
    ‖fourier (T := 2 * Real.pi) 1 x - fourier (T := 2 * Real.pi) 1 y‖ ≤ dist x y := by
  have h1 : fourier (T := 2 * Real.pi) 1 x - fourier (T := 2 * Real.pi) 1 y =
      fourier (T := 2 * Real.pi) 1 y * (fourier (T := 2 * Real.pi) 1 (x - y) - 1) := by
    rw [mul_sub, mul_one, ← TauCeti.fourier_apply_add, add_sub_cancel]
  rw [h1, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  have hbd := TauCeti.norm_fourier_sub_one_le (T := 2 * Real.pi) 1 (x - y)
  have hnorm : ‖(2 * Real.pi * Complex.I * (1 : ℤ) / ((2 * Real.pi : ℝ) : ℂ) : ℂ)‖ = 1 := by
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    have hsimp :
        (2 * Real.pi * Complex.I * (1 : ℤ) / ((2 * Real.pi : ℝ) : ℂ) : ℂ) = Complex.I := by
      push_cast; field_simp [hpi]
    rw [hsimp, Complex.norm_I]
  exact hbd.trans_eq (by rw [hnorm, one_mul, ← dist_eq_norm])

/-- The smooth positive even function `θ ↦ 2 + (fourier 1 θ).re` on `AddCircle (2 * π)` is
`1`-Lipschitz (`HolderWith 1 1`). -/
theorem holderWith_two_add_re_fourier_one :
    HolderWith 1 1 (fun θ : AddCircle (2 * Real.pi) ↦ 2 + (fourier 1 θ).re) := by
  rw [holderWith_one]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  have hre : 2 + (fourier (T := 2 * Real.pi) 1 x).re -
      (2 + (fourier (T := 2 * Real.pi) 1 y).re) =
      (fourier (T := 2 * Real.pi) 1 x - fourier (T := 2 * Real.pi) 1 y).re := by
    simp
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans (norm_fourier_one_two_pi_sub_le x y)

/-- For every `s : ℂ`, `θ ↦ ((2 + (fourier 1 θ).re : ℝ) : ℂ) ^ s` on `AddCircle (2 * π)`
is strictly positive-based, even, Hölder continuous of exponent `1`, has absolutely summable Fourier
series, and equals its unconditionally convergent cosine series at every angle `t : ℝ`. -/
theorem hasSum_cos_two_add_re_fourier_one_cpow (s : ℂ) (t : ℝ) :
    HasSum
      (fun q : ℕ ↦
        if q = 0 then
          fourierCoeff (fun θ : AddCircle (2 * Real.pi) ↦ ((2 + (fourier 1 θ).re : ℝ) : ℂ) ^ s) 0
        else
          2 * fourierCoeff
            (fun θ : AddCircle (2 * Real.pi) ↦ ((2 + (fourier 1 θ).re : ℝ) : ℂ) ^ s) q *
            (Real.cos ((q : ℝ) * t) : ℂ))
      (((2 + (fourier (T := 2 * Real.pi) 1 (t : AddCircle (2 * Real.pi))).re : ℝ) : ℂ) ^ s) := by
  have hpos : ∀ θ : AddCircle (2 * Real.pi), 0 < 2 + (fourier 1 θ).re := fun θ ↦ by
    have hnorm : ‖fourier (T := 2 * Real.pi) 1 θ‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
    have hle : |(fourier (T := 2 * Real.pi) 1 θ).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq hnorm
    linarith [(abs_le.1 hle).1]
  obtain ⟨C', hC'⟩ := holderWith_ofReal_cpow (zero_lt_one)
    holderWith_two_add_re_fourier_one hpos s
  have heven : ∀ θ : AddCircle (2 * Real.pi),
      ((2 + (fourier 1 (-θ)).re : ℝ) : ℂ) ^ s = ((2 + (fourier 1 θ).re : ℝ) : ℂ) ^ s := fun θ ↦ by
    have hneg : fourier (T := 2 * Real.pi) 1 (-θ) =
        (starRingEnd ℂ) (fourier (T := 2 * Real.pi) 1 θ) := by
      have h1 : fourier (T := 2 * Real.pi) (-1) θ =
          (starRingEnd ℂ) (fourier (T := 2 * Real.pi) 1 θ) := fourier_neg
      have h2 : fourier (T := 2 * Real.pi) 1 (-θ) = fourier (T := 2 * Real.pi) (-1) θ := by
        simp only [fourier_apply, one_zsmul, neg_smul]
      exact h2.trans h1
    rw [hneg, Complex.conj_re]
  have habs := hasAbsSummableFourier_of_holderWith (by norm_num : (1 / 2 : ℝ) < (1 : ℝ≥0)) hC'
  exact hasSum_cos_of_even_of_hasAbsSummableFourier (hC'.continuous zero_lt_one) heven habs t

end Witness

end AddCircle
