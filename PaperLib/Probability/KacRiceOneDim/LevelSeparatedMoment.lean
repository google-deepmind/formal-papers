module

public import PaperLib.Probability.KacRiceOneDim.LevelSecondDensity

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# One-Dimensional Arbitrary-Level Separated-Interval Second-Moment Formulas

Reusable foundations in Lean with standard axioms for the separated-interval product crossing
expectation (Step A) at an arbitrary threshold level `u : ℝ` under `C¹` sample-path and `C²`
covariance regularity, publicly re-exporting
`PaperLib.Probability.KacRiceOneDim.LevelSecondDensity`:
1. **Separated-interval upcrossing product expectation**:
   `lintegral_ncard_upcrossing_mul_Icc_disjoint_eq` on disjoint compact subintervals `[a₁, b₁]`
   and `[a₂, b₂]` of `[a, b]`.
2. **Separated-interval total level-crossing product expectation**:
   `lintegral_ncard_levelSet_mul_Icc_disjoint_eq` on disjoint compact subintervals `[a₁, b₁]`
   and `[a₂, b₂]` of `[a, b]`.

## Main declarations

- `ProbabilityTheory`: `lintegral_ncard_upcrossing_mul_Icc_disjoint_eq`,
  `lintegral_ncard_levelSet_mul_Icc_disjoint_eq`

## References

* Shivang Rawat, Flaviano Morone, David J. Heeger, Stefano Martiniani, *Exact Variance and Fano
  Factor for Arbitrary Level Crossings in Stationary Gaussian Processes*, arXiv:2605.25278
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### Step A: Separated-Interval Product Expectation (`C¹` Sample Paths) -/

section SeparatedSecondMoment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℝ → Ω → ℝ}
  {r : ℝ → ℝ → ℝ} {U : Set ℝ}

private lemma tendsto_dyadic_riemann_sum_2d_lvl {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂))
    {q : ℕ → ℕ → ℕ → ℝ}
    (hq : ∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ j < 2 ^ p, ∀ k < 2 ^ p,
      |q p j k - g (Real.dyadicGridPoint a₁ b₁ p j, Real.dyadicGridPoint a₂ b₂ p k)| < ε) :
    Tendsto (fun p : ℕ ↦ ∑ j ∈ Finset.range (2 ^ p), ∑ k ∈ Finset.range (2 ^ p),
      ((b₁ - a₁) / (2 ^ p : ℝ)) * ((b₂ - a₂) / (2 ^ p : ℝ)) * q p j k)
      atTop (𝓝 (∫ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, g x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let L₁ := b₁ - a₁; let L₂ := b₂ - a₂
  have hL₁ : 0 < L₁ := sub_pos.2 h₁; have hL₂ : 0 < L₂ := sub_pos.2 h₂
  let ε₁ := ε / (2 * (L₁ * L₂)); have hε₁ : 0 < ε₁ := by positivity
  let K := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg) ε₁ hε₁
  have hmax_pos : 0 < max L₁ L₂ := lt_max_of_lt_left hL₁
  obtain ⟨p₀, hp₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hmax_pos)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨p₁, hp₁⟩ := hq ε₁ hε₁
  refine ⟨max p₀ p₁, fun p hp ↦ ?_⟩
  let s₁ := L₁ / (2 ^ p : ℝ); let s₂ := L₂ / (2 ^ p : ℝ)
  have hs₁_pos : 0 < s₁ := div_pos hL₁ (by positivity)
  have hs₂_pos : 0 < s₂ := div_pos hL₂ (by positivity)
  have hmax_lt : max L₁ L₂ / (2 ^ p : ℝ) < δ := by
    have hpow : (2 ^ p₀ : ℝ) ≤ (2 ^ p : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) ((le_max_left _ _).trans hp)
    have hle := div_le_div_of_nonneg_left hmax_pos.le (by positivity : (0 : ℝ) < 2 ^ p₀) hpow
    have hm := (mul_lt_mul_of_pos_left hp₀ hmax_pos).trans_eq (mul_div_cancel₀ δ hmax_pos.ne')
    exact hle.trans_lt (by simpa [one_div_pow, div_eq_mul_inv] using hm)
  have hs₁_lt : s₁ < δ :=
    (div_le_div_of_nonneg_right (le_max_left L₁ L₂) (by positivity)).trans_lt hmax_lt
  have hs₂_lt : s₂ < δ :=
    (div_le_div_of_nonneg_right (le_max_right L₁ L₂) (by positivity)).trans_lt hmax_lt
  let R_oc : ℕ → ℕ → Set (ℝ × ℝ) := fun j k ↦
    Set.Ioc (Real.dyadicGridPoint a₁ b₁ p j) (Real.dyadicGridPoint a₁ b₁ p (j + 1)) ×ˢ
      Set.Ioc (Real.dyadicGridPoint a₂ b₂ p k) (Real.dyadicGridPoint a₂ b₂ p (k + 1))
  have hpart : Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ =
      ⋃ x ∈ Finset.range (2 ^ p) ×ˢ Finset.range (2 ^ p), R_oc x.1 x.2 := by
    have h1d : ∀ {u v : ℝ} (huv : u < v), Set.Ioc u v =
        ⋃ j ∈ Finset.range (2 ^ p),
          Set.Ioc (Real.dyadicGridPoint u v p j) (Real.dyadicGridPoint u v p (j + 1)) := by
      intro u v huv
      have hcov : ∀ n : ℕ, Set.Ioc (Real.dyadicGridPoint u v p 0) (Real.dyadicGridPoint u v p n) =
          ⋃ j ∈ Finset.range n,
            Set.Ioc (Real.dyadicGridPoint u v p j) (Real.dyadicGridPoint u v p (j + 1)) :=
        fun n ↦ by
          induction n with
          | zero => simp [Real.dyadicGridPoint_zero]
          | succ n ih =>
            have hsplit : (⋃ j ∈ Finset.range (n + 1),
                Set.Ioc (Real.dyadicGridPoint u v p j) (Real.dyadicGridPoint u v p (j + 1))) =
                (⋃ j ∈ Finset.range n,
                  Set.Ioc (Real.dyadicGridPoint u v p j) (Real.dyadicGridPoint u v p (j + 1))) ∪
                  Set.Ioc (Real.dyadicGridPoint u v p n) (Real.dyadicGridPoint u v p (n + 1)) := by
              ext z; simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
              exact ⟨fun ⟨i, hi, hz⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.1 hi).elim
                  (fun hlt ↦ Or.inl ⟨i, hlt, hz⟩) (fun h ↦ h ▸ Or.inr hz),
                fun h ↦ h.elim (fun ⟨i, hi, hz⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hz⟩)
                  (fun hz ↦ ⟨n, Nat.lt_succ_self n, hz⟩)⟩
            rw [hsplit, ← ih]
            exact (Set.Ioc_union_Ioc_eq_Ioc
              ((Real.dyadicGridPoint_strictMono huv p).monotone (Nat.zero_le n))
              (Real.dyadicGridPoint_strictMono huv p (Nat.lt_succ_self n)).le).symm
      simpa [Real.dyadicGridPoint_zero, Real.dyadicGridPoint_pow_two] using hcov (2 ^ p)
    ext ⟨u, v⟩
    simp only [Set.mem_prod, h1d h₁, h1d h₂, Set.mem_iUnion, Finset.mem_range, Finset.mem_product,
      Prod.exists, R_oc]; tauto
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.range (2 ^ p) ×ˢ Finset.range (2 ^ p)) : Set (ℕ × ℕ)) (fun x ↦ R_oc x.1 x.2) := by
    rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ hne; change Disjoint (R_oc j₁ k₁) (R_oc j₂ k₂)
    rw [Set.disjoint_prod]
    by_cases hj : j₁ = j₂
    · subst hj; right; rw [Set.disjoint_iff]; rintro t ⟨ht1, ht2⟩
      rcases lt_or_gt_of_ne (fun hk ↦ hne (Prod.ext rfl hk)) with hlt | hgt
      · linarith [ht1.2, ht2.1, (Real.dyadicGridPoint_strictMono h₂ p).monotone hlt]
      · linarith [ht2.2, ht1.1, (Real.dyadicGridPoint_strictMono h₂ p).monotone hgt]
    · left; rw [Set.disjoint_iff]; rintro s ⟨hs1, hs2⟩
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · linarith [hs1.2, hs2.1, (Real.dyadicGridPoint_strictMono h₁ p).monotone hlt]
      · linarith [hs2.2, hs1.1, (Real.dyadicGridPoint_strictMono h₁ p).monotone hgt]
  have hint_K : IntegrableOn g K volume :=
    hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hR_sub : ∀ j < 2 ^ p, ∀ k < 2 ^ p, R_oc j k ⊆ K := fun j hj k hk ↦
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self).trans (Set.prod_mono
      (Set.Icc_subset_Icc (Real.dyadicGridPoint_mem_Icc h₁.le p (by omega)).1
        (Real.dyadicGridPoint_mem_Icc h₁.le p (by omega)).2)
      (Set.Icc_subset_Icc (Real.dyadicGridPoint_mem_Icc h₂.le p (by omega)).1
        (Real.dyadicGridPoint_mem_Icc h₂.le p (by omega)).2))
  have hrest_box : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) =
      volume.restrict K := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      restrict_Ioc_eq_restrict_Icc, restrict_Ioc_eq_restrict_Icc]
  have hint_eq : ∫ x in K, g x = ∑ j ∈ Finset.range (2 ^ p), ∑ k ∈ Finset.range (2 ^ p),
      ∫ x in R_oc j k, g x := by
    rw [← hrest_box, hpart,
      integral_biUnion_finset (Finset.range (2 ^ p) ×ˢ Finset.range (2 ^ p))
        (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc) hdisj
        (fun x hx ↦ hint_K.mono_set (hR_sub x.1 (Finset.mem_range.1 (Finset.mem_product.1 hx).1)
          x.2 (Finset.mem_range.1 (Finset.mem_product.1 hx).2))),
      Finset.sum_product]
  rw [Real.dist_eq, hint_eq, ← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (2 ^ p), ∀ k ∈ Finset.range (2 ^ p),
      |s₁ * s₂ * q p j k - ∫ x in R_oc j k, g x| < 2 * (s₁ * s₂) * ε₁ := fun j hj k hk ↦ by
    have hj_lt := Finset.mem_range.1 hj; have hk_lt := Finset.mem_range.1 hk
    let x₀ := (Real.dyadicGridPoint a₁ b₁ p j, Real.dyadicGridPoint a₂ b₂ p k)
    have hx₀_K : x₀ ∈ K := ⟨Real.dyadicGridPoint_mem_Icc h₁.le p (by omega),
      Real.dyadicGridPoint_mem_Icc h₂.le p (by omega)⟩
    have hsub1 := Real.dyadicGridPoint_sub a₁ b₁ p j
    have hsub2 := Real.dyadicGridPoint_sub a₂ b₂ p k
    have hvol_R : volume (R_oc j k) = ENNReal.ofReal (s₁ * s₂) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, hsub1,
        hsub2, ENNReal.ofReal_mul hs₁_pos.le]
    have hvol_toReal : (volume (R_oc j k)).toReal = s₁ * s₂ := by
      rw [hvol_R, ENNReal.toReal_ofReal (mul_nonneg hs₁_pos.le hs₂_pos.le)]
    have hsub_int : s₁ * s₂ * g x₀ - ∫ x in R_oc j k, g x = ∫ x in R_oc j k, (g x₀ - g x) := by
      rw [integral_sub (integrableOn_const (by rw [hvol_R]; exact ENNReal.ofReal_ne_top))
          (hint_K.mono_set (hR_sub j hj_lt k hk_lt)),
        setIntegral_const, Measure.real_def, hvol_toReal, smul_eq_mul]
    have hdiff_le : |∫ x in R_oc j k, (g x₀ - g x)| ≤ s₁ * s₂ * ε₁ := by
      rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := ε₁)
        (by rw [hvol_R]; exact ENNReal.ofReal_lt_top) fun x hx ↦ ?_).trans_eq
        (by rw [Measure.real_def, hvol_toReal, mul_comm])
      refine (huc x₀ hx₀_K x (hR_sub j hj_lt k hk_lt hx) ?_).le
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (by linarith [hx.1.1]), abs_of_nonpos (by linarith [hx.2.1])]
      exact ⟨by linarith [hx.1.2, hsub1, hs₁_lt], by linarith [hx.2.2, hsub2, hs₂_lt]⟩
    have hq_err := mul_lt_mul_of_pos_left
      (hp₁ p ((le_max_right _ _).trans hp) j hj_lt k hk_lt) (mul_pos hs₁_pos hs₂_pos)
    have htri : |s₁ * s₂ * q p j k - ∫ x in R_oc j k, g x| ≤
        s₁ * s₂ * |q p j k - g x₀| + |∫ x in R_oc j k, (g x₀ - g x)| :=
      calc |s₁ * s₂ * q p j k - ∫ x in R_oc j k, g x|
          = |(s₁ * s₂) * (q p j k - g x₀) + (s₁ * s₂ * g x₀ - ∫ x in R_oc j k, g x)| := by ring_nf
        _ ≤ |(s₁ * s₂) * (q p j k - g x₀)| + |s₁ * s₂ * g x₀ - ∫ x in R_oc j k, g x| :=
            abs_add_le _ _
        _ = s₁ * s₂ * |q p j k - g x₀| + |∫ x in R_oc j k, (g x₀ - g x)| := by
            rw [abs_mul, abs_of_pos (mul_pos hs₁_pos hs₂_pos), hsub_int]
    linarith
  have houter_sum : |∑ j ∈ Finset.range (2 ^ p), ∑ k ∈ Finset.range (2 ^ p),
      (s₁ * s₂ * q p j k - ∫ x in R_oc j k, g x)| <
      ∑ _j ∈ Finset.range (2 ^ p), ∑ _k ∈ Finset.range (2 ^ p), 2 * (s₁ * s₂) * ε₁ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt
      (Finset.sum_lt_sum_of_nonempty (by simp) fun j hj ↦ ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt
      (Finset.sum_lt_sum_of_nonempty (by simp) fun k hk ↦ hterm j hj k hk)
  refine houter_sum.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  dsimp [s₁, s₂, ε₁]; field_simp [hL₁.ne', hL₂.ne', (by positivity : (2 : ℝ) ^ p ≠ 0)]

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

private lemma separated_second_moment_lvl {a b a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ b)
    (ha₂ : a ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ b)
    (hdisj : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂))
    (u : ℝ) (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    {count : ℝ → ℝ → (ℝ → ℝ) → ℕ} {dens : ℝ → ℝ → ℝ}
    {dyad : ℝ → ℝ → ℕ → (ℝ → ℝ) → ℕ}
    {pairEv : ℝ → ℝ → ℝ → ℝ → Ω → Prop}
    (hcount_eq : ∀ {lo : ℝ} {f : ℝ → ℝ}, f lo ≠ u → count lo lo f = 0)
    (hcount_meas : ∀ lo hi p, AEMeasurable (fun ω ↦ dyad lo hi p (Y · ω)) P)
    (hdyad_mono : ∀ lo hi (f : ℝ → ℝ),
      (∀ q j, j ≤ 2 ^ q → f (Real.dyadicGridPoint lo hi q j) ≠ u) →
        Monotone (fun p ↦ dyad lo hi p f))
    (hdyad_tend : ∀ {lo hi : ℝ}, lo < hi → ∀ {f : ℝ → ℝ},
      ContinuousOn f (Set.Icc lo hi) →
      (∀ t ∈ Set.Icc lo hi, f t = u → deriv f t ≠ 0) →
      (∀ q j, j ≤ 2 ^ q → f (Real.dyadicGridPoint lo hi q j) ≠ u) →
      ∃ p₀, ∀ p ≥ p₀, dyad lo hi p f = count lo hi f)
    (hpair_null : ∀ {lo₁ hi₁ lo₂ hi₂ : ℝ} (p j k : ℕ),
      NullMeasurableSet {ω | pairEv (Real.dyadicGridPoint lo₁ hi₁ p j)
        (Real.dyadicGridPoint lo₂ hi₂ p k) ((hi₁ - lo₁) / (2 ^ p : ℝ))
        ((hi₂ - lo₂) / (2 ^ p : ℝ)) ω} P)
    (hdyad_sum : ∀ {lo₁ hi₁ lo₂ hi₂ : ℝ}, lo₁ < hi₁ → lo₂ < hi₂ → ∀ (p : ℕ) (ω : Ω),
      ((dyad lo₁ hi₁ p (Y · ω) * dyad lo₂ hi₂ p (Y · ω) : ℕ) : ℝ≥0∞) =
        ∑ j ∈ Finset.range (2 ^ p), ∑ k ∈ Finset.range (2 ^ p),
          {ω | pairEv (Real.dyadicGridPoint lo₁ hi₁ p j) (Real.dyadicGridPoint lo₂ hi₂ p k)
            ((hi₁ - lo₁) / (2 ^ p : ℝ)) ((hi₂ - lo₂) / (2 ^ p : ℝ)) ω}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) ω)
    (hdens_nn : ∀ s t, 0 ≤ dens s t)
    (hdens_cont : ContinuousOn (Function.uncurry dens)
      {p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2})
    (hq_unif : a₁ < b₁ → a₂ < b₂ → ∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ j < 2 ^ p, ∀ k < 2 ^ p,
      |(((b₁ - a₁) / (2 ^ p : ℝ)) * ((b₂ - a₂) / (2 ^ p : ℝ)))⁻¹ *
          (P {ω | pairEv (Real.dyadicGridPoint a₁ b₁ p j) (Real.dyadicGridPoint a₂ b₂ p k)
            ((b₁ - a₁) / (2 ^ p : ℝ)) ((b₂ - a₂) / (2 ^ p : ℝ)) ω}).toReal -
        dens (Real.dyadicGridPoint a₁ b₁ p j) (Real.dyadicGridPoint a₂ b₂ p k)| < ε) :
    ∫⁻ ω, ((count a₁ b₁ (Y · ω) * count a₂ b₂ (Y · ω) : ℕ) : ℝ≥0∞) ∂P =
      ∫⁻ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, ENNReal.ofReal (dens x.1 x.2) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hab : a ≤ b := ha₁.trans (hab₁.trans hb₁)
  have hgauss : ∀ t ∈ Set.Icc a b, HasGaussianLaw (Y t) P := fun t _ ↦ hY.hasGaussianLaw_eval t
  have hvar := exists_var_lower_bound_lvl2 hab hY hmean hr hU hab_U hcov_reg hdet
  rcases hab₁.eq_or_lt with rfl | hab₁_lt
  · have hae := ae_no_tangential_and_ne_level_countable_Icc hab u hU hab_U hpath hgauss hvar
      (Set.countable_singleton a₁) (Set.singleton_subset_iff.2 ⟨ha₁, hb₁⟩)
    have hlhs : ∫⁻ ω, ((count a₁ a₁ (Y · ω) * count a₂ b₂ (Y · ω) : ℕ) : ℝ≥0∞) ∂P = 0 := by
      rw [lintegral_congr_ae (hae.mono fun ω hω ↦ by
        rw [hcount_eq (hω.2 a₁ rfl), zero_mul, Nat.cast_zero]), lintegral_zero]
    have hvol0 : volume (Set.Icc a₁ a₁ ×ˢ Set.Icc a₂ b₂ : Set (ℝ × ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Set.Icc_self, Real.volume_singleton, zero_mul]
    rw [hlhs, Measure.restrict_eq_zero.2 hvol0, lintegral_zero_measure]
  rcases hab₂.eq_or_lt with rfl | hab₂_lt
  · have hae := ae_no_tangential_and_ne_level_countable_Icc hab u hU hab_U hpath hgauss hvar
      (Set.countable_singleton a₂) (Set.singleton_subset_iff.2 ⟨ha₂, hb₂⟩)
    have hlhs : ∫⁻ ω, ((count a₁ b₁ (Y · ω) * count a₂ a₂ (Y · ω) : ℕ) : ℝ≥0∞) ∂P = 0 := by
      rw [lintegral_congr_ae (hae.mono fun ω hω ↦ by
        rw [hcount_eq (hω.2 a₂ rfl), mul_zero, Nat.cast_zero]), lintegral_zero]
    have hvol0 : volume (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ a₂ : Set (ℝ × ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Set.Icc_self, Real.volume_singleton, mul_zero]
    rw [hlhs, Measure.restrict_eq_zero.2 hvol0, lintegral_zero_measure]
  let D₁ : Set ℝ := ⋃ p : ℕ, (fun j ↦ Real.dyadicGridPoint a₁ b₁ p j) '' {j | j ≤ 2 ^ p}
  let D₂ : Set ℝ := ⋃ p : ℕ, (fun k ↦ Real.dyadicGridPoint a₂ b₂ p k) '' {k | k ≤ 2 ^ p}
  have hD_cnt : (D₁ ∪ D₂).Countable :=
    (Set.countable_iUnion fun p ↦ ((Set.finite_le_nat (2 ^ p)).countable).image _).union
      (Set.countable_iUnion fun p ↦ ((Set.finite_le_nat (2 ^ p)).countable).image _)
  have hD_sub : D₁ ∪ D₂ ⊆ Set.Icc a b := Set.union_subset
    (Set.iUnion_subset fun p ↦ by
      rintro _ ⟨j, hj, rfl⟩
      exact Set.Icc_subset_Icc ha₁ hb₁ (Real.dyadicGridPoint_mem_Icc hab₁ p hj))
    (Set.iUnion_subset fun p ↦ by
      rintro _ ⟨k, hk, rfl⟩
      exact Set.Icc_subset_Icc ha₂ hb₂ (Real.dyadicGridPoint_mem_Icc hab₂ p hk))
  have hae := ae_no_tangential_and_ne_level_countable_Icc hab u hU hab_U hpath hgauss hvar
    hD_cnt hD_sub
  let S_prod : ℕ → Ω → ℝ≥0∞ := fun p ω ↦ ((dyad a₁ b₁ p (Y · ω) * dyad a₂ b₂ p (Y · ω) : ℕ) : ℝ≥0∞)
  have hS_meas : ∀ p, AEMeasurable (S_prod p) P := fun p ↦
    (by fun_prop : Measurable fun n : ℕ ↦ (n : ℝ≥0∞)).comp_aemeasurable
      ((hcount_meas a₁ b₁ p).mul (hcount_meas a₂ b₂ p))
  have hS_mono : ∀ᵐ ω ∂P, Monotone fun p ↦ S_prod p ω := hae.mono fun ω ⟨_, hgrid⟩ ↦
    monotone_nat_of_le_succ fun p ↦ Nat.cast_le.2 (Nat.mul_le_mul
      (hdyad_mono a₁ b₁ (Y · ω)
        (fun q j hj ↦ hgrid _ (Or.inl (Set.mem_iUnion.2 ⟨q, j, hj, rfl⟩))) (Nat.le_succ p))
      (hdyad_mono a₂ b₂ (Y · ω)
        (fun q k hk ↦ hgrid _ (Or.inr (Set.mem_iUnion.2 ⟨q, k, hk, rfl⟩))) (Nat.le_succ p)))
  have hS_tend : ∀ᵐ ω ∂P, Tendsto (fun p ↦ S_prod p ω) atTop
      (𝓝 ((count a₁ b₁ (Y · ω) * count a₂ b₂ (Y · ω) : ℕ) : ℝ≥0∞)) :=
    hae.mono fun ω ⟨hndz, hgrid⟩ ↦ by
      obtain ⟨p₁, hp₁⟩ := hdyad_tend hab₁_lt
        ((hpath ω).continuousOn.mono ((Set.Icc_subset_Icc ha₁ hb₁).trans hab_U))
        (fun t ht ↦ hndz t (Set.Icc_subset_Icc ha₁ hb₁ ht))
        fun p j hj ↦ hgrid _ (Or.inl (Set.mem_iUnion.2 ⟨p, j, hj, rfl⟩))
      obtain ⟨p₂, hp₂⟩ := hdyad_tend hab₂_lt
        ((hpath ω).continuousOn.mono ((Set.Icc_subset_Icc ha₂ hb₂).trans hab_U))
        (fun t ht ↦ hndz t (Set.Icc_subset_Icc ha₂ hb₂ ht))
        fun p k hk ↦ hgrid _ (Or.inr (Set.mem_iUnion.2 ⟨p, k, hk, rfl⟩))
      exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨max p₁ p₂, fun p hp ↦ by
        simp only [S_prod, hp₁ p ((le_max_left _ _).trans hp),
          hp₂ p ((le_max_right _ _).trans hp)]⟩)
  have hmct := lintegral_tendsto_of_tendsto_of_monotone hS_meas hS_mono hS_tend
  let step₁ : ℕ → ℝ := fun p ↦ (b₁ - a₁) / (2 ^ p : ℝ)
  let step₂ : ℕ → ℝ := fun p ↦ (b₂ - a₂) / (2 ^ p : ℝ)
  let q : ℕ → ℕ → ℕ → ℝ := fun p j k ↦ (step₁ p * step₂ p)⁻¹ *
    (P {ω | pairEv (Real.dyadicGridPoint a₁ b₁ p j) (Real.dyadicGridPoint a₂ b₂ p k)
      (step₁ p) (step₂ p) ω}).toReal
  have hlint_eq : ∀ p, ∫⁻ ω, S_prod p ω ∂P =
      ENNReal.ofReal (∑ j ∈ Finset.range (2 ^ p), ∑ k ∈ Finset.range (2 ^ p),
        step₁ p * step₂ p * q p j k) := fun p ↦ by
    have hs₁ : 0 < step₁ p := div_pos (sub_pos.2 hab₁_lt) (by positivity)
    have hs₂ : 0 < step₂ p := div_pos (sub_pos.2 hab₂_lt) (by positivity)
    let ev : ℕ → ℕ → Set Ω := fun j k ↦
      {ω | pairEv (Real.dyadicGridPoint a₁ b₁ p j) (Real.dyadicGridPoint a₂ b₂ p k)
        (step₁ p) (step₂ p) ω}
    dsimp only [S_prod]
    simp_rw [hdyad_sum hab₁_lt hab₂_lt p]
    rw [lintegral_finsetSum' _ fun j _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦
      aemeasurable_const.indicator₀ (hpair_null p j k),
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg hs₁.le hs₂.le)
          (mul_nonneg (inv_nonneg.2 (mul_nonneg hs₁.le hs₂.le)) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lintegral_finsetSum' _ fun k _ ↦ aemeasurable_const.indicator₀ (hpair_null p j k),
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg hs₁.le hs₂.le)
          (mul_nonneg (inv_nonneg.2 (mul_nonneg hs₁.le hs₂.le)) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lintegral_indicator₀ (hpair_null p j k), setLIntegral_one]
    change P (ev j k) = ENNReal.ofReal (step₁ p * step₂ p * ((step₁ p * step₂ p)⁻¹ * _))
    rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hs₁ hs₂).ne', one_mul,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hcont_K : ContinuousOn (Function.uncurry dens) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
    hdens_cont.mono fun ⟨s, t⟩ ⟨hs, ht⟩ ↦
      ⟨⟨Set.Icc_subset_Icc ha₁ hb₁ hs, Set.Icc_subset_Icc ha₂ hb₂ ht⟩,
        fun hst ↦ by change s = t at hst; subst hst; exact Set.disjoint_left.1 hdisj hs ht⟩
  have hint_K : IntegrableOn (Function.uncurry dens) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) volume :=
    hcont_K.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hrhs_eq : ENNReal.ofReal (∫ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂,
      Function.uncurry dens x) =
      ∫⁻ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, ENNReal.ofReal (dens x.1 x.2) :=
    ofReal_integral_eq_lintegral_ofReal hint_K (Eventually.of_forall fun x ↦ hdens_nn x.1 x.2)
  rw [← hrhs_eq]
  refine tendsto_nhds_unique hmct
    (((ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_dyadic_riemann_sum_2d_lvl hab₁_lt hab₂_lt hcont_K ?_)).congr
      fun p ↦ (hlint_eq p).symm)
  intro ε hε
  obtain ⟨p₁, hp₁⟩ := hq_unif hab₁_lt hab₂_lt ε hε
  refine ⟨p₁, fun p hp j hj k hk ↦ ?_⟩
  simpa [q, step₁, step₂, Function.uncurry] using hp₁ p hp j hj k hk

/-- **Step A (Separated-interval arbitrary-level upcrossing 1D Kac–Rice identity under `C¹`
paths)**: for disjoint compact subintervals `[a₁, b₁]` and `[a₂, b₂]` of `[a, b]`, the `ℝ≥0∞`
expectation of the product of strict upcrossing counts at level `u` equals the Lebesgue integral of
`upcrossingDensity2 r u` over `[a₁, b₁] ×ˢ [a₂, b₂]`. -/
theorem lintegral_ncard_upcrossing_mul_Icc_disjoint_eq {a b a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ b)
    (ha₂ : a ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ b)
    (hdisj : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂))
    (u : ℝ) (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    ∫⁻ ω, ((Set.ncard {t ∈ Set.Icc a₁ b₁ | Y t ω = u ∧ 0 < deriv (Y · ω) t} *
        Set.ncard {t ∈ Set.Icc a₂ b₂ | Y t ω = u ∧ 0 < deriv (Y · ω) t} : ℕ) : ℝ≥0∞) ∂P =
      ∫⁻ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, ENNReal.ofReal (upcrossingDensity2 r u x.1 x.2) := by
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  refine separated_second_moment_lvl ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj u hY hmean hr hU hab_U hpath
    hcov_reg hdet
    (count := fun lo hi f ↦ Set.ncard {t ∈ Set.Icc lo hi | f t = u ∧ 0 < deriv f t})
    (dens := upcrossingDensity2 r u)
    (dyad := fun lo hi p f ↦ Real.dyadicUpcrossings lo hi p u f)
    (pairEv := fun s t δ₁ δ₂ ω ↦ Y s ω < u ∧ u < Y (s + δ₁) ω ∧ Y t ω < u ∧ u < Y (t + δ₂) ω)
    (fun {lo f} hne ↦ by
      rw [show {t ∈ Set.Icc lo lo | f t = u ∧ 0 < deriv f t} = ∅ from
        Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ hne ((by simpa using ht.1 : t = lo) ▸ ht.2.1),
        Set.ncard_empty])
    (fun lo hi p ↦ aemeasurable_dyadicUpcrossings lo hi p u fun _ _ ↦ hY.aemeasurable _)
    (fun lo hi f hf ↦ Real.dyadicUpcrossings_mono lo hi u f hf)
    (fun {lo hi} hlt {f} hc hnd hg ↦ Real.eventually_dyadicUpcrossings_eq_ncard hlt hc hnd hg)
    (fun p j k ↦
      ((hY.aemeasurable _).nullMeasurable measurableSet_Iio).inter
        (((hY.aemeasurable _).nullMeasurable measurableSet_Ioi).inter
          (((hY.aemeasurable _).nullMeasurable measurableSet_Iio).inter
            ((hY.aemeasurable _).nullMeasurable measurableSet_Ioi))))
    (fun {lo₁ hi₁ lo₂ hi₂} _ _ p ω ↦ by
      have hg₁ : ∀ j, Real.dyadicGridPoint lo₁ hi₁ p (j + 1) =
          Real.dyadicGridPoint lo₁ hi₁ p j + (hi₁ - lo₁) / (2 ^ p : ℝ) := fun j ↦ by
        linarith [Real.dyadicGridPoint_sub lo₁ hi₁ p j]
      have hg₂ : ∀ k, Real.dyadicGridPoint lo₂ hi₂ p (k + 1) =
          Real.dyadicGridPoint lo₂ hi₂ p k + (hi₂ - lo₂) / (2 ^ p : ℝ) := fun k ↦ by
        linarith [Real.dyadicGridPoint_sub lo₂ hi₂ p k]
      simp only [Real.dyadicUpcrossings_def, Finset.sum_mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases ha : Y (Real.dyadicGridPoint lo₁ hi₁ p j) ω < u ∧
          u < Y (Real.dyadicGridPoint lo₁ hi₁ p (j + 1)) ω <;>
        by_cases hb : Y (Real.dyadicGridPoint lo₂ hi₂ p k) ω < u ∧
          u < Y (Real.dyadicGridPoint lo₂ hi₂ p (k + 1)) ω
      · have hm : ω ∈ {ω | Y (Real.dyadicGridPoint lo₁ hi₁ p j) ω < u ∧
            u < Y (Real.dyadicGridPoint lo₁ hi₁ p j + (hi₁ - lo₁) / (2 ^ p : ℝ)) ω ∧
            Y (Real.dyadicGridPoint lo₂ hi₂ p k) ω < u ∧
            u < Y (Real.dyadicGridPoint lo₂ hi₂ p k + (hi₂ - lo₂) / (2 ^ p : ℝ)) ω} :=
          ⟨ha.1, by simpa [← hg₁] using ha.2, hb.1, by simpa [← hg₂] using hb.2⟩
        rw [Set.indicator_of_mem hm]; simp [ha, hb]
      · have hm : ω ∉ {ω | Y (Real.dyadicGridPoint lo₁ hi₁ p j) ω < u ∧
            u < Y (Real.dyadicGridPoint lo₁ hi₁ p j + (hi₁ - lo₁) / (2 ^ p : ℝ)) ω ∧
            Y (Real.dyadicGridPoint lo₂ hi₂ p k) ω < u ∧
            u < Y (Real.dyadicGridPoint lo₂ hi₂ p k + (hi₂ - lo₂) / (2 ^ p : ℝ)) ω} :=
          fun h ↦ hb ⟨h.2.2.1, by simpa [hg₂] using h.2.2.2⟩
        rw [Set.indicator_of_notMem hm]; simp [ha, hb]
      · have hm : ω ∉ {ω | Y (Real.dyadicGridPoint lo₁ hi₁ p j) ω < u ∧
            u < Y (Real.dyadicGridPoint lo₁ hi₁ p j + (hi₁ - lo₁) / (2 ^ p : ℝ)) ω ∧
            Y (Real.dyadicGridPoint lo₂ hi₂ p k) ω < u ∧
            u < Y (Real.dyadicGridPoint lo₂ hi₂ p k + (hi₂ - lo₂) / (2 ^ p : ℝ)) ω} :=
          fun h ↦ ha ⟨h.1, by simpa [hg₁] using h.2.1⟩
        rw [Set.indicator_of_notMem hm]; simp [ha, hb]
      · have hm : ω ∉ {ω | Y (Real.dyadicGridPoint lo₁ hi₁ p j) ω < u ∧
            u < Y (Real.dyadicGridPoint lo₁ hi₁ p j + (hi₁ - lo₁) / (2 ^ p : ℝ)) ω ∧
            Y (Real.dyadicGridPoint lo₂ hi₂ p k) ω < u ∧
            u < Y (Real.dyadicGridPoint lo₂ hi₂ p k + (hi₂ - lo₂) / (2 ^ p : ℝ)) ω} :=
          fun h ↦ ha ⟨h.1, by simpa [hg₁] using h.2.1⟩
        rw [Set.indicator_of_notMem hm]; simp [ha, hb])
    (fun s t ↦ upcrossingDensity2_nonneg r u s t)
    (continuousOn_offDiag_upcrossingDensity2 hU hab_U hr_symm hcov_reg hpos)
    (fun hab₁_lt hab₂_lt ↦ tendsto_dyadic_upcross_diffQuotient_two hab₁_lt hab₂_lt hdisj u hY hmean
      hr hU ((Set.Icc_subset_Icc ha₁ hb₁).trans hab_U) ((Set.Icc_subset_Icc ha₂ hb₂).trans hab_U)
      hcov_reg fun s hs t ht ↦ hpos s (Set.Icc_subset_Icc ha₁ hb₁ hs) t
        (Set.Icc_subset_Icc ha₂ hb₂ ht) fun hst ↦
          by subst hst; exact Set.disjoint_left.1 hdisj hs ht)

/-- **Step A (Separated-interval arbitrary-level crossing 1D Kac–Rice identity under `C¹`
paths)**: for disjoint compact subintervals `[a₁, b₁]` and `[a₂, b₂]` of `[a, b]`, the `ℝ≥0∞`
expectation of the product of level-`u` crossing counts equals the Lebesgue integral of
`levelCrossingDensity2 r u` over `[a₁, b₁] ×ˢ [a₂, b₂]`. -/
theorem lintegral_ncard_levelSet_mul_Icc_disjoint_eq {a b a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ b)
    (ha₂ : a ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ b)
    (hdisj : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂))
    (u : ℝ) (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    ∫⁻ ω, ((Set.ncard {t ∈ Set.Icc a₁ b₁ | Y t ω = u} *
        Set.ncard {t ∈ Set.Icc a₂ b₂ | Y t ω = u} : ℕ) : ℝ≥0∞) ∂P =
      ∫⁻ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂,
        ENNReal.ofReal (levelCrossingDensity2 r u x.1 x.2) := by
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  refine separated_second_moment_lvl ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hdisj u hY hmean hr hU hab_U hpath
    hcov_reg hdet
    (count := fun lo hi f ↦ Set.ncard {t ∈ Set.Icc lo hi | f t = u})
    (dens := levelCrossingDensity2 r u)
    (dyad := fun lo hi p f ↦ Real.dyadicLevelCrossings lo hi p u f)
    (pairEv := fun s t δ₁ δ₂ ω ↦
      (Y s ω - u) * (Y (s + δ₁) ω - u) < 0 ∧ (Y t ω - u) * (Y (t + δ₂) ω - u) < 0)
    (fun {lo f} hne ↦ by
      rw [show {t ∈ Set.Icc lo lo | f t = u} = ∅ from
        Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ hne ((by simpa using ht.1 : t = lo) ▸ ht.2),
        Set.ncard_empty])
    (fun lo hi p ↦ aemeasurable_dyadicLevelCrossings lo hi p u fun _ _ ↦ hY.aemeasurable _)
    (fun lo hi f hf ↦ Real.dyadicLevelCrossings_mono lo hi u f hf)
    (fun {lo hi} hlt {f} hc hnd hg ↦ Real.eventually_dyadicLevelCrossings_eq_ncard hlt hc hnd hg)
    (fun p j k ↦
      ((((hY.aemeasurable _).sub_const u).mul
        ((hY.aemeasurable _).sub_const u)).nullMeasurable measurableSet_Iio).inter
          ((((hY.aemeasurable _).sub_const u).mul
            ((hY.aemeasurable _).sub_const u)).nullMeasurable measurableSet_Iio))
    (fun {lo₁ hi₁ lo₂ hi₂} _ _ p ω ↦ by
      have hg₁ : ∀ j, Real.dyadicGridPoint lo₁ hi₁ p (j + 1) =
          Real.dyadicGridPoint lo₁ hi₁ p j + (hi₁ - lo₁) / (2 ^ p : ℝ) := fun j ↦ by
        linarith [Real.dyadicGridPoint_sub lo₁ hi₁ p j]
      have hg₂ : ∀ k, Real.dyadicGridPoint lo₂ hi₂ p (k + 1) =
          Real.dyadicGridPoint lo₂ hi₂ p k + (hi₂ - lo₂) / (2 ^ p : ℝ) := fun k ↦ by
        linarith [Real.dyadicGridPoint_sub lo₂ hi₂ p k]
      simp only [Real.dyadicLevelCrossings_def, Finset.sum_mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases ha : (Y (Real.dyadicGridPoint lo₁ hi₁ p j) ω - u) *
          (Y (Real.dyadicGridPoint lo₁ hi₁ p (j + 1)) ω - u) < 0 <;>
        by_cases hb : (Y (Real.dyadicGridPoint lo₂ hi₂ p k) ω - u) *
          (Y (Real.dyadicGridPoint lo₂ hi₂ p (k + 1)) ω - u) < 0
      · have hm : ω ∈ {ω | (Y (Real.dyadicGridPoint lo₁ hi₁ p j) ω - u) *
            (Y (Real.dyadicGridPoint lo₁ hi₁ p j + (hi₁ - lo₁) / (2 ^ p : ℝ)) ω - u) < 0 ∧
            (Y (Real.dyadicGridPoint lo₂ hi₂ p k) ω - u) *
            (Y (Real.dyadicGridPoint lo₂ hi₂ p k + (hi₂ - lo₂) / (2 ^ p : ℝ)) ω - u) < 0} :=
          ⟨by simpa [← hg₁] using ha, by simpa [← hg₂] using hb⟩
        rw [Set.indicator_of_mem hm]; simp [ha, hb]
      · have hm : ω ∉ {ω | (Y (Real.dyadicGridPoint lo₁ hi₁ p j) ω - u) *
            (Y (Real.dyadicGridPoint lo₁ hi₁ p j + (hi₁ - lo₁) / (2 ^ p : ℝ)) ω - u) < 0 ∧
            (Y (Real.dyadicGridPoint lo₂ hi₂ p k) ω - u) *
            (Y (Real.dyadicGridPoint lo₂ hi₂ p k + (hi₂ - lo₂) / (2 ^ p : ℝ)) ω - u) < 0} :=
          fun h ↦ hb (by simpa [hg₂] using h.2)
        rw [Set.indicator_of_notMem hm]; simp [ha, hb]
      · have hm : ω ∉ {ω | (Y (Real.dyadicGridPoint lo₁ hi₁ p j) ω - u) *
            (Y (Real.dyadicGridPoint lo₁ hi₁ p j + (hi₁ - lo₁) / (2 ^ p : ℝ)) ω - u) < 0 ∧
            (Y (Real.dyadicGridPoint lo₂ hi₂ p k) ω - u) *
            (Y (Real.dyadicGridPoint lo₂ hi₂ p k + (hi₂ - lo₂) / (2 ^ p : ℝ)) ω - u) < 0} :=
          fun h ↦ ha (by simpa [hg₁] using h.1)
        rw [Set.indicator_of_notMem hm]; simp [ha, hb]
      · have hm : ω ∉ {ω | (Y (Real.dyadicGridPoint lo₁ hi₁ p j) ω - u) *
            (Y (Real.dyadicGridPoint lo₁ hi₁ p j + (hi₁ - lo₁) / (2 ^ p : ℝ)) ω - u) < 0 ∧
            (Y (Real.dyadicGridPoint lo₂ hi₂ p k) ω - u) *
            (Y (Real.dyadicGridPoint lo₂ hi₂ p k + (hi₂ - lo₂) / (2 ^ p : ℝ)) ω - u) < 0} :=
          fun h ↦ ha (by simpa [hg₁] using h.1)
        rw [Set.indicator_of_notMem hm]; simp [ha, hb])
    (fun s t ↦ levelCrossingDensity2_nonneg r u s t)
    (continuousOn_offDiag_levelCrossingDensity2 hU hab_U hr_symm hcov_reg hpos)
    (fun hab₁_lt hab₂_lt ↦
      tendsto_dyadic_levelCross_diffQuotient_two hab₁_lt hab₂_lt hdisj u hY hmean
        hr hU ((Set.Icc_subset_Icc ha₁ hb₁).trans hab_U) ((Set.Icc_subset_Icc ha₂ hb₂).trans hab_U)
        hcov_reg fun s hs t ht ↦ hpos s (Set.Icc_subset_Icc ha₁ hb₁ hs) t
          (Set.Icc_subset_Icc ha₂ hb₂ ht) fun hst ↦
            by subst hst; exact Set.disjoint_left.1 hdisj hs ht)

end SeparatedSecondMoment


end ProbabilityTheory

end
