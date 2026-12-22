module

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import PaperLib.InformationTheory.Entropy.UniformContinuity

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Total-Variation Data Processing and Soft Covering Lemmas

Total-variation ($\ell_1$) data processing inequalities for discrete channels and probability mass
functions, together with the expected and doubly-exponential strong soft covering theorems for
independent random codebooks over discrete memoryless channels.

## Main declarations

- `InformationTheory.pmfL1Dist_bind_le`, `InformationTheory.pmfL1Dist_channelJointPMF_left`,
  `InformationTheory.pmfL1Dist_channelJointPMF_right`,
  `InformationTheory.pmfL1Dist_channelJointPMF_le`.
- `InformationTheory.softCoveringOutputPMF`, `InformationTheory.softCoveringOutputPMF_def`,
  `InformationTheory.softCoveringOutputPMF_apply`,
  `InformationTheory.toReal_softCoveringOutputPMF_apply`.
- `InformationTheory.exists_channelThresholdSet_prob_le_exp`,
  `InformationTheory.softCovering_expected_tvDist_le_exp`,
  `InformationTheory.strong_softCovering_prob_le_exp_exp`.
- `InformationTheory.exists_pmfL1Dist_bind_lt`,
  `InformationTheory.exists_binarySymmetricChannel_softCovering`.

## References

* Sidong Guo, Tyler Kann, Teodora Baluta, Matthieu R. Bloch, *Covert Multi-bit LLM Watermarking:
  An Information Theory and Coding Approach*, arXiv:2605.16709 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Total-variation / $\ell_1$ data processing inequalities -/

section L1DataProcessing

private lemma toReal_bind_apply {X Y : Type*} [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) : (p.bind W y).toReal = ∑ x : X, (p x).toReal * (W x y).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y)]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul

/-- **Data processing inequality for `pmfL1Dist` under discrete channels**: pushing two input
distributions `p` and `q` through a discrete channel `W : DiscreteChannel X Y` cannot increase
$\ell_1$ distance: `pmfL1Dist (p.bind W) (q.bind W) ≤ pmfL1Dist p q`. -/
theorem pmfL1Dist_bind_le {X Y : Type*} [Fintype X] [Fintype Y] (p q : PMF X)
    (W : DiscreteChannel X Y) : pmfL1Dist (p.bind W) (q.bind W) ≤ pmfL1Dist p q := by
  rw [pmfL1Dist_def, pmfL1Dist_def]
  refine (Finset.sum_le_sum
    (g := fun y ↦ ∑ x : X, |((p x).toReal - (q x).toReal) * (W x y).toReal|)
    fun y _ ↦ ?_).trans_eq ?_
  · simp_rw [toReal_bind_apply, ← Finset.sum_sub_distrib, sub_mul]
    exact Finset.abs_sum_le_sum_abs _ _
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← Finset.mul_sum,
      (W x).sum_toReal_eq_one, mul_one]

/-- **Joint-law $\ell_1$ isometry in the input distribution**:
`pmfL1Dist (channelJointPMF p W) (channelJointPMF q W) = pmfL1Dist p q`. -/
theorem pmfL1Dist_channelJointPMF_left {X Y : Type*} [Fintype X] [Fintype Y] (p q : PMF X)
    (W : DiscreteChannel X Y) :
    pmfL1Dist (channelJointPMF p W) (channelJointPMF q W) = pmfL1Dist p q := by
  rw [pmfL1Dist_def, Fintype.sum_prod_type, pmfL1Dist_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [channelJointPMF_apply, ENNReal.toReal_mul, ← sub_mul, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg, ← Finset.mul_sum, (W x).sum_toReal_eq_one, mul_one]

/-- **Joint-law $\ell_1$ decomposition in the channel kernel**:
`pmfL1Dist (channelJointPMF p W₁) (channelJointPMF p W₂)` equals
`∑ x, (p x).toReal * pmfL1Dist (W₁ x) (W₂ x)`. -/
theorem pmfL1Dist_channelJointPMF_right {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X)
    (W₁ W₂ : DiscreteChannel X Y) :
    pmfL1Dist (channelJointPMF p W₁) (channelJointPMF p W₂) =
      ∑ x : X, (p x).toReal * pmfL1Dist (W₁ x) (W₂ x) := by
  rw [pmfL1Dist_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [pmfL1Dist_def, Finset.mul_sum, channelJointPMF_apply, ENNReal.toReal_mul, ← mul_sub,
    abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

/-- **Combined joint-law $\ell_1$ bound**:
`pmfL1Dist (channelJointPMF p W₁) (channelJointPMF q W₂)` is at most
`pmfL1Dist p q + ∑ x, (p x).toReal * pmfL1Dist (W₁ x) (W₂ x)`. -/
theorem pmfL1Dist_channelJointPMF_le {X Y : Type*} [Fintype X] [Fintype Y] (p q : PMF X)
    (W₁ W₂ : DiscreteChannel X Y) :
    pmfL1Dist (channelJointPMF p W₁) (channelJointPMF q W₂) ≤
      pmfL1Dist p q + ∑ x : X, (p x).toReal * pmfL1Dist (W₁ x) (W₂ x) := by
  refine (pmfL1Dist_triangle _ (channelJointPMF p W₂) _).trans_eq ?_
  rw [pmfL1Dist_channelJointPMF_right, pmfL1Dist_channelJointPMF_left, add_comm]

end L1DataProcessing

/-! ### Soft-covering codebook output distribution -/

section CodebookOutput

/-- Induced output probability mass function on `Fin n → X` obtained by sending a uniformly random
message index `i : Fin M` encoded by `c : Fin M → (Fin n → U)` through `dmcExtend n W`. -/
def softCoveringOutputPMF {U X : Type*} (n M : ℕ) [NeZero M] (W : DiscreteChannel U X)
    (c : Fin M → (Fin n → U)) : PMF (Fin n → X) :=
  (PMF.uniformFintype (Fin M)).bind fun i ↦ dmcExtend n W (c i)

/-- Definitional unfolding of `softCoveringOutputPMF`. -/
lemma softCoveringOutputPMF_def {U X : Type*} (n M : ℕ) [NeZero M] (W : DiscreteChannel U X)
    (c : Fin M → (Fin n → U)) :
    softCoveringOutputPMF n M W c =
      (PMF.uniformFintype (Fin M)).bind fun i ↦ dmcExtend n W (c i) := by rfl

/-- Pointwise evaluation of `softCoveringOutputPMF` as the empirical average over `Fin M`. -/
@[simp, grind =]
theorem softCoveringOutputPMF_apply {U X : Type*} (n M : ℕ) [NeZero M] (W : DiscreteChannel U X)
    (c : Fin M → (Fin n → U)) (x : Fin n → X) :
    softCoveringOutputPMF n M W c x = (∑ i : Fin M, dmcExtend n W (c i) x) / (M : ℝ≥0∞) := by
  rw [softCoveringOutputPMF_def, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]

/-- Real-valued pointwise evaluation of `softCoveringOutputPMF`. -/
theorem toReal_softCoveringOutputPMF_apply {U X : Type*} (n M : ℕ) [NeZero M]
    (W : DiscreteChannel U X) (c : Fin M → (Fin n → U)) (x : Fin n → X) :
    (softCoveringOutputPMF n M W c x).toReal =
      (∑ i : Fin M, (dmcExtend n W (c i) x).toReal) / (M : ℝ) := by
  rw [softCoveringOutputPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ (dmcExtend n W (c i)).apply_ne_top x]

end CodebookOutput

/-! ### Exponential decay on the upper likelihood-ratio set -/

section UpperTailChernoff

private def prodPiEquiv (n : ℕ) (U X : Type*) : ((Fin n → U) × (Fin n → X)) ≃ (Fin n → U × X) where
  toFun z i := (z.1 i, z.2 i)
  invFun w := (fun i ↦ (w i).1, fun i ↦ (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma channelOutputPMF_pos_of_mul_pos {U X : Type*} [Finite U]
    (pU : PMF U) (W : DiscreteChannel U X) {u : U} {x : X}
    (hpos : 0 < (pU u).toReal * (W u x).toReal) :
    0 < (channelOutputPMF pU W x).toReal := by
  let _ := Fintype.ofFinite U; rw [toReal_channelOutputPMF_apply]
  exact hpos.trans_le (Finset.single_le_sum (f := fun u' ↦ (pU u').toReal * (W u' x).toReal)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ u))

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hnn : ∀ j ∈ s, 0 ≤ f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s)) (Finset.prod_nonneg hnn), ih hnn]

private lemma exists_tilt_mgf_lt_one {U X : Type*} [Fintype U] [Fintype X]
    (pU : PMF U) (W : DiscreteChannel U X) {γ : ℝ} (hγ : channelMutualInfo pU W < γ) :
    ∃ t : ℝ, 0 < t ∧
      0 < (∑ z : U × X, (channelJointPMF pU W z).toReal *
        (((W z.1 z.2).toReal / (channelOutputPMF pU W z.2).toReal) * (2 : ℝ) ^ (-γ)) ^ t) ∧
      (∑ z : U × X, (channelJointPMF pU W z).toReal *
        (((W z.1 z.2).toReal / (channelOutputPMF pU W z.2).toReal) * (2 : ℝ) ^ (-γ)) ^ t) < 1 := by
  let q := channelOutputPMF pU W; let J := channelJointPMF pU W
  let r : U × X → ℝ := fun z ↦ ((W z.1 z.2).toReal / (q z.2).toReal) * (2 : ℝ) ^ (-γ)
  let g : ℝ → ℝ := fun t ↦ ∑ z : U × X, (J z).toReal * (r z) ^ t
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos_of_J : ∀ z : U × X, 0 < (J z).toReal →
      0 < (W z.1 z.2).toReal ∧ 0 < (q z.2).toReal := fun z hJz ↦ by
    have hp : 0 < (pU z.1).toReal * (W z.1 z.2).toReal := by
      rwa [show J z = channelJointPMF pU W (z.1, z.2) from rfl,
        channelJointPMF_apply, ENNReal.toReal_mul] at hJz
    exact ⟨pos_of_mul_pos_right hp ENNReal.toReal_nonneg, channelOutputPMF_pos_of_mul_pos pU W hp⟩
  have hterm_deriv : ∀ z : U × X, HasDerivAt (fun t : ℝ ↦ (J z).toReal * (r z) ^ t)
      ((J z).toReal * (Real.logb 2 ((W z.1 z.2).toReal / (q z.2).toReal) - γ) * Real.log 2) 0 := by
    intro z
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := J z)) with hJ0 | hJpos
    · rw [← hJ0]; simpa [← hJ0] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · obtain ⟨hWpos, hqpos⟩ := hpos_of_J z hJpos
      have hrpos : 0 < r z := mul_pos (div_pos hWpos hqpos) (Real.rpow_pos_of_pos h2pos (-γ))
      have hd := ((hasDerivAt_id (0 : ℝ)).const_rpow hrpos).const_mul (J z).toReal
      have hval : (J z).toReal * (Real.log (r z) * 1 * r z ^ (0 : ℝ)) =
          (J z).toReal * (Real.logb 2 ((W z.1 z.2).toReal / (q z.2).toReal) - γ) * Real.log 2 := by
        rw [Real.rpow_zero, mul_one, mul_one]; dsimp [r]
        rw [Real.log_mul (div_pos hWpos hqpos).ne' (Real.rpow_pos_of_pos h2pos (-γ)).ne',
          Real.log_rpow h2pos, Real.logb]; field_simp [hlog2.ne']; ring
      exact hval ▸ hd
  have hg_deriv : HasDerivAt g ((channelMutualInfo pU W - γ) * Real.log 2) 0 := by
    have hI : (∑ z : U × X, (J z).toReal * Real.logb 2 ((W z.1 z.2).toReal / (q z.2).toReal)) =
        channelMutualInfo pU W := by
      rw [Fintype.sum_prod_type, channelMutualInfo_eq_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show J (u, x) = channelJointPMF pU W (u, x) from rfl,
        channelJointPMF_apply, ENNReal.toReal_mul]
    have hsum_val : (∑ z : U × X, (J z).toReal *
        (Real.logb 2 ((W z.1 z.2).toReal / (q z.2).toReal) - γ) * Real.log 2) =
        (channelMutualInfo pU W - γ) * Real.log 2 := by
      simp_rw [← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hI, J.sum_toReal_eq_one, one_mul]
    simpa [g, hsum_val] using
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (U × X))) fun z _ ↦ hterm_deriv z
  obtain ⟨δ, hδpos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hg_deriv.tendsto_slope_zero_right.eventually
      (isOpen_Iio.mem_nhds (mul_neg_of_neg_of_pos (sub_neg.mpr hγ) hlog2)))
  let t := δ / 2; have htpos : 0 < t := half_pos hδpos
  have hsl : t⁻¹ • (g (0 + t) - g 0) < 0 := hδ ⟨htpos, half_lt_self hδpos⟩
  rw [zero_add, smul_eq_mul, inv_mul_lt_iff₀ htpos, mul_zero,
    show g 0 = 1 by simp [g, J.sum_toReal_eq_one]] at hsl
  have hg_pos : 0 < g t := by
    have hex : ∃ z₀ : U × X, 0 < (J z₀).toReal := by
      by_contra hno; push Not at hno
      linarith [J.sum_toReal_eq_one, Finset.sum_eq_zero (s := Finset.univ)
        fun z _ ↦ le_antisymm (hno z) ENNReal.toReal_nonneg]
    obtain ⟨z₀, hz₀⟩ := hex; obtain ⟨hWpos, hqpos⟩ := hpos_of_J z₀ hz₀
    have hr_nn : ∀ z : U × X, 0 ≤ r z := fun z ↦ mul_nonneg
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Real.rpow_nonneg h2pos.le _)
    have hr0 : 0 < r z₀ := mul_pos (div_pos hWpos hqpos) (Real.rpow_pos_of_pos h2pos (-γ))
    exact lt_of_lt_of_le (mul_pos hz₀ (Real.rpow_pos_of_pos hr0 t))
      (Finset.single_le_sum (f := fun z ↦ (J z).toReal * (r z) ^ t)
        (fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hr_nn z) _))
        (Finset.mem_univ z₀))
  exact ⟨t, htpos, hg_pos, by linarith⟩

/-- **Chernoff exponential upper bound on the upper likelihood-ratio threshold set**:
for any discrete channel `W`, input law `pU`, and threshold `γ > channelMutualInfo pU W`, there
exists `c > 0` such that for all blocklengths `n : ℕ`,
`P_{(U^n, X^n)}(2^{n γ} (p_U W)^{⊗ n}(X^n) < W^n(X^n | U^n)) ≤ exp (-c * n)`. -/
theorem exists_channelThresholdSet_prob_le_exp {U X : Type*} [Fintype U] [Fintype X]
    (pU : PMF U) (W : DiscreteChannel U X) {γ : ℝ} (hγ : channelMutualInfo pU W < γ) :
    ∃ c > 0, ∀ n : ℕ,
      (∑ z : (Fin n → U) × (Fin n → X),
        (channelThresholdSet n pU W ((n : ℝ) * γ)).indicator
          (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ pU) (dmcExtend n W) z).toReal) z) ≤
        Real.exp (-c * n) := by
  obtain ⟨t, ht_pos, hg_pos, hg_lt⟩ := exists_tilt_mgf_lt_one pU W hγ
  let q := channelOutputPMF pU W
  let r : U × X → ℝ := fun z ↦ ((W z.1 z.2).toReal / (q z.2).toReal) * (2 : ℝ) ^ (-γ)
  let g : ℝ := ∑ z : U × X, (channelJointPMF pU W z).toReal * (r z) ^ t
  have h2pos : (0 : ℝ) < 2 := by norm_num
  refine ⟨-Real.log g, neg_pos.mpr (Real.log_neg hg_pos hg_lt), fun n ↦ ?_⟩
  let pₙ := PMF.pi fun _ : Fin n ↦ pU; let qₙ := PMF.pi fun _ : Fin n ↦ q
  let Jₙ := channelJointPMF pₙ (dmcExtend n W)
  have hr_nn : ∀ z : U × X, 0 ≤ r z := fun z ↦ mul_nonneg
    (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Real.rpow_nonneg h2pos.le _)
  have hpoint : ∀ z : (Fin n → U) × (Fin n → X),
      (channelThresholdSet n pU W ((n : ℝ) * γ)).indicator (fun z ↦ (Jₙ z).toReal) z ≤
        ∏ i : Fin n, (channelJointPMF pU W (z.1 i, z.2 i)).toReal * (r (z.1 i, z.2 i)) ^ t := by
    intro ⟨u, x⟩
    by_cases hmem : (u, x) ∈ channelThresholdSet n pU W ((n : ℝ) * γ)
    · rw [Set.indicator_of_mem hmem]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Jₙ (u, x))) with hJ0 | hJpos
      · rw [← hJ0]; exact Finset.prod_nonneg fun i _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hr_nn _) _)
      · have hJ_eq : (Jₙ (u, x)).toReal =
            ∏ i : Fin n, (channelJointPMF pU W (u i, x i)).toReal := by
          dsimp [Jₙ, pₙ]; rw [channelJointPMF_pi_dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
        have hi_pos : ∀ i : Fin n, 0 < (pU (u i)).toReal * (W (u i) (x i)).toReal := fun i ↦ by
          by_contra hno
          have h0 := le_antisymm (not_lt.mp hno)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          linarith [hJ_eq ▸ Finset.prod_eq_zero (Finset.mem_univ i)
            (by rw [channelJointPMF_apply, ENNReal.toReal_mul, h0] :
              (channelJointPMF pU W (u i, x i)).toReal = 0)]
        have hqn_eq : (qₙ x).toReal = ∏ i : Fin n, (q (x i)).toReal := by
          rw [show qₙ x = PMF.pi (fun _ : Fin n ↦ q) x from rfl, PMF.pi_apply, ENNReal.toReal_prod]
        have hqn_pos : 0 < (qₙ x).toReal :=
          hqn_eq ▸ Finset.prod_pos fun i _ ↦ channelOutputPMF_pos_of_mul_pos pU W (hi_pos i)
        have hratio_eq :
            (dmcExtend n W u x).toReal / ((2 : ℝ) ^ ((n : ℝ) * γ) * (qₙ x).toReal) =
              ∏ i : Fin n, r (u i, x i) := by
          rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod, hqn_eq,
            show (2 : ℝ) ^ ((n : ℝ) * γ) = (∏ _i : Fin n, (2 : ℝ) ^ (-γ))⁻¹ by
              rw [Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast,
                ← Real.rpow_mul h2pos.le, ← Real.rpow_neg h2pos.le]; congr 1; ring,
            div_mul_eq_div_div_swap]
          dsimp [r]; rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
            Finset.card_fin, div_inv_eq_mul, div_eq_mul_inv]
        have hpow_ge : 1 ≤ ∏ i : Fin n, (r (u i, x i)) ^ t := by
          rw [← finset_prod_rpow Finset.univ (fun i _ ↦ hr_nn _) t, ← hratio_eq]
          exact Real.one_le_rpow
            ((one_lt_div (mul_pos (Real.rpow_pos_of_pos h2pos _) hqn_pos)).mpr hmem).le ht_pos.le
        change (Jₙ (u, x)).toReal ≤
          ∏ i : Fin n, (channelJointPMF pU W (u i, x i)).toReal * (r (u i, x i)) ^ t
        rw [Finset.prod_mul_distrib, ← hJ_eq]
        exact le_mul_of_one_le_right hJpos.le hpow_ge
    · rw [Set.indicator_of_notMem hmem]
      exact Finset.prod_nonneg fun i _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hr_nn _) _)
  calc ∑ z : (Fin n → U) × (Fin n → X),
        (channelThresholdSet n pU W ((n : ℝ) * γ)).indicator (fun z ↦ (Jₙ z).toReal) z
      ≤ ∑ w : Fin n → U × X, ∏ i : Fin n, (channelJointPMF pU W (w i)).toReal * (r (w i)) ^ t :=
          (Finset.sum_le_sum fun z _ ↦ hpoint z).trans_eq (by
            rw [← (prodPiEquiv n U X).symm.sum_comp]; rfl)
    _ = g ^ n := by
          rw [← Fintype.prod_sum fun (_i : Fin n) (z : U × X) ↦
            (channelJointPMF pU W z).toReal * (r z) ^ t,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = Real.exp (-(-Real.log g) * n) := by
          rw [neg_neg, mul_comm, ← Real.rpow_natCast, Real.rpow_def_of_pos hg_pos]; congr 1; ring

end UpperTailChernoff

/-! ### Measure-theoretic PMF product bridge and variance helpers -/

section MeasureBridge

private def scTrunc {U X : Type*} (pU : PMF U) (W : DiscreteChannel U X) (n : ℕ) (γ : ℝ)
    (u : Fin n → U) (x : Fin n → X) : ℝ :=
  (channelThresholdSet n pU W ((n : ℝ) * γ))ᶜ.indicator
    (fun z ↦ (dmcExtend n W z.1 z.2).toReal) (u, x)

private def scTail {U X : Type*} (pU : PMF U) (W : DiscreteChannel U X) (n : ℕ) (γ : ℝ)
    (u : Fin n → U) (x : Fin n → X) : ℝ :=
  (channelThresholdSet n pU W ((n : ℝ) * γ)).indicator
    (fun z ↦ (dmcExtend n W z.1 z.2).toReal) (u, x)

private def scRatio {U X : Type*} (pU : PMF U) (W : DiscreteChannel U X) (n : ℕ) (γ : ℝ)
    (x : Fin n → X) (u : Fin n → U) : ℝ :=
  (channelThresholdSet n pU W ((n : ℝ) * γ))ᶜ.indicator
    (fun z ↦ (dmcExtend n W z.1 z.2).toReal /
      (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W) z.2).toReal) (u, x)

private lemma scTail_nonneg {U X : Type*} (pU : PMF U) (W : DiscreteChannel U X) (n : ℕ)
    (γ : ℝ) (u : Fin n → U) (x : Fin n → X) : 0 ≤ scTail pU W n γ u x :=
  Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

private lemma scTrunc_add_scTail {U X : Type*} (pU : PMF U) (W : DiscreteChannel U X) (n : ℕ)
    (γ : ℝ) (u : Fin n → U) (x : Fin n → X) :
    scTrunc pU W n γ u x + scTail pU W n γ u x = (dmcExtend n W u x).toReal :=
  congrFun (Set.indicator_compl_add_self (channelThresholdSet n pU W ((n : ℝ) * γ))
    (fun z ↦ (dmcExtend n W z.1 z.2).toReal)) (u, x)

private lemma scRatio_le_two_pow {U X : Type*} (pU : PMF U) (W : DiscreteChannel U X) {n : ℕ}
    {γ : ℝ} {x : Fin n → X}
    (hqx : 0 < (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W) x).toReal) (u : Fin n → U) :
    scRatio pU W n γ x u ≤ (2 : ℝ) ^ ((n : ℝ) * γ) := by
  by_cases h : (u, x) ∈ channelThresholdSet n pU W ((n : ℝ) * γ)
  · rw [scRatio, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h)]
    exact Real.rpow_nonneg (by norm_num) _
  · rw [scRatio, Set.indicator_of_mem (Set.mem_compl h)]
    exact (div_le_iff₀ hqx).mpr (not_lt.mp h)

private lemma scRatio_eq_zero_of_output_eq_zero {U X : Type*} (pU : PMF U)
    (W : DiscreteChannel U X) {n : ℕ} {γ : ℝ} {x : Fin n → X}
    (hx0 : (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W) x).toReal = 0)
    (u : Fin n → U) : scRatio pU W n γ x u = 0 :=
  Set.indicator_apply_eq_zero.mpr fun _ ↦ by
    change (dmcExtend n W u x).toReal /
      (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W) x).toReal = 0
    rw [hx0, div_zero]

private lemma scRatio_mul_output {U X : Type*} (pU : PMF U) (W : DiscreteChannel U X) {n : ℕ}
    {γ : ℝ} {x : Fin n → X}
    (hqx : (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W) x).toReal ≠ 0) (u : Fin n → U) :
    (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W) x).toReal * scRatio pU W n γ x u =
      scTrunc pU W n γ u x := by
  by_cases h : (u, x) ∈ channelThresholdSet n pU W ((n : ℝ) * γ)
  · rw [scRatio, scTrunc, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), mul_zero]
  · rw [scRatio, scTrunc, Set.indicator_of_mem (Set.mem_compl h),
      Set.indicator_of_mem (Set.mem_compl h), mul_div_cancel₀ _ hqx]

private lemma toMeasure_pmfPi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    [∀ i, MeasurableSpace (α i)] (p : ∀ i, PMF (α i)) :
    (PMF.pi p).toMeasure = Measure.pi (fun i ↦ (p i).toMeasure) := by
  classical
  let _ := fun i ↦ Fintype.ofFinite (α i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [PMF.toMeasure_apply _ (MeasurableSet.univ_pi hs), tsum_fintype]
  have hpoint : ∀ x : ∀ i, α i,
      (Set.univ.pi s).indicator (PMF.pi p) x = ∏ i : ι, (s i).indicator (p i) (x i) := fun x ↦ by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, PMF.pi_apply]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [hpoint, ← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun i _ ↦ (by rw [PMF.toMeasure_apply _ (hs i), tsum_fintype])

private lemma measurable_of_finite_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (f ⁻¹' s).toFinite.measurableSet

private lemma memLp_of_finite_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (p : ℝ≥0∞) :
    MemLp f p μ := by
  let _ := Fintype.ofFinite α
  exact MemLp.of_bound (measurable_of_finite_singleton f).aestronglyMeasurable (∑ a : α, |f a|)
    (ae_of_all _ fun a ↦ by
      simpa only [Real.norm_eq_abs] using
        Finset.single_le_sum (fun b _ ↦ abs_nonneg (f b)) (Finset.mem_univ a))

private lemma pmf_toMeasure_real_pred {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    μ.toMeasure.real {a | P a} = ∑ a : α, if P a then (μ a).toReal else 0 := by
  rw [measureReal_def, PMF.toMeasure_apply _ ({a | P a}).toFinite.measurableSet, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ by by_cases h : P a <;> simp [h, μ.apply_ne_top a]]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : P a <;> simp [h]

private lemma integral_pi_eval {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {M : ℕ} (ν : Measure α) [IsProbabilityMeasure ν]
    (i : Fin M) (g : α → ℝ) :
    ∫ c : Fin M → α, g (c i) ∂Measure.pi (fun _ ↦ ν) = ∫ a : α, g a ∂ν := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_finite_singleton g).aestronglyMeasurable,
    (measurePreserving_eval (fun _ : Fin M ↦ ν) i).map_eq]

private lemma sum_pi_eval_mul {α : Type*} [Fintype α] {M : ℕ} (μ : PMF α) (g : α → ℝ)
    (i : Fin M) :
    (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * g (c i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let _ : MeasurableSpace α := ⊤; have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rw [show (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * g (c i)) =
      ∫ c, g (c i) ∂(PMF.pi fun _ : Fin M ↦ μ).toMeasure by
      rw [PMF.integral_eq_sum]; simp only [smul_eq_mul],
    toMeasure_pmfPi, integral_pi_eval μ.toMeasure i g, PMF.integral_eq_sum]
  simp only [smul_eq_mul]

private lemma sq_sum_pmf_abs_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    (∑ a : α, (μ a).toReal * |f a|) ^ 2 ≤ ∑ a : α, (μ a).toReal * f a ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a ↦ Real.sqrt (μ a).toReal) (fun a ↦ Real.sqrt (μ a).toReal * |f a|)
  simp_rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg, mul_pow,
    Real.sq_sqrt ENNReal.toReal_nonneg, μ.sum_toReal_eq_one, one_mul, sq_abs] at hcs
  exact hcs

private lemma tendsto_exp_neg_mul_nat {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ Real.exp (-c * n)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp <| by
    simp_rw [neg_mul]
    exact Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

private lemma toReal_channelOutputPMF_pi_eq {U X : Type*} [Fintype U] (pU : PMF U)
    (W : DiscreteChannel U X) (n : ℕ) (x : Fin n → X) :
    (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W) x).toReal =
      ∑ u : Fin n → U, (PMF.pi (fun _ : Fin n ↦ pU) u).toReal * (dmcExtend n W u x).toReal := by
  rw [← channelOutputPMF_pi_dmcExtend, toReal_channelOutputPMF_apply]

private lemma dmcExtend_eq_zero_of_output_eq_zero {U X : Type*} [Finite U] (pU : PMF U)
    (W : DiscreteChannel U X) {n : ℕ} {x : Fin n → X}
    (hx0 : (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W) x).toReal = 0)
    {u : Fin n → U} (hu_pos : 0 < (PMF.pi (fun _ : Fin n ↦ pU) u).toReal) :
    (dmcExtend n W u x).toReal = 0 := by
  let _ := Fintype.ofFinite U; rw [toReal_channelOutputPMF_pi_eq] at hx0
  have hle := Finset.single_le_sum (f := fun u' : Fin n → U ↦
      (PMF.pi (fun _ : Fin n ↦ pU) u').toReal * (dmcExtend n W u' x).toReal)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ u)
  exact (mul_eq_zero.mp (le_antisymm (hle.trans_eq hx0)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))).resolve_left hu_pos.ne'

private lemma channelThresholdSet_upper_sum_eq {U X : Type*} [Fintype U] [Fintype X]
    (pU : PMF U) (W : DiscreteChannel U X) (n : ℕ) (γ : ℝ) :
    (∑ x : Fin n → X, ∑ u : Fin n → U,
      (PMF.pi (fun _ : Fin n ↦ pU) u).toReal * scTail pU W n γ u x) =
      ∑ z : (Fin n → U) × (Fin n → X),
        (channelThresholdSet n pU W ((n : ℝ) * γ)).indicator
          (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ pU) (dmcExtend n W) z).toReal) z := by
  classical
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : (u, x) ∈ channelThresholdSet n pU W ((n : ℝ) * γ) <;>
    simp [scTail, h, channelJointPMF_apply, ENNReal.toReal_mul]

private lemma variance_le_of_nonneg_le {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) {Y : α → ℝ} {C : ℝ}
    (h0 : ∀ a, 0 ≤ Y a) (hC : ∀ a, Y a ≤ C) :
    Var[Y; μ.toMeasure] ≤ C * ∫ a, Y a ∂μ.toMeasure := by
  let _ := Fintype.ofFinite α
  rw [variance_eq_sub (memLp_of_finite_singleton _ _ 2), PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp only [smul_eq_mul, Pi.pow_apply, Finset.mul_sum]
  have hsum : ∑ a : α, (μ a).toReal * Y a ^ 2 ≤ ∑ a : α, C * ((μ a).toReal * Y a) :=
    Finset.sum_le_sum fun a _ ↦ by
      rw [mul_left_comm, sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hC a) (h0 a)) ENNReal.toReal_nonneg
  linarith [sq_nonneg (∑ a : α, (μ a).toReal * Y a)]

private lemma abs_softCovering_sub_output_le {U X : Type*} [Fintype U]
    (pU : PMF U) (W : DiscreteChannel U X) (n M : ℕ) [NeZero M] (γ : ℝ)
    (c : Fin M → (Fin n → U)) (x : Fin n → X) :
    let pₙ := PMF.pi fun _ : Fin n ↦ pU
    let qₙ := PMF.pi fun _ : Fin n ↦ channelOutputPMF pU W
    let P₁ := (∑ i : Fin M, scTrunc pU W n γ (c i) x) / (M : ℝ)
    let P₂ := (∑ i : Fin M, scTail pU W n γ (c i) x) / (M : ℝ)
    let Q₁ := ∑ u : Fin n → U, (pₙ u).toReal * scTrunc pU W n γ u x
    let Q₂ := ∑ u : Fin n → U, (pₙ u).toReal * scTail pU W n γ u x
    |(softCoveringOutputPMF n M W c x).toReal - (qₙ x).toReal| ≤ |P₁ - Q₁| + P₂ + Q₂ := by
  intro pₙ qₙ P₁ P₂ Q₁ Q₂
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hP : (softCoveringOutputPMF n M W c x).toReal = P₁ + P₂ := by
    rw [toReal_softCoveringOutputPMF_apply]; dsimp only [P₁, P₂]
    rw [← add_div, ← Finset.sum_add_distrib]; simp_rw [scTrunc_add_scTail]
  have hQ : (qₙ x).toReal = Q₁ + Q₂ := by
    rw [show qₙ x = PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W) x from rfl,
      toReal_channelOutputPMF_pi_eq]
    dsimp only [Q₁, Q₂, pₙ]; rw [← Finset.sum_add_distrib]; simp_rw [← mul_add, scTrunc_add_scTail]
  have hP₂_nn : 0 ≤ P₂ :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ scTail_nonneg _ _ _ _ _ _) hM_pos.le
  have hQ₂_nn : 0 ≤ Q₂ := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (scTail_nonneg _ _ _ _ _ _)
  rw [hP, hQ, show P₁ + P₂ - (Q₁ + Q₂) = (P₁ - Q₁) + (P₂ - Q₂) by ring, add_assoc]
  refine (abs_add_le _ _).trans ?_; gcongr
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hP₂_nn, abs_of_nonneg hQ₂_nn])

end MeasureBridge

/-! ### Expected total-variation soft covering theorem -/

section ExpectedSoftCovering

private lemma softCovering_expected_bounded_le {U X : Type*} [Fintype U] [Fintype X]
    (pU : PMF U) (W : DiscreteChannel U X) (n M : ℕ) [NeZero M] (γ : ℝ) :
    let pₙ := PMF.pi fun _ : Fin n ↦ pU
    let codePMF := PMF.pi fun _ : Fin M ↦ pₙ
    let P₁ := fun (c : Fin M → (Fin n → U)) (x : Fin n → X) ↦
      (∑ i : Fin M, scTrunc pU W n γ (c i) x) / (M : ℝ)
    let Q₁ := fun (x : Fin n → X) ↦
      ∑ u : Fin n → U, (pₙ u).toReal * scTrunc pU W n γ u x
    (∑ c : Fin M → (Fin n → U), (codePMF c).toReal * ∑ x : Fin n → X, |P₁ c x - Q₁ x|) ≤
      Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * γ) / (M : ℝ)) := by
  classical
  intro pₙ codePMF P₁ Q₁
  let qₙ := PMF.pi fun _ : Fin n ↦ channelOutputPMF pU W
  let _ : MeasurableSpace U := ⊤; have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hvar_x : ∀ x : Fin n → X,
      (∑ c : Fin M → (Fin n → U), (codePMF c).toReal * |P₁ c x - Q₁ x|) ≤
        Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * γ) / (M : ℝ)) * (qₙ x).toReal := fun x ↦ by
    let Y : (Fin n → U) → ℝ := fun u ↦ scTrunc pU W n γ u x
    let μ := Measure.pi fun _ : Fin M ↦ pₙ.toMeasure
    have h_mean_Y : (∫ u, Y u ∂pₙ.toMeasure) = Q₁ x := by
      rw [PMF.integral_eq_sum]; simp only [smul_eq_mul]; rfl
    have hP₁_eq : (fun c ↦ P₁ c x) = fun c ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, Y (c i) := by
      funext c; dsimp [P₁, Y]; ring
    have h_mean_P₁ : (∫ c, P₁ c x ∂μ) = Q₁ x := by
      rw [hP₁_eq, integral_const_mul, integral_finsetSum _ fun i _ ↦
        (memLp_of_finite_singleton _ _ 1).integrable le_rfl]
      have heval : ∀ i : Fin M, ∫ c, Y (c i) ∂μ = Q₁ x := fun i ↦
        (integral_pi_eval pₙ.toMeasure i Y).trans h_mean_Y
      simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hM_pos.ne']
    have h_var_P₁ : (∑ c : Fin M → (Fin n → U), (codePMF c).toReal * (P₁ c x - Q₁ x) ^ 2) =
        (M : ℝ)⁻¹ * Var[Y; pₙ.toMeasure] := by
      have hμ : codePMF.toMeasure = μ := toMeasure_pmfPi _
      have hint_sq : (∑ c, (codePMF c).toReal * (P₁ c x - Q₁ x) ^ 2) =
          ∫ c, (P₁ c x - Q₁ x) ^ 2 ∂μ := by
        rw [← hμ, PMF.integral_eq_sum]; simp only [smul_eq_mul]
      rw [hint_sq, ← h_mean_P₁,
        ← variance_eq_integral (measurable_of_finite_singleton _).aemeasurable,
        hP₁_eq, variance_const_mul]
      have hsum_pi := variance_sum_pi (μ := fun _ : Fin M ↦ pₙ.toMeasure) (X := fun _ ↦ Y)
        fun _ ↦ memLp_of_finite_singleton _ _ 2
      rw [show (∑ i : Fin M, fun c : Fin M → (Fin n → U) ↦ Y (c i)) =
          fun c ↦ ∑ i : Fin M, Y (c i) by funext c; simp] at hsum_pi
      rw [hsum_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hM_pos.ne']
    have hQ₁_le : Q₁ x ≤ (qₙ x).toReal := by
      rw [show qₙ x = PMF.pi (fun _ : Fin n ↦ channelOutputPMF pU W) x from rfl,
        toReal_channelOutputPMF_pi_eq]
      exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
        (Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) _) ENNReal.toReal_nonneg
    have hY_le : ∀ u, Y u ≤ (2 : ℝ) ^ ((n : ℝ) * γ) * (qₙ x).toReal := fun u ↦ by
      by_cases hu : (u, x) ∈ channelThresholdSet n pU W ((n : ℝ) * γ)
      · simp only [Y, scTrunc, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu)]; positivity
      · simpa only [Y, scTrunc, Set.indicator_of_mem (Set.mem_compl hu)] using not_lt.mp hu
    have hvar_Y : Var[Y; pₙ.toMeasure] ≤ (2 : ℝ) ^ ((n : ℝ) * γ) * (qₙ x).toReal ^ 2 := by
      refine (variance_le_of_nonneg_le (Y := Y) pₙ
        (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _) hY_le).trans ?_
      rw [h_mean_Y, sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hQ₁_le (by positivity)
    have hsq_le : (∑ c : Fin M → (Fin n → U), (codePMF c).toReal * |P₁ c x - Q₁ x|) ^ 2 ≤
        ((2 : ℝ) ^ ((n : ℝ) * γ) / (M : ℝ)) * (qₙ x).toReal ^ 2 :=
      (sq_sum_pmf_abs_le codePMF _).trans <| by
        rw [h_var_P₁]
        exact (mul_le_mul_of_nonneg_left hvar_Y (inv_nonneg.mpr hM_pos.le)).trans_eq (by ring)
    have hrt := Real.le_sqrt_of_sq_le hsq_le
    rwa [Real.sqrt_mul (div_nonneg (Real.rpow_nonneg (by norm_num) _) hM_pos.le),
      Real.sqrt_sq ENNReal.toReal_nonneg] at hrt
  calc ∑ x : Fin n → X, ∑ c : Fin M → (Fin n → U), (codePMF c).toReal * |P₁ c x - Q₁ x|
      ≤ ∑ x : Fin n → X, Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * γ) / (M : ℝ)) * (qₙ x).toReal :=
          Finset.sum_le_sum fun x _ ↦ hvar_x x
    _ = Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * γ) / (M : ℝ)) := by
          rw [← Finset.mul_sum, qₙ.sum_toReal_eq_one, mul_one]

/-- **Expected total-variation soft covering theorem**: for any discrete channel `W`, input law
`pU`, and codebook rate `R > channelMutualInfo pU W`, any sequence of codebook sizes `M n ≥ 2^{n R}`
drives the expected total-variation distance between the codebook-induced output law
`softCoveringOutputPMF n (M n) W c` and `(p_U W)^{⊗ n}` to zero exponentially fast in `n`. -/
theorem softCovering_expected_tvDist_le_exp {U X : Type*} [Fintype U] [Fintype X]
    (pU : PMF U) (W : DiscreteChannel U X) {R : ℝ} (hR : channelMutualInfo pU W < R)
    (M : ℕ → ℕ) [∀ n, NeZero (M n)]
    (hM : ∀ᶠ (n : ℕ) in Filter.atTop, (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M n : ℝ)) :
    ∃ σ > 0, ∀ᶠ (n : ℕ) in Filter.atTop,
      (∑ c : Fin (M n) → (Fin n → U),
        (PMF.pi (fun _ : Fin (M n) ↦ PMF.pi fun _ : Fin n ↦ pU) c).toReal *
          (pmfL1Dist (softCoveringOutputPMF n (M n) W c)
            (PMF.pi fun _ : Fin n ↦ channelOutputPMF pU W) / 2)) ≤
        Real.exp (-σ * n) := by
  classical
  let γ : ℝ := (channelMutualInfo pU W + R) / 2
  have hγ_gt : channelMutualInfo pU W < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < R := by dsimp [γ]; linarith
  obtain ⟨c_tail, hc_tail_pos, htail⟩ := exists_channelThresholdSet_prob_le_exp pU W hγ_gt
  let c_var := (R - γ) * Real.log 2 / 2
  let σ₀ := min c_var c_tail; let σ := σ₀ / 2
  have hc_var_pos : 0 < c_var := mul_pos (mul_pos (sub_pos.mpr hγ_lt)
    (Real.log_pos (by norm_num))) (by norm_num)
  have hσ_pos : 0 < σ := half_pos (lt_min hc_var_pos hc_tail_pos)
  refine ⟨σ, hσ_pos, ?_⟩
  have h_exp_half : ∀ᶠ (n : ℕ) in Filter.atTop, Real.exp (-σ * n) * (3 / 2 : ℝ) ≤ 1 := by
    filter_upwards [(tendsto_exp_neg_mul_nat hσ_pos).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 2 / 3))] with n hn; linarith
  filter_upwards [hM, h_exp_half] with n hMn hexp_n
  let pₙ := PMF.pi fun _ : Fin n ↦ pU; let qₙ := PMF.pi fun _ : Fin n ↦ channelOutputPMF pU W
  let codePMF := PMF.pi fun _ : Fin (M n) ↦ pₙ
  have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (NeZero.pos (M n))
  let P₁ := fun (c : Fin (M n) → (Fin n → U)) (x : Fin n → X) ↦
    (∑ i : Fin (M n), scTrunc pU W n γ (c i) x) / (M n : ℝ)
  let P₂ := fun (c : Fin (M n) → (Fin n → U)) (x : Fin n → X) ↦
    (∑ i : Fin (M n), scTail pU W n γ (c i) x) / (M n : ℝ)
  let Q₁ := fun x : Fin n → X ↦ ∑ u : Fin n → U, (pₙ u).toReal * scTrunc pU W n γ u x
  let Q₂ := fun x : Fin n → X ↦ ∑ u : Fin n → U, (pₙ u).toReal * scTail pU W n γ u x
  have hL1_pt : ∀ c, pmfL1Dist (softCoveringOutputPMF n (M n) W c) qₙ ≤
      (∑ x, |P₁ c x - Q₁ x|) + (∑ x, P₂ c x) + (∑ x, Q₂ x) := fun c ↦ by
    rw [pmfL1Dist_def]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ ↦ abs_softCovering_sub_output_le pU W n (M n) γ c x
  have hEP₂ : (∑ c, (codePMF c).toReal * ∑ x, P₂ c x) = ∑ x, Q₂ x := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hinner : ∀ i : Fin (M n), (∑ c : Fin (M n) → (Fin n → U),
        (codePMF c).toReal * scTail pU W n γ (c i) x) = Q₂ x := fun i ↦
      sum_pi_eval_mul pₙ (fun u ↦ scTail pU W n γ u x) i
    calc ∑ c, (codePMF c).toReal * P₂ c x
        = (∑ i : Fin (M n), ∑ c, (codePMF c).toReal * scTail pU W n γ (c i) x) / (M n : ℝ) := by
            dsimp [P₂]; simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = Q₂ x := by
            simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_div_cancel_left₀ _ hM_pos.ne'
  have hQ₂_sum : (∑ x, Q₂ x) ≤ Real.exp (-σ₀ * n) :=
    ((channelThresholdSet_upper_sum_eq pU W n γ).symm ▸ htail n).trans <|
      Real.exp_le_exp.mpr (by nlinarith [min_le_right c_var c_tail, Nat.cast_nonneg (α := ℝ) n])
  have hvar_exp : (∑ c, (codePMF c).toReal * ∑ x, |P₁ c x - Q₁ x|) ≤ Real.exp (-σ₀ * n) := by
    refine (softCovering_expected_bounded_le pU W n (M n) γ).trans ?_
    have hdiv : (2 : ℝ) ^ ((n : ℝ) * γ) / (M n : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * (R - γ)) := by
      rw [div_le_iff₀ hM_pos]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left hMn (Real.rpow_nonneg (by norm_num) _))
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have hsq_eq : Real.sqrt ((2 : ℝ) ^ (-(n : ℝ) * (R - γ))) = Real.exp (-c_var * n) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; dsimp [c_var]; ring
    exact ((Real.sqrt_le_sqrt hdiv).trans_eq hsq_eq).trans
      (Real.exp_le_exp.mpr (by nlinarith [min_le_left c_var c_tail, Nat.cast_nonneg (α := ℝ) n]))
  calc (∑ c : Fin (M n) → (Fin n → U), (codePMF c).toReal *
        (pmfL1Dist (softCoveringOutputPMF n (M n) W c) qₙ / 2))
      ≤ ((∑ c, (codePMF c).toReal * ∑ x, |P₁ c x - Q₁ x|) +
          (∑ c, (codePMF c).toReal * ∑ x, P₂ c x) +
          (∑ c, (codePMF c).toReal * ∑ x, Q₂ x)) / 2 := by
          simp_rw [← Finset.sum_add_distrib, ← mul_add, mul_div_assoc', ← Finset.sum_div]
          gcongr with c _; exact hL1_pt c
    _ ≤ Real.exp (-σ₀ * n) * (3 / 2 : ℝ) := by
          rw [hEP₂, ← Finset.sum_mul, codePMF.sum_toReal_eq_one, one_mul]; linarith
    _ ≤ Real.exp (-σ * n) := by
          rw [show Real.exp (-σ₀ * n) * (3 / 2 : ℝ) =
            Real.exp (-σ * n) * (Real.exp (-σ * n) * (3 / 2)) by
              rw [show -σ₀ * n = -σ * n + -σ * n by dsimp [σ]; ring, Real.exp_add]; ring]
          exact (mul_le_mul_of_nonneg_left hexp_n (Real.exp_nonneg _)).trans_eq (mul_one _)

end ExpectedSoftCovering

/-! ### Doubly-exponential strong soft covering theorem -/

section StrongSoftCovering

private lemma sq_sc_eps (γ₁ : ℝ) (n : ℕ) :
    ((1 / (2 * Real.sqrt 2)) * Real.exp (-γ₁ * n)) ^ 2 = (1 / 8 : ℝ) * Real.exp (-2 * γ₁ * n) := by
  have hexp2 : Real.exp (-γ₁ * n) ^ 2 = Real.exp (-2 * γ₁ * n) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num), hexp2]; ring

private lemma eventually_union_bound_le {γ₂ c_exp : ℝ} (hc_exp : c_exp = 2 * γ₂)
    (hγ₂ : 0 < γ₂) (K : ℕ) :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      (((K : ℝ) ^ n + 1) * 2) * Real.exp (-(1 / 32 : ℝ) * Real.exp (c_exp * n)) ≤
        Real.exp (-Real.exp (γ₂ * n)) := by
  let L : ℝ := max (K : ℝ) 1; have hL_ge1 : 1 ≤ L := le_max_right _ _
  let B := Real.log L; let N₁ := Nat.ceil (64 / γ₂) + 1
  let N₂ := Nat.ceil (4 * (B + 1) / γ₂ ^ 2) + 1
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hK_le : ((K : ℝ) ^ n + 1) * 2 ≤ 4 * Real.exp (B * n) := by
    have hKn : (K : ℝ) ^ n ≤ L ^ n := pow_le_pow_left₀ (Nat.cast_nonneg K) (le_max_left _ _) n
    have hLn : L ^ n = Real.exp (B * n) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans_le hL_ge1), mul_comm]
    linarith [one_le_pow₀ (a := L) hL_ge1 (n := n)]
  set u := Real.exp (γ₂ * n)
  have hu_quad := Real.quadratic_le_exp_of_nonneg (mul_nonneg hγ₂.le (Nat.cast_nonneg n))
  have hu_ge64 : 64 ≤ u := by
    have hN : (N₁ : ℝ) ≤ n := by exact_mod_cast hn1
    have hn1_r : 64 / γ₂ ≤ (n : ℝ) := by
      dsimp [N₁] at hN; push_cast at hN; linarith [Nat.le_ceil (64 / γ₂)]
    have : 64 ≤ γ₂ * n := (div_le_iff₀ hγ₂).mp hn1_r |>.trans_eq (mul_comm _ _)
    linarith [sq_nonneg (γ₂ * n)]
  have hu_ge_lin : 2 + B * n ≤ u := by
    have hhn : 1 ≤ (n : ℝ) := by exact_mod_cast (by dsimp [N₁]; omega : 1 ≤ N₁).trans hn1
    have hN : (N₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right N₁ N₂).trans hn
    have hn2_r : 4 * (B + 1) / γ₂ ^ 2 ≤ (n : ℝ) := by
      dsimp [N₂] at hN; push_cast at hN; linarith [Nat.le_ceil (4 * (B + 1) / γ₂ ^ 2)]
    have hmul : 4 * (B + 1) ≤ γ₂ ^ 2 * n :=
      ((div_le_iff₀ (sq_pos_of_pos hγ₂)).mp hn2_r).trans_eq (mul_comm _ _)
    nlinarith [show 2 * (B + 1) * n ≤ (γ₂ * n) ^ 2 / 2 by nlinarith,
      show (2 : ℝ) ≤ 1 + 2 * (n : ℝ) by linarith]
  have hu_sq : Real.exp (c_exp * n) = u ^ 2 := by
    dsimp [u]; rw [hc_exp, sq, ← Real.exp_add]; congr 1; ring
  calc (((K : ℝ) ^ n + 1) * 2) * Real.exp (-(1 / 32 : ℝ) * Real.exp (c_exp * n))
      ≤ (Real.exp 2 * Real.exp (B * n)) * Real.exp (-(1 / 32 : ℝ) * u ^ 2) := by
          rw [hu_sq]; exact mul_le_mul_of_nonneg_right
            (hK_le.trans (mul_le_mul_of_nonneg_right
              (by linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] :
                (4 : ℝ) ≤ Real.exp 2) (Real.exp_nonneg _))) (Real.exp_nonneg _)
    _ = Real.exp (2 + B * n - (1 / 32 : ℝ) * u ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by nlinarith)

private lemma strong_softCovering_bad_bounded_le {U X : Type*} [Finite U] [Finite X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pU : PMF U) (W : DiscreteChannel U X) (n M : ℕ) [NeZero M]
    {R γ γ₁ : ℝ} (hγ_nn : 0 ≤ γ) (hγ₁_pos : 0 < γ₁) (hMn : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M : ℝ))
    (x : Fin n → X) :
    let pₙ := PMF.pi fun _ : Fin n ↦ pU
    let μ := Measure.pi fun _ : Fin M ↦ pₙ.toMeasure
    let Z := scRatio pU W n γ x
    let μZ := ∫ u, Z u ∂pₙ.toMeasure
    let ε₁ := (1 / (2 * Real.sqrt 2)) * Real.exp (-γ₁ * n)
    μ.real {c | (M : ℝ) * ε₁ ≤ |∑ i : Fin M, (Z (c i) - μZ)|} ≤
      2 * Real.exp (-(1 / 32 : ℝ) * Real.exp (((R - γ) * Real.log 2 - 2 * γ₁) * n)) := by
  classical
  let _ := Fintype.ofFinite U; let _ := Fintype.ofFinite X
  intro pₙ μ Z μZ ε₁
  let qₙ := PMF.pi fun _ : Fin n ↦ channelOutputPMF pU W
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hε₁_pos : 0 < ε₁ := by positivity
  by_cases hqx : 0 < (qₙ x).toReal
  · let B : ℝ := (2 : ℝ) ^ ((n : ℝ) * γ)
    have hB_ge1 : 1 ≤ B := Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hγ_nn)
    have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge1
    let Xv : Fin M → (Fin M → (Fin n → U)) → ℝ := fun i c ↦ Z (c i) - μZ
    have h_indep : iIndepFun Xv μ := iIndepFun_pi fun i ↦
      (measurable_of_finite_singleton (fun u ↦ Z u - μZ)).aemeasurable
    have hZ_bounds : ∀ u, 0 ≤ Z u ∧ Z u ≤ B := fun u ↦
      ⟨Set.indicator_nonneg (fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _,
        scRatio_le_two_pow pU W hqx u⟩
    have hμZ_bounds : 0 ≤ μZ ∧ μZ ≤ 1 := by
      dsimp [μZ]; rw [PMF.integral_eq_sum]; simp only [smul_eq_mul]
      refine ⟨Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (hZ_bounds u).1, ?_⟩
      calc ∑ u : Fin n → U, (pₙ u).toReal * Z u
          ≤ ∑ u : Fin n → U, (pₙ u).toReal * ((dmcExtend n W u x).toReal / (qₙ x).toReal) :=
              Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
                (Set.indicator_le_self' (fun _ _ ↦
                  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _) ENNReal.toReal_nonneg
        _ = (∑ u : Fin n → U, (pₙ u).toReal * (dmcExtend n W u x).toReal) / (qₙ x).toReal := by
              simp_rw [← mul_div_assoc, ← Finset.sum_div]
        _ = 1 := by rw [← toReal_channelOutputPMF_pi_eq pU W n x, div_self hqx.ne']
    have hX_mean : ∀ i ∈ (Finset.univ : Finset (Fin M)), μ[Xv i] = 0 := fun i _ ↦ by
      rw [show Xv i = fun c ↦ (fun u ↦ Z u - μZ) (c i) from rfl,
        integral_pi_eval pₙ.toMeasure i (fun u ↦ Z u - μZ),
        integral_sub ((memLp_of_finite_singleton _ _ 1).integrable le_rfl) (integrable_const _)]
      simp [μZ]
    have hX_bd : ∀ i ∈ (Finset.univ : Finset (Fin M)), ∀ᵐ c ∂μ, |Xv i c| ≤ B :=
      fun i _ ↦ ae_of_all _ fun c ↦ by
        dsimp [Xv]; rw [abs_le]
        constructor <;> linarith [hZ_bounds (c i), hμZ_bounds.2.trans hB_ge1]
    set v : ℝ := ∑ i : Fin M, ∫ c, Xv i c ^ 2 ∂μ
    have hv_nn : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun c ↦ sq_nonneg _
    rcases hv_nn.eq_or_lt with hv0 | hv_pos
    · have hL2 : ∀ i ∈ (Finset.univ : Finset (Fin M)), MemLp (Xv i) 2 μ :=
        fun i _ ↦ memLp_of_finite_singleton _ _ 2
      have hpos_ev := h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hv0.symm
        (mul_pos hM_pos hε₁_pos)
      have hneg_indep : iIndepFun (fun i c ↦ -Xv i c) μ :=
        h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
      have hneg_ev := hneg_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        (fun i hi ↦ (hL2 i hi).neg) (by simpa only [neg_sq] using hv0.symm)
        (mul_pos hM_pos hε₁_pos)
      simp only [Finset.sum_neg_distrib] at hneg_ev
      have hsub_abs : {c | (M : ℝ) * ε₁ ≤ |∑ i : Fin M, Xv i c|} ⊆
          {c | (M : ℝ) * ε₁ ≤ ∑ i : Fin M, Xv i c} ∪
            {c | (M : ℝ) * ε₁ ≤ -∑ i : Fin M, Xv i c} := fun _ hc ↦ by
        simpa only [Set.mem_union, Set.mem_ofPred_eq] using le_abs.mp hc
      exact ((measureReal_mono hsub_abs).trans
        ((measureReal_union_le _ _).trans_eq (by rw [hpos_ev, hneg_ev, add_zero]))).trans
        (by positivity)
    · have h_var_i : ∀ i : Fin M, ∫ c, Xv i c ^ 2 ∂μ ≤ B := fun i ↦ by
        rw [show (fun c ↦ Xv i c ^ 2) = fun c ↦ (fun u ↦ (Z u - μZ) ^ 2) (c i) from rfl,
          integral_pi_eval pₙ.toMeasure i (fun u ↦ (Z u - μZ) ^ 2),
          ← variance_eq_integral (measurable_of_finite_singleton _).aemeasurable]
        exact (variance_le_of_nonneg_le pₙ (fun u ↦ (hZ_bounds u).1)
          (fun u ↦ (hZ_bounds u).2)).trans (mul_le_of_le_one_right hB_pos.le hμZ_bounds.2)
      have hv_le : v ≤ (M : ℝ) * B :=
        (Finset.sum_le_sum fun i _ ↦ h_var_i i).trans_eq (by simp)
      have hben := h_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
        (fun i _ ↦ (measurable_of_finite_singleton _).aemeasurable)
        hX_mean hX_bd hB_pos hv_pos (mul_pos hM_pos hε₁_pos).le
      have hbern := exp_neg_bennettRate_le_exp_neg_bernstein hB_pos hv_pos
        (mul_pos hM_pos hε₁_pos).le
      have hexp_le : -((M : ℝ) * ε₁) ^ 2 / (2 * (v + B * ((M : ℝ) * ε₁) / 3)) ≤
          -(1 / 32 : ℝ) * Real.exp (((R - γ) * Real.log 2 - 2 * γ₁) * n) := by
        have hε₁_le1 : ε₁ ≤ 1 := by
          have h1 : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by
            nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
          dsimp [ε₁]; nlinarith [div_le_one_of_le₀ h1 (by positivity),
            Real.exp_le_one_iff.mpr (by nlinarith : -γ₁ * n ≤ 0), Real.exp_pos (-γ₁ * n)]
        have hstep1 : ((M : ℝ) * ε₁ ^ 2) / (4 * B) ≤
            ((M : ℝ) * ε₁) ^ 2 / (2 * (v + B * ((M : ℝ) * ε₁) / 3)) := by
          rw [show ((M : ℝ) * ε₁ ^ 2) / (4 * B) = ((M : ℝ) * ε₁) ^ 2 / (4 * (M : ℝ) * B) by
            field_simp [hM_pos.ne', hB_pos.ne']]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
        have hMB : Real.exp ((R - γ) * Real.log 2 * n) ≤ (M : ℝ) / B := by
          rw [le_div_iff₀ hB_pos, show Real.exp ((R - γ) * Real.log 2 * n) =
            (2 : ℝ) ^ ((n : ℝ) * (R - γ)) by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring]
          refine le_trans (le_of_eq ?_) hMn
          dsimp [B]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have hstep2 : (1 / 32 : ℝ) * Real.exp (((R - γ) * Real.log 2 - 2 * γ₁) * n) ≤
            ((M : ℝ) * ε₁ ^ 2) / (4 * B) := by
          rw [show ((M : ℝ) * ε₁ ^ 2) / (4 * B) = ((M : ℝ) / B) * (ε₁ ^ 2 / 4) by ring,
            sq_sc_eps γ₁ n, show ((R - γ) * Real.log 2 - 2 * γ₁) * n =
              (R - γ) * Real.log 2 * n + (-2 * γ₁ * n) by ring, Real.exp_add]
          exact (mul_le_mul_of_nonneg_right hMB (by positivity)).trans_eq' (by ring)
        rw [neg_div]; linarith
      exact hben.trans (mul_le_mul_of_nonneg_left (hbern.trans (Real.exp_le_exp.mpr hexp_le))
        (by norm_num))
  · have hZ0 : ∀ u, Z u = 0 := fun u ↦
      scRatio_eq_zero_of_output_eq_zero pU W (le_antisymm (not_lt.mp hqx) ENNReal.toReal_nonneg) u
    have hμ0 : μZ = 0 := by dsimp [μZ]; simp [hZ0]
    rw [show {c : Fin M → (Fin n → U) | (M : ℝ) * ε₁ ≤ |∑ i : Fin M, (Z (c i) - μZ)|} = ∅ by
      ext c; simp [hZ0, hμ0, not_le.mpr (mul_pos hM_pos hε₁_pos)], measureReal_empty]
    positivity

private lemma strong_softCovering_bad_tail_le {U X : Type*} [Finite U] [Fintype X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pU : PMF U) (W : DiscreteChannel U X) (n M : ℕ) [NeZero M]
    {R γ γ₁ : ℝ} (hγ_nn : 0 ≤ γ) (hMn : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M : ℝ)) :
    let pₙ := PMF.pi fun _ : Fin n ↦ pU
    let μ := Measure.pi fun _ : Fin M ↦ pₙ.toMeasure
    let T : (Fin n → U) → ℝ := fun u ↦ ∑ x : Fin n → X, scTail pU W n γ u x
    let fTail : (Fin M → (Fin n → U)) → ℝ := fun c ↦ (∑ i : Fin M, T (c i)) / (M : ℝ)
    let ε₁ := (1 / (2 * Real.sqrt 2)) * Real.exp (-γ₁ * n)
    μ.real {c | ε₁ ≤ fTail c - ∫ c', fTail c' ∂μ} ≤
      2 * Real.exp (-(1 / 32 : ℝ) * Real.exp (((R - γ) * Real.log 2 - 2 * γ₁) * n)) := by
  let _ := Fintype.ofFinite U
  intro pₙ μ T fTail ε₁
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hT_bounds : ∀ u, 0 ≤ T u ∧ T u ≤ 1 := fun u ↦
    ⟨Finset.sum_nonneg fun _ _ ↦ scTail_nonneg _ _ _ _ _ _,
      (Finset.sum_le_sum fun x _ ↦
        (Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) _ :
          scTail pU W n γ u x ≤ (dmcExtend n W u x).toReal)).trans_eq
        (dmcExtend n W u).sum_toReal_eq_one⟩
  have hf_bd : HasBoundedDifferences fTail (fun _ : Fin M ↦ 1 / (M : ℝ)) := by
    rw [show fTail = fun c : Fin M → (Fin n → U) ↦ ∑ i : Fin M, T (c i) / (M : ℝ) by
      funext c; dsimp [fTail]; rw [← Finset.sum_div]]
    refine hasBoundedDifferences_sum_coord (g := fun _ u ↦ T u / (M : ℝ)) fun _ u u' ↦ ?_
    rw [← sub_div, abs_div, abs_of_pos hM_pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by linarith [hT_bounds u, hT_bounds u'], by linarith [hT_bounds u, hT_bounds u']⟩) hM_pos.le
  have hmcd := hf_bd.measureReal_sub_integral_ge_le (fun _ : Fin M ↦ pₙ.toMeasure)
    (measurable_of_finite_singleton fTail) hε₁_pos.le
  rw [show (∑ _i : Fin M, (1 / (M : ℝ)) ^ 2) = 1 / (M : ℝ) by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hM_pos.ne']] at hmcd
  have h2R : Real.exp ((R - γ) * Real.log 2 * n) ≤ (M : ℝ) := by
    refine le_trans ?_ hMn; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hγlog : 0 ≤ γ * Real.log 2 :=
      mul_nonneg hγ_nn (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hexp_le : -2 * ε₁ ^ 2 / (1 / (M : ℝ)) ≤
      -(1 / 32 : ℝ) * Real.exp (((R - γ) * Real.log 2 - 2 * γ₁) * n) := by
    rw [show -2 * ε₁ ^ 2 / (1 / (M : ℝ)) = -(2 * (M : ℝ) * ε₁ ^ 2) by field_simp [hM_pos.ne'],
      sq_sc_eps γ₁ n]
    have hle : (1 / 32 : ℝ) * Real.exp (((R - γ) * Real.log 2 - 2 * γ₁) * n) ≤
        (1 / 4 : ℝ) * Real.exp ((R - γ) * Real.log 2 * n) * Real.exp (-2 * γ₁ * n) := by
      rw [mul_assoc, ← Real.exp_add, show (R - γ) * Real.log 2 * n + -2 * γ₁ * n =
        ((R - γ) * Real.log 2 - 2 * γ₁) * n by ring]
      linarith [Real.exp_pos (((R - γ) * Real.log 2 - 2 * γ₁) * n)]
    nlinarith [Real.exp_pos (-2 * γ₁ * n)]
  exact hmcd.trans ((Real.exp_le_exp.mpr hexp_le).trans
    (le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num)))

private lemma strong_softCovering_good_tv_le {U X : Type*} [Fintype U] [Fintype X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pU : PMF U) (W : DiscreteChannel U X) (n M : ℕ) [NeZero M] {γ γ₁ c_tail : ℝ}
    (htail : (∑ z : (Fin n → U) × (Fin n → X),
      (channelThresholdSet n pU W ((n : ℝ) * γ)).indicator
        (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ pU) (dmcExtend n W) z).toReal) z) ≤
      Real.exp (-c_tail * n))
    (htail_n : Real.exp (-c_tail * n) ≤ (1 / (2 * Real.sqrt 2)) * Real.exp (-γ₁ * n))
    {c : Fin M → (Fin n → U)}
    (hcsupp : c ∈ (PMF.pi fun _ : Fin M ↦ PMF.pi fun _ : Fin n ↦ pU).support)
    (hgoodX : ∀ x : Fin n → X,
      |∑ i : Fin M, (scRatio pU W n γ x (c i) -
        ∫ u, scRatio pU W n γ x u ∂(PMF.pi fun _ : Fin n ↦ pU).toMeasure)| <
        (M : ℝ) * ((1 / (2 * Real.sqrt 2)) * Real.exp (-γ₁ * n)))
    (hgoodT :
      (∑ i : Fin M, ∑ x : Fin n → X, scTail pU W n γ (c i) x) / (M : ℝ) -
      ∫ c', (∑ i : Fin M, ∑ x : Fin n → X, scTail pU W n γ (c' i) x) / (M : ℝ)
        ∂Measure.pi (fun _ : Fin M ↦ (PMF.pi fun _ : Fin n ↦ pU).toMeasure) <
        (1 / (2 * Real.sqrt 2)) * Real.exp (-γ₁ * n)) :
    pmfL1Dist (softCoveringOutputPMF n M W c)
      (PMF.pi fun _ : Fin n ↦ channelOutputPMF pU W) / 2 ≤
      (1 / Real.sqrt 2) * Real.exp (-γ₁ * n) := by
  let pₙ := PMF.pi fun _ : Fin n ↦ pU; let qₙ := PMF.pi fun _ : Fin n ↦ channelOutputPMF pU W
  let codePMF := PMF.pi fun _ : Fin M ↦ pₙ; let μ := Measure.pi fun _ : Fin M ↦ pₙ.toMeasure
  let ε₁ := (1 / (2 * Real.sqrt 2)) * Real.exp (-γ₁ * n)
  let T : (Fin n → U) → ℝ := fun u ↦ ∑ x : Fin n → X, scTail pU W n γ u x
  let fTail : (Fin M → (Fin n → U)) → ℝ := fun c' ↦ (∑ i : Fin M, T (c' i)) / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hci_pos : ∀ i : Fin M, 0 < (pₙ (c i)).toReal := fun i ↦ by
    have hpi : pₙ (c i) ≠ 0 := fun h0 ↦ (codePMF.mem_support_iff c).mp hcsupp <| by
      change PMF.pi (fun _ : Fin M ↦ pₙ) c = 0
      rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    exact ENNReal.toReal_pos hpi (pₙ.apply_ne_top (c i))
  have hfTail_int : (∫ c', fTail c' ∂μ) ≤ Real.exp (-c_tail * n) := by
    have hmean_T : ∫ u, T u ∂pₙ.toMeasure ≤ Real.exp (-c_tail * n) := by
      rw [PMF.integral_eq_sum]; simp only [smul_eq_mul, T, Finset.mul_sum]
      rw [Finset.sum_comm, channelThresholdSet_upper_sum_eq pU W n γ]; exact htail
    rw [show fTail = fun c' ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, T (c' i) by funext c'; dsimp [fTail]; ring,
      integral_const_mul, integral_finsetSum _ fun i _ ↦
        (memLp_of_finite_singleton _ _ 1).integrable le_rfl]
    have heval : ∀ i : Fin M, ∫ c', T (c' i) ∂μ = ∫ u, T u ∂pₙ.toMeasure := fun i ↦
      integral_pi_eval pₙ.toMeasure i T
    simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rwa [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
  have hterm : ∀ x : Fin n → X,
      |(softCoveringOutputPMF n M W c x).toReal - (qₙ x).toReal| ≤ (qₙ x).toReal * ε₁ +
        ((∑ i : Fin M, scTail pU W n γ (c i) x) / (M : ℝ)) +
        (∑ u : Fin n → U, (pₙ u).toReal * scTail pU W n γ u x) := fun x ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := qₙ x)) with hqx0 | hqx_pos
    · have hd0 : ∀ i : Fin M, (dmcExtend n W (c i) x).toReal = 0 := fun i ↦
        dmcExtend_eq_zero_of_output_eq_zero pU W hqx0.symm (hci_pos i)
      have hP0 : (softCoveringOutputPMF n M W c x).toReal = 0 := by
        rw [toReal_softCoveringOutputPMF_apply]; simp only [hd0, Finset.sum_const_zero, zero_div]
      rw [hP0, ← hqx0, sub_zero, abs_zero, zero_mul, zero_add]
      exact add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ scTail_nonneg _ _ _ _ _ _)
        hM_pos.le) (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (scTail_nonneg _ _ _ _ _ _))
    · let Z := scRatio pU W n γ x; let μZ := ∫ u, Z u ∂pₙ.toMeasure
      let P₁x := (∑ i : Fin M, scTrunc pU W n γ (c i) x) / (M : ℝ)
      let Q₁x := ∑ u : Fin n → U, (pₙ u).toReal * scTrunc pU W n γ u x
      have hmul_Z : ∀ u, (qₙ x).toReal * Z u = scTrunc pU W n γ u x :=
        scRatio_mul_output pU W hqx_pos.ne'
      have hdiff_le : |P₁x - Q₁x| ≤ (qₙ x).toReal * ε₁ := by
        rw [show P₁x = (qₙ x).toReal * ((∑ i : Fin M, Z (c i)) / (M : ℝ)) by
            dsimp only [P₁x]; rw [mul_div_assoc', Finset.mul_sum]; simp_rw [hmul_Z],
          show Q₁x = (qₙ x).toReal * μZ by
            dsimp only [Q₁x, μZ]; rw [PMF.integral_eq_sum]; simp only [smul_eq_mul, Finset.mul_sum]
            simp_rw [mul_left_comm (qₙ x).toReal (pₙ _).toReal, hmul_Z],
          ← mul_sub, abs_mul, abs_of_pos hqx_pos]
        refine mul_le_mul_of_nonneg_left ?_ hqx_pos.le
        rw [show (∑ i : Fin M, Z (c i)) / (M : ℝ) - μZ = (∑ i : Fin M, (Z (c i) - μZ)) / (M : ℝ)
          by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hM_pos.ne'],
          abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
        exact (hgoodX x).le.trans_eq (mul_comm _ _)
      linarith [abs_softCovering_sub_output_le pU W n M γ c x]
  have hQ₂_sum : (∑ x : Fin n → X, ∑ u : Fin n → U,
      (pₙ u).toReal * scTail pU W n γ u x) ≤ Real.exp (-c_tail * n) :=
    (channelThresholdSet_upper_sum_eq pU W n γ).symm ▸ htail
  have hf_sum : (∑ x : Fin n → X, (∑ i : Fin M, scTail pU W n γ (c i) x) / (M : ℝ)) = fTail c := by
    dsimp [fTail, T]; rw [← Finset.sum_div]; congr 1; exact Finset.sum_comm
  calc pmfL1Dist (softCoveringOutputPMF n M W c) qₙ / 2
      ≤ ((∑ x, (qₙ x).toReal * ε₁) + fTail c + Real.exp (-c_tail * n)) / 2 := by
          rw [pmfL1Dist_def]; gcongr
          refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans ?_
          simp_rw [Finset.sum_add_distrib, hf_sum]; gcongr
    _ ≤ (ε₁ + (ε₁ + Real.exp (-c_tail * n)) + Real.exp (-c_tail * n)) / 2 := by
          rw [← Finset.sum_mul, qₙ.sum_toReal_eq_one, one_mul]; gcongr; linarith
    _ ≤ (1 / Real.sqrt 2) * Real.exp (-γ₁ * n) := by
          have : ε₁ + ε₁ = (1 / Real.sqrt 2) * Real.exp (-γ₁ * n) := by dsimp [ε₁]; ring
          linarith

/-- **Doubly-exponential strong soft covering theorem**: for any discrete channel `W`, input law
`pU`, and rate `R > channelMutualInfo pU W`, any codebook size sequence `M n ≥ 2^{n R}` satisfies a
doubly-exponential tail bound on the random-codebook failure probability that the output total
variation distance exceeds `(1 / √2) exp (-γ₁ n)`. -/
theorem strong_softCovering_prob_le_exp_exp {U X : Type*} [Fintype U] [Fintype X]
    (pU : PMF U) (W : DiscreteChannel U X) {R : ℝ} (hR : channelMutualInfo pU W < R)
    (M : ℕ → ℕ) [∀ n, NeZero (M n)]
    (hM : ∀ᶠ (n : ℕ) in Filter.atTop, (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M n : ℝ)) :
    ∃ γ₁ > 0, ∃ γ₂ > 0, ∀ᶠ (n : ℕ) in Filter.atTop,
      (∑ c : Fin (M n) → (Fin n → U),
        if (1 / Real.sqrt 2) * Real.exp (-γ₁ * n) <
            pmfL1Dist (softCoveringOutputPMF n (M n) W c)
              (PMF.pi fun _ : Fin n ↦ channelOutputPMF pU W) / 2
        then (PMF.pi (fun _ : Fin (M n) ↦ PMF.pi fun _ : Fin n ↦ pU) c).toReal
        else 0) ≤
        Real.exp (-Real.exp (γ₂ * n)) := by
  classical
  let γ : ℝ := (channelMutualInfo pU W + R) / 2
  have hγ_gt : channelMutualInfo pU W < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < R := by dsimp [γ]; linarith
  have hγ_nn : 0 ≤ γ := by linarith [channelMutualInfo_nonneg pU W]
  obtain ⟨c_tail, hc_tail_pos, htail⟩ := exists_channelThresholdSet_prob_le_exp pU W hγ_gt
  let c_rate := (R - γ) * Real.log 2; let γ₁ := min (c_rate / 4) (c_tail / 2)
  have hc_rate_pos : 0 < c_rate := mul_pos (sub_pos.mpr hγ_lt) (Real.log_pos (by norm_num))
  have hγ₁_pos : 0 < γ₁ := lt_min (by positivity) (by positivity)
  let c_exp := c_rate - 2 * γ₁; let γ₂ := c_exp / 2
  have hγ₂_pos : 0 < γ₂ := half_pos <| by linarith [min_le_left (c_rate / 4) (c_tail / 2)]
  refine ⟨γ₁, hγ₁_pos, γ₂, hγ₂_pos, ?_⟩
  have htail_ev : ∀ᶠ (n : ℕ) in Filter.atTop,
      Real.exp (-c_tail * n) ≤ (1 / (2 * Real.sqrt 2)) * Real.exp (-γ₁ * n) := by
    have hc_diff : 0 < c_tail - γ₁ := by linarith [min_le_right (c_rate / 4) (c_tail / 2)]
    filter_upwards [(tendsto_exp_neg_mul_nat hc_diff).eventually
      (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt 2)))] with n hn
    rw [show -c_tail * n = -(c_tail - γ₁) * n + -γ₁ * n by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hn.le (Real.exp_nonneg _)
  have hunion_ev := eventually_union_bound_le (γ₂ := γ₂) (c_exp := c_exp) (by dsimp [γ₂]; ring)
    hγ₂_pos (Fintype.card X)
  filter_upwards [hM, htail_ev, hunion_ev] with n hMn htail_n hunion_n
  let _ : MeasurableSpace U := ⊤; have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  let pₙ := PMF.pi fun _ : Fin n ↦ pU; let qₙ := PMF.pi fun _ : Fin n ↦ channelOutputPMF pU W
  let codePMF := PMF.pi fun _ : Fin (M n) ↦ pₙ; let μ := Measure.pi fun _ : Fin (M n) ↦ pₙ.toMeasure
  let ε₁ := (1 / (2 * Real.sqrt 2)) * Real.exp (-γ₁ * n)
  let Z := scRatio pU W n γ; let μZ := fun x ↦ ∫ u, Z x u ∂pₙ.toMeasure
  let T := fun u ↦ ∑ x : Fin n → X, scTail pU W n γ u x
  let fTail := fun c : Fin (M n) → (Fin n → U) ↦ (∑ i : Fin (M n), T (c i)) / (M n : ℝ)
  let E : Set (Fin (M n) → (Fin n → U)) :=
    {c | (1 / Real.sqrt 2) * Real.exp (-γ₁ * n) <
      pmfL1Dist (softCoveringOutputPMF n (M n) W c) qₙ / 2}
  let badX := fun x : Fin n → X ↦ {c : Fin (M n) → (Fin n → U) |
    (M n : ℝ) * ε₁ ≤ |∑ i : Fin (M n), (Z x (c i) - μZ x)|}
  let badT := {c : Fin (M n) → (Fin n → U) | ε₁ ≤ fTail c - ∫ c', fTail c' ∂μ}
  have hsub : E ∩ codePMF.support ⊆ (⋃ x : Fin n → X, badX x) ∪ badT := by
    intro c ⟨hcE, hcsupp⟩; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, badX, badT,
      Set.mem_ofPred_eq, not_le] at hnot
    exact not_lt_of_ge
      (strong_softCovering_good_tv_le pU W n (M n) (htail n) htail_n hcsupp hnot.1 hnot.2) hcE
  have hsum_eq : (∑ c : Fin (M n) → (Fin n → U),
      if c ∈ E then (codePMF c).toReal else 0) = μ.real (E ∩ codePMF.support) := by
    have hμ : codePMF.toMeasure = μ := toMeasure_pmfPi _
    rw [← hμ, pmf_toMeasure_real_pred]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hs : c ∈ codePMF.support
    · simp [hs]
    · simp [hs, (by simpa [PMF.mem_support_iff] using hs : codePMF c = 0)]
  calc (∑ c : Fin (M n) → (Fin n → U),
        if (1 / Real.sqrt 2) * Real.exp (-γ₁ * n) <
            pmfL1Dist (softCoveringOutputPMF n (M n) W c) qₙ / 2
        then (codePMF c).toReal else 0)
      = μ.real (E ∩ codePMF.support) := hsum_eq
    _ ≤ (∑ x : Fin n → X, μ.real (badX x)) + μ.real badT := by
          refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_); gcongr
          simp_rw [measureReal_def, ← ENNReal.toReal_sum fun x _ ↦ measure_ne_top μ (badX x)]
          exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun x _ ↦ measure_ne_top μ _)
            ((measure_iUnion_le badX).trans_eq (tsum_fintype _))
    _ ≤ (((Fintype.card X : ℝ) ^ n + 1) * 2) *
          Real.exp (-(1 / 32 : ℝ) * Real.exp (c_exp * n)) := by
          refine (add_le_add (Finset.sum_le_sum fun x _ ↦
            strong_softCovering_bad_bounded_le pU W n (M n) hγ_nn hγ₁_pos hMn x)
            (strong_softCovering_bad_tail_le pU W n (M n) hγ_nn hMn)).trans_eq ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]; ring
    _ ≤ Real.exp (-Real.exp (γ₂ * n)) := hunion_n

end StrongSoftCovering

/-! ### Non-vacuity and contraction witnesses -/

section Witnesses

/-- **Strict contraction witness for $\ell_1$ data processing**: pushing `PMF.pure true` and
`PMF.pure false` through `binarySymmetricChannel (1 / 4)` strictly reduces `pmfL1Dist` from
`2` to `1`. -/
theorem exists_pmfL1Dist_bind_lt :
    ∃ (p q : PMF Bool) (W : DiscreteChannel Bool Bool),
      Nontrivial Bool ∧
        0 < pmfL1Dist (p.bind W) (q.bind W) ∧
        pmfL1Dist (p.bind W) (q.bind W) < pmfL1Dist p q := by
  let W := binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)
  refine ⟨PMF.pure true, PMF.pure false, W, inferInstance, ?_⟩
  rw [pmfL1Dist_def, Fintype.sum_bool, PMF.pure_bind, PMF.pure_bind, pmfL1Dist_def,
    Fintype.sum_bool]
  simp only [W, toReal_binarySymmetricChannel_apply, PMF.pure_apply]; norm_num

/-- **Binary symmetric channel soft covering witness**: for `binarySymmetricChannel (1 / 4)` with
uniform input `PMF.uniformFintype Bool` and sub-alphabet rate `R = 1 / 4` (satisfying
`I(p_U, W) < 1 / 4 < log₂ 2`), the codebook sequence `M n = ⌈2 ^ (n / 4)⌉₊` has size strictly
smaller than `2 ^ n` for `n ≥ 2` and satisfies the doubly-exponential strong soft covering bound. -/
theorem exists_binarySymmetricChannel_softCovering (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1) :
    ∃ (pU : PMF Bool) (M : ℕ → ℕ) (_ : ∀ n, NeZero (M n)),
      Nontrivial Bool ∧
        channelMutualInfo pU (binarySymmetricChannel (1 / 4) h0 h1) < 1 / 4 ∧
        (∀ n : ℕ, (2 : ℝ) ^ ((n : ℝ) * (1 / 4)) ≤ (M n : ℝ)) ∧
        (∀ n : ℕ, 2 ≤ n → M n < 2 ^ n) ∧
        ∃ γ₁ > 0, ∃ γ₂ > 0, ∀ᶠ (n : ℕ) in Filter.atTop,
          (∑ c : Fin (M n) → (Fin n → Bool),
            if (1 / Real.sqrt 2) * Real.exp (-γ₁ * n) <
                pmfL1Dist (softCoveringOutputPMF n (M n) (binarySymmetricChannel (1 / 4) h0 h1) c)
                  (PMF.pi fun _ : Fin n ↦
                    channelOutputPMF pU (binarySymmetricChannel (1 / 4) h0 h1)) / 2
            then (PMF.pi (fun _ : Fin (M n) ↦ PMF.pi fun _ : Fin n ↦ pU) c).toReal
            else 0) ≤
            Real.exp (-Real.exp (γ₂ * n)) := by
  let pU := PMF.uniformFintype Bool; let W := binarySymmetricChannel (1 / 4) h0 h1
  let M : ℕ → ℕ := fun n ↦ ⌈(2 : ℝ) ^ ((n : ℝ) * (1 / 4))⌉₊
  have hM_nz : ∀ n, NeZero (M n) := fun n ↦
    ⟨(Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'⟩
  have hI_lt : channelMutualInfo pU W < 1 / 4 := by
    rw [channelMutualInfo_uniformFintype_binarySymmetricChannel]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h27 : 3 * Real.log 3 < 5 * Real.log 2 := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        Real.log_lt_log (by norm_num) (show (3 : ℝ) ^ 3 < 2 ^ 5 by norm_num)
    have hq : Real.qaryEntropyBase 2 (1 / 4) = 2 - (3 / 4 : ℝ) * (Real.log 3 / Real.log 2) := by
      rw [Real.qaryEntropyBase_eq_logb]
      simp only [Nat.cast_ofNat, Real.logb, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one,
        show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num]
      rw [show Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) by
            rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring,
        show Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 by
          rw [div_eq_mul_inv, Real.log_mul (by norm_num) (by norm_num),
            show (4 : ℝ)⁻¹ = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring]
      field_simp [hlog2.ne']; ring
    linarith [(div_lt_iff₀ hlog2).mpr (by linarith : Real.log 3 < (5 / 3) * Real.log 2)]
  have hM_ge : ∀ n : ℕ, (2 : ℝ) ^ ((n : ℝ) * (1 / 4)) ≤ (M n : ℝ) := fun n ↦ Nat.le_ceil _
  have hM_lt : ∀ n : ℕ, 2 ≤ n → M n < 2 ^ n := fun n hn ↦ by
    have hceil : (M n : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (1 / 4)) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by norm_num) _)
    have hpow1 : (2 : ℝ) ^ ((n : ℝ) * (1 / 4)) ≤ (2 : ℝ) ^ n / 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (show (n : ℝ) * (1 / 4) ≤ (n : ℝ) - 1 by
          linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn])).trans_eq (by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast])
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hn : (2 : ℕ) ^ 2 ≤ 2 ^ n)
    exact_mod_cast (by push_cast; linarith : (M n : ℝ) < (2 ^ n : ℕ))
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hbound⟩ :=
    strong_softCovering_prob_le_exp_exp pU W hI_lt M (Filter.Eventually.of_forall hM_ge)
  exact ⟨pU, M, hM_nz, inferInstance, hI_lt, hM_ge, hM_lt, γ₁, hγ₁, γ₂, hγ₂, hbound⟩

end Witnesses

end InformationTheory

end
