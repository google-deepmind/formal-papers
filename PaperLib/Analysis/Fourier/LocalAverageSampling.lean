module

public import PaperLib.Analysis.Fourier.BandLimitedSinc

import PaperLib.Analysis.Fourier.DuffinSchaeffer
import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Separated Sampling Grids, Bessel Midpoint Synthesis, and Local-Average Reconstruction

This module develops one-dimensional local-average irregular sampling and iterative reconstruction
for continuous real $\sigma$-band-limited signals $f \in B_\sigma(\mathbb{R})$ ($\sigma > 0$)
across separated partitions $(t_k)_{k \in \mathbb{Z}}$ of $\mathbb{R}$:

1. **Separated sampling grids, local averages, and Bessel midpoint synthesis**:
   `MeasureTheory.IsSeparatedSamplingGrid`, `MeasureTheory.localAverageSeq`, and
   `MeasureTheory.sincMidpointSynthesis`, proving strict monotonicity, divergence to $\pm\infty$,
   and $T_{\min}$-separation of interval midpoints, $\ell^2(\mathbb{Z})$ boundedness of local
   integrals, unconditional $L^2(\mathbb{R})$ Bessel convergence of midpoint sinc series,
   continuity and $\sigma$-band-limitedness of synthesized signals, and finite-support $L^2$
   norm bounds.
2. **Gröchenig's contraction and iterative reconstruction**:
   combining compact-interval midpoint Wirtinger bounds (`BandLimitedSinc`) with the $L^2$
   Bernstein derivative inequality to establish the sharp contraction estimate
   $\|f - S_{\sigma, t}(L_t f)\|_{L^2(\mathbb{R})} \le \frac{T_{\max}\sigma}{\pi}\|f\|_{L^2}$,
   Neumann-series iterative reconstruction `MeasureTheory.localAverageIter`, geometric convergence
   under the sub-Nyquist gap condition $T_{\max}\sigma < \pi$, $\ell^2$-perturbation stability,
   and a half-Nyquist uniform lattice benchmark witness.

All declarations are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.IsSeparatedSamplingGrid`, `MeasureTheory.isSeparatedSamplingGrid_def`,
  `MeasureTheory.isSeparatedSamplingGrid_iff`,
  `MeasureTheory.IsSeparatedSamplingGrid.strictMono`,
  `MeasureTheory.IsSeparatedSamplingGrid.tendsto_atTop`,
  `MeasureTheory.IsSeparatedSamplingGrid.tendsto_atBot`,
  `MeasureTheory.IsSeparatedSamplingGrid.midpoint_sep`
* `MeasureTheory.localAverageSeq`, `MeasureTheory.localAverageSeq_def`,
  `MeasureTheory.localAverageSeq_apply`, `MeasureTheory.memℓp_localAverageSeq`,
  `MeasureTheory.tsum_localAverageSeq_sq_le`
* `MeasureTheory.sincMidpointSynthesis`, `MeasureTheory.sincMidpointSynthesis_def`,
  `MeasureTheory.sincMidpointSynthesis_apply`, `MeasureTheory.continuous_sincMidpointSynthesis`,
  `MeasureTheory.isRealBandLimited_sincMidpointSynthesis`,
  `MeasureTheory.hasSum_sincMidpointSynthesis_toLp`,
  `MeasureTheory.norm_sincMidpointSynthesis_toLp_le_of_finset_support`
* `MeasureTheory.norm_sub_sincMidpointSynthesis_localAverageSeq_le`,
  `MeasureTheory.localAverageIter`, `MeasureTheory.localAverageIter_zero`,
  `MeasureTheory.localAverageIter_succ`, `MeasureTheory.isRealBandLimited_localAverageIter`,
  `MeasureTheory.continuous_localAverageIter`, `MeasureTheory.norm_sub_localAverageIter_le`,
  `MeasureTheory.tendsto_localAverageIter_toLp`, `MeasureTheory.norm_localAverageIter_sub_le`,
  `MeasureTheory.norm_sub_localAverageIter_of_perturbed_le`
* `MeasureTheory.isSeparatedSamplingGrid_uniform_half_nyquist`,
  `MeasureTheory.exists_separatedSamplingGrid_contraction_witness`

## References

* Dorian Florescu, Ayush Bhandari, *Time Encoding via Unlimited Sampling: Theory, Algorithms and
  Hardware Validation*, arXiv:2208.10234 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate lp

namespace MeasureTheory

/-! ### 1. Separated Sampling Grids, Local Averages, and Bessel Midpoint Synthesis -/

section SamplingGridAndSynthesis

private lemma lp_real_norm_sq_eq_integral (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, (g x) ^ 2 := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℝ) g).symm, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])

private lemma lp_complex_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) g).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

/-- A sequence `t : ℤ → ℝ` is a `(Tmin, Tmax)`-separated sampling grid if `0 < Tmin ≤ Tmax` and
every increment satisfies `Tmin ≤ t (k + 1) - t k ≤ Tmax`. -/
def IsSeparatedSamplingGrid (Tmin Tmax : ℝ) (t : ℤ → ℝ) : Prop :=
  0 < Tmin ∧ Tmin ≤ Tmax ∧ ∀ k : ℤ, Tmin ≤ t (k + 1) - t k ∧ t (k + 1) - t k ≤ Tmax

/-- Definitional unfolding of `IsSeparatedSamplingGrid`. -/
theorem isSeparatedSamplingGrid_def (Tmin Tmax : ℝ) (t : ℤ → ℝ) :
    IsSeparatedSamplingGrid Tmin Tmax t =
      (0 < Tmin ∧ Tmin ≤ Tmax ∧ ∀ k : ℤ, Tmin ≤ t (k + 1) - t k ∧ t (k + 1) - t k ≤ Tmax) := by
  unfold IsSeparatedSamplingGrid; rfl

/-- Equivalence characterization of `IsSeparatedSamplingGrid`. -/
@[simp, grind =]
theorem isSeparatedSamplingGrid_iff {Tmin Tmax : ℝ} {t : ℤ → ℝ} :
    IsSeparatedSamplingGrid Tmin Tmax t ↔
      0 < Tmin ∧ Tmin ≤ Tmax ∧ ∀ k : ℤ, Tmin ≤ t (k + 1) - t k ∧ t (k + 1) - t k ≤ Tmax := by
  unfold IsSeparatedSamplingGrid; rfl

private lemma IsSeparatedSamplingGrid.sub_ge_mul {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {j k : ℤ} (hjk : j ≤ k) :
    ((k - j : ℤ) : ℝ) * Tmin ≤ t k - t j := by
  obtain ⟨n, rfl⟩ := Int.le.dest hjk
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : j ≤ j + (n : ℤ) := Int.le_add_of_nonneg_right (Int.natCast_nonneg n)
    have hstep := (ht.2.2 (j + (n : ℤ))).1
    have h1 : j + ((n + 1 : ℕ) : ℤ) = j + (n : ℤ) + 1 := by omega
    have hcast : ((j + (n : ℤ) + 1 - j : ℤ) : ℝ) * Tmin =
        ((j + (n : ℤ) - j : ℤ) : ℝ) * Tmin + Tmin := by
      push_cast; ring
    rw [h1, hcast]
    linarith [ih hle]

/-- Every `(Tmin, Tmax)`-separated sampling grid is strictly increasing. -/
theorem IsSeparatedSamplingGrid.strictMono {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) : StrictMono t := by
  intro j k hjk
  have h1 : (1 : ℤ) ≤ k - j := by omega
  have hle := ht.sub_ge_mul hjk.le
  have hpos : 0 < ((k - j : ℤ) : ℝ) * Tmin :=
    mul_pos (by exact_mod_cast (Int.lt_of_lt_of_le Int.zero_lt_one h1)) ht.1
  linarith

/-- A separated sampling grid diverges to `+∞` as `k → +∞`. -/
theorem IsSeparatedSamplingGrid.tendsto_atTop {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) : Tendsto t atTop atTop := by
  refine tendsto_atTop_mono' atTop
    (f₁ := fun k : ℤ ↦ t 0 + (k : ℝ) * Tmin) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℤ)] with k hk
    have h := ht.sub_ge_mul hk
    simp only [sub_zero] at h
    linarith
  · exact tendsto_atTop_add_const_left atTop (t 0)
      ((tendsto_intCast_atTop_atTop).atTop_mul_const ht.1)

/-- A separated sampling grid diverges to `-∞` as `k → -∞`. -/
theorem IsSeparatedSamplingGrid.tendsto_atBot {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) : Tendsto t atBot atBot := by
  refine tendsto_atBot_mono' atBot
    (f₁ := fun k : ℤ ↦ t 0 + (k : ℝ) * Tmin) (f₂ := t) ?_ ?_
  · filter_upwards [eventually_le_atBot (0 : ℤ)] with k hk
    have h := ht.sub_ge_mul hk
    simp only [zero_sub, Int.cast_neg] at h
    linarith
  · have ht_int : Tendsto (fun k : ℤ ↦ (k : ℝ)) atBot atBot :=
      (tendsto_neg_atTop_atBot.comp
        (tendsto_intCast_atTop_atTop.comp tendsto_neg_atBot_atTop)).congr fun k ↦ by simp
    exact tendsto_atBot_add_const_left atBot (t 0) (ht_int.atBot_mul_const ht.1)

/-- Distinct interval midpoints `(t j + t (j + 1)) / 2` of a `(Tmin, Tmax)`-separated sampling grid
are separated by at least `Tmin`. -/
theorem IsSeparatedSamplingGrid.midpoint_sep {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {j k : ℤ} (hjk : j ≠ k) :
    Tmin ≤ |(t j + t (j + 1)) / 2 - (t k + t (k + 1)) / 2| := by
  wlog hlt : j < k generalizing j k
  · rw [abs_sub_comm]
    exact this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)
  have h1 : (1 : ℝ) ≤ ((k - j : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k - j by omega)
  have ha := ht.sub_ge_mul hlt.le
  have hb := ht.sub_ge_mul (show j + 1 ≤ k + 1 by omega)
  simp only [add_sub_add_right_eq_sub] at hb
  have hdiff : Tmin ≤ (t k + t (k + 1)) / 2 - (t j + t (j + 1)) / 2 := by
    have hmul : Tmin ≤ ((k - j : ℤ) : ℝ) * Tmin := by nlinarith [ht.1]
    linarith
  rw [abs_sub_comm, abs_of_nonneg (ht.1.le.trans hdiff)]
  exact hdiff

private lemma pairwise_disjoint_Ioc_of_grid {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ioc (t k) (t (k + 1))) := by
  intro j k hjk
  refine Set.disjoint_left.mpr fun u huj huk ↦ ?_
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : t (j + 1) ≤ t k := ht.strictMono.monotone (by omega)
    linarith [huj.2, huk.1]
  · have hle : t (k + 1) ≤ t j := ht.strictMono.monotone (by omega)
    linarith [huk.2, huj.1]

private lemma iUnion_Ioc_eq_univ_of_grid {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) :
    (⋃ k : ℤ, Set.Ioc (t k) (t (k + 1))) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
  obtain ⟨k₀, hk₀⟩ := (ht.tendsto_atBot.eventually (eventually_lt_atBot x)).exists
  obtain ⟨k₁, hk₁⟩ := (ht.tendsto_atTop.eventually (eventually_ge_atTop x)).exists
  have hk₀₁ : k₀ < k₁ := by
    by_contra hnot
    linarith [ht.strictMono.monotone (not_lt.mp hnot), hk₀, hk₁]
  obtain ⟨n, hn⟩ := Int.le.dest hk₀₁.le
  have hex : ∀ m : ℕ, t k₀ < x → x ≤ t (k₀ + (m : ℤ)) →
      ∃ k : ℤ, t k < x ∧ x ≤ t (k + 1) := by
    intro m
    induction m with
    | zero => intro h1 h2; simp at h2; linarith
    | succ m ih =>
      intro h1 h2
      by_cases hmid : x ≤ t (k₀ + (m : ℤ))
      · exact ih h1 hmid
      · refine ⟨k₀ + (m : ℤ), lt_of_not_ge hmid, ?_⟩
        rwa [show k₀ + ((m + 1 : ℕ) : ℤ) = k₀ + (m : ℤ) + 1 by omega] at h2
  exact hex n hk₀ (hn ▸ hk₁)

private lemma hasSum_intervalIntegral_of_grid {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {g : ℝ → ℝ} (hg : Integrable g volume) :
    HasSum (fun k : ℤ ↦ ∫ u in t k..t (k + 1), g u) (∫ u : ℝ, g u) := by
  have hi := hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ioc)
    (pairwise_disjoint_Ioc_of_grid ht)
    (by rw [iUnion_Ioc_eq_univ_of_grid ht]; exact hg.integrableOn)
  rw [iUnion_Ioc_eq_univ_of_grid ht, Measure.restrict_univ] at hi
  refine hi.congr_fun fun k ↦ ?_
  exact intervalIntegral.integral_of_le (ht.strictMono (lt_add_one k)).le

/-- Sequence of local integrals `localAverageSeq t f k = ∫ u in t k..t (k + 1), f u`. -/
def localAverageSeq (t : ℤ → ℝ) (f : ℝ → ℝ) (k : ℤ) : ℝ :=
  ∫ u in t k..t (k + 1), f u

/-- Definitional unfolding of `localAverageSeq`. -/
theorem localAverageSeq_def (t : ℤ → ℝ) (f : ℝ → ℝ) (k : ℤ) :
    localAverageSeq t f k = ∫ u in t k..t (k + 1), f u := by
  unfold localAverageSeq; rfl

/-- Pointwise evaluation formula for `localAverageSeq`. -/
@[simp, grind =]
theorem localAverageSeq_apply (t : ℤ → ℝ) (f : ℝ → ℝ) (k : ℤ) :
    localAverageSeq t f k = ∫ u in t k..t (k + 1), f u := by
  unfold localAverageSeq; rfl

private lemma sq_localAverage_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    (∫ u in a..b, f u) ^ 2 ≤ (b - a) * ∫ u in Set.Ioc a b, (f u) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.mpr hlt
  let s : Set ℝ := Set.Ioc a b
  have hs_fin : Fact (volume s < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hf_int : IntegrableOn f s volume := (hf.restrict s).integrable one_le_two
  have hf2_int : IntegrableOn (fun u ↦ (f u) ^ 2) s volume := hf.integrable_sq.integrableOn
  rw [intervalIntegral.integral_of_le hab]
  let c : ℝ := (∫ u in s, f u) / (b - a)
  have hnn : 0 ≤ ∫ u in s, (f u - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hexp : (∫ u in s, (f u - c) ^ 2) =
      (∫ u in s, (f u) ^ 2) - 2 * c * (∫ u in s, f u) + c ^ 2 * (b - a) := by
    have hfun : (fun u ↦ (f u - c) ^ 2) = fun u ↦ ((f u) ^ 2 - 2 * c * f u) + c ^ 2 := by
      ext u; ring
    have hc_int : IntegrableOn (fun _ : ℝ ↦ c ^ 2) s volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmul_int : IntegrableOn (fun u ↦ 2 * c * f u) s volume := hf_int.const_mul (2 * c)
    have hsub_int : IntegrableOn (fun u ↦ (f u) ^ 2 - 2 * c * f u) s volume :=
      hf2_int.sub hmul_int
    rw [hfun,
      integral_add hsub_int hc_int,
      integral_sub hf2_int hmul_int,
      integral_const_mul, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm (b - a)]
  have hsimp : (∫ u in s, (f u) ^ 2) - 2 * c * (∫ u in s, f u) + c ^ 2 * (b - a) =
      (∫ u in s, (f u) ^ 2) - (∫ u in s, f u) ^ 2 / (b - a) := by
    dsimp only [c]; field_simp [hba.ne']; ring
  have hdiv : (∫ u in s, f u) ^ 2 / (b - a) ≤ ∫ u in s, (f u) ^ 2 := by linarith
  exact (div_le_iff₀' hba).mp hdiv

private lemma summable_and_tsum_localAverageSeq_sq {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    Summable (fun k : ℤ ↦ (localAverageSeq t f k) ^ 2) ∧
      ∑' k : ℤ, (localAverageSeq t f k) ^ 2 ≤ Tmax * ∫ u : ℝ, (f u) ^ 2 := by
  have hfin : ∀ S : Finset ℤ,
      ∑ k ∈ S, (localAverageSeq t f k) ^ 2 ≤ Tmax * ∫ u : ℝ, (f u) ^ 2 := fun S ↦ by
    have hterm : ∀ k ∈ S, (localAverageSeq t f k) ^ 2 ≤
        Tmax * ∫ u in Set.Ioc (t k) (t (k + 1)), (f u) ^ 2 := fun k _ ↦ by
      have hab : t k ≤ t (k + 1) := (ht.strictMono (lt_add_one k)).le
      have hcs := sq_localAverage_le hab hf
      have hnn : 0 ≤ ∫ u in Set.Ioc (t k) (t (k + 1)), (f u) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
      exact hcs.trans (mul_le_mul_of_nonneg_right (ht.2.2 k).2 hnn)
    calc ∑ k ∈ S, (localAverageSeq t f k) ^ 2
        ≤ ∑ k ∈ S, Tmax * ∫ u in Set.Ioc (t k) (t (k + 1)), (f u) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = Tmax * ∑ k ∈ S, ∫ u in Set.Ioc (t k) (t (k + 1)), (f u) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = Tmax * ∫ u in ⋃ k ∈ S, Set.Ioc (t k) (t (k + 1)), (f u) ^ 2 := by
          rw [integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioc)
            (fun j _ k _ hjk ↦ pairwise_disjoint_Ioc_of_grid ht hjk)
            (fun _ _ ↦ hf.integrable_sq.integrableOn)]
      _ ≤ Tmax * ∫ u : ℝ, (f u) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _))
            (ht.1.le.trans ht.2.1)
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- For any `(Tmin, Tmax)`-separated sampling grid `t` and `f ∈ L²(ℝ)`, `localAverageSeq t f`
belongs to `ℓ²(ℤ)`. -/
theorem memℓp_localAverageSeq {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    Memℓp (localAverageSeq t f) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  exact memℓp_gen (by
    simpa [h2, Real.rpow_two] using (summable_and_tsum_localAverageSeq_sq ht hf).1)

/-- `ℓ²` energy bound `∑' k : ℤ, (localAverageSeq t f k) ^ 2 ≤ Tmax * ∫ u : ℝ, (f u) ^ 2`. -/
theorem tsum_localAverageSeq_sq_le {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ∑' k : ℤ, (localAverageSeq t f k) ^ 2 ≤ Tmax * ∫ u : ℝ, (f u) ^ 2 :=
  (summable_and_tsum_localAverageSeq_sq ht hf).2

/-- Pointwise sinc midpoint synthesis
`sincMidpointSynthesis σ t a x = ∑' k : ℤ, a k * bandlimitedSinc σ (x - (t k + t (k + 1)) / 2)`. -/
def sincMidpointSynthesis (σ : ℝ) (t : ℤ → ℝ) (a : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℤ, a k * bandlimitedSinc σ (x - (t k + t (k + 1)) / 2)

/-- Definitional unfolding of `sincMidpointSynthesis`. -/
theorem sincMidpointSynthesis_def (σ : ℝ) (t : ℤ → ℝ) (a : ℤ → ℝ) (x : ℝ) :
    sincMidpointSynthesis σ t a x =
      ∑' k : ℤ, a k * bandlimitedSinc σ (x - (t k + t (k + 1)) / 2) := by
  unfold sincMidpointSynthesis; rfl

/-- Pointwise evaluation formula for `sincMidpointSynthesis`. -/
@[simp, grind =]
theorem sincMidpointSynthesis_apply (σ : ℝ) (t : ℤ → ℝ) (a : ℤ → ℝ) (x : ℝ) :
    sincMidpointSynthesis σ t a x =
      ∑' k : ℤ, a k * bandlimitedSinc σ (x - (t k + t (k + 1)) / 2) := by
  unfold sincMidpointSynthesis; rfl

private def sincMidpointAtom {σ : ℝ} (hσ : 0 ≤ σ) (t : ℤ → ℝ) (k : ℤ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_two_bandlimitedSinc_sub hσ ((t k + t (k + 1)) / 2)).toLp
    (fun x ↦ bandlimitedSinc σ (x - (t k + t (k + 1)) / 2))

private lemma isBesselFamily_sincMidpointAtom {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) :
    ∃ B : ℝ, InnerProductSpace.IsBesselFamily ℝ (sincMidpointAtom hσ.le t) B := by
  let α : ℝ := (σ / Real.pi) * Tmin
  have hα : 0 < α := mul_pos (div_pos hσ Real.pi_pos) ht.1
  let xSeq : ℤ → ℝ := fun k ↦ -(σ / Real.pi) * ((t k + t (k + 1)) / 2)
  have hsep : ∀ j k : ℤ, j ≠ k → α ≤ |xSeq j - xSeq k| := fun j k hjk ↦ by
    have h1 : xSeq j - xSeq k =
        -(σ / Real.pi) * (((t j + t (j + 1)) / 2) - ((t k + t (k + 1)) / 2)) := by
      dsimp only [xSeq]; ring
    rw [h1, abs_mul, abs_neg, abs_of_pos (div_pos hσ Real.pi_pos)]
    exact mul_le_mul_of_nonneg_left (ht.midpoint_sep hjk) (div_nonneg hσ.le Real.pi_pos.le)
  have hbE := Fourier.isBesselFamily_expIccPiLp_of_separated hα hsep
  let BE : ℝ := 4 * Real.pi * (1 / α + α * Real.pi ^ 2)
  let B : ℝ := (σ / (2 * Real.pi ^ 2)) * BE
  refine ⟨B, InnerProductSpace.isBesselFamily_iff.mpr ⟨mul_nonneg (by positivity) hbE.nonneg,
    fun g ↦ ?_⟩⟩
  let gC_mem : MemLp (fun s : ℝ ↦ ((g s : ℝ) : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (Lp.memLp g)
  let gHat : Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.bochnerPlancherelEquiv ℝ ℂ (gC_mem.toLp fun s ↦ ((g s : ℝ) : ℂ))
  let c : ℝ := σ / Real.pi
  have hc_pos : 0 < c := div_pos hσ Real.pi_pos
  let uFun : ℝ → ℂ := fun θ ↦ gHat (c * θ)
  have hu_meas : AEStronglyMeasurable uFun (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    ((Lp.aestronglyMeasurable gHat).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume hc_pos.ne')).restrict
  have hgHat_sq : Integrable (fun ξ : ℝ ↦ ‖gHat ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable gHat)).mp (Lp.memLp gHat)
  have hu_sq_full : Integrable (fun θ : ℝ ↦ ‖uFun θ‖ ^ 2) volume :=
    hgHat_sq.comp_mul_left' hc_pos.ne'
  have hu_mem : MemLp uFun 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    (memLp_two_iff_integrable_sq_norm hu_meas).mpr hu_sq_full.integrableOn
  let uLp : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := hu_mem.toLp uFun
  have hu_norm_le : ‖uLp‖ ^ 2 ≤ c⁻¹ * ‖g‖ ^ 2 := by
    have hu1 : ‖uLp‖ ^ 2 = ∫ θ in Set.Icc (-Real.pi) Real.pi, ‖uFun θ‖ ^ 2 := by
      rw [(inner_self_eq_norm_sq (𝕜 := ℂ) uLp).symm, L2.inner_def,
        ← integral_re (L2.integrable_inner uLp uLp)]
      exact integral_congr_ae (hu_mem.coeFn_toLp.mono fun θ hθ ↦ by
        dsimp only; rw [hθ, inner_self_eq_norm_sq (𝕜 := ℂ)])
    have hu2 : ∫ θ in Set.Icc (-Real.pi) Real.pi, ‖uFun θ‖ ^ 2 ≤ ∫ θ : ℝ, ‖uFun θ‖ ^ 2 :=
      setIntegral_le_integral hu_sq_full (.of_forall fun _ ↦ sq_nonneg _)
    have hu3 : ∫ θ : ℝ, ‖uFun θ‖ ^ 2 = c⁻¹ * ∫ ξ : ℝ, ‖gHat ξ‖ ^ 2 := by
      dsimp only [uFun]
      rw [Measure.integral_comp_mul_left (fun ξ ↦ ‖gHat ξ‖ ^ 2) c,
        abs_of_pos (inv_pos.mpr hc_pos), smul_eq_mul]
    have hg_eq : ∫ ξ : ℝ, ‖gHat ξ‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [← lp_complex_norm_sq_eq_integral gHat, Lp.norm_bochnerPlancherelEquiv,
        lp_complex_norm_sq_eq_integral, lp_real_norm_sq_eq_integral]
      exact integral_congr_ae (gC_mem.coeFn_toLp.mono fun s hs ↦ by
        dsimp only; rw [hs, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    rw [hu1, ← hg_eq, ← hu3]
    exact hu2
  have hterm_le : ∀ k : ℤ, ‖⟪sincMidpointAtom hσ.le t k, g⟫_ℝ‖ ^ 2 ≤
      (c ^ 2 / (2 * Real.pi)) * ‖⟪Fourier.expIccPiLp (xSeq k), uLp⟫_ℂ‖ ^ 2 := fun k ↦ by
    have hId : (⟪sincMidpointAtom hσ.le t k, g⟫_ℝ : ℂ) =
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          ∫ ξ in Set.Icc (-σ) σ,
            Complex.exp (Complex.I * (ξ : ℂ) * (((t k + t (k + 1)) / 2 : ℝ) : ℂ)) * gHat ξ :=
      inner_sincTranslate_eq_integral hσ.le ((t k + t (k + 1)) / 2) g
    have hchg : (∫ ξ in Set.Icc (-σ) σ,
          Complex.exp (Complex.I * (ξ : ℂ) * (((t k + t (k + 1)) / 2 : ℝ) : ℂ)) * gHat ξ) =
        (c : ℂ) * ⟪Fourier.expIccPiLp (xSeq k), uLp⟫_ℂ := by
      rw [Fourier.inner_expIccPiLp_eq_integral, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hσ] : -σ ≤ σ)]
      have h1 := intervalIntegral.integral_comp_mul_left (a := -Real.pi) (b := Real.pi)
        (f := fun ξ ↦ Complex.exp (Complex.I * (ξ : ℂ) *
          (((t k + t (k + 1)) / 2 : ℝ) : ℂ)) * gHat ξ) hc_pos.ne'
      have hc1 : c * (-Real.pi) = -σ := by dsimp only [c]; field_simp [Real.pi_pos.ne']
      have hc2 : c * Real.pi = σ := by dsimp only [c]; field_simp [Real.pi_pos.ne']
      rw [hc1, hc2, Complex.real_smul] at h1
      have hmul : (c : ℂ) * (∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * ((c * θ : ℝ) : ℂ) *
            (((t k + t (k + 1)) / 2 : ℝ) : ℂ)) * gHat (c * θ)) =
          ∫ ξ in (-σ)..σ, Complex.exp (Complex.I * (ξ : ℂ) *
            (((t k + t (k + 1)) / 2 : ℝ) : ℂ)) * gHat ξ := by
        rw [h1, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
          Complex.ofReal_one, one_mul]
      rw [← hmul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← integral_Icc_eq_integral_Ioc]
      refine congrArg _ (integral_congr_ae (hu_mem.coeFn_toLp.mono fun θ hθ ↦ ?_))
      dsimp only [uFun, xSeq, c] at hθ ⊢
      rw [hθ]
      congr 2
      push_cast
      ring
    rw [hchg] at hId
    have hnorm : ‖⟪sincMidpointAtom hσ.le t k, g⟫_ℝ‖ =
        (Real.sqrt (2 * Real.pi))⁻¹ * c * ‖⟪Fourier.expIccPiLp (xSeq k), uLp⟫_ℂ‖ := by
      have hn := congrArg norm hId
      simp only [Complex.norm_real, ← mul_assoc, norm_mul, norm_inv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hc_pos.le] at hn
      exact hn
    rw [hnorm, mul_pow, mul_pow, inv_pow, Real.sq_sqrt Real.two_pi_pos.le]
    ring_nf
    exact le_rfl
  have hsum_E := hbE.summable uLp
  have hsum_R : Summable (fun k : ℤ ↦ ‖⟪sincMidpointAtom hσ.le t k, g⟫_ℝ‖ ^ 2) :=
    (hsum_E.mul_left (c ^ 2 / (2 * Real.pi))).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le
  refine ⟨hsum_R, ?_⟩
  calc ∑' k : ℤ, ‖⟪sincMidpointAtom hσ.le t k, g⟫_ℝ‖ ^ 2
      ≤ ∑' k : ℤ, (c ^ 2 / (2 * Real.pi)) * ‖⟪Fourier.expIccPiLp (xSeq k), uLp⟫_ℂ‖ ^ 2 :=
        hsum_R.tsum_le_tsum hterm_le (hsum_E.mul_left _)
    _ = (c ^ 2 / (2 * Real.pi)) * ∑' k : ℤ, ‖⟪Fourier.expIccPiLp (xSeq k), uLp⟫_ℂ‖ ^ 2 :=
        tsum_mul_left
    _ ≤ (c ^ 2 / (2 * Real.pi)) * (BE * ‖uLp‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hbE.tsum_le uLp) (by positivity)
    _ ≤ (c ^ 2 / (2 * Real.pi)) * (BE * (c⁻¹ * ‖g‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu_norm_le hbE.nonneg) (by positivity)
    _ = B * ‖g‖ ^ 2 := by
        dsimp only [B, c]
        field_simp [hσ.ne', Real.pi_pos.ne']

private lemma isBandLimited_of_approx {σ : ℝ} {F : Lp ℂ 2 (volume : Measure ℝ)}
    (happrox : ∀ ε > 0, ∃ P : Lp ℂ 2 (volume : Measure ℝ),
      Lp.IsBandLimited σ P ∧ ‖F - P‖ < ε) :
    Lp.IsBandLimited σ F := by
  rw [Lp.isBandLimited_iff]
  set FHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.bochnerPlancherelEquiv ℝ ℂ F
  let s : Set ℝ := {ξ : ℝ | σ < ‖ξ‖}
  have hs_meas : MeasurableSet s := isOpen_lt continuous_const continuous_norm |>.measurableSet
  have hint_sq : Integrable (fun ξ : ℝ ↦ ‖FHat ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable FHat)).mp (Lp.memLp FHat)
  have hzero : ∫ ξ in s, ‖FHat ξ‖ ^ 2 = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
      (setIntegral_nonneg hs_meas fun _ _ ↦ sq_nonneg _)
    rw [zero_add]
    obtain ⟨P, hP, hdist⟩ := happrox (Real.sqrt δ) (Real.sqrt_pos.mpr hδ)
    let PHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.bochnerPlancherelEquiv ℝ ℂ P
    have heq : ∫ ξ in s, ‖FHat ξ‖ ^ 2 = ∫ ξ in s, ‖(FHat - PHat) ξ‖ ^ 2 := by
      refine setIntegral_congr_ae hs_meas ?_
      filter_upwards [Lp.isBandLimited_iff.mp hP, Lp.coeFn_sub FHat PHat] with ξ hP0 hsub hmem
      rw [hsub, Pi.sub_apply, hP0 hmem, sub_zero]
    have hle1 : ∫ ξ in s, ‖(FHat - PHat) ξ‖ ^ 2 ≤ ‖FHat - PHat‖ ^ 2 := by
      rw [lp_complex_norm_sq_eq_integral]
      exact setIntegral_le_integral
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
        (.of_forall fun _ ↦ sq_nonneg _)
    have hnorm : ‖FHat - PHat‖ = ‖F - P‖ := by
      rw [← map_sub (Lp.bochnerPlancherelEquiv ℝ ℂ), LinearIsometryEquiv.norm_map]
    calc ∫ ξ in s, ‖FHat ξ‖ ^ 2
        ≤ ‖F - P‖ ^ 2 := by rw [heq, ← hnorm]; exact hle1
      _ ≤ (Real.sqrt δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist.le 2
      _ = δ := Real.sq_sqrt hδ.le
  have hae_zero : ∀ᵐ ξ ∂volume.restrict s, ‖FHat ξ‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hint_sq.integrableOn).mp hzero
  rw [ae_restrict_iff' hs_meas] at hae_zero
  filter_upwards [hae_zero] with ξ hξ hlt
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hξ hlt))

private lemma sincMidpointSynthesis_properties {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {a : ℤ → ℝ} (ha : Memℓp a 2) :
    Continuous (sincMidpointSynthesis σ t a) ∧
      IsRealBandLimited σ (sincMidpointSynthesis σ t a) ∧
      ∃ S : Lp ℝ 2 (volume : Measure ℝ),
        HasSum (fun k : ℤ ↦ a k • sincMidpointAtom hσ.le t k) S ∧
        (S : ℝ → ℝ) =ᵐ[volume] sincMidpointSynthesis σ t a ∧
        (∀ r : ℝ → ℝ, Continuous r → ∀ hr : IsRealBandLimited σ r,
          HasSum (fun k : ℤ ↦ a k * r ((t k + t (k + 1)) / 2))
            ⟪S, hr.memLp_two.toLp r⟫_ℝ) := by
  obtain ⟨B, hbessel⟩ := isBesselFamily_sincMidpointAtom hσ ht
  let aLp : lp (fun _ : ℤ ↦ ℝ) 2 := ⟨a, ha⟩
  let S : Lp ℝ 2 (volume : Measure ℝ) := hbessel.synthesisCLM aLp
  have hhasSum : HasSum (fun k : ℤ ↦ a k • sincMidpointAtom hσ.le t k) S :=
    hbessel.hasSum_synthesisCLM aLp
  let ofRealLp (u : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
    (Complex.ofRealCLM.comp_memLp' (Lp.memLp u)).toLp _
  have hnorm_ofRealLp : ∀ u v : Lp ℝ 2 (volume : Measure ℝ),
      ‖ofRealLp u - ofRealLp v‖ = ‖u - v‖ := fun u v ↦ by
    have hsq : ‖ofRealLp u - ofRealLp v‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [lp_complex_norm_sq_eq_integral, lp_real_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ofRealLp u) (ofRealLp v), Lp.coeFn_sub u v,
        (Complex.ofRealCLM.comp_memLp' (Lp.memLp u)).coeFn_toLp,
        (Complex.ofRealCLM.comp_memLp' (Lp.memLp v)).coeFn_toLp] with x h1 h2 h3 h4
      dsimp only [ofRealLp] at h1 ⊢
      rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (u - v)), hsq]
  have hbl_atom :
      ∀ k : ℤ, Lp.IsBandLimited σ (ofRealLp (sincMidpointAtom hσ.le t k)) := fun k ↦ by
    have hbl := isRealBandLimited_bandlimitedSinc_sub hσ.le ((t k + t (k + 1)) / 2)
    have heq : ofRealLp (sincMidpointAtom hσ.le t k) =
        hbl.toIsBandLimited.memLp_two.toLp
          (fun x ↦ (bandlimitedSinc σ (x - (t k + t (k + 1)) / 2) : ℂ)) := by
      refine Lp.ext ?_
      filter_upwards [
        (Complex.ofRealCLM.comp_memLp' (Lp.memLp (sincMidpointAtom hσ.le t k))).coeFn_toLp,
        (memLp_two_bandlimitedSinc_sub hσ.le ((t k + t (k + 1)) / 2)).coeFn_toLp,
        hbl.toIsBandLimited.memLp_two.coeFn_toLp] with x h1 h2 h3
      dsimp only [ofRealLp] at h1 ⊢
      rw [h1, h3]
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, sincMidpointAtom, h2]
    rw [heq]
    exact hbl.toIsBandLimited.lp_isBandLimited
  have hbl_fin : ∀ u : Lp ℝ 2 (volume : Measure ℝ),
      (∃ F : Finset ℤ, u = ∑ k ∈ F, a k • sincMidpointAtom hσ.le t k) →
      Lp.IsBandLimited σ (ofRealLp u) := by
    rintro _ ⟨F, rfl⟩
    induction F using Finset.cons_induction with
    | empty =>
      have h0 : ofRealLp 0 = 0 := by
        refine Lp.ext ?_
        filter_upwards [
          (Complex.ofRealCLM.comp_memLp' (Lp.memLp (0 : Lp ℝ 2 volume))).coeFn_toLp,
          Lp.coeFn_zero ℝ 2 (volume : Measure ℝ),
          Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h2 h3
        dsimp only [ofRealLp] at h1 ⊢
        rw [h1, h3, Function.comp_apply, h2, Pi.zero_apply, Pi.zero_apply, map_zero]
      simp [h0]
    | cons k F hk ih =>
      rw [Finset.sum_cons]
      let u1 := sincMidpointAtom hσ.le t k
      let u2 := ∑ j ∈ F, a j • sincMidpointAtom hσ.le t j
      have hadd : ofRealLp (a k • u1 + u2) = (a k : ℂ) • ofRealLp u1 + ofRealLp u2 := by
        refine Lp.ext ?_
        filter_upwards [
          (Complex.ofRealCLM.comp_memLp' (Lp.memLp (a k • u1 + u2))).coeFn_toLp,
          Lp.coeFn_add (a k • u1) u2,
          Lp.coeFn_smul (a k) u1,
          Lp.coeFn_add ((a k : ℂ) • ofRealLp u1) (ofRealLp u2),
          Lp.coeFn_smul (a k : ℂ) (ofRealLp u1),
          (Complex.ofRealCLM.comp_memLp' (Lp.memLp u1)).coeFn_toLp,
          (Complex.ofRealCLM.comp_memLp' (Lp.memLp u2)).coeFn_toLp]
          with x h1 h2 h3 h4 h5 h6 h7
        dsimp only [ofRealLp] at h1 h4 h5 ⊢
        rw [h1, h4, Pi.add_apply, h5, Pi.smul_apply, h6, h7, Function.comp_apply,
          Function.comp_apply, Function.comp_apply, h2, Pi.add_apply, h3, Pi.smul_apply]
        simp [smul_eq_mul]
      exact hadd ▸ ((hbl_atom k).smul (a k : ℂ)).add ih
  have hS_bl : Lp.IsBandLimited σ (ofRealLp S) := by
    refine isBandLimited_of_approx fun ε hε ↦ ?_
    obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hhasSum) ε hε
    refine ⟨ofRealLp (∑ k ∈ F, a k • sincMidpointAtom hσ.le t k), hbl_fin _ ⟨F, rfl⟩, ?_⟩
    rw [hnorm_ofRealLp, ← dist_eq_norm, dist_comm]
    exact hF F le_rfl
  have hS_real_bl : IsRealBandLimited σ (S : ℝ → ℝ) := by
    rw [isRealBandLimited_iff]
    exact (isBandLimited_iff_lp (Complex.ofRealCLM.comp_memLp' (Lp.memLp S))).mpr hS_bl
  obtain ⟨g, hg_cont, hg_ae⟩ := hS_real_bl.exists_continuous_ae_eq
  have hg_bl : IsRealBandLimited σ g := hS_real_bl.of_ae_eq hg_ae
  have hg_toLp : hg_bl.memLp_two.toLp g = S :=
    Lp.ext (hg_bl.memLp_two.coeFn_toLp.trans hg_ae.symm)
  have hinner_hasSum : ∀ r : ℝ → ℝ, Continuous r → ∀ hr : IsRealBandLimited σ r,
      HasSum (fun k : ℤ ↦ a k * r ((t k + t (k + 1)) / 2)) ⟪S, hr.memLp_two.toLp r⟫_ℝ := by
    intro r hr_cont hr
    have h1 := lp.hasSum_inner (𝕜 := ℝ) aLp (hbessel.analysisCLM (hr.memLp_two.toLp r))
    rw [← hbessel.inner_synthesisCLM_left aLp (hr.memLp_two.toLp r)] at h1
    refine h1.congr_fun fun k ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, hbessel.analysisCLM_apply]
    have hrep := integral_mul_bandlimitedSinc_sub hσ hr_cont hr ((t k + t (k + 1)) / 2)
    have hL2 : ⟪sincMidpointAtom hσ.le t k, hr.memLp_two.toLp r⟫_ℝ =
        ∫ u : ℝ, r u * bandlimitedSinc σ (u - (t k + t (k + 1)) / 2) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_bandlimitedSinc_sub hσ.le ((t k + t (k + 1)) / 2)).coeFn_toLp,
        hr.memLp_two.coeFn_toLp] with u hu1 hu2
      dsimp only [sincMidpointAtom] at *
      rw [hu1, hu2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hL2, hrep, mul_comm]
    rfl
  have hg_eq : g = sincMidpointSynthesis σ t a := by
    ext x
    have hgx := integral_mul_bandlimitedSinc_sub hσ hg_cont hg_bl x
    let φx_cont : Continuous (fun y ↦ bandlimitedSinc σ (y - x)) :=
      (continuous_bandlimitedSinc σ).comp (continuous_id.sub continuous_const)
    let φx_bl : IsRealBandLimited σ (fun y ↦ bandlimitedSinc σ (y - x)) :=
      isRealBandLimited_bandlimitedSinc_sub hσ.le x
    have hL2 : ∫ y : ℝ, g y * bandlimitedSinc σ (y - x) = ⟪S, φx_bl.memLp_two.toLp _⟫_ℝ := by
      rw [← hg_toLp, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_bl.memLp_two.coeFn_toLp, φx_bl.memLp_two.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hsum := hinner_hasSum (fun y ↦ bandlimitedSinc σ (y - x)) φx_cont φx_bl
    have hsymm : ∀ k : ℤ,
        bandlimitedSinc σ ((t k + t (k + 1)) / 2 - x) =
          bandlimitedSinc σ (x - (t k + t (k + 1)) / 2) := fun k ↦ by
      simp only [bandlimitedSinc_apply]
      rw [show σ * ((t k + t (k + 1)) / 2 - x) = -(σ * (x - (t k + t (k + 1)) / 2)) by ring,
        Real.sinc_neg]
    simp_rw [hsymm] at hsum
    rw [← hgx, hL2, ← hsum.tsum_eq, sincMidpointSynthesis_def]
  rw [hg_eq] at hg_cont hg_bl hg_ae
  exact ⟨hg_cont, hg_bl, S, hhasSum, hg_ae, hinner_hasSum⟩

/-- For `0 < σ`, a separated sampling grid `t`, and `a ∈ ℓ²(ℤ)`, `sincMidpointSynthesis σ t a`
is continuous on `ℝ`. -/
theorem continuous_sincMidpointSynthesis {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {a : ℤ → ℝ} (ha : Memℓp a 2) :
    Continuous (sincMidpointSynthesis σ t a) :=
  (sincMidpointSynthesis_properties hσ ht ha).1

/-- For `0 < σ`, a separated sampling grid `t`, and `a ∈ ℓ²(ℤ)`, `sincMidpointSynthesis σ t a`
is real `σ`-band-limited (`IsRealBandLimited σ`). -/
theorem isRealBandLimited_sincMidpointSynthesis {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {a : ℤ → ℝ} (ha : Memℓp a 2) :
    IsRealBandLimited σ (sincMidpointSynthesis σ t a) :=
  (sincMidpointSynthesis_properties hσ ht ha).2.1

/-- Unconditional `HasSum` convergence of the midpoint sinc synthesis in `L²(ℝ)`. -/
theorem hasSum_sincMidpointSynthesis_toLp {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {a : ℤ → ℝ} (ha : Memℓp a 2) :
    HasSum
      (fun k : ℤ ↦
        a k • (memLp_two_bandlimitedSinc_sub hσ.le ((t k + t (k + 1)) / 2)).toLp
          (fun x ↦ bandlimitedSinc σ (x - (t k + t (k + 1)) / 2)))
      ((isRealBandLimited_sincMidpointSynthesis hσ ht ha).memLp_two.toLp
        (sincMidpointSynthesis σ t a)) := by
  obtain ⟨S, hsum, hae, -⟩ := (sincMidpointSynthesis_properties hσ ht ha).2.2
  have hto : (isRealBandLimited_sincMidpointSynthesis hσ ht ha).memLp_two.toLp
      (sincMidpointSynthesis σ t a) = S :=
    Lp.ext ((isRealBandLimited_sincMidpointSynthesis hσ ht ha).memLp_two.coeFn_toLp.trans
      hae.symm)
  rwa [hto]

private lemma hasSum_inner_sincMidpointSynthesis {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {a : ℤ → ℝ} (ha : Memℓp a 2)
    {r : ℝ → ℝ} (hr_cont : Continuous r) (hr : IsRealBandLimited σ r) :
    HasSum (fun k : ℤ ↦ a k * r ((t k + t (k + 1)) / 2))
      ⟪(isRealBandLimited_sincMidpointSynthesis hσ ht ha).memLp_two.toLp
          (sincMidpointSynthesis σ t a), hr.memLp_two.toLp r⟫_ℝ := by
  obtain ⟨S, -, hae, hinner⟩ := (sincMidpointSynthesis_properties hσ ht ha).2.2
  have hto : (isRealBandLimited_sincMidpointSynthesis hσ ht ha).memLp_two.toLp
      (sincMidpointSynthesis σ t a) = S :=
    Lp.ext ((isRealBandLimited_sincMidpointSynthesis hσ ht ha).memLp_two.coeFn_toLp.trans
      hae.symm)
  rw [hto]
  exact hinner r hr_cont hr

private lemma sincMidpointSynthesis_sub {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {a b : ℤ → ℝ} (ha : Memℓp a 2) (hb : Memℓp b 2)
    (x : ℝ) :
    sincMidpointSynthesis σ t (a - b) x =
      sincMidpointSynthesis σ t a x - sincMidpointSynthesis σ t b x := by
  let φx_cont : Continuous (fun y ↦ bandlimitedSinc σ (y - x)) :=
    (continuous_bandlimitedSinc σ).comp (continuous_id.sub continuous_const)
  let φx_bl : IsRealBandLimited σ (fun y ↦ bandlimitedSinc σ (y - x)) :=
    isRealBandLimited_bandlimitedSinc_sub hσ.le x
  have hsymm : ∀ k : ℤ,
      bandlimitedSinc σ ((t k + t (k + 1)) / 2 - x) =
        bandlimitedSinc σ (x - (t k + t (k + 1)) / 2) := fun k ↦ by
    simp only [bandlimitedSinc_apply]
    rw [show σ * ((t k + t (k + 1)) / 2 - x) = -(σ * (x - (t k + t (k + 1)) / 2)) by ring,
      Real.sinc_neg]
  have hsa := (hasSum_inner_sincMidpointSynthesis hσ ht ha φx_cont φx_bl).summable
  have hsb := (hasSum_inner_sincMidpointSynthesis hσ ht hb φx_cont φx_bl).summable
  simp_rw [hsymm] at hsa hsb
  rw [sincMidpointSynthesis_def, sincMidpointSynthesis_def, sincMidpointSynthesis_def]
  have hfun : (fun k : ℤ ↦ (a - b) k * bandlimitedSinc σ (x - (t k + t (k + 1)) / 2)) =
      fun k : ℤ ↦ a k * bandlimitedSinc σ (x - (t k + t (k + 1)) / 2) -
        b k * bandlimitedSinc σ (x - (t k + t (k + 1)) / 2) := by
    ext k; simp [Pi.sub_apply, sub_mul]
  rw [hfun]
  exact hsa.tsum_sub hsb

/-- Finite-support `L²` norm bound for `sincMidpointSynthesis`: if `a` vanishes outside a finite
set `S : Finset ℤ` and satisfies `|a k| ≤ A` on `S`, then
`‖toLp (sincMidpointSynthesis σ t a)‖ ≤ S.card * A * √(σ / π)`. -/
theorem norm_sincMidpointSynthesis_toLp_le_of_finset_support {σ Tmin Tmax : ℝ} (hσ : 0 < σ)
    {t : ℤ → ℝ} (ht : IsSeparatedSamplingGrid Tmin Tmax t) {a : ℤ → ℝ} (ha : Memℓp a 2)
    (S : Finset ℤ) {A : ℝ} (hsupp : ∀ k ∉ S, a k = 0)
    (hbd : ∀ k ∈ S, |a k| ≤ A) :
    ‖(isRealBandLimited_sincMidpointSynthesis hσ ht ha).memLp_two.toLp
        (sincMidpointSynthesis σ t a)‖ ≤
      (S.card : ℝ) * A * Real.sqrt (σ / Real.pi) := by
  have hfin : HasSum (fun k : ℤ ↦ a k • sincMidpointAtom hσ.le t k)
      (∑ k ∈ S, a k • sincMidpointAtom hσ.le t k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by simp [hsupp k hk]
  have heq : (isRealBandLimited_sincMidpointSynthesis hσ ht ha).memLp_two.toLp
      (sincMidpointSynthesis σ t a) = ∑ k ∈ S, a k • sincMidpointAtom hσ.le t k :=
    (hasSum_sincMidpointSynthesis_toLp hσ ht ha).unique hfin
  rw [heq]
  calc ‖∑ k ∈ S, a k • sincMidpointAtom hσ.le t k‖
      ≤ ∑ k ∈ S, ‖a k • sincMidpointAtom hσ.le t k‖ := norm_sum_le S _
    _ ≤ ∑ _k ∈ S, A * Real.sqrt (σ / Real.pi) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        dsimp only [sincMidpointAtom]
        rw [norm_smul, Real.norm_eq_abs, norm_toLp_bandlimitedSinc_sub hσ.le]
        exact mul_le_mul_of_nonneg_right (hbd k hk) (Real.sqrt_nonneg _)
    _ = (S.card : ℝ) * A * Real.sqrt (σ / Real.pi) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end SamplingGridAndSynthesis

/-! ### 2. Gröchenig's Contraction, Iterative Reconstruction, and Benchmark Witness -/

section GrochenigContractionAndIteration

private lemma integrable_and_integral_deriv_sq_le_of_isRealBandLimited {σ : ℝ} (hσ : 0 ≤ σ)
    {r : ℝ → ℝ} (hr_cont : Continuous r) (hr : IsRealBandLimited σ r) :
    Integrable (fun x : ℝ ↦ (deriv r x) ^ 2) volume ∧
      ∫ x : ℝ, (deriv r x) ^ 2 ≤ σ ^ 2 * ‖hr.memLp_two.toLp r‖ ^ 2 := by
  let rC : ℝ → ℂ := fun x ↦ (r x : ℂ)
  have hrC : IsBandLimited σ rC := hr.toIsBandLimited
  have hrC_cont : Continuous rC := Complex.continuous_ofReal.comp hr_cont
  let rLpC : Lp ℂ 2 (volume : Measure ℝ) := hrC.memLp_two.toLp rC
  let F : Lp ℂ 2 (volume : Measure ℝ) := Lp.bochnerPlancherelEquiv ℝ ℂ rLpC
  have hF_supp : ∀ᵐ k ∂volume, σ < ‖k‖ → F k = 0 :=
    Lp.isBandLimited_iff.mp hrC.lp_isBandLimited
  have hF_int : Integrable (F : ℝ → ℂ) volume :=
    hrC.lp_isBandLimited.integrable_bochnerPlancherelEquiv
  have hrC_eq : ∀ x : ℝ, rC x = bochnerFourierInv (F : ℝ → ℂ) x := by
    have hae : rC =ᵐ[volume] bochnerFourierInv (F : ℝ → ℂ) :=
      hrC.memLp_two.coeFn_toLp.symm.trans hrC.lp_isBandLimited.coeFn_ae_eq_bochnerFourierInv
    have hcont : Continuous (bochnerFourierInv (F : ℝ → ℂ)) := by
      rw [funext (bochnerFourierInv_eq_smul_fourierInv (F : ℝ → ℂ))]
      exact (hF_int.continuous_fourierInv.comp (continuous_const_smul _)).const_smul _
    exact congrFun ((hrC_cont.ae_eq_iff_eq volume hcont).mp hae)
  let G : ℝ → ℂ := Set.indicator (Set.Icc (-σ) σ) fun k ↦ (Complex.I * (k : ℂ)) * F k
  have hG_meas : AEStronglyMeasurable G volume :=
    ((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable F)).indicator measurableSet_Icc
  have hG_norm : ∀ k : ℝ, ‖G k‖ ≤ σ * ‖F k‖ := fun k ↦ by
    dsimp only [G]
    by_cases hk : k ∈ Set.Icc (-σ) σ
    · rw [Set.indicator_of_mem hk, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hk) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hk, norm_zero]
      exact mul_nonneg hσ (norm_nonneg _)
  have hG_int : Integrable G volume :=
    (hF_int.norm.const_mul σ).mono' hG_meas (.of_forall hG_norm)
  have hG_mem : MemLp G 2 volume :=
    ((Lp.memLp F).norm.const_mul σ).mono' hG_meas (.of_forall hG_norm)
  have hderiv_rC : ∀ x : ℝ, HasDerivAt rC (bochnerFourierInv G x) x := fun x ↦ by
    let H : ℝ → ℝ → ℂ := fun t k ↦ Complex.exp ((⟪k, t⟫_ℝ : ℂ) * Complex.I) • F k
    let H' : ℝ → ℝ → ℂ := fun t k ↦ Complex.exp ((⟪k, t⟫_ℝ : ℂ) * Complex.I) • G k
    have hH_meas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (H t) volume :=
      Eventually.of_forall fun t ↦
        (by fun_prop : Continuous fun k : ℝ ↦ Complex.exp ((⟪k, t⟫_ℝ : ℂ) * Complex.I))
          |>.aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
    have hH_int : Integrable (H x) volume :=
      hF_int.norm.mono'
        ((by fun_prop : Continuous fun k : ℝ ↦ Complex.exp ((⟪k, x⟫_ℝ : ℂ) * Complex.I))
          |>.aestronglyMeasurable.smul (Lp.aestronglyMeasurable F))
        (.of_forall fun k ↦ by
          dsimp only [H]
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hH'_meas : AEStronglyMeasurable (H' x) volume :=
      (by fun_prop : Continuous fun k : ℝ ↦ Complex.exp ((⟪k, x⟫_ℝ : ℂ) * Complex.I))
        |>.aestronglyMeasurable.smul hG_meas
    have h_bound : ∀ᵐ k ∂volume, ∀ t ∈ Metric.ball x 1, ‖H' t k‖ ≤ ‖G k‖ :=
      .of_forall fun k t _ ↦ by
        dsimp only [H']
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h_diff : ∀ᵐ k ∂volume, ∀ t ∈ Metric.ball x 1, HasDerivAt (H · k) (H' t k) t := by
      filter_upwards [hF_supp] with k hk t _
      by_cases hk_mem : k ∈ Set.Icc (-σ) σ
      · have hlin : HasDerivAt (fun u : ℝ ↦ ((⟪k, u⟫_ℝ : ℂ) * Complex.I))
            ((k : ℂ) * Complex.I) t := by
          have hmul : HasDerivAt (fun u : ℝ ↦ u * k) k t := by
            simpa using (hasDerivAt_id t).mul_const k
          simpa [RCLike.inner_apply, conj_trivial] using hmul.ofReal_comp.mul_const Complex.I
        have hexp : HasDerivAt (H · k)
            ((Complex.exp ((⟪k, t⟫_ℝ : ℂ) * Complex.I) * ((k : ℂ) * Complex.I)) • F k) t :=
          hlin.cexp.smul_const (F k)
        have heq : (Complex.exp ((⟪k, t⟫_ℝ : ℂ) * Complex.I) * ((k : ℂ) * Complex.I)) • F k =
            H' t k := by
          dsimp only [H', G]
          rw [Set.indicator_of_mem hk_mem]
          simp only [smul_eq_mul]
          ring
        rwa [heq] at hexp
      · have hlt : σ < ‖k‖ := by
          rw [Set.mem_Icc, ← abs_le] at hk_mem
          simpa [Real.norm_eq_abs] using lt_of_not_ge hk_mem
        have hFk : F k = 0 := hk hlt
        have hGk : G k = 0 := Set.indicator_of_notMem hk_mem _
        have hH0 : (H · k) = fun _ ↦ 0 := by ext u; simp [H, hFk]
        rw [hH0]
        simpa [H', hGk] using hasDerivAt_const t (0 : ℂ)
    have h_int_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x zero_lt_one) hH_meas hH_int hH'_meas h_bound hG_int.norm h_diff).2
    have h_smul := h_int_deriv.const_smul
      (((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ))
    exact h_smul.congr_of_eventuallyEq (.of_forall hrC_eq)
  have hr_diff : Differentiable ℝ r :=
    (hr.contDiff_of_continuous hr_cont 1).differentiable one_ne_zero
  have hderiv_eq : ∀ x : ℝ, ((deriv r x : ℝ) : ℂ) = bochnerFourierInv G x := fun x ↦
    ((hr_diff x).hasDerivAt.ofReal_comp).unique (hderiv_rC x)
  let uLp : Lp ℂ 2 (volume : Measure ℝ) := (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hG_mem.toLp G)
  have hu_ae : (fun x : ℝ ↦ (deriv r x) ^ 2) =ᵐ[volume] fun x : ℝ ↦ ‖uLp x‖ ^ 2 := by
    filter_upwards [hG_int.coeFn_bochnerPlancherelEquiv_symm_toLp hG_mem] with x hx
    rw [hx, ← hderiv_eq x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hu_int : Integrable (fun x : ℝ ↦ ‖uLp x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable uLp)).mp (Lp.memLp uLp)
  refine ⟨hu_int.congr hu_ae.symm, ?_⟩
  have hF_sq : Integrable (fun k : ℝ ↦ ‖F k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have hG_sq : Integrable (fun k : ℝ ↦ ‖G k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hG_mem.aestronglyMeasurable).mp hG_mem
  have hr_norm : ‖rLpC‖ ^ 2 = ‖hr.memLp_two.toLp r‖ ^ 2 := by
    rw [lp_complex_norm_sq_eq_integral, lp_real_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hrC.memLp_two.coeFn_toLp, hr.memLp_two.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    dsimp only [rC]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc ∫ x : ℝ, (deriv r x) ^ 2
      = ∫ x : ℝ, ‖uLp x‖ ^ 2 := integral_congr_ae hu_ae
    _ = ‖uLp‖ ^ 2 := (lp_complex_norm_sq_eq_integral uLp).symm
    _ = ‖hG_mem.toLp G‖ ^ 2 := by
        rw [LinearIsometryEquiv.norm_map]
    _ = ∫ k : ℝ, ‖G k‖ ^ 2 := by
        rw [lp_complex_norm_sq_eq_integral]
        exact integral_congr_ae (hG_mem.coeFn_toLp.mono fun k hk ↦ by dsimp only; rw [hk])
    _ ≤ ∫ k : ℝ, σ ^ 2 * ‖F k‖ ^ 2 := by
        refine integral_mono hG_sq (hF_sq.const_mul (σ ^ 2)) fun k ↦ ?_
        calc ‖G k‖ ^ 2 ≤ (σ * ‖F k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG_norm k) 2
          _ = σ ^ 2 * ‖F k‖ ^ 2 := mul_pow _ _ 2
    _ = σ ^ 2 * ∫ k : ℝ, ‖F k‖ ^ 2 := integral_const_mul _ _
    _ = σ ^ 2 * ‖F‖ ^ 2 := by rw [lp_complex_norm_sq_eq_integral]
    _ = σ ^ 2 * ‖rLpC‖ ^ 2 := by rw [Lp.norm_bochnerPlancherelEquiv]
    _ = σ ^ 2 * ‖hr.memLp_two.toLp r‖ ^ 2 := by rw [hr_norm]

/-- **Gröchenig's local-average contraction estimate**: for `0 < σ`, a `(Tmin, Tmax)`-separated
sampling grid `t`, and a continuous real `σ`-band-limited function `f : ℝ → ℝ`,
`‖f - S_{σ, t} (L_t f)‖_{L²} ≤ (Tmax * σ / π) * ‖f‖_{L²}`. -/
theorem norm_sub_sincMidpointSynthesis_localAverageSeq_le {σ Tmin Tmax : ℝ} (hσ : 0 < σ)
    {t : ℤ → ℝ} (ht : IsSeparatedSamplingGrid Tmin Tmax t) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : IsRealBandLimited σ f) :
    ‖hf.memLp_two.toLp f -
        (isRealBandLimited_sincMidpointSynthesis hσ ht
          (memℓp_localAverageSeq ht hf.memLp_two)).memLp_two.toLp
            (sincMidpointSynthesis σ t (localAverageSeq t f))‖ ≤
      Tmax * σ / Real.pi * ‖hf.memLp_two.toLp f‖ := by
  have ha : Memℓp (localAverageSeq t f) 2 := memℓp_localAverageSeq ht hf.memLp_two
  let g : ℝ → ℝ := sincMidpointSynthesis σ t (localAverageSeq t f)
  have hg_cont : Continuous g := continuous_sincMidpointSynthesis hσ ht ha
  have hg_bl : IsRealBandLimited σ g := isRealBandLimited_sincMidpointSynthesis hσ ht ha
  let r : ℝ → ℝ := fun x ↦ f x - g x
  have hr_cont : Continuous r := hf_cont.sub hg_cont
  have hr_bl : IsRealBandLimited σ r := hf.sub hg_bl
  have hr_c1 : ContDiff ℝ 1 r := hr_bl.contDiff_of_continuous hr_cont 1
  let fLp : Lp ℝ 2 (volume : Measure ℝ) := hf.memLp_two.toLp f
  let gLp : Lp ℝ 2 (volume : Measure ℝ) := hg_bl.memLp_two.toLp g
  let rLp : Lp ℝ 2 (volume : Measure ℝ) := hr_bl.memLp_two.toLp r
  have hrLp_eq : rLp = fLp - gLp := by
    refine Lp.ext ?_
    filter_upwards [hr_bl.memLp_two.coeFn_toLp, Lp.coeFn_sub fLp gLp, hf.memLp_two.coeFn_toLp,
      hg_bl.memLp_two.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
  change ‖fLp - gLp‖ ≤ Tmax * σ / Real.pi * ‖fLp‖
  rw [← hrLp_eq]
  have hTmax_pos : 0 < Tmax := ht.1.trans_le ht.2.1
  by_cases hr0 : ‖rLp‖ = 0
  · rw [hr0]; positivity
  by_cases hf0 : ‖fLp‖ = 0
  · have hfLp0 : fLp = 0 := norm_eq_zero.mp hf0
    have hf_ae0 : f =ᵐ[volume] 0 := by
      filter_upwards [hf.memLp_two.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)]
        with x h1 h2
      change fLp x = f x at h1
      rw [← h1, hfLp0, h2]
    have hf_eq0 : ∀ x : ℝ, f x = 0 :=
      congrFun ((hf_cont.ae_eq_iff_eq volume continuous_const).mp hf_ae0)
    have hL0 : localAverageSeq t f = 0 := funext fun k ↦ by
      simp [hf_eq0]
    have hg0 : g = 0 := funext fun x ↦ by
      simp [g, hL0]
    have hr_eq0 : r = 0 := funext fun x ↦ by simp [r, hf_eq0, hg0]
    have hrLp0 : rLp = 0 := by
      refine Lp.ext ?_
      filter_upwards [hr_bl.memLp_two.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)]
        with x h1 h2
      rw [h1, hr_eq0, h2]
    exact False.elim (hr0 (by rw [hrLp0, norm_zero]))
  have hr_pos : 0 < ‖rLp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
  have hf_pos : 0 < ‖fLp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
  obtain ⟨hderiv_int, hderiv_le⟩ :=
    integrable_and_integral_deriv_sq_le_of_isRealBandLimited hσ.le hr_cont hr_bl
  have hfr_int : Integrable (fun u : ℝ ↦ f u * r u) volume :=
    (L2.integrable_inner fLp rLp).congr (by
      filter_upwards [hf.memLp_two.coeFn_toLp, hr_bl.memLp_two.coeFn_toLp] with u h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm])
  have hsum_fr : HasSum (fun k : ℤ ↦ ∫ u in t k..t (k + 1), f u * r u) ⟪fLp, rLp⟫_ℝ := by
    have h1 := hasSum_intervalIntegral_of_grid ht hfr_int
    have hinner : ∫ u : ℝ, f u * r u = ⟪fLp, rLp⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.memLp_two.coeFn_toLp, hr_bl.memLp_two.coeFn_toLp] with u h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rwa [hinner] at h1
  have hsum_gr : HasSum (fun k : ℤ ↦ localAverageSeq t f k * r ((t k + t (k + 1)) / 2))
      ⟪gLp, rLp⟫_ℝ := hasSum_inner_sincMidpointSynthesis hσ ht ha hr_cont hr_bl
  have hsum_diff : HasSum
      (fun k : ℤ ↦ ∫ u in t k..t (k + 1), f u * (r u - r ((t k + t (k + 1)) / 2)))
      (‖rLp‖ ^ 2) := by
    have hsub := hsum_fr.sub hsum_gr
    rw [← inner_sub_left, ← hrLp_eq, real_inner_self_eq_norm_sq] at hsub
    refine hsub.congr_fun fun k ↦ ?_
    have hmul : (fun u : ℝ ↦ f u * (r u - r ((t k + t (k + 1)) / 2))) =
        fun u ↦ f u * r u - r ((t k + t (k + 1)) / 2) * f u := by
      ext u; ring
    have hc_fr : Continuous fun u ↦ f u * r u := hf_cont.mul hr_cont
    have hc_rf : Continuous fun u ↦ r ((t k + t (k + 1)) / 2) * f u :=
      continuous_const.mul hf_cont
    rw [hmul, intervalIntegral.integral_sub
        (hc_fr.intervalIntegrable (μ := volume) _ _)
        (hc_rf.intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_const_mul, localAverageSeq_def, mul_comm]
  let c : ℝ := Real.pi * ‖fLp‖ / (Tmax * σ * ‖rLp‖)
  have hc_pos : 0 < c := by positivity
  have hsum_f2 : HasSum (fun k : ℤ ↦ (2 * c)⁻¹ * ∫ u in t k..t (k + 1), (f u) ^ 2)
      ((2 * c)⁻¹ * ‖fLp‖ ^ 2) := by
    have hf2_eq : ∫ u : ℝ, (f u) ^ 2 = ‖fLp‖ ^ 2 := by
      rw [lp_real_norm_sq_eq_integral]
      exact integral_congr_ae (hf.memLp_two.coeFn_toLp.mono fun u hu ↦ by
        dsimp only; rw [hu])
    simpa only [hf2_eq] using
      (hasSum_intervalIntegral_of_grid ht hf.memLp_two.integrable_sq).mul_left (2 * c)⁻¹
  have hsum_r'2 : HasSum
      (fun k : ℤ ↦ (c / 2 * (Tmax ^ 2 / Real.pi ^ 2)) * ∫ u in t k..t (k + 1), (deriv r u) ^ 2)
      ((c / 2 * (Tmax ^ 2 / Real.pi ^ 2)) * ∫ u : ℝ, (deriv r u) ^ 2) :=
    (hasSum_intervalIntegral_of_grid ht hderiv_int).mul_left _
  have hsum_rhs := hsum_f2.add hsum_r'2
  have hterm_le : ∀ k : ℤ,
      (∫ u in t k..t (k + 1), f u * (r u - r ((t k + t (k + 1)) / 2))) ≤
        (2 * c)⁻¹ * (∫ u in t k..t (k + 1), (f u) ^ 2) +
          (c / 2 * (Tmax ^ 2 / Real.pi ^ 2)) * ∫ u in t k..t (k + 1), (deriv r u) ^ 2 :=
      fun k ↦ by
    have hab : t k ≤ t (k + 1) := (ht.strictMono (lt_add_one k)).le
    have hpt : ∀ u ∈ Set.Icc (t k) (t (k + 1)),
        f u * (r u - r ((t k + t (k + 1)) / 2)) ≤
          (2 * c)⁻¹ * (f u) ^ 2 + c / 2 * (r u - r ((t k + t (k + 1)) / 2)) ^ 2 := fun u _ ↦ by
      have hsq : 0 ≤ (f u - c * (r u - r ((t k + t (k + 1)) / 2))) ^ 2 := sq_nonneg _
      have hmul := mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * c)) hsq
      have hid : (2 * c)⁻¹ * (f u - c * (r u - r ((t k + t (k + 1)) / 2))) ^ 2 =
          (2 * c)⁻¹ * (f u) ^ 2 + c / 2 * (r u - r ((t k + t (k + 1)) / 2)) ^ 2 -
            f u * (r u - r ((t k + t (k + 1)) / 2)) := by
        field_simp [hc_pos.ne']
        ring
      linarith
    have hcont0 : Continuous fun u ↦ f u * (r u - r ((t k + t (k + 1)) / 2)) :=
      hf_cont.mul (hr_cont.sub continuous_const)
    have hcont1 : Continuous fun u ↦ (2 * c)⁻¹ * (f u) ^ 2 :=
      continuous_const.mul (hf_cont.pow 2)
    have hcont2 : Continuous fun u ↦ c / 2 * (r u - r ((t k + t (k + 1)) / 2)) ^ 2 :=
      continuous_const.mul ((hr_cont.sub continuous_const).pow 2)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
      (hcont0.intervalIntegrable _ _)
      ((hcont1.add hcont2).intervalIntegrable _ _) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add
        (hcont1.intervalIntegrable (μ := volume) _ _)
        (hcont2.intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hwirt := integral_sq_sub_midpoint_le hab hr_c1
    have hlen : (t (k + 1) - t k) ^ 2 / Real.pi ^ 2 ≤ Tmax ^ 2 / Real.pi ^ 2 := by
      gcongr
      exact (ht.2.2 k).2
    have hderiv_nn : 0 ≤ ∫ u in t k..t (k + 1), (deriv r u) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hwirt' : (∫ u in t k..t (k + 1), (r u - r ((t k + t (k + 1)) / 2)) ^ 2) ≤
        Tmax ^ 2 / Real.pi ^ 2 * ∫ u in t k..t (k + 1), (deriv r u) ^ 2 :=
      hwirt.trans (mul_le_mul_of_nonneg_right hlen hderiv_nn)
    have hmul_wirt := mul_le_mul_of_nonneg_left hwirt' (by positivity : 0 ≤ c / 2)
    rw [← mul_assoc] at hmul_wirt
    linarith
  have htot : ‖rLp‖ ^ 2 ≤
      (2 * c)⁻¹ * ‖fLp‖ ^ 2 +
        (c / 2 * (Tmax ^ 2 / Real.pi ^ 2)) * ∫ u : ℝ, (deriv r u) ^ 2 :=
    hasSum_le hterm_le hsum_diff hsum_rhs
  have hcmul : (c / 2 * (Tmax ^ 2 / Real.pi ^ 2)) * ∫ u : ℝ, (deriv r u) ^ 2 ≤
      (c / 2 * (Tmax ^ 2 / Real.pi ^ 2)) * (σ ^ 2 * ‖rLp‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hderiv_le (by positivity)
  have hquad : ‖rLp‖ ^ 2 ≤
      (2 * c)⁻¹ * ‖fLp‖ ^ 2 +
        (c / 2 * (Tmax ^ 2 / Real.pi ^ 2)) * (σ ^ 2 * ‖rLp‖ ^ 2) := by
    linarith [htot, hcmul]
  have heval : (2 * c)⁻¹ * ‖fLp‖ ^ 2 +
        (c / 2 * (Tmax ^ 2 / Real.pi ^ 2)) * (σ ^ 2 * ‖rLp‖ ^ 2) =
      (Tmax * σ / Real.pi * ‖fLp‖) * ‖rLp‖ := by
    dsimp only [c]
    field_simp [hσ.ne', hTmax_pos.ne', Real.pi_pos.ne', hf_pos.ne', hr_pos.ne']
    ring
  rw [heval, sq] at hquad
  exact le_of_mul_le_mul_right hquad hr_pos

/-- Iterative Neumann-series reconstruction from a sequence `a : ℤ → ℝ` of local integrals. -/
def localAverageIter (σ : ℝ) (t : ℤ → ℝ) (a : ℤ → ℝ) : ℕ → ℝ → ℝ
  | 0 => sincMidpointSynthesis σ t a
  | n + 1 => fun x ↦ localAverageIter σ t a n x + sincMidpointSynthesis σ t a x -
      sincMidpointSynthesis σ t (localAverageSeq t (localAverageIter σ t a n)) x

/-- Base step `localAverageIter σ t a 0 = sincMidpointSynthesis σ t a`. -/
@[simp]
theorem localAverageIter_zero (σ : ℝ) (t : ℤ → ℝ) (a : ℤ → ℝ) :
    localAverageIter σ t a 0 = sincMidpointSynthesis σ t a := by
  unfold localAverageIter; rfl

/-- Recursive step of `localAverageIter`. -/
@[simp]
theorem localAverageIter_succ (σ : ℝ) (t : ℤ → ℝ) (a : ℤ → ℝ) (n : ℕ) (x : ℝ) :
    localAverageIter σ t a (n + 1) x =
      localAverageIter σ t a n x + sincMidpointSynthesis σ t a x -
        sincMidpointSynthesis σ t (localAverageSeq t (localAverageIter σ t a n)) x := by
  rw [localAverageIter]

/-- Every iterate `localAverageIter σ t a n` (`a ∈ ℓ²(ℤ)`) is real `σ`-band-limited. -/
theorem isRealBandLimited_localAverageIter {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {a : ℤ → ℝ} (ha : Memℓp a 2) (n : ℕ) :
    IsRealBandLimited σ (localAverageIter σ t a n) := by
  induction n with
  | zero =>
    rw [localAverageIter_zero]
    exact isRealBandLimited_sincMidpointSynthesis hσ ht ha
  | succ n ih =>
    have hfun : localAverageIter σ t a (n + 1) =
        (localAverageIter σ t a n + sincMidpointSynthesis σ t a) -
          sincMidpointSynthesis σ t (localAverageSeq t (localAverageIter σ t a n)) :=
      funext fun x ↦ localAverageIter_succ σ t a n x
    rw [hfun]
    exact (ih.add (isRealBandLimited_sincMidpointSynthesis hσ ht ha)).sub
      (isRealBandLimited_sincMidpointSynthesis hσ ht (memℓp_localAverageSeq ht ih.memLp_two))

/-- Every iterate `localAverageIter σ t a n` (`a ∈ ℓ²(ℤ)`) is continuous on `ℝ`. -/
theorem continuous_localAverageIter {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {a : ℤ → ℝ} (ha : Memℓp a 2) (n : ℕ) :
    Continuous (localAverageIter σ t a n) := by
  induction n with
  | zero =>
    rw [localAverageIter_zero]
    exact continuous_sincMidpointSynthesis hσ ht ha
  | succ n ih =>
    have hbl := isRealBandLimited_localAverageIter hσ ht ha n
    have hfun : localAverageIter σ t a (n + 1) = fun x ↦
        (localAverageIter σ t a n x + sincMidpointSynthesis σ t a x) -
          sincMidpointSynthesis σ t (localAverageSeq t (localAverageIter σ t a n)) x :=
      funext fun x ↦ localAverageIter_succ σ t a n x
    rw [hfun]
    exact (ih.add (continuous_sincMidpointSynthesis hσ ht ha)).sub
      (continuous_sincMidpointSynthesis hσ ht (memℓp_localAverageSeq ht hbl.memLp_two))

private lemma localAverageSeq_sub_continuous {t : ℤ → ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    localAverageSeq t (fun x ↦ f x - g x) = localAverageSeq t f - localAverageSeq t g := by
  ext k
  simp only [localAverageSeq_def, Pi.sub_apply]
  exact intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

/-- **Exact-data geometric convergence**: for `0 < σ`, a `(Tmin, Tmax)`-separated grid `t`, and a
continuous real `σ`-band-limited signal `f`,
`‖f - localAverageIter σ t (localAverageSeq t f) n‖_{L²} ≤ (Tmax * σ / π) ^ (n + 1) * ‖f‖_{L²}`. -/
theorem norm_sub_localAverageIter_le {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : IsRealBandLimited σ f) (n : ℕ) :
    ‖hf.memLp_two.toLp f -
        (isRealBandLimited_localAverageIter hσ ht
          (memℓp_localAverageSeq ht hf.memLp_two) n).memLp_two.toLp
            (localAverageIter σ t (localAverageSeq t f) n)‖ ≤
      (Tmax * σ / Real.pi) ^ (n + 1) * ‖hf.memLp_two.toLp f‖ := by
  have ha : Memℓp (localAverageSeq t f) 2 := memℓp_localAverageSeq ht hf.memLp_two
  induction n with
  | zero =>
    have hto : (isRealBandLimited_localAverageIter hσ ht ha 0).memLp_two.toLp
        (localAverageIter σ t (localAverageSeq t f) 0) =
        (isRealBandLimited_sincMidpointSynthesis hσ ht ha).memLp_two.toLp
          (sincMidpointSynthesis σ t (localAverageSeq t f)) := by
      refine Lp.ext ?_
      filter_upwards [(isRealBandLimited_localAverageIter hσ ht ha 0).memLp_two.coeFn_toLp,
        (isRealBandLimited_sincMidpointSynthesis hσ ht ha).memLp_two.coeFn_toLp] with x h1 h2
      rw [h1, h2, localAverageIter_zero]
    rw [hto, pow_one]
    exact norm_sub_sincMidpointSynthesis_localAverageSeq_le hσ ht hf_cont hf
  | succ n ih =>
    let fn : ℝ → ℝ := localAverageIter σ t (localAverageSeq t f) n
    have hfn_cont : Continuous fn := continuous_localAverageIter hσ ht ha n
    have hfn_bl : IsRealBandLimited σ fn := isRealBandLimited_localAverageIter hσ ht ha n
    let e : ℝ → ℝ := fun x ↦ f x - fn x
    have he_cont : Continuous e := hf_cont.sub hfn_cont
    have he_bl : IsRealBandLimited σ e := hf.sub hfn_bl
    have hL_e : localAverageSeq t e = localAverageSeq t f - localAverageSeq t fn :=
      localAverageSeq_sub_continuous hf_cont hfn_cont
    have hS_e : ∀ x : ℝ,
        sincMidpointSynthesis σ t (localAverageSeq t e) x =
          sincMidpointSynthesis σ t (localAverageSeq t f) x -
            sincMidpointSynthesis σ t (localAverageSeq t fn) x := fun x ↦ by
      rw [hL_e]
      exact sincMidpointSynthesis_sub hσ ht ha (memℓp_localAverageSeq ht hfn_bl.memLp_two) x
    have hstep_pt : ∀ x : ℝ,
        f x - localAverageIter σ t (localAverageSeq t f) (n + 1) x =
          e x - sincMidpointSynthesis σ t (localAverageSeq t e) x := fun x ↦ by
      rw [localAverageIter_succ, hS_e x]
      dsimp only [e, fn]
      ring
    let fLp := hf.memLp_two.toLp f
    let fn1Lp := (isRealBandLimited_localAverageIter hσ ht ha (n + 1)).memLp_two.toLp
      (localAverageIter σ t (localAverageSeq t f) (n + 1))
    let eLp := he_bl.memLp_two.toLp e
    let SeLp := (isRealBandLimited_sincMidpointSynthesis hσ ht
      (memℓp_localAverageSeq ht he_bl.memLp_two)).memLp_two.toLp
        (sincMidpointSynthesis σ t (localAverageSeq t e))
    have hto_eq : fLp - fn1Lp = eLp - SeLp := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub fLp fn1Lp, Lp.coeFn_sub eLp SeLp, hf.memLp_two.coeFn_toLp,
        (isRealBandLimited_localAverageIter hσ ht ha (n + 1)).memLp_two.coeFn_toLp,
        he_bl.memLp_two.coeFn_toLp,
        (isRealBandLimited_sincMidpointSynthesis hσ ht
          (memℓp_localAverageSeq ht he_bl.memLp_two)).memLp_two.coeFn_toLp]
        with x h1 h2 h3 h4 h5 h6
      dsimp only [fLp, fn1Lp, eLp, SeLp] at h1 h2 ⊢
      rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5, h6, hstep_pt x]
    let fnLp := hfn_bl.memLp_two.toLp fn
    have heLp_eq : eLp = fLp - fnLp := by
      refine Lp.ext ?_
      filter_upwards [he_bl.memLp_two.coeFn_toLp, Lp.coeFn_sub fLp fnLp,
        hf.memLp_two.coeFn_toLp, hfn_bl.memLp_two.coeFn_toLp] with x h1 h2 h3 h4
      dsimp only [eLp, fLp, fnLp] at h2 ⊢
      rw [h1, h2, Pi.sub_apply, h3, h4]
    have hq_nn : 0 ≤ Tmax * σ / Real.pi := by
      have hT : 0 < Tmax := ht.1.trans_le ht.2.1
      positivity
    change ‖fLp - fn1Lp‖ ≤ _
    rw [hto_eq]
    calc ‖eLp - SeLp‖
        ≤ Tmax * σ / Real.pi * ‖eLp‖ :=
          norm_sub_sincMidpointSynthesis_localAverageSeq_le hσ ht he_cont he_bl
      _ = Tmax * σ / Real.pi * ‖fLp - fnLp‖ := by
          rw [heLp_eq]
      _ ≤ Tmax * σ / Real.pi * ((Tmax * σ / Real.pi) ^ (n + 1) * ‖fLp‖) :=
          mul_le_mul_of_nonneg_left ih hq_nn
      _ = (Tmax * σ / Real.pi) ^ (n + 2) * ‖fLp‖ := by
          rw [← mul_assoc, ← pow_succ']

/-- Under the sub-Nyquist gap condition `Tmax * σ < π`, the iterative reconstructions
`localAverageIter σ t (localAverageSeq t f) n` converge to `f` in `L²(ℝ)`. -/
theorem tendsto_localAverageIter_toLp {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) (hgap : Tmax * σ < Real.pi)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf : IsRealBandLimited σ f) :
    Tendsto
      (fun n : ℕ ↦
        (isRealBandLimited_localAverageIter hσ ht
          (memℓp_localAverageSeq ht hf.memLp_two) n).memLp_two.toLp
            (localAverageIter σ t (localAverageSeq t f) n))
      atTop (𝓝 (hf.memLp_two.toLp f)) := by
  have hT : 0 < Tmax := ht.1.trans_le ht.2.1
  have hq0 : 0 ≤ Tmax * σ / Real.pi := by positivity
  have hq1 : Tmax * σ / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hgap
  have hpow : Tendsto (fun n : ℕ ↦ (Tmax * σ / Real.pi) ^ (n + 1) * ‖hf.memLp_two.toLp f‖)
      atTop (𝓝 (0 * ‖hf.memLp_two.toLp f‖)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)).mul_const _
  rw [zero_mul] at hpow
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpow
  rw [norm_sub_rev]
  exact norm_sub_localAverageIter_le hσ ht hf_cont hf n

/-- **Perturbation stability of `localAverageIter`**: for `Tmax * σ < π` and any `a, b ∈ ℓ²(ℤ)`,
`‖R_n(a) - R_n(b)‖_{L²} ≤ ‖S_{σ, t}(a - b)‖_{L²} / (1 - Tmax * σ / π)`. -/
theorem norm_localAverageIter_sub_le {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) (hgap : Tmax * σ < Real.pi)
    {a b : ℤ → ℝ} (ha : Memℓp a 2) (hb : Memℓp b 2) (n : ℕ) :
    ‖(isRealBandLimited_localAverageIter hσ ht ha n).memLp_two.toLp
        (localAverageIter σ t a n) -
      (isRealBandLimited_localAverageIter hσ ht hb n).memLp_two.toLp
        (localAverageIter σ t b n)‖ ≤
      ‖(isRealBandLimited_sincMidpointSynthesis hσ ht (ha.sub hb)).memLp_two.toLp
          (sincMidpointSynthesis σ t (a - b))‖ / (1 - Tmax * σ / Real.pi) := by
  have hT : 0 < Tmax := ht.1.trans_le ht.2.1
  let q : ℝ := Tmax * σ / Real.pi
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have hq_lt : q < 1 := (div_lt_one Real.pi_pos).mpr hgap
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  let w : ℝ → ℝ := sincMidpointSynthesis σ t (a - b)
  have hw_bl : IsRealBandLimited σ w := isRealBandLimited_sincMidpointSynthesis hσ ht (ha.sub hb)
  let wLp : Lp ℝ 2 (volume : Measure ℝ) := hw_bl.memLp_two.toLp w
  change _ ≤ ‖wLp‖ / (1 - q)
  induction n with
  | zero =>
    let a0Lp := (isRealBandLimited_localAverageIter hσ ht ha 0).memLp_two.toLp
      (localAverageIter σ t a 0)
    let b0Lp := (isRealBandLimited_localAverageIter hσ ht hb 0).memLp_two.toLp
      (localAverageIter σ t b 0)
    have hto : a0Lp - b0Lp = wLp := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub a0Lp b0Lp,
        (isRealBandLimited_localAverageIter hσ ht ha 0).memLp_two.coeFn_toLp,
        (isRealBandLimited_localAverageIter hσ ht hb 0).memLp_two.coeFn_toLp,
        hw_bl.memLp_two.coeFn_toLp] with x h1 h2 h3 h4
      dsimp only [a0Lp, b0Lp, wLp] at h1 ⊢
      rw [h1, Pi.sub_apply, h2, h3, h4, localAverageIter_zero, localAverageIter_zero,
        ← sincMidpointSynthesis_sub hσ ht ha hb x]
    change ‖a0Lp - b0Lp‖ ≤ ‖wLp‖ / (1 - q)
    rw [hto, le_div_iff₀ h1q]
    nlinarith [norm_nonneg wLp]
  | succ n ih =>
    let an : ℝ → ℝ := localAverageIter σ t a n
    let bn : ℝ → ℝ := localAverageIter σ t b n
    have han_cont : Continuous an := continuous_localAverageIter hσ ht ha n
    have hbn_cont : Continuous bn := continuous_localAverageIter hσ ht hb n
    have han_bl : IsRealBandLimited σ an := isRealBandLimited_localAverageIter hσ ht ha n
    have hbn_bl : IsRealBandLimited σ bn := isRealBandLimited_localAverageIter hσ ht hb n
    let d : ℝ → ℝ := fun x ↦ an x - bn x
    have hd_cont : Continuous d := han_cont.sub hbn_cont
    have hd_bl : IsRealBandLimited σ d := han_bl.sub hbn_bl
    have hL_d : localAverageSeq t d = localAverageSeq t an - localAverageSeq t bn :=
      localAverageSeq_sub_continuous han_cont hbn_cont
    have hS_d : ∀ x : ℝ,
        sincMidpointSynthesis σ t (localAverageSeq t d) x =
          sincMidpointSynthesis σ t (localAverageSeq t an) x -
             sincMidpointSynthesis σ t (localAverageSeq t bn) x := fun x ↦ by
      rw [hL_d]
      exact sincMidpointSynthesis_sub hσ ht
        (memℓp_localAverageSeq ht han_bl.memLp_two)
        (memℓp_localAverageSeq ht hbn_bl.memLp_two) x
    have hstep_pt : ∀ x : ℝ,
        localAverageIter σ t a (n + 1) x - localAverageIter σ t b (n + 1) x =
          (d x - sincMidpointSynthesis σ t (localAverageSeq t d) x) + w x := fun x ↦ by
      rw [localAverageIter_succ, localAverageIter_succ, hS_d x,
        show w x = sincMidpointSynthesis σ t a x - sincMidpointSynthesis σ t b x from
          sincMidpointSynthesis_sub hσ ht ha hb x]
      dsimp only [d, an, bn]
      ring
    let an1Lp := (isRealBandLimited_localAverageIter hσ ht ha (n + 1)).memLp_two.toLp
      (localAverageIter σ t a (n + 1))
    let bn1Lp := (isRealBandLimited_localAverageIter hσ ht hb (n + 1)).memLp_two.toLp
      (localAverageIter σ t b (n + 1))
    let dLp := hd_bl.memLp_two.toLp d
    let SdLp := (isRealBandLimited_sincMidpointSynthesis hσ ht
      (memℓp_localAverageSeq ht hd_bl.memLp_two)).memLp_two.toLp
        (sincMidpointSynthesis σ t (localAverageSeq t d))
    have hto_eq : an1Lp - bn1Lp = (dLp - SdLp) + wLp := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub an1Lp bn1Lp, Lp.coeFn_add (dLp - SdLp) wLp,
        Lp.coeFn_sub dLp SdLp,
        (isRealBandLimited_localAverageIter hσ ht ha (n + 1)).memLp_two.coeFn_toLp,
        (isRealBandLimited_localAverageIter hσ ht hb (n + 1)).memLp_two.coeFn_toLp,
        hd_bl.memLp_two.coeFn_toLp,
        (isRealBandLimited_sincMidpointSynthesis hσ ht
          (memℓp_localAverageSeq ht hd_bl.memLp_two)).memLp_two.coeFn_toLp,
        hw_bl.memLp_two.coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7 h8
      dsimp only [an1Lp, bn1Lp, dLp, SdLp, wLp] at h1 h2 h3 ⊢
      rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.sub_apply, h4, h5, h6, h7, h8, hstep_pt x]
    let anLp := han_bl.memLp_two.toLp an
    let bnLp := hbn_bl.memLp_two.toLp bn
    have hdLp_eq : dLp = anLp - bnLp := by
      refine Lp.ext ?_
      filter_upwards [hd_bl.memLp_two.coeFn_toLp, Lp.coeFn_sub anLp bnLp,
        han_bl.memLp_two.coeFn_toLp, hbn_bl.memLp_two.coeFn_toLp] with x h1 h2 h3 h4
      dsimp only [dLp, anLp, bnLp] at h2 ⊢
      rw [h1, h2, Pi.sub_apply, h3, h4]
    change ‖an1Lp - bn1Lp‖ ≤ _
    rw [hto_eq]
    calc ‖(dLp - SdLp) + wLp‖
        ≤ ‖dLp - SdLp‖ + ‖wLp‖ :=
          norm_add_le _ _
      _ ≤ q * ‖dLp‖ + ‖wLp‖ :=
          add_le_add_left
            (norm_sub_sincMidpointSynthesis_localAverageSeq_le hσ ht hd_cont hd_bl) _
      _ = q * ‖anLp - bnLp‖ + ‖wLp‖ := by
          rw [hdLp_eq]
      _ ≤ q * (‖wLp‖ / (1 - q)) + ‖wLp‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih hq_nn) _
      _ = ‖wLp‖ / (1 - q) := by
          field_simp [h1q.ne']
          ring

/-- **Combined perturbed-data reconstruction error bound**: for `Tmax * σ < π`, a continuous real
`σ`-band-limited signal `f`, and any perturbed measurement sequence `aTilde ∈ ℓ²(ℤ)`,
`‖f - R_n(aTilde)‖_{L²} ≤ ‖S_{σ, t}(aTilde - L_t f)‖_{L²} / (1 - Tmax * σ / π) +
(Tmax * σ / π) ^ (n + 1) * ‖f‖_{L²}`. -/
theorem norm_sub_localAverageIter_of_perturbed_le {σ Tmin Tmax : ℝ} (hσ : 0 < σ) {t : ℤ → ℝ}
    (ht : IsSeparatedSamplingGrid Tmin Tmax t) (hgap : Tmax * σ < Real.pi)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf : IsRealBandLimited σ f)
    {aTilde : ℤ → ℝ} (haTilde : Memℓp aTilde 2) (n : ℕ) :
    ‖hf.memLp_two.toLp f -
        (isRealBandLimited_localAverageIter hσ ht haTilde n).memLp_two.toLp
          (localAverageIter σ t aTilde n)‖ ≤
      ‖(isRealBandLimited_sincMidpointSynthesis hσ ht
          (haTilde.sub (memℓp_localAverageSeq ht hf.memLp_two))).memLp_two.toLp
            (sincMidpointSynthesis σ t (aTilde - localAverageSeq t f))‖ /
          (1 - Tmax * σ / Real.pi) +
        (Tmax * σ / Real.pi) ^ (n + 1) * ‖hf.memLp_two.toLp f‖ := by
  have ha : Memℓp (localAverageSeq t f) 2 := memℓp_localAverageSeq ht hf.memLp_two
  let fLp := hf.memLp_two.toLp f
  let rExact := (isRealBandLimited_localAverageIter hσ ht ha n).memLp_two.toLp
    (localAverageIter σ t (localAverageSeq t f) n)
  let rTilde := (isRealBandLimited_localAverageIter hσ ht haTilde n).memLp_two.toLp
    (localAverageIter σ t aTilde n)
  have htri : ‖fLp - rTilde‖ ≤ ‖rTilde - rExact‖ + ‖fLp - rExact‖ := by
    calc ‖fLp - rTilde‖ = ‖(fLp - rExact) - (rTilde - rExact)‖ := by abel_nf
      _ ≤ ‖fLp - rExact‖ + ‖rTilde - rExact‖ := norm_sub_le _ _
      _ = ‖rTilde - rExact‖ + ‖fLp - rExact‖ := add_comm _ _
  exact htri.trans (add_le_add
    (norm_localAverageIter_sub_le hσ ht hgap haTilde ha n)
    (norm_sub_localAverageIter_le hσ ht hf_cont hf n))

/-- The uniform half-Nyquist lattice `k ↦ k * (π / (2 * σ))` is a separated sampling grid with
`Tmin = Tmax = π / (2 * σ)`. -/
theorem isSeparatedSamplingGrid_uniform_half_nyquist {σ : ℝ} (hσ : 0 < σ) :
    IsSeparatedSamplingGrid (Real.pi / (2 * σ)) (Real.pi / (2 * σ))
      (fun k : ℤ ↦ (k : ℝ) * (Real.pi / (2 * σ))) := by
  refine isSeparatedSamplingGrid_iff.mpr ⟨by positivity, le_rfl, fun k ↦ ?_⟩
  have hdiff : ((k + 1 : ℤ) : ℝ) * (Real.pi / (2 * σ)) - (k : ℝ) * (Real.pi / (2 * σ)) =
      Real.pi / (2 * σ) := by
    push_cast; ring
  rw [hdiff]
  exact ⟨le_rfl, le_rfl⟩

/-- Non-degenerate benchmark witness: for every `σ > 0`, the uniform half-Nyquist lattice and
`bandlimitedSinc σ` satisfy the sub-Nyquist gap condition with contraction factor `1 / 2` and
strictly positive `L²` norm `√(σ / π) > 0`. -/
theorem exists_separatedSamplingGrid_contraction_witness {σ : ℝ} (hσ : 0 < σ) :
    ∃ (Tmin Tmax : ℝ) (t : ℤ → ℝ) (f : ℝ → ℝ) (hf : IsRealBandLimited σ f),
      IsSeparatedSamplingGrid Tmin Tmax t ∧
        Tmax * σ / Real.pi = 1 / 2 ∧
        Continuous f ∧
        0 < ‖hf.memLp_two.toLp f‖ := by
  refine ⟨Real.pi / (2 * σ), Real.pi / (2 * σ),
    fun k : ℤ ↦ (k : ℝ) * (Real.pi / (2 * σ)), bandlimitedSinc σ,
    isRealBandLimited_bandlimitedSinc hσ.le,
    isSeparatedSamplingGrid_uniform_half_nyquist hσ, ?_,
    continuous_bandlimitedSinc σ, ?_⟩
  · field_simp [hσ.ne', Real.pi_pos.ne']
  · have heq : (isRealBandLimited_bandlimitedSinc hσ.le).memLp_two.toLp (bandlimitedSinc σ) =
        (memLp_two_bandlimitedSinc hσ.le).toLp (bandlimitedSinc σ) := rfl
    rw [heq, norm_toLp_bandlimitedSinc hσ.le]
    exact Real.sqrt_pos.mpr (div_pos hσ Real.pi_pos)

end GrochenigContractionAndIteration

end MeasureTheory
