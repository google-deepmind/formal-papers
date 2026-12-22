module

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import PaperLib.Probability.Renewal.StoppedWalk
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Moments

/-!
# Stopped Random Walks: Rosenthal Inequalities, Uniform Integrability, and Moment Convergence

Higher-moment Rosenthal inequalities and exact-order moment convergence for renewal-stopped random
walks $\sum_{k=0}^{N(t)} X_k$ ($N(t) = \mathrm{renewalCountNat}\, T\, t$) for i.i.d.
$(T_n, X_n)_{n \ge 0}$: stopped-walk Rosenthal bounds and uniform integrability of
$|S_{N(t)+1} / \sqrt{t}|^r$ for $r \ge 2$ (Gut, *Stopped Random Walks*, Thm. 1.5.1, Thm. 4.2.3),
exact-order moment convergence under convergence in distribution and $L^r$ uniform integrability
(Gut, *Probability: A Graduate Course*, Thm. 5.5.9), and a Rademacher stopped-walk witness.

## Main declarations

* `TauCeti.Probability.exists_integral_stopped_nonneg_sum_rpow_le`,
  `TauCeti.Probability.integral_abs_sum_range_renewalCountNat_succ_rpow_le`,
  `TauCeti.Probability.uniformIntegrable_abs_sum_range_renewalCountNat_succ_div_sqrt_rpow`
* `TauCeti.Probability.exists_wald_and_stoppedWalk_uniformIntegrable_witness`
* `ProbabilityTheory.tendsto_integral_abs_rpow_of_tendstoInDistribution_of_uniformIntegrable`,
  `ProbabilityTheory.tendsto_integral_pow_of_tendstoInDistribution_of_uniformIntegrable`

## References

* Svante Janson, *On a central limit theorem in renewal theory*, arXiv:2305.13229 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti.Probability

section StoppedWalkRosenthalHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {X : ℕ → Ω → ℝ}

private lemma pair_map_indep_id {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hi : iIndepFun (fun k ω ↦ (T k ω, X k ω)) P)
    (hd : ∀ k, IdentDistrib (fun ω ↦ (T k ω, X k ω)) (fun ω ↦ (T 0 ω, X 0 ω)) P P) :
    iIndepFun (fun k ω ↦ (T k ω, φ (X k ω))) P ∧
      ∀ k, IdentDistrib (fun ω ↦ (T k ω, φ (X k ω))) (fun ω ↦ (T 0 ω, φ (X 0 ω))) P P :=
  ⟨hi.comp (fun _ p ↦ (p.1, φ p.2)) (fun _ ↦ measurable_fst.prodMk (hφ.comp measurable_snd)),
    fun k ↦ (hd k).comp (measurable_fst.prodMk (hφ.comp measurable_snd))⟩

private lemma integrable_of_abs_rpow [IsProbabilityMeasure P] {f : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : Measurable f) (hfp : Integrable (fun ω ↦ |f ω| ^ p) P) : Integrable f P := by
  simpa only [Real.rpow_one, integrable_norm_iff hf.aestronglyMeasurable] using
    integrable_norm_rpow_of_le hf.aestronglyMeasurable zero_le_one (zero_le_one.trans hp) hp
      (by simpa only [Real.norm_eq_abs] using hfp)

private lemma add_rpow_le_mul_add {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hc := (convexOn_rpow hp).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) zero_le_two] at hc
  have h2p : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos p
  have hm := mul_le_mul_of_nonneg_left hc h2p.le
  rwa [mul_div_cancel₀ _ h2p.ne', show (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) =
    2 ^ (p - 1) * (a ^ p + b ^ p) by rw [Real.rpow_sub two_pos, Real.rpow_one]; ring] at hm

private lemma finset_sum_rpow_le {m : ℕ} {a : ℕ → ℝ} {s : ℝ} (hs : 0 < s) (ha : ∀ k, 0 ≤ a k) :
    (∑ k ∈ Finset.range m, a k) ^ s ≤ (m : ℝ) ^ s * ∑ k ∈ Finset.range m, (a k) ^ s := by
  by_cases hm0 : m = 0
  · subst hm0; simp [Real.zero_rpow hs.ne']
  · have hnn : 0 ≤ ∑ j ∈ Finset.range m, (a j) ^ s :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (ha j) s
    have hterm (k : ℕ) (hk : k ∈ Finset.range m) :
        a k ≤ (∑ j ∈ Finset.range m, (a j) ^ s) ^ (1 / s) :=
      (by rw [← Real.rpow_mul (ha k), mul_one_div_cancel hs.ne', Real.rpow_one] :
        a k = ((a k) ^ s) ^ (1 / s)).trans_le (Real.rpow_le_rpow (Real.rpow_nonneg (ha k) s)
        (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (ha j) s) hk) (by positivity))
    exact (Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ ha k)
      (by simpa only [Finset.card_range, nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hterm)
      hs.le).trans_eq (by rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hnn _),
        ← Real.rpow_mul hnn, one_div_mul_cancel hs.ne', Real.rpow_one])

private lemma eLpNorm_one_of_nonneg {f : Ω → ℝ} (hf : Integrable f P) (hnn : ∀ ω, 0 ≤ f ω) :
    eLpNorm f 1 P = ENNReal.ofReal (∫ ω, f ω ∂P) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hnn)]
  exact lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn ω)]

private lemma tendsto_integral_tail_rpow_zero {f : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : Measurable f) (hf_int : Integrable (fun ω ↦ |f ω| ^ r) P) :
    Tendsto (fun K : ℕ ↦ ∫ ω, |if (K : ℝ) < |f ω| then f ω else 0| ^ r ∂P) atTop (𝓝 0) := by
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun ω ↦ |f ω| ^ r)
    (F := fun K ω ↦ |if (K : ℝ) < |f ω| then f ω else 0| ^ r) (f := fun _ ↦ (0 : ℝ))
    (fun K ↦ ((continuous_abs.measurable.comp (Measurable.ite
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf))
      hf measurable_const)).pow_const r).aestronglyMeasurable) hf_int
    (fun K ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; by_cases hlt : (K : ℝ) < |f ω|
      · simp [hlt]
      · simp [hlt, Real.zero_rpow hr.ne', Real.rpow_nonneg (abs_nonneg _)])
    (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' <|
      (eventually_ge_atTop (⌈|f ω|⌉₊ + 1)).mono fun K hK ↦ by
        have hle : |f ω| ≤ (K : ℝ) :=
          (Nat.le_ceil |f ω|).trans (by exact_mod_cast (Nat.le_succ _).trans hK)
        simp [hle.not_gt, Real.zero_rpow hr.ne'])

private lemma measurable_sum_range_renewalCountNat_succ (hT : ∀ n, Measurable (T n))
    (hX : ∀ n, Measurable (X n)) (t : ℝ≥0) :
    Measurable (fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω) :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × Ω ↦ ∑ k ∈ Finset.range (p.1 + 1), X k p.2) fun n ↦ by
      simpa only using Finset.measurable_fun_sum (Finset.range (n + 1)) fun k _ ↦ hX k).comp
    ((measurable_renewalCountNat hT t).prodMk measurable_id)

private lemma integrable_renewalCountNat_succ_rpow (hT : ∀ n, Measurable (T n)) (hi : iIndepFun T P)
    (hd : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1) (t : ℝ≥0)
    {p : ℝ} (_hp : 0 ≤ p) : Integrable (fun ω ↦ (((renewalCountNat T t ω + 1 : ℕ) : ℝ)) ^ p) P := by
  have := hi.isProbabilityMeasure; set q : ℝ := max p 1; have hq1 : 1 ≤ q := le_max_right p 1
  have hmem : MemLp (fun ω ↦ ((renewalCountNat T t ω + 1 : ℕ) : ℝ)) (ENNReal.ofReal q) P :=
    ((memLp_toReal_renewalCount hT hi hd hzero t (p := ENNReal.ofReal q)
      ENNReal.ofReal_ne_top).add (memLp_const (1 : ℝ))).ae_eq <|
      (ae_natCast_renewalCountNat hi hd hzero).mono fun _ hω ↦ by simp [← hω t]
  have hq_int : Integrable (fun ω ↦ (((renewalCountNat T t ω + 1 : ℕ) : ℝ)) ^ q) P := by
    have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have h1 := hmem.norm_rpow_div (q := ENNReal.ofReal q) (Or.inl hq_ne) ENNReal.ofReal_ne_top
    rw [ENNReal.div_self hq_ne ENNReal.ofReal_ne_top, memLp_one_iff_integrable] at h1
    exact h1.congr (ae_of_all _ fun ω ↦ by
      dsimp only; rw [Real.norm_of_nonneg (Nat.cast_nonneg _), ENNReal.toReal_ofReal (by linarith)])
  exact hq_int.mono'
    ((measurable_from_top.comp ((measurable_renewalCountNat hT t).add measurable_const)).pow_const
      p).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos _) (le_max_left p 1))

private lemma integral_renewalCountNat_succ_eq (hT : ∀ n, Measurable (T n)) (hi : iIndepFun T P)
    (hd : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1) (t : ℝ≥0) :
    ∫ ω, ((renewalCountNat T t ω + 1 : ℕ) : ℝ) ∂P = (∫ ω, (renewalCountNat T t ω : ℝ) ∂P) + 1 := by
  have := hi.isProbabilityMeasure
  have hN : Integrable (fun ω ↦ (renewalCountNat T t ω : ℝ)) P :=
    (integrable_toReal_renewalCount hT hi hd hzero t).congr <|
      (ae_natCast_renewalCountNat hi hd hzero).mono fun _ hω ↦ by
        dsimp only; rw [← hω t, ENNReal.toReal_natCast]
  simpa only [Nat.cast_add, Nat.cast_one, integral_const, probReal_univ, one_smul] using
    integral_add hN (integrable_const (1 : ℝ))

private lemma integral_renewalCountNat_succ_div_rpow_le (hT : ∀ n, Measurable (T n))
    (hi : iIndepFun T P) (hd : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    {p C : ℝ} (hp : 0 ≤ p) (hC0 : 0 ≤ C) {t : ℝ≥0} (ht : 1 ≤ t)
    (hlint : ∫⁻ ω, ENNReal.ofReal ((((renewalCountNat T t ω + 1 : ℕ) : ℝ) / (t : ℝ)) ^ p) ∂P ≤
      ENNReal.ofReal C) :
    (∫ ω, ((renewalCountNat T t ω + 1 : ℕ) : ℝ) ^ p ∂P) / (t : ℝ) ^ p ≤ C := by
  have ht0 : (0 : ℝ) < (t : ℝ) := zero_lt_one.trans_le (by exact_mod_cast ht)
  simp_rw [Real.div_rpow (Nat.cast_nonneg _) ht0.le] at hlint
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_renewalCountNat_succ_rpow hT hi hd hzero t hp).div_const ((t : ℝ) ^ p))
    (ae_of_all _ fun _ ↦ by positivity), integral_div] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff hC0).1 hlint

end StoppedWalkRosenthalHelpers

/-! ### Stopped-Walk Rosenthal Inequality and Uniform Integrability -/

section StoppedWalkRosenthal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma sum_sq_rpow_half_le_sum_rpow {m : ℕ} {f : ℕ → ℝ} {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (∑ k ∈ Finset.range m, (f k) ^ 2) ^ (q / 2) ≤ ∑ k ∈ Finset.range m, |f k| ^ q := by
  induction m with
  | zero => simp [Real.zero_rpow (by linarith : q / 2 ≠ 0)]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine (Real.rpow_add_le_add_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sq_nonneg _) (by linarith) (by linarith)).trans ?_
    rw [show ((f n) ^ 2) ^ (q / 2) = |f n| ^ q by
      rw [← sq_abs, ← Real.rpow_natCast |f n| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring]; linarith

private lemma sum_sq_rpow_half_le_young {m : ℕ} {f g : ℕ → ℝ} {q D : ℝ} (hq : 2 < q) (hD : 0 < D)
    (hg_nn : ∀ k, 0 ≤ g k) (hle : ∀ k ∈ Finset.range m, |f k| ≤ g k) :
    D * (∑ k ∈ Finset.range m, (f k) ^ 2) ^ (q / 2) ≤ (1 / 2) * (∑ k ∈ Finset.range m, g k) ^ q +
      (2 : ℝ) ^ ((q - 2) / q) * D ^ (2 * (q - 1) / q) * ∑ k ∈ Finset.range m, (g k) ^ q := by
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq; have hqm1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  set α : ℝ := (q - 2) / (2 * (q - 1)); set β : ℝ := q / (2 * (q - 1))
  have hc1 : ((q - 1) / (q - 2)).HolderConjugate (q - 1) := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hqm2).mpr (by linarith), by field_simp [hqm2.ne', hqm1.ne']; ring⟩
  have h1 : ∑ k ∈ Finset.range m, (f k) ^ 2 ≤
      ∑ k ∈ Finset.range m, ((g k) ^ ((q - 2) / (q - 1)) * (g k) ^ (q / (q - 1))) :=
    Finset.sum_le_sum fun k hk ↦ by
      rw [← Real.rpow_add' (hg_nn k) (by positivity), show (q - 2) / (q - 1) + q / (q - 1) = 2 by
        field_simp [hqm1.ne']; ring, Real.rpow_ofNat, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle k hk) 2
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range m) hc1
    (f := fun k ↦ (g k) ^ ((q - 2) / (q - 1))) (g := fun k ↦ (g k) ^ (q / (q - 1)))
    (fun k _ ↦ Real.rpow_nonneg (hg_nn k) _) (fun k _ ↦ Real.rpow_nonneg (hg_nn k) _)
  have hA : ∑ k ∈ Finset.range m, ((g k) ^ ((q - 2) / (q - 1))) ^ ((q - 1) / (q - 2)) =
      ∑ k ∈ Finset.range m, g k := Finset.sum_congr rfl fun k _ ↦ by
    rw [← Real.rpow_mul (hg_nn k), show (q - 2) / (q - 1) * ((q - 1) / (q - 2)) = 1 by
      field_simp [hqm2.ne', hqm1.ne'], Real.rpow_one]
  have hB : ∑ k ∈ Finset.range m, ((g k) ^ (q / (q - 1))) ^ (q - 1) =
      ∑ k ∈ Finset.range m, (g k) ^ q := Finset.sum_congr rfl fun k _ ↦ by
    rw [← Real.rpow_mul (hg_nn k), show q / (q - 1) * (q - 1) = q by field_simp [hqm1.ne']]
  rw [hA, hB, show 1 / ((q - 1) / (q - 2)) = (q - 2) / (q - 1) by field_simp [hqm1.ne']] at hh
  set G : ℝ := ∑ k ∈ Finset.range m, g k; set Hq : ℝ := ∑ k ∈ Finset.range m, (g k) ^ q
  have hG : 0 ≤ G := Finset.sum_nonneg fun k _ ↦ hg_nn k
  have hHq : 0 ≤ Hq := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hg_nn k) q
  have hint : (∑ k ∈ Finset.range m, (f k) ^ 2) ^ (q / 2) ≤ (G ^ q) ^ α * Hq ^ β :=
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (h1.trans hh)
      (by positivity)).trans_eq (by
        rw [Real.mul_rpow (Real.rpow_nonneg hG _) (Real.rpow_nonneg hHq _), ← Real.rpow_mul hG,
          ← Real.rpow_mul hG, ← Real.rpow_mul hHq]
        congr 2 <;> [dsimp only [α]; dsimp only [β]] <;> field_simp [hqm1.ne'])
  set p₁ : ℝ := 2 * (q - 1) / (q - 2); set q₂ : ℝ := 2 * (q - 1) / q
  have hc : p₁.HolderConjugate q₂ := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hqm2).mpr (by linarith),
      by dsimp only [p₁, q₂]; field_simp [hqm2.ne', hqm1.ne', hq0.ne']; ring⟩
  set u : ℝ := ((1 / 2 : ℝ) * G ^ q) ^ α; set v : ℝ := (2 : ℝ) ^ α * D * Hq ^ β
  have hy := Real.young_inequality_of_nonneg (by positivity : 0 ≤ u) (by positivity : 0 ≤ v) hc
  have huv : u * v = D * ((G ^ q) ^ α * Hq ^ β) := by
    dsimp only [u, v]; rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hG q)]
    have h2 : (1 / 2 : ℝ) ^ α * (2 : ℝ) ^ α = 1 := by
      rw [← Real.mul_rpow (by norm_num) zero_le_two, one_div_mul_cancel two_ne_zero, Real.one_rpow]
    linear_combination D * (G ^ q) ^ α * Hq ^ β * h2
  have hu : u ^ p₁ / p₁ ≤ (1 / 2) * G ^ q := (div_le_self (by positivity)
    ((one_le_div hqm2).mpr (by linarith))).trans_eq (by dsimp only [u, p₁, α]; rw [← Real.rpow_mul
      (by positivity), show (q - 2) / (2 * (q - 1)) * (2 * (q - 1) / (q - 2)) = 1 by
        field_simp [hqm2.ne', hqm1.ne'], Real.rpow_one])
  have hv : v ^ q₂ / q₂ ≤ (2 : ℝ) ^ ((q - 2) / q) * D ^ (2 * (q - 1) / q) * Hq :=
    (div_le_self (by positivity) ((one_le_div hq0).mpr (by linarith))).trans_eq (by
      dsimp only [v, q₂, α, β]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hD.le,
        ← Real.rpow_mul zero_le_two, show (q - 2) / (2 * (q - 1)) * (2 * (q - 1) / q) = (q - 2) / q
          by field_simp [hqm1.ne', hq0.ne'], ← Real.rpow_mul hHq,
        show q / (2 * (q - 1)) * (2 * (q - 1) / q) = 1 by field_simp [hqm1.ne', hq0.ne'],
        Real.rpow_one])
  linarith [mul_le_mul_of_nonneg_left hint hD.le]

private lemma integral_add_const_rpow_le [IsProbabilityMeasure P] {f : Ω → ℝ} {q c : ℝ}
    (hq : 1 ≤ q) (hf : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) (hfq : Integrable (fun ω ↦ (f ω) ^ q) P)
    (hc0 : 0 ≤ c) (hc_le : c ≤ ∫ ω, f ω ∂P) : Integrable (fun ω ↦ (f ω + c) ^ q) P ∧
      ∫ ω, (f ω + c) ^ q ∂P ≤ (2 : ℝ) ^ q * ∫ ω, (f ω) ^ q ∂P := by
  have hf1 := integrable_of_abs_rpow hq hf (hfq.congr (ae_of_all _ fun ω ↦ by
    dsimp only; rw [abs_of_nonneg (hf_nn ω)]))
  have hc_pow : c ^ q ≤ ∫ ω, (f ω) ^ q ∂P := (Real.rpow_le_rpow hc0 hc_le (by positivity)).trans
    (ConvexOn.map_integral_le (convexOn_rpow hq) (continuousOn_id.rpow_const fun _ _ ↦ Or.inr
      (by positivity)) isClosed_Ici (ae_of_all _ fun ω ↦ mem_Ici.mpr (hf_nn ω)) hf1 hfq)
  have hrhs := (hfq.add (integrable_const (c ^ q))).const_mul ((2 : ℝ) ^ (q - 1))
  have hint : Integrable (fun ω ↦ (f ω + c) ^ q) P := hrhs.mono'
    ((hf.add measurable_const).pow_const q).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (hf_nn ω) hc0) q)]
      exact add_rpow_le_mul_add hq (hf_nn ω) hc0)
  have h1 : ∫ ω, (f ω + c) ^ q ∂P ≤ (2 : ℝ) ^ (q - 1) * ((∫ ω, (f ω) ^ q ∂P) + c ^ q) :=
    (integral_mono hint hrhs fun ω ↦ add_rpow_le_mul_add hq (hf_nn ω) hc0).trans_eq (by
      rw [integral_const_mul, integral_add' hfq (integrable_const _), integral_const, probReal_univ,
        one_smul])
  have h2 : (∫ ω, (f ω) ^ q ∂P) + c ^ q ≤ 2 * ∫ ω, (f ω) ^ q ∂P := by linarith
  exact ⟨hint, (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by
    rw [← mul_assoc, show (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ q by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring])⟩

private lemma integrable_sum_ite_rpow_and_qv {T : ℕ → Ω → ℝ≥0} {Z : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Z n ω)) (fun ω ↦ (T 0 ω, Z 0 ω)) P P)
    {p : ℝ} (hp : 1 ≤ p) (hZ_int : Integrable (fun ω ↦ |Z 0 ω| ^ p) P) (t : ℝ≥0) (m : ℕ) :
    Integrable (fun ω ↦ |∑ k ∈ Finset.range m, if arrival T k ω ≤ t then Z k ω else 0| ^ p) P ∧
    Integrable (fun ω ↦ (∑ k ∈ Finset.range m,
      if arrival T k ω ≤ t then (Z k ω) ^ 2 else 0) ^ (p / 2)) P := by
  have hsum : Integrable (fun ω ↦ ∑ k ∈ Finset.range m, |Z k ω| ^ p) P := integrable_finsetSum _
    fun k _ ↦ ((((hid k).comp measurable_snd).comp
      (continuous_abs.measurable.pow_const p)).integrable_iff).2 hZ_int
  refine ⟨(hsum.const_mul ((m : ℝ) ^ p)).mono' ((continuous_abs.measurable.comp
      (Finset.measurable_fun_sum _ fun k _ ↦ Measurable.ite
        (measurableSet_le (measurable_arrival hT k) measurable_const)
        (hZ k) measurable_const)).pow_const p).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_), (hsum.const_mul ((m : ℝ) ^ (p / 2))).mono'
      ((Finset.measurable_fun_sum _ fun k _ ↦ Measurable.ite
        (measurableSet_le (measurable_arrival hT k) measurable_const)
        ((hZ k).pow_const 2) measurable_const).pow_const (p / 2)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact ((Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
      (finset_sum_rpow_le (by linarith : 0 < p) fun _ ↦ abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
        split_ifs <;> simp [Real.zero_rpow (by linarith : p ≠ 0), Real.rpow_nonneg (abs_nonneg _)])
        (by positivity))
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) _)]
    exact (finset_sum_rpow_le (by linarith : 0 < p / 2) fun _ ↦ by split_ifs <;> positivity).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
        split_ifs
        · rw [← sq_abs, ← Real.rpow_natCast |Z k ω| 2, ← Real.rpow_mul (abs_nonneg _),
            show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]
        · rw [Real.zero_rpow (by linarith : p / 2 ≠ 0)]; positivity) (by positivity))

private lemma integral_abs_sum_indicator_arrival_rpow_le_bdg {T : ℕ → Ω → ℝ≥0} {Z : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Z n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Z n ω)) (fun ω ↦ (T 0 ω, Z 0 ω)) P P)
    {p : ℝ} (hp : 1 ≤ p) (hZ_int : Integrable (fun ω ↦ |Z 0 ω| ^ p) P)
    (hZ0_mean : ∫ ω, Z 0 ω ∂P = 0) (t : ℝ≥0) (m : ℕ) :
    ∫ ω, |∑ k ∈ Finset.range m, if arrival T k ω ≤ t then Z k ω else 0| ^ p ∂P ≤
      discreteBdgConst p *
        ∫ ω, (∑ k ∈ Finset.range m, if arrival T k ω ≤ t then (Z k ω) ^ 2 else 0) ^ (p / 2) ∂P := by
  have := hindep.isProbabilityMeasure; have hZ0_L1 := integrable_of_abs_rpow hp (hZ 0) hZ_int
  let U : ℕ → Ω → ℝ≥0 × ℝ := fun k ω ↦ if k = 0 then (0, 0) else (T (k - 1) ω, Z (k - 1) ω)
  have hU_sm (k : ℕ) : StronglyMeasurable (U k) := by
    rcases k with _ | k
    · exact stronglyMeasurable_const
    · exact ((hT k).prodMk (hZ k)).stronglyMeasurable
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› := Filtration.natural U hU_sm
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, Z k ω
  have hU_adp := Filtration.stronglyAdapted_natural hU_sm
  have hS_adp : StronglyAdapted ℱ S := fun n ↦ by
    rw [show S n = ∑ k ∈ Finset.range n, Z k by ext ω; simp [S]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (continuous_snd.comp_stronglyMeasurable (hU_adp (k + 1))).mono
        (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.1 hk)))
  have hS_int (n : ℕ) : Integrable (S n) P := by
    rw [show S n = ∑ k ∈ Finset.range n, Z k by ext ω; simp [S]]
    exact integrable_finsetSum' _ fun k _ ↦ (((hid k).comp measurable_snd).integrable_iff).2 hZ0_L1
  have hZk_ind (k : ℕ) : Indep (MeasurableSpace.comap (Z k) inferInstance) (ℱ k) P := by
    have hs := indep_iSup_of_disjoint (fun j ↦ ((hT j).prodMk (hZ j)).comap_le) hindep
      (S := ({k} : Set ℕ)) (T := {j : ℕ | j < k}) (by simp); rw [iSup_singleton] at hs
    have h1 : MeasurableSpace.comap (Z k) inferInstance ≤
        MeasurableSpace.comap (fun ω ↦ (T k ω, Z k ω)) inferInstance := by
      rw [show Z k = Prod.snd ∘ fun ω ↦ (T k ω, Z k ω) from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
    have h2 : ℱ k ≤ ⨆ j ∈ {j : ℕ | j < k},
        MeasurableSpace.comap (fun ω ↦ (T j ω, Z j ω)) inferInstance :=
      iSup₂_le fun j hj ↦ by
        rcases j with _ | j
        · intro s hs; obtain ⟨A, _, rfl⟩ := hs; by_cases h0 : ((0 : ℝ≥0), (0 : ℝ)) ∈ A
          · convert MeasurableSet.univ; ext ω; simp [U, h0]
          · convert MeasurableSet.empty; ext ω; simp [U, h0]
        · exact le_biSup (fun i ↦ MeasurableSpace.comap (fun ω ↦ (T i ω, Z i ω)) inferInstance)
            (Nat.lt_of_succ_le hj)
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hs h2) h1
  have hS_mg : Martingale S ℱ P := martingale_of_condExp_sub_eq_zero_nat hS_adp hS_int fun k ↦ by
    rw [show S (k + 1) - S k = Z k by ext ω; simp [S, Finset.sum_range_succ]]
    refine (condExp_indep_eq (hZ k).comap_le (ℱ.le k) (comap_measurable (Z k)).stronglyMeasurable
      (hZk_ind k)).trans ?_
    have hEq : ∫ ω, Z k ω ∂P = ∫ ω, Z 0 ω ∂P := ((hid k).comp measurable_snd).integral_eq
    rw [hEq, hZ0_mean]; rfl
  let H : ℕ → Ω → ℝ := fun j ω ↦
    match j with | 0 => 0 | k + 1 => if arrival T k ω ≤ t then 1 else 0
  have harr_m (k : ℕ) : Measurable[ℱ k] (arrival T k) := by
    rw [show arrival T k = fun ω ↦ ∑ j ∈ Finset.range k, T j ω by ext ω; simp [arrival_def]]
    refine Finset.measurable_fun_sum (Finset.range k) fun j hj ↦ ?_
    have hTj : Measurable[ℱ (j + 1)] (T j) := measurable_fst.comp (hU_adp (j + 1)).measurable
    exact hTj.mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.1 hj))) le_rfl
  have hM_mg := hS_mg.martingaleTransform_of_bdd (H := H) (R := fun _ ↦ 1)
    (fun k ↦ StronglyMeasurable.ite (measurableSet_le (harr_m k) measurable_const)
      stronglyMeasurable_const stronglyMeasurable_const)
    (fun _ ↦ ae_of_all _ fun _ ↦ by dsimp only [H]; split_ifs <;> norm_num)
  have hM_eq (n : ℕ) (ω : Ω) : martingaleTransform H S n ω =
      ∑ k ∈ Finset.range n, if arrival T k ω ≤ t then Z k ω else 0 := by
    rw [martingaleTransform_def]; exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [H, S]; rw [Finset.sum_range_succ, add_sub_cancel_left]; split_ifs <;> simp
  have hqv_eq (ω : Ω) : quadraticVariation (martingaleTransform H S) m ω =
      ∑ k ∈ Finset.range m, if arrival T k ω ≤ t then (Z k ω) ^ 2 else 0 := by
    rw [quadraticVariation_def]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [martingaleTransform_sub_prev]; dsimp only [H, S]
      rw [Finset.sum_range_succ, add_sub_cancel_left]; split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
  simpa only [hM_eq m, hqv_eq] using hM_mg.integral_abs_rpow_le_quadraticVariation
    (ae_of_all _ fun ω ↦ martingaleTransform_zero H S ω) hp m
    ((integrable_sum_ite_rpow_and_qv hT hZ hid hp hZ_int t m).2.congr
      (ae_of_all _ fun ω ↦ by dsimp only; rw [hqv_eq ω]))

omit [MeasurableSpace Ω] in
private lemma sum_range_min_renewalCountNat_succ_eq_ite {T : ℕ → Ω → ℝ≥0} {W : ℕ → Ω → ℝ}
    {ω : Ω} (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (t : ℝ≥0) (m : ℕ) :
    (∑ k ∈ Finset.range (min (renewalCountNat T t ω + 1) m), W k ω) =
      ∑ k ∈ Finset.range m, if arrival T k ω ≤ t then W k ω else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, Nat.lt_succ_iff,
    le_renewalCountNat_iff hω, and_comm]

private lemma integral_sum_ite_arrival_le {T : ℕ → Ω → ℝ≥0} {W : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hW : ∀ n, Measurable (W n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, W n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, W n ω)) (fun ω ↦ (T 0 ω, W 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hW_nn : ∀ n ω, 0 ≤ W n ω)
    (hW_int : Integrable (W 0) P) (t : ℝ≥0) (m : ℕ) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range m, if arrival T k ω ≤ t then W k ω else 0) P ∧
      ∫ ω, (∑ k ∈ Finset.range m, if arrival T k ω ≤ t then W k ω else 0) ∂P ≤
        (∫ ω, ((renewalCountNat T t ω + 1 : ℕ) : ℝ) ∂P) * ∫ ω, W 0 ω ∂P := by
  have hiT : iIndepFun T P := hindep.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  have hdT (n : ℕ) : IdentDistrib (T n) (T 0) P P := (hid n).comp measurable_fst
  have hite : Integrable (fun ω ↦ ∑ k ∈ Finset.range m, if arrival T k ω ≤ t then W k ω else 0) P :=
    integrable_finsetSum _ fun k _ ↦ by
      rw [show (fun ω ↦ if arrival T k ω ≤ t then W k ω else 0) =
          {ω | arrival T k ω ≤ t}.indicator (W k) by
        ext ω; by_cases h : arrival T k ω ≤ t <;> simp [h]]
      exact (((hid k).comp measurable_snd).integrable_iff.2 hW_int).indicator
        (measurableSet_le (measurable_arrival hT k) measurable_const)
  refine ⟨hite, ?_⟩
  rw [integral_renewalCountNat_succ_eq hT hiT hdT hzero t,
    ← integral_sum_range_renewalCountNat_succ hT hW hindep hid hzero hW_int t]
  exact integral_mono_ae hite (integrable_sum_range_renewalCountNat_succ hT hW hindep hid hzero
    hW_int t) ((ae_tendsto_arrival_atTop hiT hdT hzero).mono fun ω hω ↦ by
      dsimp only; rw [← sum_range_min_renewalCountNat_succ_eq_ite hω t m]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_left _ _))
        fun k _ _ ↦ hW_nn k ω)

/-- **Stopped-Walk Nonnegative Sum Moment Inequality**: for every real `q ≥ 1`, there exists `K > 0`
(depending only on `q`) such that for any i.i.d. `(T n, W n)` with `0 ≤ W n`,
`P {T 0 = 0} < 1`, and `Integrable (fun ω ↦ (W 0 ω) ^ q) P`,
`∫ (∑_{k < min(N(t)+1, m)} W_k)^q ≤ K * (E[(N(t)+1)^q] * (E[W_0])^q + E[N(t)+1] * E[W_0^q])`. -/
theorem exists_integral_stopped_nonneg_sum_rpow_le {q : ℝ} (hq1 : 1 ≤ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {T : ℕ → Ω → ℝ≥0} {W : ℕ → Ω → ℝ}
      (_hT : ∀ k, Measurable (T k)) (_hW : ∀ k, Measurable (W k))
      (_hindep : iIndepFun (fun k ω ↦ (T k ω, W k ω)) P)
      (_hid : ∀ k, IdentDistrib (fun ω ↦ (T k ω, W k ω)) (fun ω ↦ (T 0 ω, W 0 ω)) P P)
      (_hzero : P {ω | T 0 ω = 0} < 1) (_hW_nn : ∀ k ω, 0 ≤ W k ω)
      (_hWq_int : Integrable (fun ω ↦ (W 0 ω) ^ q) P) (t : ℝ≥0) (m : ℕ),
      ∫ ω, (∑ k ∈ Finset.range (min (renewalCountNat T t ω + 1) m), W k ω) ^ q ∂P ≤
        K * ((∫ ω, ((renewalCountNat T t ω + 1 : ℕ) : ℝ) ^ q ∂P) * (∫ ω, W 0 ω ∂P) ^ q +
          (∫ ω, ((renewalCountNat T t ω + 1 : ℕ) : ℝ) ∂P) * (∫ ω, (W 0 ω) ^ q ∂P)) := by
  let D : ℝ := (2 : ℝ) ^ (q - 1) * discreteBdgConst q
  have hD_pos : 0 < D := by have := discreteBdgConst_pos q; positivity
  let K : ℝ := if q ≤ 2 then (2 : ℝ) ^ (2 * q - 1) + D * (2 : ℝ) ^ q
    else (2 : ℝ) ^ (2 * q) + 2 * (2 : ℝ) ^ ((q - 2) / q) * D ^ (2 * (q - 1) / q) * (2 : ℝ) ^ q
  refine ⟨K, by dsimp only [K]; split_ifs <;> positivity,
    fun {Ω} _ {P} {T} {W} hT hW hindep hid hzero hW_nn hWq_int t m ↦ ?_⟩
  have := hindep.isProbabilityMeasure
  have hiT : iIndepFun T P := hindep.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  have hdT (n : ℕ) : IdentDistrib (T n) (T 0) P P := (hid n).comp measurable_fst
  set μW : ℝ := ∫ ω, W 0 ω ∂P; have hμW_nn : 0 ≤ μW := integral_nonneg fun ω ↦ hW_nn 0 ω
  let N1 (ω : Ω) : ℝ := ((renewalCountNat T t ω + 1 : ℕ) : ℝ)
  let Z (k : ℕ) (ω : Ω) : ℝ := W k ω - μW
  let fZ (k : ℕ) (ω : Ω) : ℝ := if arrival T k ω ≤ t then Z k ω else 0
  let fY (k : ℕ) (ω : Ω) : ℝ := if arrival T k ω ≤ t then W k ω + μW else 0
  let Ysum (ω : Ω) : ℝ := ∑ k ∈ Finset.range m, fY k ω
  let gq (k : ℕ) (ω : Ω) : ℝ := if arrival T k ω ≤ t then (W k ω + μW) ^ q else 0
  set ENq : ℝ := ∫ ω, N1 ω ^ q ∂P; set EN : ℝ := ∫ ω, N1 ω ∂P; set EWq : ℝ := ∫ ω, (W 0 ω) ^ q ∂P
  have hEN_nn : 0 ≤ EN := integral_nonneg fun _ ↦ by positivity
  have hENq_nn : 0 ≤ ENq := integral_nonneg fun _ ↦ by positivity
  have hWq_nn : 0 ≤ EWq := integral_nonneg fun ω ↦ Real.rpow_nonneg (hW_nn 0 ω) q
  have hW0_int := integrable_of_abs_rpow hq1 (hW 0)
    (hWq_int.congr (ae_of_all _ fun ω ↦ by dsimp only; rw [abs_of_nonneg (hW_nn 0 ω)]))
  have hZ_m (k : ℕ) : Measurable (Z k) := (hW k).sub measurable_const
  obtain ⟨hZ_i, hZ_d⟩ :=
    pair_map_indep_id (measurable_id.sub (measurable_const (a := μW))) hindep hid
  have hZ0_mean : ∫ ω, Z 0 ω ∂P = 0 := by simp [Z, integral_sub hW0_int (integrable_const μW), μW]
  obtain ⟨hWp_int, hWp_le⟩ := integral_add_const_rpow_le hq1 (hW 0) (hW_nn 0) hWq_int hμW_nn le_rfl
  have hZ_q_int : Integrable (fun ω ↦ |Z 0 ω| ^ q) P := hWp_int.mono'
    ((continuous_abs.measurable.comp (hZ_m 0)).pow_const q).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
      exact Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans
        (by rw [abs_of_nonneg (hW_nn 0 ω), abs_of_nonneg hμW_nn])) (zero_le_one.trans hq1))
  have hbdg := integral_abs_sum_indicator_arrival_rpow_le_bdg hT hZ_m hZ_i hZ_d hq1 hZ_q_int
    hZ0_mean t m
  obtain ⟨hM_q_int, hqv_int⟩ := integrable_sum_ite_rpow_and_qv hT hZ_m hZ_d hq1 hZ_q_int t m
  have hNq_int := integrable_renewalCountNat_succ_rpow hT hiT hdT hzero t (zero_le_one.trans hq1)
  have hYsum_nn (ω : Ω) : 0 ≤ Ysum ω := Finset.sum_nonneg fun k _ ↦ by
    dsimp only [fY]; split_ifs <;> [exact add_nonneg (hW_nn k ω) hμW_nn; exact le_rfl]
  have hYsum_int : Integrable (fun ω ↦ (Ysum ω) ^ q) P :=
    (integrable_sum_ite_rpow_and_qv (Z := fun k ω ↦ W k ω + μW) hT
      (fun k ↦ (hW k).add measurable_const)
      (pair_map_indep_id (measurable_id.add (measurable_const (a := μW))) hindep hid).2 hq1
      (hWp_int.congr (ae_of_all _ fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (add_nonneg (hW_nn 0 ω) hμW_nn)])) t m).1.congr
      (ae_of_all _ fun ω ↦ by dsimp only [Ysum, fY]; rw [abs_of_nonneg (hYsum_nn ω)])
  have hW_ite_int : Integrable
      (fun ω ↦ (∑ k ∈ Finset.range m, if arrival T k ω ≤ t then W k ω else 0) ^ q) P :=
    (integrable_sum_ite_rpow_and_qv hT hW hid hq1 (hWq_int.congr (ae_of_all _ fun ω ↦ by
      dsimp only; rw [abs_of_nonneg (hW_nn 0 ω)])) t m).1.congr (ae_of_all _ fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by
          split_ifs <;> [exact hW_nn k ω; exact le_rfl])])
  have hcongr : ∫ ω, (∑ k ∈ Finset.range (min (renewalCountNat T t ω + 1) m), W k ω) ^ q ∂P =
      ∫ ω, (∑ k ∈ Finset.range m, if arrival T k ω ≤ t then W k ω else 0) ^ q ∂P :=
    integral_congr_ae ((ae_tendsto_arrival_atTop hiT hdT hzero).mono fun ω hω ↦ by
      dsimp only; rw [sum_range_min_renewalCountNat_succ_eq_ite hω t m])
  rw [hcongr]
  set IY : ℝ := ∫ ω, (Ysum ω) ^ q ∂P
  set IQ : ℝ :=
    ∫ ω, (∑ k ∈ Finset.range m, if arrival T k ω ≤ t then (Z k ω) ^ 2 else 0) ^ (q / 2) ∂P
  set IG : ℝ := ∫ ω, (∑ k ∈ Finset.range m, gq k ω) ∂P
  have hW_le_Y : ∫ ω, (∑ k ∈ Finset.range m, if arrival T k ω ≤ t then W k ω else 0) ^ q ∂P ≤ IY :=
    integral_mono hW_ite_int hYsum_int fun ω ↦ Real.rpow_le_rpow
      (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hW_nn k ω; exact le_rfl])
      (Finset.sum_le_sum fun k _ ↦ by dsimp only [fY]; split_ifs <;> linarith)
      (zero_le_one.trans hq1)
  have hY_step1 : IY ≤ D * IQ + (2 : ℝ) ^ (2 * q - 1) * (ENq * μW ^ q) := by
    have hae_Y : ∀ᵐ ω ∂P, (Ysum ω) ^ q ≤ (2 : ℝ) ^ (q - 1) * |∑ k ∈ Finset.range m, fZ k ω| ^ q +
        (2 : ℝ) ^ (2 * q - 1) * (N1 ω ^ q * μW ^ q) := by
      filter_upwards [ae_tendsto_arrival_atTop hiT hdT hzero] with ω hω
      have hcnt :
          (∑ k ∈ Finset.range m, if arrival T k ω ≤ t then (2 * μW) else 0) ≤ 2 * N1 ω * μW := by
        rw [← sum_range_min_renewalCountNat_succ_eq_ite (W := fun _ _ ↦ (2 * μW)) hω t m,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hm : ((min (renewalCountNat T t ω + 1) m : ℕ) : ℝ) ≤ N1 ω := by
          dsimp only [N1]; exact_mod_cast min_le_left _ _
        nlinarith
      have hY_le : Ysum ω ≤ |∑ k ∈ Finset.range m, fZ k ω| + 2 * N1 ω * μW := by
        rw [show Ysum ω = (∑ k ∈ Finset.range m, fZ k ω) +
            (∑ k ∈ Finset.range m, if arrival T k ω ≤ t then (2 * μW) else 0) by
          dsimp only [Ysum, fY, fZ, Z]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
        linarith [le_abs_self (∑ k ∈ Finset.range m, fZ k ω)]
      refine ((Real.rpow_le_rpow (hYsum_nn ω) hY_le (zero_le_one.trans hq1)).trans
        (add_rpow_le_mul_add hq1 (abs_nonneg _) (by positivity))).trans_eq (by
          rw [Real.mul_rpow (by positivity) hμW_nn, Real.mul_rpow zero_le_two (by positivity),
            mul_add, show (2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q * N1 ω ^ q * μW ^ q) =
              ((2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ q) * (N1 ω ^ q * μW ^ q) by ring,
            ← Real.rpow_add two_pos, show q - 1 + q = 2 * q - 1 by ring])
    have h1 := integral_mono_ae hYsum_int ((hM_q_int.const_mul ((2 : ℝ) ^ (q - 1))).add
      ((hNq_int.mul_const (μW ^ q)).const_mul ((2 : ℝ) ^ (2 * q - 1)))) hae_Y
    rw [integral_add' (hM_q_int.const_mul _) ((hNq_int.mul_const _).const_mul _),
      integral_const_mul, integral_const_mul, integral_mul_const] at h1
    have h2 := mul_le_mul_of_nonneg_left hbdg (Real.rpow_nonneg zero_le_two (q - 1))
    dsimp only [D, IY, IQ, ENq, N1] at *; linarith
  obtain ⟨hgp_i, hgp_d⟩ := pair_map_indep_id
    ((measurable_id.add (measurable_const (a := μW))).pow_const q) hindep hid
  obtain ⟨hsum_gq_int, hsum_gq_le'⟩ := integral_sum_ite_arrival_le hT
    (fun k ↦ ((hW k).add measurable_const).pow_const q) hgp_i hgp_d hzero
    (fun k ω ↦ Real.rpow_nonneg (add_nonneg (hW_nn k ω) hμW_nn) q) hWp_int t m
  have hsum_gq_le : IG ≤ (2 : ℝ) ^ q * (EN * EWq) :=
    hsum_gq_le'.trans ((mul_le_mul_of_nonneg_left hWp_le hEN_nn).trans_eq (by ring))
  have heq_f (ω : Ω) : (∑ k ∈ Finset.range m, if arrival T k ω ≤ t then (Z k ω) ^ 2 else 0) =
      ∑ k ∈ Finset.range m, (fZ k ω) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by dsimp only [fZ]; split_ifs <;> simp
  by_cases hq2 : q ≤ 2
  · dsimp only [K]; rw [ite_eq_left hq2]
    have hqv_le_gq : IQ ≤ IG := integral_mono hqv_int hsum_gq_int fun ω ↦ by
      rw [heq_f ω]
      exact (sum_sq_rpow_half_le_sum_rpow (m := m) (f := fun k ↦ fZ k ω) hq1 hq2).trans
        (Finset.sum_le_sum fun k _ ↦ by
          dsimp only [gq, fZ]; split_ifs
          · exact Real.rpow_le_rpow (abs_nonneg _)
              ((abs_sub _ _).trans (by rw [abs_of_nonneg (hW_nn k ω), abs_of_nonneg hμW_nn]))
              (zero_le_one.trans hq1)
          · simp [Real.zero_rpow (by linarith : q ≠ 0)])
    have hD_mul := mul_le_mul_of_nonneg_left (hqv_le_gq.trans hsum_gq_le) hD_pos.le
    have hpos1 : 0 ≤ D * (2 : ℝ) ^ q * (ENq * μW ^ q) := by positivity
    have hpos2 : 0 ≤ (2 : ℝ) ^ (2 * q - 1) * (EN * EWq) := by positivity
    linarith
  · dsimp only [K]; rw [ite_eq_right hq2]
    have hY_young :
        D * IQ ≤ (1 / 2) * IY + (2 : ℝ) ^ ((q - 2) / q) * D ^ (2 * (q - 1) / q) * IG := by
      dsimp only [IQ, IY, IG]; rw [← integral_const_mul]
      refine (integral_mono (hqv_int.const_mul D)
        ((hYsum_int.const_mul (1 / 2)).add
          (hsum_gq_int.const_mul ((2 : ℝ) ^ ((q - 2) / q) * D ^ (2 * (q - 1) / q))))
        fun ω ↦ ?_).trans_eq (by
          rw [integral_add' (hYsum_int.const_mul _) (hsum_gq_int.const_mul _),
            integral_const_mul, integral_const_mul]; rfl)
      have heq_g : (∑ k ∈ Finset.range m, (fY k ω) ^ q) = ∑ k ∈ Finset.range m, gq k ω :=
        Finset.sum_congr rfl fun _ _ ↦ by
          dsimp only [gq, fY]; split_ifs <;> simp [Real.zero_rpow (by linarith : q ≠ 0)]
      dsimp only [Pi.add_apply]; rw [heq_f ω, ← heq_g]
      exact sum_sq_rpow_half_le_young (m := m) (f := fun k ↦ fZ k ω) (g := fun k ↦ fY k ω)
        (not_le.mp hq2) hD_pos (fun k ↦ by
          dsimp only [fY]; split_ifs <;> [exact add_nonneg (hW_nn k ω) hμW_nn; exact le_rfl])
        (fun k _ ↦ by
          dsimp only [fZ, fY]; split_ifs
          · exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hW_nn k ω), abs_of_nonneg hμW_nn])
          · simp)
    have h2pow : 2 * (2 : ℝ) ^ (2 * q - 1) = (2 : ℝ) ^ (2 * q) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
    have hmul_gq := mul_le_mul_of_nonneg_left hsum_gq_le
      (show 0 ≤ (2 : ℝ) ^ ((q - 2) / q) * D ^ (2 * (q - 1) / q) by positivity)
    have hterm_2 :
        2 * ((2 : ℝ) ^ (2 * q - 1) * (ENq * μW ^ q)) = (2 : ℝ) ^ (2 * q) * (ENq * μW ^ q) := by
      linear_combination (ENq * μW ^ q) * h2pow
    have hpos1 : 0 ≤ 2 * (2 : ℝ) ^ ((q - 2) / q) * D ^ (2 * (q - 1) / q) * (2 : ℝ) ^ q *
        (ENq * μW ^ q) := by positivity
    have hpos2 : 0 ≤ (2 : ℝ) ^ (2 * q) * (EN * EWq) := by positivity
    linarith

/-- **Stopped-Walk Rosenthal Inequality** (Gut, *Stopped Random Walks*, Thm. 1.5.1 & Thm. 4.2.3):
for every real `r ≥ 2`, there exists `B > 0` (depending only on `r`) such that for any centered
i.i.d. `(T n, X n)` with `P {T 0 = 0} < 1`, `∫ X 0 ∂P = 0`, and `Integrable (|X 0| ^ r) P`,
the stopped sum `∑ k < renewalCountNat T t + 1, X k` lies in `L^r(P)` and satisfies the Rosenthal
moment bound. -/
theorem integral_abs_sum_range_renewalCountNat_succ_rpow_le {r : ℝ} (hr : 2 ≤ r) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {T : ℕ → Ω → ℝ≥0} {X : ℕ → Ω → ℝ}
      (_hT : ∀ k, Measurable (T k)) (_hX : ∀ k, Measurable (X k))
      (_hindep : iIndepFun (fun k ω ↦ (T k ω, X k ω)) P)
      (_hid : ∀ k, IdentDistrib (fun ω ↦ (T k ω, X k ω)) (fun ω ↦ (T 0 ω, X 0 ω)) P P)
      (_hzero : P {ω | T 0 ω = 0} < 1)
      (_hX0_mean : ∫ ω, X 0 ω ∂P = 0) (_hXr_int : Integrable (fun ω ↦ |X 0 ω| ^ r) P) (t : ℝ≥0),
      Integrable (fun ω ↦ |∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω| ^ r) P ∧
        ∫ ω, |∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω| ^ r ∂P ≤
          B * ((∫ ω, ((renewalCountNat T t ω + 1 : ℕ) : ℝ) ^ (r / 2) ∂P) *
                (∫ ω, (X 0 ω) ^ 2 ∂P) ^ (r / 2) +
              (∫ ω, ((renewalCountNat T t ω + 1 : ℕ) : ℝ) ∂P) * (∫ ω, |X 0 ω| ^ r ∂P)) := by
  obtain ⟨K, hK_pos, hnonneg⟩ :=
    exists_integral_stopped_nonneg_sum_rpow_le (q := r / 2) (by linarith)
  refine ⟨discreteBdgConst r * K, mul_pos (discreteBdgConst_pos r) hK_pos,
    fun {Ω} _ {P} {T} {X} hT hX hindep hid hzero hX0_mean hXr_int t ↦ ?_⟩
  have := hindep.isProbabilityMeasure
  have hiT : iIndepFun T P := hindep.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  have hdT (n : ℕ) : IdentDistrib (T n) (T 0) P P := (hid n).comp measurable_fst
  have hW_rpow (ω : Ω) : ((X 0 ω) ^ 2) ^ (r / 2) = |X 0 ω| ^ r := by
    rw [← sq_abs, ← Real.rpow_natCast |X 0 ω| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  have hWq_int : Integrable (fun ω ↦ ((X 0 ω) ^ 2) ^ (r / 2)) P := by
    simpa only [hW_rpow] using hXr_int
  let N1 (ω : Ω) : ℝ := ((renewalCountNat T t ω + 1 : ℕ) : ℝ)
  set R_rhs : ℝ := (discreteBdgConst r * K) *
    ((∫ ω, N1 ω ^ (r / 2) ∂P) * (∫ ω, (X 0 ω) ^ 2 ∂P) ^ (r / 2) +
      (∫ ω, N1 ω ∂P) * (∫ ω, |X 0 ω| ^ r ∂P))
  have hR_nn : 0 ≤ R_rhs := mul_nonneg (mul_nonneg (discreteBdgConst_pos r).le hK_pos.le)
    (add_nonneg (mul_nonneg (integral_nonneg fun _ ↦ by positivity)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))
      (mul_nonneg (integral_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ by positivity)))
  let M (m : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range m, if arrival T k ω ≤ t then X k ω else 0
  obtain ⟨hsq_i, hsq_d⟩ := pair_map_indep_id (measurable_id.pow_const 2) hindep hid
  have hM_bound (m : ℕ) : ∫⁻ ω, ENNReal.ofReal (|M m ω| ^ r) ∂P ≤ ENNReal.ofReal R_rhs := by
    have hbdg := integral_abs_sum_indicator_arrival_rpow_le_bdg hT hX hindep hid
      (by linarith : 1 ≤ r) hXr_int hX0_mean t m
    have hnn_m := hnonneg hT (fun k ↦ (hX k).pow_const 2) hsq_i hsq_d hzero
      (fun _ _ ↦ sq_nonneg _) hWq_int t m
    have hqv_ae : (fun ω ↦ (∑ k ∈ Finset.range m,
          if arrival T k ω ≤ t then (X k ω) ^ 2 else 0) ^ (r / 2)) =ᵐ[P]
        fun ω ↦ (∑ k ∈ Finset.range (min (renewalCountNat T t ω + 1) m), (X k ω) ^ 2) ^ (r / 2) :=
      (ae_tendsto_arrival_atTop hiT hdT hzero).mono fun ω hω ↦ by
        dsimp only
        rw [sum_range_min_renewalCountNat_succ_eq_ite (W := fun k ω ↦ (X k ω) ^ 2) hω t m]
    rw [integral_congr_ae hqv_ae] at hbdg
    have h1 := hbdg.trans (mul_le_mul_of_nonneg_left hnn_m (discreteBdgConst_pos r).le)
    simp_rw [hW_rpow] at h1
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_sum_ite_rpow_and_qv hT hX hid (by linarith : 1 ≤ r) hXr_int t m).1
      (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (h1.trans_eq (by dsimp only [R_rhs, N1]; ring))
  have hae_lim : ∀ᵐ ω ∂P,
      ENNReal.ofReal (|∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω| ^ r) =
        liminf (fun m : ℕ ↦ ENNReal.ofReal (|M m ω| ^ r)) atTop :=
    (ae_tendsto_arrival_atTop hiT hdT hzero).mono fun ω hω ↦
      (Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' <|
        (eventually_ge_atTop (renewalCountNat T t ω + 1)).mono fun m hm ↦ by
          dsimp only [M]; rw [← sum_range_min_renewalCountNat_succ_eq_ite hω t m,
            min_eq_left hm])).symm
  have hfatou :
      ∫⁻ ω, ENNReal.ofReal (|∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω| ^ r) ∂P ≤
        ENNReal.ofReal R_rhs := by
    rw [lintegral_congr_ae hae_lim]
    exact (lintegral_liminf_le fun m ↦ ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp (Finset.measurable_fun_sum _ fun k _ ↦
        Measurable.ite (measurableSet_le (measurable_arrival hT k) measurable_const)
          (hX k) measurable_const)).pow_const r)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hM_bound))
  have hS_int : Integrable
      (fun ω ↦ |∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω| ^ r) P :=
    ⟨((continuous_abs.measurable.comp (measurable_sum_range_renewalCountNat_succ hT hX t)).pow_const
      r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).2
        (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hS_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hS_int (ae_of_all _ fun _ ↦ by positivity)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hR_nn).1 hfatou

private lemma exists_scaled_rosenthal {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n))
    (hiT : iIndepFun T P) (hdT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) {s : ℝ} (hs : 2 ≤ s) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Z : ℕ → Ω → ℝ} (_hZ : ∀ n, Measurable (Z n))
      (_hZi : iIndepFun (fun n ω ↦ (T n ω, Z n ω)) P)
      (_hZd : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Z n ω)) (fun ω ↦ (T 0 ω, Z 0 ω)) P P)
      (_hZm : ∫ ω, Z 0 ω ∂P = 0) (_hZs : Integrable (fun ω ↦ |Z 0 ω| ^ s) P) (t : Ici (1 : ℝ≥0)),
      Integrable (fun ω ↦ |(∑ k ∈ Finset.range (renewalCountNat T t ω + 1), Z k ω) / √(t : ℝ)| ^ s)
        P ∧ ∫ ω, |(∑ k ∈ Finset.range (renewalCountNat T t ω + 1), Z k ω) / √(t : ℝ)| ^ s ∂P ≤
        A * ∫ ω, |Z 0 ω| ^ s ∂P := by
  have := hiT.isProbabilityMeasure
  obtain ⟨Bs, hBs, hros⟩ := integral_abs_sum_range_renewalCountNat_succ_rpow_le hs
  obtain ⟨Cs, hCs, hCs_b⟩ := exists_lintegral_renewalCountNat_succ_div_rpow_le hT hiT hdT hzero
    (p := s / 2) (by linarith)
  obtain ⟨C1, hC1, hC1_b⟩ := exists_lintegral_renewalCountNat_succ_div_rpow_le hT hiT hdT hzero
    (p := 1) le_rfl
  refine ⟨Bs * (Cs + C1 + 1), by positivity, fun {Z} hZ hZi hZd hZm hZs t ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast t.property
  have ht0 : (0 : ℝ) < (t : ℝ) := zero_lt_one.trans_le ht1
  obtain ⟨hS_int, hS_le⟩ := hros hT hZ hZi hZd hzero hZm hZs t
  have hdiv (ω : Ω) : |(∑ k ∈ Finset.range (renewalCountNat T t ω + 1), Z k ω) / √(t : ℝ)| ^ s =
      |∑ k ∈ Finset.range (renewalCountNat T t ω + 1), Z k ω| ^ s / (t : ℝ) ^ (s / 2) := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), Real.div_rpow (abs_nonneg _)
      (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, show (1 / 2 : ℝ) * s =
        s / 2 by ring]
  simp_rw [hdiv]; refine ⟨hS_int.div_const _, ?_⟩; rw [integral_div]
  have hN_half := integral_renewalCountNat_succ_div_rpow_le hT hiT hdT hzero
    (p := s / 2) (by linarith) hCs t.property (hCs_b t t.property)
  have hN_one : (∫ ω, ((renewalCountNat T t ω + 1 : ℕ) : ℝ) ∂P) / (t : ℝ) ^ (s / 2) ≤ C1 :=
    (div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ by positivity) ht0 (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1
        (by linarith : (1 : ℝ) ≤ s / 2))).trans (by
      simpa only [Real.rpow_one] using integral_renewalCountNat_succ_div_rpow_le hT hiT hdT hzero
        zero_le_one hC1 t.property (hC1_b t t.property))
  have hZ2 : Integrable (fun ω ↦ (Z 0 ω) ^ 2) P :=
    (integrable_norm_rpow_of_le (hZ 0).aestronglyMeasurable zero_le_two (by linarith) hs
      (by simpa only [Real.norm_eq_abs] using hZs)).congr
      (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, Real.rpow_ofNat, sq_abs])
  have hsq (ω : Ω) : ((Z 0 ω) ^ 2) ^ (s / 2) = |Z 0 ω| ^ s := by
    rw [← sq_abs, ← Real.rpow_natCast |Z 0 ω| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  have hjensen : (∫ ω, (Z 0 ω) ^ 2 ∂P) ^ (s / 2) ≤ ∫ ω, |Z 0 ω| ^ s ∂P :=
    (ConvexOn.map_integral_le (convexOn_rpow (by linarith : 1 ≤ s / 2))
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)) isClosed_Ici
      (ae_of_all _ fun ω ↦ mem_Ici.mpr (sq_nonneg (Z 0 ω))) hZ2
      (hZs.congr (ae_of_all _ fun ω ↦ (hsq ω).symm))).trans_eq (integral_congr_ae (ae_of_all _ hsq))
  set IZs : ℝ := ∫ ω, |Z 0 ω| ^ s ∂P; have hZs_nn : 0 ≤ IZs := integral_nonneg fun _ ↦ by positivity
  calc (∫ ω, |∑ k ∈ Finset.range (renewalCountNat T t ω + 1), Z k ω| ^ s ∂P) / (t : ℝ) ^ (s / 2)
      ≤ Bs * (((∫ ω, ((renewalCountNat T t ω + 1 : ℕ) : ℝ) ^ (s / 2) ∂P) / (t : ℝ) ^ (s / 2)) *
            (∫ ω, (Z 0 ω) ^ 2 ∂P) ^ (s / 2) +
          ((∫ ω, ((renewalCountNat T t ω + 1 : ℕ) : ℝ) ∂P) / (t : ℝ) ^ (s / 2)) * IZs) :=
        (div_le_div_of_nonneg_right hS_le (by positivity)).trans_eq (by ring)
    _ ≤ Bs * (Cs * IZs + C1 * IZs) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul hN_half hjensen (by positivity) hCs)
          (mul_le_mul_of_nonneg_right hN_one hZs_nn)) hBs.le
    _ ≤ Bs * (Cs + C1 + 1) * IZs := by nlinarith

/-- **Uniform integrability of `|S_{N(t)+1} / √t| ^ r` for centered i.i.d. increments** (Gut,
*Stopped Random Walks*, Thm. 4.2.3(ii)): for `2 ≤ r`, `∫ X 0 ∂P = 0`, and `|X 0|^r ∈ L¹(P)`,
the family `fun (t : Ici (1 : ℝ≥0)) ω ↦ |(∑ k < N(t)+1, X k ω) / √t| ^ r` is
`UniformIntegrable ... 1 P`. -/
theorem uniformIntegrable_abs_sum_range_renewalCountNat_succ_div_sqrt_rpow
    {T : ℕ → Ω → ℝ≥0} {X : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, X n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, X n ω)) (fun ω ↦ (T 0 ω, X 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) {r : ℝ} (hr : 2 ≤ r)
    (hX0_mean : ∫ ω, X 0 ω ∂P = 0) (hXr_int : Integrable (fun ω ↦ |X 0 ω| ^ r) P) :
    UniformIntegrable
      (fun (t : Ici (1 : ℝ≥0)) ω ↦
        |(∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω) / √(t : ℝ)| ^ r) 1 P := by
  have := hindep.isProbabilityMeasure
  have hiT : iIndepFun T P := hindep.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  have hdT (n : ℕ) : IdentDistrib (T n) (T 0) P P := (hid n).comp measurable_fst
  obtain ⟨A, hA_pos, hA⟩ := exists_scaled_rosenthal hT hiT hdT hzero hr
  obtain ⟨A2, hA2_pos, hA2⟩ := exists_scaled_rosenthal hT hiT hdT hzero (s := 2 * r) (by linarith)
  let S (Z : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), Z k ω) / √(t : ℝ)
  let f : Ici (1 : ℝ≥0) → Ω → ℝ := fun t ω ↦ |S X t ω| ^ r
  have hf_m (t : Ici (1 : ℝ≥0)) : AEStronglyMeasurable (f t) P := ((continuous_abs.measurable.comp
    ((measurable_sum_range_renewalCountNat_succ hT hX t).div_const _)).pow_const
    r).aestronglyMeasurable
  have hX0_L1 := integrable_of_abs_rpow (by linarith : 1 ≤ r) (hX 0) hXr_int
  have htail := tendsto_integral_tail_rpow_zero (by linarith : 0 < r) (hX 0) hXr_int
  have hunif : UnifIntegrable f 1 P := by
    rw [unifIntegrable_iff]; intro ε hε
    obtain ⟨η, hη_pos, hη_le⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    have hη_r : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hη_pos)
    set M₀ : ℝ := (2 : ℝ) ^ (r - 1) * A * (2 : ℝ) ^ r; have hM₀ : 0 < M₀ := by positivity
    obtain ⟨K, hK⟩ := (htail.eventually (gt_mem_nhds (div_pos hη_r hM₀))).exists
    let uφ : ℝ → ℝ := fun x ↦ if |x| ≤ (K : ℝ) then x else 0
    let vφ : ℝ → ℝ := fun x ↦ if (K : ℝ) < |x| then x else 0
    have huφ : Measurable uφ := Measurable.ite
      (measurableSet_le continuous_abs.measurable measurable_const) measurable_id measurable_const
    have hvφ : Measurable vφ := Measurable.ite
      (measurableSet_lt measurable_const continuous_abs.measurable) measurable_id measurable_const
    let mK : ℝ := ∫ ω, uφ (X 0 ω) ∂P
    let U (k : ℕ) (ω : Ω) : ℝ := uφ (X k ω) - mK; let V (k : ℕ) (ω : Ω) : ℝ := vφ (X k ω) + mK
    have hUV (k : ℕ) (ω : Ω) : U k ω + V k ω = X k ω := by
      dsimp only [U, V, uφ, vφ]; by_cases h : |X k ω| ≤ (K : ℝ) <;> simp [h, not_le.mp]
    have hUm (k : ℕ) : Measurable (U k) := (huφ.comp (hX k)).sub measurable_const
    have hVm (k : ℕ) : Measurable (V k) := (hvφ.comp (hX k)).add measurable_const
    have hu0 : Integrable (fun ω ↦ uφ (X 0 ω)) P := (integrable_const (K : ℝ)).mono'
      (huφ.comp (hX 0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by dsimp only [uφ]; by_cases h : |X 0 ω| ≤ (K : ℝ) <;> simp [h])
    have hv0 : Integrable (fun ω ↦ vφ (X 0 ω)) P := hX0_L1.mono
      (hvφ.comp (hX 0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by dsimp only [vφ]; by_cases h : (K : ℝ) < |X 0 ω| <;> simp [h])
    have hU0 : ∫ ω, U 0 ω ∂P = 0 := by simp [U, integral_sub hu0 (integrable_const mK), mK]
    have hmK : mK = -∫ ω, vφ (X 0 ω) ∂P := by
      have h0 : (∫ ω, uφ (X 0 ω) ∂P) + ∫ ω, vφ (X 0 ω) ∂P = 0 := by
        rw [← integral_add hu0 hv0]; simpa only [← hX0_mean] using integral_congr_ae
          (ae_of_all _ fun ω ↦ by have := hUV 0 ω; dsimp only [U, V] at this; linarith)
      linarith
    have hV0 : ∫ ω, V 0 ω ∂P = 0 := by
      rw [show (fun ω ↦ V 0 ω) = fun ω ↦ vφ (X 0 ω) + mK from rfl,
        integral_add hv0 (integrable_const mK), integral_const, probReal_univ, one_smul, hmK,
        add_neg_cancel]
    have hU_2r : Integrable (fun ω ↦ |U 0 ω| ^ (2 * r)) P :=
      (integrable_const ((K + |mK|) ^ (2 * r))).mono'
        ((continuous_abs.measurable.comp (hUm 0)).pow_const (2 * r)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          refine Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ le_rfl))
            (by positivity)
          dsimp only [uφ]; by_cases h : |X 0 ω| ≤ (K : ℝ) <;> simp [h])
    obtain ⟨hUi, hUd⟩ := pair_map_indep_id (huφ.sub (measurable_const (a := mK))) hindep hid
    have hU_bdd := hA2 hUm hUi hUd hU0 hU_2r
    let gK (t : Ici (1 : ℝ≥0)) (ω : Ω) : ℝ := (2 : ℝ) ^ (r - 1) * |S U t ω| ^ r
    have hgK_m (t : Ici (1 : ℝ≥0)) : AEStronglyMeasurable (gK t) P :=
      (((continuous_abs.measurable.comp
        ((measurable_sum_range_renewalCountNat_succ hT hUm t).div_const _)).pow_const
        r).const_mul _).aestronglyMeasurable
    let C2 : ℝ≥0 := NNReal.mk (((2 : ℝ) ^ (r - 1)) ^ 2 * (A2 * ∫ ω, |U 0 ω| ^ (2 * r) ∂P))
      (mul_nonneg (sq_nonneg _) (mul_nonneg hA2_pos.le (integral_nonneg fun _ ↦ by positivity)))
    have hgK_ui : UnifIntegrable gK 1 P :=
      TauCeti.unifIntegrable_of_lintegral_ofReal_le (Φ := fun x : ℝ ↦ x ^ 2)
        (tendsto_id.congr fun x ↦ by simp only [id, sq, mul_self_div_self])
        hgK_m (C := C2) ENNReal.coe_ne_top fun t ↦ by
          obtain ⟨hU2_int, hU2_le⟩ := hU_bdd t
          have hsq (ω : Ω) : ‖gK t ω‖ ^ 2 = ((2 : ℝ) ^ (r - 1)) ^ 2 * |S U t ω| ^ (2 * r) := by
            dsimp only [gK]; rw [Real.norm_of_nonneg (by positivity), mul_pow]
            congr 1; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; push_cast; ring
          simp_rw [hsq]
          rw [← ofReal_integral_eq_lintegral_ofReal (hU2_int.const_mul _)
            (ae_of_all _ fun _ ↦ by positivity), integral_const_mul, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hU2_le (sq_nonneg _))
    have htail_r : Integrable (fun ω ↦ |vφ (X 0 ω)| ^ r) P :=
      hXr_int.mono' ((continuous_abs.measurable.comp (hvφ.comp (hX 0))).pow_const
        r).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; dsimp only [vφ]; by_cases h : (K : ℝ) < |X 0 ω|
          · simp [h]
          · simp [h, Real.zero_rpow (by linarith : r ≠ 0), Real.rpow_nonneg (abs_nonneg _)])
    obtain ⟨hV_dom, hV_dom_le⟩ := integral_add_const_rpow_le (by linarith : 1 ≤ r)
      (continuous_abs.measurable.comp (hvφ.comp (hX 0))) (fun _ ↦ abs_nonneg _) htail_r
      (abs_nonneg mK) (by rw [hmK, abs_neg]; exact abs_integral_le_integral_abs)
    have hVr : Integrable (fun ω ↦ |V 0 ω| ^ r) P :=
      hV_dom.mono' ((continuous_abs.measurable.comp (hVm 0)).pow_const r).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) (by positivity))
    have hVr_le : ∫ ω, |V 0 ω| ^ r ∂P ≤ (2 : ℝ) ^ r * ∫ ω, |vφ (X 0 ω)| ^ r ∂P :=
      (integral_mono hVr hV_dom fun ω ↦
        Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) (by positivity)).trans hV_dom_le
    obtain ⟨hVi, hVd⟩ := pair_map_indep_id (hvφ.add (measurable_const (a := mK))) hindep hid
    have hV_bdd := hA hVm hVi hVd hV0 hVr
    let hK_fn (t : Ici (1 : ℝ≥0)) (ω : Ω) : ℝ := (2 : ℝ) ^ (r - 1) * |S V t ω| ^ r
    have hhK_m (t : Ici (1 : ℝ≥0)) : AEStronglyMeasurable (hK_fn t) P :=
      (((continuous_abs.measurable.comp
        ((measurable_sum_range_renewalCountNat_succ hT hVm t).div_const _)).pow_const
        r).const_mul _).aestronglyMeasurable
    obtain ⟨δ, hδ_pos, hδ⟩ := (unifIntegrable_iff.1 hgK_ui) (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨δ, hδ_pos, fun t s hs ↦ ?_⟩
    have hf_le (ω : Ω) : ‖f t ω‖ₑ ≤ ‖gK t ω‖ₑ + ‖hK_fn t ω‖ₑ := by
      have hsplit : S X t ω = S U t ω + S V t ω := by
        dsimp only [S]; rw [← add_div, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ (hUV k ω).symm
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (show 0 ≤ f t ω by positivity), abs_of_nonneg (show 0 ≤ gK t ω by positivity),
        abs_of_nonneg (show 0 ≤ hK_fn t ω by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [f, gK, hK_fn]; rw [hsplit, ← mul_add]
      exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) (by positivity)).trans
        (add_rpow_le_mul_add (by linarith) (abs_nonneg _) (abs_nonneg _))
    have hhK_small : eLpNorm (hK_fn t) 1 P ≤ ε / 2 := by
      obtain ⟨hVt_int, hVt_le⟩ := hV_bdd t
      rw [eLpNorm_one_of_nonneg (hVt_int.const_mul _) (fun _ ↦ by positivity), integral_const_mul]
      exact (ENNReal.ofReal_le_ofReal
        (((mul_le_mul_of_nonneg_left (hVt_le.trans (mul_le_mul_of_nonneg_left hVr_le hA_pos.le))
          (by positivity)).trans_eq (by dsimp only [M₀]; ring)).trans
          ((mul_le_mul_of_nonneg_left hK.le hM₀.le).trans_eq (mul_div_cancel₀ _ hM₀.ne')))).trans
        (ENNReal.ofReal_coe_nnreal.trans_le hη_le.le)
    calc eLpNorm (f t) 1 (P.restrict s)
        ≤ eLpNorm (gK t) 1 (P.restrict s) + eLpNorm (hK_fn t) 1 (P.restrict s) := by
          simp_rw [eLpNorm_one_eq_lintegral_eNorm (hf_m t).restrict,
            eLpNorm_one_eq_lintegral_eNorm (hgK_m t).restrict,
            eLpNorm_one_eq_lintegral_eNorm (hhK_m t).restrict,
            ← lintegral_add_left' (hgK_m t).restrict.eNorm _]; exact lintegral_mono hf_le
      _ ≤ ε / 2 + ε / 2 :=
          add_le_add (hδ t s hs) ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hhK_small)
      _ = ε := ENNReal.add_halves ε
  let C_top : ℝ≥0 := NNReal.mk (A * ∫ ω, |X 0 ω| ^ r ∂P)
    (mul_nonneg hA_pos.le (integral_nonneg fun _ ↦ by positivity))
  refine ⟨hunif, lt_of_le_of_lt (iSup_le fun t ↦ ?_) (ENNReal.coe_lt_top (r := C_top))⟩
  obtain ⟨hXt_int, hXt_le⟩ := hA hX hindep hid hX0_mean hXr_int t
  rw [eLpNorm_one_of_nonneg hXt_int (fun _ ↦ by positivity), ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hXt_le

end StoppedWalkRosenthal

/-! ### Witness for Wald's Equation and Stopped-Walk Uniform Integrability -/

/-- Concrete nontrivial witness on the infinite product space `ℕ → ℝ≥0 × ℝ` with deterministic unit
interarrivals and i.i.d. Rademacher `±1` steps: Wald's equation evaluates explicitly and the
stopped walk is uniformly integrable at exponent `r = 2`. -/
theorem exists_wald_and_stoppedWalk_uniformIntegrable_witness :
    ∃ (P : Measure (ℕ → ℝ≥0 × ℝ)), IsProbabilityMeasure P ∧
      let T : ℕ → (ℕ → ℝ≥0 × ℝ) → ℝ≥0 := fun n ω ↦ (ω n).1
      let X : ℕ → (ℕ → ℝ≥0 × ℝ) → ℝ := fun n ω ↦ (ω n).2
      (∀ t : ℝ≥0, ∫ ω, (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), (X k ω + 2)) ∂P =
        ((∫ ω, (renewalCountNat T t ω : ℝ) ∂P) + 1) * 2) ∧
      UniformIntegrable
        (fun (t : Ici (1 : ℝ≥0)) ω ↦
          |(∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω) / √(t : ℝ)| ^ (2 : ℝ)) 1 P := by
  let μT : Measure ℝ≥0 := Measure.dirac 1
  let μX : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by constructor <;> norm_num⟩
  let Q : Measure (ℝ≥0 × ℝ) := μT.prod μX
  let P : Measure (ℕ → ℝ≥0 × ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
  let T : ℕ → (ℕ → ℝ≥0 × ℝ) → ℝ≥0 := fun n ω ↦ (ω n).1
  let X : ℕ → (ℕ → ℝ≥0 × ℝ) → ℝ := fun n ω ↦ (ω n).2
  have hT (n : ℕ) : Measurable (T n) := measurable_fst.comp (measurable_pi_apply n)
  have hX (n : ℕ) : Measurable (X n) := measurable_snd.comp (measurable_pi_apply n)
  have hindep : iIndepFun (fun n ω ↦ (T n ω, X n ω)) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hid (n : ℕ) : IdentDistrib (fun ω ↦ (T n ω, X n ω)) (fun ω ↦ (T 0 ω, X 0 ω)) P P :=
    Q.identDistrib_eval_infinitePi n 0
  have hzero : P {ω | T 0 ω = 0} < 1 := by
    have hmp : MeasurePreserving (T 0) P μT := MeasureTheory.measurePreserving_fst.comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0)
    change P (T 0 ⁻¹' {(0 : ℝ≥0)}) < 1
    rw [hmp.measure_preimage (measurableSet_singleton (0 : ℝ≥0)).nullMeasurableSet]; simp [μT]
  have hX0_mp : MeasurePreserving (X 0) P μX :=
    MeasureTheory.measurePreserving_snd.comp (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0)
  have hX0_int : Integrable (X 0) P :=
    hX0_mp.integrable_comp_of_integrable (g := id) (integrable_bernoulliMeasure _ _ _ _)
  have hX0_mean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [show ∫ ω, X 0 ω ∂P = ∫ x : ℝ, x ∂μX by
      rw [← hX0_mp.map_eq]
      exact (integral_map (hX 0).aemeasurable measurable_id.aestronglyMeasurable).symm,
      integral_bernoulliMeasure]; norm_num
  have hX2_int : Integrable (fun ω ↦ |X 0 ω| ^ (2 : ℝ)) P :=
    hX0_mp.integrable_comp_of_integrable (g := fun x : ℝ ↦ |x| ^ (2 : ℝ))
      (integrable_bernoulliMeasure _ _ _ _)
  refine ⟨P, inferInstance, fun t ↦ ?_,
    uniformIntegrable_abs_sum_range_renewalCountNat_succ_div_sqrt_rpow
      hT hX hindep hid hzero le_rfl hX0_mean hX2_int⟩
  obtain ⟨h2i, h2d⟩ := pair_map_indep_id (measurable_id.add (measurable_const (a := (2 : ℝ))))
    hindep hid
  have hw := integral_sum_range_renewalCountNat_succ hT (fun n ↦ (hX n).add measurable_const)
    h2i h2d hzero (hX0_int.add (integrable_const 2)) t
  rwa [integral_add' hX0_int (integrable_const 2), hX0_mean, integral_const, probReal_univ,
    one_smul, zero_add] at hw

end TauCeti.Probability

/-! ### Moment Convergence Under Exact-Order Uniform Integrability -/

namespace ProbabilityTheory

private lemma integrable_nnreal_of_lintegral_map_lt_top {Ω₁ : Type*} [MeasurableSpace Ω₁]
    {P₁ : Measure Ω₁} {Y : Ω₁ → ℝ} {g : ℝ → ℝ≥0} (hg : Continuous g) (hY : AEMeasurable Y P₁)
    (hlt : ∫⁻ x, (g x : ℝ≥0∞) ∂(P₁.map Y) < ∞) : Integrable (fun ω ↦ (g (Y ω) : ℝ)) P₁ :=
  ⟨(hg.measurable.coe_nnreal_real.comp_aemeasurable hY).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)]
    simp_rw [ENNReal.ofReal_coe_nnreal]
    rwa [← lintegral_map' hg.measurable.coe_nnreal_ennreal.aemeasurable hY]⟩

private lemma toReal_lintegral_map_nnreal {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    {Y : Ω₁ → ℝ} {g : ℝ → ℝ≥0} (hg : Continuous g) (hY : AEMeasurable Y P₁)
    (hint : Integrable (fun ω ↦ (g (Y ω) : ℝ)) P₁) :
    (∫⁻ x, (g x : ℝ≥0∞) ∂(P₁.map Y)).toReal = ∫ ω, (g (Y ω) : ℝ) ∂P₁ := by
  rw [lintegral_map' hg.measurable.coe_nnreal_ennreal.aemeasurable hY,
    show ∫⁻ ω, (g (Y ω) : ℝ≥0∞) ∂P₁ = ENNReal.ofReal (∫ ω, (g (Y ω) : ℝ) ∂P₁) by
      simp_rw [← ENNReal.ofReal_coe_nnreal]
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)).symm,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ NNReal.coe_nonneg _)]

private lemma tendsto_integral_nonneg_of_uniformIntegrable_rpow
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} {Z : Ω' → ℝ} {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r)
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hUI : UniformIntegrable (fun (t : Ici (1 : ℝ≥0)) ω ↦ |X t ω| ^ r) 1 P)
    {g : ℝ → ℝ≥0} (hg_cont : Continuous g) (hg_le : ∀ x : ℝ, (g x : ℝ) ≤ |x| ^ p) :
    Integrable (fun ω ↦ (g (Z ω) : ℝ)) P' ∧
      (∀ᶠ t : ℝ≥0 in atTop, Integrable (fun ω ↦ (g (X t ω) : ℝ)) P) ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, (g (X t ω) : ℝ) ∂P) atTop (𝓝 (∫ ω, (g (Z ω) : ℝ) ∂P')) := by
  have hr : 0 < r := hp.trans_le hpr
  let μs : ℝ≥0 → ProbabilityMeasure ℝ := fun t ↦ ⟨P.map (X t), inferInstance⟩
  let μ : ProbabilityMeasure ℝ := ⟨P'.map Z, inferInstance⟩
  have h_fin :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).1 hXZ.tendsto
  let M : ℝ≥0∞ := ⨆ t' : Ici (1 : ℝ≥0), eLpNorm (fun ω ↦ |X t' ω| ^ r) 1 P
  have hM_ne : M ≠ ∞ := hUI.iSup_eLpNorm_lt.ne
  have h_tail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0,
      ∀ᶠ t : ℝ≥0 in atTop, ∫⁻ x in {x | R ≤ g x}, (g x : ℝ≥0∞) ∂(μs t : Measure ℝ) ≤ ε := by
    intro ε hε; obtain ⟨C, hC⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top hε
    let R₀ : ℝ := max 2 ((C : ℝ) ^ (p / r)); have hR₀ : 2 ≤ R₀ := le_max_left _ _
    let R : ℝ≥0 := ⟨R₀, by linarith⟩
    refine ⟨R, (eventually_ge_atTop (1 : ℝ≥0)).mono fun t ht ↦ ?_⟩
    let t' : Ici (1 : ℝ≥0) := ⟨t, ht⟩
    have hmg : MeasurableSet {x : ℝ | R ≤ g x} :=
      measurableSet_le measurable_const hg_cont.measurable
    have hpt (x : ℝ) (hx : R ≤ g x) :
        (g x : ℝ≥0∞) ≤ ENNReal.ofReal (|x| ^ r) ∧ (C : ℝ≥0) ≤ ‖|x| ^ r‖₊ := by
      have hgx : R₀ ≤ (g x : ℝ) := hx; have hgle := hg_le x
      have hx1 : 1 ≤ |x| := by
        by_contra h; linarith [Real.rpow_le_one (abs_nonneg x) (not_le.mp h).le hp.le]
      have hCr : (C : ℝ) ≤ |x| ^ r :=
        ((by rw [← Real.rpow_mul (NNReal.coe_nonneg C),
          show p / r * (r / p) = 1 by field_simp [hp.ne', hr.ne'], Real.rpow_one] :
          (C : ℝ) = ((C : ℝ) ^ (p / r)) ^ (r / p)).trans_le
          (Real.rpow_le_rpow (by positivity) ((le_max_right 2 _).trans (hgx.trans hgle))
            (by positivity))).trans_eq
          (by rw [← Real.rpow_mul (abs_nonneg x), mul_div_cancel₀ r hp.ne'])
      refine ⟨ENNReal.ofReal_coe_nnreal.symm.trans_le
        (ENNReal.ofReal_le_ofReal (hgle.trans (Real.rpow_le_rpow_of_exponent_le hx1 hpr))), ?_⟩
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (by positivity)]; exact hCr
    calc ∫⁻ x in {x | R ≤ g x}, (g x : ℝ≥0∞) ∂(μs t : Measure ℝ)
        = ∫⁻ ω, {x | R ≤ g x}.indicator (fun x ↦ (g x : ℝ≥0∞)) (X t ω) ∂P := by
          rw [← lintegral_indicator hmg]
          exact lintegral_map' ((hg_cont.measurable.coe_nnreal_ennreal).indicator hmg).aemeasurable
            (hXZ.forall_aemeasurable t)
      _ ≤ ∫⁻ ω, ‖{ω' | C ≤ ‖|X t' ω'| ^ r‖₊}.indicator (fun ω' ↦ |X t' ω'| ^ r) ω‖ₑ ∂P :=
          lintegral_mono fun ω ↦ by
            by_cases hmem : R ≤ g (X t ω)
            · obtain ⟨h1, h2⟩ := hpt (X t ω) hmem
              rw [indicator_of_mem hmem, indicator_of_mem (show C ≤ ‖|X t' ω| ^ r‖₊ from h2),
                Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]; exact h1
            · rw [indicator_of_notMem hmem]; exact zero_le
      _ ≤ ε := (eLpNorm_one_eq_lintegral_eNorm ((hUI.aestronglyMeasurable t').indicator₀
          (nullMeasurableSet_le aemeasurable_const
            (hUI.aestronglyMeasurable t').nnNorm.aemeasurable))).symm.trans_le (hC t')
  have h_lint := TauCeti.tendsto_lintegral_of_forall_exists_setLIntegral_le hg_cont h_fin h_tail
  have h_bdd_ev : ∀ᶠ t : ℝ≥0 in atTop,
      ∫⁻ x, (g x : ℝ≥0∞) ∂(μs t : Measure ℝ) ≤ 1 + M := by
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    let t' : Ici (1 : ℝ≥0) := ⟨t, ht⟩
    calc ∫⁻ x, (g x : ℝ≥0∞) ∂(P.map (X t))
        = ∫⁻ ω, (g (X t ω) : ℝ≥0∞) ∂P :=
          lintegral_map' hg_cont.measurable.coe_nnreal_ennreal.aemeasurable
            (hXZ.forall_aemeasurable t)
      _ ≤ ∫⁻ ω, (1 + ‖|X t' ω| ^ r‖ₑ) ∂P := lintegral_mono fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          have hgx := hg_le (X t ω)
          rcases le_total |X t ω| 1 with h1 | h1
          · linarith [Real.rpow_le_one (abs_nonneg _) h1 hp.le,
              Real.rpow_nonneg (abs_nonneg (X t ω)) r]
          · linarith [Real.rpow_le_rpow_of_exponent_le h1 hpr]
      _ ≤ 1 + M := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            ← eLpNorm_one_eq_lintegral_eNorm (hUI.aestronglyMeasurable t')]
          gcongr
          exact le_iSup (fun i : Ici (1 : ℝ≥0) ↦ eLpNorm (fun ω ↦ |X i ω| ^ r) 1 P) t'
  have h_lim_ne_top : ∫⁻ x, (g x : ℝ≥0∞) ∂(P'.map Z) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hM_ne⟩)
      (le_of_tendsto h_lint h_bdd_ev)
  have hZ_int := integrable_nnreal_of_lintegral_map_lt_top hg_cont hXZ.aemeasurable_limit
    (lt_top_iff_ne_top.mpr h_lim_ne_top)
  have hX_int : ∀ᶠ t : ℝ≥0 in atTop, Integrable (fun ω ↦ (g (X t ω) : ℝ)) P :=
    h_bdd_ev.mono fun t ht ↦ integrable_nnreal_of_lintegral_map_lt_top hg_cont
      (hXZ.forall_aemeasurable t) (ht.trans_lt (by finiteness))
  refine ⟨hZ_int, hX_int, ?_⟩
  rw [← toReal_lintegral_map_nnreal hg_cont hXZ.aemeasurable_limit hZ_int]
  exact ((ENNReal.continuousAt_toReal h_lim_ne_top).tendsto.comp h_lint).congr'
    (hX_int.mono fun t ht_int ↦
      toReal_lintegral_map_nnreal hg_cont (hXZ.forall_aemeasurable t) ht_int)

/-- **Moment convergence under exact-order uniform integrability (absolute $p$-th moments)**
(Gut, *Probability: A Graduate Course*, Thm. 5.5.9): if `X t → Z` in distribution as `t → ∞` and
`(|X t| ^ r)_{t ≥ 1}` is `UniformIntegrable ... 1 P` for `r > 0`, then for every `0 ≤ p ≤ r`
(including `p = r`), `|Z| ^ p ∈ L¹(P')` and `∫ |X t| ^ p ∂P → ∫ |Z| ^ p ∂P'`. -/
theorem tendsto_integral_abs_rpow_of_tendstoInDistribution_of_uniformIntegrable
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} {Z : Ω' → ℝ} {p r : ℝ} (hp : 0 ≤ p) (hpr : p ≤ r) (_hr : 0 < r)
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hUI : UniformIntegrable (fun (t : Ici (1 : ℝ≥0)) ω ↦ |X t ω| ^ r) 1 P) :
    Integrable (fun ω ↦ |Z ω| ^ p) P' ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, |X t ω| ^ p ∂P) atTop (𝓝 (∫ ω, |Z ω| ^ p ∂P')) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [Real.rpow_zero]; exact ⟨integrable_const 1, by simp⟩
  · let g : ℝ → ℝ≥0 := fun x ↦ ⟨|x| ^ p, Real.rpow_nonneg (abs_nonneg x) p⟩
    have hgc : Continuous g :=
      Continuous.nonnegMk (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le) _
    have h := tendsto_integral_nonneg_of_uniformIntegrable_rpow hp_pos hpr hXZ hUI hgc
      fun _ ↦ le_rfl
    exact ⟨h.1, h.2.2⟩

/-- **Moment convergence under exact-order uniform integrability (integer $k$-th moments)**
(Gut, *Probability: A Graduate Course*, Thm. 5.5.9): if `X t → Z` in distribution as `t → ∞` and
`(|X t| ^ r)_{t ≥ 1}` is `UniformIntegrable ... 1 P` for `r > 0`, then for every `k : ℕ` with
`(k : ℝ) ≤ r` (including `(k : ℝ) = r`), `Z ^ k ∈ L¹(P')` and `∫ X t ^ k ∂P → ∫ Z ^ k ∂P'`. -/
theorem tendsto_integral_pow_of_tendstoInDistribution_of_uniformIntegrable
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} {Z : Ω' → ℝ} {k : ℕ} {r : ℝ} (hkr : (k : ℝ) ≤ r) (_hr : 0 < r)
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hUI : UniformIntegrable (fun (t : Ici (1 : ℝ≥0)) ω ↦ |X t ω| ^ r) 1 P) :
    Integrable (fun ω ↦ Z ω ^ k) P' ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ k ∂P) atTop (𝓝 (∫ ω, Z ω ^ k ∂P')) := by
  by_cases hk : k = 0
  · subst hk; simp only [pow_zero]; exact ⟨integrable_const 1, by simp⟩
  · have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let gP : ℝ → ℝ≥0 := fun x ↦ ⟨max (x ^ k) 0, le_max_right _ _⟩
    let gN : ℝ → ℝ≥0 := fun x ↦ ⟨max (-(x ^ k)) 0, le_max_right _ _⟩
    have hgP : Continuous gP := Continuous.nonnegMk ((continuous_pow k).max continuous_const) _
    have hgN : Continuous gN :=
      Continuous.nonnegMk ((continuous_pow k).neg.max continuous_const) _
    obtain ⟨hZP, hXP, hlP⟩ := tendsto_integral_nonneg_of_uniformIntegrable_rpow hp hkr hXZ hUI hgP
      fun x ↦ by
        dsimp only [gP]; rw [Real.rpow_natCast, ← abs_pow]
        exact max_le (le_abs_self _) (abs_nonneg _)
    obtain ⟨hZN, hXN, hlN⟩ := tendsto_integral_nonneg_of_uniformIntegrable_rpow hp hkr hXZ hUI hgN
      fun x ↦ by
        dsimp only [gN]; rw [Real.rpow_natCast, ← abs_pow]
        exact max_le (neg_le_abs _) (abs_nonneg _)
    have hsp (y : ℝ) : (gP y : ℝ) - (gN y : ℝ) = y ^ k := by
      change max (y ^ k) 0 - max (-y ^ k) 0 = y ^ k
      rcases le_total 0 (y ^ k) with hy | hy
      · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]
      · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), zero_sub, neg_neg]
    refine ⟨(hZP.sub hZN).congr (ae_of_all _ fun ω ↦ hsp (Z ω)), ?_⟩
    rw [show ∫ ω, Z ω ^ k ∂P' = ∫ ω, (gP (Z ω) : ℝ) ∂P' - ∫ ω, (gN (Z ω) : ℝ) ∂P' by
      rw [← integral_sub hZP hZN]; exact integral_congr_ae (ae_of_all _ fun ω ↦ (hsp (Z ω)).symm)]
    refine (hlP.sub hlN).congr' (hXP.mp (hXN.mono fun t hN hP ↦ ?_))
    rw [← integral_sub hP hN]; exact integral_congr_ae (ae_of_all _ fun ω ↦ hsp (X t ω))

end ProbabilityTheory
