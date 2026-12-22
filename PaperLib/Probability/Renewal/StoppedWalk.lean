module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import TauCeti.Probability.Renewal.Count

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.ElementaryTheorem
import TauCeti.Probability.Renewal.Measure
import TauCeti.Probability.Renewal.Moments
import TauCeti.Probability.Renewal.StrongLaw

/-!
# Stopped Random Walks: Wald's Equation, Renewal-Count Moments, and Strong Laws

Reusable foundation for stopped random walks at renewal stopping times $\tau(t) = N(t) + 1$
($N(t) = \mathrm{renewalCountNat}\, T\, t$) for i.i.d. $(T_n, X_n)_{n \ge 0}$: i.i.d. Borel–Cantelli
linear-growth equivalence (Gut, *Probability*, Prop. 6.1.1), Wald's first equation (Gut, *SRW*,
Thm. 1.5.3(i)), renewal-count moment bounds and stopped-increment uniform integrability ((2.5.6),
Thm. 1.8.1), strong laws for stopped sums and straddling increments (Thm. 4.2.1, 1.2.3(i)), and
a heavy-tailed Borel–Cantelli sharpness witness.

## Main declarations

* `MeasureTheory.UniformIntegrable.of_le_add_nonneg`
* `ProbabilityTheory.ae_tendsto_div_nat_zero_iff_integrable`,
  `ProbabilityTheory.ae_tendsto_succ_div_nat_zero_iff_integrable`
* `TauCeti.Probability.integrable_sum_range_renewalCountNat_succ`,
  `TauCeti.Probability.integral_sum_range_renewalCountNat_succ`
* `TauCeti.Probability.exists_lintegral_renewalCountNat_succ_div_rpow_le`,
  `TauCeti.Probability.tendsto_integral_abs_eval_renewalCountNat_div`,
  `TauCeti.Probability.uniformIntegrable_abs_eval_renewalCountNat_div`,
  `TauCeti.Probability.uniformIntegrable_rpow_eval_renewalCountNat_div_sqrt`
* `TauCeti.Probability.ae_tendsto_sum_range_renewalCountNat_succ_div`,
  `TauCeti.Probability.ae_tendsto_eval_renewalCountNat_div`,
  `TauCeti.Probability.ae_tendsto_sum_range_renewalCountNat_div`
* `ProbabilityTheory.exists_not_ae_tendsto_div_nat_zero_nonintegrable_witness`

## References

* Svante Janson, *On a central limit theorem in renewal theory*, arXiv:2305.13229 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-- If a family of a.e. strongly measurable real functions satisfies `0 ≤ f i ≤ g i + h i`
pointwise a.e., where `g` and `h` are both `UniformIntegrable ... 1 μ`, then `f` is
`UniformIntegrable ... 1 μ`. -/
theorem UniformIntegrable.of_le_add_nonneg {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : ι → α → ℝ} (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : UniformIntegrable g 1 μ) (hh : UniformIntegrable h 1 μ)
    (hf_nonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ f i ω) (h_le : ∀ i, ∀ᵐ ω ∂μ, f i ω ≤ g i ω + h i ω) :
    UniformIntegrable f 1 μ := by
  have hdom (i : ι) : ∀ᵐ ω ∂μ, ‖f i ω‖ₑ ≤ ‖|g i ω| + |h i ω|‖ₑ := by
    filter_upwards [hf_nonneg i, h_le i] with ω h0 hle
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg h0,
      abs_of_nonneg (add_nonneg (abs_nonneg (g i ω)) (abs_nonneg (h i ω)))]
    exact ENNReal.ofReal_le_ofReal (hle.trans (add_le_add (le_abs_self _) (le_abs_self _)))
  have habs : ∀ {u : ι → α → ℝ}, UniformIntegrable u 1 μ → UnifIntegrable (fun i ω ↦ |u i ω|) 1 μ :=
    fun hu ↦ hu.unifIntegrable.ae_mono (fun i ↦ (hu.aestronglyMeasurable i).norm) fun _ ↦
      ae_of_all _ fun _ ↦ by simp [Real.eNorm_eq_ofReal_abs]
  refine ⟨((habs hg).add (habs hh)).ae_mono hf_meas hdom,
    (iSup_le fun i ↦ ?_).trans_lt (ENNReal.add_lt_top.2 ⟨hg.iSup_eLpNorm_lt, hh.iSup_eLpNorm_lt⟩)⟩
  have hge : eLpNorm (fun ω ↦ |g i ω|) 1 μ = eLpNorm (g i) 1 μ := eLpNorm_congr_norm_ae
    ((hg.aestronglyMeasurable i).norm) (hg.aestronglyMeasurable i) (ae_of_all _ fun _ ↦ by simp)
  have hhe : eLpNorm (fun ω ↦ |h i ω|) 1 μ = eLpNorm (h i) 1 μ := eLpNorm_congr_norm_ae
    ((hh.aestronglyMeasurable i).norm) (hh.aestronglyMeasurable i) (ae_of_all _ fun _ ↦ by simp)
  have hadd : eLpNorm (fun ω ↦ |g i ω| + |h i ω|) 1 μ ≤
      eLpNorm (fun ω ↦ |g i ω|) 1 μ + eLpNorm (fun ω ↦ |h i ω|) 1 μ :=
    eLpNorm_add_le (f := fun ω ↦ |g i ω|) (g := fun ω ↦ |h i ω|) le_rfl
  rw [hge, hhe] at hadd
  exact (eLpNorm_mono_eNorm_ae (hf_meas i) (hdom i)).trans
    (hadd.trans (add_le_add (le_iSup (fun j ↦ eLpNorm (g j) 1 μ) i)
      (le_iSup (fun j ↦ eLpNorm (h j) 1 μ) i)))

end MeasureTheory

/-! ### I.I.D. Borel–Cantelli Linear-Growth Equivalence -/

namespace ProbabilityTheory

private lemma ofReal_le_tsum_indicator_le (y : ℝ) (hy : 0 ≤ y) :
    ENNReal.ofReal y ≤ (∑' n : ℕ, if (n : ℝ) ≤ y then (1 : ℝ≥0∞) else 0) ∧
      (∑' n : ℕ, if (n : ℝ) ≤ y then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (y + 1) := by
  have hfin : (∑' n : ℕ, if (n : ℝ) ≤ y then (1 : ℝ≥0∞) else 0) = ((⌊y⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := Finset.range (⌊y⌋₊ + 1))]
    · rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun n hn ↦ by
        simp [(show (n : ℝ) ≤ ⌊y⌋₊ by
          exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hn)).trans (Nat.floor_le hy)]]; simp
    · intro n hn; have hgt : y < (n : ℝ) := (Nat.lt_floor_add_one y).trans_le
        (by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hn)); simp [hgt.not_ge]
  rw [hfin, ← ENNReal.ofReal_natCast]
  exact ⟨ENNReal.ofReal_le_ofReal (by push_cast; exact (Nat.lt_floor_add_one y).le),
    ENNReal.ofReal_le_ofReal (by push_cast; linarith [Nat.floor_le hy])⟩

private lemma tsum_measure_le_eq_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} (hg : Measurable g) : (∑' n : ℕ, P {ω | (n : ℝ) ≤ g ω}) =
      ∫⁻ ω, (∑' n : ℕ, if (n : ℝ) ≤ g ω then (1 : ℝ≥0∞) else 0) ∂P := by
  have hm (n : ℕ) : MeasurableSet {ω | (n : ℝ) ≤ g ω} := measurableSet_le measurable_const hg
  simp_rw [show ∀ n ω, (if (n : ℝ) ≤ g ω then (1 : ℝ≥0∞) else 0) =
    {ω | (n : ℝ) ≤ g ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω from
    fun n ω ↦ by by_cases h : (n : ℝ) ≤ g ω <;> simp [h]]
  rw [lintegral_tsum fun n ↦ (measurable_const.indicator (hm n)).aemeasurable]
  exact tsum_congr fun n ↦ by rw [lintegral_indicator_const (hm n), one_mul]

/-- **I.I.D. Borel–Cantelli linear-growth equivalence** (Gut, *Probability: A Graduate Course*,
Prop. 6.1.1): for an i.i.d. real sequence `X`, `X n / n → 0` almost surely if and only if
`X 0` is integrable. -/
theorem ae_tendsto_div_nat_zero_iff_integrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X n ω / (n : ℝ)) atTop (𝓝 0)) ↔ Integrable (X 0) P := by
  let X' : ℕ → Ω → ℝ := fun n ↦ (hid n).aemeasurable_fst.mk (X n)
  have hX'_ae (n : ℕ) : X n =ᵐ[P] X' n := (hid n).aemeasurable_fst.ae_eq_mk
  have hX'm (n : ℕ) : Measurable (X' n) := (hid n).aemeasurable_fst.measurable_mk
  have hi' : iIndepFun X' P := hindep.congr hX'_ae
  have hd' (n : ℕ) : IdentDistrib (X' n) (X' 0) P P :=
    ((hid n).aemeasurable_fst.identDistrib_mk.symm.trans (hid n)).trans
      (hid 0).aemeasurable_fst.identDistrib_mk
  have hcongr : (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X n ω / (n : ℝ)) atTop (𝓝 0)) ↔
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X' n ω / (n : ℝ)) atTop (𝓝 0)) := by
    have hall := ae_all_iff.2 hX'_ae; constructor <;> intro h <;>
      filter_upwards [h, hall] with ω hω heq <;> exact hω.congr fun n ↦ by rw [heq n]
  rw [hcongr, integrable_congr (hX'_ae 0)]; constructor
  · intro hlim
    have hsm (n : ℕ) : MeasurableSet {ω | (n : ℝ) ≤ |X' n ω|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hX'm n))
    have his : iIndepSet (fun n : ℕ ↦ {ω | (n : ℝ) ≤ |X' n ω|}) P :=
      (iIndepSet_iff_meas_biInter hsm).2 fun _ ↦ hi'.meas_biInter fun n _ ↦
        ⟨{x : ℝ | (n : ℝ) ≤ |x|}, measurableSet_le measurable_const continuous_abs.measurable, rfl⟩
    have hnull : P (limsup (fun n : ℕ ↦ {ω | (n : ℝ) ≤ |X' n ω|}) atTop) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hlim); intro htend
      obtain ⟨n, hn_mem, hn_lt, hn1⟩ := ((mem_limsup_iff_frequently_mem.1 hω).and_eventually
        ((htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).and
          (eventually_ge_atTop (1 : ℕ)))).exists
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
        div_lt_one (Nat.cast_pos.mpr hn1)] at hn_lt; exact hn_lt.not_ge hn_mem
    have hsum : (∑' n : ℕ, P {ω | (n : ℝ) ≤ |X' 0 ω|}) ≠ ∞ := fun htop ↦ by
      have hs (n : ℕ) : P {ω | (n : ℝ) ≤ |X' n ω|} = P {ω | (n : ℝ) ≤ |X' 0 ω|} :=
        (hd' n).measure_mem_eq (s := {x : ℝ | (n : ℝ) ≤ |x|})
          (measurableSet_le measurable_const continuous_abs.measurable)
      simp_rw [← hs] at htop; exact zero_ne_one (hnull ▸ measure_limsup_eq_one hsm his htop)
    refine ⟨(hX'm 0).aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal_abs]
    exact (lintegral_mono fun ω ↦ (ofReal_le_tsum_indicator_le |X' 0 ω| (abs_nonneg _)).1).trans_lt
      ((tsum_measure_le_eq_lintegral (continuous_abs.measurable.comp (hX'm 0))).symm.trans_lt
        (lt_top_iff_ne_top.mpr hsum))
  · intro hint
    have hbc (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, |X' n ω| < (1 / ((k : ℝ) + 1)) * (n : ℝ) := by
      set ε : ℝ := 1 / ((k : ℝ) + 1); have hε : 0 < ε := by positivity
      have hsum : (∑' n : ℕ, P {ω | ε * (n : ℝ) ≤ |X' n ω|}) ≠ ∞ := by
        have hs (n : ℕ) : P {ω | ε * (n : ℝ) ≤ |X' n ω|} = P {ω | (n : ℝ) ≤ |X' 0 ω| / ε} := by
          have h1 : P {ω | ε * (n : ℝ) ≤ |X' n ω|} = P {ω | ε * (n : ℝ) ≤ |X' 0 ω|} :=
            (hd' n).measure_mem_eq (s := {x : ℝ | ε * (n : ℝ) ≤ |x|})
              (measurableSet_le measurable_const continuous_abs.measurable)
          rw [h1]; congr 1; ext ω; simp [le_div_iff₀' hε]
        simp_rw [hs]; rw [tsum_measure_le_eq_lintegral (P := P) (g := fun ω ↦ |X' 0 ω| / ε)
          ((continuous_abs.measurable.comp (hX'm 0)).div_const ε)]
        exact ((lintegral_mono fun ω ↦ (ofReal_le_tsum_indicator_le (|X' 0 ω| / ε)
          (by positivity)).2).trans_lt ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by
            positivity)).mp ((hint.abs.div_const ε).add (integrable_const 1)).hasFiniteIntegral)).ne
      have h0 : ∀ᵐ ω ∂P, ω ∉ limsup (fun n : ℕ ↦ {ω | ε * (n : ℝ) ≤ |X' n ω|}) atTop := by
        rw [ae_iff]; convert measure_limsup_atTop_eq_zero hsum using 2; ext ω; simp
      filter_upwards [h0] with ω hω
      exact (not_frequently.1 fun hf : ∃ᶠ n : ℕ in atTop, ε * (n : ℝ) ≤ |X' n ω| ↦
        hω (mem_limsup_iff_frequently_mem.2 hf)).mono fun _ hn ↦ lt_of_not_ge hn
    filter_upwards [ae_all_iff.2 hbc] with ω hω; rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ; obtain ⟨N, hN⟩ := eventually_atTop.1 (hω k)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 0 < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hn1.le, div_lt_iff₀ hn1]
    exact (hN n ((le_max_left N 1).trans hn)).trans (mul_lt_mul_of_pos_right hk hn1)

/-- Shifted version of `ae_tendsto_div_nat_zero_iff_integrable`: for an i.i.d. real sequence `X`,
`X (n + 1) / n → 0` almost surely if and only if `X 0` is integrable. -/
theorem ae_tendsto_succ_div_nat_zero_iff_integrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X (n + 1) ω / (n : ℝ)) atTop (𝓝 0)) ↔ Integrable (X 0) P := by
  rw [ae_tendsto_div_nat_zero_iff_integrable (hindep.precomp (g := Nat.succ) Nat.succ_injective)
    (fun n ↦ (hid (n + 1)).trans (hid 1).symm), (hid 1).integrable_iff]

end ProbabilityTheory

/-! ### Stopped Random Walks at Renewal Stopping Times -/

namespace TauCeti.Probability

section RenewalStoppedHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {X : ℕ → Ω → ℝ}

private lemma pair_map_indep_id {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hi : iIndepFun (fun k ω ↦ (T k ω, X k ω)) P)
    (hd : ∀ k, IdentDistrib (fun ω ↦ (T k ω, X k ω)) (fun ω ↦ (T 0 ω, X 0 ω)) P P) :
    iIndepFun (fun k ω ↦ (T k ω, φ (X k ω))) P ∧
      ∀ k, IdentDistrib (fun ω ↦ (T k ω, φ (X k ω))) (fun ω ↦ (T 0 ω, φ (X 0 ω))) P P :=
  ⟨hi.comp (fun _ p ↦ (p.1, φ p.2)) (fun _ ↦ measurable_fst.prodMk (hφ.comp measurable_snd)),
    fun k ↦ (hd k).comp (measurable_fst.prodMk (hφ.comp measurable_snd))⟩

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

private lemma indepFun_indicator_arrival_le_X (hT : ∀ n, Measurable (T n))
    (hX : ∀ n, Measurable (X n)) (hi : iIndepFun (fun n ω ↦ (T n ω, X n ω)) P) (t : ℝ≥0) (k : ℕ) :
    IndepFun ({ω | arrival T k ω ≤ t}.indicator (fun _ ↦ (1 : ℝ))) (X k) P := by
  have hfin := hi.indepFun_finset (Finset.range k) {k}
    (Finset.disjoint_singleton_right.2 Finset.notMem_range_self) fun n ↦ (hT n).prodMk (hX n)
  let f : (Finset.range k → ℝ≥0 × ℝ) → ℝ :=
    fun w ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) (∑ i : Finset.range k, (w i).1)
  let k_mem : ({k} : Finset ℕ) := ⟨k, Finset.mem_singleton_self k⟩
  let g : (({k} : Finset ℕ) → ℝ≥0 × ℝ) → ℝ := fun w ↦ (w k_mem).2
  have hf : Measurable f := (measurable_const.indicator measurableSet_Iic).comp
    (Finset.measurable_fun_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i))
  have hcomp := hfin.comp hf (measurable_snd.comp (measurable_pi_apply k_mem) : Measurable g)
  have hfeq : (f ∘ fun ω (i : Finset.range k) ↦ (T i ω, X i ω)) =
      {ω | arrival T k ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; have hsum : (∑ i : Finset.range k, T i ω) = arrival T k ω := by
      simpa only [arrival_def, Finset.univ_eq_attach] using
        Finset.sum_attach (Finset.range k) (fun i ↦ T i ω)
    simp only [Function.comp_apply, f, hsum]; by_cases h : arrival T k ω ≤ t <;> simp [h]
  rwa [hfeq] at hcomp

omit [MeasurableSpace Ω] in
private lemma sum_range_renewalCountNat_succ_eq_tsum {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (t : ℝ≥0) :
    (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω) =
      ∑' k : ℕ, {ω' | arrival T k ω' ≤ t}.indicator (X k) ω := by
  symm; rw [tsum_eq_sum (s := Finset.range (renewalCountNat T t ω + 1))]
  · exact Finset.sum_congr rfl fun k hk ↦ by
      simp [(le_renewalCountNat_iff hω).1 (Nat.le_of_lt_succ (Finset.mem_range.1 hk))]
  · intro k hk; simp [((lt_arrival_renewalCountNat_succ hω t).trans_le
      (monotone_arrival T ω (not_lt.mp (Finset.mem_range.not.mp hk)))).not_ge]

private lemma measurable_sum_range_renewalCountNat_succ (hT : ∀ n, Measurable (T n))
    (hX : ∀ n, Measurable (X n)) (t : ℝ≥0) :
    Measurable (fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω) :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × Ω ↦ ∑ k ∈ Finset.range (p.1 + 1), X k p.2) fun n ↦ by
      simpa only using Finset.measurable_fun_sum (Finset.range (n + 1)) fun k _ ↦ hX k).comp
    ((measurable_renewalCountNat hT t).prodMk measurable_id)

private lemma tsum_measure_arrival_le_eq_renewalMeasure (hi : iIndepFun T P)
    (hd : ∀ n, IdentDistrib (T n) (T 0) P P) (t : ℝ≥0) :
    (∑' k : ℕ, P {ω | arrival T k ω ≤ t}) = (P.map (T 0)).renewalMeasure (Iic t) := by
  rw [Measure.renewalMeasure_apply]; exact tsum_congr fun k ↦ by
    have hS := hasLaw_arrival hi hd k
    rw [← hS.map_eq, Measure.map_apply_of_aemeasurable hS.aemeasurable measurableSet_Iic]; rfl

private lemma tsum_measureReal_arrival_le_eq (hT : ∀ n, Measurable (T n)) (hi : iIndepFun T P)
    (hd : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1) (t : ℝ≥0) :
    (∑' k : ℕ, P.real {ω | arrival T k ω ≤ t}) = (∫ ω, (renewalCountNat T t ω : ℝ) ∂P) + 1 := by
  have := hi.isProbabilityMeasure
  have hμ0 : (P.map (T 0)) {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  rw [integral_renewalCountNat hT hi hd hzero t, ← ENNReal.toReal_one,
    ← ENNReal.toReal_add (Measure.renewalFunction_lt_top (P.map (T 0)) hμ0 t).ne ENNReal.one_ne_top,
    add_comm, ← Measure.renewalMeasure_Iic, ← tsum_measure_arrival_le_eq_renewalMeasure hi hd t,
    ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top P _]; rfl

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
    rw [ENNReal.div_self hq_ne ENNReal.ofReal_ne_top,
      memLp_one_iff_integrable] at h1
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

private lemma tsum_lintegral_indicator_arrival_lt_top (hT : ∀ n, Measurable (T n))
    (hX : ∀ n, Measurable (X n)) (hi : iIndepFun (fun n ω ↦ (T n ω, X n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (T n ω, X n ω)) (fun ω ↦ (T 0 ω, X 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hX_int : Integrable (X 0) P) (t : ℝ≥0) :
    (∑' k : ℕ, ∫⁻ ω, {ω' | arrival T k ω' ≤ t}.indicator
      (fun ω' ↦ ENNReal.ofReal |X k ω'|) ω ∂P) < ∞ := by
  have := hi.isProbabilityMeasure
  have hiT : iIndepFun T P := hi.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  have hdT (n : ℕ) : IdentDistrib (T n) (T 0) P P := (hd n).comp measurable_fst
  have hμ0 : (P.map (T 0)) {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  have hterm (k : ℕ) :
      ∫⁻ ω, {ω' | arrival T k ω' ≤ t}.indicator (fun ω' ↦ ENNReal.ofReal |X k ω'|) ω ∂P =
        P {ω | arrival T k ω ≤ t} * ∫⁻ ω, ENNReal.ofReal |X 0 ω| ∂P := by
    have hms : MeasurableSet {ω | arrival T k ω ≤ t} :=
      measurableSet_le (measurable_arrival hT k) measurable_const
    have hind_enn : IndepFun ({ω | arrival T k ω ≤ t}.indicator fun _ ↦ (1 : ℝ≥0∞))
        (fun ω ↦ ENNReal.ofReal |X k ω|) P := by
      have hcomp := (indepFun_indicator_arrival_le_X hT hX hi t k).comp
        ENNReal.measurable_ofReal (ENNReal.measurable_ofReal.comp continuous_abs.measurable)
      rwa [show (fun x : ℝ ↦ ENNReal.ofReal x) ∘ ({ω | arrival T k ω ≤ t}.indicator fun _ ↦ 1) =
        {ω | arrival T k ω ≤ t}.indicator fun _ ↦ (1 : ℝ≥0∞) by
          ext ω; by_cases h : arrival T k ω ≤ t <;> simp [h]] at hcomp
    simp_rw [show ∀ ω, {ω' | arrival T k ω' ≤ t}.indicator (fun ω' ↦ ENNReal.ofReal |X k ω'|) ω =
      {ω' | arrival T k ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * ENNReal.ofReal |X k ω| from
      fun ω ↦ by by_cases h : arrival T k ω ≤ t <;> simp [h]]
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (f := {ω | arrival T k ω ≤ t}.indicator fun _ ↦ 1) (g := fun ω ↦ ENNReal.ofReal |X k ω|)
      (measurable_const.indicator hms).aemeasurable
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hX k))).aemeasurable
      hind_enn, lintegral_indicator_const hms, one_mul]
    exact congrArg _ (((hd k).comp measurable_snd).comp
      (ENNReal.measurable_ofReal.comp continuous_abs.measurable)).lintegral_eq
  simp_rw [hterm, ENNReal.tsum_mul_right, tsum_measure_arrival_le_eq_renewalMeasure hiT hdT t]
  have hf := hX_int.hasFiniteIntegral; rw [HasFiniteIntegral] at hf
  exact ENNReal.mul_lt_top (Measure.renewalMeasure_Iic_lt_top (P.map (T 0)) hμ0 t)
    (by simpa only [Real.eNorm_eq_ofReal_abs] using hf)

end RenewalStoppedHelpers

/-! ### Wald's First Equation at Renewal Stopping Time `N(t) + 1` -/

section WaldsEquation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {X : ℕ → Ω → ℝ}

/-- **Integrability in Wald's First Equation** (Gut, *Stopped Random Walks*, Thm. 1.5.3(i)):
for i.i.d. pairs `(T n, X n)` with `P {T 0 = 0} < 1` and `Integrable (X 0) P`, the stopped sum
`∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω` is integrable. -/
theorem integrable_sum_range_renewalCountNat_succ
    (hT : ∀ n, Measurable (T n)) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, X n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, X n ω)) (fun ω ↦ (T 0 ω, X 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hX_int : Integrable (X 0) P) (t : ℝ≥0) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω) P := by
  have hiT : iIndepFun T P := hindep.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  have hdT (n : ℕ) : IdentDistrib (T n) (T 0) P P := (hid n).comp measurable_fst
  refine ⟨(measurable_sum_range_renewalCountNat_succ hT hX t).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]; simp_rw [Real.eNorm_eq_ofReal_abs]
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal |∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω| ≤
      ∑' k : ℕ, {ω' | arrival T k ω' ≤ t}.indicator (fun ω' ↦ ENNReal.ofReal |X k ω'|) ω :=
    (ae_tendsto_arrival_atTop hiT hdT hzero).mono fun ω hω ↦
      ((ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans_eq
        ((ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _).trans
          (Finset.sum_congr rfl fun k hk ↦ by
            have hle := (le_renewalCountNat_iff hω).1 (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
            simp [hle]))).trans (sum_le_tsum _)
  exact ((lintegral_mono_ae hae).trans_eq (lintegral_tsum fun k ↦
    ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hX k))).indicator
      (measurableSet_le (measurable_arrival hT k) measurable_const)).aemeasurable)).trans_lt
    (tsum_lintegral_indicator_arrival_lt_top hT hX hindep hid hzero hX_int t)

/-- **Wald's First Equation at renewal stopping time `N(t) + 1`** (Gut, *Stopped Random Walks*,
Thm. 1.5.3(i)):
`∫ ω, (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω) ∂P =
  ((∫ ω, (renewalCountNat T t ω : ℝ) ∂P) + 1) * (∫ ω, X 0 ω ∂P)`. -/
theorem integral_sum_range_renewalCountNat_succ
    (hT : ∀ n, Measurable (T n)) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, X n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, X n ω)) (fun ω ↦ (T 0 ω, X 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hX_int : Integrable (X 0) P) (t : ℝ≥0) :
    ∫ ω, (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω) ∂P =
      ((∫ ω, (renewalCountNat T t ω : ℝ) ∂P) + 1) * (∫ ω, X 0 ω ∂P) := by
  have hiT : iIndepFun T P := hindep.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  have hdT (n : ℕ) : IdentDistrib (T n) (T 0) P P := (hid n).comp measurable_fst
  have hdX (n : ℕ) : IdentDistrib (X n) (X 0) P P := (hid n).comp measurable_snd
  have hms (k : ℕ) : MeasurableSet {ω | arrival T k ω ≤ t} :=
    measurableSet_le (measurable_arrival hT k) measurable_const
  let g (k : ℕ) (ω : Ω) : ℝ := {ω' | arrival T k ω' ≤ t}.indicator (X k) ω
  have hsum_norm : (∑' k : ℕ, ∫⁻ ω, ‖g k ω‖ₑ ∂P) ≠ ∞ := by
    simp_rw [show ∀ k, ∫⁻ ω, ‖g k ω‖ₑ ∂P = ∫⁻ ω, {ω' | arrival T k ω' ≤ t}.indicator
      (fun ω' ↦ ENNReal.ofReal |X k ω'|) ω ∂P from fun k ↦ lintegral_congr fun ω ↦ by
        dsimp only [g]; by_cases h : arrival T k ω ≤ t <;> simp [h, Real.eNorm_eq_ofReal_abs]]
    exact (tsum_lintegral_indicator_arrival_lt_top hT hX hindep hid hzero hX_int t).ne
  have hg_int (k : ℕ) : ∫ ω, g k ω ∂P = P.real {ω | arrival T k ω ≤ t} * ∫ ω, X 0 ω ∂P := by
    rw [show g k = ({ω' | arrival T k ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ))) * X k by
        ext ω; dsimp only [g, Pi.mul_apply]; by_cases h : arrival T k ω ≤ t <;> simp [h],
      (indepFun_indicator_arrival_le_X hT hX hindep t k).integral_mul_eq_mul_integral
        (measurable_const.indicator (hms k)).aestronglyMeasurable (hX k).aestronglyMeasurable,
      integral_indicator_const _ (hms k), smul_eq_mul, mul_one, (hdX k).integral_eq]
  rw [integral_congr_ae ((ae_tendsto_arrival_atTop hiT hdT hzero).mono fun _ hω ↦
      sum_range_renewalCountNat_succ_eq_tsum hω t),
    integral_tsum
      (fun k ↦ (((hdX k).integrable_iff.2 hX_int).indicator (hms k)).aestronglyMeasurable)
      hsum_norm, show (∑' k : ℕ, ∫ ω, g k ω ∂P) = ∑' k : ℕ,
      P.real {ω | arrival T k ω ≤ t} * ∫ ω, X 0 ω ∂P from tsum_congr hg_int,
    tsum_mul_right, tsum_measureReal_arrival_le_eq hT hiT hdT hzero t]

end WaldsEquation

/-! ### Higher-Moment Renewal Bounds and Stopped-Increment Uniform Integrability -/

section HigherMomentsAndStoppedIncrements

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}

/-- Uniform $L^p$ bound on `(renewalCountNat T t + 1) / t` for every real `p ≥ 1` and `t ≥ 1`
(Gut, *Stopped Random Walks*, (2.5.6)). -/
theorem exists_lintegral_renewalCountNat_succ_div_rpow_le
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, 1 ≤ t →
      ∫⁻ ω, ENNReal.ofReal ((((renewalCountNat T t ω + 1 : ℕ) : ℝ) / (t : ℝ)) ^ p) ∂P ≤
        ENNReal.ofReal C := by
  have := hindep.isProbabilityMeasure
  set m : ℕ := ⌈p⌉₊; have hm1 : 1 ≤ (m : ℝ) := hp.trans (Nat.le_ceil p)
  obtain ⟨C₀, hC₀⟩ := exists_lintegral_renewalCount_pow_le hT hindep hid hzero m
  let C : ℝ := 1 + (4 : ℝ) ^ m * (C₀ : ℝ) + (2 : ℝ) ^ m
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := zero_lt_one.trans_le ht1
  have ht_enn : (t : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m (by simpa using (zero_lt_one.trans_le ht).ne')
  have h2t : ((t + 1 : ℝ≥0) : ℝ≥0∞) ≤ 2 * (t : ℝ≥0∞) := by
    exact_mod_cast (show t + 1 ≤ 2 * t by rw [two_mul]; gcongr)
  have hpt (ω : Ω) : ENNReal.ofReal ((((renewalCountNat T t ω + 1 : ℕ) : ℝ) / (t : ℝ)) ^ p) ≤
      1 + (2 : ℝ≥0∞) ^ m * (((t : ℝ≥0∞) ^ m)⁻¹ * renewalCount T t ω ^ m + 1) := by
    set u : ℝ := ((renewalCountNat T t ω + 1 : ℕ) : ℝ) / (t : ℝ)
    have hup : u ^ p ≤ 1 + u ^ m := by
      rcases le_total u 1 with h1 | h1
      · linarith [Real.rpow_le_one (by positivity) h1 (zero_le_one.trans hp),
          pow_nonneg (show 0 ≤ u by positivity) m]
      · rw [← Real.rpow_natCast]; linarith [Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil p)]
    have hum : u ^ m ≤ (2 : ℝ) ^ m * (((renewalCountNat T t ω : ℝ) / (t : ℝ)) ^ m + 1) := by
      have hc := add_rpow_le_mul_add hm1
        (show 0 ≤ (renewalCountNat T t ω : ℝ) / (t : ℝ) by positivity) zero_le_one
      rw [Real.rpow_natCast, Real.rpow_natCast, Real.one_rpow, show (2 : ℝ) ^ ((m : ℝ) - 1) =
        (2 : ℝ) ^ m / 2 by rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_one]] at hc
      have hu : u ≤ (renewalCountNat T t ω : ℝ) / (t : ℝ) + 1 := by
        dsimp only [u]; push_cast; rw [add_div]; linarith [div_le_one_of_le₀ ht1 ht_pos.le]
      have h1 := (pow_le_pow_left₀ (by positivity) hu m).trans hc
      nlinarith [pow_nonneg (zero_le_two (α := ℝ)) m,
        show 0 ≤ ((renewalCountNat T t ω : ℝ) / (t : ℝ)) ^ m + 1 by positivity]
    calc ENNReal.ofReal (u ^ p)
        ≤ ENNReal.ofReal (1 + (2 : ℝ) ^ m * (((renewalCountNat T t ω : ℝ) / (t : ℝ)) ^ m + 1)) :=
          ENNReal.ofReal_le_ofReal (hup.trans (by linarith))
      _ = 1 + (2 : ℝ≥0∞) ^ m *
            (((t : ℝ≥0∞) ^ m)⁻¹ * (renewalCountNat T t ω : ℝ≥0∞) ^ m + 1) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_add (by positivity) zero_le_one,
            ENNReal.ofReal_one, ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_div_of_pos ht_pos,
            ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal, ENNReal.div_eq_inv_mul, mul_pow,
            ENNReal.inv_pow]
      _ ≤ _ := by gcongr; exact natCast_renewalCountNat_le T t ω
  calc ∫⁻ ω, ENNReal.ofReal ((((renewalCountNat T t ω + 1 : ℕ) : ℝ) / (t : ℝ)) ^ p) ∂P
      ≤ 1 + (2 : ℝ≥0∞) ^ m * (((t : ℝ≥0∞) ^ m)⁻¹ * (∫⁻ ω, renewalCount T t ω ^ m ∂P) + 1) :=
        (lintegral_mono hpt).trans_eq (by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ (by fun_prop), lintegral_add_right _ measurable_const,
            lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ ((measurable_renewalCount hT t).pow_const m)])
    _ ≤ 1 + (2 : ℝ≥0∞) ^ m * (((t : ℝ≥0∞) ^ m)⁻¹ * ((C₀ : ℝ≥0∞) * (2 * (t : ℝ≥0∞)) ^ m) + 1) := by
        gcongr; exact (hC₀ t).trans (by gcongr)
    _ = ENNReal.ofReal C := by
        rw [show ((t : ℝ≥0∞) ^ m)⁻¹ * ((C₀ : ℝ≥0∞) * (2 * (t : ℝ≥0∞)) ^ m) =
            ((t : ℝ≥0∞) ^ m)⁻¹ * (t : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞) ^ m * (C₀ : ℝ≥0∞)) by
              rw [mul_pow]; ring, ENNReal.inv_mul_cancel ht_enn (by finiteness), one_mul]
        dsimp only [C]
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat,
          show (4 : ℝ≥0∞) ^ m = (2 : ℝ≥0∞) ^ m * (2 : ℝ≥0∞) ^ m by rw [← mul_pow]; norm_num]; ring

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

private lemma measurable_eval_renewalCountNat (hT : ∀ n, Measurable (T n))
    (hY : ∀ n, Measurable (Y n)) (t : ℝ≥0) : Measurable (fun ω ↦ Y (renewalCountNat T t ω) ω) :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × Ω ↦ Y p.1 p.2) fun n ↦ hY n).comp
    ((measurable_renewalCountNat hT t).prodMk measurable_id)

private lemma integrable_abs_eval_renewalCountNat (hT : ∀ n, Measurable (T n))
    (hY : ∀ n, Measurable (Y n)) (hi : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hY_int : Integrable (Y 0) P) (t : ℝ≥0) :
    Integrable (fun ω ↦ |Y (renewalCountNat T t ω) ω|) P := by
  obtain ⟨hAi, hAd⟩ := pair_map_indep_id continuous_abs.measurable hi hd
  exact (integrable_sum_range_renewalCountNat_succ hT
    (fun n ↦ continuous_abs.measurable.comp (hY n)) hAi hAd hzero hY_int.abs t).mono'
    (continuous_abs.measurable.comp (measurable_eval_renewalCountNat hT hY t)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact Finset.single_le_sum (f := fun k ↦ |Y k ω|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_self _)))

/-- **Vanishing scaled expectation of the straddling increment** (Gut, *Stopped Random Walks*,
Thm. 1.8.1): for i.i.d. pairs `(T n, Y n)` with `P {T 0 = 0} < 1` and `Integrable (Y 0) P`,
`(∫ ω, |Y (renewalCountNat T t ω) ω| ∂P) / t → 0` as `t → ∞`. -/
theorem tendsto_integral_abs_eval_renewalCountNat_div
    (hT : ∀ n, Measurable (T n)) (hY : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hY_int : Integrable (Y 0) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, |Y (renewalCountNat T t ω) ω| ∂P) / (t : ℝ)) atTop (𝓝 0) := by
  have := hindep.isProbabilityMeasure
  have hiT : iIndepFun T P := hindep.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  have hdT (n : ℕ) : IdentDistrib (T n) (T 0) P P := (hid n).comp measurable_fst
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_renewalCountNat_succ_div_rpow_le hT hiT hdT hzero (p := 1)
    le_rfl
  have htail := tendsto_integral_tail_rpow_zero (r := 1) zero_lt_one (hY 0)
    (by simpa only [Real.rpow_one] using hY_int.abs)
  simp only [Real.rpow_one] at htail; rw [Metric.tendsto_atTop]; intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨K, hK⟩ := (htail.eventually (gt_mem_nhds (div_pos (half_pos hε) hC1))).exists
  refine ⟨max 1 ⟨2 * (K : ℝ) / ε + 1, by positivity⟩, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := zero_lt_one.trans_le (by exact_mod_cast ht1)
  have ht_large : 2 * (K : ℝ) / ε + 1 ≤ (t : ℝ) := by
    exact_mod_cast (le_max_right (1 : ℝ≥0) ⟨2 * (K : ℝ) / ε + 1, by positivity⟩).trans ht
  let φ : ℝ → ℝ := fun x ↦ |if (K : ℝ) < |x| then x else 0|; let Z (k : ℕ) (ω : Ω) : ℝ := φ (Y k ω)
  have hφ : Measurable φ := continuous_abs.measurable.comp (Measurable.ite
    (measurableSet_lt measurable_const continuous_abs.measurable) measurable_id measurable_const)
  have hZ_int : Integrable (Z 0) P := hY_int.abs.mono' (hφ.comp (hY 0)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      dsimp only [Z, φ]; by_cases h : (K : ℝ) < |Y 0 ω| <;> simp [h, abs_nonneg])
  obtain ⟨hZi, hZd⟩ := pair_map_indep_id hφ hindep hid
  have hsumZ := integrable_sum_range_renewalCountNat_succ (X := Z) hT (fun k ↦ hφ.comp (hY k))
    hZi hZd hzero hZ_int t
  have hwald := integral_sum_range_renewalCountNat_succ (X := Z) hT (fun k ↦ hφ.comp (hY k))
    hZi hZd hzero hZ_int t
  have hint_le : ∫ ω, |Y (renewalCountNat T t ω) ω| ∂P ≤
      (K : ℝ) + ((∫ ω, (renewalCountNat T t ω : ℝ) ∂P) + 1) * ∫ ω, Z 0 ω ∂P :=
    (integral_mono (integrable_abs_eval_renewalCountNat hT hY hindep hid hzero hY_int t)
      ((integrable_const (K : ℝ)).add hsumZ) fun ω ↦ by
        dsimp only [Pi.add_apply]
        have h1 : |Y (renewalCountNat T t ω) ω| ≤ (K : ℝ) + Z (renewalCountNat T t ω) ω := by
          dsimp only [Z, φ]; by_cases h : (K : ℝ) < |Y (renewalCountNat T t ω) ω|
          · simp [h, Nat.cast_nonneg]
          · simp [h]; linarith [not_lt.mp h]
        linarith [Finset.single_le_sum (f := fun k ↦ Z k ω) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_self (renewalCountNat T t ω)))]).trans_eq (by
        rw [integral_add' (integrable_const (K : ℝ)) hsumZ, integral_const, probReal_univ,
          one_smul, hwald])
  have hEN_le : ((∫ ω, (renewalCountNat T t ω : ℝ) ∂P) + 1) / (t : ℝ) ≤ C := by
    rw [← integral_renewalCountNat_succ_eq hT hiT hdT hzero t]
    simpa only [Real.rpow_one] using
      integral_renewalCountNat_succ_div_rpow_le hT hiT hdT hzero zero_le_one hC0 ht1 (hC t ht1)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) ht_pos.le)]
  have h1 : (K : ℝ) / (t : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ ht_pos]
    linarith [(div_lt_iff₀ hε).1 (show 2 * (K : ℝ) / ε < (t : ℝ) by linarith)]
  have h2 : (((∫ ω, (renewalCountNat T t ω : ℝ) ∂P) + 1) / (t : ℝ)) * ∫ ω, Z 0 ω ∂P < ε / 2 :=
    (mul_le_mul_of_nonneg_right (hEN_le.trans (by linarith))
      (integral_nonneg fun _ ↦ abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hK hC1).trans_eq (mul_div_cancel₀ _ hC1.ne'))
  exact ((div_le_div_of_nonneg_right hint_le ht_pos.le).trans_eq (by ring)).trans_lt
    ((add_lt_add h1 h2).trans_eq (add_halves ε))

/-- **Uniform integrability of the scaled stopped increment** (Gut, *Stopped Random Walks*,
Thm. 1.8.1): for i.i.d. pairs `(T n, Y n)` with `P {T 0 = 0} < 1` and `Integrable (Y 0) P`,
the family `fun (t : Ici (1 : ℝ≥0)) ω ↦ |Y (renewalCountNat T t ω) ω| / t` is
`UniformIntegrable ... 1 P`. -/
theorem uniformIntegrable_abs_eval_renewalCountNat_div
    (hT : ∀ n, Measurable (T n)) (hY : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hY_int : Integrable (Y 0) P) :
    UniformIntegrable
      (fun (t : Ici (1 : ℝ≥0)) ω ↦ |Y (renewalCountNat T t ω) ω| / (t : ℝ)) 1 P := by
  have := hindep.isProbabilityMeasure
  let f : Ici (1 : ℝ≥0) → Ω → ℝ := fun t ω ↦ |Y (renewalCountNat T t ω) ω| / (t : ℝ)
  have hf_m (t : Ici (1 : ℝ≥0)) : AEStronglyMeasurable (f t) P :=
    ((continuous_abs.measurable.comp
      (measurable_eval_renewalCountNat hT hY t)).div_const _).aestronglyMeasurable
  have hlim := tendsto_integral_abs_eval_renewalCountNat_div hT hY hindep hid hzero hY_int
  obtain ⟨hAi, hAd⟩ := pair_map_indep_id continuous_abs.measurable hindep hid
  have hsum_int (t₀ : ℝ≥0) :
      Integrable (fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat T t₀ ω + 1), |Y k ω|) P :=
    integrable_sum_range_renewalCountNat_succ hT (fun n ↦ continuous_abs.measurable.comp (hY n))
      hAi hAd hzero hY_int.abs t₀
  have hdom (t₀ : ℝ≥0) (t : Ici (1 : ℝ≥0)) (ht : (t : ℝ≥0) ≤ t₀) (ω : Ω) :
      ‖f t ω‖ₑ ≤ ‖∑ k ∈ Finset.range (renewalCountNat T t₀ ω + 1), |Y k ω|‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg (abs_nonneg _) (by positivity)),
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((div_le_self (abs_nonneg _)
      (by exact_mod_cast t.property : (1 : ℝ) ≤ t)).trans (Finset.single_le_sum (f :=
        fun k ↦ |Y k ω|)
      (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (monotone_renewalCountNat T ω ht)))))
  have heLp (t : Ici (1 : ℝ≥0)) :
      eLpNorm (f t) 1 P = ENNReal.ofReal ((∫ ω, |Y (renewalCountNat T t ω) ω| ∂P) / (t : ℝ)) := by
    rw [eLpNorm_one_of_nonneg
      ((integrable_abs_eval_renewalCountNat hT hY hindep hid hzero hY_int t).div_const _)
      (fun _ ↦ by positivity), integral_div]
  have hball : ∀ {c : ℝ} {t : Ici (1 : ℝ≥0)},
      dist ((∫ ω, |Y (renewalCountNat T t ω) ω| ∂P) / (t : ℝ)) 0 < c →
      eLpNorm (f t) 1 P ≤ ENNReal.ofReal c := fun h ↦ by
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity))] at h
    exact (heLp _).trans_le (ENNReal.ofReal_le_ofReal h.le)
  have hunif : UnifIntegrable f 1 P := by
    rw [unifIntegrable_iff]; intro ε hε
    obtain ⟨η, hη_pos, hη_le⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hlim.eventually
      (Metric.ball_mem_nhds 0 (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hη_pos))))
    obtain ⟨δ, hδ_pos, hδ⟩ := (unifIntegrable_iff.1 (uniformIntegrable_const (ι := Unit)
      le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 (hsum_int t₀))).unifIntegrable) ε hε
    refine ⟨δ, hδ_pos, fun t s hs ↦ ?_⟩
    rcases le_total (t : ℝ≥0) t₀ with hle | hge
    · exact (eLpNorm_mono_eNorm_ae (hf_m t).restrict (ae_of_all _ fun ω ↦ hdom t₀ t hle ω)).trans
        (hδ () s hs)
    · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((hball (ht₀ t hge)).trans (ENNReal.ofReal_coe_nnreal.trans_le hη_le.le))
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let g₁ : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat T t₁ ω + 1), |Y k ω|
  have hg₁ : eLpNorm g₁ 1 P < ∞ := (memLp_one_iff_integrable.2 (hsum_int t₁)).eLpNorm_lt_top
  refine ⟨hunif, (iSup_le fun t ↦ ?_).trans_lt (max_lt ENNReal.one_lt_top hg₁)⟩
  rcases le_total (t : ℝ≥0) t₁ with hle | hge
  · exact (eLpNorm_mono_eNorm_ae (hf_m t) (ae_of_all _ fun ω ↦ hdom t₁ t hle ω)).trans
      (le_max_right 1 _)
  · exact (hball (ht₁ t hge)).trans (ENNReal.ofReal_one.trans_le (le_max_left 1 _))

/-- **Uniform integrability of `(|Y (N t)| / √t) ^ r` for `r ≥ 2`** (Gut, *SRW*, Thm. 1.8.1):
if `2 ≤ r` and `Integrable (fun ω ↦ |Y 0 ω| ^ r) P`, then the family
`fun (t : Ici (1 : ℝ≥0)) ω ↦ (|Y (renewalCountNat T t ω) ω| / √(t : ℝ)) ^ r` is
`UniformIntegrable ... 1 P`. -/
theorem uniformIntegrable_rpow_eval_renewalCountNat_div_sqrt
    (hT : ∀ n, Measurable (T n)) (hY : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) {r : ℝ} (hr : 2 ≤ r)
    (hY_int : Integrable (fun ω ↦ |Y 0 ω| ^ r) P) :
    UniformIntegrable
      (fun (t : Ici (1 : ℝ≥0)) ω ↦ (|Y (renewalCountNat T t ω) ω| / √(t : ℝ)) ^ r) 1 P := by
  have := hindep.isProbabilityMeasure
  have hφ : Measurable (fun x : ℝ ↦ |x| ^ r) := continuous_abs.measurable.pow_const r
  obtain ⟨hri, hrd⟩ := pair_map_indep_id hφ hindep hid
  refine UniformIntegrable.of_le_add_nonneg
    (fun t ↦ (((continuous_abs.measurable.comp
      (measurable_eval_renewalCountNat hT hY t)).div_const _).pow_const r).aestronglyMeasurable)
    (uniformIntegrable_abs_eval_renewalCountNat_div hT (fun n ↦ hφ.comp (hY n)) hri hrd hzero
      hY_int)
    (uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const (0 : ℝ)))
    (fun _ ↦ ae_of_all _ fun _ ↦ by positivity) (fun t ↦ ae_of_all _ fun ω ↦ ?_)
  rw [add_zero]; have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast t.property
  simp only [Function.comp_apply, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
  rw [Real.div_rpow (abs_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (zero_le_one.trans ht1), show (1 / 2 : ℝ) * r = r / 2 by ring]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) r) (by linarith)
    (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith : (1 : ℝ) ≤ r / 2))

end HigherMomentsAndStoppedIncrements

/-! ### Strong Laws for Renewal-Stopped Sums -/

section StoppedStrongLaws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {T : ℕ → Ω → ℝ≥0} {X : ℕ → Ω → ℝ}

/-- **Strong law for renewal-stopped sums up to `N(t) + 1`** (Gut, *Stopped Random Walks*,
Thm. 4.2.1): `(∑ k ∈ Finset.range (N(t) + 1), X k) / t → E[X 0] / E[T 0]` almost surely. -/
theorem ae_tendsto_sum_range_renewalCountNat_succ_div
    (hindep : iIndepFun (fun n ω ↦ (T n ω, X n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, X n ω)) (fun ω ↦ (T 0 ω, X 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P) (hX_int : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 ↦ (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), X k ω) / (t : ℝ))
      atTop (𝓝 ((∫ ω, X 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have := hindep.isProbabilityMeasure
  have hiT : iIndepFun T P := hindep.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  have hiX : iIndepFun X P := hindep.comp (fun _ p ↦ p.2) fun _ ↦ measurable_snd
  have hdT (n : ℕ) : IdentDistrib (T n) (T 0) P P := (hid n).comp measurable_fst
  have hdX (n : ℕ) : IdentDistrib (X n) (X 0) P P := (hid n).comp measurable_snd
  have hμ_eq : (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal = (∫ ω, (T 0 ω : ℝ) ∂P)⁻¹ := by
    have hlint : ∫ ω, (T 0 ω : ℝ) ∂P = (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P).toReal :=
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (T 0 ω).val_nonneg)
        hT_int.aestronglyMeasurable).trans
        (congrArg ENNReal.toReal (lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal))
    rw [hlint, ENNReal.toReal_inv]
  filter_upwards [ae_tendsto_renewalCountNat_div (fun _ _ h ↦ hiT.indepFun h) hdT,
    ae_tendsto_arrival_atTop hiT hdT hzero,
    strong_law_ae_real X hX_int (fun _ _ h ↦ hiX.indepFun h) hdX] with ω hN hne hS
  have hN_top : Tendsto (fun t : ℝ≥0 ↦ renewalCountNat T t ω + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) (tendsto_renewalCountNat_atTop hne)
  have h1 : Tendsto (fun t : ℝ≥0 ↦ (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hadd := hN.add h1; rw [hμ_eq, add_zero] at hadd
  have hprod := (hS.comp hN_top).mul (hadd.congr fun t ↦ by
    change (renewalCountNat T t ω : ℝ) / (t : ℝ) + 1 / (t : ℝ) =
      ((renewalCountNat T t ω + 1 : ℕ) : ℝ) / (t : ℝ); push_cast; rw [add_div])
  rw [← div_eq_mul_inv] at hprod
  refine hprod.congr' ((eventually_gt_atTop (0 : ℝ≥0)).mono fun t _ ↦ ?_)
  have hpos : ((renewalCountNat T t ω + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]; field_simp [hpos]

/-- **Vanishing of the straddling increment at linear scale** (Gut, *Stopped Random Walks*,
Thm. 1.2.3(i)): `X (renewalCountNat T t ω) ω / t → 0` almost surely. -/
theorem ae_tendsto_eval_renewalCountNat_div
    (hindep : iIndepFun (fun n ω ↦ (T n ω, X n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, X n ω)) (fun ω ↦ (T 0 ω, X 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hX_int : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 ↦ X (renewalCountNat T t ω) ω / (t : ℝ)) atTop (𝓝 0) := by
  have := hindep.isProbabilityMeasure
  have hiT : iIndepFun T P := hindep.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  have hiX : iIndepFun X P := hindep.comp (fun _ p ↦ p.2) fun _ ↦ measurable_snd
  have hdT (n : ℕ) : IdentDistrib (T n) (T 0) P P := (hid n).comp measurable_fst
  have hdX (n : ℕ) : IdentDistrib (X n) (X 0) P P := (hid n).comp measurable_snd
  filter_upwards [(ae_tendsto_div_nat_zero_iff_integrable hiX hdX).2 hX_int,
    ae_tendsto_renewalCountNat_div (fun _ _ h ↦ hiT.indepFun h) hdT,
    ae_tendsto_arrival_atTop hiT hdT hzero] with ω hX0 hN hne
  have hN_top := tendsto_renewalCountNat_atTop hne
  have hprod := (hX0.comp hN_top).mul hN; rw [zero_mul] at hprod
  refine hprod.congr' ((hN_top.eventually_ge_atTop 1).mono fun t ht ↦ ?_)
  have hpos : (renewalCountNat T t ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_apply]; field_simp [hpos]

/-- **Strong law for renewal-stopped sums up to `N(t)`** (Gut, *Stopped Random Walks*, Thm. 4.2.1):
`(∑ k ∈ Finset.range (N(t)), X k) / t → E[X 0] / E[T 0]` almost surely. -/
theorem ae_tendsto_sum_range_renewalCountNat_div
    (hindep : iIndepFun (fun n ω ↦ (T n ω, X n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, X n ω)) (fun ω ↦ (T 0 ω, X 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P) (hX_int : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 ↦ (∑ k ∈ Finset.range (renewalCountNat T t ω), X k ω) / (t : ℝ))
      atTop (𝓝 ((∫ ω, X 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  filter_upwards [ae_tendsto_sum_range_renewalCountNat_succ_div hindep hid hzero hT_int hX_int,
    ae_tendsto_eval_renewalCountNat_div hindep hid hzero hX_int] with ω hsucc heval
  have hsub := hsucc.sub heval; rw [sub_zero] at hsub
  exact hsub.congr fun t ↦ by rw [Finset.sum_range_succ, add_div, add_sub_cancel_right]

end StoppedStrongLaws

end TauCeti.Probability

/-! ### Borel–Cantelli Sharpness Witness -/

namespace ProbabilityTheory

/-- Sharpness witness for `ae_tendsto_div_nat_zero_iff_integrable`: on the product space `ℕ → ℝ`
with common St. Petersburg / discrete heavy-tailed law `∑_{k ≥ 0} 2^{-(k+1)} δ_{2^{k+1}}`,
the i.i.d. coordinates are non-integrable and fail to satisfy `X n / n → 0` almost surely. -/
theorem exists_not_ae_tendsto_div_nat_zero_nonintegrable_witness :
    ∃ (P : Measure (ℕ → ℝ)), IsProbabilityMeasure P ∧
      let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
      iIndepFun X P ∧ (∀ n, IdentDistrib (X n) (X 0) P P) ∧ ¬ Integrable (X 0) P ∧
        ¬ (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X n ω / (n : ℝ)) atTop (𝓝 0)) := by
  let Q : Measure ℝ := Measure.sum fun k : ℕ ↦
    ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ • Measure.dirac ((2 : ℝ) ^ (k + 1))
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    rw [show (∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹) =
        (2 : ℝ≥0∞)⁻¹ * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k by
      rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun k ↦ by
        rw [pow_succ', ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
          ENNReal.inv_pow], ENNReal.tsum_geometric,
      show (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ by
        rw [ENNReal.sub_eq_of_eq_add (by finiteness)]; exact ENNReal.inv_two_add_inv_two.symm,
      ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.2 (by finiteness)) (by finiteness)]⟩
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hindep : iIndepFun X P := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hid (n : ℕ) : IdentDistrib (X n) (X 0) P P := Q.identDistrib_eval_infinitePi n 0
  have hmp : MeasurePreserving (X 0) P Q := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0
  have hnot_int : ¬ Integrable (X 0) P := fun hint ↦ by
    have hfin := hint.hasFiniteIntegral
    rw [HasFiniteIntegral, hmp.lintegral_comp measurable_eNorm] at hfin
    have htop : ∫⁻ x : ℝ, ‖x‖ₑ ∂Q = ∞ := by
      simp only [Q, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        Real.eNorm_eq_ofReal_abs,
        fun k : ℕ ↦ abs_of_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) by positivity)]
      simp_rw [show ∀ k : ℕ, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ * ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) = 1 from
        fun k ↦ by
          rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
          exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [htop] at hfin; exact lt_irrefl ∞ hfin
  refine ⟨P, inferInstance, hindep, hid, hnot_int, fun hlim ↦
    hnot_int ((ae_tendsto_div_nat_zero_iff_integrable hindep hid).1 hlim)⟩

end ProbabilityTheory
