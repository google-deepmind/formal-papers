module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.AveragingBound
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# Interpolation and $L^p$ Maximal Bounds for the Carleson Operator on `ℝ`

This module promotes the restricted weak-type bilinear form estimate
`norm_carlesonOpK_form_restricted_weak_type` (for `1 < p < ∞`, `p ≠ 2`) to the full strong-type
$L^p(\mathbb{R})$ maximal bound for the Carleson operator `carlesonOp`:

1. `safeCarlesonMax K Q f`: globally subadditive maximal operator over a finite set `Q : Finset ℚ`
   of rational frequencies, agreeing everywhere with `⨆ q ∈ Q, ‖carlesonOpK K q f x‖ₑ` on `L^p`.
2. `safeCarlesonMax_restricted_weak_type`: restricted weak-type `(p, p)` for `1 < p`, `p ≠ 2`,
   via a measurable recursive frequency selector `pickFreq` and truncation to `[-R, R]`.
3. `safeCarlesonMax_weak_type`: weak-type `(q, q)` for every `1 < q` (including `q = 2`) by
   dyadic level-set decomposition into upper shells (controlled at `p₀ < q`) and lower shells
   (controlled at `p₁ > q`), plus a dominated-convergence tail estimate.
4. `lintegral_safeCarlesonMax_le`: strong-type `(p, p)` via Marcinkiewicz interpolation
   (`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le`).
5. `lintegral_iSup_carlesonOp_le`: passage to `K → ∞` (Fatou) and `Q ↑ ℚ` (monotone convergence).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Finset FourierTransform NNReal SchwartzMap Topology

namespace CarlesonHunt

/-! ### 1. Elementary `ℝ≥0∞` and Geometric-Series Helpers -/

private lemma biSup_rpow_eq_rpow_biSup {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {p : ℝ}
    (hp : 0 < p) : (⨆ i ∈ s, a i) ^ p = ⨆ i ∈ s, (a i) ^ p := by
  simp_rw [ENNReal.iSup_rpow_of_pos hp]

private lemma geom_sum_le_inv_one_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, s ^ k ≤ (1 - s)⁻¹ := by
  have hne : s ≠ 1 := hs1.ne
  rw [geom_sum_eq hne]
  have hpos : 0 < 1 - s := sub_pos.mpr hs1
  rw [show (s ^ M - 1) / (s - 1) = (1 - s ^ M) / (1 - s) by
    rw [← neg_div_neg_eq]; ring_nf]
  rw [div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
  have hpow : 0 ≤ s ^ M := pow_nonneg hs0 M
  linarith

private lemma memLp_of_lintegral_rpow_ne_top {q : ℝ} (hq : 1 ≤ q) {g : ℝ → ℂ}
    (hg : AEMeasurable g volume) (hfin : ∫⁻ x : ℝ, ‖g x‖ₑ ^ q ≠ ⊤) :
    MemLp g (ENNReal.ofReal q) volume := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (ENNReal.one_le_ofReal.mpr hq),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin

private lemma eLpNorm_ofReal_eq {q : ℝ} (hq : 0 < q) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm g (ENNReal.ofReal q) volume = (∫⁻ x : ℝ, ‖g x‖ₑ ^ q) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hq.le]

/-! ### 2. Globally Subadditive Finite-Frequency Maximal Operator -/

/-- Globally subadditive maximal operator over a finite set `Q : Finset ℚ` of frequencies.
Whenever the `carlesonOpK` integrand norm is integrable at `x`, this equals
`⨆ q ∈ Q, ‖carlesonOpK K (q : ℝ) f x‖ₑ`; otherwise it returns `⊤`. -/
def safeCarlesonMax (K : ℕ) (Q : Finset ℚ) (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  @ite _ (Integrable (fun t : ℝ => ‖f t‖ * ‖carlesonKernelK K (x - t)‖) volume)
    (Classical.propDecidable _) (⨆ q ∈ Q, ‖carlesonOpK K (q : ℝ) f x‖ₑ) ⊤

private lemma integrable_carlesonOpK_of_norm_mul (K : ℕ) (q : ℝ) {f : ℝ → ℂ}
    (hf : AEMeasurable f volume) {x : ℝ}
    (hint : Integrable (fun t : ℝ => ‖f t‖ * ‖carlesonKernelK K (x - t)‖) volume) :
    Integrable (fun t : ℝ =>
      f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) * carlesonKernelK K (x - t)))
      volume := by
  refine hint.mono' ?_ (.of_forall fun t => ?_)
  · exact hf.aestronglyMeasurable.mul
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).mul continuous_const)).mul
        ((continuous_carlesonKernelK K).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma safeCarlesonMax_eq_iSup_of_memLp (K : ℕ) (Q : Finset ℚ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → ℂ} (hf : MemLp f p volume) (x : ℝ) :
    safeCarlesonMax K Q f x = ⨆ q ∈ Q, ‖carlesonOpK K (q : ℝ) f x‖ₑ := by
  have hint : Integrable (fun t : ℝ => ‖f t‖ * ‖carlesonKernelK K (x - t)‖) volume := by
    refine (integrable_carlesonOpK_integrand K 0 hp hf x).norm.congr (.of_forall fun t => ?_)
    dsimp only
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [safeCarlesonMax, hint, ↓reduceIte]

lemma safeCarlesonMax_zero (K : ℕ) (Q : Finset ℚ) (x : ℝ) :
    safeCarlesonMax K Q 0 x = 0 := by
  rw [safeCarlesonMax_eq_iSup_of_memLp K Q le_rfl (MemLp.zero (p := 1))]
  have h0 : ∀ q : ℚ, carlesonOpK K (q : ℝ) 0 x = 0 := fun q => by
    rw [carlesonOpK_def]; simp
  simp [h0]

lemma safeCarlesonMax_congr_ae (K : ℕ) (Q : Finset ℚ) {f g : ℝ → ℂ}
    (hfg : f =ᵐ[volume] g) (x : ℝ) :
    safeCarlesonMax K Q f x = safeCarlesonMax K Q g x := by
  have heq : (fun t : ℝ => ‖f t‖ * ‖carlesonKernelK K (x - t)‖) =ᵐ[volume]
      (fun t : ℝ => ‖g t‖ * ‖carlesonKernelK K (x - t)‖) := by
    filter_upwards [hfg] with t ht; rw [ht]
  have hiff : Integrable (fun t : ℝ => ‖f t‖ * ‖carlesonKernelK K (x - t)‖) volume ↔
      Integrable (fun t : ℝ => ‖g t‖ * ‖carlesonKernelK K (x - t)‖) volume :=
    integrable_congr heq
  unfold safeCarlesonMax
  by_cases h : Integrable (fun t : ℝ => ‖f t‖ * ‖carlesonKernelK K (x - t)‖) volume
  · have h' := hiff.mp h
    simp only [h, h', ↓reduceIte]
    refine iSup_congr fun q => iSup_congr fun _ => ?_
    rw [carlesonOpK_congr_ae K (q : ℝ) hfg x]
  · have h' : ¬ Integrable (fun t : ℝ => ‖g t‖ * ‖carlesonKernelK K (x - t)‖) volume :=
      fun hg => h (hiff.mpr hg)
    simp only [h, h', ↓reduceIte]

lemma safeCarlesonMax_const_mul (K : ℕ) (Q : Finset ℚ) {c : ℂ} (hc : c ≠ 0)
    (f : ℝ → ℂ) (x : ℝ) :
    safeCarlesonMax K Q (fun t => c * f t) x = ‖c‖ₑ * safeCarlesonMax K Q f x := by
  have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcenorm : ‖c‖ₑ ≠ 0 := by simpa [eNorm_eq_zero] using hc
  have hiff : Integrable (fun t : ℝ => ‖c * f t‖ * ‖carlesonKernelK K (x - t)‖) volume ↔
      Integrable (fun t : ℝ => ‖f t‖ * ‖carlesonKernelK K (x - t)‖) volume := by
    constructor
    · intro h
      refine (h.const_mul ‖c‖⁻¹).congr (.of_forall fun t => ?_)
      dsimp only
      rw [norm_mul]; field_simp [hcnorm.ne']
    · intro h
      refine (h.const_mul ‖c‖).congr (.of_forall fun t => ?_)
      dsimp only
      rw [norm_mul]; ring
  unfold safeCarlesonMax
  by_cases h : Integrable (fun t : ℝ => ‖f t‖ * ‖carlesonKernelK K (x - t)‖) volume
  · have h' := hiff.mpr h
    simp only [h, h', ↓reduceIte, ENNReal.mul_iSup]
    refine iSup_congr fun q => iSup_congr fun _ => ?_
    rw [carlesonOpK_const_mul, eNorm_mul]
  · have h' : ¬ Integrable (fun t : ℝ => ‖c * f t‖ * ‖carlesonKernelK K (x - t)‖) volume :=
      fun hc' => h (hiff.mp hc')
    simp only [h, h', ↓reduceIte, ENNReal.mul_top hcenorm]

lemma safeCarlesonMax_add_le (K : ℕ) (Q : Finset ℚ) {g h : ℝ → ℂ}
    (hg : AEMeasurable g volume) (hh : AEMeasurable h volume) (x : ℝ) :
    safeCarlesonMax K Q (g + h) x ≤ safeCarlesonMax K Q g x + safeCarlesonMax K Q h x := by
  unfold safeCarlesonMax
  by_cases hg_int : Integrable (fun t : ℝ => ‖g t‖ * ‖carlesonKernelK K (x - t)‖) volume
  · by_cases hh_int : Integrable (fun t : ℝ => ‖h t‖ * ‖carlesonKernelK K (x - t)‖) volume
    · have hgh_int :
          Integrable (fun t : ℝ => ‖(g + h) t‖ * ‖carlesonKernelK K (x - t)‖) volume := by
        refine (hg_int.add hh_int).mono' ?_ (.of_forall fun t => ?_)
        · exact ((hg.add hh).norm.mul
            ((continuous_carlesonKernelK K).comp
              (continuous_const.sub continuous_id)).measurable.aemeasurable.norm)
            |>.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Pi.add_apply]
          calc ‖g t + h t‖ * ‖carlesonKernelK K (x - t)‖
              ≤ (‖g t‖ + ‖h t‖) * ‖carlesonKernelK K (x - t)‖ :=
                mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
            _ = ‖g t‖ * ‖carlesonKernelK K (x - t)‖ + ‖h t‖ * ‖carlesonKernelK K (x - t)‖ :=
                add_mul _ _ _
      simp only [hgh_int, hg_int, hh_int, ↓reduceIte]
      refine iSup₂_le fun q hq => ?_
      have hadd_op : carlesonOpK K (q : ℝ) (g + h) x =
          carlesonOpK K (q : ℝ) g x + carlesonOpK K (q : ℝ) h x := by
        rw [carlesonOpK_def, carlesonOpK_def, carlesonOpK_def,
          ← integral_add (integrable_carlesonOpK_of_norm_mul K (q : ℝ) hg hg_int)
            (integrable_carlesonOpK_of_norm_mul K (q : ℝ) hh hh_int)]
        exact integral_congr_ae (.of_forall fun t => by dsimp only [Pi.add_apply]; ring)
      rw [hadd_op]
      exact (eNorm_add_le _ _).trans
        (add_le_add (le_biSup (fun q' : ℚ => ‖carlesonOpK K (q' : ℝ) g x‖ₑ) hq)
          (le_biSup (fun q' : ℚ => ‖carlesonOpK K (q' : ℝ) h x‖ₑ) hq))
    · simp only [hh_int, ↓reduceIte, add_top]; exact le_top
  · simp only [hg_int, ↓reduceIte, top_add]; exact le_top

private lemma aemeasurable_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, AEMeasurable (f i) volume) :
    AEMeasurable (fun t : ℝ => ∑ i ∈ s, f i t) volume := by
  have h1 : AEMeasurable (∑ i ∈ s, f i) volume := Finset.aemeasurable_sum s hf
  have heq : (∑ i ∈ s, f i) = fun t => ∑ i ∈ s, f i t := by ext t; simp
  rwa [heq] at h1

private lemma safeCarlesonMax_finset_sum_le {ι : Type*} (K : ℕ) (Q : Finset ℚ)
    (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, AEMeasurable (f i) volume) (x : ℝ) :
    safeCarlesonMax K Q (fun t => ∑ i ∈ s, f i t) x ≤
      ∑ i ∈ s, safeCarlesonMax K Q (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change safeCarlesonMax K Q 0 x ≤ 0
    exact (safeCarlesonMax_zero K Q x).le
  | insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) = f a + fun t => ∑ i ∈ s, f i t := by
      ext t; simp [Finset.sum_insert ha]
    have hfa : AEMeasurable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs : AEMeasurable (fun t => ∑ i ∈ s, f i t) volume :=
      aemeasurable_finset_sum_fun s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, Finset.sum_insert ha]
    exact (safeCarlesonMax_add_le K Q hfa hfs x).trans
      (add_le_add_right (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) _)

lemma measurable_carlesonOpK_of_measurable (K : ℕ) (q : ℝ) {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (carlesonOpK K q f) := by
  have hjoint : StronglyMeasurable (Function.uncurry fun x t : ℝ =>
      f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
        carlesonKernelK K (x - t))) :=
    ((hf.comp measurable_snd).mul
      ((Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul (measurable_fst.sub measurable_snd))).mul
          measurable_const)).mul
        ((continuous_carlesonKernelK K).measurable.comp
          (measurable_fst.sub measurable_snd)))).stronglyMeasurable
  have heq : carlesonOpK K q f = fun x =>
      ∫ t : ℝ, f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
        carlesonKernelK K (x - t)) := funext (carlesonOpK_def K q f)
  rw [heq]
  exact (hjoint.integral_prod_right (ν := (volume : Measure ℝ))).measurable

lemma aemeasurable_safeCarlesonMax_of_memLp (K : ℕ) (Q : Finset ℚ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → ℂ} (hf : MemLp f p volume) :
    AEMeasurable (safeCarlesonMax K Q f) volume := by
  let f' : ℝ → ℂ := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_meas : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq : safeCarlesonMax K Q f = fun x => ⨆ q ∈ Q, ‖carlesonOpK K (q : ℝ) f' x‖ₑ := by
    ext x
    rw [safeCarlesonMax_congr_ae K Q hfg x,
      safeCarlesonMax_eq_iSup_of_memLp K Q hp (hf.ae_eq hfg) x]
  rw [heq]
  exact (Measurable.iSup fun q : ℚ => Measurable.iSup fun _ : q ∈ Q =>
    (measurable_carlesonOpK_of_measurable K (q : ℝ) hf'_meas).eNorm).aemeasurable

/-! ### 3. Restricted Weak-Type for `safeCarlesonMax` -/

private def pickFreq (K : ℕ) (f : ℝ → ℂ) (r : ℝ) : List ℚ → ℝ → ℝ
  | [], _ => 0
  | q :: qs, x => if r < ‖carlesonOpK K (q : ℝ) f x‖ then (q : ℝ) else pickFreq K f r qs x

private lemma measurable_pickFreq (K : ℕ) {f : ℝ → ℂ} (hf : Integrable f volume) (r : ℝ) :
    ∀ qs : List ℚ, Measurable (pickFreq K f r qs)
  | [] => measurable_const
  | q :: qs => by
    have hset : MeasurableSet {x : ℝ | r < ‖carlesonOpK K (q : ℝ) f x‖} :=
      measurableSet_lt measurable_const (continuous_carlesonOpK K (q : ℝ) hf).norm.measurable
    exact Measurable.ite hset measurable_const (measurable_pickFreq K hf r qs)

private lemma bounded_pickFreq (K : ℕ) (f : ℝ → ℂ) (r : ℝ) :
    ∀ qs : List ℚ, ∃ B : ℝ, ∀ x : ℝ, |pickFreq K f r qs x| ≤ B
  | [] => ⟨0, fun _ => by simp [pickFreq]⟩
  | q :: qs => by
    obtain ⟨B, hB⟩ := bounded_pickFreq K f r qs
    refine ⟨max |(q : ℝ)| B, fun x => ?_⟩
    rw [pickFreq]
    split_ifs
    · exact le_max_left _ _
    · exact (hB x).trans (le_max_right _ _)

private lemma measurable_carlesonOpK_pickFreq (K : ℕ) {f : ℝ → ℂ} (hf : Integrable f volume)
    (r : ℝ) : ∀ qs : List ℚ, Measurable (fun x => carlesonOpK K (pickFreq K f r qs x) f x)
  | [] => (continuous_carlesonOpK K 0 hf).measurable
  | q :: qs => by
    have hset : MeasurableSet {x : ℝ | r < ‖carlesonOpK K (q : ℝ) f x‖} :=
      measurableSet_lt measurable_const (continuous_carlesonOpK K (q : ℝ) hf).norm.measurable
    have heq : (fun x => carlesonOpK K (pickFreq K f r (q :: qs) x) f x) =
        fun x => if x ∈ {x : ℝ | r < ‖carlesonOpK K (q : ℝ) f x‖} then
          carlesonOpK K (q : ℝ) f x else carlesonOpK K (pickFreq K f r qs x) f x := by
      ext x; rw [pickFreq]; simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite hset (continuous_carlesonOpK K (q : ℝ) hf).measurable
      (measurable_carlesonOpK_pickFreq K hf r qs)

private lemma lt_norm_carlesonOpK_pickFreq (K : ℕ) (f : ℝ → ℂ) (r : ℝ) :
    ∀ (qs : List ℚ) (x : ℝ), (∃ q ∈ qs, r < ‖carlesonOpK K (q : ℝ) f x‖) →
      r < ‖carlesonOpK K (pickFreq K f r qs x) f x‖
  | [], _, ⟨_, hmem, _⟩ => by simp at hmem
  | q :: qs, x, ⟨q', hmem, hlt⟩ => by
    rw [pickFreq]
    split_ifs with h
    · exact h
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact absurd hlt h
      · exact lt_norm_carlesonOpK_pickFreq K f r qs x ⟨q', hmem', hlt⟩

private lemma safeCarlesonMax_restricted_weak_type_one {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2)
    (K : ℕ) (Q : Finset ℚ) {F : Set ℝ} (hF : MeasurableSet F) (hF_fin : volume F ≠ ⊤)
    {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_le : ∀ x, ‖f x‖ ≤ F.indicator (1 : ℝ → ℝ) x)
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r ^ p * volume {x | ENNReal.ofReal r < safeCarlesonMax K Q f x} ≤
      ENNReal.ofReal ((2 * carlesonFormConst p) ^ p) * volume F := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hf_int : Integrable f volume :=
    ((integrableOn_const (by simpa : volume F ≠ ⊤) :
      IntegrableOn (fun _ : ℝ => (1 : ℝ)) F volume).integrable_indicator hF).mono'
      hf_meas.aestronglyMeasurable (.of_forall hf_le)
  have hf_mem1 : MemLp f 1 volume := (memLp_one_iff_integrable).mpr hf_int
  let E : Set ℝ := {x : ℝ | ENNReal.ofReal r < safeCarlesonMax K Q f x}
  have hE_eq : E = ⋃ q ∈ Q, {x : ℝ | r < ‖carlesonOpK K (q : ℝ) f x‖} := by
    ext x
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion,
      safeCarlesonMax_eq_iSup_of_memLp K Q le_rfl hf_mem1 x, lt_iSup_iff]
    constructor
    · rintro ⟨q, hq, hlt⟩
      refine ⟨q, hq, ?_⟩
      by_contra hle
      push Not at hle
      rw [← ofReal_norm] at hlt
      exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle)
    · rintro ⟨q, hq, hlt⟩
      refine ⟨q, hq, ?_⟩
      rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (hr.trans hlt)]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact Finset.measurableSet_biUnion Q fun q _ =>
      measurableSet_lt measurable_const (continuous_carlesonOpK K (q : ℝ) hf_int).norm.measurable
  let N : ℝ → ℝ := pickFreq K f r Q.toList
  have hN_meas : Measurable N := measurable_pickFreq K hf_int r Q.toList
  have hN_bd : ∃ B : ℝ, ∀ x, |N x| ≤ B := bounded_pickFreq K f r Q.toList
  have hOp_meas : Measurable (fun x => carlesonOpK K (N x) f x) :=
    measurable_carlesonOpK_pickFreq K hf_int r Q.toList
  have hG_bound : ∀ R : ℕ,
      ENNReal.ofReal r ^ p * volume (E ∩ Set.Icc (-(R : ℝ)) (R : ℝ)) ≤
        ENNReal.ofReal ((2 * carlesonFormConst p) ^ p) * volume F := fun R => by
    let G : Set ℝ := E ∩ Set.Icc (-(R : ℝ)) (R : ℝ)
    have hG_meas : MeasurableSet G := hE_meas.inter measurableSet_Icc
    have hG_fin : volume G ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_right)
    by_cases hG0 : volume G = 0
    · change ENNReal.ofReal r ^ p * volume G ≤ _
      rw [hG0, mul_zero]; exact zero_le
    have hG_pos : 0 < volume.real G := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos hG0 hG_fin
    let G' : Set ℝ := goodSet F G
    have hG'_meas : MeasurableSet G' := measurableSet_goodSet hG_meas
    have hG'_fin : volume G' ≠ ⊤ :=
      ne_top_of_le_ne_top hG_fin (measure_mono (goodSet_subset F G))
    let g : ℝ → ℂ := G'.indicator (fun x =>
      let z := carlesonOpK K (N x) f x
      if z = 0 then 0 else z / (‖z‖ : ℂ))
    have hg_meas : Measurable g := by
      refine Measurable.indicator ?_ hG'_meas
      have hset0 : MeasurableSet {x : ℝ | carlesonOpK K (N x) f x = 0} :=
        measurableSet_eq_fun hOp_meas measurable_const
      exact Measurable.ite hset0 measurable_const
        (hOp_meas.div (Complex.continuous_ofReal.measurable.comp hOp_meas.norm))
    have hg_le : ∀ x, ‖g x‖ ≤ G'.indicator (1 : ℝ → ℝ) x := fun x => by
      dsimp only [g]
      by_cases hx : x ∈ G'
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        dsimp only [Pi.one_apply]
        split_ifs with h0
        · simp
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_pos_iff.mpr h0).ne']
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]
    have hform := norm_carlesonOpK_form_restricted_weak_type hp hp2 K hN_meas hN_bd
      hF hG_meas hF_fin hG_fin hf_meas hg_meas hf_le hg_le
    have hgt : ∀ x ∈ G', r < ‖carlesonOpK K (N x) f x‖ := fun x hx => by
      have hxE : x ∈ E := (goodSet_subset F G hx).1
      rw [hE_eq, Set.mem_iUnion₂] at hxE
      rcases hxE with ⟨q, hq, hlt⟩
      exact lt_norm_carlesonOpK_pickFreq K f r Q.toList x ⟨q, Finset.mem_toList.mpr hq, hlt⟩
    have hprod_eq : ∀ x : ℝ, carlesonOpK K (N x) f x * star (g x) =
        G'.indicator (fun x => (‖carlesonOpK K (N x) f x‖ : ℂ)) x := fun x => by
      dsimp only [g]
      by_cases hx : x ∈ G'
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        have hz_pos : 0 < ‖carlesonOpK K (N x) f x‖ := hr.trans (hgt x hx)
        have hz_ne : carlesonOpK K (N x) f x ≠ 0 := norm_pos_iff.mp hz_pos
        simp only [hz_ne, ↓reduceIte]
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal,
          mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
          sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, star_zero, mul_zero]
    have hOp_bd : ∀ x : ℝ, ‖carlesonOpK K (N x) f x‖ ≤
        (∫ t : ℝ, ‖f t‖) * carlesonKernelConst K := fun x => by
      rw [carlesonOpK_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        (hf_int.norm.mul_const (carlesonKernelConst K)) (.of_forall fun t => ?_)
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_carlesonKernelK_le K _).trans
          (mul_le_of_le_one_right (carlesonKernelConst_pos K).le (bumpWeight_le_one 2 0 0 _)))
        (norm_nonneg _)
    have hint_G' : IntegrableOn (fun x => ‖carlesonOpK K (N x) f x‖) G' volume := by
      refine (integrableOn_const (by simpa : volume G' ≠ ⊤) :
        IntegrableOn (fun _ : ℝ => (∫ t : ℝ, ‖f t‖) * carlesonKernelConst K) G' volume).mono'
        hOp_meas.norm.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hOp_bd x
    have hnorm_eq : ‖∫ x : ℝ, carlesonOpK K (N x) f x * star (g x)‖ =
        ∫ x in G', ‖carlesonOpK K (N x) f x‖ := by
      simp_rw [hprod_eq]
      rw [MeasureTheory.integral_indicator hG'_meas]
      have hcast := Complex.ofRealCLM.integral_comp_comm hint_G'
      change ‖∫ x in G', Complex.ofRealCLM ‖carlesonOpK K (N x) f x‖‖ = _
      rw [hcast]
      change ‖((∫ x in G', ‖carlesonOpK K (N x) f x‖ : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real,
        Real.norm_of_nonneg (setIntegral_nonneg hG'_meas fun x _ => norm_nonneg _)]
    have hlow : r * (volume.real G / 2) ≤ ∫ x in G', ‖carlesonOpK K (N x) f x‖ := by
      calc r * (volume.real G / 2)
          ≤ r * volume.real G' :=
            mul_le_mul_of_nonneg_left (half_volume_real_le_goodSet hF hF_fin hG_fin) hr.le
        _ = ∫ _x in G', r := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in G', ‖carlesonOpK K (N x) f x‖ :=
            setIntegral_mono_on (integrableOn_const (by simpa : volume G' ≠ ⊤))
              hint_G' hG'_meas fun x hx => (hgt x hx).le
    rw [hnorm_eq] at hform
    have hcomb : r * (volume.real G / 2) ≤
        carlesonFormConst p * (volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p) :=
      hlow.trans hform
    have hG_split : volume.real G = (volume.real G) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p) := by
      rw [← Real.rpow_add hG_pos, add_sub_cancel, Real.rpow_one]
    have hG_pow_pos : 0 < (volume.real G) ^ (1 - 1 / p) := Real.rpow_pos_of_pos hG_pos _
    have hstep1 : r * (volume.real G) ^ (1 / p) ≤
        (2 * carlesonFormConst p) * (volume.real F) ^ (1 / p) := by
      have hmul : r * (volume.real G) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p) ≤
          (2 * carlesonFormConst p) * (volume.real F) ^ (1 / p) *
            (volume.real G) ^ (1 - 1 / p) := by
        have : r * (volume.real G) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p) =
            2 * (r * (volume.real G / 2)) := by
          rw [mul_assoc, ← hG_split]; ring
        rw [this]
        linarith
      exact le_of_mul_le_mul_right hmul hG_pow_pos
    have hstep2 : r ^ p * volume.real G ≤ (2 * carlesonFormConst p) ^ p * volume.real F := by
      have hG_nn : 0 ≤ volume.real G := ENNReal.toReal_nonneg
      have hF_nn : 0 ≤ volume.real F := ENNReal.toReal_nonneg
      have hpow := Real.rpow_le_rpow (by positivity) hstep1 hp_pos.le
      rw [Real.mul_rpow hr.le (Real.rpow_nonneg hG_nn _),
        Real.mul_rpow (by positivity [carlesonFormConst_pos hp hp2])
          (Real.rpow_nonneg hF_nn _),
        ← Real.rpow_mul hG_nn, ← Real.rpow_mul hF_nn,
        one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at hpow
      exact hpow
    have hreal_enn : ENNReal.ofReal (r ^ p * volume.real G) ≤
        ENNReal.ofReal ((2 * carlesonFormConst p) ^ p * volume.real F) :=
      ENNReal.ofReal_le_ofReal hstep2
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity [carlesonFormConst_pos hp hp2]) _),
      ← ENNReal.ofReal_rpow_of_pos hr, Measure.real_def, Measure.real_def,
      ENNReal.ofReal_toReal hG_fin, ENNReal.ofReal_toReal hF_fin] at hreal_enn
    exact hreal_enn
  have hE_union : E = ⋃ R : ℕ, (E ∩ Set.Icc (-(R : ℝ)) (R : ℝ)) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · intro hx
      refine ⟨Nat.ceil |x|, hx, ?_⟩
      have hceil : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil |x|
      exact abs_le.mp hceil
    · rintro ⟨_, hx, _⟩; exact hx
  have hmono : Monotone (fun R : ℕ => E ∩ Set.Icc (-(R : ℝ)) (R : ℝ)) := fun R₁ R₂ hR x hx =>
    ⟨hx.1, by
      have hcast : (R₁ : ℝ) ≤ (R₂ : ℝ) := Nat.cast_le.mpr hR
      exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  change ENNReal.ofReal r ^ p * volume E ≤ _
  rw [hE_union, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le hG_bound

lemma safeCarlesonMax_restricted_weak_type {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2)
    (K : ℕ) (Q : Finset ℚ) {F : Set ℝ} (hF : MeasurableSet F) (hF_fin : volume F ≠ ⊤)
    {lam : ℝ} (hlam : 0 ≤ lam) {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_le : ∀ x, ‖f x‖ ≤ lam * F.indicator (1 : ℝ → ℝ) x)
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r ^ p * volume {x | ENNReal.ofReal r < safeCarlesonMax K Q f x} ≤
      ENNReal.ofReal ((2 * carlesonFormConst p) ^ p) * ENNReal.ofReal lam ^ p * volume F := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hf0 : f = 0 := by
      ext x
      have hx := hf_le x
      rw [zero_mul] at hx
      exact norm_le_zero_iff.mp hx
    rw [hf0]
    have hempty : {x : ℝ | ENNReal.ofReal r < safeCarlesonMax K Q 0 x} = ∅ := by
      ext x; simp [safeCarlesonMax_zero]
    rw [hempty, measure_empty, mul_zero]
    exact zero_le
  let f₁ : ℝ → ℂ := fun t => ((lam⁻¹ : ℝ) : ℂ) * f t
  have hf₁_meas : Measurable f₁ := measurable_const.mul hf_meas
  have hf₁_le : ∀ x, ‖f₁ x‖ ≤ F.indicator (1 : ℝ → ℝ) x := fun x => by
    dsimp only [f₁]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
    calc lam⁻¹ * ‖f x‖ ≤ lam⁻¹ * (lam * F.indicator (1 : ℝ → ℝ) x) :=
          mul_le_mul_of_nonneg_left (hf_le x) (inv_nonneg.mpr hlam_pos.le)
      _ = F.indicator (1 : ℝ → ℝ) x := by field_simp [hlam_pos.ne']
  have hscale : ∀ x, safeCarlesonMax K Q f x = ENNReal.ofReal lam * safeCarlesonMax K Q f₁ x :=
    fun x => by
      have hf_eq : f = fun t => ((lam : ℝ) : ℂ) * f₁ t := by
        ext t; dsimp only [f₁]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hlam_pos.ne',
          Complex.ofReal_one, one_mul]
      conv_lhs => rw [hf_eq]
      rw [safeCarlesonMax_const_mul K Q (Complex.ofReal_ne_zero.mpr hlam_pos.ne'),
        ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
  have hset_eq : {x | ENNReal.ofReal r < safeCarlesonMax K Q f x} =
      {x | ENNReal.ofReal (r / lam) < safeCarlesonMax K Q f₁ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, hscale x]
    have hrl : ENNReal.ofReal r = ENNReal.ofReal lam * ENNReal.ofReal (r / lam) := by
      rw [← ENNReal.ofReal_mul hlam_pos.le, mul_div_cancel₀ _ hlam_pos.ne']
    rw [hrl, ← not_le, ← not_le,
      ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hlam_pos).ne' ENNReal.ofReal_ne_top]
  rw [hset_eq]
  have hbd := safeCarlesonMax_restricted_weak_type_one hp hp2 K Q hF hF_fin hf₁_meas hf₁_le
    (div_pos hr hlam_pos)
  have hr_split : ENNReal.ofReal r ^ p = ENNReal.ofReal lam ^ p * ENNReal.ofReal (r / lam) ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.ofReal_mul hlam_pos.le,
      mul_div_cancel₀ _ hlam_pos.ne']
  calc ENNReal.ofReal r ^ p * volume {x | ENNReal.ofReal (r / lam) < safeCarlesonMax K Q f₁ x}
      = ENNReal.ofReal lam ^ p *
          (ENNReal.ofReal (r / lam) ^ p *
            volume {x | ENNReal.ofReal (r / lam) < safeCarlesonMax K Q f₁ x}) := by
        rw [hr_split, mul_assoc]
    _ ≤ ENNReal.ofReal lam ^ p *
          (ENNReal.ofReal ((2 * carlesonFormConst p) ^ p) * volume F) :=
        mul_le_mul_right hbd _
    _ = ENNReal.ofReal ((2 * carlesonFormConst p) ^ p) * ENNReal.ofReal lam ^ p * volume F := by
        ring

/-! ### 4. Weak-Type `(q, q)` for All `1 < q` via Dyadic Shell Decomposition -/

private def weakConst (q : ℝ) : ℝ :=
  let p₀ := (1 + min q 2) / 2
  let p₁ := max q 2 + 1
  let C₀ := 2 * carlesonFormConst p₀
  let C₁ := 2 * carlesonFormConst p₁
  let ε₀ := (q - p₀) / (2 * p₀)
  let ε₁ := (p₁ - q) / (2 * p₁)
  let s₀ := (2 : ℝ) ^ (-ε₀)
  let s₁ := (2 : ℝ) ^ (-ε₁)
  let c₀ := (1 - s₀) / 3
  let c₁ := (1 - s₁) / 3
  let ρ₀ := (2 : ℝ) ^ (-(q - p₀) / 2)
  let ρ₁ := (2 : ℝ) ^ (-(p₁ - q) / 2)
  (C₀ * 2 / c₀) ^ p₀ * (1 - ρ₀)⁻¹ + (C₁ / c₁) ^ p₁ * (2 : ℝ) ^ q * (1 - ρ₁)⁻¹

private lemma weakConst_pos {q : ℝ} (hq : 1 < q) : 0 < weakConst q := by
  dsimp only [weakConst]
  let p₀ := (1 + min q 2) / 2
  let p₁ := max q 2 + 1
  have hp₀_gt : 1 < p₀ := by
    have : 1 < min q 2 := lt_min hq (by norm_num)
    dsimp only [p₀]; linarith
  have hp₀_lt : p₀ < q := by
    have h1 : 1 < min q 2 := lt_min hq (by norm_num)
    have h2 : min q 2 ≤ q := min_le_left q 2
    dsimp only [p₀]; linarith
  have hp₀_ne2 : p₀ ≠ 2 := by
    have h1 : min q 2 ≤ 2 := min_le_right q 2
    dsimp only [p₀]; linarith
  have hp₁_gt_q : q < p₁ := by
    have : q ≤ max q 2 := le_max_left q 2
    dsimp only [p₁]; linarith
  have hp₁_gt : 1 < p₁ := hq.trans hp₁_gt_q
  have hp₁_ne2 : p₁ ≠ 2 := by
    have : 2 ≤ max q 2 := le_max_right q 2
    dsimp only [p₁]; linarith
  have hC₀ : 0 < 2 * carlesonFormConst p₀ := by linarith [carlesonFormConst_pos hp₀_gt hp₀_ne2]
  have hC₁ : 0 < 2 * carlesonFormConst p₁ := by linarith [carlesonFormConst_pos hp₁_gt hp₁_ne2]
  have hε₀ : 0 < (q - p₀) / (2 * p₀) := by positivity
  have hε₁ : 0 < (p₁ - q) / (2 * p₁) := by positivity
  have hs₀ : (2 : ℝ) ^ (-((q - p₀) / (2 * p₀))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hε₀)
  have hs₁ : (2 : ℝ) ^ (-((p₁ - q) / (2 * p₁))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hε₁)
  have hρ₀ : (2 : ℝ) ^ (-(q - p₀) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hρ₁ : (2 : ℝ) ^ (-(p₁ - q) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc₀ : 0 < (1 - (2 : ℝ) ^ (-((q - p₀) / (2 * p₀)))) / 3 := by linarith
  have hc₁ : 0 < (1 - (2 : ℝ) ^ (-((p₁ - q) / (2 * p₁)))) / 3 := by linarith
  have h1ρ₀ : 0 < 1 - (2 : ℝ) ^ (-(q - p₀) / 2) := sub_pos.mpr hρ₀
  have h1ρ₁ : 0 < 1 - (2 : ℝ) ^ (-(p₁ - q) / 2) := sub_pos.mpr hρ₁
  positivity

private lemma upper_shell_sum_eq (g : ℝ → ℂ) (r₀ : ℝ) (M : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range M,
      ({y : ℝ | (2 : ℝ) ^ k * r₀ < ‖g y‖ ∧ ‖g y‖ ≤ (2 : ℝ) ^ (k + 1) * r₀}).indicator g x) =
      ({y : ℝ | r₀ < ‖g y‖ ∧ ‖g y‖ ≤ (2 : ℝ) ^ M * r₀}).indicator g x := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]
    symm
    refine Set.indicator_of_notMem ?_ _
    intro h; exact (not_lt.mpr h.2) h.1
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : r₀ < ‖g x‖ ∧ ‖g x‖ ≤ (2 : ℝ) ^ M * r₀
    · have h2 : ¬ ((2 : ℝ) ^ M * r₀ < ‖g x‖ ∧ ‖g x‖ ≤ (2 : ℝ) ^ (M + 1) * r₀) := fun h =>
        (not_lt.mpr h1.2) h.1
      have h3 : r₀ < ‖g x‖ ∧ ‖g x‖ ≤ (2 : ℝ) ^ (M + 1) * r₀ := by
        refine ⟨h1.1, h1.2.trans ?_⟩
        have hr0 : 0 ≤ r₀ := by
          have := norm_nonneg (g x)
          by_contra hneg; push Not at hneg
          have : (2 : ℝ) ^ M * r₀ < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
          linarith [h1.2]
        have h2M : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (M + 1) := by
          rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
        exact mul_le_mul_of_nonneg_right h2M hr0
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3, add_zero]
    · by_cases h2 : (2 : ℝ) ^ M * r₀ < ‖g x‖ ∧ ‖g x‖ ≤ (2 : ℝ) ^ (M + 1) * r₀
      · have h3 : r₀ < ‖g x‖ ∧ ‖g x‖ ≤ (2 : ℝ) ^ (M + 1) * r₀ := by
          refine ⟨?_, h2.2⟩
          by_cases hr0 : 0 ≤ r₀
          · have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
            have : r₀ ≤ (2 : ℝ) ^ M * r₀ := by nlinarith
            exact lt_of_le_of_lt this h2.1
          · push Not at hr0; exact lt_of_lt_of_le hr0 (norm_nonneg _)
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3, zero_add]
      · have h3 : ¬ (r₀ < ‖g x‖ ∧ ‖g x‖ ≤ (2 : ℝ) ^ (M + 1) * r₀) := fun h => by
          by_cases hle : ‖g x‖ ≤ (2 : ℝ) ^ M * r₀
          · exact h1 ⟨h.1, hle⟩
          · exact h2 ⟨lt_of_not_ge hle, h.2⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem h3, add_zero]

private lemma lower_shell_sum_eq (g : ℝ → ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) (M : ℕ) (x : ℝ) :
    (∑ m ∈ Finset.range M,
      ({y : ℝ | (2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀ < ‖g y‖ ∧
        ‖g y‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) * r₀}).indicator g x) =
      ({y : ℝ | (2 : ℝ) ^ (-(M : ℤ)) * r₀ < ‖g y‖ ∧ ‖g y‖ ≤ r₀}).indicator g x := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, neg_zero, zpow_zero, one_mul]
    symm
    refine Set.indicator_of_notMem ?_ _
    intro h; exact (not_lt.mpr h.2) h.1
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow_le : (2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) * r₀ ≤ (2 : ℝ) ^ (-(M : ℤ)) * r₀ := by
      refine mul_le_mul_of_nonneg_right ?_ hr₀.le
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hcast : (-((M + 1 : ℕ) : ℤ)) = -((M : ℤ) + 1) := by omega
    rw [hcast] at hpow_le ⊢
    by_cases h1 : (2 : ℝ) ^ (-(M : ℤ)) * r₀ < ‖g x‖ ∧ ‖g x‖ ≤ r₀
    · have h2 : ¬ ((2 : ℝ) ^ (-((M : ℤ) + 1)) * r₀ < ‖g x‖ ∧
          ‖g x‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) * r₀) := fun h => (not_lt.mpr h.2) h1.1
      have h3 : (2 : ℝ) ^ (-((M : ℤ) + 1)) * r₀ < ‖g x‖ ∧ ‖g x‖ ≤ r₀ :=
        ⟨lt_of_le_of_lt hpow_le h1.1, h1.2⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3, add_zero]
    · by_cases h2 : (2 : ℝ) ^ (-((M : ℤ) + 1)) * r₀ < ‖g x‖ ∧
          ‖g x‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) * r₀
      · have hle1 : (2 : ℝ) ^ (-(M : ℤ)) ≤ 1 :=
          zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        have h3 : (2 : ℝ) ^ (-((M : ℤ) + 1)) * r₀ < ‖g x‖ ∧ ‖g x‖ ≤ r₀ :=
          ⟨h2.1, h2.2.trans (by nlinarith)⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3, zero_add]
      · have h3 : ¬ ((2 : ℝ) ^ (-((M : ℤ) + 1)) * r₀ < ‖g x‖ ∧ ‖g x‖ ≤ r₀) := fun h => by
          by_cases hle : ‖g x‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) * r₀
          · exact h2 ⟨h.1, hle⟩
          · exact h1 ⟨lt_of_not_ge hle, h.2⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem h3, add_zero]

private lemma safeCarlesonMax_weak_type {q : ℝ} (hq : 1 < q) (K : ℕ) (Q : Finset ℚ)
    {g : ℝ → ℂ} (hg : AEMeasurable g volume) (r : ℝ≥0∞) :
    r ^ q * volume {x | r < safeCarlesonMax K Q g x} ≤
      ENNReal.ofReal (weakConst q) * ∫⁻ x : ℝ, ‖g x‖ₑ ^ q := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hwc_pos : 0 < weakConst q := weakConst_pos hq
  by_cases hr0 : r = 0
  · rw [hr0, ENNReal.zero_rpow_of_pos hq_pos, zero_mul]; exact zero_le
  by_cases hrtop : r = ⊤
  · rw [hrtop]
    have hempty : {x : ℝ | (⊤ : ℝ≥0∞) < safeCarlesonMax K Q g x} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty, mul_zero]; exact zero_le
  by_cases hItop : (∫⁻ x : ℝ, ‖g x‖ₑ ^ q) = ⊤
  · rw [hItop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hwc_pos).ne']; exact le_top
  set r₀ : ℝ := r.toReal
  have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos hr0 hrtop
  have hr_eq : r = ENNReal.ofReal r₀ := (ENNReal.ofReal_toReal hrtop).symm
  let g' : ℝ → ℂ := hg.mk g
  have hgg' : g =ᵐ[volume] g' := hg.ae_eq_mk
  have hg'_meas : Measurable g' := hg.measurable_mk
  have hmax_eq : ∀ x, safeCarlesonMax K Q g x = safeCarlesonMax K Q g' x :=
    fun x => safeCarlesonMax_congr_ae K Q hgg' x
  have hI_eq : (∫⁻ x : ℝ, ‖g x‖ₑ ^ q) = ∫⁻ x : ℝ, ‖g' x‖ₑ ^ q := by
    refine lintegral_congr_ae ?_
    filter_upwards [hgg'] with x hx; rw [hx]
  simp_rw [hmax_eq]
  rw [hI_eq] at hItop ⊢
  rw [hr_eq]
  set I : ℝ≥0∞ := ∫⁻ x : ℝ, ‖g' x‖ₑ ^ q
  -- Parameters matching `weakConst q`
  let p₀ : ℝ := (1 + min q 2) / 2
  let p₁ : ℝ := max q 2 + 1
  let C₀ : ℝ := 2 * carlesonFormConst p₀
  let C₁ : ℝ := 2 * carlesonFormConst p₁
  let ε₀ : ℝ := (q - p₀) / (2 * p₀)
  let ε₁ : ℝ := (p₁ - q) / (2 * p₁)
  let s₀ : ℝ := (2 : ℝ) ^ (-ε₀)
  let s₁ : ℝ := (2 : ℝ) ^ (-ε₁)
  let c₀ : ℝ := (1 - s₀) / 3
  let c₁ : ℝ := (1 - s₁) / 3
  let ρ₀ : ℝ := (2 : ℝ) ^ (-(q - p₀) / 2)
  let ρ₁ : ℝ := (2 : ℝ) ^ (-(p₁ - q) / 2)
  have hp₀_gt : 1 < p₀ := by
    have : 1 < min q 2 := lt_min hq (by norm_num); dsimp only [p₀]; linarith
  have hp₀_lt : p₀ < q := by
    have h1 : 1 < min q 2 := lt_min hq (by norm_num)
    have h2 : min q 2 ≤ q := min_le_left q 2; dsimp only [p₀]; linarith
  have hp₀_ne2 : p₀ ≠ 2 := by
    have : min q 2 ≤ 2 := min_le_right q 2; dsimp only [p₀]; linarith
  have hp₀_pos : 0 < p₀ := lt_trans zero_lt_one hp₀_gt
  have hp₁_gt_q : q < p₁ := by
    have : q ≤ max q 2 := le_max_left q 2; dsimp only [p₁]; linarith
  have hp₁_gt : 1 < p₁ := hq.trans hp₁_gt_q
  have hp₁_ne2 : p₁ ≠ 2 := by
    have : 2 ≤ max q 2 := le_max_right q 2; dsimp only [p₁]; linarith
  have hp₁_pos : 0 < p₁ := lt_trans zero_lt_one hp₁_gt
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]; linarith [carlesonFormConst_pos hp₀_gt hp₀_ne2]
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]; linarith [carlesonFormConst_pos hp₁_gt hp₁_ne2]
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₁_pos : 0 < ε₁ := by positivity
  have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos two_pos _
  have hs₁_pos : 0 < s₁ := Real.rpow_pos_of_pos two_pos _
  have hs₀_lt1 : s₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hε₀_pos)
  have hs₁_lt1 : s₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hε₁_pos)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; linarith
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; linarith
  have hρ₀_nn : 0 ≤ ρ₀ := Real.rpow_nonneg zero_le_two _
  have hρ₁_nn : 0 ≤ ρ₁ := Real.rpow_nonneg zero_le_two _
  have hρ₀_lt1 : ρ₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hρ₁_lt1 : ρ₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  -- Dyadic shells
  let U : ℕ → Set ℝ := fun k =>
    {x : ℝ | (2 : ℝ) ^ k * r₀ < ‖g' x‖ ∧ ‖g' x‖ ≤ (2 : ℝ) ^ (k + 1) * r₀}
  let L : ℕ → Set ℝ := fun m =>
    {x : ℝ | (2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀ < ‖g' x‖ ∧ ‖g' x‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) * r₀}
  let S : ℕ → Set ℝ := fun M =>
    {x : ℝ | (2 : ℝ) ^ (-(M : ℤ)) * r₀ < ‖g' x‖ ∧ ‖g' x‖ ≤ (2 : ℝ) ^ M * r₀}
  have hU_meas : ∀ k, MeasurableSet (U k) := fun k =>
    (measurableSet_lt measurable_const hg'_meas.norm).inter
      (measurableSet_le hg'_meas.norm measurable_const)
  have hL_meas : ∀ m, MeasurableSet (L m) := fun m =>
    (measurableSet_lt measurable_const hg'_meas.norm).inter
      (measurableSet_le hg'_meas.norm measurable_const)
  have hS_meas : ∀ M, MeasurableSet (S M) := fun M =>
    (measurableSet_lt measurable_const hg'_meas.norm).inter
      (measurableSet_le hg'_meas.norm measurable_const)
  -- Chebyshev volume bounds on shells
  have hU_vol : ∀ k : ℕ,
      volume (U k) ≤ ENNReal.ofReal (((2 : ℝ) ^ k * r₀) ^ (-q)) * I := fun k => by
    have hpos : 0 < (2 : ℝ) ^ k * r₀ := by positivity
    have hcheb : ENNReal.ofReal ((2 : ℝ) ^ k * r₀) ^ q * volume (U k) ≤ I := by
      calc ENNReal.ofReal ((2 : ℝ) ^ k * r₀) ^ q * volume (U k)
          = ∫⁻ _x in U k, ENNReal.ofReal ((2 : ℝ) ^ k * r₀) ^ q := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in U k, ‖g' x‖ₑ ^ q := by
            refine setLIntegral_mono' (hU_meas k) fun x hx => ?_
            refine ENNReal.rpow_le_rpow ?_ hq_pos.le
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal hx.1.le
        _ ≤ I := setLIntegral_le_lintegral _ _
    have hne0 : ENNReal.ofReal ((2 : ℝ) ^ k * r₀) ^ q ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hpos) ENNReal.ofReal_ne_top).ne'
    have hnetop : ENNReal.ofReal ((2 : ℝ) ^ k * r₀) ^ q ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top
    rw [← ENNReal.mul_le_mul_iff_right hne0 hnetop, ← mul_assoc]
    have hcancel : ENNReal.ofReal ((2 : ℝ) ^ k * r₀) ^ q *
        ENNReal.ofReal (((2 : ℝ) ^ k * r₀) ^ (-q)) = 1 := by
      rw [ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _),
        ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    rw [hcancel, one_mul]
    exact hcheb
  have hL_vol : ∀ m : ℕ,
      volume (L m) ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀) ^ (-q)) * I := fun m => by
    have hpos : 0 < (2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀ := mul_pos (two_zpow_pos _) hr₀_pos
    have hcheb : ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀) ^ q * volume (L m) ≤ I := by
      calc ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀) ^ q * volume (L m)
          = ∫⁻ _x in L m, ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀) ^ q := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in L m, ‖g' x‖ₑ ^ q := by
            refine setLIntegral_mono' (hL_meas m) fun x hx => ?_
            refine ENNReal.rpow_le_rpow ?_ hq_pos.le
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal hx.1.le
        _ ≤ I := setLIntegral_le_lintegral _ _
    have hne0 : ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀) ^ q ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hpos) ENNReal.ofReal_ne_top).ne'
    have hnetop : ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀) ^ q ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top
    rw [← ENNReal.mul_le_mul_iff_right hne0 hnetop, ← mul_assoc]
    have hcancel : ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀) ^ q *
        ENNReal.ofReal (((2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀) ^ (-q)) = 1 := by
      rw [ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _),
        ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    rw [hcancel, one_mul]
    exact hcheb
  -- Tail vanishes in L^q as M → ∞, so we can pick M making tail maximal operator ≤ r₀ / 3
  have htail_exists : ∃ M : ℕ, ∀ x : ℝ,
      safeCarlesonMax K Q ((S M)ᶜ.indicator g') x ≤ ENNReal.ofReal (r₀ / 3) := by
    have hdom_tendsto :
        Tendsto (fun M : ℕ => ∫⁻ x : ℝ, ‖(S M)ᶜ.indicator g' x‖ₑ ^ q) atTop (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) = ∫⁻ _x : ℝ, (0 : ℝ≥0∞) := by simp
      rw [h0]
      refine tendsto_lintegral_of_dominated_convergence (fun x => ‖g' x‖ₑ ^ q)
        (fun M => (hg'_meas.indicator (hS_meas M).compl).eNorm.pow_const q)
        (fun M => .of_forall fun x => by
          dsimp only
          by_cases hx : x ∈ (S M)ᶜ
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
            exact zero_le)
        hItop (.of_forall fun x => ?_)
      by_cases hgx : g' x = 0
      · have hzero : ∀ M : ℕ, ‖(S M)ᶜ.indicator g' x‖ₑ ^ q = 0 := fun M => by
          by_cases hx : x ∈ (S M)ᶜ
          · rw [Set.indicator_of_mem hx, hgx, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
          · rw [Set.indicator_of_notMem hx, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
        simp_rw [hzero]; exact tendsto_const_nhds
      · have hpos_gx : 0 < ‖g' x‖ := norm_pos_iff.mpr hgx
        obtain ⟨M₁, hM₁⟩ := exists_nat_gt (‖g' x‖ / r₀)
        obtain ⟨M₂, hM₂⟩ := exists_nat_gt (r₀ / ‖g' x‖)
        refine tendsto_atTop_of_eventually_const (i₀ := max M₁ M₂) fun M hM => ?_
        have hM_ge1 : (M₁ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hM)
        have hM_ge2 : (M₂ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hM)
        have h2M_ge : (M : ℝ) ≤ (2 : ℝ) ^ M := by
          have := Nat.lt_two_pow_self (n := M); exact_mod_cast this.le
        have hhi : ‖g' x‖ ≤ (2 : ℝ) ^ M * r₀ := by
          have : ‖g' x‖ / r₀ ≤ (2 : ℝ) ^ M := by linarith
          exact (div_le_iff₀ hr₀_pos).mp this
        have hlo : (2 : ℝ) ^ (-(M : ℤ)) * r₀ < ‖g' x‖ := by
          have h2M_gt : r₀ / ‖g' x‖ < (2 : ℝ) ^ M := by linarith
          have hinv : (2 : ℝ) ^ (-(M : ℤ)) = ((2 : ℝ) ^ M)⁻¹ := by
            rw [zpow_neg, zpow_natCast]
          rw [hinv, inv_mul_lt_iff₀ (pow_pos two_pos M)]
          have := (div_lt_iff₀ hpos_gx).mp h2M_gt
          linarith
        have hxS : x ∈ S M := ⟨hlo, hhi⟩
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxS), eNorm_zero,
          ENNReal.zero_rpow_of_pos hq_pos]
    have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q) := ⟨hq_ge1⟩
    have hconj_ge1 : 1 ≤ ENNReal.conjExponent (ENNReal.ofReal q) :=
      (ENNReal.HolderConjugate.conjExponent hq_ge1).symm.one_le
    set Cker : ℝ≥0∞ := eLpNorm (carlesonKernelK K) (ENNReal.conjExponent (ENNReal.ofReal q)) volume
    have hCker_ne : Cker ≠ ⊤ := (memLp_carlesonKernelK K hconj_ge1).eLpNorm_ne_top
    have heLp_tendsto : Tendsto (fun M : ℕ =>
        Cker * eLpNorm ((S M)ᶜ.indicator g') (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ =>
          eLpNorm ((S M)ᶜ.indicator g') (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
        have hrew : ∀ M : ℕ, eLpNorm ((S M)ᶜ.indicator g') (ENNReal.ofReal q) volume =
            (∫⁻ x : ℝ, ‖(S M)ᶜ.indicator g' x‖ₑ ^ q) ^ (1 / q) := fun M =>
          eLpNorm_ofReal_eq hq_pos (hg'_meas.indicator (hS_meas M).compl).aestronglyMeasurable
        simp_rw [hrew]
        simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos)] using
          ((ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0).comp hdom_tendsto
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h1 (Or.inr hCker_ne)
    have hlt_ev : ∀ᶠ M in atTop,
        Cker * eLpNorm ((S M)ᶜ.indicator g') (ENNReal.ofReal q) volume < ENNReal.ofReal (r₀ / 3) :=
      heLp_tendsto.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
    rcases hlt_ev.exists with ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    have hmem_tail : MemLp ((S M)ᶜ.indicator g') (ENNReal.ofReal q) volume :=
      memLp_of_lintegral_rpow_ne_top hq.le (hg'_meas.indicator (hS_meas M).compl).aemeasurable
        (ne_top_of_le_ne_top hItop (lintegral_mono fun y => by
          by_cases hy : y ∈ (S M)ᶜ
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
            exact zero_le))
    rw [safeCarlesonMax_eq_iSup_of_memLp K Q hq_ge1 hmem_tail x]
    refine iSup₂_le fun q' _ => ?_
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal
      (norm_carlesonOpK_le_eLpNorm K (q' : ℝ) hq_ge1 hmem_tail x)).trans ?_
    rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top hCker_ne hmem_tail.eLpNorm_ne_top)]
    exact hM.le
  rcases htail_exists with ⟨M, hM_tail⟩
  -- Pointwise decomposition of g'
  have hg'_decomp : g' = (fun x => ∑ k ∈ Finset.range M, (U k).indicator g' x) +
      ((fun x => ∑ m ∈ Finset.range M, (L m).indicator g' x) + (S M)ᶜ.indicator g') := by
    ext x
    simp only [Pi.add_apply]
    dsimp only [U, L]
    rw [upper_shell_sum_eq g' r₀ M x, lower_shell_sum_eq g' hr₀_pos M x]
    by_cases hxS : x ∈ S M
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxS), add_zero]
      by_cases hgt : r₀ < ‖g' x‖
      · have hU : x ∈ {y : ℝ | r₀ < ‖g' y‖ ∧ ‖g' y‖ ≤ (2 : ℝ) ^ M * r₀} := ⟨hgt, hxS.2⟩
        have hL : x ∉ {y : ℝ | (2 : ℝ) ^ (-(M : ℤ)) * r₀ < ‖g' y‖ ∧ ‖g' y‖ ≤ r₀} :=
          fun h => (not_lt.mpr h.2) hgt
        rw [Set.indicator_of_mem hU, Set.indicator_of_notMem hL, add_zero]
      · have hle : ‖g' x‖ ≤ r₀ := le_of_not_gt hgt
        have hU : x ∉ {y : ℝ | r₀ < ‖g' y‖ ∧ ‖g' y‖ ≤ (2 : ℝ) ^ M * r₀} := fun h => hgt h.1
        have hL : x ∈ {y : ℝ | (2 : ℝ) ^ (-(M : ℤ)) * r₀ < ‖g' y‖ ∧ ‖g' y‖ ≤ r₀} := ⟨hxS.1, hle⟩
        rw [Set.indicator_of_notMem hU, Set.indicator_of_mem hL, zero_add]
    · have hU : x ∉ {y : ℝ | r₀ < ‖g' y‖ ∧ ‖g' y‖ ≤ (2 : ℝ) ^ M * r₀} := fun h => by
        have hlo : (2 : ℝ) ^ (-(M : ℤ)) * r₀ ≤ r₀ := by
          have : (2 : ℝ) ^ (-(M : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          nlinarith
        exact hxS ⟨lt_of_le_of_lt hlo h.1, h.2⟩
      have hL : x ∉ {y : ℝ | (2 : ℝ) ^ (-(M : ℤ)) * r₀ < ‖g' y‖ ∧ ‖g' y‖ ≤ r₀} := fun h => by
        have hhi : r₀ ≤ (2 : ℝ) ^ M * r₀ := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
          nlinarith
        exact hxS ⟨h.1, h.2.trans hhi⟩
      rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hL,
        Set.indicator_of_mem (Set.mem_compl hxS), zero_add, zero_add]
  -- Subadditivity on the decomposition
  have hsub_union : {x | ENNReal.ofReal r₀ < safeCarlesonMax K Q g' x} ⊆
      (⋃ k ∈ Finset.range M,
        {x | ENNReal.ofReal (c₀ * s₀ ^ k * r₀) < safeCarlesonMax K Q ((U k).indicator g') x}) ∪
      (⋃ m ∈ Finset.range M,
        {x | ENNReal.ofReal (c₁ * s₁ ^ m * r₀) < safeCarlesonMax K Q ((L m).indicator g') x}) := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_lt] at hnot
    have hU_am : AEMeasurable (fun t => ∑ k ∈ Finset.range M, (U k).indicator g' t) volume :=
      aemeasurable_finset_sum_fun _ _ fun k _ => (hg'_meas.indicator (hU_meas k)).aemeasurable
    have hL_am : AEMeasurable (fun t => ∑ m ∈ Finset.range M, (L m).indicator g' t) volume :=
      aemeasurable_finset_sum_fun _ _ fun m _ => (hg'_meas.indicator (hL_meas m)).aemeasurable
    have hT_am : AEMeasurable ((S M)ᶜ.indicator g') volume :=
      (hg'_meas.indicator (hS_meas M).compl).aemeasurable
    have hle_max : safeCarlesonMax K Q g' x ≤
        (∑ k ∈ Finset.range M, ENNReal.ofReal (c₀ * s₀ ^ k * r₀)) +
        (∑ m ∈ Finset.range M, ENNReal.ofReal (c₁ * s₁ ^ m * r₀)) +
        ENNReal.ofReal (r₀ / 3) := by
      calc safeCarlesonMax K Q g' x
          ≤ safeCarlesonMax K Q (fun t => ∑ k ∈ Finset.range M, (U k).indicator g' t) x +
              safeCarlesonMax K Q
                ((fun t => ∑ m ∈ Finset.range M, (L m).indicator g' t) +
                  (S M)ᶜ.indicator g') x := by
            conv_lhs => rw [hg'_decomp]
            exact safeCarlesonMax_add_le K Q hU_am (hL_am.add hT_am) x
        _ ≤ safeCarlesonMax K Q (fun t => ∑ k ∈ Finset.range M, (U k).indicator g' t) x +
              (safeCarlesonMax K Q (fun t => ∑ m ∈ Finset.range M, (L m).indicator g' t) x +
                safeCarlesonMax K Q ((S M)ᶜ.indicator g') x) :=
            add_le_add_right (safeCarlesonMax_add_le K Q hL_am hT_am x) _
        _ ≤ (∑ k ∈ Finset.range M, safeCarlesonMax K Q ((U k).indicator g') x) +
              ((∑ m ∈ Finset.range M, safeCarlesonMax K Q ((L m).indicator g') x) +
                ENNReal.ofReal (r₀ / 3)) :=
            add_le_add
              (safeCarlesonMax_finset_sum_le K Q _ _
                (fun k _ => (hg'_meas.indicator (hU_meas k)).aemeasurable) x)
              (add_le_add
                (safeCarlesonMax_finset_sum_le K Q _ _
                  (fun m _ => (hg'_meas.indicator (hL_meas m)).aemeasurable) x)
                (hM_tail x))
        _ ≤ (∑ k ∈ Finset.range M, ENNReal.ofReal (c₀ * s₀ ^ k * r₀)) +
              ((∑ m ∈ Finset.range M, ENNReal.ofReal (c₁ * s₁ ^ m * r₀)) +
                ENNReal.ofReal (r₀ / 3)) :=
            add_le_add
              (Finset.sum_le_sum fun k hk => hnot.1 k hk)
              (add_le_add (Finset.sum_le_sum fun m hm => hnot.2 m hm) le_rfl)
        _ = _ := by rw [add_assoc]
    have hsum_le : (∑ k ∈ Finset.range M, ENNReal.ofReal (c₀ * s₀ ^ k * r₀)) +
        (∑ m ∈ Finset.range M, ENNReal.ofReal (c₁ * s₁ ^ m * r₀)) +
        ENNReal.ofReal (r₀ / 3) ≤ ENNReal.ofReal r₀ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
        ← ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity),
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => by positivity)
          (Finset.sum_nonneg fun m _ => by positivity),
        ← ENNReal.ofReal_add (add_nonneg (Finset.sum_nonneg fun k _ => by positivity)
          (Finset.sum_nonneg fun m _ => by positivity)) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ∑ k ∈ Finset.range M, c₀ * s₀ ^ k * r₀ ≤ r₀ / 3 := by
        calc ∑ k ∈ Finset.range M, c₀ * s₀ ^ k * r₀
            = c₀ * r₀ * ∑ k ∈ Finset.range M, s₀ ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ c₀ * r₀ * (1 - s₀)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (geom_sum_le_inv_one_sub hs₀_pos.le hs₀_lt1 M) (by positivity)
          _ = r₀ / 3 := by dsimp only [c₀]; field_simp [(sub_pos.mpr hs₀_lt1).ne']
      have h2 : ∑ m ∈ Finset.range M, c₁ * s₁ ^ m * r₀ ≤ r₀ / 3 := by
        calc ∑ m ∈ Finset.range M, c₁ * s₁ ^ m * r₀
            = c₁ * r₀ * ∑ m ∈ Finset.range M, s₁ ^ m := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          _ ≤ c₁ * r₀ * (1 - s₁)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (geom_sum_le_inv_one_sub hs₁_pos.le hs₁_lt1 M) (by positivity)
          _ = r₀ / 3 := by dsimp only [c₁]; field_simp [(sub_pos.mpr hs₁_lt1).ne']
      linarith
    exact (not_lt.mpr (hle_max.trans hsum_le)) hx
  -- Bound each upper shell k < M
  have hU_term : ∀ k ∈ Finset.range M,
      ENNReal.ofReal r₀ ^ q *
        volume {x | ENNReal.ofReal (c₀ * s₀ ^ k * r₀) <
          safeCarlesonMax K Q ((U k).indicator g') x} ≤
      ENNReal.ofReal ((C₀ * 2 / c₀) ^ p₀ * ρ₀ ^ k) * I := fun k _ => by
    have hUk_fin : volume (U k) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hItop) (hU_vol k)
    have hle_Uk : ∀ x, ‖(U k).indicator g' x‖ ≤
        ((2 : ℝ) ^ (k + 1) * r₀) * (U k).indicator (1 : ℝ → ℝ) x := fun x => by
      by_cases hx : x ∈ U k
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one]; exact hx.2
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero, mul_zero]
    have hrk_pos : 0 < c₀ * s₀ ^ k * r₀ := by positivity
    have hrwt := safeCarlesonMax_restricted_weak_type hp₀_gt hp₀_ne2 K Q (hU_meas k) hUk_fin
      (by positivity : 0 ≤ (2 : ℝ) ^ (k + 1) * r₀) (hg'_meas.indicator (hU_meas k)) hle_Uk hrk_pos
    have hne0 : ENNReal.ofReal (c₀ * s₀ ^ k * r₀) ^ p₀ ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hrk_pos) ENNReal.ofReal_ne_top).ne'
    have hnetop : ENNReal.ofReal (c₀ * s₀ ^ k * r₀) ^ p₀ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp₀_pos.le ENNReal.ofReal_ne_top
    have hvol_bd : volume {x | ENNReal.ofReal (c₀ * s₀ ^ k * r₀) <
        safeCarlesonMax K Q ((U k).indicator g') x} ≤
        ENNReal.ofReal (((C₀ * ((2 : ℝ) ^ (k + 1) * r₀)) / (c₀ * s₀ ^ k * r₀)) ^ p₀) *
          volume (U k) := by
      rw [← ENNReal.mul_le_mul_iff_right hne0 hnetop, ← mul_assoc]
      have hmul_eq : ENNReal.ofReal (c₀ * s₀ ^ k * r₀) ^ p₀ *
          ENNReal.ofReal (((C₀ * ((2 : ℝ) ^ (k + 1) * r₀)) / (c₀ * s₀ ^ k * r₀)) ^ p₀) =
          ENNReal.ofReal (C₀ ^ p₀) * ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * r₀) ^ p₀ := by
        rw [ENNReal.ofReal_rpow_of_pos hrk_pos,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hrk_pos.le _),
          ← Real.mul_rpow hrk_pos.le (by positivity),
          mul_div_cancel₀ _ hrk_pos.ne',
          Real.mul_rpow hC₀_pos.le (by positivity),
          ENNReal.ofReal_mul (Real.rpow_nonneg hC₀_pos.le _),
          ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (2 : ℝ) ^ (k + 1) * r₀)]
      rw [hmul_eq]
      exact hrwt
    have hscalar : r₀ ^ q *
        ((C₀ * ((2 : ℝ) ^ (k + 1) * r₀)) / (c₀ * s₀ ^ k * r₀)) ^ p₀ *
        ((2 : ℝ) ^ k * r₀) ^ (-q) = (C₀ * 2 / c₀) ^ p₀ * ρ₀ ^ k := by
      have hfrac : C₀ * ((2 : ℝ) ^ (k + 1) * r₀) / (c₀ * s₀ ^ k * r₀) =
          (C₀ * 2 / c₀) * ((2 : ℝ) ^ k / s₀ ^ k) := by
        rw [pow_succ]; field_simp [hc₀_pos.ne', hs₀_pos.ne', hr₀_pos.ne']
      rw [hfrac, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (pow_nonneg zero_le_two k) hr₀_pos.le]
      have hpow_2 : ((2 : ℝ) ^ k / s₀ ^ k) ^ p₀ * ((2 : ℝ) ^ k) ^ (-q) = ρ₀ ^ k := by
        have hbase : (2 : ℝ) ^ k / s₀ ^ k = (2 : ℝ) ^ ((k : ℝ) * (1 + ε₀)) := by
          rw [div_eq_mul_inv, show s₀ ^ k = (2 : ℝ) ^ (-ε₀ * (k : ℝ)) by
            rw [← Real.rpow_natCast s₀ k, ← Real.rpow_mul zero_le_two],
            ← Real.rpow_neg zero_le_two, neg_mul, neg_neg, ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_add two_pos]
          congr 1; ring
        rw [hbase, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
          ← Real.rpow_natCast ρ₀ k, ← Real.rpow_mul zero_le_two]
        congr 1
        dsimp only [ε₀]; field_simp [hp₀_pos.ne']; ring
      have hr0_cancel : r₀ ^ q * r₀ ^ (-q) = 1 := by
        rw [← Real.rpow_add hr₀_pos, add_neg_cancel, Real.rpow_zero]
      calc r₀ ^ q * ((C₀ * 2 / c₀) ^ p₀ * ((2 : ℝ) ^ k / s₀ ^ k) ^ p₀) *
              (((2 : ℝ) ^ k) ^ (-q) * r₀ ^ (-q))
          = (C₀ * 2 / c₀) ^ p₀ * (r₀ ^ q * r₀ ^ (-q)) *
              (((2 : ℝ) ^ k / s₀ ^ k) ^ p₀ * ((2 : ℝ) ^ k) ^ (-q)) := by ring
        _ = (C₀ * 2 / c₀) ^ p₀ * ρ₀ ^ k := by rw [hr0_cancel, mul_one, hpow_2]
    calc ENNReal.ofReal r₀ ^ q *
          volume {x | ENNReal.ofReal (c₀ * s₀ ^ k * r₀) <
            safeCarlesonMax K Q ((U k).indicator g') x}
        ≤ ENNReal.ofReal r₀ ^ q *
            (ENNReal.ofReal (((C₀ * ((2 : ℝ) ^ (k + 1) * r₀)) / (c₀ * s₀ ^ k * r₀)) ^ p₀) *
              (ENNReal.ofReal (((2 : ℝ) ^ k * r₀) ^ (-q)) * I)) :=
          mul_le_mul_right (hvol_bd.trans (mul_le_mul_right (hU_vol k) _)) _
      _ = ENNReal.ofReal (r₀ ^ q *
            ((C₀ * ((2 : ℝ) ^ (k + 1) * r₀)) / (c₀ * s₀ ^ k * r₀)) ^ p₀ *
            ((2 : ℝ) ^ k * r₀) ^ (-q)) * I := by
          rw [ENNReal.ofReal_rpow_of_pos hr₀_pos, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hr₀_pos.le _),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr₀_pos.le _) (by positivity))]
      _ = ENNReal.ofReal ((C₀ * 2 / c₀) ^ p₀ * ρ₀ ^ k) * I := by rw [hscalar]
  -- Bound each lower shell m < M
  have hL_term : ∀ m ∈ Finset.range M,
      ENNReal.ofReal r₀ ^ q *
        volume {x | ENNReal.ofReal (c₁ * s₁ ^ m * r₀) <
          safeCarlesonMax K Q ((L m).indicator g') x} ≤
      ENNReal.ofReal ((C₁ / c₁) ^ p₁ * (2 : ℝ) ^ q * ρ₁ ^ m) * I := fun m _ => by
    have hLm_fin : volume (L m) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hItop) (hL_vol m)
    have hlam_pos : 0 < (2 : ℝ) ^ (-(m : ℤ)) * r₀ := mul_pos (two_zpow_pos _) hr₀_pos
    have hle_Lm : ∀ x, ‖(L m).indicator g' x‖ ≤
        ((2 : ℝ) ^ (-(m : ℤ)) * r₀) * (L m).indicator (1 : ℝ → ℝ) x := fun x => by
      by_cases hx : x ∈ L m
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one]; exact hx.2
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero, mul_zero]
    have hrm_pos : 0 < c₁ * s₁ ^ m * r₀ := by positivity
    have hrwt := safeCarlesonMax_restricted_weak_type hp₁_gt hp₁_ne2 K Q (hL_meas m) hLm_fin
      hlam_pos.le (hg'_meas.indicator (hL_meas m)) hle_Lm hrm_pos
    have hne0 : ENNReal.ofReal (c₁ * s₁ ^ m * r₀) ^ p₁ ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hrm_pos) ENNReal.ofReal_ne_top).ne'
    have hnetop : ENNReal.ofReal (c₁ * s₁ ^ m * r₀) ^ p₁ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp₁_pos.le ENNReal.ofReal_ne_top
    have hvol_bd : volume {x | ENNReal.ofReal (c₁ * s₁ ^ m * r₀) <
        safeCarlesonMax K Q ((L m).indicator g') x} ≤
        ENNReal.ofReal (((C₁ * ((2 : ℝ) ^ (-(m : ℤ)) * r₀)) / (c₁ * s₁ ^ m * r₀)) ^ p₁) *
          volume (L m) := by
      rw [← ENNReal.mul_le_mul_iff_right hne0 hnetop, ← mul_assoc]
      have hmul_eq : ENNReal.ofReal (c₁ * s₁ ^ m * r₀) ^ p₁ *
          ENNReal.ofReal (((C₁ * ((2 : ℝ) ^ (-(m : ℤ)) * r₀)) / (c₁ * s₁ ^ m * r₀)) ^ p₁) =
          ENNReal.ofReal (C₁ ^ p₁) * ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)) * r₀) ^ p₁ := by
        rw [ENNReal.ofReal_rpow_of_pos hrm_pos,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hrm_pos.le _),
          ← Real.mul_rpow hrm_pos.le (by positivity),
          mul_div_cancel₀ _ hrm_pos.ne',
          Real.mul_rpow hC₁_pos.le hlam_pos.le,
          ENNReal.ofReal_mul (Real.rpow_nonneg hC₁_pos.le _),
          ENNReal.ofReal_rpow_of_pos hlam_pos]
      rw [hmul_eq]
      exact hrwt
    have hscalar : r₀ ^ q *
        ((C₁ * ((2 : ℝ) ^ (-(m : ℤ)) * r₀)) / (c₁ * s₁ ^ m * r₀)) ^ p₁ *
        ((2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀) ^ (-q) = (C₁ / c₁) ^ p₁ * (2 : ℝ) ^ q * ρ₁ ^ m := by
      have hfrac : C₁ * ((2 : ℝ) ^ (-(m : ℤ)) * r₀) / (c₁ * s₁ ^ m * r₀) =
          (C₁ / c₁) * ((2 : ℝ) ^ (-(m : ℤ)) / s₁ ^ m) := by
        field_simp [hc₁_pos.ne', hs₁_pos.ne', hr₀_pos.ne']
      rw [hfrac, Real.mul_rpow (by positivity)
        (div_nonneg (two_zpow_pos _).le (pow_nonneg hs₁_pos.le m)),
        Real.mul_rpow (two_zpow_pos _).le hr₀_pos.le]
      have hpow_2 : ((2 : ℝ) ^ (-(m : ℤ)) / s₁ ^ m) ^ p₁ * ((2 : ℝ) ^ (-(m + 1 : ℤ))) ^ (-q) =
          (2 : ℝ) ^ q * ρ₁ ^ m := by
        have hbase : (2 : ℝ) ^ (-(m : ℤ)) / s₁ ^ m = (2 : ℝ) ^ ((m : ℝ) * (ε₁ - 1)) := by
          rw [div_eq_mul_inv, show s₁ ^ m = (2 : ℝ) ^ (-ε₁ * (m : ℝ)) by
            rw [← Real.rpow_natCast s₁ m, ← Real.rpow_mul zero_le_two],
            ← Real.rpow_neg zero_le_two, neg_mul, neg_neg, ← Real.rpow_intCast (2 : ℝ) (-(m : ℤ)),
            Int.cast_neg, Int.cast_natCast, ← Real.rpow_add two_pos]
          congr 1; ring
        have h2low : ((2 : ℝ) ^ (-(m + 1 : ℤ))) ^ (-q) = (2 : ℝ) ^ (((m : ℝ) + 1) * q) := by
          rw [← Real.rpow_intCast (2 : ℝ) (-(m + 1 : ℤ)), ← Real.rpow_mul zero_le_two]
          congr 1; push_cast; ring
        rw [hbase, ← Real.rpow_mul zero_le_two, h2low, ← Real.rpow_add two_pos,
          ← Real.rpow_natCast ρ₁ m, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        congr 1
        dsimp only [ε₁]; field_simp [hp₁_pos.ne']; ring
      have hr0_cancel : r₀ ^ q * r₀ ^ (-q) = 1 := by
        rw [← Real.rpow_add hr₀_pos, add_neg_cancel, Real.rpow_zero]
      calc r₀ ^ q * ((C₁ / c₁) ^ p₁ * ((2 : ℝ) ^ (-(m : ℤ)) / s₁ ^ m) ^ p₁) *
              (((2 : ℝ) ^ (-(m + 1 : ℤ))) ^ (-q) * r₀ ^ (-q))
          = (C₁ / c₁) ^ p₁ * (r₀ ^ q * r₀ ^ (-q)) *
              (((2 : ℝ) ^ (-(m : ℤ)) / s₁ ^ m) ^ p₁ * ((2 : ℝ) ^ (-(m + 1 : ℤ))) ^ (-q)) := by ring
        _ = (C₁ / c₁) ^ p₁ * (2 : ℝ) ^ q * ρ₁ ^ m := by rw [hr0_cancel, mul_one, hpow_2]; ring
    calc ENNReal.ofReal r₀ ^ q *
          volume {x | ENNReal.ofReal (c₁ * s₁ ^ m * r₀) <
            safeCarlesonMax K Q ((L m).indicator g') x}
        ≤ ENNReal.ofReal r₀ ^ q *
            (ENNReal.ofReal (((C₁ * ((2 : ℝ) ^ (-(m : ℤ)) * r₀)) / (c₁ * s₁ ^ m * r₀)) ^ p₁) *
              (ENNReal.ofReal (((2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀) ^ (-q)) * I)) :=
          mul_le_mul_right (hvol_bd.trans (mul_le_mul_right (hL_vol m) _)) _
      _ = ENNReal.ofReal (r₀ ^ q *
            ((C₁ * ((2 : ℝ) ^ (-(m : ℤ)) * r₀)) / (c₁ * s₁ ^ m * r₀)) ^ p₁ *
            ((2 : ℝ) ^ (-(m + 1 : ℤ)) * r₀) ^ (-q)) * I := by
          rw [ENNReal.ofReal_rpow_of_pos hr₀_pos, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hr₀_pos.le _),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr₀_pos.le _) (by positivity))]
      _ = ENNReal.ofReal ((C₁ / c₁) ^ p₁ * (2 : ℝ) ^ q * ρ₁ ^ m) * I := by rw [hscalar]
  -- Sum over upper and lower shells
  have hmeas_union : volume {x | ENNReal.ofReal r₀ < safeCarlesonMax K Q g' x} ≤
      (∑ k ∈ Finset.range M,
        volume {x | ENNReal.ofReal (c₀ * s₀ ^ k * r₀) <
          safeCarlesonMax K Q ((U k).indicator g') x}) +
      (∑ m ∈ Finset.range M,
        volume {x | ENNReal.ofReal (c₁ * s₁ ^ m * r₀) <
          safeCarlesonMax K Q ((L m).indicator g') x}) :=
    (measure_mono hsub_union).trans <|
      (measure_union_le _ _).trans <|
        add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
  calc ENNReal.ofReal r₀ ^ q * volume {x | ENNReal.ofReal r₀ < safeCarlesonMax K Q g' x}
      ≤ ENNReal.ofReal r₀ ^ q *
          ((∑ k ∈ Finset.range M,
              volume {x | ENNReal.ofReal (c₀ * s₀ ^ k * r₀) <
                safeCarlesonMax K Q ((U k).indicator g') x}) +
           (∑ m ∈ Finset.range M,
              volume {x | ENNReal.ofReal (c₁ * s₁ ^ m * r₀) <
                safeCarlesonMax K Q ((L m).indicator g') x})) :=
        mul_le_mul_right hmeas_union _
    _ = (∑ k ∈ Finset.range M, ENNReal.ofReal r₀ ^ q *
            volume {x | ENNReal.ofReal (c₀ * s₀ ^ k * r₀) <
              safeCarlesonMax K Q ((U k).indicator g') x}) +
        (∑ m ∈ Finset.range M, ENNReal.ofReal r₀ ^ q *
            volume {x | ENNReal.ofReal (c₁ * s₁ ^ m * r₀) <
              safeCarlesonMax K Q ((L m).indicator g') x}) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (∑ k ∈ Finset.range M, ENNReal.ofReal ((C₀ * 2 / c₀) ^ p₀ * ρ₀ ^ k) * I) +
        (∑ m ∈ Finset.range M, ENNReal.ofReal ((C₁ / c₁) ^ p₁ * (2 : ℝ) ^ q * ρ₁ ^ m) * I) :=
        add_le_add (Finset.sum_le_sum hU_term) (Finset.sum_le_sum hL_term)
    _ = ENNReal.ofReal ((∑ k ∈ Finset.range M, (C₀ * 2 / c₀) ^ p₀ * ρ₀ ^ k) +
          (∑ m ∈ Finset.range M, (C₁ / c₁) ^ p₁ * (2 : ℝ) ^ q * ρ₁ ^ m)) * I := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul,
          ← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
          ← ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity),
          ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => by positivity)
            (Finset.sum_nonneg fun m _ => by positivity)]
    _ ≤ ENNReal.ofReal (weakConst q) * I := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        dsimp only [weakConst]
        refine add_le_add ?_ ?_
        · rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hρ₀_nn hρ₀_lt1 M) (by positivity)
        · rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hρ₁_nn hρ₁_lt1 M) (by positivity)

/-! ### 5. Marcinkiewicz Interpolation and Passage to `K → ∞`, `Q ↑ ℚ` -/

private def strongConst (p : ℝ) : ℝ :=
  let p₀ := (1 + p) / 2
  let p₁ := p + 1
  (p / (p - p₀)) * (weakConst p₀ * (1 / 2 : ℝ) ^ (-p₀)) +
    (p / (p₁ - p)) * (weakConst p₁ * (1 / 2 : ℝ) ^ (-p₁))

private lemma strongConst_pos {p : ℝ} (hp : 1 < p) : 0 < strongConst p := by
  dsimp only [strongConst]
  have hp₀ : 1 < (1 + p) / 2 := by linarith
  have hp₁ : 1 < p + 1 := by linarith
  have h1 : 0 < weakConst ((1 + p) / 2) := weakConst_pos hp₀
  have h2 : 0 < weakConst (p + 1) := weakConst_pos hp₁
  have h3 : 0 < p - (1 + p) / 2 := by linarith
  have h4 : 0 < (p + 1) - p := by linarith
  positivity

private lemma lintegral_safeCarlesonMax_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    (K : ℕ) (Q : Finset ℚ) {f : ℝ → ℂ} (hf : MemLp f p volume) :
    ∫⁻ x : ℝ, (safeCarlesonMax K Q f x) ^ p.toReal ≤
      ENNReal.ofReal (strongConst p.toReal) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p.toReal := by
  let pr : ℝ := p.toReal
  have hpr : 1 < pr := by
    have h1 : (1 : ℝ≥0∞).toReal < p.toReal :=
      ENNReal.toReal_strict_mono hp_top hp
    simpa [pr] using h1
  let p₀ : ℝ := (1 + pr) / 2
  let p₁ : ℝ := pr + 1
  have hp₀_gt1 : 1 < p₀ := by dsimp only [p₀]; linarith
  have hp₀_pos : 0 < p₀ := by linarith
  have hlt₀ : p₀ < pr := by dsimp only [p₀]; linarith
  have hlt₁ : pr < p₁ := by dsimp only [p₁]; linarith
  have hp₁_gt1 : 1 < p₁ := by dsimp only [p₁]; linarith
  have hmarc := TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le
    (T := safeCarlesonMax K Q) (μ := volume) (ν := volume)
    (v := f) (p₀ := p₀) (p := pr) (p₁ := p₁)
    (c := 1) (d := 1 / 2) (e := 1 / 2)
    (A₀ := ENNReal.ofReal (weakConst p₀)) (A₁ := ENNReal.ofReal (weakConst p₁))
    hf.aestronglyMeasurable.aemeasurable
    (aemeasurable_safeCarlesonMax_of_memLp K Q hp.le hf)
    hp₀_pos hlt₀ hlt₁ zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (fun g h hg hh => .of_forall fun x => safeCarlesonMax_add_le K Q hg hh x)
    (fun g hg r => safeCarlesonMax_weak_type hp₀_gt1 K Q hg r)
    (fun g hg r => safeCarlesonMax_weak_type hp₁_gt1 K Q hg r)
  refine hmarc.trans_eq ?_
  congr 1
  have hw₀ := weakConst_pos hp₀_gt1
  have hw₁ := weakConst_pos hp₁_gt1
  have h1 : 0 < pr / (pr - p₀) := by positivity
  have h2 : 0 < pr / (p₁ - pr) := by positivity
  simp only [Real.one_rpow, mul_one]
  rw [← ENNReal.ofReal_mul hw₀.le, ← ENNReal.ofReal_mul hw₁.le,
    ← ENNReal.ofReal_mul h1.le, ← ENNReal.ofReal_mul h2.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rfl

private lemma continuous_carlesonOp (q : ℝ) {f : ℝ → ℂ} (hf_hat : Integrable (𝓕 f) volume) :
    Continuous (carlesonOp q f) := by
  have heq : carlesonOp q f = fun x =>
      ∫ ξ : ℝ, (Set.Iic q).indicator
        (fun ξ => Complex.exp (↑(2 * π * ξ * x) * Complex.I) * 𝓕 f ξ) ξ := by
    ext x
    rw [carlesonOp_def, ← MeasureTheory.integral_indicator measurableSet_Iic]
  rw [heq]
  refine continuous_of_dominated (bound := fun ξ => ‖𝓕 f ξ‖) ?_ ?_ hf_hat.norm ?_
  · intro x
    refine ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).mul continuous_const)).mul
        continuous_const)).aestronglyMeasurable.mul hf_hat.aestronglyMeasurable).indicator
      measurableSet_Iic
  · intro x
    refine .of_forall fun ξ => ?_
    by_cases hξ : ξ ∈ Set.Iic q
    · rw [Set.indicator_of_mem hξ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    · rw [Set.indicator_of_notMem hξ, norm_zero]; exact norm_nonneg _
  · refine .of_forall fun ξ => ?_
    by_cases hξ : ξ ∈ Set.Iic q
    · simp_rw [Set.indicator_of_mem hξ]
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).mul continuous_const
    · simp_rw [Set.indicator_of_notMem hξ]
      exact continuous_const

/-- **Strong-Type $L^p(\mathbb{R})$ Maximal Bound for `carlesonOp`** (`1 < p < ∞`):
there exists `C : ℝ≥0` such that for every `f ∈ L¹(ℝ) ∩ L^p(ℝ)` with `𝓕 f ∈ L¹(ℝ)`,
`∫⁻ x, (⨆ q : ℚ, ‖carlesonOp q f x‖ₑ) ^ p.toReal ≤ C ^ p.toReal * ∫⁻ x, ‖f x‖ₑ ^ p.toReal`. -/
theorem lintegral_iSup_carlesonOp_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : ℝ → ℂ,
      Integrable f volume → Integrable (𝓕 f) volume → MemLp f p volume →
        ∫⁻ x : ℝ, (⨆ q : ℚ, ‖carlesonOp (q : ℝ) f x‖ₑ) ^ p.toReal ≤
          (C : ℝ≥0∞) ^ p.toReal * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p.toReal := by
  let pr : ℝ := p.toReal
  have hpr : 1 < pr := by
    have h1 : (1 : ℝ≥0∞).toReal < p.toReal := ENNReal.toReal_strict_mono hp_top hp
    simpa [pr] using h1
  have hpr_pos : 0 < pr := lt_trans zero_lt_one hpr
  let M_r : ℝ := strongConst pr / carlesonConst ^ pr
  have hMr_pos : 0 < M_r :=
    div_pos (strongConst_pos hpr) (Real.rpow_pos_of_pos carlesonConst_pos pr)
  let C : ℝ≥0 := Real.toNNReal (M_r ^ (1 / pr))
  have hC_pow : (C : ℝ≥0∞) ^ pr = ENNReal.ofReal M_r := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos
      (by dsimp only [C]; rw [Real.coe_toNNReal _ (Real.rpow_nonneg hMr_pos.le _)]; positivity)]
    dsimp only [C]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hMr_pos.le _), ← Real.rpow_mul hMr_pos.le,
      one_div_mul_cancel hpr_pos.ne', Real.rpow_one]
  refine ⟨C, fun f hf_int hf_hat hf => ?_⟩
  rw [hC_pow]
  -- Step 1: pass K → ∞ for each finite Q : Finset ℚ via Fatou's lemma
  have hfin_Q : ∀ Q : Finset ℚ,
      ∫⁻ x : ℝ, (⨆ q ∈ Q, ‖carlesonOp (q : ℝ) f x‖ₑ) ^ pr ≤
        ENNReal.ofReal M_r * ∫⁻ x : ℝ, ‖f x‖ₑ ^ pr := fun Q => by
    have hpt : ∀ x : ℝ,
        ENNReal.ofReal carlesonConst ^ pr * (⨆ q ∈ Q, ‖carlesonOp (q : ℝ) f x‖ₑ) ^ pr ≤
          liminf (fun K : ℕ => (⨆ q ∈ Q, ‖carlesonOpK K (q : ℝ) f x‖ₑ) ^ pr) atTop := fun x => by
      rw [biSup_rpow_eq_rpow_biSup Q _ hpr_pos, ENNReal.mul_iSup]
      refine iSup_le fun q => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun hq => ?_
      have htend : Tendsto (fun K : ℕ => ‖carlesonOpK K (q : ℝ) f x‖ₑ ^ pr) atTop
          (𝓝 ((ENNReal.ofReal carlesonConst * ‖carlesonOp (q : ℝ) f x‖ₑ) ^ pr)) := by
        have h1 : Tendsto (fun K : ℕ => ‖carlesonOpK K (q : ℝ) f x‖ₑ) atTop
            (𝓝 ‖(carlesonConst : ℂ) * carlesonOp (q : ℝ) f x‖ₑ) :=
          (continuous_eNorm.tendsto _).comp (tendsto_carlesonOpK (q : ℝ) hf_int hf_hat x)
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg carlesonConst_pos.le] at h1
        exact ((ENNReal.continuous_rpow_const (y := pr)).tendsto _).comp h1
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le, ← htend.liminf_eq]
      exact liminf_le_liminf (.of_forall fun K =>
        ENNReal.rpow_le_rpow (le_biSup (fun q' : ℚ => ‖carlesonOpK K (q' : ℝ) f x‖ₑ) hq)
          hpr_pos.le)
    have hmeas_K : ∀ K : ℕ,
        Measurable (fun x : ℝ => (⨆ q ∈ Q, ‖carlesonOpK K (q : ℝ) f x‖ₑ) ^ pr) := fun K =>
      (Measurable.iSup fun q : ℚ => Measurable.iSup fun _ : q ∈ Q =>
        (continuous_carlesonOpK K (q : ℝ) hf_int).measurable.eNorm).pow_const pr
    have hfatou : ENNReal.ofReal carlesonConst ^ pr *
        ∫⁻ x : ℝ, (⨆ q ∈ Q, ‖carlesonOp (q : ℝ) f x‖ₑ) ^ pr ≤
        ENNReal.ofReal (strongConst pr) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ pr := by
      have hcc_top : ENNReal.ofReal carlesonConst ^ pr ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hpr_pos.le ENNReal.ofReal_ne_top
      calc ENNReal.ofReal carlesonConst ^ pr *
            ∫⁻ x : ℝ, (⨆ q ∈ Q, ‖carlesonOp (q : ℝ) f x‖ₑ) ^ pr
          = ∫⁻ x : ℝ, ENNReal.ofReal carlesonConst ^ pr *
              (⨆ q ∈ Q, ‖carlesonOp (q : ℝ) f x‖ₑ) ^ pr := by
            rw [lintegral_const_mul' _ _ hcc_top]
        _ ≤ ∫⁻ x : ℝ, liminf (fun K : ℕ =>
              (⨆ q ∈ Q, ‖carlesonOpK K (q : ℝ) f x‖ₑ) ^ pr) atTop :=
            lintegral_mono hpt
        _ ≤ liminf (fun K : ℕ =>
              ∫⁻ x : ℝ, (⨆ q ∈ Q, ‖carlesonOpK K (q : ℝ) f x‖ₑ) ^ pr) atTop :=
            lintegral_liminf_le hmeas_K
        _ ≤ ENNReal.ofReal (strongConst pr) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ pr := by
            refine liminf_le_of_frequently_le' (Frequently.of_forall fun K => ?_)
            have heq := lintegral_safeCarlesonMax_le hp hp_top K Q hf
            simpa only [safeCarlesonMax_eq_iSup_of_memLp K Q hp.le hf] using heq
    have hcc_ne0 : ENNReal.ofReal carlesonConst ^ pr ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr carlesonConst_pos) ENNReal.ofReal_ne_top).ne'
    have hcc_top : ENNReal.ofReal carlesonConst ^ pr ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hpr_pos.le ENNReal.ofReal_ne_top
    rw [← ENNReal.mul_le_mul_iff_right hcc_ne0 hcc_top, ← mul_assoc,
      ENNReal.ofReal_rpow_of_pos carlesonConst_pos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg carlesonConst_pos.le _),
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos carlesonConst_pos pr).ne']
    simpa only [ENNReal.ofReal_rpow_of_pos carlesonConst_pos] using hfatou
  -- Step 2: exhaust ℚ by finite sets via monotone convergence
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let Qn : ℕ → Finset ℚ := fun n => (Finset.range n).image e
  let hn : ℕ → ℝ → ℝ≥0∞ := fun n x => (⨆ q ∈ Qn n, ‖carlesonOp (q : ℝ) f x‖ₑ) ^ pr
  have hmeas_n : ∀ n : ℕ, Measurable (hn n) := fun n =>
    (Measurable.iSup fun q : ℚ => Measurable.iSup fun _ : q ∈ Qn n =>
      (continuous_carlesonOp (q : ℝ) hf_hat).measurable.eNorm).pow_const pr
  have hmono_n : Monotone hn := fun n₁ n₂ hle x =>
    ENNReal.rpow_le_rpow
      (biSup_mono (Finset.image_subset_image (Finset.range_mono hle))) hpr_pos.le
  have hiSup_eq : (fun x : ℝ => (⨆ q : ℚ, ‖carlesonOp (q : ℝ) f x‖ₑ) ^ pr) =
      fun x : ℝ => ⨆ n : ℕ, hn n x := by
    ext x
    dsimp only [hn]
    rw [← ENNReal.iSup_rpow_of_pos hpr_pos _]
    congr 1
    refine le_antisymm ?_ (iSup_le fun n => iSup₂_le fun q _ =>
      le_iSup (fun q' : ℚ => ‖carlesonOp (q' : ℝ) f x‖ₑ) q)
    refine iSup_le fun q => ?_
    obtain ⟨k, rfl⟩ := he q
    exact le_iSup_of_le (k + 1) <|
      le_biSup (fun q' : ℚ => ‖carlesonOp (q' : ℝ) f x‖ₑ)
        (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  rw [hiSup_eq, lintegral_iSup hmeas_n hmono_n]
  exact iSup_le fun n => hfin_Q (Qn n)

end CarlesonHunt

end
