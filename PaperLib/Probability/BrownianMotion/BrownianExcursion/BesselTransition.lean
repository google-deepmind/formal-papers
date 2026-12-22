module

public import PaperLib.Probability.BrownianExcursion.Defs
public import PaperLib.Probability.BrownianMotion.BrownianExcursion.LevyHitDensity
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.BrownianMotion.ExcursionPath
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Killed Three-Dimensional Bessel Transition Density and Bridge Disintegration

This module establishes the killed three-dimensional Bessel transition density via dyadic-grid
Markov telescoping and monotone convergence, proves that a three-dimensional Brownian path starting
away from the origin stays strictly positive almost surely, and derives the Radon–Nikodym
derivative of restricted Brownian bridge triples, all under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset MeasureTheory PaperLib ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-- Law of three independent time-scaled Wiener paths on `[0, 1]`. -/
def wiener3PathLaw (t : ℝ≥0) : Measure (Fin 3 → C(unitInterval, ℝ)) :=
  Measure.pi fun _ : Fin 3 ↦ scaledWienerPathLaw t

/-- `wiener3PathLaw t` is a probability measure. -/
theorem isProbabilityMeasure_wiener3PathLaw (t : ℝ≥0) :
    IsProbabilityMeasure (wiener3PathLaw t) := by
  have _ := isProbabilityMeasure_wienerPathLaw t
  unfold wiener3PathLaw; infer_instance

/-- Almost every 3D Wiener path under `wiener3PathLaw t` starts at `0`. -/
theorem ae_eval_zero_wiener3PathLaw (t : ℝ≥0) :
    ∀ᵐ w ∂wiener3PathLaw t, ∀ i : Fin 3, w i 0 = 0 := by
  have _ := isProbabilityMeasure_wienerPathLaw t
  have hc : ∀ i : Fin 3, ∀ᵐ w ∂wiener3PathLaw t, w i 0 = 0 := fun i ↦
    (measurePreserving_eval (fun _ : Fin 3 ↦ scaledWienerPathLaw t) i).quasiMeasurePreserving.ae
      (ae_eval_zero_wienerPathLaw t)
  filter_upwards [hc 0, hc 1, hc 2] with w h0 h1 h2 i
  fin_cases i <;> assumption

/-- Endpoint marginal of `wiener3PathLaw t` is the 3D isotropic Gaussian measure. -/
theorem map_eval_one_wiener3PathLaw {t : ℝ≥0} (ht : 0 < t) :
    (wiener3PathLaw t).map (fun (w : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦ w i 1) =
      Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 t := by
  have _ := isProbabilityMeasure_wienerPathLaw t
  have h := Measure.pi_map_pi (μ := fun _ : Fin 3 ↦ scaledWienerPathLaw t)
    (f := fun (_ : Fin 3) (γ : C(unitInterval, ℝ)) ↦ γ 1)
    (fun _ ↦ (ContinuousMap.measurable_eval 1).aemeasurable)
  rw [wiener3PathLaw, h]
  exact congrArg Measure.pi (funext fun _ ↦ map_eval_one_wienerPathLaw ht)

/-- Concatenating independent `wiener3PathLaw t₁` and `wiener3PathLaw t₂` gives
`wiener3PathLaw (t₁ + t₂)`. -/
theorem map_concatPath_wiener3PathLaw {t₁ t₂ : ℝ≥0} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    have hp0 : 0 < (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) :=
      div_pos (NNReal.coe_pos.mpr ht₁) (add_pos (NNReal.coe_pos.mpr ht₁) (NNReal.coe_pos.mpr ht₂))
    have hp1 : (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) < 1 :=
      (div_lt_one (add_pos (NNReal.coe_pos.mpr ht₁) (NNReal.coe_pos.mpr ht₂))).mpr
        (lt_add_of_pos_right _ (NNReal.coe_pos.mpr ht₂))
    ((wiener3PathLaw t₁).prod (wiener3PathLaw t₂)).map
        (fun q i ↦ concatUnitPath hp0 hp1 (q.1 i) (q.2 i)) =
      wiener3PathLaw (t₁ + t₂) := by
  intro hp0 hp1
  have _ := isProbabilityMeasure_wienerPathLaw t₁
  have _ := isProbabilityMeasure_wienerPathLaw t₂
  have _ := isProbabilityMeasure_wiener3PathLaw t₁
  have _ := isProbabilityMeasure_wiener3PathLaw t₂
  let e : (Fin 3 → C(unitInterval, ℝ)) × (Fin 3 → C(unitInterval, ℝ)) ≃ᵐ
      (Fin 3 → C(unitInterval, ℝ) × C(unitInterval, ℝ)) :=
    { toFun := fun q i ↦ (q.1 i, q.2 i)
      invFun := fun r ↦ (fun i ↦ (r i).1, fun i ↦ (r i).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
      measurable_invFun := (measurable_pi_iff.mpr fun i ↦
          measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)) }
  let ν : Measure (Fin 3 → C(unitInterval, ℝ) × C(unitInterval, ℝ)) :=
    Measure.pi fun _ : Fin 3 ↦ (scaledWienerPathLaw t₁).prod (scaledWienerPathLaw t₂)
  have hswap_symm : (wiener3PathLaw t₁).prod (wiener3PathLaw t₂) = ν.map e.symm := by
    have hrect : ∀ (A : Fin 3 → Set C(unitInterval, ℝ)), (∀ i, MeasurableSet (A i)) →
        ∀ T : Set (Fin 3 → C(unitInterval, ℝ)), MeasurableSet T →
          (ν.map e.symm) (Set.univ.pi A ×ˢ T) =
            wiener3PathLaw t₁ (Set.univ.pi A) * wiener3PathLaw t₂ T := by
      intro A hA T hT
      have _ : ∀ i : Fin 3,
          IsFiniteMeasure ((scaledWienerPathLaw t₁ (A i)) • scaledWienerPathLaw t₂) := fun i ↦
        ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact measure_lt_top _ _⟩
      have hfst : ((ν.map e.symm).restrict (Set.univ.pi A ×ˢ Set.univ)).map Prod.snd =
          Measure.pi (fun i : Fin 3 ↦ (scaledWienerPathLaw t₁ (A i)) • scaledWienerPathLaw t₂) := by
        symm; refine Measure.pi_eq fun B hB ↦ ?_
        rw [Measure.map_apply measurable_snd (MeasurableSet.univ_pi hB),
          Measure.restrict_apply (measurable_snd (MeasurableSet.univ_pi hB)),
          show Prod.snd ⁻¹' Set.univ.pi B ∩ (Set.univ.pi A ×ˢ Set.univ) =
            Set.univ.pi A ×ˢ Set.univ.pi B by ext ⟨x, y⟩; simp [and_comm],
          Measure.map_apply e.symm.measurable
            ((MeasurableSet.univ_pi hA).prod (MeasurableSet.univ_pi hB)),
          show e.symm ⁻¹' (Set.univ.pi A ×ˢ Set.univ.pi B) = Set.univ.pi (fun i ↦ A i ×ˢ B i) by
            ext r; simp [e, forall_and],
          Measure.pi_pi]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [Measure.prod_prod]
      have hscale :
          Measure.pi (fun i : Fin 3 ↦ (scaledWienerPathLaw t₁ (A i)) • scaledWienerPathLaw t₂) =
          (wiener3PathLaw t₁ (Set.univ.pi A)) • wiener3PathLaw t₂ := by
        refine Measure.pi_eq fun B hB ↦ ?_
        rw [smul_apply, smul_eq_mul, wiener3PathLaw, wiener3PathLaw, Measure.pi_pi, Measure.pi_pi,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by simp
      have hval := congrArg (fun μ : Measure _ ↦ μ T) (hfst.trans hscale)
      rwa [Measure.map_apply measurable_snd hT, Measure.restrict_apply (measurable_snd hT),
        show Prod.snd ⁻¹' T ∩ (Set.univ.pi A ×ˢ Set.univ) = Set.univ.pi A ×ˢ T by
          ext ⟨x, y⟩; simp [and_comm], smul_apply, smul_eq_mul] at hval
    refine Measure.prod_eq fun S T hS hT ↦ ?_
    by_cases hT0 : wiener3PathLaw t₂ T = 0
    · have htop : (ν.map e.symm) (Set.univ ×ˢ T) = 0 := by
        have huniv : Set.univ.pi (fun _ : Fin 3 ↦ (Set.univ : Set C(unitInterval, ℝ))) =
          Set.univ := by
          ext; simp
        simpa [huniv, hT0] using hrect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ) T hT
      rw [hT0, mul_zero]
      exact le_antisymm ((measure_mono (Set.prod_mono (Set.subset_univ S) le_rfl)).trans htop.le)
        zero_le
    · let c : ℝ≥0∞ := wiener3PathLaw t₂ T
      have hc0 : c ≠ 0 := hT0
      have hc_ne : c ≠ ⊤ := measure_ne_top _ _
      have hpi : c⁻¹ • (((ν.map e.symm).restrict (Set.univ ×ˢ T)).map Prod.fst) =
        wiener3PathLaw t₁ := by
        symm; refine Measure.pi_eq fun A hA ↦ ?_
        rw [smul_apply, smul_eq_mul, Measure.map_apply measurable_fst (MeasurableSet.univ_pi hA),
          Measure.restrict_apply (measurable_fst (MeasurableSet.univ_pi hA)),
          show Prod.fst ⁻¹' Set.univ.pi A ∩ (Set.univ ×ˢ T) =
            Set.univ.pi A ×ˢ T by ext ⟨x, y⟩; simp,
          hrect A hA T hT, wiener3PathLaw, Measure.pi_pi, mul_comm _ c, ← mul_assoc,
          ENNReal.inv_mul_cancel hc0 hc_ne, one_mul]
      have hval := congrArg (fun μ : Measure _ ↦ c * μ S) hpi
      simp only [smul_apply, smul_eq_mul, Measure.map_apply measurable_fst hS,
        Measure.restrict_apply (measurable_fst hS),
        show Prod.fst ⁻¹' S ∩ (Set.univ ×ˢ T) = S ×ˢ T by ext ⟨x, y⟩; simp, ← mul_assoc] at hval
      rw [ENNReal.mul_inv_cancel hc0 hc_ne, one_mul] at hval
      rw [hval, mul_comm]
  have hswap : ((wiener3PathLaw t₁).prod (wiener3PathLaw t₂)).map e = ν := by
    rw [hswap_symm, Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm,
      Measure.map_id]
  have hm_cat : Measurable (fun (r : Fin 3 → C(unitInterval, ℝ) × C(unitInterval, ℝ)) (i : Fin 3) ↦
      concatUnitPath hp0 hp1 (r i).1 (r i).2) :=
    measurable_pi_iff.mpr fun i ↦
      (continuous_concatPath hp0 hp1).measurable.comp (measurable_pi_apply i)
  have hmap_pi := Measure.pi_map_pi (μ :=
    fun _ : Fin 3 ↦ (scaledWienerPathLaw t₁).prod (scaledWienerPathLaw t₂))
    (f := fun (_ : Fin 3) (q : C(unitInterval, ℝ) × C(unitInterval,
      ℝ)) ↦ concatUnitPath hp0 hp1 q.1 q.2)
    (fun _ ↦ (continuous_concatPath hp0 hp1).measurable.aemeasurable)
  rw [show (fun q : (Fin 3 → C(unitInterval, ℝ)) × (Fin 3 → C(unitInterval, ℝ)) ↦
        fun i : Fin 3 ↦ concatUnitPath hp0 hp1 (q.1 i) (q.2 i)) =
      (fun r i ↦ concatUnitPath hp0 hp1 (r i).1 (r i).2) ∘ e from rfl,
    ← Measure.map_map hm_cat e.measurable, hswap, wiener3PathLaw, hmap_pi]
  exact congrArg Measure.pi (funext fun _ ↦ map_concatPath_wienerPathLaw ht₁ ht₂)

private def dyadicPts : ℕ → Finset unitInterval
  | 0 => {1}
  | n + 1 => by
      classical
      exact (dyadicPts n).image (fun u : unitInterval ↦
          (⟨(u : ℝ) / 2, ⟨by linarith [u.property.1], by linarith [u.property.2]⟩⟩ :
              unitInterval)) ∪
        (dyadicPts n).image (fun u : unitInterval ↦
          (⟨(1 + (u : ℝ)) / 2, ⟨by linarith [u.property.1], by linarith [u.property.2]⟩⟩ :
              unitInterval))

private lemma one_mem_dyadicPts : ∀ n : ℕ, (1 : unitInterval) ∈ dyadicPts n
  | 0 => Finset.mem_singleton_self 1
  | n + 1 => by
      classical
      exact Finset.mem_union_right _ <| Finset.mem_image.mpr
        ⟨1, one_mem_dyadicPts n, by ext; norm_num⟩

private lemma pos_of_mem_dyadicPts : ∀ {n : ℕ} {u : unitInterval}, u ∈ dyadicPts n → 0 < (u : ℝ)
  | 0, u, hu => by rw [dyadicPts, Finset.mem_singleton] at hu; simp [hu]
  | n + 1, u, hu => by
      classical
      simp only [dyadicPts, Finset.mem_union, Finset.mem_image] at hu
      rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact half_pos (pos_of_mem_dyadicPts hv)
      · linarith [pos_of_mem_dyadicPts hv]

private lemma dyadicPts_mono : Monotone dyadicPts := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => intro u hu; rw [dyadicPts,
    Finset.mem_singleton] at hu; rw [hu]; exact one_mem_dyadicPts 1
  | succ n ih =>
      classical
      exact Finset.union_subset_union (Finset.image_subset_image ih) (Finset.image_subset_image ih)

private lemma mem_dyadicPts_div_two_pow : ∀ (n k : ℕ) (_hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ n),
    (⟨(k : ℝ) / 2 ^ n, ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk2)⟩⟩ :
      unitInterval) ∈ dyadicPts n
  | 0, k, hk1, hk2 => by
      have hk : k = 1 := by omega
      subst hk; exact Finset.mem_singleton.mpr (by ext; norm_num)
  | n + 1, k, hk1, hk2 => by
      classical
      by_cases hle : k ≤ 2 ^ n
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,
        mem_dyadicPts_div_two_pow n k hk1 hle, ?_⟩)
        ext; simp [pow_succ]; ring
      · refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨_, mem_dyadicPts_div_two_pow n (k -
            2 ^ n) (by omega) (by omega), ?_⟩)
        ext; simp only [Nat.cast_sub (le_of_not_ge hle), Nat.cast_pow, Nat.cast_ofNat]
        rw [pow_succ]; field_simp [pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)]; ring

private lemma forall_unitInterval_le_iff_dyadic {g : C(unitInterval, ℝ)} {r : ℝ} :
    (∀ s : unitInterval, r ≤ g s) ↔ ∀ n, ∀ u ∈ dyadicPts n, r ≤ g u := by
  refine ⟨fun h _ u _ ↦ h u, fun h s ↦ ?_⟩
  let u : ℕ → unitInterval := fun n ↦
    let k := min (2 ^ n) (⌊(s : ℝ) * 2 ^ n⌋₊ + 1)
    ⟨(k : ℝ) / 2 ^ n, ⟨by positivity, (div_le_one (by positivity)).mpr
      (by exact_mod_cast Nat.min_le_left _ _)⟩⟩
  have hu_mem : ∀ n, u n ∈ dyadicPts n := fun n ↦
    mem_dyadicPts_div_two_pow n _ (le_min Nat.one_le_two_pow (Nat.succ_pos _)) (Nat.min_le_left _ _)
  have hu_tend : Tendsto u atTop (𝓝 s) := by
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfloor_le : (⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ) ≤ (s : ℝ) * 2 ^ n :=
      Nat.floor_le (mul_nonneg s.property.1 h2pos.le)
    have hlt_floor : (s : ℝ) * 2 ^ n < (⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hbd : |(u n : ℝ) - (s : ℝ)| ≤ 1 / (2 : ℝ) ^ n := by
      dsimp only [u]; rw [abs_le]
      rcases le_total (2 ^ n) (⌊(s : ℝ) * 2 ^ n⌋₊ + 1) with h1 | h2
      · rw [min_eq_left h1, Nat.cast_pow, Nat.cast_ofNat, div_self h2pos.ne']
        have h1' : (2 : ℝ) ^ n ≤ (⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ) + 1 := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
            (Nat.cast_le (α := ℝ)).mpr h1
        exact ⟨by linarith [s.property.2, div_nonneg zero_le_one h2pos.le],
          by rw [le_div_iff₀ h2pos]; linarith⟩
      · rw [min_eq_right h2, Nat.cast_add, Nat.cast_one]
        have hs_le : (s : ℝ) ≤ ((⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n :=
          (le_div_iff₀ h2pos).mpr hlt_floor.le
        exact ⟨by linarith [div_nonneg zero_le_one h2pos.le],
          by rw [sub_le_iff_le_add, div_le_iff₀ h2pos]; field_simp [h2pos.ne']; linarith⟩
    have hN' : 1 / (2 : ℝ) ^ n < ε := by
      have h2gt : (n : ℝ) < (2 : ℝ) ^ n := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α :=
          ℝ)).mpr Nat.lt_two_pow_self
      have hlt : 1 / ε < (2 : ℝ) ^ n :=
        lt_trans hN (lt_of_le_of_lt (Nat.cast_le.mpr hn) h2gt)
      exact (div_lt_iff₀ h2pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hlt)
    exact lt_of_le_of_lt hbd hN'
  exact ge_of_tendsto (g.continuous.tendsto s |>.comp hu_tend)
    (Eventually.of_forall fun n ↦ h n (u n) (hu_mem n))

private def killedIter (r : ℝ) : ℕ → ℝ → ℝ → (ℝ → ℝ≥0∞) → ℝ≥0∞
  | 0, t, a, f => ∫⁻ b in Set.Ici r, f b *
      ENNReal.ofReal (heatGaussDensity t (b - a) - heatGaussDensity t (b + a))
  | n + 1, t, a, f => killedIter r n (t / 2) a (fun c ↦ killedIter r n (t / 2) c f)

private lemma killedIter_congr {r : ℝ} : ∀ {n : ℕ} {t a : ℝ} {f g : ℝ → ℝ≥0∞},
    (∀ b ∈ Set.Ici r, f b = g b) → killedIter r n t a f = killedIter r n t a g
  | 0, _, _, _, _, h => setLIntegral_congr_fun measurableSet_Ici fun b hb ↦ by rw [h b hb]
  | n + 1, _, _, _, _, h => killedIter_congr (n := n) fun _ _ ↦ killedIter_congr (n := n) h

private lemma measurable_killedIter (r : ℝ) : ∀ (n : ℕ) (t : ℝ) {f : ℝ → ℝ≥0∞},
    Measurable f → Measurable (fun a ↦ killedIter r n t a f)
  | 0, t, f, hf => by
      have hm : Measurable (fun p : ℝ × ℝ ↦ (Set.Ici r).indicator (fun b ↦
          f b * ENNReal.ofReal (heatGaussDensity t (b - p.1) - heatGaussDensity t (b +
            p.1))) p.2) :=
        ((hf.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp
          (((measurable_heatGaussDensity t).comp (measurable_snd.sub measurable_fst)).sub
            ((measurable_heatGaussDensity t).comp (measurable_snd.add measurable_fst))))).indicator
          (measurableSet_Ici.preimage measurable_snd)
      have heq : (fun a ↦ killedIter r 0 t a f) = fun a ↦ ∫⁻ b, (Set.Ici r).indicator (fun b ↦
          f b * ENNReal.ofReal (heatGaussDensity t (b - a) - heatGaussDensity t (b + a))) b := by
        ext a; simp only [killedIter, ← lintegral_indicator measurableSet_Ici]
      rw [heq]; exact hm.lintegral_prod_right'
  | n + 1, t, _, hf => measurable_killedIter r n (t / 2) (measurable_killedIter r n (t / 2) hf)

private lemma lintegral_dyadic_1d {r : ℝ} (hr : 0 < r) :
    ∀ (n : ℕ) {t : ℝ≥0} (_ht : 0 < t) {a : ℝ} (_ha : r ≤ a) {f : ℝ → ℝ≥0∞} (_hf : Measurable f),
      ∫⁻ γ, {γ : C(unitInterval, ℝ) | (∀ s : unitInterval, 0 < a + γ s) ∧
            ∀ u ∈ dyadicPts n, r ≤ a + γ u}.indicator
          (fun γ ↦ f (a + γ 1)) γ ∂(scaledWienerPathLaw t) =
        killedIter r n (t : ℝ) a f
  | 0, t, ht, a, ha, f, hf => by
      have hset : {γ : C(unitInterval, ℝ) | (∀ s : unitInterval, 0 < a + γ s) ∧
            ∀ u ∈ dyadicPts 0, r ≤ a + γ u} =
          {γ | ∀ s, 0 < a + γ s} ∩ (fun γ ↦ a + γ 1) ⁻¹' Set.Ici r := by ext γ; simp [dyadicPts]
      have hm_ev : Measurable (fun γ : C(unitInterval, ℝ) ↦ a + γ 1) :=
        (measurable_const_add a).comp (ContinuousMap.measurable_eval 1)
      have hm_den : Measurable (fun b : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun b ↦ ENNReal.ofReal
          (heatGaussDensity (t : ℝ) (b - a) - heatGaussDensity (t : ℝ) (a + b - 2 * 0))) b) :=
        (ENNReal.measurable_ofReal.comp (((measurable_heatGaussDensity (t : ℝ)).comp
          (measurable_id.sub_const a)).sub ((measurable_heatGaussDensity (t : ℝ)).comp
          ((measurable_const.add measurable_id).sub_const _)))).indicator measurableSet_Ioi
      have hmap_eq : ∫⁻ γ, ((fun γ : C(unitInterval, ℝ) ↦ a + γ 1) ⁻¹' Set.Ici r).indicator
            (fun γ ↦ f (a + γ 1)) γ ∂((scaledWienerPathLaw t).restrict {γ | ∀ s, 0 < a + γ s}) =
          ∫⁻ b, (Set.Ici r).indicator f b
            ∂(((scaledWienerPathLaw t).restrict {γ | ∀ s, 0 < a + γ s}).map (fun γ ↦ a + γ 1)) := by
        rw [lintegral_map (hf.indicator measurableSet_Ici) hm_ev]
        refine lintegral_congr fun γ ↦ ?_
        by_cases h : r ≤ a + γ 1 <;> simp [Set.indicator, h]
      rw [hset, ← Set.indicator_indicator,
        lintegral_indicator (isOpen_forall_gt_add a 0).measurableSet,
        hmap_eq, map_eval_one_restrict_gt_wienerPathLaw ht (lt_of_lt_of_le hr ha),
        lintegral_withDensity_eq_lintegral_mul volume hm_den (hf.indicator measurableSet_Ici)]
      simp only [killedIter, ← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun b ↦ ?_
      by_cases hb : b ∈ Set.Ici r
      · have hb0 : b ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le hr hb
        rw [Pi.mul_apply, Set.indicator_of_mem hb, Set.indicator_of_mem hb,
          Set.indicator_of_mem hb0]
        simp only [mul_zero, sub_zero]; rw [add_comm a b, mul_comm]
      · simp [Pi.mul_apply, Set.indicator_of_notMem hb]
  | n + 1, t, ht, a, ha, f, hf => by
      classical
      let t2 : ℝ≥0 := t / 2
      have ht2 : 0 < t2 := div_pos ht two_pos
      have ht_eq : t2 + t2 = t := add_halves t
      have hp0 : (0 : ℝ) < (t2 : ℝ) / ((t2 : ℝ) + (t2 : ℝ)) := by
        rw [← NNReal.coe_add, ht_eq]; exact div_pos (NNReal.coe_pos.mpr ht2) (NNReal.coe_pos.mpr ht)
      have hp1 : (t2 : ℝ) / ((t2 : ℝ) + (t2 : ℝ)) < 1 := by
        rw [← NNReal.coe_add, ht_eq]; exact (div_lt_one (NNReal.coe_pos.mpr ht)).mpr
          (by rw [NNReal.coe_div, NNReal.coe_ofNat]; linarith [NNReal.coe_pos.mpr ht])
      have hp_half : (t2 : ℝ) / ((t2 : ℝ) + (t2 : ℝ)) = 1 / 2 := by
        have hpos : (t2 : ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht2).ne'; field_simp [hpos]; ring
      have hmeas_E : MeasurableSet {γ : C(unitInterval, ℝ) | (∀ s : unitInterval, 0 < a + γ s) ∧
            ∀ u ∈ dyadicPts (n + 1), r ≤ a + γ u} := by
        have hEq : {γ : C(unitInterval, ℝ) | (∀ s : unitInterval, 0 < a + γ s) ∧
              ∀ u ∈ dyadicPts (n + 1), r ≤ a + γ u} =
            {γ | ∀ s, 0 < a + γ s} ∩ ⋂ u ∈ (dyadicPts (n + 1) : Set unitInterval),
              (fun γ : C(unitInterval, ℝ) ↦ a + γ u) ⁻¹' Set.Ici r := by ext γ; simp
        rw [hEq]
        exact (isOpen_forall_gt_add a 0).measurableSet.inter
          (MeasurableSet.biInter (dyadicPts (n + 1)).countable_toSet fun u _ ↦
            measurableSet_Ici.preimage
              ((measurable_const_add a).comp (ContinuousMap.measurable_eval u)))
      have _ := isProbabilityMeasure_wienerPathLaw t2
      have hm_ind : Measurable ({γ : C(unitInterval, ℝ) | (∀ s, 0 < a + γ s) ∧
          ∀ u ∈ dyadicPts (n + 1), r ≤ a + γ u}.indicator (fun γ ↦ f (a + γ 1))) :=
        (hf.comp ((measurable_const_add a).comp
          (ContinuousMap.measurable_eval 1))).indicator hmeas_E
      rw [← ht_eq, ← map_concatPath_wienerPathLaw ht2 ht2,
        lintegral_map hm_ind (continuous_concatPath hp0 hp1).measurable,
        lintegral_prod (fun q ↦ {γ : C(unitInterval, ℝ) | (∀ s, 0 < a + γ s) ∧
          ∀ u ∈ dyadicPts (n + 1), r ≤ a + γ u}.indicator (fun γ ↦ f (a + γ 1))
          (concatUnitPath hp0 hp1 q.1 q.2))
          (hm_ind.comp (continuous_concatPath hp0 hp1).measurable).aemeasurable]
      have hinner : ∀ γ₁ : C(unitInterval, ℝ),
          ∫⁻ γ₂, {γ : C(unitInterval, ℝ) | (∀ s, 0 < a + γ s) ∧
              ∀ u ∈ dyadicPts (n + 1), r ≤ a + γ u}.indicator
            (fun γ ↦ f (a + γ 1)) (concatUnitPath hp0 hp1 γ₁ γ₂) ∂(scaledWienerPathLaw t2) =
          {γ : C(unitInterval, ℝ) | (∀ s, 0 < a + γ s) ∧ ∀ u ∈ dyadicPts n, r ≤ a + γ u}.indicator
            (fun γ ↦ killedIter r n (t2 : ℝ) (a + γ 1) f) γ₁ := fun γ₁ ↦ by
        by_cases h1 : (∀ s, 0 < a + γ₁ s) ∧ ∀ u ∈ dyadicPts n, r ≤ a + γ₁ u
        · rw [Set.indicator_of_mem h1,
          ← lintegral_dyadic_1d hr n ht2 (h1.2 1 (one_mem_dyadicPts n)) hf]
          refine lintegral_congr_ae ?_
          filter_upwards [ae_eval_zero_wienerPathLaw t2] with γ₂ hγ₂0
          have hcat1 : concatUnitPath hp0 hp1 γ₁ γ₂ 1 = γ₁ 1 + γ₂ 1 := by
            simpa using concatPath_half_right hp0 hp1 hp_half γ₁ γ₂ hγ₂0 (u := 1) (by norm_num)
          have hiff : ((∀ s, 0 < a + concatUnitPath hp0 hp1 γ₁ γ₂ s) ∧
                ∀ u ∈ dyadicPts (n + 1), r ≤ a + concatUnitPath hp0 hp1 γ₁ γ₂ u) ↔
              ((∀ s, 0 < (a + γ₁ 1) + γ₂ s) ∧ ∀ u ∈ dyadicPts n, r ≤ (a + γ₁ 1) + γ₂ u) := by
            refine ⟨fun ⟨hs, hd⟩ ↦ ⟨fun s ↦ ?_, fun u hu ↦ ?_⟩, fun ⟨hs, hd⟩ ↦ ⟨fun s ↦ ?_,
              fun u hu ↦ ?_⟩⟩
            · by_cases hs0 : (s : ℝ) = 0
              · rw [show s = 0 from Subtype.ext hs0, hγ₂0, add_zero]; exact h1.1 1
              · have h := hs ⟨(1 +
                  (s : ℝ)) / 2, ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩
                rw [concatPath_half_right hp0 hp1 hp_half γ₁ γ₂ hγ₂0
                  (lt_of_le_of_ne s.property.1 (Ne.symm hs0))] at h
                linarith
            · have h := hd _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
              rw [concatPath_half_right hp0 hp1 hp_half γ₁ γ₂ hγ₂0
                (pos_of_mem_dyadicPts hu)] at h; linarith
            · simp only [concatUnitPath_apply, hp_half, hγ₂0, sub_zero]
              split_ifs with hle; · exact h1.1 _
              · linarith [hs (Set.projIcc 0 1 zero_le_one (((s : ℝ) - 1 / 2) / (1 - 1 / 2)))]
            · simp only [dyadicPts, Finset.mem_union, Finset.mem_image] at hu
              rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
              · rw [concatPath_half_left hp0 hp1 hp_half]; exact h1.2 v hv
              · rw [concatPath_half_right hp0 hp1 hp_half γ₁ γ₂ hγ₂0 (pos_of_mem_dyadicPts hv),
                ← add_assoc]
                exact hd v hv
          by_cases h2 : (∀ s, 0 < (a + γ₁ 1) + γ₂ s) ∧ ∀ u ∈ dyadicPts n, r ≤ (a + γ₁ 1) + γ₂ u
          · rw [Set.indicator_of_mem (hiff.mpr h2), Set.indicator_of_mem h2, hcat1, add_assoc]
          · rw [Set.indicator_of_notMem (mt hiff.mp h2), Set.indicator_of_notMem h2]
        · rw [Set.indicator_of_notMem h1]
          refine (lintegral_eq_zero_iff (hm_ind.comp
            ((continuous_concatPath hp0 hp1).measurable.comp
            (measurable_const.prodMk measurable_id)))).mpr (Eventually.of_forall fun γ₂ ↦ ?_)
          change {γ : C(unitInterval, ℝ) | (∀ s, 0 < a + γ s) ∧
              ∀ u ∈ dyadicPts (n + 1), r ≤ a + γ u}.indicator (fun γ ↦ f (a + γ 1))
              (concatUnitPath hp0 hp1 γ₁ γ₂) = 0
          refine Set.indicator_of_notMem (fun hcat ↦ h1 ⟨fun s ↦ ?_, fun u hu ↦ ?_⟩) _
          · have h := hcat.1 ⟨(s : ℝ) / 2, ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩
            rwa [concatPath_half_left hp0 hp1 hp_half] at h
          · have h := hcat.2 _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
            rwa [concatPath_half_left hp0 hp1 hp_half] at h
      rw [lintegral_congr hinner,
        lintegral_dyadic_1d hr n ht2 ha (measurable_killedIter r n (t2 : ℝ) hf)]
      simp only [killedIter, t2, NNReal.coe_div, NNReal.coe_ofNat, add_halves]

/-- Euclidean norm path `u ↦ ‖x + w u‖` of a shifted 3D continuous path. -/
def norm3Path (x : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) :=
  ⟨fun u ↦ ‖x + WithLp.toLp 2 (fun i : Fin 3 ↦ w i u)‖,
    (continuous_const.add ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (w i).continuous))).norm⟩

/-- Pointwise evaluation of `norm3Path`. -/
@[simp]
theorem norm3Path_apply (x : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → C(unitInterval, ℝ))
    (u : unitInterval) :
    norm3Path x w u = ‖x + WithLp.toLp 2 (fun i : Fin 3 ↦ w i u)‖ := by rfl

private lemma continuous_norm3Path (x : EuclideanSpace ℝ (Fin 3)) : Continuous (norm3Path x) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hev : Continuous (fun p : (Fin 3 → C(unitInterval, ℝ)) × unitInterval ↦
      fun i : Fin 3 ↦ p.1 i p.2) :=
    continuous_pi fun i ↦ continuous_eval.comp
      (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)
  exact (continuous_const.add ((PiLp.continuous_toLp 2 _).comp hev)).norm

/-- Measurability of `w ↦ norm3Path x w u`. -/
theorem measurable_norm3_eval (x : EuclideanSpace ℝ (Fin 3)) (u : unitInterval) :
    Measurable (fun w : Fin 3 → C(unitInterval, ℝ) ↦ norm3Path x w u) :=
  (ContinuousMap.measurable_eval u).comp (continuous_norm3Path x).measurable

/-- Openness of `{w | ∀ u, r < norm3Path x w u}`. -/
theorem isOpen_forall_gt_norm3 (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IsOpen {w : Fin 3 → C(unitInterval, ℝ) | ∀ u : unitInterval, r < norm3Path x w u} := by
  have heq : {w : Fin 3 → C(unitInterval, ℝ) | ∀ u, r < norm3Path x w u} =
      {w | r < sInf ((norm3Path x w) '' Set.Icc (0 : unitInterval) 1)} := by
    ext w; exact forall_gt_iff_lt_pathMin (norm3Path x w) r
  rw [heq]; exact isOpen_lt continuous_const (continuous_pathMin.comp (continuous_norm3Path x))

private lemma isClosed_forall_le_norm3 (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IsClosed {w : Fin 3 → C(unitInterval, ℝ) | ∀ u : unitInterval, r ≤ norm3Path x w u} := by
  have heq : {w : Fin 3 → C(unitInterval, ℝ) | ∀ u, r ≤ norm3Path x w u} =
      {w | r ≤ sInf ((norm3Path x w) '' Set.Icc (0 : unitInterval) 1)} := by
    ext w; exact forall_le_iff_le_pathMin (norm3Path x w) r
  rw [heq]; exact isClosed_le continuous_const (continuous_pathMin.comp (continuous_norm3Path x))

private lemma lintegral_dyadic_3d {r : ℝ} (hr : 0 < r) :
    ∀ (n : ℕ) {t : ℝ≥0} (_ht : 0 < t) {x : EuclideanSpace ℝ (Fin 3)} (_hx : r ≤ ‖x‖)
      {f : ℝ → ℝ≥0∞} (_hf : Measurable f),
      ∫⁻ w, {w : Fin 3 → C(unitInterval, ℝ) | ∀ u ∈ dyadicPts n, r ≤ norm3Path x w u}.indicator
            (fun w ↦ f (norm3Path x w 1)) w ∂(wiener3PathLaw t) =
        (ENNReal.ofReal ‖x‖)⁻¹ * killedIter r n (t : ℝ) ‖x‖ (fun b ↦ ENNReal.ofReal b * f b)
  | 0, t, ht, x, hx, f, hf => by
      have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
      have hset : {w : Fin 3 → C(unitInterval, ℝ) | ∀ u ∈ dyadicPts 0, r ≤ norm3Path x w u} =
          (fun w ↦ norm3Path x w 1) ⁻¹' Set.Ici r := by ext w; simp [dyadicPts]
      have hm1 : Measurable (fun y : Fin 3 → ℝ ↦ (Set.Ici r).indicator f ‖x + WithLp.toLp 2 y‖) :=
        (hf.indicator measurableSet_Ici).comp
          (((continuous_const.add continuous_id).norm.measurable).comp (WithLp.measurable_toLp 2 _))
      have hm2 : Measurable (fun (w : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦ w i 1) :=
        measurable_pi_iff.mpr fun i ↦ (ContinuousMap.measurable_eval 1).comp (measurable_pi_apply i)
      have hmap_eq : ∫⁻ w, ((fun w : Fin 3 →
        C(unitInterval, ℝ) ↦ norm3Path x w 1) ⁻¹' Set.Ici r).indicator
            (fun w ↦ f (norm3Path x w 1)) w ∂(wiener3PathLaw t) =
          ∫⁻ y, (Set.Ici r).indicator f ‖x + WithLp.toLp 2 y‖
            ∂((wiener3PathLaw t).map (fun (w : Fin 3 →
              C(unitInterval, ℝ)) (i : Fin 3) ↦ w i 1)) := by
        rw [lintegral_map hm1 hm2]
        refine lintegral_congr fun w ↦ ?_
        simp only [norm3Path, ContinuousMap.coe_mk]
        by_cases h : r ≤ ‖x + WithLp.toLp 2 (fun i ↦ w i 1)‖ <;> simp [Set.indicator, h]
      rw [hset, hmap_eq, map_eval_one_wiener3PathLaw ht]
      have hmk : NNReal.mk (t : ℝ) ht_pos.le = t := NNReal.mk_coe t _
      have hm_rhs : Measurable (fun b : ℝ ↦ (ENNReal.ofReal b * f b) *
          ENNReal.ofReal (heatGaussDensity (t : ℝ) (b - ‖x‖) - heatGaussDensity (t : ℝ) (b +
            ‖x‖))) :=
        (ENNReal.measurable_ofReal.mul hf).mul (ENNReal.measurable_ofReal.comp
          (((measurable_heatGaussDensity (t : ℝ)).comp (measurable_id.sub_const ‖x‖)).sub
            ((measurable_heatGaussDensity (t : ℝ)).comp (measurable_id.add_const ‖x‖))))
      rw [killedIter, ← lintegral_indicator measurableSet_Ici,
        ← lintegral_const_mul _ (hm_rhs.indicator measurableSet_Ici),
        ← hmk, lintegral_norm_add_pi_gaussianReal_fin3 ht_pos (lt_of_lt_of_le hr hx)
          (hf.indicator measurableSet_Ici)]
      refine lintegral_congr fun b ↦ ?_
      by_cases hb : b ∈ Set.Ici r
      · have hb_pos : 0 < b := lt_of_lt_of_le hr hb
        have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hr hx
        rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb,
          bessel3TransitionDensity_of_pos ht_pos hx_pos hb_pos, div_eq_mul_inv,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hb_pos.le,
          ENNReal.ofReal_inv_of_pos hx_pos]; simp only [NNReal.coe_mk]; ring
      · simp [Set.indicator_of_notMem hb]
  | n + 1, t, ht, x, hx, f, hf => by
      classical
      let t2 : ℝ≥0 := t / 2
      have ht2 : 0 < t2 := div_pos ht two_pos
      have ht_eq : t2 + t2 = t := add_halves t
      have hp0 : (0 : ℝ) < (t2 : ℝ) / ((t2 : ℝ) + (t2 : ℝ)) := by
        rw [← NNReal.coe_add, ht_eq]; exact div_pos (NNReal.coe_pos.mpr ht2) (NNReal.coe_pos.mpr ht)
      have hp1 : (t2 : ℝ) / ((t2 : ℝ) + (t2 : ℝ)) < 1 := by
        rw [← NNReal.coe_add, ht_eq]; exact (div_lt_one (NNReal.coe_pos.mpr ht)).mpr
          (by rw [NNReal.coe_div, NNReal.coe_ofNat]; linarith [NNReal.coe_pos.mpr ht])
      have hp_half : (t2 : ℝ) / ((t2 : ℝ) + (t2 : ℝ)) = 1 / 2 := by
        have hpos : (t2 : ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht2).ne'; field_simp [hpos]; ring
      have _ := isProbabilityMeasure_wiener3PathLaw t2
      have hcat_m : Measurable (fun q : (Fin 3 → C(unitInterval, ℝ)) × (Fin 3 →
        C(unitInterval, ℝ)) ↦
          fun i : Fin 3 ↦ concatUnitPath hp0 hp1 (q.1 i) (q.2 i)) :=
        measurable_concatPath3 hp0 hp1
      have hE_m : MeasurableSet {w : Fin 3 → C(unitInterval, ℝ) |
          ∀ u ∈ dyadicPts (n + 1), r ≤ norm3Path x w u} := by
        have hEq : {w : Fin 3 → C(unitInterval, ℝ) |
              ∀ u ∈ dyadicPts (n + 1), r ≤ norm3Path x w u} =
            ⋂ u ∈ (dyadicPts (n + 1) : Set unitInterval),
              (fun w ↦ norm3Path x w u) ⁻¹' Set.Ici r := by ext w; simp
        rw [hEq]
        exact MeasurableSet.biInter (dyadicPts (n + 1)).countable_toSet fun u _ ↦
          measurableSet_Ici.preimage (measurable_norm3_eval x u)
      have hm_ind : Measurable ({w : Fin 3 → C(unitInterval, ℝ) |
          ∀ u ∈ dyadicPts (n + 1), r ≤ norm3Path x w u}.indicator (fun w ↦ f (norm3Path x w 1))) :=
        (hf.comp (measurable_norm3_eval x 1)).indicator hE_m
      rw [← ht_eq, ← map_concatPath_wiener3PathLaw ht2 ht2, lintegral_map hm_ind hcat_m,
        lintegral_prod (fun q : (Fin 3 → C(unitInterval, ℝ)) × (Fin 3 → C(unitInterval, ℝ)) ↦
          {w : Fin 3 → C(unitInterval, ℝ) |
            ∀ u ∈ dyadicPts (n + 1), r ≤ norm3Path x w u}.indicator (fun w ↦ f (norm3Path x w 1))
          (fun i ↦ concatUnitPath hp0 hp1 (q.1 i) (q.2 i)))
          (hm_ind.comp hcat_m).aemeasurable]
      let g : ℝ → ℝ≥0∞ := fun c ↦ (ENNReal.ofReal c)⁻¹ *
        killedIter r n (t2 : ℝ) c (fun b ↦ ENNReal.ofReal b * f b)
      have hinner : ∀ w₁ : Fin 3 → C(unitInterval, ℝ),
          ∫⁻ w₂, {w : Fin 3 →
            C(unitInterval, ℝ) | ∀ u ∈ dyadicPts (n + 1), r ≤ norm3Path x w u}.indicator
            (fun w ↦ f (norm3Path x w 1))
              (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) ∂(wiener3PathLaw t2) =
          {w : Fin 3 → C(unitInterval, ℝ) | ∀ u ∈ dyadicPts n, r ≤ norm3Path x w u}.indicator
            (fun w ↦ g (norm3Path x w 1)) w₁ := fun w₁ ↦ by
        by_cases h1 : ∀ u ∈ dyadicPts n, r ≤ norm3Path x w₁ u
        · let x₁ : EuclideanSpace ℝ (Fin 3) := x + WithLp.toLp 2 (fun i ↦ w₁ i 1)
          rw [Set.indicator_of_mem h1]
          change _ = g ‖x₁‖
          dsimp only [g]
          rw [← lintegral_dyadic_3d hr n ht2 (h1 1 (one_mem_dyadicPts n)) hf]
          refine lintegral_congr_ae ?_
          filter_upwards [ae_eval_zero_wiener3PathLaw t2] with w₂ hw₂0
          have hR : ∀ {u : unitInterval}, 0 < (u : ℝ) →
              norm3Path x (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i))
                ⟨(1 + (u : ℝ)) / 2, ⟨by linarith [u.property.1], by linarith [u.property.2]⟩⟩ =
                  norm3Path x₁ w₂ u := by
            intro u hu; simp only [norm3Path, ContinuousMap.coe_mk, x₁, add_assoc]
            congr 2; ext i; simp only [PiLp.add_apply]
            exact concatPath_half_right hp0 hp1 hp_half (w₁ i) (w₂ i) (hw₂0 i) hu
          have hL : ∀ u : unitInterval,
              norm3Path x (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i))
                ⟨(u : ℝ) / 2, ⟨by linarith [u.property.1], by linarith [u.property.2]⟩⟩ =
                    norm3Path x w₁ u := by
            intro u; simp only [norm3Path, ContinuousMap.coe_mk]
            congr 2; ext i
            exact concatPath_half_left hp0 hp1 hp_half (w₁ i) (w₂ i) u
          have hcat1 : norm3Path x (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) 1 =
            norm3Path x₁ w₂ 1 := by
            simpa using hR (u := 1) (by norm_num)
          have hiff : (∀ u ∈ dyadicPts (n + 1), r ≤
            norm3Path x (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) u) ↔
              (∀ u ∈ dyadicPts n, r ≤ norm3Path x₁ w₂ u) := by
            refine ⟨fun hd u hu ↦ ?_, fun hd u hu ↦ ?_⟩
            · have h := hd _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
              rwa [hR (pos_of_mem_dyadicPts hu)] at h
            · simp only [dyadicPts, Finset.mem_union, Finset.mem_image] at hu
              rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
              · rw [hL v]; exact h1 v hv
              · rw [hR (pos_of_mem_dyadicPts hv)]; exact hd v hv
          by_cases h2 : ∀ u ∈ dyadicPts n, r ≤ norm3Path x₁ w₂ u
          · rw [Set.indicator_of_mem (hiff.mpr h2), Set.indicator_of_mem h2, hcat1]
          · rw [Set.indicator_of_notMem (mt hiff.mp h2), Set.indicator_of_notMem h2]
        · rw [Set.indicator_of_notMem h1]
          refine (lintegral_eq_zero_iff (hm_ind.comp (hcat_m.comp
            (measurable_const.prodMk measurable_id)))).mpr
            (Eventually.of_forall fun w₂ ↦ ?_)
          change {w : Fin 3 → C(unitInterval, ℝ) |
              ∀ u ∈ dyadicPts (n + 1), r ≤ norm3Path x w u}.indicator
            (fun w ↦ f (norm3Path x w 1)) (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i)) = 0
          refine Set.indicator_of_notMem (fun hcat ↦ h1 fun u hu ↦ ?_) _
          have h := hcat _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
          have hL : norm3Path x (fun i ↦ concatUnitPath hp0 hp1 (w₁ i) (w₂ i))
              ⟨(u : ℝ) / 2, ⟨by linarith [u.property.1], by linarith [u.property.2]⟩⟩ =
                  norm3Path x w₁ u := by
            simp only [norm3Path, ContinuousMap.coe_mk]; congr 2; ext i
            exact concatPath_half_left hp0 hp1 hp_half (w₁ i) (w₂ i) u
          rwa [hL] at h
      have hg_m : Measurable g :=
        ENNReal.measurable_ofReal.inv.mul
          (measurable_killedIter r n (t2 : ℝ) (ENNReal.measurable_ofReal.mul hf))
      rw [lintegral_congr hinner, lintegral_dyadic_3d hr n ht2 hx hg_m]
      congr 1; simp only [killedIter, t2, NNReal.coe_div, NNReal.coe_ofNat, add_halves]
      refine killedIter_congr fun c hc ↦ ?_
      dsimp only [g]
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le hr hc)).ne'
        ENNReal.ofReal_ne_top, one_mul]
      simp only [t2, NNReal.coe_div, NNReal.coe_ofNat]

private lemma wiener3PathLaw_forall_gt_norm_and_eval_one {t : ℝ≥0} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) (hxr : r < ‖x‖)
    {A : Set ℝ} (hA : MeasurableSet A) (hAr : A ⊆ Set.Ioi r) :
    (wiener3PathLaw t) {w | (∀ u : unitInterval, r < norm3Path x w u) ∧ norm3Path x w 1 ∈ A} =
      ∫⁻ b in A, ENNReal.ofReal ((b / ‖x‖) *
        (heatGaussDensity (t : ℝ) (b - ‖x‖) - heatGaussDensity (t : ℝ) (‖x‖ + b - 2 * r))) := by
  have _ := isProbabilityMeasure_wienerPathLaw t
  have _ := isProbabilityMeasure_wiener3PathLaw t
  have hle_case : ∀ {r' : ℝ} (_hr' : 0 < r') (_hxr' : r' < ‖x‖) {B : Set ℝ}
      (_hB : MeasurableSet B) {M : ℝ} (_hBM : B ⊆ Set.Iic M),
      (wiener3PathLaw t) {w | (∀ u, r' ≤ norm3Path x w u) ∧ norm3Path x w 1 ∈ B} =
        (ENNReal.ofReal ‖x‖)⁻¹ * ∫⁻ γ, {γ : C(unitInterval, ℝ) | (∀ u, r' ≤ ‖x‖ + γ u) ∧
          ‖x‖ + γ 1 ∈ B}.indicator (fun γ ↦ ENNReal.ofReal (‖x‖ + γ 1)) γ
          ∂(scaledWienerPathLaw t) := by
    intro r' hr' hxr' B hB M hBM
    let f : ℝ → ℝ≥0∞ := B.indicator 1
    have hf : Measurable f := measurable_one.indicator hB
    let S3 : ℕ → Set (Fin 3 → C(unitInterval, ℝ)) := fun n ↦
      {w | ∀ u ∈ dyadicPts n, r' ≤ norm3Path x w u}
    let S1d : ℕ → Set C(unitInterval, ℝ) := fun n ↦
      {γ | (∀ s, 0 < ‖x‖ + γ s) ∧ ∀ u ∈ dyadicPts n, r' ≤ ‖x‖ + γ u}
    let F3 : ℕ → (Fin 3 → C(unitInterval, ℝ)) → ℝ≥0∞ := fun n w ↦
      (S3 n).indicator (fun w ↦ f (norm3Path x w 1)) w
    let F1 : ℕ → C(unitInterval, ℝ) → ℝ≥0∞ := fun n γ ↦
      (S1d n).indicator (fun γ ↦ ENNReal.ofReal (‖x‖ + γ 1) * f (‖x‖ + γ 1)) γ
    have hF3_m : ∀ n, Measurable (F3 n) := fun n ↦ by
      have hEq : S3 n = ⋂ u ∈ (dyadicPts n : Set unitInterval),
          (fun w ↦ norm3Path x w u) ⁻¹' Set.Ici r' := by ext w; simp [S3]
      exact (hf.comp (measurable_norm3_eval x 1)).indicator
        (hEq ▸ MeasurableSet.biInter (dyadicPts n).countable_toSet fun u _ ↦
          measurableSet_Ici.preimage (measurable_norm3_eval x u))
    have hF1_m : ∀ n, Measurable (F1 n) := fun n ↦ by
      have hEq : S1d n = {γ | ∀ s, 0 < ‖x‖ + γ s} ∩ ⋂ u ∈ (dyadicPts n : Set unitInterval),
          (fun γ : C(unitInterval, ℝ) ↦ ‖x‖ + γ u) ⁻¹' Set.Ici r' := by ext γ; simp [S1d]
      exact ((ENNReal.measurable_ofReal.mul hf).comp
        ((measurable_const_add ‖x‖).comp (ContinuousMap.measurable_eval 1))).indicator
        (hEq ▸ (isOpen_forall_gt_add ‖x‖ 0).measurableSet.inter
          (MeasurableSet.biInter (dyadicPts n).countable_toSet fun u _ ↦
            measurableSet_Ici.preimage
              ((measurable_const_add ‖x‖).comp (ContinuousMap.measurable_eval u))))
    have hF3_anti : Antitone F3 := fun m n hmn w ↦
      Set.indicator_le_indicator_of_subset
        (show S3 n ⊆ S3 m from fun _ hw u hu ↦ hw u (dyadicPts_mono hmn hu)) (fun _ ↦ zero_le) w
    have hF1_anti : Antitone F1 := fun m n hmn γ ↦
      Set.indicator_le_indicator_of_subset
        (show S1d n ⊆ S1d m from fun _ hγ ↦ ⟨hγ.1, fun u hu ↦ hγ.2 u (dyadicPts_mono hmn hu)⟩)
        (fun _ ↦ zero_le) γ
    have hF3_fin : ∫⁻ w, F3 0 w ∂(wiener3PathLaw t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun w ↦
        (Set.indicator_le_self _ _ w).trans (Set.indicator_le_self _ _ _)).trans
        (by rw [lintegral_const, measure_univ, mul_one])
    have hF1_fin : ∫⁻ γ, F1 0 γ ∂(scaledWienerPathLaw t) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
      (lintegral_mono (g := fun _ ↦ ENNReal.ofReal M) fun γ ↦ by
        dsimp only [F1]
        by_cases h1 : γ ∈ S1d 0
        · rw [Set.indicator_of_mem h1]
          by_cases h2 : ‖x‖ + γ 1 ∈ B
          · simp only [f, Set.indicator_of_mem h2, Pi.one_apply, mul_one]
            exact ENNReal.ofReal_le_ofReal (hBM h2)
          · simp [f, Set.indicator_of_notMem h2]
        · rw [Set.indicator_of_notMem h1]; exact zero_le).trans
          (by rw [lintegral_const, measure_univ, mul_one])
    have hinf_eq : ∫⁻ w, ⨅ n, F3 n w ∂(wiener3PathLaw t) =
        (ENNReal.ofReal ‖x‖)⁻¹ * ∫⁻ γ, ⨅ n, F1 n γ ∂(scaledWienerPathLaw t) := by
      have hntop : (ENNReal.ofReal ‖x‖)⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (lt_trans hr' hxr')).ne'
      rw [lintegral_iInf hF3_m hF3_anti hF3_fin, lintegral_iInf hF1_m hF1_anti hF1_fin,
        ENNReal.mul_iInf (fun h ↦ absurd h hntop)]
      exact iInf_congr fun n ↦ by
        rw [lintegral_dyadic_3d hr' n ht hxr'.le hf,
          lintegral_dyadic_1d hr' n ht hxr'.le (f := fun b ↦ ENNReal.ofReal b * f b)
            (ENNReal.measurable_ofReal.mul hf)]
    let T3 : Set (Fin 3 → C(unitInterval, ℝ)) :=
      {w | (∀ u, r' ≤ norm3Path x w u) ∧ norm3Path x w 1 ∈ B}
    let T1 : Set C(unitInterval, ℝ) := {γ | (∀ u, r' ≤ ‖x‖ + γ u) ∧ ‖x‖ + γ 1 ∈ B}
    have h3_lim : (fun w ↦ ⨅ n, F3 n w) = T3.indicator 1 := by
      ext w
      have hiff := forall_unitInterval_le_iff_dyadic (g := norm3Path x w) (r := r')
      by_cases h1 : ∀ u, r' ≤ norm3Path x w u
      · by_cases h2 : norm3Path x w 1 ∈ B
        · have hmem : w ∈ T3 := ⟨h1, h2⟩
          rw [Set.indicator_of_mem hmem, Pi.one_apply]
          exact ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
            (fun n ↦ by
              dsimp only [F3, f]
              rw [Set.indicator_of_mem (show w ∈ S3 n from hiff.mp h1 n),
                Set.indicator_of_mem h2, Pi.one_apply])
            (fun y hy ↦ ⟨0, by
              dsimp only [F3, f]
              rw [Set.indicator_of_mem (show w ∈ S3 0 from hiff.mp h1 0),
                Set.indicator_of_mem h2, Pi.one_apply]; exact hy⟩)
        · have hnm : w ∉ T3 := fun h ↦ h2 h.2
          rw [Set.indicator_of_notMem hnm]
          exact le_antisymm ((iInf_le _ 0).trans (by
            dsimp only [F3, f]
            by_cases hm0 : w ∈ S3 0
            · rw [Set.indicator_of_mem hm0, Set.indicator_of_notMem h2]
            · rw [Set.indicator_of_notMem hm0])) zero_le
      · obtain ⟨n, hn⟩ := not_forall.mp (mt hiff.mpr h1)
        have hnm : w ∉ T3 := fun h ↦ h1 h.1
        rw [Set.indicator_of_notMem hnm]
        exact le_antisymm ((iInf_le _ n).trans (by
          dsimp only [F3]; rw [Set.indicator_of_notMem (show w ∉ S3 n from hn)])) zero_le
    have h1_lim : (fun γ ↦ ⨅ n, F1 n γ) =
        T1.indicator (fun γ ↦ ENNReal.ofReal (‖x‖ + γ 1)) := by
      ext γ
      let cx : C(unitInterval, ℝ) := ⟨fun _ ↦ ‖x‖, continuous_const⟩
      have hiff := forall_unitInterval_le_iff_dyadic (g := cx + γ) (r := r')
      by_cases h1 : ∀ u, r' ≤ ‖x‖ + γ u
      · have hpos : ∀ s, 0 < ‖x‖ + γ s := fun s ↦ lt_of_lt_of_le hr' (h1 s)
        by_cases h2 : ‖x‖ + γ 1 ∈ B
        · have hmem : γ ∈ T1 := ⟨h1, h2⟩
          rw [Set.indicator_of_mem hmem]
          exact ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
            (fun n ↦ by
              dsimp only [F1, f]
              rw [Set.indicator_of_mem (show γ ∈ S1d n from ⟨hpos, hiff.mp h1 n⟩),
                Set.indicator_of_mem h2, Pi.one_apply, mul_one])
            (fun y hy ↦ ⟨0, by
              dsimp only [F1, f]
              rw [Set.indicator_of_mem (show γ ∈ S1d 0 from ⟨hpos, hiff.mp h1 0⟩),
                Set.indicator_of_mem h2, Pi.one_apply, mul_one]; exact hy⟩)
        · have hnm : γ ∉ T1 := fun h ↦ h2 h.2
          rw [Set.indicator_of_notMem hnm]
          exact le_antisymm ((iInf_le _ 0).trans (by
            dsimp only [F1, f]
            by_cases hm0 : γ ∈ S1d 0
            · rw [Set.indicator_of_mem hm0, Set.indicator_of_notMem h2, mul_zero]
            · rw [Set.indicator_of_notMem hm0])) zero_le
      · obtain ⟨n, hn⟩ := not_forall.mp (mt hiff.mpr h1)
        have hnm : γ ∉ T1 := fun h ↦ h1 h.1
        rw [Set.indicator_of_notMem hnm]
        exact le_antisymm ((iInf_le _ n).trans (by
          dsimp only [F1]
          rw [Set.indicator_of_notMem (show γ ∉ S1d n from fun h ↦ hn h.2)])) zero_le
    have hT3_m : MeasurableSet T3 :=
      (isClosed_forall_le_norm3 x r').measurableSet.inter (hB.preimage (measurable_norm3_eval x 1))
    rw [h3_lim, h1_lim, lintegral_indicator_one hT3_m] at hinf_eq
    exact hinf_eq
  have hlt_bdd : ∀ {B : Set ℝ} (_hB : MeasurableSet B) (_hBr : B ⊆ Set.Ioi r) {M : ℝ}
      (_hBM : B ⊆ Set.Iic M),
      (wiener3PathLaw t) {w | (∀ u, r < norm3Path x w u) ∧ norm3Path x w 1 ∈ B} =
        ∫⁻ b in B, ENNReal.ofReal ((b / ‖x‖) *
          (heatGaussDensity (t : ℝ) (b - ‖x‖) - heatGaussDensity (t : ℝ) (‖x‖ + b - 2 * r))) := by
    intro B hB hBr M hBM
    let ρ : ℕ → ℝ := fun m ↦ r + (‖x‖ - r) / (m + 2 : ℝ)
    have hρ_gt : ∀ m, r < ρ m :=
      fun m ↦ by dsimp only [ρ]; linarith [div_pos (sub_pos.mpr hxr) (by positivity : (0 : ℝ) < m +
        2)]
    have hρ_lt : ∀ m, ρ m < ‖x‖ := fun m ↦ by
      dsimp only [ρ]; linarith [div_lt_self (sub_pos.mpr hxr) (by linarith : (1 : ℝ) < m + 2)]
    have hρ_anti : Antitone ρ := fun m n hmn ↦ by dsimp only [ρ]; gcongr
    have hρ_tend : Tendsto ρ atTop (𝓝 r) := by
      simpa [ρ] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun m : ℕ ↦ (‖x‖ - r) / ((m : ℝ) + 2)) atTop (𝓝 0))
    let E3 : ℕ → Set (Fin 3 → C(unitInterval, ℝ)) := fun m ↦
      {w | (∀ u, ρ m ≤ norm3Path x w u) ∧ norm3Path x w 1 ∈ B}
    have hE3_mono : Monotone E3 := fun m n hmn w ⟨h1, h2⟩ ↦ ⟨fun u ↦ (hρ_anti hmn).trans (h1 u), h2⟩
    have hE3_union : (⋃ m, E3 m) = {w | (∀ u, r < norm3Path x w u) ∧ norm3Path x w 1 ∈ B} := by
      ext w; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E3]
      refine ⟨fun ⟨m, h1, h2⟩ ↦ ⟨fun u ↦ lt_of_lt_of_le (hρ_gt m) (h1 u), h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      obtain ⟨m, hm⟩ :=
        (hρ_tend.eventually (Iio_mem_nhds
          ((forall_gt_iff_lt_pathMin (norm3Path x w) r).mp h1))).exists
      exact ⟨m, (forall_le_iff_le_pathMin (norm3Path x w) (ρ m)).mpr hm.le, h2⟩
    rw [← hE3_union, hE3_mono.measure_iUnion]
    let S1 : ℕ → Set C(unitInterval, ℝ) := fun m ↦
      {γ | (∀ u, ρ m ≤ ‖x‖ + γ u) ∧ ‖x‖ + γ 1 ∈ B}
    let G1 : ℕ → C(unitInterval, ℝ) → ℝ≥0∞ := fun m γ ↦
      (S1 m).indicator (fun γ ↦ ENNReal.ofReal (‖x‖ + γ 1)) γ
    have hG1_m : ∀ m, Measurable (G1 m) := fun m ↦
      (ENNReal.measurable_ofReal.comp
        ((measurable_const_add ‖x‖).comp (ContinuousMap.measurable_eval 1))).indicator
        ((isClosed_forall_le_add ‖x‖ (ρ m)).measurableSet.inter
          (hB.preimage ((measurable_const_add ‖x‖).comp (ContinuousMap.measurable_eval 1))))
    have hG1_mono : Monotone G1 := fun m n hmn γ ↦
      Set.indicator_le_indicator_of_subset
        (show S1 m ⊆ S1 n from fun _ hγ ↦ ⟨fun u ↦ (hρ_anti hmn).trans (hγ.1 u), hγ.2⟩)
        (fun _ ↦ zero_le) γ
    have hG1_sup : (fun γ ↦ ⨆ m, G1 m γ) =
        {γ | (∀ u, r < ‖x‖ + γ u) ∧
          ‖x‖ + γ 1 ∈ B}.indicator (fun γ ↦ ENNReal.ofReal (‖x‖ + γ 1)) := by
      ext γ
      let cx : C(unitInterval, ℝ) := ⟨fun _ ↦ ‖x‖, continuous_const⟩
      let Slim : Set C(unitInterval, ℝ) := {γ | (∀ u, r < ‖x‖ + γ u) ∧ ‖x‖ + γ 1 ∈ B}
      change (⨆ m, G1 m γ) = Slim.indicator (fun γ ↦ ENNReal.ofReal (‖x‖ + γ 1)) γ
      by_cases h : γ ∈ Slim
      · rw [Set.indicator_of_mem h]
        obtain ⟨m₀, hm₀⟩ := (hρ_tend.eventually (Iio_mem_nhds
          ((forall_gt_iff_lt_pathMin (cx + γ) r).mp h.1))).exists
        refine le_antisymm (iSup_le fun m ↦ Set.indicator_le_self _ _ γ) (le_iSup_of_le m₀ ?_)
        have hm₀' : γ ∈ S1 m₀ := ⟨(forall_le_iff_le_pathMin (cx + γ) (ρ m₀)).mpr hm₀.le, h.2⟩
        dsimp only [G1]; rw [Set.indicator_of_mem hm₀']
      · rw [Set.indicator_of_notMem h]
        refine le_antisymm (iSup_le fun m ↦ ?_) zero_le
        have hnm : γ ∉ S1 m := fun hm ↦ h ⟨fun u ↦ lt_of_lt_of_le (hρ_gt m) (hm.1 u), hm.2⟩
        dsimp only [G1]; rw [Set.indicator_of_notMem hnm]
    have hterm : ∀ m, (wiener3PathLaw t) (E3 m) =
        (ENNReal.ofReal ‖x‖)⁻¹ * ∫⁻ γ, G1 m γ ∂(scaledWienerPathLaw t) := fun m ↦
      hle_case (hr.trans (hρ_gt m)) (hρ_lt m) hB hBM
    simp_rw [hterm, ← ENNReal.mul_iSup]
    rw [← lintegral_iSup hG1_m hG1_mono, hG1_sup]
    have hm_ev : Measurable (fun γ : C(unitInterval, ℝ) ↦ ‖x‖ + γ 1) :=
      (measurable_const_add ‖x‖).comp (ContinuousMap.measurable_eval 1)
    have hrew : ∫⁻ γ, {γ | (∀ u, r < ‖x‖ + γ u) ∧ ‖x‖ + γ 1 ∈ B}.indicator
          (fun γ ↦ ENNReal.ofReal (‖x‖ + γ 1)) γ ∂(scaledWienerPathLaw t) =
        ∫⁻ b, B.indicator ENNReal.ofReal b
          ∂(((scaledWienerPathLaw t).restrict {γ | ∀ u, r < ‖x‖ + γ u}).map
            (fun γ ↦ ‖x‖ + γ 1)) := by
      rw [lintegral_map (ENNReal.measurable_ofReal.indicator hB) hm_ev,
        ← lintegral_indicator (isOpen_forall_gt_add ‖x‖ r).measurableSet]
      refine lintegral_congr fun γ ↦ ?_
      by_cases h1 : γ ∈ {γ : C(unitInterval, ℝ) | ∀ u, r < ‖x‖ + γ u}
      · by_cases h2 : ‖x‖ + γ 1 ∈ B
        · have h12 : γ ∈ {γ : C(unitInterval, ℝ) | (∀ u, r < ‖x‖ + γ u) ∧ ‖x‖ + γ 1 ∈ B} := ⟨h1, h2⟩
          rw [Set.indicator_of_mem h12, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h12 : γ ∉ {γ : C(unitInterval, ℝ) | (∀ u, r < ‖x‖ + γ u) ∧ ‖x‖ + γ 1 ∈ B} :=
            fun h ↦ h2 h.2
          rw [Set.indicator_of_notMem h12, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
      · have h12 : γ ∉ {γ : C(unitInterval, ℝ) | (∀ u, r < ‖x‖ + γ u) ∧ ‖x‖ + γ 1 ∈ B} :=
          fun h ↦ h1 h.1
        rw [Set.indicator_of_notMem h12, Set.indicator_of_notMem h1]
    have hm_den : Measurable (fun b : ℝ ↦ (Set.Ioi r).indicator (fun b ↦ ENNReal.ofReal
        (heatGaussDensity (t : ℝ) (b - ‖x‖) - heatGaussDensity (t : ℝ) (‖x‖ + b - 2 * r))) b) :=
      (ENNReal.measurable_ofReal.comp (((measurable_heatGaussDensity (t : ℝ)).comp
        (measurable_id.sub_const ‖x‖)).sub ((measurable_heatGaussDensity (t : ℝ)).comp
        ((measurable_const.add measurable_id).sub_const (2 * r))))).indicator measurableSet_Ioi
    rw [hrew, map_eval_one_restrict_gt_wienerPathLaw ht hxr,
      lintegral_withDensity_eq_lintegral_mul volume hm_den (ENNReal.measurable_ofReal.indicator hB),
      ← lintegral_const_mul _ (hm_den.mul (ENNReal.measurable_ofReal.indicator hB)),
      ← lintegral_indicator hB]
    refine lintegral_congr fun b ↦ ?_
    by_cases hb : b ∈ B
    · have hb_pos : 0 < b := hr.trans (hBr hb)
      have hx_pos : 0 < ‖x‖ := hr.trans hxr
      rw [Pi.mul_apply, Set.indicator_of_mem hb, Set.indicator_of_mem hb,
        Set.indicator_of_mem (hBr hb),
        div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hb_pos.le,
        ENNReal.ofReal_inv_of_pos hx_pos]; ring
    · simp [Pi.mul_apply, Set.indicator_of_notMem hb]
  let An : ℕ → Set ℝ := fun m ↦ A ∩ Set.Iic (m + 1 : ℝ)
  have hAn_mono : Monotone An := fun m n hmn ↦
    Set.inter_subset_inter_right A
      (Set.Iic_subset_Iic.mpr (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have hEv_union : (⋃ m, {w : Fin 3 → C(unitInterval, ℝ) |
      (∀ u, r < norm3Path x w u) ∧ norm3Path x w 1 ∈ An m}) =
      {w | (∀ u, r < norm3Path x w u) ∧ norm3Path x w 1 ∈ A} := by
    ext w; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic, An]
    exact ⟨fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
      let ⟨m, hm⟩ := exists_nat_gt (norm3Path x w 1); ⟨m, h1, h2, by linarith⟩⟩
  rw [← hEv_union, (show Monotone (fun m ↦ {w : Fin 3 → C(unitInterval, ℝ) |
      (∀ u, r < norm3Path x w u) ∧ norm3Path x w 1 ∈ An m}) from
      fun m n hmn w ⟨h1, h2⟩ ↦ ⟨h1, hAn_mono hmn h2⟩).measure_iUnion]
  let ker : ℝ → ℝ≥0∞ := fun b ↦ ENNReal.ofReal ((b / ‖x‖) *
    (heatGaussDensity (t : ℝ) (b - ‖x‖) - heatGaussDensity (t : ℝ) (‖x‖ + b - 2 * r)))
  have hker_m : Measurable ker := ENNReal.measurable_ofReal.comp ((measurable_id.div_const ‖x‖).mul
    (((measurable_heatGaussDensity (t : ℝ)).comp (measurable_id.sub_const ‖x‖)).sub
      ((measurable_heatGaussDensity (t : ℝ)).comp
        ((measurable_const.add measurable_id).sub_const (2 * r)))))
  have hstep_A : ∀ m : ℕ, (wiener3PathLaw t) {w | (∀ u, r < norm3Path x w u) ∧
    norm3Path x w 1 ∈ An m} =
      ∫⁻ b, (An m).indicator ker b := fun m ↦ by
    rw [hlt_bdd (hA.inter measurableSet_Iic)
      (Set.inter_subset_left.trans hAr) Set.inter_subset_right,
      lintegral_indicator (hA.inter measurableSet_Iic)]
  simp_rw [hstep_A]
  rw [← lintegral_iSup (fun m ↦ hker_m.indicator (hA.inter measurableSet_Iic))
      (fun m n hmn b ↦ Set.indicator_le_indicator_of_subset (hAn_mono hmn) (fun _ ↦ zero_le) b),
    ← lintegral_indicator hA]
  refine lintegral_congr fun b ↦ ?_
  by_cases hb : b ∈ A
  · rw [Set.indicator_of_mem hb]
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt b
    exact le_antisymm (iSup_le fun m ↦ Set.indicator_le_self _ _ b)
      (le_iSup_of_le m₀ (by rw [Set.indicator_of_mem (show b ∈ An m₀ from
        ⟨hb, Set.mem_Iic.mpr (by linarith)⟩)]))
  · rw [Set.indicator_of_notMem hb]
    exact le_antisymm (iSup_le fun m ↦ by
      rw [Set.indicator_of_notMem (show b ∉ An m from fun h ↦ hb h.1)]) zero_le

/-- **Killed three-dimensional Bessel transition density**: for independent three-dimensional
Brownian motion `piGluedWienerProcess (Fin 3)` starting from `x : EuclideanSpace ℝ (Fin 3)` with
`0 < r < ‖x‖`, time `t > 0`, and measurable `A ⊆ (r, ∞)`, the joint probability that the radial
norm stays strictly above `r` on `[0, t]` and lands in `A` at time `t` equals
`∫⁻ b in A, ENNReal.ofReal ((b / ‖x‖) * (heatGaussDensity t (b - ‖x‖) - heatGaussDensity t (‖x‖ +
  b - 2 * r)))`. -/
theorem measure_forall_Icc_gt_norm_and_eval_mem_piGluedWiener {t : ℝ≥0} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) (hxr : r < ‖x‖)
    {A : Set ℝ} (hA : MeasurableSet A) (hAr : A ⊆ Set.Ioi r) :
    (piGluedWienerMeasure (Fin 3))
        {ω | (∀ s ∈ Set.Icc 0 t, r < ‖x +
          WithLp.toLp 2 (fun i ↦ piGluedWienerProcess (Fin 3) i s ω)‖) ∧
          ‖x + WithLp.toLp 2 (fun i ↦ piGluedWienerProcess (Fin 3) i t ω)‖ ∈ A} =
      ∫⁻ b in A, ENNReal.ofReal ((b / ‖x‖) *
        (heatGaussDensity (t : ℝ) (b - ‖x‖) - heatGaussDensity (t : ℝ) (‖x‖ + b - 2 * r))) := by
  let Φ : (Fin 3 → ℕ → C(unitInterval, ℝ)) → Fin 3 → C(unitInterval, ℝ) :=
    fun ω i ↦ scalePath t gluedWienerProcess continuous_gluedWienerProcess (ω i)
  have hΦ_m : Measurable Φ := measurable_pi_iff.mpr fun i ↦
    (measurable_scalePath t measurable_gluedWienerProcess continuous_gluedWienerProcess).comp
      (measurable_pi_apply i)
  have hΦ_map : (piGluedWienerMeasure (Fin 3)).map Φ = wiener3PathLaw t := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin 3 ↦ stdWienerInfinitePi)
      (f := fun (_ : Fin 3) ↦ scalePath t gluedWienerProcess continuous_gluedWienerProcess)
      (fun _ ↦ (measurable_scalePath t measurable_gluedWienerProcess
        continuous_gluedWienerProcess).aemeasurable)
    rw [piGluedWienerMeasure_def, wiener3PathLaw, h]
    exact congrArg Measure.pi (funext fun _ ↦
      map_scalePath_eq_wienerPathLaw isBrownianReal_gluedWienerProcess
        measurable_gluedWienerProcess continuous_gluedWienerProcess ht)
  have hEv_m : MeasurableSet {w : Fin 3 → C(unitInterval, ℝ) |
      (∀ u, r < norm3Path x w u) ∧ norm3Path x w 1 ∈ A} :=
    (isOpen_forall_gt_norm3 x r).measurableSet.inter (hA.preimage (measurable_norm3_eval x 1))
  rw [← wiener3PathLaw_forall_gt_norm_and_eval_one ht hr hxr hA hAr, ← hΦ_map,
    Measure.map_apply hΦ_m hEv_m]
  congr 1; ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Φ, norm3Path_apply, scalePath_apply,
    Set.Icc.coe_one, one_mul, NNReal.mk_coe, piGluedWienerProcess_apply]
  refine and_congr ⟨fun h u ↦ h _ ⟨zero_le, ?_⟩, fun h s hs ↦ ?_⟩ Iff.rfl
  · exact NNReal.coe_le_coe.mp (by simpa using mul_le_of_le_one_left t.coe_nonneg u.property.2)
  · have hmem : (s : ℝ) / (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg s.coe_nonneg (NNReal.coe_pos.mpr ht).le,
        (div_le_one (NNReal.coe_pos.mpr ht)).mpr (NNReal.coe_le_coe.mpr hs.2)⟩
    simpa [div_mul_cancel₀ _ (NNReal.coe_pos.mpr ht).ne'] using h ⟨(s : ℝ) / (t : ℝ), hmem⟩

/-- Restriction and rescaling `u ↦ γ (u * T)` of a path on `[0, 1]` to `[0, T]`. -/
def resPath (T : unitInterval) (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun u ↦ γ ⟨(u : ℝ) *
      (T : ℝ), ⟨mul_nonneg u.property.1 T.property.1, by nlinarith [u.property.1, u.property.2,
          T.property.1,
    T.property.2]⟩⟩,
    γ.continuous.comp (Continuous.subtype_mk (continuous_subtypeVal.mul continuous_const) _)⟩

/-- Pointwise evaluation of `resPath`. -/
@[simp]
theorem resPath_apply (T : unitInterval) (γ : C(unitInterval, ℝ)) (u : unitInterval) :
    resPath T γ u =
      γ ⟨(u : ℝ) * (T : ℝ), ⟨mul_nonneg u.property.1 T.property.1, by nlinarith [u.property.1,
          u.property.2, T.property.1,
        T.property.2]⟩⟩ := by rfl

/-- Continuity of `resPath T`. -/
theorem continuous_resPath (T : unitInterval) : Continuous (resPath T) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    continuous_eval.comp (continuous_fst.prodMk
      (Continuous.subtype_mk ((continuous_subtypeVal.comp continuous_snd).mul continuous_const) _))

private def idPath : C(unitInterval, ℝ) := ⟨fun u ↦ (u : ℝ), continuous_subtypeVal⟩

private lemma map_resPath_stdBrownianBridgeMeasure {T : unitInterval}
    (hT0 : 0 < (T : ℝ)) (hT1 : (T : ℝ) < 1) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (resPath T) =
      (scaledWienerPathLaw ⟨(T : ℝ), T.property.1⟩).withDensity fun γ ↦
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) * heatGaussDensity (1 - (T : ℝ)) (γ 1)) := by
  let t₁ : ℝ≥0 := ⟨(T : ℝ), T.property.1⟩
  let t₂ : ℝ≥0 := ⟨1 - (T : ℝ), sub_nonneg.mpr T.property.2⟩
  have ht₁ : 0 < t₁ := NNReal.coe_pos.mp hT0
  have ht₂ : 0 < t₂ := NNReal.coe_pos.mp (sub_pos.mpr hT1)
  have ht12 : t₁ + t₂ = 1 := by ext; change (T : ℝ) + (1 - (T : ℝ)) = 1; ring
  have _ := isProbabilityMeasure_wienerPathLaw t₁
  have _ := isProbabilityMeasure_wienerPathLaw t₂
  let ρ : C(unitInterval, ℝ) → ℝ := fun γ ↦
    Real.sqrt (2 * Real.pi) * heatGaussDensity (1 - (T : ℝ)) (γ 1)
  have hρ_nonneg : ∀ γ, 0 ≤ ρ γ := fun γ ↦
    mul_nonneg (Real.sqrt_nonneg _) (heatGaussDensity_nonneg _ _)
  have hρ_le : ∀ γ, ρ γ ≤ Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi * (1 - (T : ℝ))) :=
    fun γ ↦ by
      dsimp only [ρ]
      rw [heatGaussDensity_of_pos (sub_pos.mpr hT1)]
      have h1 : Real.exp (-(γ 1) ^ 2 / (2 * (1 - (T : ℝ)))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by linarith))
      calc Real.sqrt (2 * Real.pi) *
            (1 / Real.sqrt (2 * Real.pi * (1 - (T : ℝ))) *
              Real.exp (-(γ 1) ^ 2 / (2 * (1 - (T : ℝ)))))
          ≤ Real.sqrt (2 * Real.pi) * (1 / Real.sqrt (2 * Real.pi * (1 - (T : ℝ))) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
              (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi * (1 - (T : ℝ))) := by ring
  have hρ_m : Measurable ρ :=
    measurable_const.mul ((measurable_heatGaussDensity _).comp (ContinuousMap.measurable_eval 1))
  let μ₁ : Measure C(unitInterval, ℝ) :=
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (resPath T)
  let μ₂ : Measure C(unitInterval, ℝ) :=
    (scaledWienerPathLaw t₁).withDensity (fun γ ↦ ENNReal.ofReal (ρ γ))
  have _ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (continuous_resPath T).measurable.aemeasurable).mpr
      inferInstance
  have _ : IsFiniteMeasure μ₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_top_iff_ne_top.mpr <| ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
      (lintegral_mono (μ := scaledWienerPathLaw t₁) (g := fun _ ↦
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi * (1 - (T : ℝ)))))
        fun γ ↦ ENNReal.ofReal_le_ofReal (hρ_le γ)).trans
        (by rw [lintegral_const, measure_univ, mul_one])⟩
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  let C : ℝ := ‖f‖
  have hf_bd : ∀ γ, ‖f γ‖ ≤ C := fun γ ↦ f.norm_coe_le_norm γ
  have hC_nn : 0 ≤ C := norm_nonneg f
  have hev1_cont : Continuous (fun γ : C(unitInterval, ℝ) ↦ γ 1) :=
    continuous_eval.comp (continuous_id.prodMk continuous_const)
  let g₁ : ℝ → ℝ := fun z ↦
    (∫ β, f (resPath T β + (z * (T : ℝ)) • idPath)
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) * heatGaussDensity 1 z
  let g₂ : ℝ → ℝ := fun z ↦
    ∫ γ₁, f γ₁ * heatGaussDensity (1 - (T : ℝ)) (z - γ₁ 1) ∂(scaledWienerPathLaw t₁)
  have hg₁_cont : Continuous g₁ := by
    refine Continuous.mul ?_ (continuous_heatGaussDensity 1)
    refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ C)
      (fun z ↦ (f.continuous.comp
        ((continuous_resPath T).add continuous_const)).aestronglyMeasurable)
      (fun z ↦ Eventually.of_forall fun β ↦ hf_bd _) (integrable_const C)
      (Eventually.of_forall fun β ↦ f.continuous.comp
        (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)))
  have hg₂_cont : Continuous g₂ := by
    let B : ℝ := C / Real.sqrt (2 * Real.pi * (1 - (T : ℝ)))
    refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ B)
      (fun z ↦ (f.continuous.mul ((continuous_heatGaussDensity _).comp
        (continuous_const.sub hev1_cont))).aestronglyMeasurable)
      (fun z ↦ Eventually.of_forall fun γ₁ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatGaussDensity_nonneg _ _)]
        have hle : heatGaussDensity (1 - (T : ℝ)) (z - γ₁ 1) ≤
            1 / Real.sqrt (2 * Real.pi * (1 - (T : ℝ))) := by
          rw [heatGaussDensity_of_pos (sub_pos.mpr hT1)]
          exact mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg _)) (by linarith)))
        calc |f γ₁| * heatGaussDensity (1 - (T : ℝ)) (z - γ₁ 1)
            ≤ C * (1 / Real.sqrt (2 * Real.pi * (1 - (T : ℝ)))) :=
              mul_le_mul (hf_bd γ₁) hle (heatGaussDensity_nonneg _ _) hC_nn
          _ = B := by ring)
      (integrable_const B)
      (Eventually.of_forall fun γ₁ ↦ continuous_const.mul
        ((continuous_heatGaussDensity _).comp (continuous_id.sub continuous_const)))
  have hgauss_int : ∀ {s : ℝ} (hs : 0 < s), Integrable (heatGaussDensity s) volume :=
    fun {s} hs ↦ by
    have h := integrable_gaussianPDFReal 0 (NNReal.mk s hs.le)
    exact h.congr (Eventually.of_forall fun x ↦ (heatGaussDensity_eq_gaussianPDFReal hs x).symm)
  have hg₁_int : Integrable g₁ volume := by
    refine ((hgauss_int zero_lt_one).const_mul C).mono' hg₁_cont.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatGaussDensity_nonneg _ _)]
    refine mul_le_mul_of_nonneg_right ?_ (heatGaussDensity_nonneg _ _)
    rw [← Real.norm_eq_abs]
    calc ‖∫ β, f (resPath T β + (z * (T : ℝ)) • idPath)
            ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))‖
        ≤ ∫ β, ‖f (resPath T β + (z * (T : ℝ)) • idPath)‖
            ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) :=
              norm_integral_le_integral_norm _
      _ ≤ ∫ _ : C(unitInterval, ℝ), C ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const C)
            (Eventually.of_forall fun β ↦ hf_bd _)
      _ = C := by simp
  have hprod_int : Integrable (fun p : C(unitInterval, ℝ) × ℝ ↦
      f p.1 * heatGaussDensity (1 - (T : ℝ)) (p.2 - p.1 1))
      ((scaledWienerPathLaw t₁).prod volume) := by
    have hcont_p : Continuous (fun p : C(unitInterval, ℝ) × ℝ ↦
        f p.1 * heatGaussDensity (1 - (T : ℝ)) (p.2 - p.1 1)) :=
      (f.continuous.comp continuous_fst).mul
        ((continuous_heatGaussDensity _).comp (continuous_snd.sub (hev1_cont.comp continuous_fst)))
    rw [integrable_prod_iff hcont_p.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun γ₁ ↦
      ((hgauss_int (sub_pos.mpr hT1)).comp_sub_right (γ₁ 1)).const_mul (f γ₁), ?_⟩
    refine (integrable_const (C * ∫ z, heatGaussDensity (1 - (T : ℝ)) z)).mono' ?_ ?_
    · exact Continuous.aestronglyMeasurable (by
        have hEq : (fun γ₁ : C(unitInterval, ℝ) ↦ ∫ z, ‖f γ₁ * heatGaussDensity (1 - (T : ℝ)) (z -
          γ₁ 1)‖) =
            fun γ₁ ↦ |f γ₁| * ∫ z, heatGaussDensity (1 - (T : ℝ)) z := by
          ext γ₁; simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatGaussDensity_nonneg _ _),
            integral_const_mul, integral_sub_right_eq_self]
        rw [hEq]; exact (continuous_abs.comp f.continuous).mul continuous_const)
    · refine Eventually.of_forall fun γ₁ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatGaussDensity_nonneg _ _),
        integral_const_mul, integral_sub_right_eq_self]
      exact mul_le_mul_of_nonneg_right (hf_bd γ₁)
        (integral_nonneg fun _ ↦ heatGaussDensity_nonneg _ _)
  have hg₂_int : Integrable g₂ volume := hprod_int.integral_prod_right
  have hset_eq : ∀ A : Set ℝ, MeasurableSet A → ∫ z in A, g₁ z = ∫ z in A, g₂ z := fun A hA ↦ by
    have hL : ∫ γ, A.indicator (1 : ℝ → ℝ) (γ 1) * f (resPath T γ)
        ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)) = ∫ z in A, g₁ z := by
      have hpair : (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
            (fun γ ↦ (bridgeProjCLM γ, γ 1)) =
          (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).prod (gaussianReal 0 1) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map bridgeProjCLM.continuous.measurable.aemeasurable
          (ContinuousMap.measurable_eval 1).aemeasurable).mp indepFun_bridgeProjCLM_eval_one,
          coe_stdBrownianBridgeMeasure, ← wienerPathLaw_one, map_eval_one_wienerPathLaw zero_lt_one]
      have hrec : ∀ γ : C(unitInterval, ℝ),
          resPath T γ = resPath T (bridgeProjCLM γ) + ((γ 1) * (T : ℝ)) • idPath := fun γ ↦ by
        ext u; simp [resPath, bridgeProjCLM_apply, idPath]; ring
      have hF_m : Measurable (fun p : C(unitInterval, ℝ) × ℝ ↦
          A.indicator (1 : ℝ → ℝ) p.2 * f (resPath T p.1 + (p.2 * (T : ℝ)) • idPath)) :=
        (measurable_one.indicator hA |>.comp measurable_snd).mul
          (f.continuous.measurable.comp (((continuous_resPath T).comp continuous_fst).add
            (((continuous_snd.mul continuous_const).smul continuous_const))).measurable)
      have hF_int : Integrable (fun p : C(unitInterval, ℝ) × ℝ ↦
          A.indicator (1 : ℝ → ℝ) p.2 * f (resPath T p.1 + (p.2 * (T : ℝ)) • idPath))
          ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).prod (gaussianReal 0 1)) := by
        refine (integrable_const C).mono' hF_m.aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |A.indicator (1 : ℝ → ℝ) p.2| ≤ 1 := by
          by_cases hp : p.2 ∈ A <;> simp [Set.indicator, hp]
        exact (mul_le_mul h1 (hf_bd _) (abs_nonneg _) zero_le_one).trans (by simp)
      calc ∫ γ, A.indicator (1 : ℝ → ℝ) (γ 1) * f (resPath T γ)
              ∂(stdWienerMeasure : Measure C(unitInterval, ℝ))
          = ∫ γ, A.indicator (1 : ℝ → ℝ) (γ 1) *
              f (resPath T (bridgeProjCLM γ) + ((γ 1) * (T : ℝ)) • idPath)
              ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
            congr 1; ext γ; rw [hrec γ]
        _ = ∫ p, A.indicator (1 : ℝ → ℝ) p.2 * f (resPath T p.1 + (p.2 * (T : ℝ)) • idPath)
              ∂((stdBrownianBridgeMeasure : Measure C(unitInterval,
                ℝ)).prod (gaussianReal 0 1)) := by
            rw [← hpair, integral_map (bridgeProjCLM.continuous.measurable.prodMk
              (ContinuousMap.measurable_eval 1)).aemeasurable hF_m.aestronglyMeasurable]
        _ = ∫ z, A.indicator (1 : ℝ → ℝ) z *
              (∫ β, f (resPath T β + (z * (T : ℝ)) • idPath)
                ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) ∂(gaussianReal 0 1) := by
            rw [integral_prod_symm _ hF_int]
            exact integral_congr_ae (Eventually.of_forall fun z ↦
              integral_const_mul (A.indicator (1 : ℝ → ℝ) z) _)
        _ = ∫ z, A.indicator g₁ z := by
            rw [gaussianReal_eq_withDensity_heatGauss zero_lt_one, NNReal.coe_one,
              integral_withDensity_eq_integral_toReal_smul
                (f := fun z ↦ ENNReal.ofReal (heatGaussDensity 1 z))
                (ENNReal.measurable_ofReal.comp (measurable_heatGaussDensity 1))
                (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            dsimp only
            rw [ENNReal.toReal_ofReal (heatGaussDensity_nonneg _ _), smul_eq_mul]
            by_cases hz : z ∈ A <;> simp [g₁, Set.indicator, hz]; ring
        _ = ∫ z in A, g₁ z := integral_indicator hA
    have hR : ∫ γ, A.indicator (1 : ℝ → ℝ) (γ 1) * f (resPath T γ)
        ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)) = ∫ z in A, g₂ z := by
      have hcat := map_concatPath_wienerPathLaw ht₁ ht₂
      rw [ht12, wienerPathLaw_one] at hcat
      have hp_eq : (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) = (T : ℝ) := by
        rw [← NNReal.coe_add, ht12, NNReal.coe_one, div_one]; rfl
      have hp0 : 0 < (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) := by rwa [hp_eq]
      have hp1 : (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) < 1 := by rwa [hp_eq]
      have hG_m : Measurable (fun γ : C(unitInterval, ℝ) ↦
          A.indicator (1 : ℝ → ℝ) (γ 1) * f (resPath T γ)) :=
        (measurable_one.indicator hA |>.comp (ContinuousMap.measurable_eval 1)).mul
          (f.continuous.measurable.comp (continuous_resPath T).measurable)
      have hQ_m : Measurable (fun q : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
          A.indicator (1 : ℝ → ℝ) (q.1 1 + q.2 1) * f q.1) :=
        (measurable_one.indicator hA |>.comp
          (((ContinuousMap.measurable_eval 1).comp measurable_fst).add
            ((ContinuousMap.measurable_eval 1).comp measurable_snd))).mul
          (f.continuous.measurable.comp measurable_fst)
      have hQ_int : Integrable (fun q : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
          A.indicator (1 : ℝ → ℝ) (q.1 1 + q.2 1) * f q.1)
          ((scaledWienerPathLaw t₁).prod (scaledWienerPathLaw t₂)) := by
        refine (integrable_const C).mono' hQ_m.aestronglyMeasurable
          (Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |A.indicator (1 : ℝ → ℝ) (q.1 1 + q.2 1)| ≤ 1 := by
          by_cases hq : q.1 1 + q.2 1 ∈ A <;> simp [Set.indicator, hq]
        exact (mul_le_mul h1 (hf_bd _) (abs_nonneg _) zero_le_one).trans (by simp)
      have hres_cat : ∀ γ₁ γ₂ : C(unitInterval, ℝ),
          resPath T (concatUnitPath hp0 hp1 γ₁ γ₂) = γ₁ := fun γ₁ γ₂ ↦ by
        ext u
        have hle : (u : ℝ) * (T : ℝ) ≤ (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) := by
          rw [hp_eq]; exact mul_le_of_le_one_left T.property.1 u.property.2
        simp only [resPath_apply, concatUnitPath_apply]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
        simp only [hp_eq, mul_div_cancel_right₀ _ hT0.ne', Set.projIcc_val]
      have hcat_one : ∀ γ₁ γ₂ : C(unitInterval, ℝ), γ₂ 0 = 0 →
          concatUnitPath hp0 hp1 γ₁ γ₂ 1 = γ₁ 1 + γ₂ 1 := fun γ₁ γ₂ h0 ↦ by
        have hnot : ¬((1 : ℝ) ≤ (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))) := not_le.mpr hp1
        simp only [concatUnitPath_apply, Set.Icc.coe_one]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), h0, sub_zero,
          div_self (sub_pos.mpr hp1).ne', Set.projIcc_right]; rfl
      have hprod_ae : ∀ᵐ q ∂((scaledWienerPathLaw t₁).prod (scaledWienerPathLaw t₂)),
          A.indicator (1 : ℝ → ℝ) (concatUnitPath hp0 hp1 q.1 q.2 1) *
            f (resPath T (concatUnitPath hp0 hp1 q.1 q.2)) =
          A.indicator (1 : ℝ → ℝ) (q.1 1 + q.2 1) * f q.1 := by
        filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := scaledWienerPathLaw t₁)
          (ν := scaledWienerPathLaw t₂)).ae (ae_eval_zero_wienerPathLaw t₂)] with q hq0
        rw [hres_cat, hcat_one q.1 q.2 hq0]
      have hinner : ∀ γ₁ : C(unitInterval, ℝ),
          ∫ γ₂, A.indicator (1 : ℝ → ℝ) (γ₁ 1 + γ₂ 1) * f γ₁ ∂(scaledWienerPathLaw t₂) =
            ∫ z, A.indicator (fun z ↦ f γ₁ * heatGaussDensity (1 - (T : ℝ)) (z - γ₁ 1)) z :=
        fun γ₁ ↦ by
          have hm_ind_y : Measurable (fun y : ℝ ↦ A.indicator (1 : ℝ → ℝ) (γ₁ 1 + y)) :=
            (measurable_one.indicator hA).comp (measurable_const_add _)
          have hmap_int : ∫ γ₂, A.indicator (1 : ℝ → ℝ) (γ₁ 1 + γ₂ 1) ∂(scaledWienerPathLaw t₂) =
              ∫ y, A.indicator (1 : ℝ → ℝ) (γ₁ 1 + y)
                ∂((scaledWienerPathLaw t₂).map (fun γ₂ ↦ γ₂ 1)) :=
            (integral_map (ContinuousMap.measurable_eval 1).aemeasurable
              hm_ind_y.aestronglyMeasurable).symm
          rw [integral_mul_const, hmap_int, map_eval_one_wienerPathLaw ht₂,
            gaussianReal_eq_withDensity_heatGauss ht₂,
            integral_withDensity_eq_integral_toReal_smul
              (f := fun y ↦ ENNReal.ofReal (heatGaussDensity (t₂ : ℝ) y))
              (ENNReal.measurable_ofReal.comp (measurable_heatGaussDensity _))
              (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
            ← integral_mul_const]
          have hsub : ∫ y : ℝ, (ENNReal.ofReal (heatGaussDensity (t₂ : ℝ) y)).toReal •
                A.indicator (1 : ℝ → ℝ) (γ₁ 1 + y) * f γ₁ =
              ∫ z : ℝ, A.indicator (fun z ↦ f γ₁ * heatGaussDensity (1 - (T : ℝ)) (z -
                γ₁ 1)) z := by
            rw [← integral_sub_right_eq_self _ (γ₁ 1)]
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            dsimp only
            rw [ENNReal.toReal_ofReal (heatGaussDensity_nonneg _ _), smul_eq_mul, add_sub_cancel]
            change heatGaussDensity (1 - (T : ℝ)) (z - γ₁ 1) * A.indicator (1 : ℝ → ℝ) z * f γ₁ = _
            by_cases hz : z ∈ A <;> simp [Set.indicator, hz]; ring
          exact hsub
      have hprod_ind_int : Integrable (fun p : C(unitInterval, ℝ) × ℝ ↦
          A.indicator (fun z ↦ f p.1 * heatGaussDensity (1 - (T : ℝ)) (z - p.1 1)) p.2)
          ((scaledWienerPathLaw t₁).prod volume) := by
        refine hprod_int.mono (hprod_int.aestronglyMeasurable.indicator
          (hA.preimage measurable_snd)) (Eventually.of_forall fun p ↦ ?_)
        by_cases hp : p.2 ∈ A
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
      calc ∫ γ, A.indicator (1 : ℝ → ℝ) (γ 1) * f (resPath T γ)
              ∂(stdWienerMeasure : Measure C(unitInterval, ℝ))
          = ∫ q, A.indicator (1 : ℝ → ℝ) (concatUnitPath hp0 hp1 q.1 q.2 1) *
              f (resPath T (concatUnitPath hp0 hp1 q.1 q.2))
              ∂((scaledWienerPathLaw t₁).prod (scaledWienerPathLaw t₂)) := by
            rw [← hcat, integral_map (continuous_concatPath hp0 hp1).measurable.aemeasurable
              hG_m.aestronglyMeasurable]
        _ = ∫ q, A.indicator (1 : ℝ → ℝ) (q.1 1 + q.2 1) * f q.1
              ∂((scaledWienerPathLaw t₁).prod (scaledWienerPathLaw t₂)) :=
            integral_congr_ae hprod_ae
        _ = ∫ γ₁, (∫ γ₂, A.indicator (1 : ℝ → ℝ) (γ₁ 1 + γ₂ 1) * f γ₁
              ∂(scaledWienerPathLaw t₂)) ∂(scaledWienerPathLaw t₁) := integral_prod _ hQ_int
        _ = ∫ γ₁, (∫ z, A.indicator (fun z ↦ f γ₁ * heatGaussDensity (1 - (T : ℝ)) (z - γ₁ 1)) z)
              ∂(scaledWienerPathLaw t₁) := integral_congr_ae (Eventually.of_forall hinner)
        _ = ∫ z, (∫ γ₁, A.indicator (fun z ↦ f γ₁ * heatGaussDensity (1 - (T : ℝ)) (z - γ₁ 1)) z
              ∂(scaledWienerPathLaw t₁)) := integral_integral_swap hprod_ind_int
        _ = ∫ z, A.indicator g₂ z := by
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            by_cases hz : z ∈ A <;> simp [g₂, Set.indicator, hz]
        _ = ∫ z in A, g₂ z := integral_indicator hA
    exact hL.symm.trans hR
  have hae : g₁ =ᵐ[volume] g₂ :=
    Integrable.ae_eq_of_forall_setIntegral_eq g₁ g₂ hg₁_int hg₂_int (fun s hs _ ↦ hset_eq s hs)
  have h0 : g₁ 0 = g₂ 0 := congr_fun ((Continuous.ae_eq_iff_eq volume hg₁_cont hg₂_cont).mp hae) 0
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hLHS : ∫ γ, f γ ∂μ₁ =
      ∫ β, f (resPath T β) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) :=
    integral_map (continuous_resPath T).measurable.aemeasurable f.continuous.aestronglyMeasurable
  have hRHS : ∫ γ, f γ ∂μ₂ = ∫ γ₁, ρ γ₁ * f γ₁ ∂(scaledWienerPathLaw t₁) := by
    dsimp only [μ₂]
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun γ ↦ ENNReal.ofReal (ρ γ))
      (ENNReal.measurable_ofReal.comp hρ_m) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun γ₁ ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hρ_nonneg γ₁), smul_eq_mul])
  rw [hLHS, hRHS]
  simp only [g₁, g₂, zero_mul, zero_smul, add_zero, zero_sub, heatGaussDensity_neg,
    heatGaussDensity_of_pos zero_lt_one, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero,
    mul_one] at h0
  have h0' := congrArg (Real.sqrt (2 * Real.pi) * ·) h0
  rw [← mul_assoc, mul_comm (Real.sqrt (2 * Real.pi)) _, mul_assoc,
    one_div, mul_inv_cancel₀ hsqrt_pos.ne', mul_one, ← integral_const_mul] at h0'
  rw [h0']
  exact integral_congr_ae (Eventually.of_forall fun γ₁ ↦ by dsimp only [ρ]; ring)

/-- Radon–Nikodym derivative of three independent Brownian bridges restricted to `[0, T]`. -/
theorem map_resPath_stdBridgeTripleMeasure {T : unitInterval}
    (hT0 : 0 < (T : ℝ)) (hT1 : (T : ℝ) < 1) :
    (Measure.pi fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))).map
        (fun w i ↦ resPath T (w i)) =
      (wiener3PathLaw ⟨(T : ℝ), T.property.1⟩).withDensity fun w ↦
        ∏ i : Fin 3, ENNReal.ofReal
          (Real.sqrt (2 * Real.pi) * heatGaussDensity (1 - (T : ℝ)) (w i 1)) := by
  have _ := isProbabilityMeasure_wienerPathLaw ⟨(T : ℝ), T.property.1⟩
  have hpi := Measure.pi_map_pi
    (μ := fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))
    (f := fun (_ : Fin 3) ↦ resPath T) (fun _ ↦ (continuous_resPath T).measurable.aemeasurable)
  rw [hpi]
  have hf_m : Measurable (fun γ : C(unitInterval, ℝ) ↦
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * heatGaussDensity (1 - (T : ℝ)) (γ 1))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul
        ((measurable_heatGaussDensity _).comp (ContinuousMap.measurable_eval 1)))
  have _ : IsProbabilityMeasure
      ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (resPath T)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_resPath T).measurable.aemeasurable).mpr
      inferInstance
  have _ : ∀ _ : Fin 3,
      IsProbabilityMeasure ((scaledWienerPathLaw ⟨(T : ℝ), T.property.1⟩).withDensity fun γ ↦
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * heatGaussDensity (1 - (T : ℝ)) (γ 1))) := fun _ ↦
    (map_resPath_stdBrownianBridgeMeasure hT0 hT1) ▸ inferInstance
  have heq : (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval,
    ℝ)).map (resPath T)) =
      fun _ : Fin 3 ↦ (scaledWienerPathLaw ⟨(T : ℝ), T.property.1⟩).withDensity fun γ ↦
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) * heatGaussDensity (1 - (T : ℝ)) (γ 1)) :=
    funext fun _ ↦ map_resPath_stdBrownianBridgeMeasure hT0 hT1
  rw [heq, TauCeti.pi_withDensity (fun _ ↦ scaledWienerPathLaw ⟨(T : ℝ), T.property.1⟩)
      (fun _ ↦ hf_m)]
  rfl

/-- Killed 3D Bessel transition integral for `wiener3PathLaw t` staying strictly above `r`. -/
theorem lintegral_wiener3PathLaw_forall_gt_norm {t : ℝ≥0} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) (hxr : r < ‖x‖)
    {A : Set ℝ} (hA : MeasurableSet A) (hAr : A ⊆ Set.Ioi r)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w in {w : Fin 3 → C(unitInterval, ℝ) | (∀ u, r < norm3Path x w u) ∧ norm3Path x w 1 ∈ A},
        F (norm3Path x w 1) ∂(wiener3PathLaw t) =
      ∫⁻ b in A, ENNReal.ofReal ((b / ‖x‖) *
        (heatGaussDensity (t : ℝ) (b - ‖x‖) - heatGaussDensity (t : ℝ) (‖x‖ +
          b - 2 * r))) * F b := by
  let S : Set (Fin 3 → C(unitInterval, ℝ)) := {w | ∀ u, r < norm3Path x w u}
  let ker : ℝ → ℝ≥0∞ := (Set.Ioi r).indicator fun b ↦ ENNReal.ofReal ((b / ‖x‖) *
    (heatGaussDensity (t : ℝ) (b - ‖x‖) - heatGaussDensity (t : ℝ) (‖x‖ + b - 2 * r)))
  have hker_m : Measurable ker :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.div_const ‖x‖).mul
      (((measurable_heatGaussDensity (t : ℝ)).comp (measurable_id.sub_const ‖x‖)).sub
        ((measurable_heatGaussDensity (t : ℝ)).comp
          ((measurable_const.add measurable_id).sub_const (2 * r)))))).indicator measurableSet_Ioi
  have hmap : ((wiener3PathLaw t).restrict S).map (fun w ↦ norm3Path x w 1) =
      volume.withDensity ker := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply (measurable_norm3_eval x 1) hB,
      Measure.restrict_apply ((measurable_norm3_eval x 1) hB), withDensity_apply _ hB]
    have hpre : (fun w ↦ norm3Path x w 1) ⁻¹' B ∩ S =
        {w | (∀ u, r < norm3Path x w u) ∧ norm3Path x w 1 ∈ B ∩ Set.Ioi r} := by
      ext w; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2 1⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩⟩
    rw [hpre, wiener3PathLaw_forall_gt_norm_and_eval_one ht hr hxr (hB.inter measurableSet_Ioi)
        Set.inter_subset_right,
      ← lintegral_indicator hB, ← lintegral_indicator (hB.inter measurableSet_Ioi)]
    refine lintegral_congr fun b ↦ ?_
    by_cases h1 : b ∈ B <;> by_cases h2 : b ∈ Set.Ioi r <;>
      simp [ker, Set.indicator, h1, h2]
  have hEqSA : {w : Fin 3 → C(unitInterval, ℝ) | (∀ u, r < norm3Path x w u) ∧ norm3Path x w 1 ∈ A} =
      S ∩ (fun w ↦ norm3Path x w 1) ⁻¹' A := rfl
  have hLHS : ∫⁻ w in {w | (∀ u, r < norm3Path x w u) ∧ norm3Path x w 1 ∈ A},
        F (norm3Path x w 1) ∂(wiener3PathLaw t) =
      ∫⁻ b, A.indicator F b ∂(((wiener3PathLaw t).restrict S).map (fun w ↦ norm3Path x w 1)) := by
    rw [hEqSA, lintegral_map (hF.indicator hA) (measurable_norm3_eval x 1),
      ← lintegral_indicator (isOpen_forall_gt_norm3 x r).measurableSet,
      ← lintegral_indicator ((isOpen_forall_gt_norm3 x r).measurableSet.inter
        (hA.preimage (measurable_norm3_eval x 1)))]
    refine lintegral_congr fun w ↦ ?_
    by_cases h1 : w ∈ S
    · by_cases h2 : norm3Path x w 1 ∈ A
      · rw [Set.indicator_of_mem (show w ∈ S ∩ (fun w ↦ norm3Path x w 1) ⁻¹' A from ⟨h1, h2⟩),
          Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · rw [Set.indicator_of_notMem
          (show w ∉ S ∩ (fun w ↦ norm3Path x w 1) ⁻¹' A from fun h ↦ h2 h.2),
          Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    · rw [Set.indicator_of_notMem
        (show w ∉ S ∩ (fun w ↦ norm3Path x w 1) ⁻¹' A from fun h ↦ h1 h.1),
        Set.indicator_of_notMem h1]
  rw [hLHS, hmap, lintegral_withDensity_eq_lintegral_mul volume hker_m (hF.indicator hA),
    ← lintegral_indicator hA]
  refine lintegral_congr fun b ↦ ?_
  by_cases hb : b ∈ A
  · simp [ker, Pi.mul_apply, Set.indicator_of_mem hb, Set.indicator_of_mem (hAr hb)]
  · simp [Pi.mul_apply, Set.indicator_of_notMem hb]

/-- A 3D Brownian path starting away from `0` stays strictly positive on `[0, 1]` almost surely. -/
theorem wiener3PathLaw_forall_pos_norm {t : ℝ≥0} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < ‖x‖) :
    (wiener3PathLaw t) {w | ∀ u : unitInterval, 0 < norm3Path x w u} = 1 := by
  let r : ℕ → ℝ := fun m ↦ ‖x‖ / (m + 2 : ℝ)
  have hr_pos : ∀ m, 0 < r m := fun m ↦ div_pos hx (by positivity)
  have hr_lt : ∀ m, r m < ‖x‖ := fun m ↦ div_lt_self hx (by linarith)
  have hr_anti : Antitone r := fun m n hmn ↦ by
    dsimp only [r]; exact div_le_div_of_nonneg_left hx.le (by positivity) (by gcongr)
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let E : ℕ → Set (Fin 3 → C(unitInterval, ℝ)) := fun m ↦
    {w | (∀ u, r m < norm3Path x w u) ∧ norm3Path x w 1 ∈ Set.Ioi (r m)}
  have hE_mono : Monotone E := fun m n hmn w ⟨h1, h2⟩ ↦
    ⟨fun u ↦ lt_of_le_of_lt (hr_anti hmn) (h1 u), lt_of_le_of_lt (hr_anti hmn) h2⟩
  have hE_union : (⋃ m, E m) = {w | ∀ u, 0 < norm3Path x w u} := by
    ext w; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    refine ⟨fun ⟨m, h1, _⟩ u ↦ (hr_pos m).trans (h1 u), fun h ↦ ?_⟩
    obtain ⟨m, hm⟩ := (hr_tend.eventually (Iio_mem_nhds
      ((forall_gt_iff_lt_pathMin (norm3Path x w) 0).mp h))).exists
    have hall : ∀ u, r m < norm3Path x w u :=
      (forall_gt_iff_lt_pathMin (norm3Path x w) (r m)).mpr hm
    exact ⟨m, hall, hall 1⟩
  rw [← hE_union, hE_mono.measure_iUnion]
  let g : ℕ → ℝ → ℝ≥0∞ := fun m b ↦
    (Set.Ioi (r m)).indicator (fun b ↦ ENNReal.ofReal ((b / ‖x‖) *
      (heatGaussDensity (t : ℝ) (b - ‖x‖) - heatGaussDensity (t : ℝ) (‖x‖ + b - 2 * r m)))) b
  have hg_m : ∀ m, Measurable (g m) := fun m ↦
    (ENNReal.measurable_ofReal.comp ((measurable_id.div_const ‖x‖).mul
      (((measurable_heatGaussDensity (t : ℝ)).comp (measurable_id.sub_const ‖x‖)).sub
        ((measurable_heatGaussDensity (t : ℝ)).comp
          ((measurable_const.add measurable_id).sub_const _))))).indicator measurableSet_Ioi
  have hg_mono : Monotone g := fun m n hmn b ↦ by
    by_cases hb : b ∈ Set.Ioi (r m)
    · have hb' : b ∈ Set.Ioi (r n) := lt_of_le_of_lt (hr_anti hmn) hb
      simp only [g, Set.indicator_of_mem hb, Set.indicator_of_mem hb']
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
        (div_nonneg ((hr_pos m).trans hb).le hx.le))
      refine sub_le_sub_left ?_ _
      rw [heatGaussDensity_of_pos (NNReal.coe_pos.mpr ht),
        heatGaussDensity_of_pos (NNReal.coe_pos.mpr ht)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
      have h1 : 0 ≤ ‖x‖ + b - 2 * r m := by linarith [hr_lt m, show r m < b from hb]
      have h2 : ‖x‖ + b - 2 * r m ≤ ‖x‖ + b - 2 * r n := by linarith [hr_anti hmn]
      nlinarith
    · simp [g, Set.indicator_of_notMem hb]
  have hterm : ∀ m, (wiener3PathLaw t) (E m) = ∫⁻ b, g m b := fun m ↦ by
    rw [wiener3PathLaw_forall_gt_norm_and_eval_one ht (hr_pos m) (hr_lt m)
      measurableSet_Ioi le_rfl, lintegral_indicator measurableSet_Ioi]
  simp_rw [hterm]
  rw [← lintegral_iSup hg_m hg_mono]
  have hsup : (fun b ↦ ⨆ m, g m b) =
    fun b ↦ ENNReal.ofReal (bessel3TransitionDensity (t : ℝ) ‖x‖ b) := by
    ext b
    by_cases hb : 0 < b
    · have htend : Tendsto (fun m ↦ g m b) atTop
          (𝓝 (ENNReal.ofReal (bessel3TransitionDensity (t : ℝ) ‖x‖ b))) := by
        rw [bessel3TransitionDensity_of_pos (NNReal.coe_pos.mpr ht) hx hb]
        have hcont : Tendsto (fun m ↦ ENNReal.ofReal ((b / ‖x‖) *
            (heatGaussDensity (t : ℝ) (b - ‖x‖) - heatGaussDensity (t : ℝ) (‖x‖ + b - 2 * r m))))
            atTop (𝓝 (ENNReal.ofReal ((b / ‖x‖) *
              (heatGaussDensity (t : ℝ) (b - ‖x‖) - heatGaussDensity (t : ℝ) (b + ‖x‖))))) := by
          have harg : Tendsto (fun m ↦ ‖x‖ + b - 2 * r m) atTop (𝓝 (b + ‖x‖)) := by
            simpa [add_comm] using tendsto_const_nhds.sub (hr_tend.const_mul 2)
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp <|
            tendsto_const_nhds.mul (tendsto_const_nhds.sub
              ((continuous_heatGaussDensity (t : ℝ)).continuousAt.tendsto.comp harg))
        refine hcont.congr' ?_
        filter_upwards [hr_tend.eventually (Iio_mem_nhds hb)] with m hm
        exact (Set.indicator_of_mem (show b ∈ Set.Ioi (r m) from hm)
          (fun b ↦ ENNReal.ofReal ((b / ‖x‖) *
            (heatGaussDensity (t : ℝ) (b - ‖x‖) - heatGaussDensity (t : ℝ) (‖x‖ +
              b - 2 * r m))))).symm
      exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hg_mono hmn b) htend
    · rw [bessel3TransitionDensity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2 hb),
        ENNReal.ofReal_zero]
      exact le_antisymm (iSup_le fun m ↦ by
        simp [g, Set.indicator_of_notMem (show b ∉ Set.Ioi (r m) from
          fun h ↦ hb ((hr_pos m).trans h))]) zero_le
  rw [hsup]
  have h1 := lintegral_norm_add_pi_gaussianReal_fin3 (NNReal.coe_pos.mpr ht) hx measurable_one
  simp only [Pi.one_apply, one_mul, lintegral_const, measure_univ] at h1
  exact h1.symm

end PaperLib.ProbabilityTheory
