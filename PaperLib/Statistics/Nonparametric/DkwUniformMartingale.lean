module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Statistics.Nonparametric.ReeveMartingaleExponent
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stopped Product Martingale for the Uniform One-Sided DKWMR Inequality

This module establishes Reeve's (2024) finite-sample one-sided concentration bound for
`n ≥ 1` independent `Uniform(0, 1)` random variables on the strict exceedance event
$\exists t \in \mathbb{R},\; F_U(t) - \hat{F}_n(t) > \varepsilon$, using the stopped product
martingale $M(t, v) = \prod_{i=1}^n w_p(t, v_i)$ over the threshold grid $s_k = k/n + \varepsilon$
and the parametric exponent lower bound `ProbabilityTheory.exists_dkw_martingale_exponent`.

## Main declarations

- `ProbabilityTheory.dkw_uniform_one_sided_cdf_sub_empirical_strict`: for every `n : ℕ` with
  `[NeZero n]` and every `ε ∈ (0, 1)`, under `(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)`,
  the probability of `{v | ∃ t, ε < cdf (uniformMeasure 0 1) t - empiricalCdfOfFintype v t}`
  is at most `Real.exp (-2 * n * ε ^ 2)`.

## References

* Tianyi Ma, Kabir A. Verchand, Chao Gao, Richard J. Samworth, *Adaptive confidence intervals
  with missing data*, arXiv:2609.28336 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private def dkwWeight (p t x : ℝ) : ℝ :=
  if x ≤ t then 1 - p else 1 + p * t / (1 - t)

private lemma dkwWeight_pos {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (x : ℝ) : 0 < dkwWeight p t x := by
  by_cases hx : x ≤ t <;> simp only [dkwWeight, hx, ↓reduceIte]
  · linarith
  · have hden : 0 < 1 - t := by linarith
    have hfrac : 0 ≤ p * t / (1 - t) := div_nonneg (mul_nonneg hp0.le ht0) hden.le
    linarith

private lemma measurable_dkwWeight (p t : ℝ) : Measurable (dkwWeight p t) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma integrable_dkwWeight (p t : ℝ) :
    Integrable (dkwWeight p t) (TauCeti.Probability.uniformMeasure 0 1) := by
  have heq : dkwWeight p t =
      (Set.Iic t).indicator (fun _ ↦ 1 - p) +
        (Set.Ioi t).indicator (fun _ ↦ 1 + p * t / (1 - t)) := by
    ext x
    by_cases hx : x ≤ t
    · simp [dkwWeight, hx]
    · simp [dkwWeight, hx, lt_of_not_ge hx]
  rw [heq]
  exact ((integrable_const _).indicator measurableSet_Iic).add
    ((integrable_const _).indicator measurableSet_Ioi)

private lemma setIntegral_Ioi_dkwWeight {p s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t < 1) :
    ∫ x in Set.Ioi s, dkwWeight p t x ∂TauCeti.Probability.uniformMeasure 0 1 =
      1 - s + p * s := by
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hIoc_split : Set.Ioi s = Set.Ioc s t ∪ Set.Ioi t := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      by_cases hxt : x ≤ t
      · exact Or.inl ⟨hx, hxt⟩
      · exact Or.inr (lt_of_not_ge hxt)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact lt_of_le_of_lt hst hx
  have hdisj : Disjoint (Set.Ioc s t) (Set.Ioi t) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [Set.mem_Ioc] at hx1
    rw [Set.mem_Ioi] at hx2
    linarith
  have hint1 : IntegrableOn (dkwWeight p t) (Set.Ioc s t) ν :=
    (integrable_dkwWeight p t).integrableOn
  have hint2 : IntegrableOn (dkwWeight p t) (Set.Ioi t) ν :=
    (integrable_dkwWeight p t).integrableOn
  rw [hIoc_split, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  have hleft : ∫ x in Set.Ioc s t, dkwWeight p t x ∂ν = ν.real (Set.Ioc s t) * (1 - p) := by
    have heq : Set.EqOn (dkwWeight p t) (fun _ ↦ 1 - p) (Set.Ioc s t) := fun x hx ↦ by
      simp [dkwWeight, hx.2]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const, smul_eq_mul]
  have hright : ∫ x in Set.Ioi t, dkwWeight p t x ∂ν =
      ν.real (Set.Ioi t) * (1 + p * t / (1 - t)) := by
    have heq : Set.EqOn (dkwWeight p t) (fun _ ↦ 1 + p * t / (1 - t)) (Set.Ioi t) :=
      fun x hx ↦ by simp [dkwWeight, not_le.mpr hx]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_const, smul_eq_mul]
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hcdf_t : cdf ν t = t := by
    have hcdf := TauCeti.Probability.cdf_uniformMeasure h01 t
    rw [show (1 : ℝ) - 0 = 1 by norm_num, sub_zero, div_one] at hcdf
    have ht0 : 0 ≤ t := hs0.trans hst
    rw [hcdf]
    split_ifs <;> linarith
  have hcdf_s : cdf ν s = s := by
    have hcdf := TauCeti.Probability.cdf_uniformMeasure h01 s
    rw [show (1 : ℝ) - 0 = 1 by norm_num, sub_zero, div_one] at hcdf
    rw [hcdf]
    split_ifs <;> linarith
  have hν_Ioi_t : ν.real (Set.Ioi t) = 1 - t := by
    have hIoi_eq : Set.Ioi t = (Set.Iic t)ᶜ := by ext x; simp
    have hIic : ν (Set.Iic t) = ENNReal.ofReal t := by
      have h := (ofReal_cdf ν t).symm
      rwa [hcdf_t] at h
    rw [measureReal_def, hIoi_eq, measure_compl measurableSet_Iic (measure_ne_top ν _),
      measure_univ, hIic]
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub 1 (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
  have hν_Ioc : ν.real (Set.Ioc s t) = t - s := by
    rw [ν.measureReal_Ioc_eq_cdf_sub hst, hcdf_t, hcdf_s]
  rw [hleft, hright, hν_Ioc, hν_Ioi_t]
  have hden : 1 - t ≠ 0 := by linarith
  field_simp
  ring

private lemma integral_dkwWeight {p t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∫ x, dkwWeight p t x ∂TauCeti.Probability.uniformMeasure 0 1 = 1 := by
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hae : ∀ᵐ x ∂ν, x ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    exact hx.1
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero]
  · simpa using setIntegral_Ioi_dkwWeight le_rfl ht0 ht1
  · filter_upwards [hae] with x hx hmem
    exact absurd hx hmem

private lemma setIntegral_pi_fin_univ_prod (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : ℕ) (A : Set ℝ) (f : ℝ → ℝ) :
    ∫ w : Fin m → ℝ in Set.pi Set.univ (fun _ ↦ A), ∏ i : Fin m, f (w i)
        ∂(Measure.pi fun _ ↦ ν) =
      (∫ x in A, f x ∂ν) ^ m := by
  induction m with
  | zero =>
    have huniv : (Set.pi Set.univ (fun _ : Fin 0 ↦ A)) = Set.univ := by ext w; simp
    simp [huniv]
  | succ k ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving E (Measure.pi fun _ : Fin (k + 1) ↦ ν)
        (ν.prod (Measure.pi fun _ : Fin k ↦ ν)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) 0
    have hpre : E ⁻¹' (A ×ˢ Set.pi Set.univ (fun _ : Fin k ↦ A)) =
        Set.pi Set.univ (fun _ : Fin (k + 1) ↦ A) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
        E, MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · rintro ⟨h0, hs⟩ i
        exact Fin.cases h0 hs i
      · intro hw
        exact ⟨hw 0, fun j ↦ hw j.succ⟩
    have hprod : ∀ w : Fin (k + 1) → ℝ,
        (∏ i : Fin (k + 1), f (w i)) = f (E w).1 * ∏ j : Fin k, f ((E w).2 j) := fun w ↦ by
      rw [Fin.prod_univ_succ]
      rfl
    rw [← hpre]
    have heq := hmp.setIntegral_preimage_emb E.measurableEmbedding
      (fun z : ℝ × (Fin k → ℝ) ↦ f z.1 * ∏ j : Fin k, f (z.2 j))
      (A ×ˢ Set.pi Set.univ (fun _ : Fin k ↦ A))
    have heq_lhs :
        ∫ w in E ⁻¹' (A ×ˢ Set.pi Set.univ fun _ : Fin k ↦ A),
            f (E w).1 * ∏ j : Fin k, f ((E w).2 j) ∂Measure.pi (fun _ ↦ ν) =
          ∫ w in E ⁻¹' (A ×ˢ Set.pi Set.univ fun _ : Fin k ↦ A),
            ∏ i : Fin (k + 1), f (w i) ∂Measure.pi (fun _ ↦ ν) :=
      integral_congr_ae (ae_of_all _ fun w ↦ (hprod w).symm)
    rw [heq_lhs] at heq
    rw [heq, setIntegral_prod_mul f (fun y : Fin k → ℝ ↦ ∏ j : Fin k, f (y j)) A
      (Set.pi Set.univ fun _ : Fin k ↦ A), ih, pow_succ']

private lemma setIntegral_pi_univ_prod {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ι : Type*} [Fintype ι] (A : Set ℝ) (f : ℝ → ℝ) :
    ∫ v : ι → ℝ in Set.pi Set.univ (fun _ ↦ A), ∏ i : ι, f (v i) ∂(Measure.pi fun _ ↦ ν) =
      (∫ x in A, f x ∂ν) ^ Fintype.card ι := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm
  have he : MeasurePreserving E (Measure.pi fun _ : Fin (Fintype.card ι) ↦ ν)
      (Measure.pi fun _ : ι ↦ ν) :=
    measurePreserving_piCongrLeft (fun _ : ι ↦ ν) e.symm
  have hpre : E ⁻¹' Set.pi Set.univ (fun _ ↦ A) = Set.pi Set.univ (fun _ ↦ A) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hw j
      have h1 := hw (e.symm j)
      change (Equiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm w) (e.symm j) ∈ A at h1
      rwa [Equiv.piCongrLeft_apply_apply] at h1
    · intro hw i
      have h1 := hw (e i)
      change (Equiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm w) i ∈ A
      rw [← e.symm_apply_apply i, Equiv.piCongrLeft_apply_apply]
      exact h1
  have hfn : ∀ w : Fin (Fintype.card ι) → ℝ,
      (∏ i : ι, f (E w i)) = ∏ j : Fin (Fintype.card ι), f (w j) := fun w ↦ by
    refine Finset.prod_equiv e (by simp) fun i _ ↦ ?_
    change f ((Equiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm w) i) = f (w (e i))
    nth_rw 1 [← e.symm_apply_apply i]
    rw [Equiv.piCongrLeft_apply_apply]
  have h1 := he.setIntegral_preimage_emb E.measurableEmbedding
    (fun v : ι → ℝ ↦ ∏ i, f (v i)) (Set.pi Set.univ fun _ ↦ A)
  rw [hpre] at h1
  have h2 :
      ∫ w in Set.pi Set.univ (fun _ : Fin (Fintype.card ι) ↦ A), ∏ i : ι, f (E w i)
          ∂(Measure.pi fun _ : Fin (Fintype.card ι) ↦ ν) =
        ∫ w in Set.pi Set.univ (fun _ : Fin (Fintype.card ι) ↦ A),
            ∏ j : Fin (Fintype.card ι), f (w j)
          ∂(Measure.pi fun _ : Fin (Fintype.card ι) ↦ ν) :=
    integral_congr_ae (ae_of_all _ fun w ↦ hfn w)
  rw [← h1, h2]
  exact setIntegral_pi_fin_univ_prod ν (Fintype.card ι) A f

private def dkwSubPred {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : Prop := i ∈ S

private lemma dkwSubPred_iff {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    dkwSubPred S i ↔ i ∈ S := Iff.rfl

private lemma dkw_uniform_strict_gt_succ (m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {v : Fin (m + 1) → ℝ | ∃ t : ℝ,
        ε < cdf (TauCeti.Probability.uniformMeasure 0 1) t - empiricalCdfOfFintype v t} ≤
      Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * ε ^ 2) := by
  classical
  let n : ℕ := m + 1
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  obtain ⟨p, hp, hcalc⟩ := exists_dkw_martingale_exponent hε0 hε1
  let s : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ) + ε
  let N : ℕ := Nat.ceil ((n : ℝ) * (1 - ε))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.succ_pos m
  have hN_pos : 1 ≤ N := Nat.ceil_pos.mpr (mul_pos hn_pos (by linarith))
  have hs_lt_one : ∀ k ∈ Finset.range N, s k < 1 := fun k hk ↦ by
    have hk_lt : (k : ℝ) < (n : ℝ) * (1 - ε) := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
    have hsum : (k : ℝ) / (n : ℝ) + ε = ((k : ℝ) + (n : ℝ) * ε) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    dsimp [s]
    rw [hsum, div_lt_one hn_pos]
    linarith
  have hs_ge_eps : ∀ k, ε ≤ s k := fun k ↦ by
    have : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
    linarith [show s k = (k : ℝ) / (n : ℝ) + ε from rfl]
  have hs_mem : ∀ k ∈ Finset.range N, s k ∈ Set.Ico (0 : ℝ) 1 := fun k hk ↦
    ⟨hε0.le.trans (hs_ge_eps k), hs_lt_one k hk⟩
  have hs_mono : StrictMono s := fun a b hab ↦ by
    dsimp [s]
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith [div_lt_div_of_pos_right this hn_pos]
  let hitSet : ℕ → Set (Fin n → ℝ) := fun k ↦
    {v | (Finset.univ.filter fun i : Fin n ↦ v i ≤ s k).card ≤ k}
  let firstHit : ℕ → Set (Fin n → ℝ) := fun k ↦
    hitSet k \ ⋃ j ∈ Finset.range k, hitSet j
  have hcard_meas : ∀ (r : ℝ), Measurable (fun v : Fin n → ℝ ↦
      (Finset.univ.filter fun i : Fin n ↦ v i ≤ r).card) := fun r ↦ by
    have heq : (fun v : Fin n → ℝ ↦ (Finset.univ.filter fun i : Fin n ↦ v i ≤ r).card) =
        fun v ↦ ∑ i : Fin n, if v i ≤ r then (1 : ℕ) else 0 := by
      ext v; simp [Finset.sum_boole]
    rw [heq]
    exact Finset.measurable_sum _ fun i _ ↦
      Measurable.ite ((measurable_pi_apply i) measurableSet_Iic) measurable_const measurable_const
  have hhit_meas : ∀ k, MeasurableSet (hitSet k) := fun k ↦
    (hcard_meas (s k)) measurableSet_Iic
  have hfirst_meas : ∀ k, MeasurableSet (firstHit k) := fun k ↦
    (hhit_meas k).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hhit_meas j)
  have hfirst_disj : Pairwise fun j k ↦ Disjoint (firstHit j) (firstHit k) := by
    intro j k hjk
    rcases lt_trichotomy j k with hlt | rfl | hlt
    · rw [Set.disjoint_left]
      intro v hvj hvk
      exact hvk.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hvj.1)
    · exact absurd rfl hjk
    · rw [Set.disjoint_left]
      intro v hvj hvk
      exact hvj.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hvk.1)
  let K : ℕ := N - 1
  have hK_mem : K ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hunion_eq : (⋃ k ∈ Finset.range N, hitSet k) = ⋃ k ∈ Finset.range N, firstHit k := by
    ext v
    simp only [Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨k, hkN, hvk⟩
      let S : Finset ℕ := (Finset.range N).filter fun j ↦ v ∈ hitSet j
      have hSne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hvk⟩⟩
      let pmin := S.min' hSne
      have hm_mem := Finset.mem_filter.mp (S.min'_mem hSne)
      refine ⟨pmin, Finset.mem_range.mp hm_mem.1, hm_mem.2, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
      intro j hjm hvj
      have hjS : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_trans hjm (Finset.mem_range.mp hm_mem.1)), hvj⟩
      have hmj : pmin ≤ j := S.min'_le j hjS
      omega
    · rintro ⟨k, hkN, hvk⟩
      exact ⟨k, hkN, hvk.1⟩
  have hsub_event :
      {v : Fin n → ℝ | ∃ t : ℝ, ε < cdf ν t - empiricalCdfOfFintype v t} ⊆
        (⋃ k ∈ Finset.range N, firstHit k) ∪ {v : Fin n → ℝ | ¬ ∀ i, v i ∈ Set.Ioc (0 : ℝ) 1} := by
    intro v hv
    by_cases hIoc : ∀ i : Fin n, v i ∈ Set.Ioc (0 : ℝ) 1
    · left
      rw [← hunion_eq]
      rcases hv with ⟨t, ht⟩
      have h01 : (0 : ℝ) < 1 := zero_lt_one
      have hcdf_eq : cdf ν t = if t ≤ 0 then 0 else if 1 ≤ t then 1 else t := by
        have h1 := TauCeti.Probability.cdf_uniformMeasure h01 t
        rwa [show (1 : ℝ) - 0 = 1 by norm_num, sub_zero, div_one] at h1
      have ht_pos : 0 < t := by
        by_contra hle
        push Not at hle
        have h0 : cdf ν t = 0 := by simp [hcdf_eq, hle]
        have hnn : 0 ≤ empiricalCdfOfFintype v t := empiricalCdfOfFintype_nonneg v t
        linarith
      have ht_lt_one : t < 1 := by
        by_contra hge
        push Not at hge
        have h1 : cdf ν t = 1 := by
          rw [hcdf_eq]
          split_ifs <;> linarith
        have hemp1 : empiricalCdfOfFintype v t = 1 := by
          rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
          have hind : ∀ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (v i) = 1 := fun i ↦ by
            simp [(hIoc i).2.trans hge]
          simp_rw [hind, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ hn_pos.ne'
        linarith
      have hct : cdf ν t = t := by
        rw [hcdf_eq]
        split_ifs <;> linarith
      rw [hct, empiricalCdfOfFintype_apply, Fintype.card_fin] at ht
      let k : ℕ := (Finset.univ.filter fun i : Fin n ↦ v i ≤ t).card
      have hk_sum : ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (v i) = (k : ℝ) := by
        have h1 : ∀ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (v i) =
            if v i ≤ t then (1 : ℝ) else 0 := fun i ↦ by
          by_cases hvi : v i ≤ t <;> simp [hvi]
        simp_rw [h1, Finset.sum_boole]
        rfl
      rw [hk_sum] at ht
      have hsk_lt : s k < t := by
        dsimp [s]
        have h1 : ((n : ℝ)⁻¹ * (k : ℝ)) = (k : ℝ) / (n : ℝ) := by ring
        linarith
      have hkN : k ∈ Finset.range N := by
        rw [Finset.mem_range, Nat.lt_ceil]
        have h2 : (k : ℝ) / (n : ℝ) + ε < 1 := hsk_lt.trans ht_lt_one
        have hsum : (k : ℝ) / (n : ℝ) + ε = ((k : ℝ) + (n : ℝ) * ε) / (n : ℝ) := by
          field_simp [hn_pos.ne']
        rw [hsum, div_lt_one hn_pos] at h2
        linarith
      have hvk : v ∈ hitSet k := by
        change (Finset.univ.filter fun i : Fin n ↦ v i ≤ s k).card ≤ k
        exact Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.trans hsk_lt.le
      exact Set.mem_biUnion hkN hvk
    · right
      exact hIoc
  let M : ℝ → (Fin n → ℝ) → ℝ := fun t v ↦ ∏ i : Fin n, dkwWeight p t (v i)
  have hM_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ v, 0 ≤ M t v := fun t ht v ↦
    Finset.prod_nonneg fun i _ ↦ (dkwWeight_pos hp.1 hp.2 ht.1 ht.2 (v i)).le
  have hM_int : ∀ t ∈ Set.Ico (0 : ℝ) 1, Integrable (M t) μ := fun t ht ↦ by
    have hm : Measurable (M t) :=
      Finset.measurable_prod _ fun i _ ↦ (measurable_dkwWeight p t).comp (measurable_pi_apply i)
    let C : ℝ := max (1 - p) (1 + p * t / (1 - t))
    refine (integrable_const (C ^ n)).mono' hm.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    have hw_le : ∀ x, dkwWeight p t x ≤ C := fun x ↦ by
      by_cases hx : x ≤ t <;> simp [dkwWeight, hx, C]
    rw [Real.norm_of_nonneg (hM_nonneg t ht v)]
    have hprod_le : ∀ s : Finset (Fin n), ∏ i ∈ s, dkwWeight p t (v i) ≤ C ^ s.card := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        have hw0 : 0 ≤ dkwWeight p t (v a) := (dkwWeight_pos hp.1 hp.2 ht.1 ht.2 (v a)).le
        have hp0 : 0 ≤ ∏ i ∈ s', dkwWeight p t (v i) :=
          Finset.prod_nonneg fun i _ ↦ (dkwWeight_pos hp.1 hp.2 ht.1 ht.2 (v i)).le
        exact mul_le_mul (hw_le (v a)) ih hp0 (hw0.trans (hw_le (v a)))
    simpa [M] using hprod_le Finset.univ
  have hM_total : ∫ v, M (s K) v ∂μ = 1 := by
    have h1 := setIntegral_pi_univ_prod (ν := ν) (ι := Fin n) Set.univ (dkwWeight p (s K))
    have huniv : (Set.pi Set.univ fun _ : Fin n ↦ (Set.univ : Set ℝ)) = Set.univ := by
      ext v; simp
    rw [huniv, setIntegral_univ, setIntegral_univ] at h1
    change ∫ v, M (s K) v ∂μ = 1
    dsimp [M]
    rw [h1, integral_dkwWeight (hs_mem K hK_mem).1 (hs_mem K hK_mem).2, one_pow]
  have hM_lower : ∀ k ∈ Finset.range N, ∀ v ∈ firstHit k,
      Real.exp (2 * (n : ℝ) * ε ^ 2) ≤ M (s k) v := fun k hk v hv ↦ by
    have hsk_mem := hs_mem k hk
    have hsk_lt1 : s k < 1 := hsk_mem.2
    have h1s : 0 < 1 - s k := by linarith
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have h1p_le : 1 - p ≤ 1 := by linarith [hp.1]
    have hhi_ge : 1 ≤ 1 + p * s k / (1 - s k) := by
      have : 0 ≤ p * s k / (1 - s k) := div_nonneg (mul_nonneg hp.1.le hsk_mem.1) h1s.le
      linarith
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≤ s k
    have hScard : S.card ≤ k := hv.1
    have hk_le_n : k ≤ n := by
      have h1 : (k : ℝ) < (n : ℝ) * (1 - ε) := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
      have h2 : (n : ℝ) * (1 - ε) ≤ n := mul_le_of_le_one_right hn_pos.le (by linarith [hε0])
      exact_mod_cast (h1.trans_le h2).le
    have hsplit : M (s k) v = (1 - p) ^ S.card * (1 + p * s k / (1 - s k)) ^ (n - S.card) := by
      dsimp [M]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ v i ≤ s k)]
      have hA : (∏ i ∈ S, dkwWeight p (s k) (v i)) = (1 - p) ^ S.card := by
        have hcon : ∀ i ∈ S, dkwWeight p (s k) (v i) = 1 - p := fun i hi ↦ by
          simp [dkwWeight, (Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl hcon, Finset.prod_const]
      have hB : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ v i ≤ s k), dkwWeight p (s k) (v i)) =
          (1 + p * s k / (1 - s k)) ^ (n - S.card) := by
        have hcon : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ v i ≤ s k),
            dkwWeight p (s k) (v i) = 1 + p * s k / (1 - s k) := fun i hi ↦ by
          simp [dkwWeight, (Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl hcon, Finset.prod_const]
        have heq_sdiff : (Finset.univ.filter fun i : Fin n ↦ ¬ v i ≤ s k) = Finset.univ \ S := by
          ext i; simp [S]
        rw [heq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ S),
          Finset.card_univ, Fintype.card_fin]
      change (∏ i ∈ S, dkwWeight p (s k) (v i)) *
          (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ v i ≤ s k), dkwWeight p (s k) (v i)) = _
      rw [hA, hB]
    have hpow1 : (1 - p) ^ k ≤ (1 - p) ^ S.card :=
      pow_le_pow_of_le_one h1p.le h1p_le hScard
    have hpow2 : (1 + p * s k / (1 - s k)) ^ (n - k) ≤
        (1 + p * s k / (1 - s k)) ^ (n - S.card) :=
      pow_le_pow_right₀ hhi_ge (by omega)
    have hlower : (1 - p) ^ k * (1 + p * s k / (1 - s k)) ^ (n - k) ≤ M (s k) v := by
      rw [hsplit]
      exact mul_le_mul hpow1 hpow2 (pow_nonneg (by linarith) _) (pow_nonneg h1p.le _)
    have hexp_eq :
        (1 - p) ^ k * (1 + p * s k / (1 - s k)) ^ (n - k) =
          Real.exp ((n : ℝ) * ((s k - ε) * Real.log (1 - p) +
            (1 - s k + ε) * Real.log (1 + p * s k / (1 - s k)))) := by
      have hhi_pos : 0 < 1 + p * s k / (1 - s k) := by linarith
      rw [← Real.exp_log (pow_pos h1p k), ← Real.exp_log (pow_pos hhi_pos (n - k)),
        ← Real.exp_add, Real.log_pow, Real.log_pow]
      congr 1
      have hkn : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_n
      rw [hkn]
      dsimp [s]
      field_simp [hn_pos.ne']
      ring
    have hexp_ge : Real.exp (2 * (n : ℝ) * ε ^ 2) ≤
        Real.exp ((n : ℝ) * ((s k - ε) * Real.log (1 - p) +
          (1 - s k + ε) * Real.log (1 + p * s k / (1 - s k)))) := by
      refine Real.exp_le_exp.mpr ?_
      have hg := hcalc (s k) hsk_mem
      nlinarith [hn_pos]
    exact hexp_ge.trans (hexp_eq.symm.trans_le hlower)
  have hstop : ∀ k ∈ Finset.range N,
      ∫ v in firstHit k, M (s k) v ∂μ = ∫ v in firstHit k, M (s K) v ∂μ := by
    intro k hk
    have hk_le_K : k ≤ K := by have := Finset.mem_range.mp hk; omega
    have hsk_le_sK : s k ≤ s K := hs_mono.monotone hk_le_K
    have hsk_mem := hs_mem k hk
    have hsK_mem := hs_mem K hK_mem
    let exactSet : Finset (Fin n) → Set (Fin n → ℝ) := fun S ↦
      {v | Finset.univ.filter (fun i : Fin n ↦ v i ≤ s k) = S}
    have hexact_meas : ∀ S : Finset (Fin n), MeasurableSet (exactSet S) := fun S ↦ by
      have heq : exactSet S =
          (⋂ i ∈ S, {v : Fin n → ℝ | v i ≤ s k}) ∩
            (⋂ i ∈ (Finset.univ \ S), {v : Fin n → ℝ | s k < v i}) := by
        ext v
        simp only [exactSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · rw [← h] at hi
            exact (Finset.mem_filter.mp hi).2
          · by_contra hle
            have hle' : v i ≤ s k := not_lt.mp hle
            have him : i ∈ Finset.univ.filter (fun x : Fin n ↦ v x ≤ s k) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle'⟩
            rw [h] at him
            exact hi him
        · rintro ⟨h1, h2⟩
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ S
          · exact ⟨fun _ ↦ hi, fun _ ↦ h1 i hi⟩
          · exact ⟨fun hle ↦ absurd (h2 i hi) (not_lt.mpr hle), fun hmem ↦ absurd hmem hi⟩
      rw [heq]
      exact (Finset.measurableSet_biInter _ fun i _ ↦
        (measurable_pi_apply i) measurableSet_Iic).inter
        (Finset.measurableSet_biInter _ fun i _ ↦ (measurable_pi_apply i) measurableSet_Ioi)
    have hexact_disj : Pairwise fun S₁ S₂ : Finset (Fin n) ↦
        Disjoint (firstHit k ∩ exactSet S₁) (firstHit k ∩ exactSet S₂) := by
      intro S₁ S₂ hne
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      exact hne (hv₁.2.symm.trans hv₂.2)
    have huniv_eq : firstHit k = ⋃ S : Finset (Fin n), (firstHit k ∩ exactSet S) := by
      ext v
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hv ↦ ⟨_, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
    have hpart : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ∫ v in firstHit k, M t v ∂μ =
          ∑ S : Finset (Fin n), ∫ v in firstHit k ∩ exactSet S, M t v ∂μ := fun t ht ↦ by
      conv_lhs => rw [huniv_eq]
      rw [integral_iUnion (fun S ↦ (hfirst_meas k).inter (hexact_meas S)) hexact_disj
        (hM_int t ht).integrableOn]
      exact tsum_fintype _
    rw [hpart (s k) hsk_mem, hpart (s K) hsK_mem]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    let pS : Fin n → Prop := dkwSubPred S
    have hpS : ∀ i, pS i ↔ i ∈ S := dkwSubPred_iff S
    let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) pS
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ν) pS
    let A' : Set ({i : Fin n // pS i} → ℝ) :=
      {vS | S.card ≤ k ∧ (∀ i : {i : Fin n // pS i}, vS i ≤ s k) ∧
        ∀ j ∈ Finset.range k,
          j < (Finset.univ.filter fun i : {i : Fin n // pS i} ↦ vS i ≤ s j).card}
    let B : Set ({i : Fin n // ¬ pS i} → ℝ) :=
      Set.pi Set.univ (fun _ ↦ Set.Ioi (s k))
    have hA'_meas : MeasurableSet A' := by
      have heqA : A' =
          {vS : {i : Fin n // pS i} → ℝ | S.card ≤ k} ∩
            (⋂ i : {i : Fin n // pS i}, {vS | vS i ≤ s k}) ∩
            (⋂ j ∈ Finset.range k,
              {vS : {i : Fin n // pS i} → ℝ |
                j < (Finset.univ.filter fun i : {i : Fin n // pS i} ↦ vS i ≤ s j).card}) := by
        ext vS
        simp only [A', Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
        tauto
      rw [heqA]
      have hcardS : ∀ r : ℝ, Measurable (fun vS : {i : Fin n // pS i} → ℝ ↦
          (Finset.univ.filter fun i : {i : Fin n // pS i} ↦ vS i ≤ r).card) := fun r ↦ by
        have hsum : (fun vS : {i : Fin n // pS i} → ℝ ↦
            (Finset.univ.filter fun i : {i : Fin n // pS i} ↦ vS i ≤ r).card) =
            fun vS ↦ ∑ i : {i : Fin n // pS i}, if vS i ≤ r then (1 : ℕ) else 0 := by
          ext vS; simp [Finset.sum_boole]
        rw [hsum]
        exact Finset.measurable_sum _ fun i _ ↦
          Measurable.ite ((measurable_pi_apply i) measurableSet_Iic)
            measurable_const measurable_const
      refine ((MeasurableSet.const _).inter
        (MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Iic)).inter ?_
      exact Finset.measurableSet_biInter _ fun j _ ↦ (hcardS (s j)) measurableSet_Ioi
    have hpre_eq : E ⁻¹' (A' ×ˢ B) = firstHit k ∩ exactSet S := by
      ext v
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_pi, Set.mem_univ, forall_true_left, B, A', firstHit, hitSet, exactSet,
        Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, not_exists, not_le]
      have hE1 : ∀ i : {i : Fin n // pS i}, (E v).1 i = v i.val := fun _ ↦ rfl
      have hE2 : ∀ i : {i : Fin n // ¬ pS i}, (E v).2 i = v i.val := fun _ ↦ rfl
      simp_rw [hE1, hE2]
      have hfil_card : ∀ (hex : Finset.univ.filter (fun i : Fin n ↦ v i ≤ s k) = S)
          {j : ℕ} (_hj : j < k),
          (Finset.univ.filter fun i : Fin n ↦ v i ≤ s j).card =
            (Finset.univ.filter fun i : {i : Fin n // pS i} ↦ v i.val ≤ s j).card := by
        intro hex j hj
        have hj_lt : s j < s k := hs_mono hj
        have hfil : Finset.univ.filter (fun i : Fin n ↦ v i ≤ s j) =
            (Finset.univ.filter fun i : {i : Fin n // pS i} ↦ v i.val ≤ s j).map
              ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk, Subtype.exists]
          constructor
          · intro hij
            have his : pS i := by
              rw [hpS, ← hex]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij.trans hj_lt.le⟩
            exact ⟨i, his, hij, rfl⟩
          · rintro ⟨_, _, hij, rfl⟩
            exact hij
        rw [hfil, Finset.card_map]
      constructor
      · rintro ⟨⟨hSc, hvS, hvj⟩, hvC⟩
        have hex : Finset.univ.filter (fun i : Fin n ↦ v i ≤ s k) = S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : pS i
          · exact ⟨fun _ ↦ (hpS i).mp hi, fun _ ↦ hvS ⟨i, hi⟩⟩
          · exact ⟨fun hle ↦ absurd (hvC ⟨i, hi⟩) (not_lt.mpr hle),
              fun hmem ↦ absurd ((hpS i).mpr hmem) hi⟩
        refine ⟨⟨?_, fun j hj ↦ ?_⟩, hex⟩
        · simpa [hex] using hSc
        · rw [hfil_card hex hj]
          exact hvj j hj
      · rintro ⟨⟨hvk, hvj⟩, hex⟩
        refine ⟨⟨hex ▸ hvk, ?_, fun j hj ↦ ?_⟩, ?_⟩
        · rintro ⟨i, hi⟩
          have hi' : i ∈ Finset.univ.filter (fun x : Fin n ↦ v x ≤ s k) := hex ▸ (hpS i).mp hi
          exact (Finset.mem_filter.mp hi').2
        · rw [← hfil_card hex hj]
          exact hvj j hj
        · rintro ⟨i, hi⟩
          by_contra hle
          have hle' : v i ≤ s k := not_lt.mp hle
          have him : i ∈ Finset.univ.filter (fun x : Fin n ↦ v x ≤ s k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle'⟩
          rw [hex] at him
          exact hi ((hpS i).mpr him)
    have hM_prod : ∀ (t : ℝ) (v : Fin n → ℝ),
        M t v = (∏ i : {i : Fin n // pS i}, dkwWeight p t ((E v).1 i)) *
          (∏ i : {i : Fin n // ¬ pS i}, dkwWeight p t ((E v).2 i)) := fun t v ↦ by
      dsimp [M]
      exact (Fintype.prod_subtype_mul_prod_subtype pS (fun i ↦ dkwWeight p t (v i))).symm
    have hcardS : Fintype.card {i : Fin n // pS i} = S.card :=
      (Fintype.card_congr (Equiv.subtypeEquivRight hpS)).trans (Fintype.card_coe S)
    have heval : ∀ t ∈ Set.Ico (0 : ℝ) 1, s k ≤ t →
        ∫ v in firstHit k ∩ exactSet S, M t v ∂μ =
          (∫ _ in A', (1 - p) ^ S.card ∂(Measure.pi fun _ : {i : Fin n // pS i} ↦ ν)) *
            (1 - s k + p * s k) ^ Fintype.card {i : Fin n // ¬ pS i} := fun t ht hst ↦ by
      rw [← hpre_eq]
      have hint_eq : ∫ v in E ⁻¹' (A' ×ˢ B), M t v ∂μ =
          ∫ z in A' ×ˢ B,
            (∏ i : {i : Fin n // pS i}, dkwWeight p t (z.1 i)) *
              (∏ i : {i : Fin n // ¬ pS i}, dkwWeight p t (z.2 i))
            ∂((Measure.pi fun _ : {i : Fin n // pS i} ↦ ν).prod
              (Measure.pi fun _ : {i : Fin n // ¬ pS i} ↦ ν)) := by
        have h1 := hmp.setIntegral_preimage_emb E.measurableEmbedding
          (fun z : ({i : Fin n // pS i} → ℝ) × ({i : Fin n // ¬ pS i} → ℝ) ↦
            (∏ i : {i : Fin n // pS i}, dkwWeight p t (z.1 i)) *
              (∏ i : {i : Fin n // ¬ pS i}, dkwWeight p t (z.2 i)))
          (A' ×ˢ B)
        rw [← h1]
        exact integral_congr_ae (ae_of_all _ fun v ↦ hM_prod t v)
      rw [hint_eq, setIntegral_prod_mul
        (fun z1 : {i : Fin n // pS i} → ℝ ↦ ∏ i : {i : Fin n // pS i}, dkwWeight p t (z1 i))
        (fun z2 : {i : Fin n // ¬ pS i} → ℝ ↦ ∏ i : {i : Fin n // ¬ pS i}, dkwWeight p t (z2 i))
        A' B]
      have hleft : ∫ vS in A', ∏ i : {i : Fin n // pS i}, dkwWeight p t (vS i)
            ∂(Measure.pi fun _ : {i : Fin n // pS i} ↦ ν) =
          ∫ _ in A', (1 - p) ^ S.card ∂(Measure.pi fun _ : {i : Fin n // pS i} ↦ ν) := by
        refine setIntegral_congr_fun hA'_meas fun vS hvS ↦ ?_
        have hcon : ∀ i : {i : Fin n // pS i}, dkwWeight p t (vS i) = 1 - p := fun i ↦ by
          simp [dkwWeight, (hvS.2.1 i).trans hst]
        simp_rw [hcon, Finset.prod_const, Finset.card_univ, hcardS]
      have hright : ∫ vC in B, ∏ i : {i : Fin n // ¬ pS i}, dkwWeight p t (vC i)
            ∂(Measure.pi fun _ : {i : Fin n // ¬ pS i} ↦ ν) =
          (1 - s k + p * s k) ^ Fintype.card {i : Fin n // ¬ pS i} := by
        dsimp [B]
        rw [setIntegral_pi_univ_prod (Set.Ioi (s k)) (dkwWeight p t),
          setIntegral_Ioi_dkwWeight hsk_mem.1 hst ht.2]
      rw [hleft, hright]
    rw [heval (s k) hsk_mem le_rfl, heval (s K) hsK_mem hsk_le_sK]
  have hnull_Ioc : μ {v : Fin n → ℝ | ¬ ∀ i, v i ∈ Set.Ioc (0 : ℝ) 1} = 0 := by
    have hsub : {v : Fin n → ℝ | ¬ ∀ i, v i ∈ Set.Ioc (0 : ℝ) 1} =
        ⋃ i : Fin n, {v : Fin n → ℝ | v i ∉ Set.Ioc (0 : ℝ) 1} := by
      ext v; simp
    rw [hsub]
    refine measure_iUnion_null fun i ↦ ?_
    have hpre : {v : Fin n → ℝ | v i ∉ Set.Ioc (0 : ℝ) 1} =
        (fun v : Fin n → ℝ ↦ v i) ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioc.compl,
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq]
    exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hdisj_fin : Set.PairwiseDisjoint (Finset.range N : Set ℕ) firstHit := fun _ _ _ _ hij ↦
    hfirst_disj hij
  have hsum_prob :
      μ.real (⋃ k ∈ Finset.range N, firstHit k) = ∑ k ∈ Finset.range N, μ.real (firstHit k) := by
    simp only [measureReal_def]
    rw [measure_biUnion_finset hdisj_fin fun k _ ↦ hfirst_meas k,
      ENNReal.toReal_sum fun k _ ↦ measure_ne_top μ _]
  have hexp_bound :
      Real.exp (2 * (n : ℝ) * ε ^ 2) * μ.real (⋃ k ∈ Finset.range N, firstHit k) ≤ 1 := by
    rw [hsum_prob, Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range N, Real.exp (2 * (n : ℝ) * ε ^ 2) * μ.real (firstHit k)
        = ∑ k ∈ Finset.range N, ∫ _ in firstHit k, Real.exp (2 * (n : ℝ) * ε ^ 2) ∂μ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ Finset.range N, ∫ v in firstHit k, M (s k) v ∂μ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
            (hM_int (s k) (hs_mem k hk)).integrableOn (hfirst_meas k) (hM_lower k hk)
      _ = ∑ k ∈ Finset.range N, ∫ v in firstHit k, M (s K) v ∂μ :=
          Finset.sum_congr rfl hstop
      _ = ∫ v in (⋃ k ∈ Finset.range N, firstHit k), M (s K) v ∂μ := by
          rw [integral_biUnion_finset (Finset.range N) (fun k _ ↦ hfirst_meas k) hdisj_fin
            (fun _ _ ↦ (hM_int (s K) (hs_mem K hK_mem)).integrableOn)]
      _ ≤ ∫ v, M (s K) v ∂μ := by
          refine setIntegral_le_integral (hM_int (s K) (hs_mem K hK_mem))
            (ae_of_all _ fun v ↦ hM_nonneg (s K) (hs_mem K hK_mem) v)
      _ = 1 := hM_total
  have hmain : μ.real (⋃ k ∈ Finset.range N, firstHit k) ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
    have hpos : 0 < Real.exp (2 * (n : ℝ) * ε ^ 2) := Real.exp_pos _
    have hle := le_div_iff₀' hpos |>.mpr hexp_bound
    rwa [one_div, ← Real.exp_neg, show -(2 * (n : ℝ) * ε ^ 2) = -2 * (n : ℝ) * ε ^ 2 by ring] at hle
  calc
    μ.real {v : Fin n → ℝ | ∃ t : ℝ, ε < cdf ν t - empiricalCdfOfFintype v t}
      ≤ μ.real ((⋃ k ∈ Finset.range N, firstHit k) ∪
          {v : Fin n → ℝ | ¬ ∀ i, v i ∈ Set.Ioc (0 : ℝ) 1}) :=
        measureReal_mono hsub_event
    _ ≤ μ.real (⋃ k ∈ Finset.range N, firstHit k) +
          μ.real {v : Fin n → ℝ | ¬ ∀ i, v i ∈ Set.Ioc (0 : ℝ) 1} :=
        measureReal_union_le _ _
    _ = μ.real (⋃ k ∈ Finset.range N, firstHit k) := by
        simp_rw [measureReal_def]
        rw [hnull_Ioc, ENNReal.toReal_zero, add_zero]
    _ ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) := hmain

/-- **Strict one-sided uniform DKWMR inequality**: for every `n : ℕ` with `[NeZero n]` and
every `ε ∈ (0, 1)`, under i.i.d. `Uniform(0, 1)` sampling, the strict exceedance event
$\exists t \in \mathbb{R},\; F_U(t) - \hat{F}_n(t) > \varepsilon$ has probability at most
$\exp(-2 n \varepsilon^2)$. -/
theorem dkw_uniform_one_sided_cdf_sub_empirical_strict {n : ℕ} [NeZero n]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {v : Fin n → ℝ | ∃ t : ℝ,
        ε < cdf (TauCeti.Probability.uniformMeasure 0 1) t - empiricalCdfOfFintype v t} ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact dkw_uniform_strict_gt_succ m hε0 hε1

end ProbabilityTheory
