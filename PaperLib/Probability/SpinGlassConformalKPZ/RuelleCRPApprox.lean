module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleSchwinger

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Schwinger Iterated Limit, CRP Sum-to-One, and Finite-Branching Approximation

Computes the `IteratedLim k` limit of `ruelleSchwingerLaplace` and its Gamma integral, proves
`∑ d, crpProb k m Finset.univ d = 1` for all monotone `m : Fin k → [0, 1]`, and extracts a
single finite branching vector `B` simultaneously approximating `parisiDiscreteFunctional` and
all finite-`n` CRP overlap-depth probabilities.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Helper lemmas for `IteratedLim` and Pareto exponent conversions -/

section SchwingerIteratedLaplace

private lemma iteratedLim_finsetProd {ι : Type*} :
    ∀ (s : Finset ι) {k : ℕ} (F : ι → (Fin k → ℕ) → ℝ) (L : ι → ℝ),
      (∀ i ∈ s, IteratedLim k (F i) (L i)) →
      IteratedLim k (fun b ↦ ∏ i ∈ s, F i b) (∏ i ∈ s, L i) := by
  classical
  intro s k F L hL
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using iteratedLim_const k (1 : ℝ)
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact iteratedLim_mul (hL a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n : ℕ ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_filter {ι α : Type*} {F : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (l i))) :
    Tendsto (fun x : α ↦ ∏ i ∈ s, f i x) F (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_filter {ι α : Type*} {F : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (l i))) :
    Tendsto (fun x : α ↦ ∑ i ∈ s, f i x) F (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma paretoWeight_rpow_eq (α γ : ℝ) {B : ℕ} (hB : 1 ≤ B) {u : ℝ} (hu : 0 < u) :
    paretoWeight α B u ^ γ = paretoWeight (α / γ) B u := by
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  simp only [paretoWeight_def]
  rw [← Real.rpow_mul (mul_pos hBp hu).le]
  congr 1
  rw [div_div_eq_mul_div]
  ring

private lemma topWeight_succ_pos_and_lt {k : ℕ} {m : Fin (k + 1) → ℝ}
    (hm : StrictRuelleWeights m) :
    0 < m 0 / topWeight k (fun r ↦ m r.succ) ∧
      m 0 / topWeight k (fun r ↦ m r.succ) < 1 := by
  have hm0 : 0 < m 0 := (hm.1 0).1
  have hm_top : m 0 < topWeight k (fun r ↦ m r.succ) := by
    cases k with
    | zero => rw [topWeight_zero]; exact (hm.1 0).2
    | succ k' => exact hm.2 (Fin.succ_pos 0)
  have htop_pos : 0 < topWeight k (fun r ↦ m r.succ) := lt_trans hm0 hm_top
  exact ⟨div_pos hm0 htop_pos, (div_lt_one htop_pos).mpr hm_top⟩

private lemma aestronglyMeasurable_integral_exp_pareto {k : ℕ} (m' : Fin k → ℝ)
    (B' : Fin k → ℕ) (hB' : PosBranching B') (m₀ : ℝ) (B₀ : ℕ) (hB₀ : 1 ≤ B₀) {t : ℝ}
    (ht : 0 < t) :
    AEStronglyMeasurable (fun u : ℝ ↦ ∫ ωW' : RuelleWeightState k B',
      Real.exp (-t * paretoWeight m₀ B₀ u * ruelleTotalZ m' B' ωW') ∂ruelleWeightMeasure k B')
      unitIntervalMeasure := by
  let μ₀ : Measure (ℝ × RuelleWeightState k B') :=
    unitIntervalMeasure.prod (ruelleWeightMeasure k B')
  let g_out : ℝ × RuelleWeightState k B' → ℝ := fun p ↦
    Real.exp (-t * paretoWeight m₀ B₀ p.1 * ruelleTotalZ m' B' p.2)
  have hg_meas : Measurable g_out :=
    Real.measurable_exp.comp ((measurable_const.mul ((measurable_const.mul
      measurable_fst).pow_const (-1 / m₀))).mul
      ((measurable_ruelleTotalZ m' B').comp measurable_snd))
  have hg_int : Integrable g_out μ₀ := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
    have h1 : ∀ᵐ p ∂μ₀, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have h2 : ∀ᵐ p ∂μ₀, 0 < ruelleTotalZ m' B' p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_ruelleTotalZ_pos m' B' hB')
    filter_upwards [h1, h2] with p hp1 hp2
    have hw := paretoWeight_pos (α := m₀) hB₀ hp1.1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_pos hw hp2]
  exact hg_int.integral_prod_left.aestronglyMeasurable

private lemma blocks_card_pos_of_nonempty {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    (hS : S.Nonempty) (d : V → V → Fin (k + 2)) : 1 ≤ (level0Blocks S d).card :=
  (level0Blocks_nonempty hS d).card_pos

/-- **Iterated-limit formula for `ruelleSchwingerLaplace`** as `B → ∞` in reverse level order:
for every `StrictRuelleWeights m`, nonempty `S`, ultrametric `d`, and `t > 0`,
`ruelleSchwingerLaplace m B S d t` converges to
`(crpRaw k m S d / (M - 1)!) * γ * τ^M * t^(M * γ - #S) * exp(-t^γ * τ)`,
where `M = topBlockCount k S d`, `γ = topWeight k m`, and `τ = ruelleTau k m`. -/
theorem ruelle_schwinger_laplace_iteratedLim {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} (m : Fin k → ℝ), StrictRuelleWeights m →
      ∀ (S : Finset V), S.Nonempty → ∀ (d : V → V → Fin (k + 1)), IsUltrametricOn S d →
        ∀ {t : ℝ}, 0 < t →
          IteratedLim k (fun B ↦ ruelleSchwingerLaplace m B S d t)
            ((crpRaw k m S d / (((topBlockCount k S d - 1).factorial : ℕ) : ℝ)) *
              topWeight k m * (ruelleTau k m) ^ topBlockCount k S d *
              t ^ ((topBlockCount k S d : ℝ) * topWeight k m - (S.card : ℝ)) *
              Real.exp (-(t ^ topWeight k m) * ruelleTau k m))
  | 0, m, _, S, _, d, _, t, ht => by
    have hfac : (((S.card - 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hlim_eq :
        (crpRaw 0 m S d / (((topBlockCount 0 S d - 1).factorial : ℕ) : ℝ)) *
            topWeight 0 m * (ruelleTau 0 m) ^ topBlockCount 0 S d *
            t ^ ((topBlockCount 0 S d : ℝ) * topWeight 0 m - (S.card : ℝ)) *
            Real.exp (-(t ^ topWeight 0 m) * ruelleTau 0 m) =
          Real.exp (-t) := by
      change ((((S.card - 1).factorial : ℕ) : ℝ) /
            (((topBlockCount 0 S d - 1).factorial : ℕ) : ℝ)) *
          topWeight 0 m * (ruelleTau 0 m) ^ topBlockCount 0 S d *
          t ^ ((topBlockCount 0 S d : ℝ) * topWeight 0 m - (S.card : ℝ)) *
          Real.exp (-(t ^ topWeight 0 m) * ruelleTau 0 m) = Real.exp (-t)
      simp only [topBlockCount, topWeight_zero, ruelleTau_zero, one_pow, mul_one,
        div_self hfac, Real.rpow_one, sub_self, Real.rpow_zero, one_mul]
    rw [hlim_eq]
    refine iteratedLim_congr (fun B _ ↦ ?_) (iteratedLim_const 0 (Real.exp (-t)))
    rw [ruelleSchwingerLaplace_zero]
  | k + 1, m, hm, S, hS, d, hd, t, ht => by
    classical
    let blocks := level0Blocks S d
    let K₀ := blocks.card
    let m' : Fin k → ℝ := fun r ↦ m r.succ
    have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
    set γ' : ℝ := topWeight k m'
    set τ' : ℝ := ruelleTau k m'
    have hK₀_pos : 1 ≤ K₀ := blocks_card_pos_of_nonempty hS d
    have hm0 : 0 < m 0 := (hm.1 0).1
    have hγ' : 0 < γ' := topWeight_pos hm'
    have hτ' : 0 < τ' := ruelleTau_pos hm'
    obtain ⟨hα0, hα1⟩ := topWeight_succ_pos_and_lt hm
    set α : ℝ := m 0 / γ'
    set y : ℝ := t ^ γ' * τ'
    have hy_pos : 0 < y := mul_pos (Real.rpow_pos_of_pos ht _) hτ'
    let G_pref : ℕ → ℝ := fun B₀ ↦ ∏ a ∈ Finset.range K₀, (1 - (a : ℝ) / (B₀ : ℝ))
    let G_I₀ : ℕ → ℝ := fun B₀ ↦
      ∫ u : ℝ, Real.exp (-(t * paretoWeight (m 0) B₀ u) ^ γ' * τ') ∂unitIntervalMeasure
    let G_J : Finset V → ℕ → ℝ := fun T B₀ ↦
      (B₀ : ℝ) * ∫ u : ℝ, paretoWeight (m 0) B₀ u ^ T.card *
        ((crpRaw k m' T (depthDrop d) /
            (((topBlockCount k T (depthDrop d) - 1).factorial : ℕ) : ℝ)) *
          γ' * τ' ^ topBlockCount k T (depthDrop d) *
          (t * paretoWeight (m 0) B₀ u) ^
            ((topBlockCount k T (depthDrop d) : ℝ) * γ' - (T.card : ℝ)) *
          Real.exp (-(t * paretoWeight (m 0) B₀ u) ^ γ' * τ'))
        ∂unitIntervalMeasure
    let G : ℕ → ℝ := fun B₀ ↦
      if K₀ ≤ B₀ then G_pref B₀ * (G_I₀ B₀) ^ (B₀ - K₀) * ∏ T ∈ blocks, G_J T B₀ else 0
    let L : ℝ :=
      (crpRaw (k + 1) m S d / (((topBlockCount (k + 1) S d - 1).factorial : ℕ) : ℝ)) *
        topWeight (k + 1) m * (ruelleTau (k + 1) m) ^ topBlockCount (k + 1) S d *
        t ^ ((topBlockCount (k + 1) S d : ℝ) * topWeight (k + 1) m - (S.card : ℝ)) *
        Real.exp (-(t ^ topWeight (k + 1) m) * ruelleTau (k + 1) m)
    refine ⟨G, ?_, fun B₀ hB₀ ↦ ?_⟩
    · have hpref_lim : Tendsto G_pref atTop (𝓝 1) := by
        have hterm (a : ℕ) :
            Tendsto (fun B₀ : ℕ ↦ (1 : ℝ) - (a : ℝ) / (B₀ : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (a : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        simpa [G_pref] using tendsto_finset_prod' (Finset.range K₀) _ _ fun a _ ↦ hterm a
      have hI₀_rew (B₀ : ℕ) (hB : 1 ≤ B₀) :
          G_I₀ B₀ = 1 - ((B₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
            (1 - Real.exp (-y * paretoWeight α B₀ u))) / (B₀ : ℝ) := by
        have hBp : (0 : ℝ) < B₀ := Nat.cast_pos.mpr (by omega)
        have hexp_int : Integrable (fun u : ℝ ↦
            Real.exp (-(t * paretoWeight (m 0) B₀ u) ^ γ' * τ')) unitIntervalMeasure := by
          have hm_u : Measurable (fun u : ℝ ↦
              Real.exp (-(t * paretoWeight (m 0) B₀ u) ^ γ' * τ')) :=
            Real.measurable_exp.comp
              ((((measurable_const.mul ((measurable_const.mul measurable_id).pow_const
                (-1 / m 0))).pow_const γ').neg).mul measurable_const)
          refine Integrable.of_bound hm_u.aestronglyMeasurable 1
            (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          have hw := paretoWeight_pos (α := m 0) hB hu.1
          have hnn : 0 ≤ (t * paretoWeight (m 0) B₀ u) ^ γ' * τ' :=
            mul_nonneg (Real.rpow_nonneg (mul_pos ht hw).le _) hτ'.le
          linarith
        have hsub : 1 - G_I₀ B₀ =
            ∫ u in Set.Ioo (0 : ℝ) 1, (1 - Real.exp (-y * paretoWeight α B₀ u)) := by
          dsimp only [G_I₀]
          have h1_int : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂unitIntervalMeasure := by
            rw [integral_const, probReal_univ, one_smul]
          have h1_sub :
              (∫ _ : ℝ, (1 : ℝ) ∂unitIntervalMeasure) -
                ∫ u : ℝ, Real.exp (-(t * paretoWeight (m 0) B₀ u) ^ γ' * τ')
                  ∂unitIntervalMeasure =
                ∫ u : ℝ, (1 - Real.exp (-(t * paretoWeight (m 0) B₀ u) ^ γ' * τ'))
                  ∂unitIntervalMeasure :=
            (integral_sub (integrable_const (1 : ℝ)) hexp_int).symm
          nth_rw 1 [h1_int]
          rw [h1_sub, unitIntervalMeasure_def]
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          have hw := paretoWeight_pos (α := m 0) hB hu.1
          have hpow : (t * paretoWeight (m 0) B₀ u) ^ γ' * τ' = y * paretoWeight α B₀ u := by
            rw [Real.mul_rpow ht.le hw.le, paretoWeight_rpow_eq (m 0) γ' hB hu.1]
            dsimp only [y, α]; ring
          rw [neg_mul, hpow, ← neg_mul]
        rw [← hsub]
        field_simp [hBp.ne']; ring
      have hI₀_mom :
          Tendsto (fun B₀ : ℕ ↦ (B₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
              (1 - Real.exp (-y * paretoWeight α B₀ u)))
            atTop (𝓝 (t ^ m 0 * ruelleTau (k + 1) m)) := by
        have hlim_y := tendsto_pareto_zero_moment hα0 hα1 hy_pos.le
        have hlim_eq : Real.Gamma (1 - α) * y ^ α = t ^ m 0 * ruelleTau (k + 1) m := by
          have hy_pow : y ^ α = t ^ m 0 * τ' ^ α := by
            dsimp only [y]
            rw [Real.mul_rpow (Real.rpow_pos_of_pos ht _).le hτ'.le, ← Real.rpow_mul ht.le]
            congr 1; congr 1
            dsimp only [α]; field_simp [hγ'.ne']
          rw [hy_pow, ruelleTau_succ]
          dsimp only [α, γ', τ', m']; ring
        rwa [hlim_eq] at hlim_y
      have hI₀_lim :
          Tendsto (fun B₀ : ℕ ↦ (G_I₀ B₀) ^ (B₀ - K₀))
            atTop (𝓝 (Real.exp (-(t ^ m 0 * ruelleTau (k + 1) m)))) := by
        refine (tendsto_one_sub_div_pow_sub hI₀_mom K₀).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with B₀ hB₀'
        rw [hI₀_rew B₀ hB₀']
      have hJ_lim (T : Finset V) (hT : T ∈ blocks) :
          Tendsto (G_J T) atTop
            (𝓝 (m 0 * (crpBlockFactor α (topBlockCount k T (depthDrop d)) /
                (((topBlockCount k T (depthDrop d) - 1).factorial : ℕ) : ℝ)) *
              crpRaw k m' T (depthDrop d) * ruelleTau (k + 1) m *
              t ^ (m 0 - (T.card : ℝ)))) := by
        have hT_ne := mem_level0Blocks_nonempty hd hT
        let M_T := topBlockCount k T (depthDrop d)
        have hM_T : 1 ≤ M_T := topBlockCount_pos hT_ne (depthDrop d)
        let C_T : ℝ := (crpRaw k m' T (depthDrop d) / (((M_T - 1).factorial : ℕ) : ℝ)) *
          γ' * τ' ^ M_T
        have hGJ_eq (B₀ : ℕ) (hB : 1 ≤ B₀) :
            G_J T B₀ = (C_T * t ^ ((M_T : ℝ) * γ' - (T.card : ℝ))) *
              ((B₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
                paretoWeight α B₀ u ^ M_T * Real.exp (-y * paretoWeight α B₀ u)) := by
          dsimp only [G_J]
          rw [unitIntervalMeasure_def]
          calc (B₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
                paretoWeight (m 0) B₀ u ^ T.card *
                  (crpRaw k m' T (depthDrop d) /
                      (((topBlockCount k T (depthDrop d) - 1).factorial : ℕ) : ℝ) *
                    γ' * τ' ^ topBlockCount k T (depthDrop d) *
                    (t * paretoWeight (m 0) B₀ u) ^
                      ((topBlockCount k T (depthDrop d) : ℝ) * γ' - (T.card : ℝ)) *
                    Real.exp (-(t * paretoWeight (m 0) B₀ u) ^ γ' * τ'))
              = (B₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
                  (C_T * t ^ ((M_T : ℝ) * γ' - (T.card : ℝ))) *
                    (paretoWeight α B₀ u ^ M_T * Real.exp (-y * paretoWeight α B₀ u)) := by
                congr 1
                refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
                have hw := paretoWeight_pos (α := m 0) hB hu.1
                have hpow1 : paretoWeight (m 0) B₀ u ^ T.card *
                    (t * paretoWeight (m 0) B₀ u) ^ ((M_T : ℝ) * γ' - (T.card : ℝ)) =
                    t ^ ((M_T : ℝ) * γ' - (T.card : ℝ)) * paretoWeight α B₀ u ^ M_T := by
                  rw [← Real.rpow_natCast (paretoWeight (m 0) B₀ u) T.card,
                    Real.mul_rpow ht.le hw.le, ← mul_assoc,
                    mul_comm (paretoWeight (m 0) B₀ u ^ (T.card : ℝ)), mul_assoc,
                    ← Real.rpow_add hw, show (T.card : ℝ) + ((M_T : ℝ) * γ' - (T.card : ℝ)) =
                      γ' * (M_T : ℝ) by ring,
                    Real.rpow_mul hw.le, paretoWeight_rpow_eq (m 0) γ' hB hu.1, Real.rpow_natCast]
                have hpow2 : (t * paretoWeight (m 0) B₀ u) ^ γ' * τ' = y * paretoWeight α B₀ u := by
                  rw [Real.mul_rpow ht.le hw.le, paretoWeight_rpow_eq (m 0) γ' hB hu.1]
                  dsimp only [y, α]; ring
                rw [neg_mul, hpow2, ← neg_mul]
                change paretoWeight (m 0) B₀ u ^ T.card *
                    ((crpRaw k m' T (depthDrop d) / (((M_T - 1).factorial : ℕ) : ℝ)) *
                      γ' * τ' ^ M_T *
                      (t * paretoWeight (m 0) B₀ u) ^ ((M_T : ℝ) * γ' - (T.card : ℝ)) *
                      Real.exp (-y * paretoWeight α B₀ u)) =
                  (C_T * t ^ ((M_T : ℝ) * γ' - (T.card : ℝ))) *
                    (paretoWeight α B₀ u ^ M_T * Real.exp (-y * paretoWeight α B₀ u))
                calc paretoWeight (m 0) B₀ u ^ T.card *
                      ((crpRaw k m' T (depthDrop d) / (((M_T - 1).factorial : ℕ) : ℝ)) *
                        γ' * τ' ^ M_T *
                        (t * paretoWeight (m 0) B₀ u) ^ ((M_T : ℝ) * γ' - (T.card : ℝ)) *
                        Real.exp (-y * paretoWeight α B₀ u))
                    = C_T * (paretoWeight (m 0) B₀ u ^ T.card *
                        (t * paretoWeight (m 0) B₀ u) ^ ((M_T : ℝ) * γ' - (T.card : ℝ))) *
                        Real.exp (-y * paretoWeight α B₀ u) := by dsimp only [C_T]; ring
                  _ = C_T * (t ^ ((M_T : ℝ) * γ' - (T.card : ℝ)) * paretoWeight α B₀ u ^ M_T) *
                        Real.exp (-y * paretoWeight α B₀ u) := by rw [hpow1]
                  _ = (C_T * t ^ ((M_T : ℝ) * γ' - (T.card : ℝ))) *
                        (paretoWeight α B₀ u ^ M_T * Real.exp (-y * paretoWeight α B₀ u)) := by
                      ring
            _ = (C_T * t ^ ((M_T : ℝ) * γ' - (T.card : ℝ))) *
                  ((B₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
                    paretoWeight α B₀ u ^ M_T * Real.exp (-y * paretoWeight α B₀ u)) := by
                rw [integral_const_mul]; ring
        have hmom := (tendsto_pareto_pos_moment hα0 hα1 hM_T hy_pos).const_mul
          (C_T * t ^ ((M_T : ℝ) * γ' - (T.card : ℝ)))
        have hlim_T :
            (C_T * t ^ ((M_T : ℝ) * γ' - (T.card : ℝ))) *
                (α * Real.Gamma ((M_T : ℝ) - α) * y ^ (α - (M_T : ℝ))) =
              m 0 * (crpBlockFactor α M_T / (((M_T - 1).factorial : ℕ) : ℝ)) *
                crpRaw k m' T (depthDrop d) * ruelleTau (k + 1) m *
                t ^ (m 0 - (T.card : ℝ)) := by
          have hgam := Gamma_sub_eq_Gamma_one_sub_mul_crpBlockFactor hα1 hM_T
          have hy_pow : y ^ (α - (M_T : ℝ)) =
              t ^ (m 0 - (M_T : ℝ) * γ') * τ' ^ (α - (M_T : ℝ)) := by
            dsimp only [y]
            rw [Real.mul_rpow (Real.rpow_pos_of_pos ht _).le hτ'.le, ← Real.rpow_mul ht.le]
            congr 1
            dsimp only [α]; field_simp [hγ'.ne']
          have ht_pow : t ^ ((M_T : ℝ) * γ' - (T.card : ℝ)) * t ^ (m 0 - (M_T : ℝ) * γ') =
              t ^ (m 0 - (T.card : ℝ)) := by
            rw [← Real.rpow_add ht]; congr 1; ring
          have hτ_pow : τ' ^ M_T * τ' ^ (α - (M_T : ℝ)) = τ' ^ α := by
            rw [← Real.rpow_natCast τ' M_T, ← Real.rpow_add hτ']; congr 1; ring
          have hα_mul : γ' * α = m 0 := by dsimp only [α]; field_simp [hγ'.ne']
          have htau_eq : Real.Gamma (1 - α) * τ' ^ α = ruelleTau (k + 1) m := by
            rw [ruelleTau_succ]
          rw [hgam, hy_pow]
          dsimp only [C_T]
          calc (crpRaw k m' T (depthDrop d) / (((M_T - 1).factorial : ℕ) : ℝ) * γ' * τ' ^ M_T *
                  t ^ ((M_T : ℝ) * γ' - (T.card : ℝ))) *
                (α * (Real.Gamma (1 - α) * crpBlockFactor α M_T) *
                  (t ^ (m 0 - (M_T : ℝ) * γ') * τ' ^ (α - (M_T : ℝ))))
              = (γ' * α) * (crpBlockFactor α M_T / (((M_T - 1).factorial : ℕ) : ℝ)) *
                  crpRaw k m' T (depthDrop d) *
                  (Real.Gamma (1 - α) * (τ' ^ M_T * τ' ^ (α - (M_T : ℝ)))) *
                  (t ^ ((M_T : ℝ) * γ' - (T.card : ℝ)) * t ^ (m 0 - (M_T : ℝ) * γ')) := by ring
            _ = m 0 * (crpBlockFactor α M_T / (((M_T - 1).factorial : ℕ) : ℝ)) *
                  crpRaw k m' T (depthDrop d) * ruelleTau (k + 1) m *
                  t ^ (m 0 - (T.card : ℝ)) := by
                rw [hα_mul, hτ_pow, htau_eq, ht_pow]
        rw [hlim_T] at hmom
        refine hmom.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with B₀ hB₀'
        exact (hGJ_eq B₀ hB₀').symm
      have hprod_lim := tendsto_finset_prod' blocks G_J _ hJ_lim
      have hprod_eq :
          (∏ T ∈ blocks, m 0 * (crpBlockFactor α (topBlockCount k T (depthDrop d)) /
              (((topBlockCount k T (depthDrop d) - 1).factorial : ℕ) : ℝ)) *
            crpRaw k m' T (depthDrop d) * ruelleTau (k + 1) m *
            t ^ (m 0 - (T.card : ℝ))) =
          (crpRaw (k + 1) m S d / (((topBlockCount (k + 1) S d - 1).factorial : ℕ) : ℝ)) *
            topWeight (k + 1) m * (ruelleTau (k + 1) m) ^ topBlockCount (k + 1) S d *
            t ^ ((topBlockCount (k + 1) S d : ℝ) * topWeight (k + 1) m - (S.card : ℝ)) := by
        have hfac_ne : (((K₀ - 1).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hrew_term : ∀ T ∈ blocks,
            m 0 * (crpBlockFactor α (topBlockCount k T (depthDrop d)) /
                (((topBlockCount k T (depthDrop d) - 1).factorial : ℕ) : ℝ)) *
              crpRaw k m' T (depthDrop d) * ruelleTau (k + 1) m *
              t ^ (m 0 - (T.card : ℝ)) =
            (m 0 * ruelleTau (k + 1) m) * (t ^ (m 0 - (T.card : ℝ))) *
              ((crpBlockFactor α (topBlockCount k T (depthDrop d)) /
                (((topBlockCount k T (depthDrop d) - 1).factorial : ℕ) : ℝ)) *
                crpRaw k m' T (depthDrop d)) := fun T _ ↦ by ring
        have hprod_rpow :
            (∏ T ∈ blocks, t ^ (m 0 - (T.card : ℝ))) = t ^ ∑ T ∈ blocks, (m 0 - (T.card : ℝ)) := by
          clear hrew_term hJ_lim hprod_lim
          induction blocks using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Real.rpow_add ht]
        rw [Finset.prod_congr rfl hrew_term, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, hprod_rpow]
        have hsum_exp :
            (∑ T ∈ blocks, (m 0 - (T.card : ℝ))) =
              (K₀ : ℝ) * m 0 - (S.card : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Nat.cast_sum, sum_card_level0Blocks hd]
        have hm0_pow : m 0 ^ K₀ = m 0 ^ (K₀ - 1) * m 0 := by
          nth_rw 1 [show K₀ = (K₀ - 1) + 1 by omega]
          rw [pow_succ]
        rw [hsum_exp, mul_pow, hm0_pow]
        have hcrp : crpRaw (k + 1) m S d =
            ((K₀ - 1).factorial : ℝ) * (m 0) ^ (K₀ - 1) *
              ∏ T ∈ blocks, (crpBlockFactor α (topBlockCount k T (depthDrop d)) /
                (((topBlockCount k T (depthDrop d) - 1).factorial : ℕ) : ℝ)) *
                crpRaw k m' T (depthDrop d) := rfl
        have htop : topBlockCount (k + 1) S d = K₀ := rfl
        rw [htop, hcrp, topWeight_succ]
        field_simp [hfac_ne]; ring
      have hG_lim := (hpref_lim.mul hI₀_lim).mul hprod_lim
      rw [one_mul, hprod_eq] at hG_lim
      have hL_eq : Real.exp (-(t ^ m 0 * ruelleTau (k + 1) m)) *
          ((crpRaw (k + 1) m S d / (((topBlockCount (k + 1) S d - 1).factorial : ℕ) : ℝ)) *
            topWeight (k + 1) m * (ruelleTau (k + 1) m) ^ topBlockCount (k + 1) S d *
            t ^ ((topBlockCount (k + 1) S d : ℝ) * topWeight (k + 1) m - (S.card : ℝ))) = L := by
        dsimp only [L]
        rw [topWeight_succ, neg_mul]; ring
      rw [hL_eq] at hG_lim
      refine hG_lim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop K₀] with B₀ hB₀'
      dsimp only [G]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hB₀')]
    · by_cases hK₀ : K₀ ≤ B₀
      · dsimp only [G]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hK₀)]
        let F_rhs : (Fin k → ℕ) → ℝ := fun BTail ↦
          G_pref B₀ *
            (∫ u : ℝ, (∫ ωW' : RuelleWeightState k BTail,
              Real.exp (-t * paretoWeight (m 0) B₀ u *
                ruelleTotalZ m' BTail ωW') ∂ruelleWeightMeasure k BTail)
              ∂unitIntervalMeasure) ^ (B₀ - K₀) *
            ∏ T ∈ blocks, (B₀ : ℝ) * ∫ u : ℝ,
              paretoWeight (m 0) B₀ u ^ T.card *
                ruelleSchwingerLaplace m' BTail T (depthDrop d)
                  (t * paretoWeight (m 0) B₀ u) ∂unitIntervalMeasure
        refine iteratedLim_congr (F₁ := F_rhs) (fun BTail hBTail ↦ ?_) ?_
        · exact (ruelleSchwingerLaplace_succ_eq m (Fin.cons B₀ BTail) (Fin.cases hB₀ hBTail) hd ht
            hK₀).symm
        · have hlim_pref :
              IteratedLim k (fun _ : Fin k → ℕ ↦ G_pref B₀) (G_pref B₀) :=
            iteratedLim_const k (G_pref B₀)
          have hlim_I₀ :
              IteratedLim k (fun BTail ↦
                  (∫ u : ℝ, (∫ ωW' : RuelleWeightState k BTail,
                    Real.exp (-t * paretoWeight (m 0) B₀ u *
                      ruelleTotalZ m' BTail ωW') ∂ruelleWeightMeasure k BTail)
                    ∂unitIntervalMeasure) ^ (B₀ - K₀))
                ((G_I₀ B₀) ^ (B₀ - K₀)) := by
            refine iteratedLim_pow (B₀ - K₀) ?_
            refine iteratedLim_integral_of_dominated (μ := unitIntervalMeasure)
              (bound := fun _ : ℝ ↦ (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
            · intro BTail hBTail
              exact aestronglyMeasurable_integral_exp_pareto m' BTail hBTail (m 0) B₀ hB₀ ht
            · intro BTail hBTail
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              have hw := paretoWeight_pos (α := m 0) hB₀ hu.1
              have hnn : 0 ≤ ∫ ωW' : RuelleWeightState k BTail,
                  Real.exp (-t * paretoWeight (m 0) B₀ u *
                    ruelleTotalZ m' BTail ωW') ∂ruelleWeightMeasure k BTail :=
                integral_nonneg fun _ ↦ (Real.exp_pos _).le
              have hle : ∫ ωW' : RuelleWeightState k BTail,
                  Real.exp (-t * paretoWeight (m 0) B₀ u *
                    ruelleTotalZ m' BTail ωW') ∂ruelleWeightMeasure k BTail ≤ 1 := by
                have hint_e : Integrable (fun ωW' : RuelleWeightState k BTail ↦
                    Real.exp (-t * paretoWeight (m 0) B₀ u * ruelleTotalZ m' BTail ωW'))
                    (ruelleWeightMeasure k BTail) := by
                  refine Integrable.of_bound
                    (Real.measurable_exp.comp ((measurable_const.mul
                      (measurable_ruelleTotalZ m' BTail)))).aestronglyMeasurable 1 ?_
                  filter_upwards [ae_ruelleTotalZ_pos m' BTail hBTail] with ωW' hZ
                  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
                  nlinarith [mul_pos ht hw]
                have hconst1 : Integrable (fun _ : RuelleWeightState k BTail ↦ (1 : ℝ))
                    (ruelleWeightMeasure k BTail) := integrable_const _
                refine (integral_mono_ae hint_e hconst1 ?_).trans_eq ?_
                · filter_upwards [ae_ruelleTotalZ_pos m' BTail hBTail] with ωW' hZ
                  rw [Real.exp_le_one_iff]
                  nlinarith [mul_pos ht hw]
                · rw [integral_const, smul_eq_mul, mul_one,
                    Measure.real_def, (instIsProbRuelleWeight k BTail).measure_univ,
                    ENNReal.toReal_one]
              rw [Real.norm_eq_abs, abs_of_nonneg hnn]
              exact hle
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              have hw := paretoWeight_pos (α := m 0) hB₀ hu.1
              have hlim_u := ruelleWeight_laplace_iteratedLim m' hm' (mul_pos ht hw).le
              refine iteratedLim_congr (fun BTail _ ↦ ?_) hlim_u
              congr 1; ext ωW'; ring_nf
          have hlim_J : ∀ T ∈ blocks,
              IteratedLim k (fun BTail ↦ (B₀ : ℝ) * ∫ u : ℝ,
                  paretoWeight (m 0) B₀ u ^ T.card *
                    ruelleSchwingerLaplace m' BTail T (depthDrop d)
                      (t * paretoWeight (m 0) B₀ u) ∂unitIntervalMeasure)
                (G_J T B₀) := by
            intro T hT
            have hT_ne := mem_level0Blocks_nonempty hd hT
            have hT_ultra := isUltrametricOn_depthDrop hd hT
            refine iteratedLim_const_mul (B₀ : ℝ) ?_
            refine iteratedLim_integral_of_dominated (μ := unitIntervalMeasure)
              (bound := fun _ : ℝ ↦ (T.card.factorial : ℝ) * t ^ (-(T.card : ℝ)))
              ?_ (integrable_const _) ?_ ?_
            · intro BTail hBTail
              have hcont_w : ContinuousOn (fun u : ℝ ↦ paretoWeight (m 0) B₀ u) (Set.Ioo 0 1) :=
                ((continuousOn_id.const_mul (B₀ : ℝ)).rpow_const fun u hu ↦
                  Or.inl (mul_pos (Nat.cast_pos.mpr hB₀) hu.1).ne')
              have hcont_L : ContinuousOn
                  (fun u : ℝ ↦ ruelleSchwingerLaplace m' BTail T (depthDrop d)
                    (t * paretoWeight (m 0) B₀ u)) (Set.Ioo 0 1) :=
                (continuousOn_ruelleSchwingerLaplace m' BTail hBTail T (depthDrop d)).comp
                  (continuousOn_const.mul hcont_w) fun u hu ↦
                  mul_pos ht (paretoWeight_pos (α := m 0) hB₀ hu.1)
              exact ((hcont_w.pow _).mul hcont_L).aestronglyMeasurable measurableSet_Ioo
            · intro BTail hBTail
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              have hw := paretoWeight_pos (α := m 0) hB₀ hu.1
              have htw := mul_pos ht hw
              have hnn : 0 ≤ paretoWeight (m 0) B₀ u ^ T.card *
                  ruelleSchwingerLaplace m' BTail T (depthDrop d)
                    (t * paretoWeight (m 0) B₀ u) :=
                mul_nonneg (pow_nonneg hw.le _)
                  (ruelleSchwingerLaplace_nonneg m' BTail hBTail T (depthDrop d) _)
              have hfac := ruelleSchwingerLaplace_le_factorial_div_pow m' BTail hBTail T
                (depthDrop d) htw
              have hprod_le : paretoWeight (m 0) B₀ u ^ T.card *
                  ruelleSchwingerLaplace m' BTail T (depthDrop d) (t * paretoWeight (m 0) B₀ u) ≤
                  (T.card.factorial : ℝ) * t ^ (-(T.card : ℝ)) := by
                calc paretoWeight (m 0) B₀ u ^ T.card *
                      ruelleSchwingerLaplace m' BTail T (depthDrop d) (t * paretoWeight (m 0) B₀ u)
                    ≤ paretoWeight (m 0) B₀ u ^ T.card *
                        ((T.card.factorial : ℝ) *
                          (t * paretoWeight (m 0) B₀ u) ^ (-(T.card : ℝ))) :=
                      mul_le_mul_of_nonneg_left hfac (pow_nonneg hw.le _)
                  _ = (T.card.factorial : ℝ) * t ^ (-(T.card : ℝ)) *
                        (paretoWeight (m 0) B₀ u ^ (T.card : ℝ) *
                          paretoWeight (m 0) B₀ u ^ (-(T.card : ℝ))) := by
                      rw [Real.mul_rpow ht.le hw.le, Real.rpow_natCast]; ring
                  _ = (T.card.factorial : ℝ) * t ^ (-(T.card : ℝ)) := by
                      rw [← Real.rpow_add hw, add_neg_cancel, Real.rpow_zero, mul_one]
              rw [Real.norm_eq_abs, abs_of_nonneg hnn]
              exact hprod_le
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              have hw := paretoWeight_pos (α := m 0) hB₀ hu.1
              have htw := mul_pos ht hw
              have hih := ruelle_schwinger_laplace_iteratedLim m' hm' T hT_ne (depthDrop d)
                (isUltrametricOn_depthDrop hd hT) htw
              exact iteratedLim_const_mul (paretoWeight (m 0) B₀ u ^ T.card) hih
          exact iteratedLim_mul (iteratedLim_mul hlim_pref hlim_I₀)
            (iteratedLim_finsetProd blocks _ _ hlim_J)
      · dsimp only [G]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hK₀)]
        refine iteratedLim_congr (fun BTail _ ↦ ?_) (iteratedLim_const k 0)
        exact (ruelleSchwingerLaplace_eq_zero_of_lt_card m (Fin.cons B₀ BTail) hd
          (Nat.lt_of_not_ge hK₀) t).symm

end SchwingerIteratedLaplace

/-! ### Tonelli identity and Gamma-Schwinger iterated limit -/

section SchwingerGamma

/-- **Tonelli identity** relating the Gamma-weighted integral of `ruelleSchwingerLaplace`
to the expected normalized leaf-block weight `𝔼[leafBlockWeight / ruelleTotalZ ^ #S]`. -/
theorem integral_rpow_mul_ruelleSchwingerLaplace_eq {k : ℕ} {V : Type*} [DecidableEq V]
    (m : Fin k → ℝ) (B : Fin k → ℕ) (hB : PosBranching B) {S : Finset V} (hS : S.Nonempty)
    (d : V → V → Fin (k + 1)) :
    (((S.card - 1).factorial : ℕ) : ℝ)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((S.card : ℝ) - 1) * ruelleSchwingerLaplace m B S d t =
      ∫ ωW : RuelleWeightState k B,
        leafBlockWeight m B ωW S d / (ruelleTotalZ m B ωW) ^ S.card ∂ruelleWeightMeasure k B := by
  let μt : Measure ℝ := volume.restrict (Set.Ioi 0)
  let μW : Measure (RuelleWeightState k B) := ruelleWeightMeasure k B
  let g : ℝ × RuelleWeightState k B → ℝ := fun p ↦
    p.1 ^ ((S.card : ℝ) - 1) *
      (leafBlockWeight m B p.2 S d * Real.exp (-p.1 * ruelleTotalZ m B p.2))
  have hg_meas : Measurable g :=
    (measurable_fst.pow_const _).mul
      (((measurable_leafBlockWeight m B S d).comp measurable_snd).mul
        (Real.measurable_exp.comp
          (measurable_fst.neg.mul ((measurable_ruelleTotalZ m B).comp measurable_snd))))
  have hp1_ae : ∀ᵐ p ∂(μt.prod μW), p.1 ∈ Set.Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hp2_ae : ∀ᵐ p ∂(μt.prod μW), RuelleWeightGood p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_ruelleWeightGood B)
  have hg_nn_ae : ∀ᵐ p ∂(μt.prod μW), 0 ≤ g p := by
    filter_upwards [hp1_ae, hp2_ae] with p hp1 hp2
    have ht0 : 0 < p.1 := hp1
    exact mul_nonneg (Real.rpow_nonneg ht0.le _)
      (mul_nonneg (leafBlockWeight_nonneg_of_good m B hB hp2 S d) (Real.exp_pos _).le)
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hgamma_fac : Real.Gamma (S.card : ℝ) = (((S.card - 1).factorial : ℕ) : ℝ) := by
    have hcard : (S.card : ℝ) = (((S.card - 1 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (Nat.sub_add_cancel hS.card_pos).symm
    rw [hcard, Real.Gamma_nat_eq_factorial]
  have hinner_val (ωW : RuelleWeightState k B) (hωW : RuelleWeightGood ωW) :
      ∫ t in Set.Ioi (0 : ℝ), g (t, ωW) =
        (leafBlockWeight m B ωW S d / (ruelleTotalZ m B ωW) ^ S.card) *
          (((S.card - 1).factorial : ℕ) : ℝ) := by
    have hz := ruelleTotalZ_pos_of_good m B hB hωW
    have hgam := integral_rpow_mul_exp_neg_Ioi (r := (S.card : ℝ)) hS_pos hz
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), g (t, ωW) =
        leafBlockWeight m B ωW S d *
          ∫ t in Set.Ioi (0 : ℝ), t ^ ((S.card : ℝ) - 1) * Real.exp (-t * ruelleTotalZ m B ωW) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [g]; ring
    rw [hcongr, hgam, Real.rpow_neg hz.le, Real.rpow_natCast, hgamma_fac]
    ring
  have hg_lint : ∫⁻ p, ‖g p‖ₑ ∂(μt.prod μW) < ⊤ := by
    have h_enorm : ∫⁻ p, ‖g p‖ₑ ∂(μt.prod μW) = ∫⁻ p, ENNReal.ofReal (g p) ∂(μt.prod μW) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg_nn_ae] with p hp
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hp]
    rw [h_enorm, lintegral_prod_symm _ hg_meas.ennreal_ofReal.aemeasurable]
    have hW_le : ∫⁻ ωW, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g (t, ωW))) ∂μW ≤
        ∫⁻ _ : RuelleWeightState k B,
          ENNReal.ofReal (((S.card - 1).factorial : ℕ) : ℝ) ∂μW := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_ruelleWeightGood B] with ωW hωW
      have hz := ruelleTotalZ_pos_of_good m B hB hωW
      have hint_t : IntegrableOn (fun t : ℝ ↦ g (t, ωW)) (Set.Ioi 0) := by
        have h1 := integrableOn_rpow_mul_exp_neg_Ioi (r := (S.card : ℝ)) hS_pos hz
        refine (h1.const_mul (leafBlockWeight m B ωW S d)).congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
        dsimp only [g]; ring
      have hnn_t : ∀ᵐ t ∂μt, 0 ≤ g (t, ωW) :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _)
            (mul_nonneg (leafBlockWeight_nonneg_of_good m B hB hωW S d) (Real.exp_pos _).le)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_t, hinner_val ωW hωW]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv : leafBlockWeight m B ωW S d / (ruelleTotalZ m B ωW) ^ S.card ≤ 1 := by
        rw [div_le_one (pow_pos hz _)]
        exact leafBlockWeight_le_totalZ_pow_of_good m B hB hωW S d
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hdiv
    have hconst_lt :
        ∫⁻ _ : RuelleWeightState k B,
          ENNReal.ofReal (((S.card - 1).factorial : ℕ) : ℝ) ∂μW < ⊤ := by
      rw [lintegral_const, (instIsProbRuelleWeight k B).measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hW_le hconst_lt
  have hg_int : Integrable g (μt.prod μW) := ⟨hg_meas.aestronglyMeasurable, hg_lint⟩
  have hprod1 : ∫ p, g p ∂(μt.prod μW) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ ((S.card : ℝ) - 1) * ruelleSchwingerLaplace m B S d t := by
    rw [integral_prod g hg_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    change (∫ ωW, t ^ ((S.card : ℝ) - 1) *
        (leafBlockWeight m B ωW S d * Real.exp (-t * ruelleTotalZ m B ωW)) ∂μW) = _
    rw [integral_const_mul]
    rfl
  have hprod2 : ∫ p, g p ∂(μt.prod μW) =
      (((S.card - 1).factorial : ℕ) : ℝ) *
        ∫ ωW : RuelleWeightState k B,
          leafBlockWeight m B ωW S d / (ruelleTotalZ m B ωW) ^ S.card ∂μW := by
    rw [integral_prod_symm g hg_int, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ruelleWeightGood B] with ωW hωW
    change (∫ t in Set.Ioi (0 : ℝ), g (t, ωW)) = _
    rw [hinner_val ωW hωW, mul_comm]
  have hfac_ne : (((S.card - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc (((S.card - 1).factorial : ℕ) : ℝ)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((S.card : ℝ) - 1) * ruelleSchwingerLaplace m B S d t
      = (((S.card - 1).factorial : ℕ) : ℝ)⁻¹ * ∫ p, g p ∂(μt.prod μW) := by rw [hprod1]
    _ = (((S.card - 1).factorial : ℕ) : ℝ)⁻¹ *
          ((((S.card - 1).factorial : ℕ) : ℝ) *
            ∫ ωW : RuelleWeightState k B,
              leafBlockWeight m B ωW S d / (ruelleTotalZ m B ωW) ^ S.card ∂μW) := by rw [hprod2]
    _ = ∫ ωW : RuelleWeightState k B,
          leafBlockWeight m B ωW S d / (ruelleTotalZ m B ωW) ^ S.card ∂μW := by
        field_simp [hfac_ne]

private lemma crp_gamma_substitution {M : ℕ} (hM : 1 ≤ M) {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) :
    ∫ t in Set.Ioi (0 : ℝ),
        γ * τ ^ M * t ^ ((M : ℝ) * γ - 1) * Real.exp (-(t ^ γ) * τ) =
      (((M - 1).factorial : ℕ) : ℝ) := by
  let φ : ℝ → ℝ := fun t ↦ τ * t ^ γ
  let φ' : ℝ → ℝ := fun t ↦ τ * γ * t ^ (γ - 1)
  let h : ℝ → ℝ := fun u ↦ u ^ ((M : ℝ) - 1) * Real.exp (-u)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi 0) t := fun t ht ↦ by
    have hd : HasDerivAt φ (τ * (γ * t ^ (γ - 1))) t :=
      (Real.hasDerivAt_rpow_const (p := γ) (Or.inl (Set.mem_Ioi.mp ht).ne')).const_mul τ
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi 0) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have ht1 : 0 < t₁ := ht₁
    have ht2 : 0 < t₂ := ht₂
    have heq' : t₁ ^ γ = t₂ ^ γ := mul_left_cancel₀ hτ.ne' heq
    have hpow := congrArg (fun x : ℝ ↦ x ^ (1 / γ)) heq'
    rwa [← Real.rpow_mul ht1.le, ← Real.rpow_mul ht2.le, mul_one_div_cancel hγ.ne',
      Real.rpow_one, Real.rpow_one] at hpow
  have himg : φ '' Set.Ioi 0 = Set.Ioi 0 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mul_pos hτ (Real.rpow_pos_of_pos ht _)
    · intro hu
      refine ⟨(u / τ) ^ (1 / γ), Real.rpow_pos_of_pos (div_pos hu hτ) _, ?_⟩
      dsimp only [φ]
      rw [← Real.rpow_mul (div_pos hu hτ).le, one_div_mul_cancel hγ.ne', Real.rpow_one,
        mul_div_cancel₀ _ hτ.ne']
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj h
  rw [himg] at hcv
  have hlhs :
      ∫ t in Set.Ioi (0 : ℝ),
          γ * τ ^ M * t ^ ((M : ℝ) * γ - 1) * Real.exp (-(t ^ γ) * τ) =
        ∫ t in Set.Ioi (0 : ℝ), |φ' t| • h (φ t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have hφ'_pos : 0 < φ' t := mul_pos (mul_pos hτ hγ) (Real.rpow_pos_of_pos ht0 _)
    rw [smul_eq_mul, abs_of_pos hφ'_pos]
    dsimp only [φ, φ', h]
    have hpow_tau : τ * τ ^ ((M : ℝ) - 1) = τ ^ M := by
      nth_rw 1 [← Real.rpow_one τ]
      rw [← Real.rpow_add hτ, add_sub_cancel, Real.rpow_natCast]
    have hpow_t : t ^ (γ - 1) * (t ^ γ) ^ ((M : ℝ) - 1) = t ^ ((M : ℝ) * γ - 1) := by
      rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      congr 1; ring
    have hexp : Real.exp (-(t ^ γ) * τ) = Real.exp (-(τ * t ^ γ)) := by congr 1; ring
    rw [Real.mul_rpow hτ.le (Real.rpow_pos_of_pos ht0 _).le, hexp]
    calc γ * τ ^ M * t ^ ((M : ℝ) * γ - 1) * Real.exp (-(τ * t ^ γ))
        = γ * (τ * τ ^ ((M : ℝ) - 1)) * (t ^ (γ - 1) * (t ^ γ) ^ ((M : ℝ) - 1)) *
            Real.exp (-(τ * t ^ γ)) := by rw [hpow_tau, hpow_t]
      _ = τ * γ * t ^ (γ - 1) *
            (τ ^ ((M : ℝ) - 1) * (t ^ γ) ^ ((M : ℝ) - 1) * Real.exp (-(τ * t ^ γ))) := by ring
  have hrhs : ∫ u in Set.Ioi (0 : ℝ), h u = (((M - 1).factorial : ℕ) : ℝ) := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hgam := integral_rpow_mul_exp_neg_Ioi (r := (M : ℝ)) hM_pos zero_lt_one
    have hcongr : ∫ u in Set.Ioi (0 : ℝ), h u =
        ∫ u in Set.Ioi (0 : ℝ), u ^ ((M : ℝ) - 1) * Real.exp (-u * 1) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [h]; rw [mul_one]
    have hM_eq : (M : ℝ) = (((M - 1 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (Nat.sub_add_cancel hM).symm
    rw [hcongr, hgam, Real.one_rpow, one_mul, hM_eq, Real.Gamma_nat_eq_factorial]
  rw [hlhs, ← hcv, hrhs]

/-- **Main CRP Schwinger iterated limit**: for every `StrictRuelleWeights m`, nonempty `S`,
and ultrametric `d` on `S`, `𝔼[leafBlockWeight / ruelleTotalZ ^ #S]` converges along
`IteratedLim k` to `crpProb k m S d`. -/
theorem ruelle_schwinger_gamma_iteratedLim {k : ℕ} {V : Type*} [DecidableEq V]
    (m : Fin k → ℝ) (hm : StrictRuelleWeights m) {S : Finset V} (hS : S.Nonempty)
    {d : V → V → Fin (k + 1)} (hd : IsUltrametricOn S d) :
    IteratedLim k (fun B ↦ ∫ ωW : RuelleWeightState k B,
        leafBlockWeight m B ωW S d / (ruelleTotalZ m B ωW) ^ S.card ∂ruelleWeightMeasure k B)
      (crpProb k m S d) := by
  let μt : Measure ℝ := volume.restrict (Set.Ioi 0)
  set γ : ℝ := topWeight k m
  set τ : ℝ := ruelleTau k m
  set M : ℕ := topBlockCount k S d
  have hγ : 0 < γ := topWeight_pos hm
  have hτ : 0 < τ := ruelleTau_pos hm
  have hM : 1 ≤ M := topBlockCount_pos hS d
  obtain ⟨C_lo, hC_lo, hlo⟩ := ruelleSchwingerLaplace_le_const_t_pow_topWeight m hm S hS d hd
  obtain ⟨C_hi, hC_hi, hhi⟩ := ruelleSchwingerLaplace_le_const_div_t_pow_add_one m hm S d
  let f : (Fin k → ℕ) → ℝ → ℝ := fun B t ↦
    t ^ ((S.card : ℝ) - 1) * ruelleSchwingerLaplace m B S d t
  let g_lim : ℝ → ℝ := fun t ↦
    (crpRaw k m S d / (((M - 1).factorial : ℕ) : ℝ)) *
      (γ * τ ^ M * t ^ ((M : ℝ) * γ - 1) * Real.exp (-(t ^ γ) * τ))
  let bound : ℝ → ℝ := fun t ↦ if t ≤ 1 then C_lo * t ^ (γ - 1) else C_hi * t ^ (-2 : ℝ)
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hx ↦ (le_or_gt x 1).imp (⟨hx, ·⟩) id, fun h ↦ h.elim (·.1) fun hx ↦ by linarith⟩
  have hbound_int : Integrable bound μt := by
    have hi1 : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1)) (Set.Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < γ - 1)).1
    have hi2 : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    have hb1 : IntegrableOn bound (Set.Ioc 0 1) volume :=
      (hi1.const_mul C_lo).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by dsimp only [bound]; simp [ht.2])
    have hb2 : IntegrableOn bound (Set.Ioi 1) volume :=
      (hi2.const_mul C_hi).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          dsimp only [bound]; simp [not_le.mpr ht])
    change IntegrableOn bound (Set.Ioi 0) volume
    rw [hsplit]
    exact hb1.union hb2
  have hf_meas (B : Fin k → ℕ) (hB : PosBranching B) : AEStronglyMeasurable (f B) μt := by
    have hcont : ContinuousOn (f B) (Set.Ioi 0) :=
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
        (continuousOn_ruelleSchwingerLaplace m B hB S d)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hf_bound (B : Fin k → ℕ) (hB : PosBranching B) : ∀ᵐ t ∂μt, ‖f B t‖ ≤ bound t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have hnn : 0 ≤ f B t := mul_nonneg (Real.rpow_nonneg ht0.le _)
      (ruelleSchwingerLaplace_nonneg m B hB S d t)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hrew : f B t = t ^ (-1 : ℝ) * (t ^ S.card * ruelleSchwingerLaplace m B S d t) := by
      dsimp only [f]
      rw [← mul_assoc, ← Real.rpow_natCast t S.card, ← Real.rpow_add ht0]
      congr 2; ring
    rw [hrew]
    dsimp only [bound]
    split_ifs with ht1
    · calc t ^ (-1 : ℝ) * (t ^ S.card * ruelleSchwingerLaplace m B S d t)
          ≤ t ^ (-1 : ℝ) * (C_lo * t ^ γ) :=
            mul_le_mul_of_nonneg_left (hlo B hB ht0 ht1) (Real.rpow_nonneg ht0.le _)
        _ = C_lo * (t ^ (-1 : ℝ) * t ^ γ) := by ring
        _ = C_lo * t ^ (γ - 1) := by rw [← Real.rpow_add ht0]; congr 2; ring
    · calc t ^ (-1 : ℝ) * (t ^ S.card * ruelleSchwingerLaplace m B S d t)
          ≤ t ^ (-1 : ℝ) * (C_hi * t ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hhi B hB ht0) (Real.rpow_nonneg ht0.le _)
        _ = C_hi * (t ^ (-1 : ℝ) * t ^ (-1 : ℝ)) := by ring
        _ = C_hi * t ^ (-2 : ℝ) := by rw [← Real.rpow_add ht0]; congr 2; norm_num
  have hf_lim : ∀ᵐ t ∂μt, IteratedLim k (fun B ↦ f B t) (g_lim t) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have hlim := iteratedLim_const_mul (t ^ ((S.card : ℝ) - 1))
      (ruelle_schwinger_laplace_iteratedLim m hm S hS d hd ht0)
    have hmul_eq : t ^ ((S.card : ℝ) - 1) *
        ((crpRaw k m S d / (((M - 1).factorial : ℕ) : ℝ)) * γ * τ ^ M *
          t ^ ((M : ℝ) * γ - (S.card : ℝ)) * Real.exp (-(t ^ γ) * τ)) = g_lim t := by
      have hpow : t ^ ((S.card : ℝ) - 1) * t ^ ((M : ℝ) * γ - (S.card : ℝ)) =
          t ^ ((M : ℝ) * γ - 1) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      dsimp only [g_lim]
      calc t ^ ((S.card : ℝ) - 1) *
            ((crpRaw k m S d / (((M - 1).factorial : ℕ) : ℝ)) * γ * τ ^ M *
              t ^ ((M : ℝ) * γ - (S.card : ℝ)) * Real.exp (-(t ^ γ) * τ))
          = (crpRaw k m S d / (((M - 1).factorial : ℕ) : ℝ)) * (γ * τ ^ M *
              (t ^ ((S.card : ℝ) - 1) * t ^ ((M : ℝ) * γ - (S.card : ℝ))) *
              Real.exp (-(t ^ γ) * τ)) := by ring
        _ = (crpRaw k m S d / (((M - 1).factorial : ℕ) : ℝ)) *
              (γ * τ ^ M * t ^ ((M : ℝ) * γ - 1) * Real.exp (-(t ^ γ) * τ)) := by rw [hpow]
    rwa [hmul_eq] at hlim
  have hiter_int := iteratedLim_integral_of_dominated hf_meas hbound_int hf_bound hf_lim
  have hiter_mul := iteratedLim_const_mul ((((S.card - 1).factorial : ℕ) : ℝ)⁻¹) hiter_int
  have hM_fac : (((M - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hlim_val :
      (((S.card - 1).factorial : ℕ) : ℝ)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), g_lim t = crpProb k m S d := by
    have hpull : ∫ t in Set.Ioi (0 : ℝ), g_lim t =
        (crpRaw k m S d / (((M - 1).factorial : ℕ) : ℝ)) *
          ∫ t in Set.Ioi (0 : ℝ),
            γ * τ ^ M * t ^ ((M : ℝ) * γ - 1) * Real.exp (-(t ^ γ) * τ) := by
      dsimp only [g_lim]
      exact integral_const_mul _ _
    rw [hpull, crp_gamma_substitution hM hγ hτ, div_mul_cancel₀ _ hM_fac]
    change (((S.card - 1).factorial : ℕ) : ℝ)⁻¹ * crpRaw k m S d =
      if IsUltrametricOn S d then
        crpRaw k m S d / (((S.card - 1).factorial : ℕ) : ℝ)
      else 0
    rw [ite_eq_left_of_eq_true _ _ (eq_true hd), div_eq_inv_mul]
  rw [hlim_val] at hiter_mul
  refine iteratedLim_congr (fun B hB ↦ ?_) hiter_mul
  exact integral_rpow_mul_ruelleSchwingerLaplace_eq m B hB hS d

end SchwingerGamma

/-! ### Sum-to-one for CRP probabilities and simultaneous finite-`B` approximation -/

section CRPSumToOne

private lemma iteratedLim_finsetSum {ι : Type*} :
    ∀ (s : Finset ι) {k : ℕ} (F : ι → (Fin k → ℕ) → ℝ) (L : ι → ℝ),
      (∀ i ∈ s, IteratedLim k (F i) (L i)) →
      IteratedLim k (fun b ↦ ∑ i ∈ s, F i b) (∑ i ∈ s, L i) := by
  classical
  intro s k F L hL
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using iteratedLim_const k (0 : ℝ)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact iteratedLim_add (hL a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))

private lemma crpRaw_empty {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} (m : Fin k → ℝ) (d : V → V → Fin (k + 1)), crpRaw k m ∅ d = 1
  | 0, _, _ => by
    change (((∅ : Finset V).card - 1).factorial : ℝ) = 1
    simp
  | k + 1, m, d => by
    have hbl : level0Blocks (∅ : Finset V) d = ∅ := Finset.image_empty _
    change (((level0Blocks (∅ : Finset V) d).card - 1).factorial : ℝ) *
        (m 0) ^ ((level0Blocks (∅ : Finset V) d).card - 1) *
        (∏ T ∈ level0Blocks (∅ : Finset V) d, _) = 1
    simp [hbl]

private lemma crpProb_sum_univ_eq_one_strict {k n : ℕ} {m : Fin k → ℝ}
    (hm : StrictRuelleWeights m) :
    ∑ d : Fin n → Fin n → Fin (k + 1), crpProb k m Finset.univ d = 1 := by
  classical
  cases n with
  | zero =>
    have hd_sub : ∀ d : Fin 0 → Fin 0 → Fin (k + 1), crpProb k m Finset.univ d = 1 := fun d ↦ by
      have hu : IsUltrametricOn (∅ : Finset (Fin 0)) d :=
        ⟨fun u hu ↦ False.elim (Finset.notMem_empty u hu),
         fun u hu ↦ False.elim (Finset.notMem_empty u hu),
         fun u hu ↦ False.elim (Finset.notMem_empty u hu)⟩
      change (if IsUltrametricOn (Finset.univ : Finset (Fin 0)) d then
          crpRaw k m Finset.univ d /
            ((((Finset.univ : Finset (Fin 0)).card - 1).factorial : ℕ) : ℝ)
        else 0) = 1
      simp [hu, crpRaw_empty]
    have huniq : Unique (Fin 0 → Fin 0 → Fin (k + 1)) :=
      ⟨⟨fun i _ ↦ Fin.elim0 i⟩, fun d ↦ funext fun i ↦ Fin.elim0 i⟩
    rw [Fintype.sum_unique]
    exact hd_sub _
  | succ n' =>
    have hS : (Finset.univ : Finset (Fin (n' + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
    let F : (Fin (n' + 1) → Fin (n' + 1) → Fin (k + 1)) → (Fin k → ℕ) → ℝ := fun d B ↦
      ∫ ωW : RuelleWeightState k B,
        leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ (n' + 1)
          ∂ruelleWeightMeasure k B
    have hterm_lim : ∀ d : Fin (n' + 1) → Fin (n' + 1) → Fin (k + 1),
        IteratedLim k (F d) (crpProb k m Finset.univ d) := by
      intro d
      by_cases hd : IsUltrametricOn (Finset.univ : Finset (Fin (n' + 1))) d
      · simpa only [F, Finset.card_univ, Fintype.card_fin] using
          ruelle_schwinger_gamma_iteratedLim m hm hS hd
      · rw [crpProb_of_not_ultrametric m hd]
        refine iteratedLim_congr (fun B _ ↦ ?_) (iteratedLim_const k 0)
        dsimp only [F]
        have hzero (ωW : RuelleWeightState k B) : leafBlockWeight m B ωW Finset.univ d = 0 :=
          leafBlockWeight_eq_zero_of_not_ultrametric m B ωW hd
        simp [hzero]
    have hsum_lim := iteratedLim_finsetSum Finset.univ F (fun d ↦ crpProb k m Finset.univ d)
      fun d _ ↦ hterm_lim d
    have hsum_eq_one : ∀ B : Fin k → ℕ, PosBranching B →
        ∑ d : Fin (n' + 1) → Fin (n' + 1) → Fin (k + 1), F d B = 1 := by
      intro B hB
      have hint (d : Fin (n' + 1) → Fin (n' + 1) → Fin (k + 1)) :
          Integrable (fun ωW : RuelleWeightState k B ↦
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ (n' + 1))
            (ruelleWeightMeasure k B) := by
        have hmeas : Measurable (fun ωW : RuelleWeightState k B ↦
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ (n' + 1)) :=
          (measurable_leafBlockWeight m B Finset.univ d).div
            ((measurable_ruelleTotalZ m B).pow_const _)
        refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
        filter_upwards [ae_ruelleWeightGood B] with ωW hωW
        have hz := ruelleTotalZ_pos_of_good m B hB hωW
        have hnn := div_nonneg (leafBlockWeight_nonneg_of_good m B hB hωW Finset.univ d)
          (pow_nonneg hz.le (n' + 1))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, div_le_one (pow_pos hz _)]
        simpa only [Finset.card_univ, Fintype.card_fin] using
          leafBlockWeight_le_totalZ_pow_of_good m B hB hωW Finset.univ d
      dsimp only [F]
      rw [← integral_finsetSum Finset.univ fun d _ ↦ hint d]
      have hae1 : ∀ᵐ ωW ∂ruelleWeightMeasure k B,
          (∑ d : Fin (n' + 1) → Fin (n' + 1) → Fin (k + 1),
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ (n' + 1)) = 1 := by
        filter_upwards [ae_ruelleTotalZ_pos m B hB] with ωW hz
        rw [← Finset.sum_div, sum_leafBlockWeight_univ, Fintype.card_fin,
          div_self (pow_pos hz _).ne']
      rw [integral_congr_ae hae1, integral_const, smul_eq_mul, mul_one,
        Measure.real_def, (instIsProbRuelleWeight k B).measure_univ, ENNReal.toReal_one]
    have hconst := iteratedLim_congr (fun B hB ↦ (hsum_eq_one B hB).symm) (iteratedLim_const k 1)
    exact iteratedLim_unique hsum_lim hconst

/-- Perturb a monotone `[0, 1]`-valued weight vector `m` into a `StrictRuelleWeights` vector. -/
noncomputable def perturbWeights {k : ℕ} (m : Fin k → ℝ) (ε : ℝ) (r : Fin k) : ℝ :=
  (1 - ε) * m r + (ε / 2) ^ (k - (r : ℕ))

lemma perturbWeights_def {k : ℕ} (m : Fin k → ℝ) (ε : ℝ) (r : Fin k) :
    perturbWeights m ε r = (1 - ε) * m r + (ε / 2) ^ (k - (r : ℕ)) := rfl

lemma strictRuelleWeights_perturbWeights {k : ℕ} {m : Fin k → ℝ}
    (hm : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) :
    StrictRuelleWeights (perturbWeights m ε) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hε2_0 : 0 < ε / 2 := half_pos hε0
  have hε2_1 : ε / 2 < 1 := by linarith
  refine ⟨fun r ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · have hpow : 0 < (ε / 2) ^ (k - (r : ℕ)) := pow_pos hε2_0 _
    dsimp only [perturbWeights]
    linarith [mul_nonneg h1ε.le (hm r).1]
  · have hsub_pos : 1 ≤ k - (r : ℕ) := by have := r.isLt; omega
    have hpow_le : (ε / 2) ^ (k - (r : ℕ)) ≤ ε / 2 := by
      have h1 : k - (r : ℕ) = (k - (r : ℕ) - 1) + 1 := by omega
      rw [h1, pow_succ']
      exact mul_le_of_le_one_right hε2_0.le (pow_le_one₀ hε2_0.le hε2_1.le)
    have hm_le : (1 - ε) * m r ≤ 1 - ε := mul_le_of_le_one_right h1ε.le (hm r).2
    dsimp only [perturbWeights]
    linarith
  · have hsub_lt : k - (j : ℕ) < k - (i : ℕ) := by
      have hi := i.isLt
      have hj := j.isLt
      change (i : ℕ) < (j : ℕ) at hij
      omega
    have hpow_lt : (ε / 2) ^ (k - (i : ℕ)) < (ε / 2) ^ (k - (j : ℕ)) :=
      pow_lt_pow_right_of_lt_one₀ hε2_0 hε2_1 hsub_lt
    have hm_le : (1 - ε) * m i ≤ (1 - ε) * m j :=
      mul_le_mul_of_nonneg_left (hm_mono hij.le) h1ε.le
    dsimp only [perturbWeights]
    linarith

private lemma tendsto_perturbWeights {k : ℕ} (m : Fin k → ℝ) (r : Fin k) :
    Tendsto (fun ε : ℝ ↦ perturbWeights m ε r) (𝓝[>] 0) (𝓝 (m r)) := by
  have hsub : k - (r : ℕ) ≠ 0 := by have := r.isLt; omega
  have hc : Continuous (fun ε : ℝ ↦ (1 - ε) * m r + (ε / 2) ^ (k - (r : ℕ))) := by fun_prop
  have h0 : (1 - (0 : ℝ)) * m r + ((0 : ℝ) / 2) ^ (k - (r : ℕ)) = m r := by
    simp [zero_pow hsub]
  rw [← h0]
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_crpRaw_perturbWeights {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} (m : Fin k → ℝ), (∀ r, 0 ≤ m r ∧ m r ≤ 1) → Monotone m →
      ∀ (S : Finset V) (d : V → V → Fin (k + 1)),
        Tendsto (fun ε : ℝ ↦ crpRaw k (perturbWeights m ε) S d) (𝓝[>] 0) (𝓝 (crpRaw k m S d))
  | 0, _, _, _, S, _ => by
    simp only [crpRaw]
    exact tendsto_const_nhds
  | k + 1, m, hm, hm_mono, S, d => by
    let m' : Fin k → ℝ := fun r ↦ m r.succ
    have hm' : ∀ r, 0 ≤ m' r ∧ m' r ≤ 1 := fun r ↦ hm r.succ
    have hm'_mono : Monotone m' := fun _ _ h ↦ hm_mono (Fin.succ_le_succ_iff.mpr h)
    have hsucc_eq (ε : ℝ) :
        (fun r : Fin k ↦ perturbWeights m ε r.succ) = perturbWeights m' ε := by
      ext r
      simp [perturbWeights, m', Fin.val_succ]
    have hm0_lim : Tendsto (fun ε : ℝ ↦ perturbWeights m ε 0) (𝓝[>] 0) (𝓝 (m 0)) :=
      tendsto_perturbWeights m 0
    have hratio_lim :
        Tendsto (fun ε : ℝ ↦ perturbWeights m ε 0 /
            topWeight k (fun r ↦ perturbWeights m ε r.succ))
          (𝓝[>] 0) (𝓝 (m 0 / topWeight k m')) := by
      cases k with
      | zero =>
        simpa [topWeight_zero] using hm0_lim
      | succ k' =>
        simp only [topWeight_succ]
        change Tendsto (fun ε : ℝ ↦ perturbWeights m ε 0 / perturbWeights m ε (Fin.succ 0))
          (𝓝[>] 0) (𝓝 (m 0 / m (Fin.succ 0)))
        by_cases hm1 : m (Fin.succ 0) = 0
        · have hm0_zero : m 0 = 0 :=
            le_antisymm (hm1 ▸ hm_mono (Fin.zero_le _)) (hm 0).1
          rw [hm0_zero, hm1, div_zero]
          have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              perturbWeights m ε 0 / perturbWeights m ε (Fin.succ 0) = ε / 2 := by
            filter_upwards [self_mem_nhdsWithin] with ε hε
            have hε0 : 0 < ε := hε
            have hε2 : (ε / 2) ^ (k' + 1) ≠ 0 := (pow_pos (half_pos hε0) _).ne'
            simp only [perturbWeights, hm0_zero, hm1, mul_zero, zero_add, Fin.val_zero,
              Fin.val_succ, Nat.sub_zero]
            rw [show k' + 1 + 1 - (0 + 1) = k' + 1 by omega,
              show k' + 1 + 1 = (k' + 1) + 1 by rfl, pow_succ, mul_div_cancel_left₀ _ hε2]
          have hhalf : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝 0) := by
            simpa using ((continuous_id.div_const 2).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) / 2)))
          exact hhalf.congr' (heq.mono fun _ h ↦ h.symm)
        · exact hm0_lim.div (tendsto_perturbWeights m (Fin.succ 0)) hm1
    have hbf_lim (T : Finset V) :
        Tendsto (fun ε : ℝ ↦
            crpBlockFactor (perturbWeights m ε 0 /
                topWeight k (fun r ↦ perturbWeights m ε r.succ))
              (topBlockCount k T (depthDrop d)))
          (𝓝[>] 0)
          (𝓝 (crpBlockFactor (m 0 / topWeight k m') (topBlockCount k T (depthDrop d)))) := by
      simp_rw [crpBlockFactor_def]
      exact tendsto_finset_prod_filter _ _ _ fun a _ ↦ tendsto_const_nhds.sub hratio_lim
    have hsub_lim (T : Finset V) :
        Tendsto (fun ε : ℝ ↦
            crpRaw k (fun r ↦ perturbWeights m ε r.succ) T (depthDrop d))
          (𝓝[>] 0) (𝓝 (crpRaw k m' T (depthDrop d))) := by
      simp_rw [hsucc_eq]
      exact tendsto_crpRaw_perturbWeights m' hm' hm'_mono T (depthDrop d)
    have hprod_lim :
        Tendsto (fun ε : ℝ ↦ ∏ T ∈ level0Blocks S d,
            (crpBlockFactor (perturbWeights m ε 0 /
                topWeight k (fun r ↦ perturbWeights m ε r.succ))
              (topBlockCount k T (depthDrop d)) /
                (((topBlockCount k T (depthDrop d) - 1).factorial : ℕ) : ℝ)) *
              crpRaw k (fun r ↦ perturbWeights m ε r.succ) T (depthDrop d))
          (𝓝[>] 0)
          (𝓝 (∏ T ∈ level0Blocks S d,
            (crpBlockFactor (m 0 / topWeight k m') (topBlockCount k T (depthDrop d)) /
                (((topBlockCount k T (depthDrop d) - 1).factorial : ℕ) : ℝ)) *
              crpRaw k m' T (depthDrop d))) :=
      tendsto_finset_prod_filter _ _ _ fun T _ ↦ ((hbf_lim T).div_const _).mul (hsub_lim T)
    have hpref_lim :
        Tendsto (fun ε : ℝ ↦
            (((level0Blocks S d).card - 1).factorial : ℝ) *
              (perturbWeights m ε 0) ^ ((level0Blocks S d).card - 1))
          (𝓝[>] 0)
          (𝓝 ((((level0Blocks S d).card - 1).factorial : ℝ) *
            (m 0) ^ ((level0Blocks S d).card - 1))) :=
      tendsto_const_nhds.mul (hm0_lim.pow _)
    exact hpref_lim.mul hprod_lim

/-- Continuity of `crpProb` along `perturbWeights m ε` as `ε → 0⁺`. -/
theorem tendsto_crpProb_perturbWeights {k n : ℕ} {m : Fin k → ℝ}
    (hm : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m)
    (d : Fin n → Fin n → Fin (k + 1)) :
    Tendsto (fun ε : ℝ ↦ crpProb k (perturbWeights m ε) Finset.univ d)
      (𝓝[>] 0) (𝓝 (crpProb k m Finset.univ d)) := by
  change Tendsto
    (fun ε : ℝ ↦ if IsUltrametricOn (Finset.univ : Finset (Fin n)) d then
      crpRaw k (perturbWeights m ε) Finset.univ d /
        ((((Finset.univ : Finset (Fin n)).card - 1).factorial : ℕ) : ℝ)
    else 0)
    (𝓝[>] 0)
    (𝓝 (if IsUltrametricOn (Finset.univ : Finset (Fin n)) d then
      crpRaw k m Finset.univ d /
        ((((Finset.univ : Finset (Fin n)).card - 1).factorial : ℕ) : ℝ)
    else 0))
  split_ifs
  · exact (tendsto_crpRaw_perturbWeights m hm hm_mono Finset.univ d).div_const _
  · exact tendsto_const_nhds

/-- **CRP probability normalization**: for every `k, n : ℕ` and every monotone weight vector
`m : Fin k → ℝ` taking values in `[0, 1]`, the discrete ultrametric depth probabilities
`crpProb k m Finset.univ d` sum to `1`. -/
theorem crpProb_sum_univ_eq_one {k n : ℕ} {m : Fin k → ℝ}
    (hm : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m) :
    ∑ d : Fin n → Fin n → Fin (k + 1), crpProb k m Finset.univ d = 1 := by
  have hsum_lim :
      Tendsto (fun ε : ℝ ↦
          ∑ d : Fin n → Fin n → Fin (k + 1), crpProb k (perturbWeights m ε) Finset.univ d)
        (𝓝[>] 0)
        (𝓝 (∑ d : Fin n → Fin n → Fin (k + 1), crpProb k m Finset.univ d)) :=
    tendsto_finset_sum_filter Finset.univ _ _ fun d _ ↦
      tendsto_crpProb_perturbWeights hm hm_mono d
  have hconst_ev :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∑ d : Fin n → Fin n → Fin (k + 1), crpProb k (perturbWeights m ε) Finset.univ d = 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact crpProb_sum_univ_eq_one_strict (strictRuelleWeights_perturbWeights hm hm_mono hε.1 hε.2)
  have h1_lim : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  exact tendsto_nhds_unique hsum_lim (h1_lim.congr' (hconst_ev.mono fun _ h ↦ h.symm))

end CRPSumToOne

/-! ### Simultaneous finite-`B` Parisi and CRP approximation -/

section FiniteBranchingApprox

/-- **Simultaneous finite-`B` approximation**: for any `StrictRuelleWeights m`, monotone `q ≥ 0`,
`n : ℕ`, and `ε > 0`, there exists a single positive branching vector `B : Fin k → ℕ` whose Ruelle
cascade simultaneously approximates `parisiDiscreteFunctional β h k m q` and every `n`-replica
ultrametric CRP probability `crpProb k m Finset.univ d` within `ε`. -/
theorem exists_posBranching_ruelle_parisi_and_crp_approx (β h : ℝ) {k : ℕ} {m : Fin k → ℝ}
    {q : Fin (k + 1) → ℝ} (hm : StrictRuelleWeights m) (hq : Monotone q) (hq0 : 0 ≤ q 0)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Fin k → ℕ, PosBranching B ∧
      |(∫ ω : RuelleState k B,
          ((Real.log (ruelleTreeZ m (parisiInc β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (parisiInc β q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (parisiRadInc β q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (parisiRadInc β q) B (fun _ ↦ 1) 0 ω)))
        ∂ruelleMeasure k B) - parisiDiscreteFunctional β h k m q| < ε ∧
      ∀ d : Fin n → Fin n → Fin (k + 1),
        |(∫ ωW : RuelleWeightState k B,
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ n
              ∂ruelleWeightMeasure k B) -
          crpProb k m Finset.univ d| < ε := by
  classical
  let ι := Option (Fin n → Fin n → Fin (k + 1))
  let F : ι → (Fin k → ℕ) → ℝ := fun idx B ↦
    match idx with
    | none =>
      ∫ ω : RuelleState k B,
        ((Real.log (ruelleTreeZ m (parisiInc β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
            Real.log (ruelleTreeZ m (parisiInc β q) B (fun _ ↦ 1) h ω)) -
          (Real.log (ruelleTreeZ m (parisiRadInc β q) B Real.exp 0 ω) -
            Real.log (ruelleTreeZ m (parisiRadInc β q) B (fun _ ↦ 1) 0 ω)))
      ∂ruelleMeasure k B
    | some d =>
      ∫ ωW : RuelleWeightState k B,
        leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ n
          ∂ruelleWeightMeasure k B
  let L : ι → ℝ := fun idx ↦
    match idx with
    | none => parisiDiscreteFunctional β h k m q
    | some d => crpProb k m Finset.univ d
  have hlim : ∀ j : ι, IteratedLim k (F j) (L j) := by
    rintro (rfl | d)
    · exact ruelle_parisi_iteratedLim β h hm hq hq0
    · cases n with
      | zero =>
        have hu : IsUltrametricOn (∅ : Finset (Fin 0)) d :=
          ⟨fun u hu ↦ False.elim (Finset.notMem_empty u hu),
           fun u hu ↦ False.elim (Finset.notMem_empty u hu),
           fun u hu ↦ False.elim (Finset.notMem_empty u hu)⟩
        have hcrp1 : L (some d) = 1 := by
          change (if IsUltrametricOn (Finset.univ : Finset (Fin 0)) d then
            crpRaw k m Finset.univ d /
              ((((Finset.univ : Finset (Fin 0)).card - 1).factorial : ℕ) : ℝ)
          else 0) = 1
          simp [hu, crpRaw_empty]
        rw [hcrp1]
        refine iteratedLim_congr (fun B _ ↦ ?_) (iteratedLim_const k 1)
        dsimp only [F]
        have hleaf1 (ωW : RuelleWeightState k B) :
            leafBlockWeight m B ωW (∅ : Finset (Fin 0)) d = 1 := by
          change (∑ α : ↥(∅ : Finset (Fin 0)) → RuelleLeaf k B,
            if ∀ u v : ↥(∅ : Finset (Fin 0)), meetDepth (α u) (α v) = d u.val v.val then
              ∏ u : ↥(∅ : Finset (Fin 0)), leafWeight m B ωW (α u) else 0) = 1
          have hsub : ∀ α : ↥(∅ : Finset (Fin 0)) → RuelleLeaf k B,
              (if ∀ u v : ↥(∅ : Finset (Fin 0)), meetDepth (α u) (α v) = d u.val v.val then
                ∏ u : ↥(∅ : Finset (Fin 0)), leafWeight m B ωW (α u) else 0) = 1 := fun α ↦ by
            have hcond : ∀ u v : ↥(∅ : Finset (Fin 0)), meetDepth (α u) (α v) = d u.val v.val :=
              fun u ↦ False.elim (Finset.notMem_empty u.val u.property)
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Fintype.prod_empty]
          have huniq : Unique (↥(∅ : Finset (Fin 0)) → RuelleLeaf k B) :=
            ⟨⟨fun u ↦ False.elim (Finset.notMem_empty u.val u.property)⟩,
             fun α ↦ funext fun u ↦ False.elim (Finset.notMem_empty u.val u.property)⟩
          simp_rw [hsub, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
        simp_rw [show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, hleaf1, pow_zero, div_one,
          integral_const, smul_eq_mul, mul_one,
          Measure.real_def, (instIsProbRuelleWeight k B).measure_univ, ENNReal.toReal_one]
      | succ n' =>
        have hS : (Finset.univ : Finset (Fin (n' + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
        by_cases hd : IsUltrametricOn (Finset.univ : Finset (Fin (n' + 1))) d
        · simpa only [F, L, Finset.card_univ, Fintype.card_fin] using
            ruelle_schwinger_gamma_iteratedLim m hm hS hd
        · have hL0 : L (some d) = 0 := crpProb_of_not_ultrametric m hd
          rw [hL0]
          refine iteratedLim_congr (fun B _ ↦ ?_) (iteratedLim_const k 0)
          dsimp only [F]
          have hzero (ωW : RuelleWeightState k B) : leafBlockWeight m B ωW Finset.univ d = 0 :=
            leafBlockWeight_eq_zero_of_not_ultrametric m B ωW hd
          simp [hzero]
  obtain ⟨B, hB, herr⟩ := exists_of_iteratedLim_fin_ge (k := k) 1 le_rfl hlim hε
  exact ⟨B, hB, herr none, fun d ↦ herr (some d)⟩

end FiniteBranchingApprox

end ProbabilityTheory
