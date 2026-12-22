module

public import PaperLib.Probability.IncreasingSubsequence.Basic

import PaperLib.Probability.IncreasingSubsequence.PoissonAsymptotics
import PaperLib.Probability.IncreasingSubsequence.SliceTemplates
import PaperLib.Probability.IncreasingSubsequence.VariationalApproximation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Acceptance
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Inhomogeneous Planar LIS Coupling and Convergence in Probability

Unconditional standard Lean axioms de-Poissonization, inhomogeneous Poisson thinning/majorization
coupling, and two-sided convergence in probability for `finPointLIS` under product measures
`Measure.pi (fun _ : Fin N ↦ unitSquareDensityMeasure ρ)` when `IsCb1PosSquareDensity ρ`:

1. **Poisson Chernoff tails** (`tendsto_poissonMeasure_real_lt`, `tendsto_poissonMeasure_real_gt`):
   exponential upper and lower tail decay via `measure_{le,ge}_le_exp_cgf` and
   `cgf_id_map_cast_poissonMeasure`.
2. **De-Poissonization space and Dirac coupling**: on `(poissonMeasure r).prod (Measure.infinitePi
   fun _ : ℕ ↦ μ_ρ)`, the first `N` coordinates follow `(μ_ρ)^{\otimes N}` while the Poissonized
   Dirac sum follows `((r : ℝ≥0∞) • μ_ρ).finitePoissonLawOf` and dominates/is dominated by
   `finPointLIS` on the events `{p.1 ≤ N}` and `{N ≤ p.1}`.
3. **Variational lower and upper tails**
   (`ProbabilityTheory.tendsto_pi_measureReal_finPointLIS_div_sqrt_le`,
   `ProbabilityTheory.tendsto_pi_measureReal_le_finPointLIS_div_sqrt`): lower bound via
   `exists_admissible_riemann_boxes` + `IsPoissonRandomMeasure.exists_monotone_coupling` +
   `tendstoInProb_measurePointLIS_rect`, and upper bound via `exists_slice_chain_upper_bound` +
   finite template-box union bound + one-box `IsPoissonRandomMeasure.exists_monotone_coupling` +
   `tendstoInProb_measurePointLIS_rect`.
4. **Two-sided convergence in probability**
   (`ProbabilityTheory.tendsto_pi_measureReal_abs_finPointLIS_div_sqrt_sub`).

## Main declarations

- `ProbabilityTheory.tendsto_pi_measureReal_finPointLIS_div_sqrt_le`,
  `ProbabilityTheory.tendsto_pi_measureReal_le_finPointLIS_div_sqrt`,
  `ProbabilityTheory.tendsto_pi_measureReal_abs_finPointLIS_div_sqrt_sub`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Poisson Chernoff Upper and Lower Tail Bounds -/

section PoissonChernoff

private lemma tendsto_poissonMeasure_real_lt {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦
      (poissonMeasure (Real.toNNReal ((1 + δ) * N))).real {k : ℕ | k < N}) atTop (𝓝 0) := by
  let κ : ℝ := Real.log (1 + δ) - δ
  have h1δ_pos : 0 < 1 + δ := by linarith
  have h1δ_ne : 1 + δ ≠ 1 := by linarith
  have hκ_neg : κ < 0 := sub_lt_zero.mpr (by simpa using Real.log_lt_sub_one_of_pos h1δ_pos h1δ_ne)
  have hpow : Tendsto (fun N : ℕ ↦ (Real.exp κ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos κ).le (Real.exp_lt_one_iff.mpr hκ_neg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun N ↦ ?_)
  let r : ℝ≥0 := Real.toNNReal ((1 + δ) * N)
  have hr : (r : ℝ) = (1 + δ) * N := Real.coe_toNNReal _ (mul_nonneg h1δ_pos.le (Nat.cast_nonneg N))
  let t : ℝ := -Real.log (1 + δ)
  have ht : t ≤ 0 := neg_nonpos.mpr (Real.log_nonneg (by linarith))
  have hexp_t : Real.exp t = (1 + δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log h1δ_pos]
  have hmono : (poissonMeasure r).real {k : ℕ | k < N} ≤ (poissonMeasure r).real {k : ℕ | k ≤ N} :=
    measureReal_mono fun k hk ↦ Nat.le_of_lt hk
  have hmap : (poissonMeasure r).real {k : ℕ | k ≤ N} =
      ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)).real {x : ℝ | x ≤ (N : ℝ)} := by
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Iic (N : ℝ) = {k : ℕ | k ≤ N} := by
      ext k; simp
    rw [Measure.real_def, Measure.real_def,
      show {x : ℝ | x ≤ (N : ℝ)} = Iic (N : ℝ) from rfl,
      Measure.map_apply measurable_from_top measurableSet_Iic, hpre]
  have hcgf := measure_le_le_exp_cgf (X := fun x : ℝ ↦ x)
    (μ := (poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (N : ℝ) ht
    (integrable_exp_mul_id_map_cast_poissonMeasure r t)
  rw [cgf_id_map_cast_poissonMeasure] at hcgf
  dsimp only at hcgf
  rw [hr, hexp_t] at hcgf
  have hexp_eq : Real.exp (-t * (N : ℝ) + (1 + δ) * (N : ℝ) * ((1 + δ)⁻¹ - 1)) =
      (Real.exp κ) ^ N := by
    have harg : -t * (N : ℝ) + (1 + δ) * (N : ℝ) * ((1 + δ)⁻¹ - 1) = (N : ℝ) * κ := by
      dsimp [t, κ]
      have hmul : (1 + δ) * ((1 + δ)⁻¹ - 1) = -δ := by
        rw [mul_sub, mul_one, mul_inv_cancel₀ h1δ_pos.ne']; ring
      calc -(-Real.log (1 + δ)) * (N : ℝ) + (1 + δ) * (N : ℝ) * ((1 + δ)⁻¹ - 1)
          = (N : ℝ) * Real.log (1 + δ) + (N : ℝ) * ((1 + δ) * ((1 + δ)⁻¹ - 1)) := by ring
        _ = (N : ℝ) * Real.log (1 + δ) + (N : ℝ) * (-δ) := by rw [hmul]
        _ = (N : ℝ) * (Real.log (1 + δ) - δ) := by ring
    rw [harg, Real.exp_natCast_mul]
  exact hmono.trans (hmap ▸ (hcgf.trans_eq hexp_eq))

private lemma tendsto_poissonMeasure_real_gt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun N : ℕ ↦
      (poissonMeasure (Real.toNNReal ((1 - δ) * N))).real {k : ℕ | N < k}) atTop (𝓝 0) := by
  let κ : ℝ := Real.log (1 - δ) + δ
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_lt : 1 - δ < 1 := by linarith
  have hκ_neg : κ < 0 := by
    have h := Real.log_lt_sub_one_of_pos h1δ_pos h1δ_lt.ne
    linarith [h]
  have hpow : Tendsto (fun N : ℕ ↦ (Real.exp κ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos κ).le (Real.exp_lt_one_iff.mpr hκ_neg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun N ↦ ?_)
  let r : ℝ≥0 := Real.toNNReal ((1 - δ) * N)
  have hr : (r : ℝ) = (1 - δ) * N := Real.coe_toNNReal _ (mul_nonneg h1δ_pos.le (Nat.cast_nonneg N))
  let t : ℝ := -Real.log (1 - δ)
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos h1δ_pos.le h1δ_lt.le)
  have hexp_t : Real.exp t = (1 - δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log h1δ_pos]
  have hmono : (poissonMeasure r).real {k : ℕ | N < k} ≤ (poissonMeasure r).real {k : ℕ | N ≤ k} :=
    measureReal_mono fun k hk ↦ Nat.le_of_lt hk
  have hmap : (poissonMeasure r).real {k : ℕ | N ≤ k} =
      ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)).real {x : ℝ | (N : ℝ) ≤ x} := by
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Ici (N : ℝ) = {k : ℕ | N ≤ k} := by
      ext k; simp
    rw [Measure.real_def, Measure.real_def,
      show {x : ℝ | (N : ℝ) ≤ x} = Ici (N : ℝ) from rfl,
      Measure.map_apply measurable_from_top measurableSet_Ici, hpre]
  have hcgf := measure_ge_le_exp_cgf (X := fun x : ℝ ↦ x)
    (μ := (poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (N : ℝ) ht
    (integrable_exp_mul_id_map_cast_poissonMeasure r t)
  rw [cgf_id_map_cast_poissonMeasure] at hcgf
  dsimp only at hcgf
  rw [hr, hexp_t] at hcgf
  have hexp_eq : Real.exp (-t * (N : ℝ) + (1 - δ) * (N : ℝ) * ((1 - δ)⁻¹ - 1)) =
      (Real.exp κ) ^ N := by
    have harg : -t * (N : ℝ) + (1 - δ) * (N : ℝ) * ((1 - δ)⁻¹ - 1) = (N : ℝ) * κ := by
      dsimp [t, κ]
      have hmul : (1 - δ) * ((1 - δ)⁻¹ - 1) = δ := by
        rw [mul_sub, mul_one, mul_inv_cancel₀ h1δ_pos.ne']; ring
      calc -(-Real.log (1 - δ)) * (N : ℝ) + (1 - δ) * (N : ℝ) * ((1 - δ)⁻¹ - 1)
          = (N : ℝ) * Real.log (1 - δ) + (N : ℝ) * ((1 - δ) * ((1 - δ)⁻¹ - 1)) := by ring
        _ = (N : ℝ) * Real.log (1 - δ) + (N : ℝ) * δ := by rw [hmul]
        _ = (N : ℝ) * (Real.log (1 - δ) + δ) := by ring
    rw [harg, Real.exp_natCast_mul]
  exact hmono.trans (hmap ▸ (hcgf.trans_eq hexp_eq))

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hs := (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simpa using hs

end PoissonChernoff

/-! ### De-Poissonization Space and Finite-Point / Poisson Comparison -/

section DePoissonization

private def unitSquareIco : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1

private lemma unitSquareIco_subset_closedUnitSquare : unitSquareIco ⊆ closedUnitSquare := by
  rw [unitSquareIco, closedUnitSquare_def]
  exact prod_mono Ico_subset_Icc_self Ico_subset_Icc_self

private lemma measurableSet_unitSquareIco : MeasurableSet unitSquareIco :=
  measurableSet_Ico.prod measurableSet_Ico

private lemma unitSquareDensityMeasure_compl_unitSquareIco (ρ : ℝ × ℝ → ℝ) :
    unitSquareDensityMeasure ρ unitSquareIcoᶜ = 0 := by
  have hsub : unitSquareIcoᶜ ⊆ closedUnitSquareᶜ ∪ Prod.fst ⁻¹' {1} ∪ Prod.snd ⁻¹' {1} := by
    intro p hp
    by_cases hsq : p ∈ closedUnitSquare
    · rw [unitSquareIco, mem_compl_iff, mem_prod, mem_Ico, mem_Ico] at hp
      rw [mem_closedUnitSquare] at hsq
      by_cases hx : p.1 = 1
      · exact Or.inl (Or.inr hx)
      · by_cases hy : p.2 = 1
        · exact Or.inr hy
        · exact (hp ⟨⟨hsq.1.1, lt_of_le_of_ne hsq.1.2 hx⟩,
            ⟨hsq.2.1, lt_of_le_of_ne hsq.2.2 hy⟩⟩).elim
    · exact Or.inl (Or.inl hsq)
  have h1 : unitSquareDensityMeasure ρ closedUnitSquareᶜ = 0 :=
    unitSquareDensityMeasure_compl_closedUnitSquare ρ
  have h2 : unitSquareDensityMeasure ρ (Prod.fst ⁻¹' {1}) = 0 := by
    have := nullSingletonClass_fst_unitSquareDensityMeasure ρ
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton 1), measure_singleton]
  have h3 : unitSquareDensityMeasure ρ (Prod.snd ⁻¹' {1}) = 0 := by
    have := nullSingletonClass_snd_unitSquareDensityMeasure ρ
    rw [← Measure.map_apply measurable_snd (measurableSet_singleton 1), measure_singleton]
  exact measure_mono_null hsub (measure_union_null (measure_union_null h1 h2) h3)

private lemma volume_restrict_closedUnitSquare_eq_unitSquareIco :
    (volume : Measure (ℝ × ℝ)).restrict closedUnitSquare =
      (volume : Measure (ℝ × ℝ)).restrict unitSquareIco := by
  have hdiff : closedUnitSquare \ unitSquareIco ⊆ Prod.fst ⁻¹' {1} ∪ Prod.snd ⁻¹' {1} := by
    intro p hp
    rw [Set.mem_sdiff, mem_closedUnitSquare, unitSquareIco, mem_prod, mem_Ico, mem_Ico] at hp
    by_cases hx : p.1 = 1
    · exact Or.inl hx
    · by_cases hy : p.2 = 1
      · exact Or.inr hy
      · exact (hp.2 ⟨⟨hp.1.1.1, lt_of_le_of_ne hp.1.1.2 hx⟩,
          ⟨hp.1.2.1, lt_of_le_of_ne hp.1.2.2 hy⟩⟩).elim
  have hfst : (volume : Measure (ℝ × ℝ)) (Prod.fst ⁻¹' {1}) = 0 := by
    rw [show (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {1} = {1} ×ˢ univ by ext; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hsnd : (volume : Measure (ℝ × ℝ)) (Prod.snd ⁻¹' {1}) = 0 := by
    rw [show (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' {1} = univ ×ˢ {1} by ext; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hnull : (volume : Measure (ℝ × ℝ)) (closedUnitSquare \ unitSquareIco) = 0 :=
    measure_mono_null hdiff (measure_union_null hfst hsnd)
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  apply le_antisymm
  · calc (volume : Measure (ℝ × ℝ)) (A ∩ closedUnitSquare)
        ≤ volume ((A ∩ unitSquareIco) ∪ (closedUnitSquare \ unitSquareIco)) :=
          measure_mono fun p hp ↦ by
            by_cases h : p ∈ unitSquareIco
            · exact Or.inl ⟨hp.1, h⟩
            · exact Or.inr ⟨hp.2, h⟩
      _ ≤ volume (A ∩ unitSquareIco) + volume (closedUnitSquare \ unitSquareIco) :=
          measure_union_le _ _
      _ = volume (A ∩ unitSquareIco) := by rw [hnull, add_zero]
  · exact measure_mono (inter_subset_inter_right A unitSquareIco_subset_closedUnitSquare)

private noncomputable def densityOnIco (ρ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  unitSquareIco.indicator (closedUnitSquare.indicator ρ)

private lemma measurable_densityOnIco {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ) :
    Measurable (densityOnIco ρ) := by
  classical
  have hpc : Measurable (closedUnitSquare.piecewise ρ (fun _ ↦ 0)) :=
    hρ.continuousOn.measurable_piecewise continuous_zero.continuousOn
      measurableSet_closedUnitSquare
  have hind_eq : closedUnitSquare.indicator ρ = closedUnitSquare.piecewise ρ (fun _ ↦ 0) := by
    ext p
    by_cases hp : p ∈ closedUnitSquare <;> simp [Set.piecewise, Set.indicator, hp]
  have hind : Measurable (closedUnitSquare.indicator ρ) := hind_eq ▸ hpc
  exact hind.indicator measurableSet_unitSquareIco

private lemma densityOnIco_eq_of_mem {ρ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ unitSquareIco) :
    densityOnIco ρ p = ρ p := by
  rw [densityOnIco, Set.indicator_of_mem hp,
    Set.indicator_of_mem (unitSquareIco_subset_closedUnitSquare hp)]

private lemma withDensity_smul_densityOnIco_eq (ρ : ℝ × ℝ → ℝ) (r : ℝ≥0) :
    ((volume : Measure (ℝ × ℝ)).restrict unitSquareIco).withDensity
        (fun p ↦ (r : ℝ≥0∞) * ENNReal.ofReal (densityOnIco ρ p)) =
      (r : ℝ≥0∞) • unitSquareDensityMeasure ρ := by
  rw [show (fun p ↦ (r : ℝ≥0∞) * ENNReal.ofReal (densityOnIco ρ p)) =
      (r : ℝ≥0∞) • (fun p ↦ ENNReal.ofReal (densityOnIco ρ p)) from rfl,
    withDensity_smul' (r : ℝ≥0∞) _ ENNReal.coe_ne_top]
  congr 1
  rw [unitSquareDensityMeasure_def, volume_restrict_closedUnitSquare_eq_unitSquareIco]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSquareIco] with p hp
  rw [densityOnIco_eq_of_mem hp]

private lemma infinitePi_map_evalFin (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (N : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun (x : ℕ → ℝ × ℝ) (i : Fin N) ↦ x i.val) =
      Measure.pi fun _ : Fin N ↦ μ := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have heval : Measurable (fun (x : ℕ → ℝ × ℝ) (i : Fin N) ↦ x i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  rw [Measure.map_apply heval (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set (ℝ × ℝ) := fun k ↦ if hk : k < N then s ⟨k, hk⟩ else univ
  have hpre : (fun (x : ℕ → ℝ × ℝ) (i : Fin N) ↦ x i.val) ⁻¹' (univ.pi s) =
      Set.pi (Finset.range N) t := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, Finset.mem_coe,
      Finset.mem_range, t]
    exact ⟨fun h k hk ↦ by simpa [hk] using h ⟨k, hk⟩,
      fun h i ↦ by simpa [i.isLt] using h i.val i.isLt⟩
  have hinf := Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ) (s := Finset.range N) (t := t)
    fun k hk ↦ by
      simp only [Finset.mem_range] at hk
      simpa [t, hk] using hs ⟨k, hk⟩
  rw [hpre, hinf, ← Fin.prod_univ_eq_prod_range (fun k ↦ μ (t k)) N]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [t, i.isLt]

private lemma hasLaw_evalFin_prod_infinitePi (r : ℝ≥0) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (N : ℕ) :
    HasLaw (fun (p : ℕ × (ℕ → ℝ × ℝ)) (i : Fin N) ↦ p.2 i.val)
      (Measure.pi fun _ : Fin N ↦ μ)
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
  have heval : Measurable (fun (x : ℕ → ℝ × ℝ) (i : Fin N) ↦ x i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hmp := (MeasurePreserving.mk heval (infinitePi_map_evalFin μ N)).comp
    (measurePreserving_snd (μ := poissonMeasure r) (ν := Measure.infinitePi fun _ : ℕ ↦ μ))
  exact hmp.hasLaw

private lemma finitePoissonLawOf_smul_eq (r : ℝ≥0) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] :
    ((r : ℝ≥0∞) • μ).finitePoissonLawOf = finitePoissonLaw r μ := by
  by_cases hr : r = 0
  · subst hr
    simp [Measure.finitePoissonLawOf_zero, finitePoissonLaw_zero]
  · rw [Measure.finitePoissonLawOf_def]
    have huniv : ((r : ℝ≥0∞) • μ) univ = r := by
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    have hsmul : (((r : ℝ≥0∞) • μ) univ)⁻¹ • ((r : ℝ≥0∞) • μ) = μ := by
      rw [huniv, smul_smul, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hr) ENNReal.coe_ne_top,
        one_smul]
    rw [hsmul, huniv, ENNReal.toNNReal_coe]

private lemma measurable_diracSum :
    Measurable (fun p : ℕ × (ℕ → ℝ × ℝ) ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  rw [show (fun x : ℕ → ℝ × ℝ ↦ (∑ i ∈ Finset.range n, Measure.dirac (x i)) A) =
      fun x ↦ ∑ i ∈ Finset.range n, Measure.dirac (x i) A from by ext x; simp]
  exact Finset.measurable_sum (Finset.range n) fun i _ ↦
    (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (measurable_pi_apply i))

private lemma hasLaw_diracSum_prod_infinitePi (r : ℝ≥0) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] :
    HasLaw (fun p : ℕ × (ℕ → ℝ × ℝ) ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i))
      (((r : ℝ≥0∞) • μ).finitePoissonLawOf)
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
  refine ⟨measurable_diracSum.aemeasurable, ?_⟩
  rw [← finitePoissonLaw_eq_map_prod_infinitePi r μ, finitePoissonLawOf_smul_eq r μ]

private lemma ae_all_mem_unitSquareIco {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ)
    (r : ℝ≥0) :
    ∀ᵐ p ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ unitSquareDensityMeasure ρ)),
      ∀ k : ℕ, p.2 k ∈ unitSquareIco := by
  have := hρ.isProbabilityMeasure_unitSquareDensityMeasure
  have hae_one : ∀ᵐ q ∂(unitSquareDensityMeasure ρ), q ∈ unitSquareIco := by
    rw [eventually_iff, mem_ae_iff]
    exact unitSquareDensityMeasure_compl_unitSquareIco ρ
  rw [ae_all_iff]
  intro k
  have hmp := (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ unitSquareDensityMeasure ρ) k).comp
    (measurePreserving_snd (μ := poissonMeasure r)
      (ν := Measure.infinitePi fun _ : ℕ ↦ unitSquareDensityMeasure ρ))
  exact hmp.quasiMeasurePreserving.ae hae_one

private lemma measurePointLIS_diracSum_le_finPointLIS {n N : ℕ} (hnN : n ≤ N)
    {x : ℕ → ℝ × ℝ} :
    measurePointLIS (∑ i ∈ Finset.range n, Measure.dirac (x i)) 0 1 0 1 ≤
      finPointLIS (fun i : Fin N ↦ x i.val) := by
  classical
  rw [measurePointLIS_sum_dirac_eq, finPointLIS_eq_finsetPointLIS]
  refine finsetPointLIS_mono ?_
  intro p hp
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hp).1 with ⟨k, hk, rfl⟩
  have hkN : k < N := (Finset.mem_range.mp hk).trans_le hnN
  exact Finset.mem_image.mpr ⟨⟨k, hkN⟩, Finset.mem_univ _, rfl⟩

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A B : Set Ω} (h : A ≤ᵐ[P] B) :
    P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top P B) (measure_mono_ae h)

private lemma measureReal_diracSum_eq_of_isPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {r : ℝ≥0} {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] (hN : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • μ))
    {s : Set (Measure (ℝ × ℝ))} (hs : MeasurableSet s) :
    ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)).real
        ((fun p : ℕ × (ℕ → ℝ × ℝ) ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)) ⁻¹' s) =
      P.real (N ⁻¹' s) := by
  have hLaw₁ := hasLaw_diracSum_prod_infinitePi r μ
  have huniv : ((r : ℝ≥0∞) • μ) univ < ∞ := by
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.coe_lt_top
  have hLaw₂ : HasLaw N (((r : ℝ≥0∞) • μ).finitePoissonLawOf) P := by
    simpa only [Measure.restrict_univ] using
      hasLaw_restrict_finitePoissonLawOf hN MeasurableSet.univ huniv
  rw [Measure.real_def, Measure.real_def,
    ← Measure.map_apply measurable_diracSum hs, hLaw₁.map_eq,
    ← hLaw₂.map_eq, Measure.map_apply hN.measurable hs]

end DePoissonization

/-! ### Variational Lower Tail Bound -/

section LowerTail

private lemma sum_measurePointLIS_le_of_sum_dirac {ι : Type*} (s : Finset ι) (pt : ι → ℝ × ℝ)
    {m : ℕ} {x y : ℕ → ℝ} (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hxy : ∀ i < m, x i ≤ x (i + 1) ∧ y i ≤ y (i + 1)) :
    ∀ i ≤ m,
      ∑ k ∈ Finset.range i,
          measurePointLIS (∑ r ∈ s, Measure.dirac (pt r)) (x k) (x (k + 1)) (y k) (y (k + 1)) ≤
        measurePointLIS (∑ r ∈ s, Measure.dirac (pt r)) 0 (x i) 0 (y i)
  | 0, _ => by simp
  | i + 1, hi => by
      have ih := sum_measurePointLIS_le_of_sum_dirac s pt hx0 hy0 hxy i (Nat.le_of_succ_le hi)
      have hmono_x : ∀ a b, a ≤ b → b ≤ m → x a ≤ x b := by
        intro a b hab hbm
        induction hab with
        | refl => exact le_rfl
        | @step c hac ihc =>
            exact (ihc (Nat.le_of_succ_le hbm)).trans (hxy c (Nat.lt_of_succ_le hbm)).1
      have hmono_y : ∀ a b, a ≤ b → b ≤ m → y a ≤ y b := by
        intro a b hab hbm
        induction hab with
        | refl => exact le_rfl
        | @step c hac ihc =>
            exact (ihc (Nat.le_of_succ_le hbm)).trans (hxy c (Nat.lt_of_succ_le hbm)).2
      have hx_le : x i ≤ x (i + 1) := (hxy i hi).1
      have hy_le : y i ≤ y (i + 1) := (hxy i hi).2
      have h0x : 0 ≤ x i := hx0 ▸ hmono_x 0 i (Nat.zero_le i) (Nat.le_of_succ_le hi)
      have h0y : 0 ≤ y i := hy0 ▸ hmono_y 0 i (Nat.zero_le i) (Nat.le_of_succ_le hi)
      have hadd := measurePointLIS_add_le_of_sum_dirac s pt
        (a := 0) (b := x (i + 1)) (c := 0) (d := y (i + 1))
        (prod_mono (Ico_subset_Ico_right hx_le) (Ico_subset_Ico_right hy_le))
        (prod_mono (Ico_subset_Ico_left h0x) (Ico_subset_Ico_left h0y)) le_rfl le_rfl
      rw [Finset.sum_range_succ]
      exact (Nat.add_le_add_right ih _).trans hadd

/-- Lower tail convergence in probability for `finPointLIS` under product measures
`(unitSquareDensityMeasure ρ)^{\otimes N}`: for every $\varepsilon > 0$,
$\mathbb{P}(N^{-1/2}\mathrm{LIS}_{\mathrm{pt}}(X) \le K_\rho - \varepsilon) \to 0$. -/
theorem tendsto_pi_measureReal_finPointLIS_div_sqrt_le
    {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure ρ).real
      {X : Fin N → ℝ × ℝ |
        (finPointLIS X : ℝ) / Real.sqrt (N : ℝ) ≤ variationalSquareLISConst ρ - ε})
      atTop (𝓝 0) := by
  have := hρ.isProbabilityMeasure_unitSquareDensityMeasure
  by_cases hKε : variationalSquareLISConst ρ ≤ ε
  · refine tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    have hemp : {X : Fin N → ℝ × ℝ |
        (finPointLIS X : ℝ) / Real.sqrt (N : ℝ) ≤ variationalSquareLISConst ρ - ε} = ∅ := by
      ext X
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have h1 : 1 ≤ finPointLIS X := by
        simpa using card_le_finPointLIS (X := X) (s := {⟨0, hN⟩}) (by simp)
      have hpos : 0 < (finPointLIS X : ℝ) / Real.sqrt (N : ℝ) :=
        div_pos (by exact_mod_cast h1) hsqrt
      linarith
    rw [hemp, measureReal_empty]
  have hεK : ε < variationalSquareLISConst ρ := lt_of_not_ge hKε
  obtain ⟨m, x, y, c, hm1, hx0, hxm, hy0, hym, hxy, hc0, hc_le, hsum_gt⟩ :=
    exists_admissible_riemann_boxes hρ (show 0 < ε / 4 by linarith)
  have hmono_x : ∀ a b, a ≤ b → b ≤ m → x a ≤ x b := by
    intro a b hab hbm
    induction hab with
    | refl => exact le_rfl
    | @step k hak ihk => exact (ihk (Nat.le_of_succ_le hbm)).trans (hxy k (Nat.lt_of_succ_le hbm)).1
  have hmono_y : ∀ a b, a ≤ b → b ≤ m → y a ≤ y b := by
    intro a b hab hbm
    induction hab with
    | refl => exact le_rfl
    | @step k hak ihk => exact (ihk (Nat.le_of_succ_le hbm)).trans (hxy k (Nat.lt_of_succ_le hbm)).2
  let B : Fin m → Set (ℝ × ℝ) :=
      fun k ↦ Ico (x k.val) (x (k.val + 1)) ×ˢ Ico (y k.val) (y (k.val + 1))
  have hB_meas : ∀ k : Fin m, MeasurableSet (B k) := fun _ ↦
    measurableSet_Ico.prod measurableSet_Ico
  have hB_sub : ∀ k : Fin m, B k ⊆ unitSquareIco := fun k ↦
    prod_mono (Ico_subset_Ico (hx0 ▸ hmono_x 0 k.val (Nat.zero_le _) k.isLt.le)
        (hxm ▸ hmono_x (k.val + 1) m k.isLt le_rfl))
      (Ico_subset_Ico (hy0 ▸ hmono_y 0 k.val (Nat.zero_le _) k.isLt.le)
        (hym ▸ hmono_y (k.val + 1) m k.isLt le_rfl))
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun k₁ k₂ hne ↦ by
    change Disjoint (B k₁) (B k₂)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine Set.disjoint_prod.mpr (Or.inl (Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_))
      have hle : x (k₁.val + 1) ≤ x k₂.val := hmono_x (k₁.val + 1) k₂.val hlt k₂.isLt.le
      exact (hz1.2.trans_le hle).not_ge hz2.1
    · refine Set.disjoint_prod.mpr (Or.inl (Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_))
      have hle : x (k₂.val + 1) ≤ x k₁.val := hmono_x (k₂.val + 1) k₁.val hlt k₁.isLt.le
      exact (hz2.2.trans_le hle).not_ge hz1.1
  let w : Fin m → ℝ :=
      fun k ↦ 2 * Real.sqrt (c k * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val))
  let J : Finset (Fin m) := by
    classical
    exact Finset.univ.filter fun k ↦ x k.val < x (k.val + 1) ∧ y k.val < y (k.val + 1) ∧ 0 < c k
  have hJ_sum : ∑ k ∈ J, w k = ∑ k : Fin m, w k := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hk
    dsimp [w]
    rcases hk with hxle | hyle | hcle
    · have hdx0 : x (k.val + 1) - x k.val = 0 := le_antisymm (sub_nonpos.mpr hxle)
        (sub_nonneg.mpr (hxy k.val k.isLt).1)
      simp [hdx0]
    · have hdy0 : y (k.val + 1) - y k.val = 0 := le_antisymm (sub_nonpos.mpr hyle)
        (sub_nonneg.mpr (hxy k.val k.isLt).2)
      simp [hdy0]
    · have hc_zero : c k = 0 := le_antisymm hcle (hc0 k)
      simp [hc_zero]
  have hK4_pos : 0 < variationalSquareLISConst ρ - ε / 4 := by linarith
  have hK2_pos : 0 < variationalSquareLISConst ρ - ε / 2 := by linarith
  have hJ_ne : J.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hJ_sum
    linarith
  have hJ_pos : (0 : ℝ) < J.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ_ne)
  let θ : ℝ := (variationalSquareLISConst ρ - ε / 2) / (variationalSquareLISConst ρ - ε / 4)
  have hθ0 : 0 < θ := div_pos hK2_pos hK4_pos
  have hθ1 : θ < 1 := (div_lt_one hK4_pos).mpr (by linarith)
  let δ : ℝ := 1 - θ ^ 2
  have hδ0 : 0 < δ := sub_pos.mpr ((sq_lt_one_iff₀ hθ0.le).mpr hθ1)
  have hδ1 : δ < 1 := by linarith [sq_pos_of_pos hθ0]
  have hsqrt_1δ : Real.sqrt (1 - δ) = θ := by
    have : 1 - δ = θ ^ 2 := by dsimp [δ]; ring
    rw [this, Real.sqrt_sq hθ0.le]
  let f_lo : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ∑ k ∈ J, (B k).indicator (fun _ ↦ ENNReal.ofReal (c k)) p
  let g_hi : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (densityOnIco ρ p)
  have hf_meas : Measurable f_lo :=
    Finset.measurable_sum J fun k _ ↦ measurable_const.indicator (hB_meas k)
  have hg_meas : Measurable g_hi := (measurable_densityOnIco hρ).ennreal_ofReal
  have hfg : f_lo ≤ g_hi := fun p ↦ by
    dsimp [f_lo, g_hi]
    by_cases hex : ∃ k ∈ J, p ∈ B k
    · obtain ⟨k, hkJ, hpk⟩ := hex
      have hsingle : ∑ j ∈ J, (B j).indicator (fun _ ↦ ENNReal.ofReal (c j)) p =
          ENNReal.ofReal (c k) := by
        rw [Finset.sum_eq_single k (fun j _ hjne ↦ ?_) (fun hk ↦ (hk hkJ).elim)]
        · simp [hpk]
        · rw [Set.indicator_of_notMem]
          intro hpj
          exact Set.disjoint_left.mp (hB_disj hjne.symm) hpk hpj
      rw [hsingle, densityOnIco_eq_of_mem (hB_sub k hpk)]
      exact ENNReal.ofReal_le_ofReal (hc_le k p hpk)
    · push Not at hex
      rw [Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _]
      exact zero_le
  let Λ₀ : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict unitSquareIco
  have : IsFiniteMeasure Λ₀ := ⟨by
    rw [Measure.restrict_apply_univ, unitSquareIco, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ico]
    norm_num⟩
  let Λprod : Measure ((ℝ × ℝ) × ℝ≥0) := Λ₀.prod nnvolume
  have hM : IsPoissonRandomMeasure Λprod.poissonLaw id Λprod :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
      Λprod.laplaceFunctional_poissonLaw hf
  let rMinus : ℕ → ℝ≥0 := fun N ↦ Real.toNNReal ((1 - δ) * N)
  have hrMinus_eq : ∀ N : ℕ, (rMinus N : ℝ) = (1 - δ) * N := fun N ↦
    Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr hδ1.le) (Nat.cast_nonneg N))
  have hcouple : ∀ N : ℕ, ∃ N₁ N₂ : Measure ((ℝ × ℝ) × ℝ≥0) → Measure (ℝ × ℝ),
      IsPoissonRandomMeasure Λprod.poissonLaw N₁
        (Λ₀.withDensity (fun p ↦ (rMinus N : ℝ≥0∞) * f_lo p)) ∧
      IsPoissonRandomMeasure Λprod.poissonLaw N₂
        (Λ₀.withDensity (fun p ↦ (rMinus N : ℝ≥0∞) * g_hi p)) ∧
      ∀ ω, N₁ ω ≤ N₂ ω := fun N ↦
    hM.exists_monotone_coupling (measurable_const.mul hf_meas) (measurable_const.mul hg_meas)
      fun p ↦ mul_le_mul_of_nonneg_left (hfg p) zero_le
  classical
  choose N₁ N₂ hN₁ hN₂ hN_le using hcouple
  have hN₂_inst : ∀ N : ℕ, IsPoissonRandomMeasure Λprod.poissonLaw (N₂ N)
      ((rMinus N : ℝ≥0∞) • unitSquareDensityMeasure ρ) := fun N ↦ by
    have h := hN₂ N
    dsimp only [Λ₀, g_hi] at h
    rwa [withDensity_smul_densityOnIco_eq ρ (rMinus N)] at h
  have hN₁_box : ∀ (N : ℕ) {k : Fin m}, k ∈ J →
      (Λ₀.withDensity (fun p ↦ (rMinus N : ℝ≥0∞) * f_lo p)).restrict (B k) =
        ENNReal.ofReal ((rMinus N : ℝ) * c k) • (volume : Measure (ℝ × ℝ)).restrict (B k) := by
    intro N k hkJ
    rw [restrict_withDensity (hB_meas k), Measure.restrict_restrict_of_subset (hB_sub k),
      ← withDensity_const]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem (hB_meas k)] with p hp
    have hsingle : f_lo p = ENNReal.ofReal (c k) := by
      dsimp [f_lo]
      rw [Finset.sum_eq_single k (fun j _ hjne ↦ ?_) (fun hk ↦ (hk hkJ).elim)]
      · simp [hp]
      · rw [Set.indicator_of_notMem]
        intro hpj
        exact Set.disjoint_left.mp (hB_disj hjne.symm) hp hpj
    rw [hsingle, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (rMinus N).coe_nonneg]
  have hk_tend : ∀ k ∈ J, Tendsto (fun N : ℕ ↦ Λprod.poissonLaw.real
      {ω | (measurePointLIS (N₁ N ω) (x k.val) (x (k.val + 1)) (y k.val) (y (k.val + 1)) : ℝ) ≤
        Real.sqrt (N : ℝ) * (θ * w k - ε / (2 * (J.card : ℝ)))}) atTop (𝓝 0) := by
    intro k hkJ
    have hk_cond := Finset.mem_filter.mp hkJ
    have hdx_pos : 0 < x (k.val + 1) - x k.val := sub_pos.mpr hk_cond.2.1
    have hdy_pos : 0 < y (k.val + 1) - y k.val := sub_pos.mpr hk_cond.2.2.1
    have hck_pos : 0 < c k := hk_cond.2.2.2
    let rk : ℕ → ℝ := fun N ↦ (rMinus N : ℝ) * c k
    have hrk_eq : ∀ N : ℕ, rk N = ((1 - δ) * c k) * (N : ℝ) := fun N ↦ by
      dsimp [rk]; rw [hrMinus_eq]; ring
    have hrk_top : Tendsto rk atTop atTop := by
      rw [show rk = fun N : ℕ ↦ ((1 - δ) * c k) * (N : ℝ) from funext hrk_eq]
      exact tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos (sub_pos.mpr hδ1) hck_pos)
    let ηk : ℝ := (ε / (2 * (J.card : ℝ))) /
      Real.sqrt ((1 - δ) * c k * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val))
    have hden_pos : 0 < Real.sqrt ((1 - δ) * c k * (x (k.val + 1) - x k.val) * (y (k.val +
        1) - y k.val)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hηk_pos : 0 < ηk := div_pos (by positivity) hden_pos
    have htend_rect := tendstoInProb_measurePointLIS_rect
      (fun _ : ℕ ↦ Measure ((ℝ × ℝ) × ℝ≥0)) (fun _ ↦ Λprod.poissonLaw) N₁
      (fun N ↦ Λ₀.withDensity (fun p ↦ (rMinus N : ℝ≥0∞) * f_lo p))
      hN₁ hk_cond.2.1 hk_cond.2.2.1 rk
      (Eventually.of_forall fun N ↦ mul_nonneg (rMinus N).coe_nonneg hck_pos.le)
      hrk_top (Eventually.of_forall fun N ↦ hN₁_box N hkJ) hηk_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rect
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq] at hω ⊢
    have hdenN : Real.sqrt (rk N * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val)) =
        Real.sqrt (N : ℝ) * (θ * Real.sqrt
          (c k * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val))) := by
      rw [hrk_eq, ← hsqrt_1δ, show (1 - δ) * c k * (N : ℝ) * (x (k.val + 1) - x k.val) *
          (y (k.val + 1) - y k.val) = (N : ℝ) * ((1 - δ) * (c k * (x (k.val + 1) - x k.val) *
          (y (k.val + 1) - y k.val))) by ring,
        Real.sqrt_mul hN_pos.le, Real.sqrt_mul (sub_nonneg.mpr hδ1.le)]
    have hdenN' : Real.sqrt (rk N * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val)) =
        Real.sqrt (N : ℝ) * Real.sqrt
          ((1 - δ) * c k * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val)) := by
      rw [hrk_eq, show (1 - δ) * c k * (N : ℝ) * (x (k.val + 1) - x k.val) *
          (y (k.val + 1) - y k.val) = (N : ℝ) * ((1 - δ) * c k * (x (k.val + 1) - x k.val) *
          (y (k.val + 1) - y k.val)) by ring, Real.sqrt_mul hN_pos.le]
    have hdenN_pos : 0 < Real.sqrt (rk N * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val)) :=
      hdenN' ▸ mul_pos (Real.sqrt_pos.mpr hN_pos) hden_pos
    have h2θw : 2 * Real.sqrt (rk N * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val)) =
        Real.sqrt (N : ℝ) * (θ * w k) := by
      rw [hdenN]; dsimp [w]; ring
    have hdiv_le : (measurePointLIS (N₁ N ω) (x k.val) (x (k.val + 1)) (y k.val) (y (k.val +
        1)) : ℝ) /
        Real.sqrt (rk N * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val)) ≤ 2 - ηk := by
      rw [div_le_iff₀ hdenN_pos, sub_mul, h2θw, hdenN']
      have heq_η : ηk * (Real.sqrt (N : ℝ) *
          Real.sqrt ((1 - δ) * c k * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val))) =
          Real.sqrt (N : ℝ) * (ε / (2 * (J.card : ℝ))) := by
        dsimp [ηk]; field_simp [hden_pos.ne']
      rw [heq_η, ← mul_sub]
      exact hω
    exact (neg_le_abs _).trans' (by linarith)
  have hsum_tend : Tendsto (fun N : ℕ ↦
      (poissonMeasure (rMinus N)).real {k : ℕ | N < k} +
      ∑ k ∈ J, Λprod.poissonLaw.real
        {ω | (measurePointLIS (N₁ N ω) (x k.val) (x (k.val + 1)) (y k.val) (y (k.val + 1)) : ℝ) ≤
          Real.sqrt (N : ℝ) * (θ * w k - ε / (2 * (J.card : ℝ)))}) atTop (𝓝 0) := by
    have hs := (tendsto_poissonMeasure_real_gt hδ0 hδ1).add (tendsto_finset_sum_zero J _ hk_tend)
    simpa using hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hset_fin : {X : Fin N → ℝ × ℝ |
      (finPointLIS X : ℝ) / Real.sqrt (N : ℝ) ≤ variationalSquareLISConst ρ - ε} =
      {X : Fin N → ℝ × ℝ | (finPointLIS X : ℝ) ≤
        Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ - ε)} := by
    ext X; simp only [mem_ofPred_eq, div_le_iff₀ hsqrt_pos, mul_comm]
  have hmeas_fin : MeasurableSet {X : Fin N → ℝ × ℝ | (finPointLIS X : ℝ) ≤
      Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ - ε)} :=
    measurableSet_Iic.preimage measurable_real_finPointLIS
  let Pprod := (poissonMeasure (rMinus N)).prod (Measure.infinitePi fun _ : ℕ ↦
    unitSquareDensityMeasure ρ)
  have hLaw_fin := hasLaw_evalFin_prod_infinitePi (rMinus N) (unitSquareDensityMeasure ρ) N
  have hpi_eq : (Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure ρ).real
      {X : Fin N → ℝ × ℝ | (finPointLIS X : ℝ) ≤
        Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ - ε)} =
      Pprod.real {p : ℕ × (ℕ → ℝ × ℝ) | (finPointLIS (fun i : Fin N ↦ p.2 i.val) : ℝ) ≤
        Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ - ε)} := by
    rw [Measure.real_def, Measure.real_def, ← hLaw_fin.map_eq,
      Measure.map_apply_of_aemeasurable hLaw_fin.aemeasurable hmeas_fin]
    rfl
  let A_gt : Set (ℕ × (ℕ → ℝ × ℝ)) := {p | N < p.1}
  let A_po : Set (ℕ × (ℕ → ℝ × ℝ)) := {p |
    (measurePointLIS (∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)) 0 1 0 1 : ℝ) ≤
      Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ - ε)}
  have hsplit : Pprod.real {p : ℕ × (ℕ → ℝ × ℝ) |
      (finPointLIS (fun i : Fin N ↦ p.2 i.val) : ℝ) ≤
        Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ - ε)} ≤
      Pprod.real A_gt + Pprod.real A_po := by
    refine (measureReal_mono_ae (Eventually.of_forall fun p hp ↦ ?_)).trans
      (measureReal_union_le A_gt A_po)
    by_cases hgt : N < p.1
    · exact Or.inl hgt
    · refine Or.inr ?_
      have hle_pt : (measurePointLIS (∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)) 0 1 0 1 : ℝ) ≤
          (finPointLIS (fun i : Fin N ↦ p.2 i.val) : ℝ) :=
        Nat.cast_le.mpr (measurePointLIS_diracSum_le_finPointLIS (not_lt.mp hgt))
      exact hle_pt.trans hp
  have hgt_eq : Pprod.real A_gt = (poissonMeasure (rMinus N)).real {k : ℕ | N < k} := by
    have hmp := measurePreserving_fst (μ := poissonMeasure (rMinus N))
      (ν := Measure.infinitePi fun _ : ℕ ↦ unitSquareDensityMeasure ρ)
    change Pprod.real (Prod.fst ⁻¹' {k : ℕ | N < k}) = _
    exact hmp.measureReal_preimage (MeasurableSet.of_discrete.nullMeasurableSet)
  let S_po : Set (Measure (ℝ × ℝ)) := {μ | (measurePointLIS μ 0 1 0 1 : ℝ) ≤
    Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ - ε)}
  have hS_po : MeasurableSet S_po := measurableSet_Iic.preimage (measurable_measurePointLIS 0 1 0 1)
  have hpo_eq : Pprod.real A_po = Λprod.poissonLaw.real (N₂ N ⁻¹' S_po) :=
    measureReal_diracSum_eq_of_isPoisson (hN₂_inst N) hS_po
  have hΛ₂_lt : ((rMinus N : ℝ≥0∞) • unitSquareDensityMeasure ρ) unitSquareIco < ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  have hΛ₁_univ : (Λ₀.withDensity (fun p ↦ (rMinus N : ℝ≥0∞) * f_lo p)) univ < ∞ := by
    have hle : Λ₀.withDensity (fun p ↦ (rMinus N : ℝ≥0∞) * f_lo p) ≤
        (rMinus N : ℝ≥0∞) • unitSquareDensityMeasure ρ := by
      rw [← withDensity_smul_densityOnIco_eq ρ (rMinus N)]
      exact withDensity_mono (ae_of_all _ fun p ↦
        mul_le_mul_of_nonneg_left (a := (rMinus N : ℝ≥0∞)) (hfg p) zero_le)
    have huniv : ((rMinus N : ℝ≥0∞) • unitSquareDensityMeasure ρ) univ < ∞ := by
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.coe_lt_top
    exact (hle univ).trans_lt huniv
  have hae_sup : ∀ᵐ ω ∂Λprod.poissonLaw,
      ∑ k ∈ J, measurePointLIS (N₁ N ω) (x k.val) (x (k.val + 1)) (y k.val) (y (k.val + 1)) ≤
        measurePointLIS (N₁ N ω) 0 1 0 1 := by
    let Q : Measure (ℝ × ℝ) → Prop := fun μ ↦
      ∑ k ∈ J, measurePointLIS μ (x k.val) (x (k.val + 1)) (y k.val) (y (k.val + 1)) ≤
        measurePointLIS μ 0 1 0 1
    have hQ_meas : MeasurableSet {μ : Measure (ℝ × ℝ) | Q μ} := by
      let φ : Measure (ℝ × ℝ) → ℝ := fun μ ↦
        (∑ k ∈ J, (measurePointLIS μ (x k.val) (x (k.val + 1)) (y k.val) (y (k.val + 1)) : ℝ)) -
          (measurePointLIS μ 0 1 0 1 : ℝ)
      have hφ : Measurable φ :=
        (Finset.measurable_sum J fun k _ ↦
          measurable_measurePointLIS (x k.val) (x (k.val + 1)) (y k.val) (y (k.val + 1))).sub
          (measurable_measurePointLIS 0 1 0 1)
      have heq : {μ : Measure (ℝ × ℝ) | Q μ} = φ ⁻¹' Iic 0 := by
        ext μ; simp only [Q, φ, mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]; norm_cast
      rw [heq]; exact measurableSet_Iic.preimage hφ
    have hraw := ae_of_forall_sum_dirac_restrict (hN₁ N) MeasurableSet.univ hΛ₁_univ hQ_meas
      fun n pt ↦ by
        have hsum := sum_measurePointLIS_le_of_sum_dirac Finset.univ pt hx0 hy0 hxy m le_rfl
        rw [hxm, hym] at hsum
        calc ∑ k ∈ J, measurePointLIS (∑ i : Fin n, Measure.dirac (pt i))
                (x k.val) (x (k.val + 1)) (y k.val) (y (k.val + 1))
            ≤ ∑ k : Fin m, measurePointLIS (∑ i : Fin n, Measure.dirac (pt i))
                (x k.val) (x (k.val + 1)) (y k.val) (y (k.val + 1)) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = ∑ k ∈ Finset.range m, measurePointLIS (∑ i : Fin n, Measure.dirac (pt i))
                (x k) (x (k + 1)) (y k) (y (k + 1)) :=
              Fin.sum_univ_eq_sum_range (fun k ↦ measurePointLIS
                (∑ i : Fin n, Measure.dirac (pt i)) (x k) (x (k + 1)) (y k) (y (k + 1))) m
          _ ≤ measurePointLIS (∑ i : Fin n, Measure.dirac (pt i)) 0 1 0 1 := hsum
    simpa only [Measure.restrict_univ] using hraw
  have hae_mono : ∀ᵐ ω ∂Λprod.poissonLaw,
      measurePointLIS (N₁ N ω) 0 1 0 1 ≤ measurePointLIS (N₂ N ω) 0 1 0 1 := by
    filter_upwards [(hN₂_inst N).ae_lt_top measurableSet_unitSquareIco hΛ₂_lt] with ω hlt
    exact measurePointLIS_mono (hN_le N ω) hlt
  have hsum_θ : variationalSquareLISConst ρ - ε <
      ∑ k ∈ J, (θ * w k - ε / (2 * (J.card : ℝ))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hJ_sum]
    have hmul_ε : (J.card : ℝ) * (ε / (2 * (J.card : ℝ))) = ε / 2 := by
      field_simp [hJ_pos.ne']
    have hθ_prod : θ * (variationalSquareLISConst ρ - ε / 4) =
        variationalSquareLISConst ρ - ε / 2 := by
      dsimp [θ]; exact div_mul_cancel₀ _ hK4_pos.ne'
    have hlt := mul_lt_mul_of_pos_left hsum_gt hθ0
    linarith [hmul_ε, hθ_prod]
  have hsub_union : N₂ N ⁻¹' S_po ≤ᵐ[Λprod.poissonLaw]
      ⋃ k ∈ J, {ω | (measurePointLIS (N₁ N ω) (x k.val) (x (k.val + 1)) (y k.val) (y (k.val +
          1)) : ℝ) ≤
        Real.sqrt (N : ℝ) * (θ * w k - ε / (2 * (J.card : ℝ)))} := by
    filter_upwards [hae_sup, hae_mono] with ω hsup hmono hω
    simp only [mem_preimage, S_po, mem_ofPred_eq] at hω
    have hsum_le : ∑ k ∈ J,
        (measurePointLIS (N₁ N ω) (x k.val) (x (k.val + 1)) (y k.val) (y (k.val + 1)) : ℝ) ≤
        Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ - ε) :=
      calc ∑ k ∈ J,
            (measurePointLIS (N₁ N ω) (x k.val) (x (k.val + 1)) (y k.val) (y (k.val + 1)) : ℝ)
          ≤ (measurePointLIS (N₁ N ω) 0 1 0 1 : ℝ) := by exact_mod_cast hsup
        _ ≤ (measurePointLIS (N₂ N ω) 0 1 0 1 : ℝ) := by exact_mod_cast hmono
        _ ≤ Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ - ε) := hω
    have hnot_all : ¬ ∀ k ∈ J,
        Real.sqrt (N : ℝ) * (θ * w k - ε / (2 * (J.card : ℝ))) <
          (measurePointLIS (N₁ N ω) (x k.val) (x (k.val + 1)) (y k.val) (y (k.val + 1)) : ℝ) := by
      intro hall
      have hlt_sum := Finset.sum_lt_sum_of_nonempty hJ_ne hall
      rw [← Finset.mul_sum] at hlt_sum
      have hmul_lt := mul_lt_mul_of_pos_left hsum_θ hsqrt_pos
      linarith [hsum_le, hlt_sum, hmul_lt]
    push Not at hnot_all
    obtain ⟨k, hkJ, hkle⟩ := hnot_all
    exact mem_iUnion₂.mpr ⟨k, hkJ, hkle⟩
  have hbox_union := (measureReal_mono_ae hsub_union).trans
    (measureReal_biUnion_finset_le (μ := Λprod.poissonLaw) J _)
  rw [hset_fin, hpi_eq]
  exact hsplit.trans (by linarith [hgt_eq, hpo_eq, hbox_union])

end LowerTail

/-! ### Variational Upper Tail Bound -/

section UpperTail

/-- Upper tail convergence in probability for `finPointLIS` under product measures
`(unitSquareDensityMeasure ρ)^{\otimes N}`: for every $\varepsilon > 0$,
$\mathbb{P}(N^{-1/2}\mathrm{LIS}_{\mathrm{pt}}(X) \ge K_\rho + \varepsilon) \to 0$. -/
theorem tendsto_pi_measureReal_le_finPointLIS_div_sqrt
    {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure ρ).real
      {X : Fin N → ℝ × ℝ |
        variationalSquareLISConst ρ + ε ≤ (finPointLIS X : ℝ) / Real.sqrt (N : ℝ)})
      atTop (𝓝 0) := by
  have := hρ.isProbabilityMeasure_unitSquareDensityMeasure
  let η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  obtain ⟨K, M, L_ρ, hK1, hM1, _, _, hbox_bd, hupper⟩ :=
    exists_slice_chain_upper_bound hρ hη
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hKρ_pos : 0 < variationalSquareLISConst ρ := hρ.variationalSquareLISConst_pos
  let θ : ℝ := (variationalSquareLISConst ρ + ε) / (variationalSquareLISConst ρ + η)
  have hθ_gt : 1 < θ := (one_lt_div (by positivity)).mpr (by dsimp [η]; linarith)
  let δ : ℝ := θ ^ 2 - 1
  have hδ : 0 < δ := by dsimp [δ]; nlinarith [hθ_gt]
  have hsqrt_1δ : Real.sqrt (1 + δ) = θ := by
    have : 1 + δ = θ ^ 2 := by dsimp [δ]; ring
    rw [this, Real.sqrt_sq (zero_le_one.trans hθ_gt.le)]
  let rPlus : ℕ → ℝ≥0 := fun N ↦ Real.toNNReal ((1 + δ) * N)
  have hrPlus_eq : ∀ N : ℕ, (rPlus N : ℝ) = (1 + δ) * N := fun N ↦
    Real.coe_toNNReal _ (mul_nonneg (by positivity) (Nat.cast_nonneg N))
  let BoxTuple := Fin (M + 1) × Fin (M + 1) × Fin (M + 1) × Fin (M + 1)
  let GoodBoxes : Finset BoxTuple := Finset.univ.filter fun b ↦
    b.1.val < b.2.1.val ∧ b.2.2.1.val < b.2.2.2.val ∧ b.2.1.val ≤ M ∧ b.2.2.2.val ≤ M
  let Λ₀ : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict unitSquareIco
  have : IsFiniteMeasure Λ₀ := ⟨by
    rw [Measure.restrict_apply_univ, unitSquareIco, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ico]
    norm_num⟩
  let Λprod : Measure ((ℝ × ℝ) × ℝ≥0) := Λ₀.prod nnvolume
  have hM : IsPoissonRandomMeasure Λprod.poissonLaw id Λprod :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
      Λprod.laplaceFunctional_poissonLaw hf
  let f_base : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (densityOnIco ρ p)
  have hf_meas : Measurable f_base := (measurable_densityOnIco hρ).ennreal_ofReal
  have hbox_tend : ∀ b ∈ GoodBoxes, Tendsto (fun N : ℕ ↦
      ((poissonMeasure (rPlus N)).prod (Measure.infinitePi fun _ : ℕ ↦
        unitSquareDensityMeasure ρ)).real
      {p : ℕ × (ℕ → ℝ × ℝ) |
        Real.sqrt ((1 + δ) * N) *
          (2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
            (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
            (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)) + η / (2 * K)) ≤
          (measurePointLIS (∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i))
            ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M)
            ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M) : ℝ)}) atTop (𝓝 0) := by
    intro b hbG
    have hb_cond := (Finset.mem_filter.mp hbG).2
    have hax_lt : (b.1.val : ℝ) / M < (b.2.1.val : ℝ) / M :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hb_cond.1) hMpos
    have hay_lt : (b.2.2.1.val : ℝ) / M < (b.2.2.2.val : ℝ) / M :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hb_cond.2.1) hMpos
    have ⟨hUb_pos, hUb_ge⟩ := hbox_bd b hb_cond.1 hb_cond.2.1 hb_cond.2.2.1 hb_cond.2.2.2
    let B_b : Set (ℝ × ℝ) := sliceChainTemplateBox M b
    have hBb_eq : B_b = Ico ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M) ×ˢ
        Ico ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M) :=
      sliceChainTemplateBox_def M b
    have hBb_meas : MeasurableSet B_b := by
      rw [hBb_eq]; exact measurableSet_Ico.prod measurableSet_Ico
    have hBb_sub : B_b ⊆ unitSquareIco := by
      rw [hBb_eq, unitSquareIco]
      exact prod_mono
        (Ico_subset_Ico (by positivity) ((div_le_one hMpos).mpr (Nat.cast_le.mpr hb_cond.2.2.1)))
        (Ico_subset_Ico (by positivity) ((div_le_one hMpos).mpr (Nat.cast_le.mpr hb_cond.2.2.2)))
    let U_b : ℝ := sliceChainBoxDensityBound ρ L_ρ M b
    let g_b : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      max (B_b.indicator (fun _ ↦ ENNReal.ofReal U_b) p) (f_base p)
    have hg_meas : Measurable g_b :=
      (measurable_const.indicator hBb_meas).max hf_meas
    have hfg : f_base ≤ g_b := fun p ↦ le_max_right _ _
    have hcouple : ∀ N : ℕ, ∃ N₁ N₂ : Measure ((ℝ × ℝ) × ℝ≥0) → Measure (ℝ × ℝ),
        IsPoissonRandomMeasure Λprod.poissonLaw N₁
          (Λ₀.withDensity (fun p ↦ (rPlus N : ℝ≥0∞) * f_base p)) ∧
        IsPoissonRandomMeasure Λprod.poissonLaw N₂
          (Λ₀.withDensity (fun p ↦ (rPlus N : ℝ≥0∞) * g_b p)) ∧
        ∀ ω, N₁ ω ≤ N₂ ω := fun N ↦
      hM.exists_monotone_coupling (measurable_const.mul hf_meas) (measurable_const.mul hg_meas)
        fun p ↦ mul_le_mul_of_nonneg_left (hfg p) zero_le
    classical
    choose N₁ N₂ hN₁ hN₂ hN_le using hcouple
    have hN₁_inst : ∀ N : ℕ, IsPoissonRandomMeasure Λprod.poissonLaw (N₁ N)
        ((rPlus N : ℝ≥0∞) • unitSquareDensityMeasure ρ) := fun N ↦ by
      have h := hN₁ N
      dsimp only [Λ₀, f_base] at h
      rwa [withDensity_smul_densityOnIco_eq ρ (rPlus N)] at h
    have hN₂_box : ∀ N : ℕ,
        (Λ₀.withDensity (fun p ↦ (rPlus N : ℝ≥0∞) * g_b p)).restrict B_b =
          ENNReal.ofReal ((rPlus N : ℝ) * U_b) • (volume : Measure (ℝ × ℝ)).restrict B_b := by
      intro N
      rw [restrict_withDensity hBb_meas, Measure.restrict_restrict_of_subset hBb_sub,
        ← withDensity_const]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem hBb_meas] with p hp
      have hgb_p : g_b p = ENNReal.ofReal U_b := by
        dsimp [g_b, f_base]
        rw [Set.indicator_of_mem hp, densityOnIco_eq_of_mem (hBb_sub hp)]
        exact max_eq_left (ENNReal.ofReal_le_ofReal (hUb_ge p hp))
      rw [hgb_p, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (rPlus N).coe_nonneg]
    let rb : ℕ → ℝ := fun N ↦ (rPlus N : ℝ) * U_b
    have hrb_eq : ∀ N : ℕ, rb N = ((1 + δ) * U_b) * (N : ℝ) := fun N ↦ by
      dsimp [rb]; rw [hrPlus_eq]; ring
    have hrb_top : Tendsto rb atTop atTop := by
      rw [show rb = fun N : ℕ ↦ ((1 + δ) * U_b) * (N : ℝ) from funext hrb_eq]
      exact tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos (by positivity) hUb_pos)
    have hdx_sub : (b.2.1.val : ℝ) / M - (b.1.val : ℝ) / M =
        ((b.2.1.val - b.1.val : ℕ) : ℝ) / M := by
      rw [Nat.cast_sub hb_cond.1.le]; ring
    have hdy_sub : (b.2.2.2.val : ℝ) / M - (b.2.2.1.val : ℝ) / M =
        ((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M := by
      rw [Nat.cast_sub hb_cond.2.1.le]; ring
    have hdx_pos : 0 < ((b.2.1.val - b.1.val : ℕ) : ℝ) / M := by linarith [hdx_sub]
    have hdy_pos : 0 < ((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M := by linarith [hdy_sub]
    have hden_pos : 0 < Real.sqrt (U_b * (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
        (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)) :=
      Real.sqrt_pos.mpr (by positivity)
    let ηb : ℝ := (η / (2 * K)) /
      Real.sqrt (U_b * (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
        (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M))
    have hηb_pos : 0 < ηb := div_pos (by positivity) hden_pos
    have hN₂_box' : ∀ N : ℕ,
        (Λ₀.withDensity (fun p ↦ (rPlus N : ℝ≥0∞) * g_b p)).restrict
            (Ico ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M) ×ˢ
              Ico ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M)) =
          ENNReal.ofReal (rb N) • (volume : Measure (ℝ × ℝ)).restrict
            (Ico ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M) ×ˢ
              Ico ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M)) := fun N ↦ by
      simpa only [← hBb_eq] using hN₂_box N
    have htend_rect := tendstoInProb_measurePointLIS_rect
      (fun _ : ℕ ↦ Measure ((ℝ × ℝ) × ℝ≥0)) (fun _ ↦ Λprod.poissonLaw) N₂
      (fun N ↦ Λ₀.withDensity (fun p ↦ (rPlus N : ℝ≥0∞) * g_b p))
      hN₂ hax_lt hay_lt rb (Eventually.of_forall fun N ↦ mul_nonneg (rPlus N).coe_nonneg hUb_pos.le)
      hrb_top (Eventually.of_forall hN₂_box') hηb_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rect
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let thr : ℝ := Real.sqrt ((1 + δ) * N) *
      (2 * Real.sqrt (U_b * (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
        (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)) + η / (2 * K))
    let S_b : Set (Measure (ℝ × ℝ)) := {μ | thr ≤ (measurePointLIS μ
      ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M) ((b.2.2.1.val : ℝ) / M)
          ((b.2.2.2.val : ℝ) / M) : ℝ)}
    have hS_b : MeasurableSet S_b := measurableSet_Ici.preimage
      (measurable_measurePointLIS _ _ _ _)
    have heq_cpl : ((poissonMeasure (rPlus N)).prod (Measure.infinitePi fun _ : ℕ ↦
        unitSquareDensityMeasure ρ)).real
        ((fun p : ℕ × (ℕ → ℝ × ℝ) ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)) ⁻¹' S_b) =
        Λprod.poissonLaw.real (N₁ N ⁻¹' S_b) :=
      measureReal_diracSum_eq_of_isPoisson (hN₁_inst N) hS_b
    have hΛ₂_Bb : (Λ₀.withDensity (fun p ↦ (rPlus N : ℝ≥0∞) * g_b p)) B_b < ∞ := by
      rw [← Measure.restrict_apply_self _ B_b, hN₂_box N, smul_apply,
        Measure.restrict_apply_self _ B_b, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono hBb_sub).trans_lt (by
          rw [unitSquareIco, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]; norm_num))
    have hmono_le : Λprod.poissonLaw.real (N₁ N ⁻¹' S_b) ≤
        Λprod.poissonLaw.real (N₂ N ⁻¹' S_b) := by
      refine measureReal_mono_ae ?_
      filter_upwards [(hN₂ N).ae_lt_top hBb_meas hΛ₂_Bb] with ω hlt hω
      rw [hBb_eq] at hlt
      simp only [mem_preimage, S_b, mem_ofPred_eq] at hω ⊢
      have hlis_mono : (measurePointLIS (N₁ N ω) ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M)
          ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M) : ℝ) ≤
          (measurePointLIS (N₂ N ω) ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M)
          ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M) : ℝ) :=
        Nat.cast_le.mpr (measurePointLIS_mono (hN_le N ω) hlt)
      exact hω.trans hlis_mono
    have hden_eq : Real.sqrt (rb N * ((b.2.1.val : ℝ) / M - (b.1.val : ℝ) / M) *
        ((b.2.2.2.val : ℝ) / M - (b.2.2.1.val : ℝ) / M)) =
        Real.sqrt ((1 + δ) * N) * Real.sqrt (U_b * (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
          (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)) := by
      rw [hdx_sub, hdy_sub, show rb N = (1 + δ) * (N : ℝ) * U_b by dsimp [rb]; rw [hrPlus_eq]]
      rw [show (1 + δ) * (N : ℝ) * U_b * (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
          (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M) =
          ((1 + δ) * N) * (U_b * (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
            (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)) by ring,
        Real.sqrt_mul (by positivity)]
    have hden_pos' : 0 < Real.sqrt (rb N * ((b.2.1.val : ℝ) / M - (b.1.val : ℝ) / M) *
        ((b.2.2.2.val : ℝ) / M - (b.2.2.1.val : ℝ) / M)) :=
      hden_eq ▸ mul_pos (Real.sqrt_pos.mpr (by positivity)) hden_pos
    have htail_sub : Λprod.poissonLaw.real (N₂ N ⁻¹' S_b) ≤
        Λprod.poissonLaw.real {ω | ηb ≤ |(measurePointLIS (N₂ N ω) ((b.1.val : ℝ) / M)
          ((b.2.1.val : ℝ) / M) ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M) : ℝ) /
          Real.sqrt (rb N * ((b.2.1.val : ℝ) / M - (b.1.val : ℝ) / M) *
            ((b.2.2.2.val : ℝ) / M - (b.2.2.1.val : ℝ) / M)) - 2|} := by
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [mem_preimage, S_b, mem_ofPred_eq] at hω ⊢
      have heq_η : ηb * Real.sqrt (rb N * ((b.2.1.val : ℝ) / M - (b.1.val : ℝ) / M) *
          ((b.2.2.2.val : ℝ) / M - (b.2.2.1.val : ℝ) / M)) =
          Real.sqrt ((1 + δ) * N) * (η / (2 * K)) := by
        rw [hden_eq]
        dsimp [ηb]
        rw [mul_left_comm, div_mul_cancel₀ _ hden_pos.ne']
      have hdiv : 2 + ηb ≤ (measurePointLIS (N₂ N ω) ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M)
          ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M) : ℝ) /
          Real.sqrt (rb N * ((b.2.1.val : ℝ) / M - (b.1.val : ℝ) / M) *
            ((b.2.2.2.val : ℝ) / M - (b.2.2.1.val : ℝ) / M)) := by
        rw [le_div_iff₀ hden_pos', add_mul, heq_η, hden_eq]
        dsimp [thr] at hω
        linarith
      exact (le_abs_self _).trans' (by linarith)
    exact heq_cpl.symm ▸ (hmono_le.trans htail_sub)
  have hsum_tend : Tendsto (fun N : ℕ ↦
      (poissonMeasure (rPlus N)).real {k : ℕ | k < N} +
      ∑ b ∈ GoodBoxes, ((poissonMeasure (rPlus N)).prod (Measure.infinitePi fun _ : ℕ ↦
        unitSquareDensityMeasure ρ)).real
      {p : ℕ × (ℕ → ℝ × ℝ) |
        Real.sqrt ((1 + δ) * N) *
          (2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
            (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
            (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)) + η / (2 * K)) ≤
          (measurePointLIS (∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i))
            ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M)
            ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M) : ℝ)}) atTop (𝓝 0) := by
    have hs := (tendsto_poissonMeasure_real_lt hδ).add
      (tendsto_finset_sum_zero GoodBoxes _ hbox_tend)
    simpa using hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hset_fin : {X : Fin N → ℝ × ℝ |
      variationalSquareLISConst ρ + ε ≤ (finPointLIS X : ℝ) / Real.sqrt (N : ℝ)} =
      {X : Fin N → ℝ × ℝ | Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ + ε) ≤
        (finPointLIS X : ℝ)} := by
    ext X; simp only [mem_ofPred_eq, le_div_iff₀ hsqrt_pos, mul_comm]
  have hmeas_fin : MeasurableSet {X : Fin N → ℝ × ℝ |
      Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ + ε) ≤ (finPointLIS X : ℝ)} :=
    measurableSet_Ici.preimage measurable_real_finPointLIS
  let Pprod := (poissonMeasure (rPlus N)).prod (Measure.infinitePi fun _ : ℕ ↦
    unitSquareDensityMeasure ρ)
  have hLaw_fin := hasLaw_evalFin_prod_infinitePi (rPlus N) (unitSquareDensityMeasure ρ) N
  have hpi_eq : (Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure ρ).real
      {X : Fin N → ℝ × ℝ | Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ + ε) ≤
        (finPointLIS X : ℝ)} =
      Pprod.real {p : ℕ × (ℕ → ℝ × ℝ) |
        Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ + ε) ≤
          (finPointLIS (fun i : Fin N ↦ p.2 i.val) : ℝ)} := by
    rw [Measure.real_def, Measure.real_def, ← hLaw_fin.map_eq,
      Measure.map_apply_of_aemeasurable hLaw_fin.aemeasurable hmeas_fin]
    rfl
  let A_lt : Set (ℕ × (ℕ → ℝ × ℝ)) := {p | p.1 < N}
  let A_box : BoxTuple → Set (ℕ × (ℕ → ℝ × ℝ)) := fun b ↦ {p |
    Real.sqrt ((1 + δ) * N) *
      (2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
        (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
        (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)) + η / (2 * K)) ≤
      (measurePointLIS (∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i))
        ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M)
        ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M) : ℝ)}
  have hR_eq : Real.sqrt ((1 + δ) * N) * (variationalSquareLISConst ρ + η) =
      Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ + ε) := by
    rw [Real.sqrt_mul (by positivity), hsqrt_1δ]
    have hθ_prod : θ * (variationalSquareLISConst ρ + η) = variationalSquareLISConst ρ + ε := by
      dsimp [θ]; field_simp [show variationalSquareLISConst ρ + η ≠ 0 by positivity]
    calc (θ * Real.sqrt (N : ℝ)) * (variationalSquareLISConst ρ + η)
        = Real.sqrt (N : ℝ) * (θ * (variationalSquareLISConst ρ + η)) := by ring
      _ = Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ + ε) := by rw [hθ_prod]
  have hsub_ae : {p : ℕ × (ℕ → ℝ × ℝ) |
      Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ + ε) ≤
        (finPointLIS (fun i : Fin N ↦ p.2 i.val) : ℝ)} ≤ᵐ[Pprod]
      A_lt ∪ ⋃ b ∈ GoodBoxes, A_box b := by
    filter_upwards [ae_all_mem_unitSquareIco hρ (rPlus N)] with p hp_ico hω
    by_cases hlt : p.1 < N
    · exact Or.inl hlt
    · refine Or.inr ?_
      have hge : N ≤ p.1 := not_lt.mp hlt
      have hle_pt : finPointLIS (fun i : Fin N ↦ p.2 i.val) ≤
          finsetPointLIS ((Finset.range p.1).image p.2) := by
        rw [finPointLIS_eq_finsetPointLIS]
        refine finsetPointLIS_mono ?_
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
        exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr (i.isLt.trans_le hge), rfl⟩
      have hS_box : ∀ q ∈ (Finset.range p.1).image p.2, q ∈ unitSquareIco := fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
        exact hp_ico k
      have hLIS_ge : Real.sqrt ((1 + δ) * N) * (variationalSquareLISConst ρ + η) ≤
          (finsetPointLIS ((Finset.range p.1).image p.2) : ℝ) := by
        rw [hR_eq]
        exact hω.trans (Nat.cast_le.mpr hle_pt)
      obtain ⟨T, s, b, hT, hTs, hbox_ge⟩ :=
        hupper (R := (1 + δ) * N) (S := (Finset.range p.1).image p.2)
          (by positivity) hS_box hLIS_ge
      have hbG : b ∈ GoodBoxes := by
        have h := ((isSliceChainTemplate_def K M T).mp hT).2.1 s b hTs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      classical
      have heq_box : (finsetPointLIS
          (((Finset.range p.1).image p.2).filter (· ∈ sliceChainTemplateBox M b)) : ℝ) =
          (measurePointLIS (∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i))
            ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M)
            ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M) : ℝ) := by
        norm_cast
        rw [measurePointLIS_sum_dirac_eq]
        congr 2
        ext q
        simp [sliceChainTemplateBox_def, mem_prod, mem_Ico]
      rw [heq_box] at hbox_ge
      exact mem_iUnion₂.mpr ⟨b, hbG, hbox_ge⟩
  have hlt_eq : Pprod.real A_lt = (poissonMeasure (rPlus N)).real {k : ℕ | k < N} := by
    have hmp := measurePreserving_fst (μ := poissonMeasure (rPlus N))
      (ν := Measure.infinitePi fun _ : ℕ ↦ unitSquareDensityMeasure ρ)
    change Pprod.real (Prod.fst ⁻¹' {k : ℕ | k < N}) = _
    exact hmp.measureReal_preimage (MeasurableSet.of_discrete.nullMeasurableSet)
  have hle_sum : Pprod.real {p : ℕ × (ℕ → ℝ × ℝ) |
      Real.sqrt (N : ℝ) * (variationalSquareLISConst ρ + ε) ≤
        (finPointLIS (fun i : Fin N ↦ p.2 i.val) : ℝ)} ≤
      Pprod.real A_lt + ∑ b ∈ GoodBoxes, Pprod.real (A_box b) :=
    (measureReal_mono_ae hsub_ae).trans
      ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_biUnion_finset_le (μ := Pprod) GoodBoxes A_box)))
  rw [hset_fin, hpi_eq, ← hlt_eq]
  exact hle_sum

end UpperTail

/-! ### Two-Sided Convergence in Probability under Product Measures -/

section TwoSided

/-- Two-sided convergence in probability for `finPointLIS` under product measures
`(unitSquareDensityMeasure ρ)^{\otimes N}`: for every $C_b^1$ bounded-below probability density
$\rho$ on $[0, 1]^2$ and every $\varepsilon > 0$,
$\mathbb{P}(|N^{-1/2}\mathrm{LIS}_{\mathrm{pt}}(X) - K_\rho| \ge \varepsilon) \to 0$. -/
theorem tendsto_pi_measureReal_abs_finPointLIS_div_sqrt_sub
    {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure ρ).real
      {X : Fin N → ℝ × ℝ |
        ε ≤ |(finPointLIS X : ℝ) / Real.sqrt (N : ℝ) - variationalSquareLISConst ρ|})
      atTop (𝓝 0) := by
  have := hρ.isProbabilityMeasure_unitSquareDensityMeasure
  have hsum : Tendsto (fun N : ℕ ↦
      (Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure ρ).real
        {X : Fin N → ℝ × ℝ |
          (finPointLIS X : ℝ) / Real.sqrt (N : ℝ) ≤ variationalSquareLISConst ρ - ε} +
      (Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure ρ).real
        {X : Fin N → ℝ × ℝ |
          variationalSquareLISConst ρ + ε ≤ (finPointLIS X : ℝ) / Real.sqrt (N : ℝ)})
      atTop (𝓝 0) := by
    simpa using (tendsto_pi_measureReal_finPointLIS_div_sqrt_le hρ hε).add
      (tendsto_pi_measureReal_le_finPointLIS_div_sqrt hρ hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun N ↦ ?_)
  have hsub : {X : Fin N → ℝ × ℝ |
      ε ≤ |(finPointLIS X : ℝ) / Real.sqrt (N : ℝ) - variationalSquareLISConst ρ|} ⊆
      {X : Fin N → ℝ × ℝ |
        (finPointLIS X : ℝ) / Real.sqrt (N : ℝ) ≤ variationalSquareLISConst ρ - ε} ∪
      {X : Fin N → ℝ × ℝ |
        variationalSquareLISConst ρ + ε ≤ (finPointLIS X : ℝ) / Real.sqrt (N : ℝ)} := by
    intro X hX
    simp only [mem_ofPred_eq, mem_union] at hX ⊢
    rcases le_abs'.mp hX with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end TwoSided

end ProbabilityTheory
