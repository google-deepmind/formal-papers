module

public import PaperLib.Probability.RandomMeasure.DirichletProcess
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# Sethuraman's Stick-Breaking Representation and Universal Existence of Dirichlet Processes

This module develops Sethuraman's stick-breaking construction of the Dirichlet process on an
arbitrary measurable space `(X, 𝒳)`: telescoping weight sums and shift recursion, pathwise measure
shift decomposition and Giry measurability, almost-sure remainder decay and unit total mass under
independent `Beta(1, c)` stick proportions, categorical--Beta--Dirichlet simplex mixture invariance,
Sethuraman's stick-breaking theorem via random affine contraction coupling, universal existence of
Dirichlet processes without topological assumptions, Ferguson's pure-atomicity dichotomy under
atomless base measures, and explicit positive and negative witnesses on `ℝ`.

## Main declarations

- `ProbabilityTheory.sethuramanWeight`, `ProbabilityTheory.sethuramanMeasure`,
  `ProbabilityTheory.measurable_sethuramanMeasure`
- `ProbabilityTheory.sum_sethuramanWeight_range`, `ProbabilityTheory.sethuramanMeasure_eq_add_shift`
- `ProbabilityTheory.ae_tendsto_prod_one_sub_zero`,
  `ProbabilityTheory.ae_hasSum_sethuramanWeight_eq_one`,
  `ProbabilityTheory.ae_isProbabilityMeasure_sethuramanMeasure`
- `TauCeti.Probability.sum_smul_dirichletMeasure_add_single`,
  `TauCeti.Probability.map_categorical_dirichletStickAdd`
- `ProbabilityTheory.isDirichletProcess_sethuramanMeasure`, `ProbabilityTheory.sethuramanSampleLaw`,
  `ProbabilityTheory.isDirichletProcess_canonical_sethuramanMeasure`,
  `ProbabilityTheory.exists_isDirichletProcess`
- `ProbabilityTheory.ae_sethuramanMeasure_singleton_eq_zero`,
  `ProbabilityTheory.ae_isProbabilityMeasure_and_pos_singleton_sethuramanMeasure`,
  `ProbabilityTheory.isDirichletProcess_canonical_restrict_Icc_volume`,
  `ProbabilityTheory.not_isProbabilityMeasure_sethuramanMeasure_zero`

## References

* Emanuele Dolera, Stefano Favaro, *The variance of the Pitman--Yor process:
  Cifarelli--Regazzini-type identities and inversion formulas*, arXiv:2608.10215 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Sethuraman stick-breaking weights and atomic random measures -/

namespace ProbabilityTheory
section Weights

/-- The `n`-th Sethuraman stick-breaking weight `v n * ∏ j ∈ Finset.range n, (1 - v j)` associated
with a real sequence `v : ℕ → ℝ`. -/
def sethuramanWeight (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  v n * ∏ j ∈ Finset.range n, (1 - v j)

/-- Defining equation for `sethuramanWeight`. -/
theorem sethuramanWeight_def (v : ℕ → ℝ) (n : ℕ) :
    sethuramanWeight v n = v n * ∏ j ∈ Finset.range n, (1 - v j) := rfl

/-- The initial Sethuraman stick-breaking weight equals `v 0`. -/
@[simp, grind =]
theorem sethuramanWeight_zero (v : ℕ → ℝ) : sethuramanWeight v 0 = v 0 := by simp [sethuramanWeight]

/-- Shift recursion for Sethuraman stick-breaking weights:
`w_{n + 1}(v) = (1 - v 0) * w_n(fun k ↦ v (k + 1))`. -/
theorem sethuramanWeight_succ (v : ℕ → ℝ) (n : ℕ) :
    sethuramanWeight v (n + 1) = (1 - v 0) * sethuramanWeight (fun k ↦ v (k + 1)) n := by
  rw [sethuramanWeight, Finset.prod_range_succ', sethuramanWeight]; ring

/-- Every Sethuraman stick-breaking weight of the identically zero sequence is `0`. -/
@[simp, grind =]
theorem sethuramanWeight_zero_seq (n : ℕ) : sethuramanWeight (fun _ ↦ 0) n = 0 := by
  simp [sethuramanWeight]

/-- The `n`-th stick-breaking weight functional `v ↦ sethuramanWeight v n` is measurable. -/
@[fun_prop]
theorem measurable_sethuramanWeight (n : ℕ) : Measurable fun v : ℕ → ℝ ↦ sethuramanWeight v n :=
  (measurable_pi_apply n).mul <| Finset.measurable_prod (Finset.range n) fun j _ ↦
    measurable_const.sub (measurable_pi_apply j)

/-- **Telescoping sum of Sethuraman weights.** For any `v : ℕ → ℝ` and `N : ℕ`, the partial sum of
the first `N` stick-breaking weights equals `1 - ∏ j ∈ Finset.range N, (1 - v j)`. -/
theorem sum_sethuramanWeight_range (v : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, sethuramanWeight v n = 1 - ∏ j ∈ Finset.range N, (1 - v j) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.prod_range_succ, sethuramanWeight]; ring

/-- When every proportion `v k` lies in `[0, 1]`, every weight `sethuramanWeight v n` is `≥ 0`. -/
theorem sethuramanWeight_nonneg {v : ℕ → ℝ} (hv : ∀ k, v k ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ sethuramanWeight v n :=
  mul_nonneg (hv n).1 (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hv j).2)

/-- When every proportion `v k` lies in `[0, 1]`, every weight `sethuramanWeight v n` is `≤ 1`. -/
theorem sethuramanWeight_le_one {v : ℕ → ℝ} (hv : ∀ k, v k ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    sethuramanWeight v n ≤ 1 :=
  (mul_le_of_le_one_right (hv n).1
    (Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hv j).2) fun j _ ↦ sub_le_self 1 (hv j).1))
    |>.trans (hv n).2

end Weights

section Measure
variable {X : Type*} [MeasurableSpace X]

/-- **Sethuraman stick-breaking measure.** For a weight-proportion sequence `v : ℕ → ℝ` and an atom
sequence `θ : ℕ → X`, `sethuramanMeasure v θ` is the countable atomic superposition
`∑_{n = 0}^∞ max(w_n(v), 0) • δ_{θ_n}`, encoded via `ENNReal.ofReal (sethuramanWeight v n)`. -/
def sethuramanMeasure (v : ℕ → ℝ) (θ : ℕ → X) : Measure X :=
  Measure.sum fun n ↦ ENNReal.ofReal (sethuramanWeight v n) • Measure.dirac (θ n)

/-- Defining equation for `sethuramanMeasure`. -/
theorem sethuramanMeasure_def (v : ℕ → ℝ) (θ : ℕ → X) : sethuramanMeasure v θ =
    Measure.sum fun n ↦ ENNReal.ofReal (sethuramanWeight v n) • Measure.dirac (θ n) := rfl

/-- Evaluation of `sethuramanMeasure v θ` on a measurable set `B`. -/
@[simp, grind =]
theorem sethuramanMeasure_apply (v : ℕ → ℝ) (θ : ℕ → X) {B : Set X} (hB : MeasurableSet B) :
    sethuramanMeasure v θ B =
      ∑' n, ENNReal.ofReal (sethuramanWeight v n) * B.indicator 1 (θ n) := by
  simp [sethuramanMeasure, Measure.sum_apply _ hB, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hB]

/-- Lower Lebesgue integration against `sethuramanMeasure v θ` expands as the weighted series of
point evaluations along `θ`. -/
theorem lintegral_sethuramanMeasure (v : ℕ → ℝ) (θ : ℕ → X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂sethuramanMeasure v θ = ∑' n, ENNReal.ofReal (sethuramanWeight v n) * f (θ n) := by
  simp [sethuramanMeasure, lintegral_sum_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf, smul_eq_mul]

/-- The Sethuraman stick-breaking measure associated with identically zero weights is `0`. -/
@[simp, grind =]
theorem sethuramanMeasure_zero_weights (θ : ℕ → X) : sethuramanMeasure (fun _ ↦ 0) θ = 0 := by
  ext B hB; simp [sethuramanMeasure_apply _ _ hB]

/-- **Giry measurability of the Sethuraman map.** The map `(v, θ) ↦ sethuramanMeasure v θ` is
measurable from `(ℕ → ℝ) × (ℕ → X)` into `Measure X`. -/
@[fun_prop]
theorem measurable_sethuramanMeasure :
    Measurable fun p : (ℕ → ℝ) × (ℕ → X) ↦ sethuramanMeasure p.1 p.2 :=
  Measure.measurable_measure.mpr fun B hB ↦ by
    simp_rw [sethuramanMeasure_apply _ _ hB]
    exact Measurable.tsum fun n ↦
      (ENNReal.measurable_ofReal.comp ((measurable_sethuramanWeight n).comp measurable_fst)).mul
        ((measurable_const.indicator hB).comp ((measurable_pi_apply n).comp measurable_snd))

/-- **Pathwise shift decomposition of `sethuramanMeasure`.** When `∀ n, v n ∈ [0, 1]`,
`sethuramanMeasure v θ = v_0 • δ_{θ_0} + (1 - v_0) • sethuramanMeasure (v ∘ succ) (θ ∘ succ)`. -/
theorem sethuramanMeasure_eq_add_shift {v : ℕ → ℝ} (hv : ∀ n, v n ∈ Icc (0 : ℝ) 1) (θ : ℕ → X) :
    sethuramanMeasure v θ = ENNReal.ofReal (v 0) • Measure.dirac (θ 0) +
      ENNReal.ofReal (1 - v 0) • sethuramanMeasure (fun n ↦ v (n + 1)) (fun n ↦ θ (n + 1)) := by
  ext B hB; simp only [sethuramanMeasure_apply _ _ hB, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hB]
  rw [tsum_eq_zero_add' CompleteLattice.summable, sethuramanWeight_zero, ← ENNReal.tsum_mul_left]
  congr 2; ext n
  rw [sethuramanWeight_succ, ← mul_assoc, ENNReal.ofReal_mul (sub_nonneg.mpr (hv 0).2)]

/-- Any measurable set `B` disjoint from `Set.range θ` has zero `sethuramanMeasure v θ`-mass. -/
theorem sethuramanMeasure_apply_eq_zero_of_disjoint_range (v : ℕ → ℝ) (θ : ℕ → X) {B : Set X}
    (hB : MeasurableSet B) (hdisj : Disjoint B (Set.range θ)) :
    sethuramanMeasure v θ B = 0 := by
  rw [sethuramanMeasure_apply _ _ hB, tsum_eq_zero_iff]
  exact fun n ↦ by simp [show θ n ∉ B from Set.disjoint_right.mp hdisj ⟨n, rfl⟩]

/-- On a measurable space with measurable singletons, `sethuramanMeasure v θ` assigns zero mass to
the complement of the countable atom set `Set.range θ`. -/
theorem sethuramanMeasure_compl_range_eq_zero [MeasurableSingletonClass X]
    (v : ℕ → ℝ) (θ : ℕ → X) : sethuramanMeasure v θ (Set.range θ)ᶜ = 0 :=
  sethuramanMeasure_apply_eq_zero_of_disjoint_range v θ
    (Set.countable_range θ).measurableSet.compl disjoint_compl_left

end Measure

/-! ### Almost-sure remainder decay, unit weight sum, and probability-measure realizations -/

section AlmostSureMass
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}

/-- **Almost-sure stick-remainder decay.** For mutually independent `Beta(1, c)` random variables
`V n` (`0 < c`) on a probability space `(Ω, P)`, the residual stick length
`∏ j ∈ Finset.range N, (1 - V j ω)` converges to `0` as `N → ∞` for `P`-almost every `ω`. -/
theorem ae_tendsto_prod_one_sub_zero [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    {V : ℕ → Ω → ℝ} (hVi : iIndepFun V P)
    (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 c) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ ∏ j ∈ Finset.range N, (1 - V j ω)) atTop (nhds 0) := by
  have hmem : ∀ᵐ ω ∂P, ∀ n, V n ω ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun n ↦ (ae_map_iff (hVl n).aemeasurable measurableSet_Ioo).mp
      ((hVl n).map_eq ▸ ae_mem_Ioo_betaMeasure 1 c)
  let U : ℕ → Ω → ℝ := fun j ω ↦ 1 - V j ω
  have hU_ind : iIndepFun U P := hVi.comp (fun _ x ↦ 1 - x) (fun _ ↦ by fun_prop)
  have hU_law (j : ℕ) : HasLaw (U j) (betaMeasure c 1) P := (hVl j).one_sub_betaMeasure
  have hU_meas (j : ℕ) : AEStronglyMeasurable (U j) P :=
    (hU_law j).aemeasurable.aestronglyMeasurable
  have hU_int (j : ℕ) : ∫ ω, U j ω ∂P = c / (c + 1) := by
    simpa [Function.comp_def] using
      (hU_law j).integral_comp (aestronglyMeasurable_id (μ := betaMeasure c 1))
        |>.trans (integral_id_betaMeasure hc one_pos)
  let R : ℕ → Ω → ℝ := fun N ω ↦ ∏ j ∈ Finset.range N, U j ω
  have hR_int (N : ℕ) : ∫ ω, R N ω ∂P = (c / (c + 1)) ^ N := by
    rw [show (fun ω ↦ R N ω) = fun ω ↦ ∏ j : Finset.range N, U j ω from
        funext fun ω ↦ (Finset.prod_coe_sort (Finset.range N) fun j ↦ U j ω).symm,
      (hU_ind.precomp Subtype.val_injective).integral_fun_prod_eq_prod_integral fun j ↦ hU_meas j]
    simp [hU_int, div_pow]
  have hR_meas (N : ℕ) : AEStronglyMeasurable (R N) P :=
    Finset.aestronglyMeasurable_fun_prod (Finset.range N) fun j _ ↦ hU_meas j
  let Rlim : Ω → ℝ := fun ω ↦ ⨅ N : ℕ, R N ω
  have h_anti : ∀ᵐ ω ∂P, Antitone (fun N ↦ R N ω) ∧ ∀ N, R N ω ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hmem] with ω hω
    have hU01 (j : ℕ) : U j ω ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr (hω j).2, sub_lt_self 1 (hω j).1⟩
    have h01 (N : ℕ) : R N ω ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun j _ ↦ (hU01 j).1.le,
        Finset.prod_le_one₀ (fun j _ ↦ (hU01 j).1.le) fun j _ ↦ (hU01 j).2.le⟩
    refine ⟨antitone_nat_of_succ_le fun N ↦ ?_, h01⟩
    change (∏ j ∈ Finset.range (N + 1), U j ω) ≤ R N ω
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (h01 N).1 (hU01 N).2.le
  have h_tendsto : ∀ᵐ ω ∂P, Tendsto (fun N ↦ R N ω) atTop (nhds (Rlim ω)) :=
    h_anti.mono fun _ ⟨hanti, h01⟩ ↦
      tendsto_atTop_ciInf hanti ⟨0, forall_mem_range.mpr fun N ↦ (h01 N).1⟩
  have h_int_tendsto : Tendsto (fun N ↦ ∫ ω, R N ω ∂P) atTop (nhds (∫ ω, Rlim ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hR_meas (integrable_const 1)
      (fun N ↦ h_anti.mono fun _ ⟨_, h01⟩ ↦ (Real.norm_of_nonneg (h01 N).1).trans_le (h01 N).2)
      h_tendsto
  have h_geom : Tendsto (fun N ↦ ∫ ω, R N ω ∂P) atTop (nhds 0) := by
    simp_rw [hR_int]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by linarith)).mpr (by linarith))
  have hRlim_int : Integrable Rlim P := Integrable.of_bound
    (aestronglyMeasurable_of_tendsto_ae atTop hR_meas h_tendsto) 1 <|
    h_anti.mono fun _ ⟨_, h01⟩ ↦ by
      rw [Real.norm_of_nonneg (le_ciInf fun N ↦ (h01 N).1)]
      exact ciInf_le_of_le ⟨0, forall_mem_range.mpr fun N ↦ (h01 N).1⟩ 0 (h01 0).2
  have hRlim_ae : Rlim =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (h_anti.mono fun _ ⟨_, h01⟩ ↦ le_ciInf fun N ↦ (h01 N).1)
      hRlim_int).mp (tendsto_nhds_unique h_int_tendsto h_geom)
  filter_upwards [h_tendsto, hRlim_ae] with ω hω h0
  exact (show Rlim ω = 0 from h0) ▸ hω

/-- **Almost-sure unit weight sum (`HasSum` form).** Under mutually independent `Beta(1, c)` stick
proportions (`0 < c`), the Sethuraman weights sum to `1` (`HasSum _ 1`) almost surely. -/
theorem ae_hasSum_sethuramanWeight_eq_one [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    {V : ℕ → Ω → ℝ} (hVi : iIndepFun V P) (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 c) P) :
    ∀ᵐ ω ∂P, HasSum (fun n ↦ sethuramanWeight (fun j ↦ V j ω) n) 1 := by
  filter_upwards [ae_all_iff.mpr fun n ↦ (ae_map_iff (hVl n).aemeasurable measurableSet_Ioo).mp
      ((hVl n).map_eq ▸ ae_mem_Ioo_betaMeasure 1 c),
    ae_tendsto_prod_one_sub_zero hc hVi hVl] with ω hω hrem
  refine hasSum_iff_tendsto_nat_of_nonneg
    (sethuramanWeight_nonneg fun k ↦ ⟨(hω k).1.le, (hω k).2.le⟩) 1 |>.mpr ?_
  simp_rw [sum_sethuramanWeight_range]; simpa using tendsto_const_nhds.sub hrem

/-- **Almost-sure unit weight sum (`tsum` form).** Under mutually independent `Beta(1, c)` stick
proportions (`0 < c`), the Sethuraman weights are almost surely summable with `tsum = 1`. -/
theorem ae_tsum_sethuramanWeight_eq_one [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    {V : ℕ → Ω → ℝ} (hVi : iIndepFun V P) (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 c) P) :
    ∀ᵐ ω ∂P, Summable (fun n ↦ sethuramanWeight (fun j ↦ V j ω) n) ∧
      (∑' n, sethuramanWeight (fun j ↦ V j ω) n) = 1 :=
  (ae_hasSum_sethuramanWeight_eq_one hc hVi hVl).mono fun _ h ↦ ⟨h.summable, h.tsum_eq⟩

/-- **Almost-sure probability-measure property of `sethuramanMeasure`.** Under mutually independent
`Beta(1, c)` stick proportions (`0 < c`) and any sequence `θ : ℕ → Ω → X`, almost every
realization `sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω)` is a probability measure on `X`. -/
theorem ae_isProbabilityMeasure_sethuramanMeasure [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    {V : ℕ → Ω → ℝ} (hVi : iIndepFun V P)
    (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 c) P) (θ : ℕ → Ω → X) :
    ∀ᵐ ω ∂P, IsProbabilityMeasure (sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω)) := by
  filter_upwards [ae_all_iff.mpr fun n ↦ (ae_map_iff (hVl n).aemeasurable measurableSet_Ioo).mp
      ((hVl n).map_eq ▸ ae_mem_Ioo_betaMeasure 1 c),
    ae_tsum_sethuramanWeight_eq_one hc hVi hVl] with ω hω ⟨hsum, htsum⟩
  refine ⟨?_⟩
  rw [sethuramanMeasure_apply _ _ MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (sethuramanWeight_nonneg fun k ↦ ⟨(hω k).1.le, (hω k).2.le⟩) hsum, htsum, ENNReal.ofReal_one]

end AlmostSureMass
end ProbabilityTheory

/-! ### Categorical--Beta--Dirichlet simplex mixture invariance -/

namespace TauCeti.Probability
section CategoricalMixture

private lemma isProbabilityMeasure_categoricalSimplex {k : ℕ} [NeZero k] {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) :
    IsProbabilityMeasure (∑ j : Fin k, ENNReal.ofReal (a j / ∑ i, a i) • Measure.dirac j) := by
  have hc : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  refine ⟨?_⟩
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [show ∀ j : Fin k, (ENNReal.ofReal (a j / ∑ i, a i) • Measure.dirac j) univ =
      ENNReal.ofReal (a j / ∑ i, a i) from fun _ ↦ by simp]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (ha j).le hc.le,
    ← Finset.sum_div, div_self hc.ne', ENNReal.ofReal_one]

private lemma measurable_uncurry_dirichletStickAdd {k : ℕ} :
    Measurable fun p : (ℝ × Fin k) × EuclideanSpace ℝ (Fin k) ↦
      dirichletStickAdd p.1.2 (p.1.1, p.2) := by
  rw [funext fun p : (ℝ × Fin k) × EuclideanSpace ℝ (Fin k) ↦
    dirichletStickAdd_def p.1.2 (p.1.1, p.2)]
  refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp
    (Measurable.of_eval fun i ↦ ?_)
  have hite : Measurable fun p : (ℝ × Fin k) × EuclideanSpace ℝ (Fin k) ↦
      (if i = p.1.2 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun measurable_const (measurable_snd.comp measurable_fst))
      measurable_const measurable_const
  have hcoord : Measurable fun p : (ℝ × Fin k) × EuclideanSpace ℝ (Fin k) ↦ p.2 i :=
    (EuclideanSpace.proj i).continuous.measurable.comp measurable_snd
  fun_prop

private lemma sum_dirichletChartPDF_add_single {k : ℕ} [NeZero k] {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (i₀ : Fin k) (x : {i // i ≠ i₀} → ℝ) :
    ∑ j : Fin k, ENNReal.ofReal (a j / ∑ i, a i) *
        dirichletChartPDF (fun i ↦ a i + if i = j then 1 else 0) i₀ x =
      dirichletChartPDF a i₀ x := by
  have hc : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  by_cases hx : x ∈ dirichletChartRegion i₀
  · have hpos (i : Fin k) : 0 < dirichletChart i₀ x i := dirichletChart_pos hx i
    have hterm (j : Fin k) :
        (a j / ∑ i, a i) * dirichletChartPDFReal (fun i ↦ a i + if i = j then 1 else 0) i₀ x =
          dirichletChart i₀ x j * dirichletChartPDFReal a i₀ x := by
      rw [dirichletChartPDFReal_of_mem _ hx, dirichletChartPDFReal_of_mem _ hx]
      have hGamma_num : Real.Gamma (∑ i, (a i + if i = j then 1 else 0)) =
          (∑ i, a i) * Real.Gamma (∑ i, a i) := by
        rw [show (∑ i, (a i + if i = j then 1 else 0)) = (∑ i, a i) + 1 by
          simp [Finset.sum_add_distrib], Real.Gamma_add_one hc.ne']
      have hGamma_den : (∏ i, Real.Gamma (a i + if i = j then 1 else 0)) =
          a j * ∏ i, Real.Gamma (a i) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Real.Gamma (a i + if i = j then 1 else 0))
              (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i ↦ Real.Gamma (a i)) (Finset.mem_univ j),
            ite_eq_left rfl, Real.Gamma_add_one (ha j).ne',
            Finset.prod_congr rfl fun i hi ↦ by
              rw [ite_eq_right (Finset.ne_of_mem_erase hi), add_zero]]
        ring
      have hprod_x :
          (∏ i : {i // i ≠ i₀}, x i ^ ((a i + if (i : Fin k) = j then 1 else 0) - 1)) *
            (1 - ∑ i : {i // i ≠ i₀}, x i) ^ ((a i₀ + if i₀ = j then 1 else 0) - 1) =
          dirichletChart i₀ x j *
            ((∏ i : {i // i ≠ i₀}, x i ^ (a i - 1)) *
              (1 - ∑ i : {i // i ≠ i₀}, x i) ^ (a i₀ - 1)) := by
        by_cases hj : j = i₀
        · subst hj
          have hrw : (∏ i : {i // i ≠ j}, x i ^ ((a i + if (i : Fin k) = j then 1 else 0) - 1)) =
              ∏ i : {i // i ≠ j}, x i ^ (a i - 1) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [ite_eq_right i.property, add_zero]
          rw [hrw, ite_eq_left rfl, ← dirichletChart_apply_self j x,
            show a j + 1 - 1 = 1 + (a j - 1) by ring, Real.rpow_add (hpos j), Real.rpow_one]; ring
        · let j' : {i // i ≠ i₀} := ⟨j, hj⟩
          rw [ite_eq_right (Ne.symm hj), add_zero,
            ← Finset.mul_prod_erase Finset.univ
              (fun i : {i // i ≠ i₀} ↦ x i ^ ((a i + if (i : Fin k) = j then 1 else 0) - 1))
              (Finset.mem_univ j'),
            ← Finset.mul_prod_erase Finset.univ
              (fun i : {i // i ≠ i₀} ↦ x i ^ (a i - 1)) (Finset.mem_univ j'),
            Finset.prod_congr rfl fun i hi ↦ by
              rw [ite_eq_right (fun h ↦ Finset.ne_of_mem_erase hi (Subtype.ext h)), add_zero],
            show (j' : Fin k) = j from rfl, ite_eq_left rfl, ← dirichletChart_apply_of_ne i₀ x hj,
            show a j + 1 - 1 = 1 + (a j - 1) by ring, Real.rpow_add (hpos j), Real.rpow_one]; ring
      have hGpos : ∏ i, Real.Gamma (a i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha i)).ne'
      have hscalar : (a j / ∑ i, a i) * ((∑ i, a i) * Real.Gamma (∑ i, a i) /
          (a j * ∏ i, Real.Gamma (a i))) = Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i) := by
        field_simp [(ha j).ne', hc.ne', hGpos]
      rw [hGamma_num, hGamma_den]
      linear_combination (norm := ring)
        ((∏ i : {i // i ≠ i₀}, x i ^ ((a i + if (i : Fin k) = j then 1 else 0) - 1)) *
          (1 - ∑ i : {i // i ≠ i₀}, x i) ^ ((a i₀ + if i₀ = j then 1 else 0) - 1)) * hscalar +
        (Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) * hprod_x
    rw [Finset.sum_congr rfl fun j _ ↦ by
        rw [dirichletChartPDF_eq_ofReal,
          ← ENNReal.ofReal_mul (div_nonneg (ha j).le hc.le), hterm j],
      ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        mul_nonneg (hpos j).le (dirichletChartPDFReal_nonneg ha i₀ x),
      ← Finset.sum_mul, sum_dirichletChart, one_mul, dirichletChartPDF_eq_ofReal]
  · simp [dirichletChartPDF_of_notMem _ hx]

/-- **Convex mixture identity for `dirichletMeasure`.** For `k ≥ 1` and strictly positive shape
parameters `a : Fin k → ℝ`, the `a / ∑ i, a i`-weighted convex combination of the single-count
posterior Dirichlet laws `dirichletMeasure (a + e_j)` equals `dirichletMeasure a`. -/
theorem sum_smul_dirichletMeasure_add_single {k : ℕ} [NeZero k] {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) :
    (∑ j : Fin k, ENNReal.ofReal (a j / ∑ i, a i) •
      dirichletMeasure (fun i ↦ a i + if i = j then 1 else 0)) = dirichletMeasure a := by
  ext B hB
  rw [FunLike.coe_sum, Finset.sum_apply,
    dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha (0 : Fin k),
    Measure.map_apply measurable_dirichletChart hB,
    withDensity_apply _ (measurable_dirichletChart hB)]
  have hlhs (j : Fin k) :
      (ENNReal.ofReal (a j / ∑ i, a i) •
        dirichletMeasure (fun i ↦ a i + if i = j then 1 else 0)) B =
      ∫⁻ x in dirichletChart (0 : Fin k) ⁻¹' B,
        ENNReal.ofReal (a j / ∑ i, a i) *
          dirichletChartPDF (fun i ↦ a i + if i = j then 1 else 0) 0 x := by
    have haj (i : Fin k) : 0 < a i + if i = j then 1 else 0 := by split_ifs <;> linarith [ha i]
    rw [smul_apply, smul_eq_mul,
      dirichletMeasure_eq_map_withDensity_dirichletChartPDF haj (0 : Fin k),
      Measure.map_apply measurable_dirichletChart hB,
      withDensity_apply _ (measurable_dirichletChart hB),
      ← lintegral_const_mul _ (measurable_dirichletChartPDF _ 0)]
  simp_rw [hlhs]
  rw [← lintegral_finsetSum _ fun j _ ↦ (measurable_dirichletChartPDF _ 0).const_mul _]
  simp_rw [sum_dirichletChartPDF_add_single ha 0]

/-- **Single-step categorical--Beta--Dirichlet contraction invariance.** On
`EuclideanSpace ℝ (Fin k)` (`k ≥ 1`, `∀ i, 0 < a i`), `dirichletMeasure a` is invariant under the
random affine contraction `((v, j), y) ↦ dirichletStickAdd j (v, y)` driven by
`(betaMeasure 1 (∑ i, a i)).prod (∑ j, ENNReal.ofReal (a j / ∑ i, a i) • δ_j)`. -/
theorem map_categorical_dirichletStickAdd {k : ℕ} [NeZero k] {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    (((betaMeasure 1 (∑ i, a i)).prod
        (∑ j : Fin k, ENNReal.ofReal (a j / ∑ i, a i) • Measure.dirac j)).prod
      (dirichletMeasure a)).map
        (fun p : (ℝ × Fin k) × EuclideanSpace ℝ (Fin k) ↦
          dirichletStickAdd p.1.2 (p.1.1, p.2)) = dirichletMeasure a := by
  let _ := isProbabilityMeasureBeta one_pos (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)
  let _ := isProbabilityMeasure_dirichletMeasure ha
  let _ := isProbabilityMeasure_categoricalSimplex ha
  ext B hB
  rw [Measure.map_apply measurable_uncurry_dirichletStickAdd hB,
    Measure.prod_apply (measurable_uncurry_dirichletStickAdd hB),
    lintegral_prod _
      (measurable_measure_prodMk_left (measurable_uncurry_dirichletStickAdd hB)).aemeasurable]
  have hinner (v : ℝ) :
      ∫⁻ j : Fin k, dirichletMeasure a
        (Prod.mk (v, j) ⁻¹' ((fun p : (ℝ × Fin k) × EuclideanSpace ℝ (Fin k) ↦
          dirichletStickAdd p.1.2 (p.1.1, p.2)) ⁻¹' B))
        ∂(∑ j : Fin k, ENNReal.ofReal (a j / ∑ i, a i) • Measure.dirac j) =
      ∑ j : Fin k, ENNReal.ofReal (a j / ∑ i, a i) *
        dirichletMeasure a (Prod.mk v ⁻¹' (dirichletStickAdd j ⁻¹' B)) := by
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul]; rfl
  rw [lintegral_congr hinner, lintegral_finsetSum _ fun j _ ↦
    (measurable_measure_prodMk_left (measurable_dirichletStickAdd j hB)).const_mul _]
  conv_rhs => rw [← sum_smul_dirichletMeasure_add_single ha, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_const_mul _
      (measurable_measure_prodMk_left (measurable_dirichletStickAdd j hB)),
    smul_apply, smul_eq_mul, ← map_dirichletStickAdd_prod_betaMeasure_dirichletMeasure ha j,
    Measure.map_apply (measurable_dirichletStickAdd j) hB,
    Measure.prod_apply (measurable_dirichletStickAdd j hB)]

end CategoricalMixture
end TauCeti.Probability

/-! ### Sethuraman's Stick-Breaking Theorem and Universal Existence -/

namespace ProbabilityTheory
section SethuramanTheorem

private lemma infinitePi_prod_infinitePi_map_zip {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : ℕ → Measure α) (ν : ℕ → Measure β)
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map (fun p n ↦ (p.1 n, p.2 n)) =
      Measure.infinitePi fun n ↦ (μ n).prod (ν n) := by
  let zipMap : (ℕ → α) × (ℕ → β) → (ℕ → α × β) := fun p n ↦ (p.1 n, p.2 n)
  have hzip_meas : Measurable zipMap := Measurable.of_eval fun n ↦
    ((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd)
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  change (((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map zipMap) ((s : Set ℕ).pi t) = _
  rw [show (s : Set ℕ).pi t = s.restrict ⁻¹' (Set.univ.pi fun i : s ↦ t i) by ext; simp,
    ← Measure.map_apply (Finset.measurable_restrict s) (.univ_pi fun i ↦ ht i.val i.property),
    Measure.map_map (Finset.measurable_restrict s) hzip_meas,
    show s.restrict ∘ zipMap = (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘
      Prod.map s.restrict s.restrict from rfl,
    ← Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm.measurable
      ((Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s)),
    ← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict,
    (measurePreserving_arrowProdEquivProdArrow α β s
      (fun i : s ↦ μ i) (fun i : s ↦ ν i)).symm.map_eq, Measure.pi_pi]
  exact s.prod_coe_sort fun i ↦ (μ i).prod (ν i) (t i)

private lemma map_shift_prod {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    (ρ : Measure γ) [IsProbabilityMeasure ρ] (μ : Measure δ) [IsProbabilityMeasure μ] :
    ((Measure.infinitePi (ι := ℕ) fun _ ↦ ρ).prod μ).map
        (fun p : (ℕ → γ) × δ ↦ (p.1 0, (fun m ↦ p.1 (m + 1), p.2))) =
      ρ.prod ((Measure.infinitePi (ι := ℕ) fun _ ↦ ρ).prod μ) := by
  let s0 : (ℕ → γ) → γ × (ℕ → γ) := fun w ↦ (w 0, fun m ↦ w (m + 1))
  have hs0 : Measurable s0 :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (m + 1))
  change ((Measure.infinitePi fun _ : ℕ ↦ ρ).prod μ).map
    (MeasurableEquiv.prodAssoc ∘ Prod.map s0 id) = _
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable (hs0.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hs0 measurable_id, Measure.map_id,
    TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ (fun _ ↦ ρ),
    Measure.prodAssoc_prod]

private def sethuramanStepZ {k : ℕ} (N : ℕ) (p : (ℕ → ℝ × Fin k) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
    (∑ n ∈ Finset.range N, sethuramanWeight (fun m ↦ (p.1 m).1) n *
        (if i = (p.1 n).2 then 1 else 0)) +
      (∏ n ∈ Finset.range N, (1 - (p.1 n).1)) * p.2 i

private lemma sethuramanStepZ_succ {k : ℕ} (N : ℕ)
    (p : (ℕ → ℝ × Fin k) × EuclideanSpace ℝ (Fin k)) :
    sethuramanStepZ (N + 1) p =
      dirichletStickAdd (p.1 0).2 ((p.1 0).1, sethuramanStepZ N (fun m ↦ p.1 (m + 1), p.2)) := by
  ext i
  change (∑ n ∈ Finset.range (N + 1), sethuramanWeight (fun m ↦ (p.1 m).1) n *
        (if i = (p.1 n).2 then 1 else 0)) +
      (∏ n ∈ Finset.range (N + 1), (1 - (p.1 n).1)) * p.2 i = _
  rw [dirichletStickAdd_apply, Finset.sum_range_succ', Finset.prod_range_succ',
    sethuramanWeight_zero,
    show (∑ n ∈ Finset.range N, sethuramanWeight (fun m ↦ (p.1 m).1) (n + 1) *
        (if i = (p.1 (n + 1)).2 then 1 else 0)) =
      (1 - (p.1 0).1) * ∑ n ∈ Finset.range N, sethuramanWeight (fun m ↦ (p.1 (m + 1)).1) n *
        (if i = (p.1 (n + 1)).2 then 1 else 0) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [sethuramanWeight_succ]; ring]
  change _ = (p.1 0).1 * (if i = (p.1 0).2 then 1 else 0) + (1 - (p.1 0).1) *
    ((∑ n ∈ Finset.range N, sethuramanWeight (fun m ↦ (p.1 (m + 1)).1) n *
        (if i = (p.1 (n + 1)).2 then 1 else 0)) +
      (∏ n ∈ Finset.range N, (1 - (p.1 (n + 1)).1)) * p.2 i)
  ring

private lemma measurable_sethuramanStepZ {k : ℕ} (N : ℕ) :
    Measurable (sethuramanStepZ (k := k) N) := by
  refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp
    (Measurable.of_eval fun i ↦ ?_)
  have hv (m : ℕ) : Measurable fun p : (ℕ → ℝ × Fin k) × EuclideanSpace ℝ (Fin k) ↦ (p.1 m).1 :=
    measurable_fst.comp ((measurable_pi_apply m).comp measurable_fst)
  exact (Finset.measurable_sum (Finset.range N) fun n _ ↦
    ((measurable_sethuramanWeight n).comp (Measurable.of_eval hv)).mul
      (Measurable.ite (measurableSet_eq_fun measurable_const
        (measurable_snd.comp ((measurable_pi_apply n).comp measurable_fst)))
        measurable_const measurable_const)).add
    ((Finset.measurable_prod (Finset.range N) fun m _ ↦ measurable_const.sub (hv m)).mul
      ((EuclideanSpace.proj i).continuous.measurable.comp measurable_snd))

private lemma hasLaw_sethuramanStepZ {k : ℕ} [NeZero k] {a : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    (N : ℕ) :
    let stepLaw := (betaMeasure 1 (∑ i, a i)).prod
      (∑ j : Fin k, ENNReal.ofReal (a j / ∑ i, a i) • Measure.dirac j)
    HasLaw (sethuramanStepZ N) (dirichletMeasure a)
      ((Measure.infinitePi (ι := ℕ) fun _ ↦ stepLaw).prod (dirichletMeasure a)) := by
  intro stepLaw
  let _ := isProbabilityMeasureBeta one_pos (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)
  let _ := isProbabilityMeasure_dirichletMeasure ha
  let _ := TauCeti.Probability.isProbabilityMeasure_categoricalSimplex ha
  refine ⟨(measurable_sethuramanStepZ N).aemeasurable, ?_⟩
  induction N with
  | zero =>
    rw [show sethuramanStepZ (k := k) 0 = Prod.snd by funext p; ext i; simp [sethuramanStepZ],
      Measure.map_snd_prod, measure_univ, one_smul]
  | succ N ih =>
    let shiftMap : (ℕ → ℝ × Fin k) × EuclideanSpace ℝ (Fin k) →
        (ℝ × Fin k) × ((ℕ → ℝ × Fin k) × EuclideanSpace ℝ (Fin k)) :=
      fun p ↦ (p.1 0, (fun m ↦ p.1 (m + 1), p.2))
    have hshift_meas : Measurable shiftMap :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk
        ((Measurable.of_eval fun m ↦ (measurable_pi_apply (m + 1)).comp measurable_fst).prodMk
          measurable_snd)
    rw [funext (sethuramanStepZ_succ N),
      show (fun p : (ℕ → ℝ × Fin k) × EuclideanSpace ℝ (Fin k) ↦
          dirichletStickAdd (p.1 0).2 ((p.1 0).1, sethuramanStepZ N (fun m ↦ p.1 (m + 1), p.2))) =
        (fun q : (ℝ × Fin k) × EuclideanSpace ℝ (Fin k) ↦ dirichletStickAdd q.1.2 (q.1.1, q.2)) ∘
          Prod.map id (sethuramanStepZ N) ∘ shiftMap from rfl,
      ← Measure.map_map TauCeti.Probability.measurable_uncurry_dirichletStickAdd
        ((measurable_id.prodMap (measurable_sethuramanStepZ N)).comp hshift_meas),
      ← Measure.map_map (measurable_id.prodMap (measurable_sethuramanStepZ N)) hshift_meas,
      map_shift_prod stepLaw (dirichletMeasure a),
      ← Measure.map_prod_map _ _ measurable_id (measurable_sethuramanStepZ N),
      Measure.map_id, ih]
    exact map_categorical_dirichletStickAdd ha

private lemma hasLaw_of_tendsto_ae_const_law {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] {Z : ℕ → Ω → E} {Y : Ω → E} {μ : Measure E}
    (hZ : ∀ N, HasLaw (Z N) μ P) (hY : AEMeasurable Y P)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun N ↦ Z N ω) atTop (nhds (Y ω))) : HasLaw Y μ P :=
  ⟨hY, (tendstoInDistribution_unique Z
    (tendstoInDistribution_of_ae_tendsto (fun N ↦ (hZ N).aemeasurable) hY htend)
    (tendstoInDistribution_of_identDistrib 0
      (fun N ↦ (hZ 0).identDistrib (hZ N)) (IdentDistrib.refl (hZ 0).aemeasurable))).trans
      (hZ 0).map_eq⟩

private lemma tendsto_sethuramanStepZ_eval {X : Type*} [MeasurableSpace X] {k : ℕ}
    {A : Fin k → Set X} (hA : ∀ i, MeasurableSet (A i)) {cellIdx : X → Fin k}
    (hcell_iff : ∀ x i, x ∈ A i ↔ cellIdx x = i) {v : ℕ → ℝ} (θ : ℕ → X)
    (hv : ∀ n, v n ∈ Ioo (0 : ℝ) 1) (hsum : Summable (sethuramanWeight v))
    (hrem : Tendsto (fun N ↦ ∏ n ∈ Finset.range N, (1 - v n)) atTop (nhds 0))
    (y : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun N ↦ sethuramanStepZ N (fun n ↦ (v n, cellIdx (θ n)), y)) atTop
      (nhds <| (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
        (sethuramanMeasure v θ).real (A i)) := by
  refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.tendsto _ |>.comp
    (tendsto_pi_nhds.mpr fun i ↦ ?_)
  have hnn (n : ℕ) : 0 ≤ sethuramanWeight v n :=
    sethuramanWeight_nonneg (fun m ↦ ⟨(hv m).1.le, (hv m).2.le⟩) n
  have hterm_nn (n : ℕ) : 0 ≤ sethuramanWeight v n * (if i = cellIdx (θ n) then 1 else 0) :=
    mul_nonneg (hnn n) (by split_ifs <;> norm_num)
  have hterm_sum :
      Summable (fun n ↦ sethuramanWeight v n * (if i = cellIdx (θ n) then 1 else 0)) :=
    hsum.of_nonneg_of_le hterm_nn fun n ↦ mul_le_of_le_one_right (hnn n) (by split_ifs <;> norm_num)
  have hreal_eq : (sethuramanMeasure v θ).real (A i) =
      ∑' n, sethuramanWeight v n * (if i = cellIdx (θ n) then 1 else 0) := by
    rw [measureReal_def, sethuramanMeasure_apply _ _ (hA i)]
    simp_rw [show ∀ n, ENNReal.ofReal (sethuramanWeight v n) * (A i).indicator 1 (θ n) =
        ENNReal.ofReal (sethuramanWeight v n * (if i = cellIdx (θ n) then 1 else 0)) from fun n ↦ by
      by_cases hij : i = cellIdx (θ n)
      · rw [ite_eq_left hij, indicator_of_mem ((hcell_iff _ _).mpr hij.symm), Pi.one_apply,
          mul_one, mul_one]
      · rw [ite_eq_right hij, indicator_of_notMem (fun hm ↦ hij ((hcell_iff _ _).mp hm).symm),
          mul_zero, mul_zero, ENNReal.ofReal_zero]]
    rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hterm_sum,
      ENNReal.toReal_ofReal (tsum_nonneg hterm_nn)]
  change Tendsto (fun N ↦ (∑ n ∈ Finset.range N, sethuramanWeight v n *
      (if i = cellIdx (θ n) then 1 else 0)) +
    (∏ n ∈ Finset.range N, (1 - v n)) * y i) atTop (nhds ((sethuramanMeasure v θ).real (A i)))
  rw [hreal_eq]
  simpa using hterm_sum.hasSum.tendsto_sum_nat.add (hrem.mul_const (y i))

private lemma hasLaw_partition_sethuramanMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {α : Measure X}
    (hα0 : α univ ≠ 0) (hαfin : α univ < ∞) {V : ℕ → Ω → ℝ} {θ : ℕ → Ω → X}
    (hVm : ∀ n, Measurable (V n)) (hθm : ∀ n, Measurable (θ n))
    (hVθ : IndepFun (fun ω n ↦ V n ω) (fun ω n ↦ θ n ω) P)
    (hVi : iIndepFun V P) (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 (α.real univ)) P)
    (hθi : iIndepFun θ P) (hθl : ∀ n, HasLaw (θ n) ((α univ)⁻¹ • α) P)
    {k : ℕ} [NeZero k] {A : Fin k → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (hu : (⋃ i, A i) = univ) (ha : ∀ i, 0 < α.real (A i)) :
    HasLaw (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
        (sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω)).real (A i))
      (dirichletMeasure fun i ↦ α.real (A i)) P := by
  classical
  have : IsFiniteMeasure α := ⟨hαfin⟩
  let a : Fin k → ℝ := fun i ↦ α.real (A i)
  have hsum_a : ∑ i, a i = α.real univ := by
    rw [← hu, measureReal_iUnion_fintype hd hA fun i ↦ measure_ne_top α (A i)]
  have hc_base : 0 < α.real univ := ENNReal.toReal_pos hα0 hαfin.ne
  have hc : 0 < ∑ i, a i := hsum_a.symm ▸ hc_base
  have : IsProbabilityMeasure (betaMeasure 1 (∑ i, a i)) := isProbabilityMeasureBeta one_pos hc
  have : IsProbabilityMeasure (dirichletMeasure a) := isProbabilityMeasure_dirichletMeasure ha
  let catLaw : Measure (Fin k) := ∑ j : Fin k, ENNReal.ofReal (a j / ∑ i, a i) • Measure.dirac j
  have : IsProbabilityMeasure catLaw :=
    TauCeti.Probability.isProbabilityMeasure_categoricalSimplex ha
  let cellIdx : X → Fin k := fun x ↦ (mem_iUnion.mp (hu.symm ▸ mem_univ x)).choose
  have hcell_mem (x : X) : x ∈ A (cellIdx x) :=
    (mem_iUnion.mp (hu.symm ▸ mem_univ x)).choose_spec
  have hcell_iff (x : X) (i : Fin k) : x ∈ A i ↔ cellIdx x = i :=
    ⟨fun hxi ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hd hne) (hcell_mem x) hxi,
      fun heq ↦ heq ▸ hcell_mem x⟩
  have hcell_meas : Measurable cellIdx := fun s _ ↦ by
    rw [show cellIdx ⁻¹' s = ⋃ i ∈ s, A i by
      ext x; simp only [mem_preimage, mem_iUnion]
      exact ⟨fun hx ↦ ⟨cellIdx x, hx, hcell_mem x⟩, fun ⟨i, hi, hxi⟩ ↦ (hcell_iff x i).mp hxi ▸ hi⟩]
    exact s.toFinite.measurableSet_biUnion fun i _ ↦ hA i
  let J : ℕ → Ω → Fin k := fun n ω ↦ cellIdx (θ n ω)
  have hJ_meas (n : ℕ) : Measurable (J n) := hcell_meas.comp (hθm n)
  have hJ_law (n : ℕ) : HasLaw (J n) catLaw P := by
    refine ⟨(hJ_meas n).aemeasurable, Measure.ext_of_singleton fun j ↦ ?_⟩
    rw [Measure.map_apply (hJ_meas n) (measurableSet_singleton j),
      show J n ⁻¹' {j} = θ n ⁻¹' A j by ext ω; simp [J, hcell_iff],
      ← Measure.map_apply (hθm n) (hA j), (hθl n).map_eq, smul_apply, smul_eq_mul,
      show catLaw {j} = ENNReal.ofReal (a j / ∑ i, a i) by
        simp only [catLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp),
          Measure.dirac_apply_of_mem (mem_singleton j), mul_one]]
    change (α univ)⁻¹ * α (A j) = ENNReal.ofReal (α.real (A j) / ∑ i, a i)
    rw [hsum_a, ENNReal.ofReal_div_of_pos hc_base, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal hαfin.ne, ENNReal.ofReal_toReal (measure_ne_top α (A j)),
      div_eq_mul_inv, mul_comm]
  have hVJ : IndepFun (fun ω n ↦ V n ω) (fun ω n ↦ J n ω) P :=
    hVθ.comp measurable_id (Measurable.of_eval fun n ↦ hcell_meas.comp (measurable_pi_apply n))
  let stepLaw := (betaMeasure 1 (∑ i, a i)).prod catLaw
  have hV_seq_law : HasLaw (fun ω n ↦ V n ω)
      (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 (∑ i, a i)) P := by
    have hVl' (n : ℕ) : HasLaw (V n) (betaMeasure 1 (∑ i, a i)) P := hsum_a.symm ▸ hVl n
    exact hVi.hasLaw_infinitePi hVl' (Measurable.of_eval hVm).aemeasurable
  have hJ_seq_law : HasLaw (fun ω n ↦ J n ω)
      (Measure.infinitePi fun _ : ℕ ↦ catLaw) P :=
    (hθi.comp (fun _ ↦ cellIdx) fun _ ↦ hcell_meas).hasLaw_infinitePi hJ_law
      (Measurable.of_eval hJ_meas).aemeasurable
  have hVJ_law : HasLaw (fun ω ↦ (fun n ↦ V n ω, fun n ↦ J n ω))
      ((Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 (∑ i, a i)).prod
        (Measure.infinitePi fun _ : ℕ ↦ catLaw)) P :=
    hVJ.hasLaw_prod hV_seq_law hJ_seq_law
  have hzip_law : HasLaw (fun p : (ℕ → ℝ) × (ℕ → Fin k) ↦ fun n ↦ (p.1 n, p.2 n))
      (Measure.infinitePi fun _ : ℕ ↦ stepLaw)
      ((Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 (∑ i, a i)).prod
        (Measure.infinitePi fun _ : ℕ ↦ catLaw)) :=
    ⟨(Measurable.of_eval fun n ↦
        ((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply n).comp measurable_snd)).aemeasurable,
      infinitePi_prod_infinitePi_map_zip
        (fun _ ↦ betaMeasure 1 (∑ i, a i)) (fun _ ↦ catLaw)⟩
  have hseq_law : HasLaw (fun ω n ↦ (V n ω, J n ω))
      (Measure.infinitePi fun _ : ℕ ↦ stepLaw) P :=
    hzip_law.comp hVJ_law
  let P_aug : Measure (Ω × EuclideanSpace ℝ (Fin k)) := P.prod (dirichletMeasure a)
  have haug_map : HasLaw (fun q : Ω × EuclideanSpace ℝ (Fin k) ↦ (fun n ↦ (V n q.1, J n q.1), q.2))
      ((Measure.infinitePi fun _ : ℕ ↦ stepLaw).prod (dirichletMeasure a)) P_aug :=
    ⟨((Measurable.of_eval fun n ↦ ((hVm n).comp measurable_fst).prodMk
        ((hJ_meas n).comp measurable_fst)).prodMk measurable_snd).aemeasurable, by
      change P_aug.map (Prod.map (fun ω n ↦ (V n ω, J n ω)) id) = _
      rw [← Measure.map_prod_map _ _ (Measurable.of_eval fun n ↦ (hVm n).prodMk (hJ_meas n))
        measurable_id, hseq_law.map_eq, Measure.map_id]⟩
  let evalVec : Ω → EuclideanSpace ℝ (Fin k) :=
    fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
      (sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω)).real (A i)
  have heval_meas : Measurable evalVec :=
    ((EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i ↦ ENNReal.measurable_toReal.comp (Measure.measurable_coe (hA i))))
      |>.comp (measurable_sethuramanMeasure.comp
        ((Measurable.of_eval hVm).prodMk (Measurable.of_eval hθm)))
  have h_ae_conv : ∀ᵐ q ∂P_aug, Tendsto
      (fun N ↦ sethuramanStepZ N (fun n ↦ (V n q.1, J n q.1), q.2)) atTop
      (nhds (evalVec q.1)) := by
    have hω_good : ∀ᵐ ω ∂P, (∀ n, V n ω ∈ Ioo (0 : ℝ) 1) ∧
        (Summable fun n ↦ sethuramanWeight (fun m ↦ V m ω) n) ∧
        Tendsto (fun N ↦ ∏ n ∈ Finset.range N, (1 - V n ω)) atTop (nhds 0) := by
      filter_upwards [ae_all_iff.mpr fun n ↦
          (ae_map_iff (hVl n).aemeasurable measurableSet_Ioo).mp
            ((hVl n).map_eq ▸ ae_mem_Ioo_betaMeasure 1 (α.real univ)),
        ae_tsum_sethuramanWeight_eq_one hc_base hVi hVl,
        ae_tendsto_prod_one_sub_zero hc_base hVi hVl] with ω h1 ⟨h2, _⟩ h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [(measurePreserving_fst (μ := P) (ν := dirichletMeasure a))
      |>.quasiMeasurePreserving.ae hω_good] with q ⟨h01, hsum, hrem⟩
    exact tendsto_sethuramanStepZ_eval hA hcell_iff (fun n ↦ θ n q.1) h01 hsum hrem q.2
  have haug_eval : HasLaw (fun q : Ω × EuclideanSpace ℝ (Fin k) ↦ evalVec q.1)
      (dirichletMeasure a) P_aug :=
    hasLaw_of_tendsto_ae_const_law (fun N ↦ (hasLaw_sethuramanStepZ ha N).comp haug_map)
      (heval_meas.comp measurable_fst).aemeasurable h_ae_conv
  change HasLaw evalVec (dirichletMeasure a) P
  refine ⟨heval_meas.aemeasurable, ?_⟩
  have hP_aug_fst : P_aug.map Prod.fst = P :=
    (measurePreserving_fst (μ := P) (ν := dirichletMeasure a)).map_eq
  rw [← hP_aug_fst, Measure.map_map heval_meas measurable_fst]
  exact haug_eval.map_eq

/-- **Sethuraman's Stick-Breaking Theorem.** On an arbitrary measurable space `(X, 𝒳)`, let `α` be a
finite nonzero measure, and let `V : ℕ → Ω → ℝ` and `θ : ℕ → Ω → X` be measurable sequences on a
probability space `(Ω, P)` such that the sequence `V` is independent of the sequence `θ`, the
coordinates `V n` are mutually independent with `V n ~ Beta(1, α.real Set.univ)`, and the
coordinates `θ n` are mutually independent with normalized base law `(α Set.univ)⁻¹ • α`. Then
`ω ↦ sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω)` is a Dirichlet process with base measure
`α` under `P`. -/
theorem isDirichletProcess_sethuramanMeasure {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Measure X}
    (hα0 : α univ ≠ 0) (hαfin : α univ < ∞) {V : ℕ → Ω → ℝ} {θ : ℕ → Ω → X}
    (hVm : ∀ n, Measurable (V n)) (hθm : ∀ n, Measurable (θ n))
    (hVθ : IndepFun (fun ω n ↦ V n ω) (fun ω n ↦ θ n ω) P)
    (hVi : iIndepFun V P) (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 (α.real univ)) P)
    (hθi : iIndepFun θ P) (hθl : ∀ n, HasLaw (θ n) ((α univ)⁻¹ • α) P) :
    IsDirichletProcess P
      (fun ω ↦ sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω)) α := by
  have hc : 0 < α.real univ := ENNReal.toReal_pos hα0 hαfin.ne
  have hm : Measurable fun ω ↦ sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω) :=
    measurable_sethuramanMeasure.comp
      ((Measurable.of_eval hVm).prodMk (Measurable.of_eval hθm))
  rw [isDirichletProcess_iff]
  refine ⟨inferInstance, hm, ⟨hα0, hαfin⟩,
    ae_isProbabilityMeasure_sethuramanMeasure hc hVi hVl θ, ?_, ?_⟩
  · intro B hB hαB
    have hnot_all : ∀ᵐ ω ∂P, ∀ n, θ n ω ∉ B := ae_all_iff.mpr fun n ↦ by
      rw [ae_iff, show {ω | ¬θ n ω ∉ B} = θ n ⁻¹' B by ext; simp,
        ← Measure.map_apply (hθm n) hB, (hθl n).map_eq, smul_apply, hαB, smul_zero]
    filter_upwards [hnot_all] with ω hω
    rw [sethuramanMeasure_apply _ _ hB, tsum_eq_zero_iff]; intro n; simp [hω n]
  · intro k _ A hA hd hu ha
    exact hasLaw_partition_sethuramanMeasure hα0 hαfin hVm hθm hVθ hVi hVl
      hθi hθl hA hd hu ha

/-- Canonical product probability law on `(ℕ → ℝ) × (ℕ → X)` driving Sethuraman's stick-breaking
construction for base measure `α`: the product of `Measure.infinitePi (fun _ ↦ betaMeasure 1 c)`
and `Measure.infinitePi (fun _ ↦ (α univ)⁻¹ • α)`. -/
def sethuramanSampleLaw {X : Type*} [MeasurableSpace X] (α : Measure X) :
    Measure ((ℕ → ℝ) × (ℕ → X)) :=
  (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 (α.real univ)).prod
    (Measure.infinitePi fun _ : ℕ ↦ (α univ)⁻¹ • α)

/-- Defining equation for `sethuramanSampleLaw`. -/
theorem sethuramanSampleLaw_def {X : Type*} [MeasurableSpace X] (α : Measure X) :
    sethuramanSampleLaw α = (Measure.infinitePi (ι := ℕ) fun _ ↦ betaMeasure 1 (α.real univ)).prod
      (Measure.infinitePi (ι := ℕ) fun _ ↦ (α univ)⁻¹ • α) := rfl

/-- For any finite nonzero measure `α`, `sethuramanSampleLaw α` is a probability measure. -/
theorem isProbabilityMeasure_sethuramanSampleLaw {X : Type*} [MeasurableSpace X] {α : Measure X}
    (hα0 : α univ ≠ 0) (hαfin : α univ < ∞) : IsProbabilityMeasure (sethuramanSampleLaw α) := by
  let _ : IsProbabilityMeasure (betaMeasure 1 (α.real univ)) :=
    isProbabilityMeasureBeta one_pos (ENNReal.toReal_pos hα0 hαfin.ne)
  let _ : IsProbabilityMeasure ((α univ)⁻¹ • α) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hα0 hαfin.ne]⟩
  rw [sethuramanSampleLaw_def]; infer_instance

private lemma sampleLaw_props {X : Type*} [MeasurableSpace X] {α : Measure X}
    (hα0 : α univ ≠ 0) (hαfin : α univ < ∞) : let P := sethuramanSampleLaw α
    IsProbabilityMeasure P ∧ IndepFun (Prod.fst : (ℕ → ℝ) × (ℕ → X) → ℕ → ℝ) Prod.snd P ∧
      iIndepFun (fun n (p : (ℕ → ℝ) × (ℕ → X)) ↦ p.1 n) P ∧
      (∀ n, HasLaw (fun p : (ℕ → ℝ) × (ℕ → X) ↦ p.1 n) (betaMeasure 1 (α.real univ)) P) ∧
      iIndepFun (fun n (p : (ℕ → ℝ) × (ℕ → X)) ↦ p.2 n) P ∧
      (∀ n, HasLaw (fun p : (ℕ → ℝ) × (ℕ → X) ↦ p.2 n) ((α univ)⁻¹ • α) P) := by
  intro P
  let _ : IsProbabilityMeasure (betaMeasure 1 (α.real univ)) :=
    isProbabilityMeasureBeta one_pos (ENNReal.toReal_pos hα0 hαfin.ne)
  let αBar : Measure X := (α univ)⁻¹ • α
  let _ : IsProbabilityMeasure αBar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hα0 hαfin.ne]⟩
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_sethuramanSampleLaw hα0 hαfin
  let μV : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 (α.real univ)
  let μθ : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ αBar
  have hfst : MeasurePreserving Prod.fst P μV :=
    ⟨measurable_fst, by simp [P, sethuramanSampleLaw_def, μV]⟩
  have hsnd : MeasurePreserving Prod.snd P μθ :=
    ⟨measurable_snd, by simp [P, sethuramanSampleLaw_def, μθ, αBar]⟩
  have hVl (n : ℕ) :
      HasLaw (fun p : (ℕ → ℝ) × (ℕ → X) ↦ p.1 n) (betaMeasure 1 (α.real univ)) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ betaMeasure 1 (α.real univ)) n).comp_hasLaw
      hfst.hasLaw
  have hθl (n : ℕ) : HasLaw (fun p : (ℕ → ℝ) × (ℕ → X) ↦ p.2 n) αBar P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ αBar) n).comp_hasLaw hsnd.hasLaw
  exact ⟨inferInstance, (indepFun_iff_hasLaw_prodMk_prod hfst.hasLaw hsnd.hasLaw).mpr
      ⟨measurable_id.aemeasurable, by simp [P, sethuramanSampleLaw_def, μV, μθ, αBar]⟩,
    (iIndepFun_iff_hasLaw_Pi_infinitePi hVl measurable_fst.aemeasurable).mpr hfst.hasLaw,
    hVl,
    (iIndepFun_iff_hasLaw_Pi_infinitePi hθl measurable_snd.aemeasurable).mpr hsnd.hasLaw,
    hθl⟩

/-- **Canonical Sethuraman Dirichlet Process Realization.** For any measurable space `(X, 𝒳)` and
finite nonzero measure `α : Measure X`, `(p : (ℕ → ℝ) × (ℕ → X)) ↦ sethuramanMeasure p.1 p.2` is a
Dirichlet process with base measure `α` under `sethuramanSampleLaw α`. -/
theorem isDirichletProcess_canonical_sethuramanMeasure {X : Type*} [MeasurableSpace X]
    {α : Measure X} (hα0 : α univ ≠ 0) (hαfin : α univ < ∞) :
    IsDirichletProcess (sethuramanSampleLaw α)
      (fun p : (ℕ → ℝ) × (ℕ → X) ↦ sethuramanMeasure p.1 p.2) α := by
  obtain ⟨hP, hVθ, hVi, hVl, hθi, hθl⟩ := sampleLaw_props hα0 hαfin
  let _ := hP
  exact isDirichletProcess_sethuramanMeasure hα0 hαfin
    (fun n ↦ (measurable_pi_apply n).comp measurable_fst)
    (fun n ↦ (measurable_pi_apply n).comp measurable_snd) hVθ hVi hVl hθi hθl

/-- **Universal Existence of Dirichlet Processes.** For every measurable space `(X, 𝒳)` and finite
nonzero measure `α : Measure X`, there exists a probability space `(Ω, P)` and `D ~ DP(α)` under `P`
such that every `D ω` is concentrated on a countable set `C ⊆ X` and `D ω` is almost surely a
probability measure. -/
theorem exists_isDirichletProcess.{u} {X : Type u} [MeasurableSpace X] {α : Measure X}
    (hα0 : α univ ≠ 0) (hαfin : α univ < ∞) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (D : Ω → Measure X),
      IsDirichletProcess P D α ∧
      (∀ ω, ∃ C : Set X, C.Countable ∧ ∀ B, MeasurableSet B → Disjoint B C → D ω B = 0) ∧
      (∀ᵐ ω ∂P, IsProbabilityMeasure (D ω)) := by
  have hDP := isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin
  exact ⟨(ℕ → ℝ) × (ℕ → X), inferInstance, sethuramanSampleLaw α,
    fun p ↦ sethuramanMeasure p.1 p.2, hDP, fun p ↦ ⟨Set.range p.2, Set.countable_range p.2,
      fun _ hB hdisj ↦ sethuramanMeasure_apply_eq_zero_of_disjoint_range p.1 p.2 hB hdisj⟩,
    hDP.ae_isProbabilityMeasure⟩

end SethuramanTheorem

/-! ### Ferguson's pure-atomicity dichotomy and explicit witnesses on `ℝ` -/

section FergusonDichotomy
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Ferguson's Pure-Atomicity Dichotomy, Part 1 (Deterministic Points).** Under atomless `α`
(`[NullSingletonClass α]`) on a measurable-singleton space, the Sethuraman realization assigns zero
mass to `{x}` almost surely for every fixed deterministic point `x : X`. -/
theorem ae_sethuramanMeasure_singleton_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {α : Measure X} [NullSingletonClass α] (hα0 : α univ ≠ 0) (hαfin : α univ < ∞)
    {V : ℕ → Ω → ℝ} {θ : ℕ → Ω → X}
    (hVm : ∀ n, Measurable (V n)) (hθm : ∀ n, Measurable (θ n))
    (hVθ : IndepFun (fun ω n ↦ V n ω) (fun ω n ↦ θ n ω) P)
    (hVi : iIndepFun V P) (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 (α.real univ)) P)
    (hθi : iIndepFun θ P) (hθl : ∀ n, HasLaw (θ n) ((α univ)⁻¹ • α) P) (x : X) :
    ∀ᵐ ω ∂P, sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω) {x} = 0 :=
  (isDirichletProcess_sethuramanMeasure hα0 hαfin hVm hθm hVθ hVi hVl
    hθi hθl).ae_apply_eq_zero (measurableSet_singleton x) (measure_singleton x)

/-- **Ferguson's Pure-Atomicity Dichotomy, Part 2 (Pure Atomic Random Support).** Under mutually
independent `Beta(1, c)` stick proportions (`0 < c`) on a space with measurable singletons, almost
surely `D ω` is a probability measure with full mass `1` on `Set.range (fun n ↦ θ n ω)` and
strictly positive atom mass `D ω {θ 0 ω} ≥ ENNReal.ofReal (V 0 ω) > 0`. -/
theorem ae_isProbabilityMeasure_and_pos_singleton_sethuramanMeasure
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) {V : ℕ → Ω → ℝ}
    (hVi : iIndepFun V P) (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 c) P) (θ : ℕ → Ω → X) :
    ∀ᵐ ω ∂P, IsProbabilityMeasure (sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω)) ∧
      sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω) (Set.range fun n ↦ θ n ω) = 1 ∧
      0 < V 0 ω ∧ ENNReal.ofReal (V 0 ω) ≤
        sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω) {θ 0 ω} := by
  filter_upwards [ae_isProbabilityMeasure_sethuramanMeasure hc hVi hVl θ,
    (ae_map_iff (hVl 0).aemeasurable measurableSet_Ioo).mp
      ((hVl 0).map_eq ▸ ae_mem_Ioo_betaMeasure 1 c)] with ω hprob h0
  let _ : IsProbabilityMeasure (sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω)) := hprob
  refine ⟨hprob, prob_compl_eq_zero_iff (Set.countable_range _).measurableSet |>.mp
    (sethuramanMeasure_compl_range_eq_zero _ _), h0.1, ?_⟩
  rw [sethuramanMeasure_apply _ _ (measurableSet_singleton _)]
  simpa using le_tsum (fun n ↦ ENNReal.ofReal (sethuramanWeight (fun m ↦ V m ω) n) *
    ({θ 0 ω} : Set X).indicator 1 (θ n ω)) 0

/-- Real-valued companion to `ae_isProbabilityMeasure_and_pos_singleton_sethuramanMeasure`: almost
surely `0 < V 0 ω ≤ (sethuramanMeasure (V · ω) (θ · ω)).real {θ 0 ω}`. -/
theorem ae_pos_real_singleton_sethuramanMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℝ} (hc : 0 < c) {V : ℕ → Ω → ℝ} (hVi : iIndepFun V P)
    (hVl : ∀ n, HasLaw (V n) (betaMeasure 1 c) P) (θ : ℕ → Ω → X) :
    ∀ᵐ ω ∂P, 0 < V 0 ω ∧
      V 0 ω ≤ (sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω)).real {θ 0 ω} := by
  filter_upwards [ae_isProbabilityMeasure_and_pos_singleton_sethuramanMeasure hc hVi hVl θ]
    with ω ⟨hprob, _, hpos, hle⟩
  let _ : IsProbabilityMeasure (sethuramanMeasure (fun n ↦ V n ω) (fun n ↦ θ n ω)) := hprob
  exact ⟨hpos, ENNReal.toReal_ofReal hpos.le ▸ ENNReal.toReal_mono (measure_ne_top _ _) hle⟩

end FergusonDichotomy

section Witnesses

/-- **Concrete `[Nontrivial]` diffuse witness on `ℝ`.** The canonical Sethuraman realization for
Lebesgue measure restricted to `[0, 1] ⊆ ℝ` is a Dirichlet process on `ℝ`. -/
theorem isDirichletProcess_canonical_restrict_Icc_volume :
    IsDirichletProcess (sethuramanSampleLaw ((volume : Measure ℝ).restrict (Icc 0 1)))
      (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ sethuramanMeasure p.1 p.2)
      ((volume : Measure ℝ).restrict (Icc 0 1)) := by
  have huniv : ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  exact isDirichletProcess_canonical_sethuramanMeasure (by simp [huniv]) (by simp [huniv])

/-- **Concrete Ferguson atomicity dichotomy witness on `[0, 1] ⊆ ℝ`.** Under the diffuse base
measure `volume.restrict (Icc 0 1)` on `ℝ`, every fixed point `x : ℝ` has zero random mass almost
surely, yet almost surely the realization is a purely atomic probability measure on `Set.range p.2`
with strictly positive random atom mass at `p.2 0`. -/
theorem ferguson_atomicity_dichotomy_restrict_Icc_volume :
    let α : Measure ℝ := volume.restrict (Icc 0 1)
    let P := sethuramanSampleLaw α
    (∀ x : ℝ, ∀ᵐ p ∂P, sethuramanMeasure p.1 p.2 {x} = 0) ∧
    (∀ᵐ p ∂P, IsProbabilityMeasure (sethuramanMeasure p.1 p.2) ∧
      sethuramanMeasure p.1 p.2 (Set.range p.2) = 1 ∧
      0 < p.1 0 ∧ ENNReal.ofReal (p.1 0) ≤ sethuramanMeasure p.1 p.2 {p.2 0}) := by
  intro α P
  have hDP := isDirichletProcess_canonical_restrict_Icc_volume
  obtain ⟨hP, _, hVi, hVl, _, _⟩ :=
    sampleLaw_props hDP.base_univ_ne_zero hDP.base_univ_lt_top
  let _ := hP
  exact ⟨fun x ↦ hDP.ae_apply_eq_zero (measurableSet_singleton x) (measure_singleton x),
    ae_isProbabilityMeasure_and_pos_singleton_sethuramanMeasure hDP.real_univ_pos hVi hVl
      fun n p ↦ p.2 n⟩

/-- **Explicit negative witness.** Degenerate zero stick proportions yield the zero measure, so
`sethuramanMeasure (fun _ ↦ 0) θ` is not a probability measure on any measurable space `X`. -/
theorem not_isProbabilityMeasure_sethuramanMeasure_zero {X : Type*} [MeasurableSpace X]
    (θ : ℕ → X) : ¬ IsProbabilityMeasure (sethuramanMeasure (fun _ ↦ 0) θ) := by
  rw [sethuramanMeasure_zero_weights]
  intro h; have h1 : (0 : Measure X) univ = 1 := h.measure_univ; simp at h1

end Witnesses
end ProbabilityTheory
