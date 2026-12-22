module

public import PaperLib.Probability.BranchingProcess.Martingale
public import PaperLib.Probability.BranchingProcess.HarrisSevastyanov

import PaperLib.Probability.Distributions.Scheffe
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Kesten–Stigum $L \log L$ Theorem

This module proves the Kesten–Stigum $L \log L$ theorem for Galton–Watson processes
`ProbabilityTheory.gwTreeMeasure` and `ProbabilityTheory.gwMartingale` under standard Lean axioms:

1. **$L \log L$ integrability and finite-mean martingale convergence**:
   - `ProbabilityTheory.hasFiniteOffspringMean_of_integrable_mul_log`: $L \log L$ integrability
     implies `HasFiniteOffspringMean`.
   - `ProbabilityTheory.ae_tendsto_gwMartingaleLimit_of_hasFiniteOffspringMean`,
     `ProbabilityTheory.ae_nonneg_gwMartingaleLimit_of_hasFiniteOffspringMean`,
     `ProbabilityTheory.integrable_gwMartingaleLimit_of_hasFiniteOffspringMean`, and
     `ProbabilityTheory.integral_gwMartingaleLimit_le_one_of_hasFiniteOffspringMean`: almost-sure
     convergence, nonnegativity, integrability, and unit upper bound for any finite-mean process.
2. **Kesten–Stigum $L^1$ theorem and survival–positivity equivalence**:
   - `ProbabilityTheory.integral_gwMartingaleLimit_eq_one_of_llogl` and
     `ProbabilityTheory.tendsto_eLpNorm_one_gwMartingaleLimit_of_llogl`: under $m(\mu) > 1$ and
     $\int k \log k\,\mathrm{d}\mu(k) < \infty$, $\mathbb{E}[W_\infty] = 1$ and $W_n \to W_\infty$
     in $L^1(\mathrm{GW}(\mu))$.
   - `ProbabilityTheory.gwTreeMeasure_real_gwMartingaleLimit_eq_zero_of_llogl`,
     `ProbabilityTheory.gwTreeMeasure_real_gwMartingaleLimit_pos_of_llogl`, and
     `ProbabilityTheory.ae_pos_gwMartingaleLimit_of_llogl`: $\{W_\infty = 0\}$ has probability
     $q_{\mathrm{ext}}(\mu)$ and $\{W_\infty > 0\}$ has probability $p_{\mathrm{surv}}(\mu)$
     (hence $W_\infty > 0$ a.s. when $\mu(\{0\}) = 0$).
3. **Nontrivial witnesses**: `ProbabilityTheory.exists_nontrivial_kestenStigum_witness`.

## Main declarations

- `ProbabilityTheory.hasFiniteOffspringMean_of_integrable_mul_log`
- `ProbabilityTheory.ae_tendsto_gwMartingaleLimit_of_hasFiniteOffspringMean`
- `ProbabilityTheory.ae_nonneg_gwMartingaleLimit_of_hasFiniteOffspringMean`
- `ProbabilityTheory.integrable_gwMartingaleLimit_of_hasFiniteOffspringMean`
- `ProbabilityTheory.integral_gwMartingaleLimit_le_one_of_hasFiniteOffspringMean`
- `ProbabilityTheory.integral_gwMartingaleLimit_eq_one_of_llogl`
- `ProbabilityTheory.tendsto_eLpNorm_one_gwMartingaleLimit_of_llogl`
- `ProbabilityTheory.gwTreeMeasure_real_gwMartingaleLimit_eq_zero_of_llogl`
- `ProbabilityTheory.gwTreeMeasure_real_gwMartingaleLimit_pos_of_llogl`
- `ProbabilityTheory.ae_pos_gwMartingaleLimit_of_llogl`
- `ProbabilityTheory.exists_nontrivial_kestenStigum_witness`

## References

* Rajat Subhra Hazra, Frank den Hollander, Nelly Litvak, Azadeh Parvaneh, *The friendship
  paradox for trees*, arXiv:2505.21774 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. $L \log L$ integrability and finite-mean martingale convergence -/

section FiniteMeanConvergence

/-- If `μ` is a probability measure on `ℕ` and `k ↦ (k : ℝ) * Real.log k` is `μ`-integrable,
then `μ` has finite offspring mean (`HasFiniteOffspringMean μ`). -/
theorem hasFiniteOffspringMean_of_integrable_mul_log (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ) :
    HasFiniteOffspringMean μ where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := by
    refine ((integrable_const (3 : ℝ)).add hlog.norm).mono' (by fun_prop)
      (Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
    change (k : ℝ) ≤ (3 : ℝ) + ‖(k : ℝ) * Real.log k‖
    by_cases hk : k < 3
    · have hk_le : (k : ℝ) ≤ 3 := by exact_mod_cast hk.le
      linarith [norm_nonneg ((k : ℝ) * Real.log k)]
    · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (not_lt.mp hk)
      have hexp : Real.exp 1 ≤ (k : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hlog1 : 1 ≤ Real.log (k : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
      have hmul : (k : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg k) hlog1
      exact hmul.trans ((le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]; exact le_add_of_nonneg_left (by norm_num)))

private lemma eLpNorm_one_gwMartingale_le_one (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hm : 0 < offspringMean μ) (n : ℕ) :
    eLpNorm (gwMartingale μ n) 1 (gwTreeMeasure μ) ≤ (1 : ℝ≥0) := by
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_gwMartingale μ n).aestronglyMeasurable]
  have hcongr : (fun ω ↦ ‖gwMartingale μ n ω‖ₑ) =
      fun ω ↦ ENNReal.ofReal (gwMartingale μ n ω) := funext fun ω ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (gwMartingale_nonneg μ n ω)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (integrable_gwMartingale μ n)
    (ae_of_all _ (gwMartingale_nonneg μ n)), integral_gwMartingale μ hm n, ENNReal.ofReal_one]
  rfl

/-- Almost-sure convergence `gwMartingale μ n ω → gwMartingaleLimit μ ω` for any finite-mean
Galton–Watson process with `0 < offspringMean μ`. -/
theorem ae_tendsto_gwMartingaleLimit_of_hasFiniteOffspringMean (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (hm : 0 < offspringMean μ) :
    ∀ᵐ ω ∂gwTreeMeasure μ, Tendsto (fun n ↦ gwMartingale μ n ω) atTop
      (𝓝 (gwMartingaleLimit μ ω)) :=
  (martingale_gwMartingale μ hm).submartingale.ae_tendsto_limitProcess
    ((iSup_le (eLpNorm_one_gwMartingale_le_one μ hm)).trans_lt ENNReal.coe_lt_top)

/-- Almost-sure nonnegativity `0 ≤ gwMartingaleLimit μ ω` for any finite-mean Galton–Watson
process with `0 < offspringMean μ`. -/
theorem ae_nonneg_gwMartingaleLimit_of_hasFiniteOffspringMean (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (hm : 0 < offspringMean μ) :
    ∀ᵐ ω ∂gwTreeMeasure μ, 0 ≤ gwMartingaleLimit μ ω := by
  filter_upwards [ae_tendsto_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm] with ω hω
  exact ge_of_tendsto hω (Eventually.of_forall fun n ↦ gwMartingale_nonneg μ n ω)

private lemma lintegral_ofReal_gwMartingaleLimit_le_one (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (hm : 0 < offspringMean μ) :
    ∫⁻ ω, ENNReal.ofReal (gwMartingaleLimit μ ω) ∂gwTreeMeasure μ ≤ 1 := by
  have hae := ae_tendsto_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm
  calc ∫⁻ ω, ENNReal.ofReal (gwMartingaleLimit μ ω) ∂gwTreeMeasure μ
      ≤ ∫⁻ ω, Filter.liminf (fun n ↦ ENNReal.ofReal (gwMartingale μ n ω)) atTop
          ∂gwTreeMeasure μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.ge
    _ ≤ Filter.liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (gwMartingale μ n ω) ∂gwTreeMeasure μ)
          atTop :=
        lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp (measurable_gwMartingale μ n)
    _ ≤ 1 := by
        refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gwMartingale μ n)
          (ae_of_all _ (gwMartingale_nonneg μ n)), integral_gwMartingale μ hm n, ENNReal.ofReal_one]

/-- Integrability of `gwMartingaleLimit μ` under `gwTreeMeasure μ` for any finite-mean
Galton–Watson process with `0 < offspringMean μ`. -/
theorem integrable_gwMartingaleLimit_of_hasFiniteOffspringMean (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (hm : 0 < offspringMean μ) :
    Integrable (gwMartingaleLimit μ) (gwTreeMeasure μ) := by
  refine ⟨(measurable_gwMartingaleLimit μ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hcongr : (fun ω ↦ ‖gwMartingaleLimit μ ω‖ₑ) =ᵐ[gwTreeMeasure μ]
      fun ω ↦ ENNReal.ofReal (gwMartingaleLimit μ ω) := by
    filter_upwards [ae_nonneg_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm] with ω hω
    rw [← ofReal_norm, Real.norm_of_nonneg hω]
  rw [lintegral_congr_ae hcongr]
  exact (lintegral_ofReal_gwMartingaleLimit_le_one μ hm).trans_lt ENNReal.one_lt_top

/-- Fatou upper bound `∫ ω, gwMartingaleLimit μ ω ∂gwTreeMeasure μ ≤ 1` for any finite-mean
Galton–Watson process with `0 < offspringMean μ`. -/
theorem integral_gwMartingaleLimit_le_one_of_hasFiniteOffspringMean (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (hm : 0 < offspringMean μ) :
    ∫ ω, gwMartingaleLimit μ ω ∂gwTreeMeasure μ ≤ 1 := by
  have hint := integrable_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm
  have hae := ae_nonneg_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm
  have hle := lintegral_ofReal_gwMartingaleLimit_le_one μ hm
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, ← ENNReal.ofReal_one] at hle
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle

end FiniteMeanConvergence

/-! ### 2. Depth-truncated tree measures and the Kesten–Stigum $L^1$ theorem -/

section KestenStigumL1

private def varEnvTreeMeasure (ν : ℕ → Measure ℕ) : Measure (List ℕ → ℕ) :=
  Measure.infinitePi (fun u : List ℕ ↦ ν u.length)

private def varEnvGenMeasure (ν : ℕ → Measure ℕ) (n : ℕ) : Measure ℕ :=
  (varEnvTreeMeasure ν).map (fun ω ↦ ulamHarrisGenSize ω n)

private lemma isProbabilityMeasure_varEnvTreeMeasure (ν : ℕ → Measure ℕ)
    (hν : ∀ k, IsProbabilityMeasure (ν k)) :
    IsProbabilityMeasure (varEnvTreeMeasure ν) := by
  have : ∀ u : List ℕ, IsProbabilityMeasure (ν u.length) := fun u ↦ hν u.length
  dsimp [varEnvTreeMeasure]; infer_instance

private lemma isProbabilityMeasure_varEnvGenMeasure (ν : ℕ → Measure ℕ)
    (hν : ∀ k, IsProbabilityMeasure (ν k)) (n : ℕ) :
    IsProbabilityMeasure (varEnvGenMeasure ν n) := by
  have := isProbabilityMeasure_varEnvTreeMeasure ν hν
  dsimp [varEnvGenMeasure]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_ulamHarrisGenSize n).aemeasurable).mpr inferInstance

private def rootSubtreeCons' (p : ℕ × (ℕ → List ℕ → ℕ)) : List ℕ → ℕ
  | [] => p.1 | i :: u => p.2 i u

private lemma measurable_rootSubtreeCons' : Measurable rootSubtreeCons' :=
  measurable_pi_iff.mpr fun
    | [] => measurable_fst
    | i :: w => (measurable_pi_apply w).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma map_rootSubtreeCons'_prod_infinitePi (ν : ℕ → Measure ℕ)
    (hν : ∀ k, IsProbabilityMeasure (ν k)) :
    ((ν 0).prod (Measure.infinitePi (fun _ : ℕ ↦ varEnvTreeMeasure (ν ∘ Nat.succ)))).map
        rootSubtreeCons' = varEnvTreeMeasure ν := by
  have h0 : IsProbabilityMeasure (ν 0) := hν 0
  have hsub : IsProbabilityMeasure (varEnvTreeMeasure (ν ∘ Nat.succ)) :=
    isProbabilityMeasure_varEnvTreeMeasure (ν ∘ Nat.succ) fun k ↦ hν (k + 1)
  have h_len : ∀ u : List ℕ, IsProbabilityMeasure (ν u.length) := fun u ↦ hν u.length
  dsimp [varEnvTreeMeasure]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  let sC : Finset (List ℕ) := s.erase []
  let I : Finset ℕ := sC.image (fun w ↦ w.headD 0)
  let J : ℕ → Finset (List ℕ) := fun i ↦ (sC.filter (fun w ↦ w.head? = some i)).image List.tail
  let S₀ : Set ℕ := if [] ∈ s then t [] else univ
  have hJ : ∀ {i u}, u ∈ J i ↔ i :: u ∈ sC := fun {i u} ↦ by
    simp only [J, Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, fun h ↦ ⟨i :: u, ⟨h, rfl⟩, rfl⟩⟩
    rintro ⟨w, ⟨hw, hh⟩, rfl⟩
    cases w with
    | nil => simp at hh
    | cons j v => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact hw
  have hpre : rootSubtreeCons' ⁻¹' pi (s : Set (List ℕ)) t =
      S₀ ×ˢ pi (I : Set ℕ) (fun i ↦ pi (J i : Set (List ℕ)) fun u ↦ t (i :: u)) := by
    ext ⟨k, g⟩; simp only [mem_preimage, Set.mem_pi, mem_prod, S₀]
    refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h [] h0, trivial],
      fun i _ u hu ↦ h (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))⟩, fun ⟨hk, hg⟩ w hw ↦ ?_⟩
    cases w with
    | nil => rw [Finset.mem_coe] at hw; simpa [hw, rootSubtreeCons'] using hk
    | cons i u =>
      have hw' : i :: u ∈ sC := Finset.mem_erase.mpr ⟨List.cons_ne_nil i u, hw⟩
      exact hg i (Finset.mem_image.mpr ⟨i :: u, hw', rfl⟩) u (hJ.mpr hw')
  have h_succ_len : ∀ u : List ℕ, IsProbabilityMeasure ((ν ∘ Nat.succ) u.length) :=
    fun u ↦ hν (u.length + 1)
  rw [Measure.map_apply measurable_rootSubtreeCons'
      (MeasurableSet.pi s.countable_toSet fun u hu ↦ ht u hu),
    hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ fun i _ ↦
      MeasurableSet.pi (J i).countable_toSet fun u hu ↦
        ht (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu)),
    Finset.prod_congr rfl fun i _ ↦
      Measure.infinitePi_pi (fun u : List ℕ ↦ ν (u.length + 1)) fun u hu ↦
        ht (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))]
  have hU : sC = I.biUnion fun i ↦ (J i).image (fun u ↦ i :: u) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_image, hJ]
    refine ⟨fun hw ↦ ?_, fun ⟨_, _, _, hu, hw⟩ ↦ hw ▸ hu⟩
    cases w with
    | nil => exact ((Finset.mem_erase.mp hw).1 rfl).elim
    | cons i u => exact ⟨i, Finset.mem_image.mpr ⟨i :: u, hw, rfl⟩, u, hw, rfl⟩
  have hD : PairwiseDisjoint (I : Set ℕ) fun i ↦ (J i).image (fun u ↦ i :: u) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w hwi hwj ↦ hij <| by
      rcases Finset.mem_image.mp hwi with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hwj with ⟨v, _, heq⟩; exact (List.cons.inj heq).1.symm
  rw [show (∏ i ∈ I, ∏ u ∈ J i, ν (u.length + 1) (t (i :: u))) =
      ∏ w ∈ sC, ν w.length (t w) by
    rw [hU, Finset.prod_biUnion hD]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_image fun _ _ _ _ h ↦ (List.cons.inj h).2]
    exact Finset.prod_congr rfl fun _ _ ↦ rfl]
  by_cases h0s : [] ∈ s
  · simpa [S₀, h0s, sC] using Finset.mul_prod_erase s (fun w ↦ ν w.length (t w)) h0s
  · simp [S₀, h0s, sC]

private lemma varEnvTreeMeasure_map_root_shift (ν : ℕ → Measure ℕ)
    (hν : ∀ k, IsProbabilityMeasure (ν k)) :
    (varEnvTreeMeasure ν).map (fun ω ↦ (ω [], fun i : ℕ ↦ ulamHarrisShift [i] ω)) =
      (ν 0).prod (Measure.infinitePi (fun _ : ℕ ↦ varEnvTreeMeasure (ν ∘ Nat.succ))) := by
  have hm : Measurable (fun ω : List ℕ → ℕ ↦ (ω [], fun i : ℕ ↦ ulamHarrisShift [i] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
  rw [← map_rootSubtreeCons'_prod_infinitePi ν hν, Measure.map_map hm measurable_rootSubtreeCons',
    show (fun ω : List ℕ → ℕ ↦ (ω [], fun i : ℕ ↦ ulamHarrisShift [i] ω)) ∘ rootSubtreeCons' = id
      from funext fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ funext fun _ ↦ rfl), Measure.map_id]

private lemma varEnvGenMeasure_zero (ν : ℕ → Measure ℕ)
    (hν : ∀ k, IsProbabilityMeasure (ν k)) :
    varEnvGenMeasure ν 0 = Measure.dirac 1 := by
  have := isProbabilityMeasure_varEnvTreeMeasure ν hν
  simp [varEnvGenMeasure, ulamHarrisGenSize_zero, Measure.map_const]

private lemma varEnvGenMeasure_succ (ν : ℕ → Measure ℕ)
    (hν : ∀ k, IsProbabilityMeasure (ν k)) (n : ℕ) :
    varEnvGenMeasure ν (n + 1) =
      compoundRandomSumMeasure (ν 0) (varEnvGenMeasure (ν ∘ Nat.succ) n) := by
  have := isProbabilityMeasure_varEnvTreeMeasure (ν ∘ Nat.succ) fun k ↦ hν (k + 1)
  have h1 : Measurable (fun ω : List ℕ → ℕ ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
  have h2 : Measurable (fun (g : ℕ → List ℕ → ℕ) (i : ℕ) ↦ ulamHarrisGenSize (g i) n) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_ulamHarrisGenSize n).comp (measurable_pi_apply i)
  have h3 : Measurable (fun z : ℕ × (ℕ → ℕ) ↦ ∑ i ∈ Finset.range z.1, z.2 i) :=
    measurable_from_prod_countable_right fun k ↦
      Finset.measurable_sum (Finset.range k) fun i _ ↦ measurable_pi_apply i
  dsimp [varEnvGenMeasure]
  rw [show (fun ω ↦ ulamHarrisGenSize ω (n + 1)) = (fun z : ℕ × (ℕ → ℕ) ↦
      ∑ i ∈ Finset.range z.1, z.2 i) ∘ (Prod.map id (fun g i ↦ ulamHarrisGenSize (g i) n) ∘
        fun ω ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω)) from
      funext fun ω ↦ ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift ω n,
    ← Measure.map_map h3 ((measurable_id.prodMap h2).comp h1),
    ← Measure.map_map (measurable_id.prodMap h2) h1, varEnvTreeMeasure_map_root_shift ν hν,
    ← Measure.map_prod_map (ν 0) _ measurable_id h2, Measure.map_id,
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ varEnvTreeMeasure (ν ∘ Nat.succ))
      (f := fun _ ω ↦ ulamHarrisGenSize ω n) (fun _ ↦ measurable_ulamHarrisGenSize n),
    Measure.map_sum_range_prod_infinitePi, compoundRandomSumMeasure_def]

private lemma integrable_natCast_of_sq {μ : Measure ℕ}
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
  h2.mono' (by fun_prop) (Eventually.of_forall fun k ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr
      (show k ≤ k * k by cases k <;> simp [Nat.mul_succ]))

private lemma integrable_sq_varEnvGenMeasure (ν : ℕ → Measure ℕ)
    (hν : ∀ k, IsProbabilityMeasure (ν k))
    (h2 : ∀ k, Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) (ν k)) (n : ℕ) :
    Integrable (fun z : ℕ ↦ (z : ℝ) ^ 2) (varEnvGenMeasure ν n) := by
  induction n generalizing ν with
  | zero => rw [varEnvGenMeasure_zero ν hν]; exact integrable_dirac (by simp)
  | succ n ih =>
    have h0 : IsProbabilityMeasure (ν 0) := hν 0
    have hsub := isProbabilityMeasure_varEnvGenMeasure (ν ∘ Nat.succ) (fun k ↦ hν (k + 1)) n
    rw [varEnvGenMeasure_succ ν hν]
    exact integrable_sq_compoundRandomSumMeasure (ν 0) _ (h2 0)
      (ih (ν ∘ Nat.succ) (fun k ↦ hν (k + 1)) fun k ↦ h2 (k + 1))

private lemma hasFiniteOffspringMean_varEnvGenMeasure (ν : ℕ → Measure ℕ)
    (hν : ∀ k, IsProbabilityMeasure (ν k))
    (h2 : ∀ k, Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) (ν k)) (n : ℕ) :
    HasFiniteOffspringMean (varEnvGenMeasure ν n) :=
  ⟨isProbabilityMeasure_varEnvGenMeasure ν hν n,
    integrable_natCast_of_sq (integrable_sq_varEnvGenMeasure ν hν h2 n)⟩

private lemma offspringMean_varEnvGenMeasure (ν : ℕ → Measure ℕ)
    (hν : ∀ k, IsProbabilityMeasure (ν k))
    (h2 : ∀ k, Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) (ν k)) (n : ℕ) :
    offspringMean (varEnvGenMeasure ν n) = ∏ k ∈ Finset.range n, offspringMean (ν k) := by
  induction n generalizing ν with
  | zero => simp [varEnvGenMeasure_zero ν hν, offspringMean_dirac]
  | succ n ih =>
    have h0 : HasFiniteOffspringMean (ν 0) := ⟨hν 0, integrable_natCast_of_sq (h2 0)⟩
    have hn := hasFiniteOffspringMean_varEnvGenMeasure (ν ∘ Nat.succ)
      (fun k ↦ hν (k + 1)) (fun k ↦ h2 (k + 1)) n
    rw [varEnvGenMeasure_succ ν hν, offspringMean_compoundRandomSumMeasure,
      ih (ν ∘ Nat.succ) (fun k ↦ hν (k + 1)) (fun k ↦ h2 (k + 1)), Finset.prod_range_succ']
    exact mul_comm _ _

private lemma var_eq_integral_sq_sub {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ρ) :
    ∫ k : ℕ, ((k : ℝ) - offspringMean ρ) ^ 2 ∂ρ =
      (∫ k : ℕ, (k : ℝ) ^ 2 ∂ρ) - (offspringMean ρ) ^ 2 := by
  have h1 := integrable_natCast_of_sq h2
  have hsub : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * offspringMean ρ * (k : ℝ)) ρ :=
    h2.sub (h1.const_mul _)
  rw [show (fun k : ℕ ↦ ((k : ℝ) - offspringMean ρ) ^ 2) =
      fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * offspringMean ρ * (k : ℝ) + (offspringMean ρ) ^ 2 from
      funext fun k ↦ by ring,
    integral_add hsub (integrable_const _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul, ← offspringMean_def]
  ring

private lemma var_varEnvGenMeasure_div_pow_le (ν : ℕ → Measure ℕ)
    (hν : ∀ k, IsProbabilityMeasure (ν k))
    (h2 : ∀ k, Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) (ν k))
    {m : ℝ} (hm_pos : 0 < m) (hm_le : ∀ k, offspringMean (ν k) ≤ m) (n : ℕ) :
    (∫ z : ℕ, ((z : ℝ) - offspringMean (varEnvGenMeasure ν n)) ^ 2 ∂varEnvGenMeasure ν n) /
        m ^ (2 * n) ≤
      m⁻¹ ^ 2 * ∑ k ∈ Finset.range n, m⁻¹ ^ k * ∫ x : ℕ, (x : ℝ) ^ 2 ∂(ν k) := by
  induction n generalizing ν with
  | zero => simp [varEnvGenMeasure_zero ν hν, offspringMean_dirac]
  | succ n ih =>
    let ν' := ν ∘ Nat.succ
    let η := varEnvGenMeasure ν' n
    let ρ := ν 0
    let ξ := varEnvGenMeasure ν (n + 1)
    have hν' : ∀ k, IsProbabilityMeasure (ν' k) := fun k ↦ hν (k + 1)
    have h2' : ∀ k, Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) (ν' k) := fun k ↦ h2 (k + 1)
    have hm_le' : ∀ k, offspringMean (ν' k) ≤ m := fun k ↦ hm_le (k + 1)
    have hρ_prob : IsProbabilityMeasure ρ := hν 0
    have hη_prob := isProbabilityMeasure_varEnvGenMeasure ν' hν' n
    have hη2 := integrable_sq_varEnvGenMeasure ν' hν' h2' n
    have hξ_prob := isProbabilityMeasure_varEnvGenMeasure ν hν (n + 1)
    have hξ2 := integrable_sq_varEnvGenMeasure ν hν h2 (n + 1)
    have hρ0 : HasFiniteOffspringMean ρ := ⟨hρ_prob, integrable_natCast_of_sq (h2 0)⟩
    have hη0 := hasFiniteOffspringMean_varEnvGenMeasure ν' hν' h2' n
    have hξ_eq : ξ = compoundRandomSumMeasure ρ η := varEnvGenMeasure_succ ν hν n
    have hmξ : offspringMean ξ = offspringMean ρ * offspringMean η := by
      rw [hξ_eq]; exact offspringMean_compoundRandomSumMeasure ρ η
    have hsqξ : ∫ z : ℕ, (z : ℝ) ^ 2 ∂ξ =
        offspringMean ρ * (∫ z : ℕ, ((z : ℝ) - offspringMean η) ^ 2 ∂η) +
          (∫ x : ℕ, (x : ℝ) ^ 2 ∂ρ) * (offspringMean η) ^ 2 := by
      rw [hξ_eq]; exact integral_sq_compoundRandomSumMeasure ρ η (h2 0) hη2
    have hvarξ : ∫ z : ℕ, ((z : ℝ) - offspringMean ξ) ^ 2 ∂ξ =
        offspringMean ρ * (∫ z : ℕ, ((z : ℝ) - offspringMean η) ^ 2 ∂η) +
          (∫ x : ℕ, ((x : ℝ) - offspringMean ρ) ^ 2 ∂ρ) * (offspringMean η) ^ 2 := by
      rw [var_eq_integral_sq_sub hξ2, var_eq_integral_sq_sub (h2 0), hsqξ, hmξ]
      ring
    have hmη_le : offspringMean η ≤ m ^ n := by
      rw [offspringMean_varEnvGenMeasure ν' hν' h2' n]
      calc ∏ k ∈ Finset.range n, offspringMean (ν' k)
          ≤ ∏ _ ∈ Finset.range n, m := Finset.prod_le_prod₀
            (fun k _ ↦ offspringMean_nonneg _) (fun k _ ↦ hm_le' k)
        _ = m ^ n := by simp
    have hη_sq_le : (offspringMean η) ^ 2 ≤ m ^ (2 * n) := by
      calc (offspringMean η) ^ 2 ≤ (m ^ n) ^ 2 :=
            pow_le_pow_left₀ (offspringMean_nonneg _) hmη_le 2
        _ = m ^ (2 * n) := by rw [← pow_mul, mul_comm]
    have hvarρ_le : ∫ x : ℕ, ((x : ℝ) - offspringMean ρ) ^ 2 ∂ρ ≤ ∫ x : ℕ, (x : ℝ) ^ 2 ∂ρ := by
      rw [var_eq_integral_sq_sub (h2 0)]
      exact sub_le_self _ (sq_nonneg _)
    have hvarη_nn : 0 ≤ ∫ z : ℕ, ((z : ℝ) - offspringMean η) ^ 2 ∂η :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnum_le : ∫ z : ℕ, ((z : ℝ) - offspringMean ξ) ^ 2 ∂ξ ≤
        m * (∫ z : ℕ, ((z : ℝ) - offspringMean η) ^ 2 ∂η) +
          (∫ x : ℕ, (x : ℝ) ^ 2 ∂ρ) * m ^ (2 * n) := by
      rw [hvarξ]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hm_le 0) hvarη_nn)
        (mul_le_mul hvarρ_le hη_sq_le (sq_nonneg _)
          (integral_nonneg fun _ ↦ sq_nonneg _))
    have hpow_split : m ^ (2 * (n + 1)) = m ^ 2 * m ^ (2 * n) := by
      rw [mul_add, mul_one, pow_add]; ring
    calc (∫ z : ℕ, ((z : ℝ) - offspringMean ξ) ^ 2 ∂ξ) / m ^ (2 * (n + 1))
        ≤ (m * (∫ z : ℕ, ((z : ℝ) - offspringMean η) ^ 2 ∂η) +
            (∫ x : ℕ, (x : ℝ) ^ 2 ∂ρ) * m ^ (2 * n)) / (m ^ 2 * m ^ (2 * n)) := by
          rw [hpow_split]
          exact div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = m⁻¹ * ((∫ z : ℕ, ((z : ℝ) - offspringMean η) ^ 2 ∂η) / m ^ (2 * n)) +
            m⁻¹ ^ 2 * (∫ x : ℕ, (x : ℝ) ^ 2 ∂ρ) := by
          have hm0 : m ≠ 0 := hm_pos.ne'
          field_simp [hm0]
      _ ≤ m⁻¹ * (m⁻¹ ^ 2 * ∑ k ∈ Finset.range n, m⁻¹ ^ k * ∫ x : ℕ, (x : ℝ) ^ 2 ∂(ν' k)) +
            m⁻¹ ^ 2 * (∫ x : ℕ, (x : ℝ) ^ 2 ∂ρ) := by
          gcongr
          exact ih ν' hν' h2' hm_le'
      _ = m⁻¹ ^ 2 * ∑ k ∈ Finset.range (n + 1), m⁻¹ ^ k * ∫ x : ℕ, (x : ℝ) ^ 2 ∂(ν k) := by
          rw [Finset.sum_range_succ', pow_zero, one_mul, mul_add]
          simp_rw [Finset.mul_sum]
          refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) rfl
          dsimp [ν', Function.comp_def]
          rw [pow_succ' m⁻¹ k]; ring

private def truncAtDepth (m : ℝ) (N : ℕ) (ω : List ℕ → ℕ) (u : List ℕ) : ℕ :=
  if (ω u : ℝ) ≤ m ^ (u.length + N) then ω u else 0

private def truncLaw (μ : Measure ℕ) (m : ℝ) (N k : ℕ) : Measure ℕ :=
  μ.map (fun x : ℕ ↦ if (x : ℝ) ≤ m ^ (k + N) then x else 0)

private lemma measurable_truncAtDepth (m : ℝ) (N : ℕ) : Measurable (truncAtDepth m N) :=
  measurable_pi_iff.mpr fun u ↦
    (measurable_of_countable (fun x : ℕ ↦ if (x : ℝ) ≤ m ^ (u.length + N) then x else 0)).comp
      (measurable_pi_apply u)

private lemma truncAtDepth_le (m : ℝ) (N : ℕ) (ω : List ℕ → ℕ) : truncAtDepth m N ω ≤ ω := by
  intro u; dsimp [truncAtDepth]; split_ifs; exacts [le_rfl, Nat.zero_le _]

private lemma gwTreeMeasure_map_truncAtDepth (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (m : ℝ) (N : ℕ) :
    (gwTreeMeasure μ).map (truncAtDepth m N) = varEnvTreeMeasure (truncLaw μ m N) := by
  rw [gwTreeMeasure_def, varEnvTreeMeasure]
  exact Measure.infinitePi_map_pi (fun _ : List ℕ ↦ μ)
    (f := fun u x ↦ if (x : ℝ) ≤ m ^ (u.length + N) then x else 0)
    (fun _ ↦ measurable_of_countable _)

private lemma isProbabilityMeasure_truncLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (m : ℝ) (N k : ℕ) : IsProbabilityMeasure (truncLaw μ m N k) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

private lemma integrable_sq_truncLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {m : ℝ} (_hm : 0 ≤ m) (N k : ℕ) :
    Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) (truncLaw μ m N k) := by
  let B : ℕ := Nat.floor (m ^ (k + N))
  have hIoi : truncLaw μ m N k (Ioi B) = 0 := by
    rw [truncLaw, Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
    have hempty : (fun x : ℕ ↦ if (x : ℝ) ≤ m ^ (k + N) then x else 0) ⁻¹' Ioi B = ∅ := by
      ext x; simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
      split_ifs with hx
      · exact Nat.le_floor hx
      · exact Nat.zero_le B
    rw [hempty, measure_empty]
  have hae : ∀ᵐ x : ℕ ∂truncLaw μ m N k, x ≤ B := by
    rw [ae_iff]; rwa [show {x : ℕ | ¬ x ≤ B} = Ioi B from by ext x; simp [mem_Ioi]]
  have : IsProbabilityMeasure (truncLaw μ m N k) := isProbabilityMeasure_truncLaw μ m N k
  refine Integrable.of_bound (by fun_prop) ((B : ℝ) ^ 2) ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) x]) (Nat.cast_le.mpr hx)

private lemma offspringMean_truncLaw_le (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (m : ℝ) (N k : ℕ) :
    offspringMean (truncLaw μ m N k) ≤ offspringMean μ := by
  rw [offspringMean_def, offspringMean_def, truncLaw,
    integral_map (measurable_of_countable _).aemeasurable measurable_from_top.aestronglyMeasurable]
  refine integral_mono ?_ (HasFiniteOffspringMean.integrable_natCast (μ := μ)) fun x ↦ ?_
  · refine (HasFiniteOffspringMean.integrable_natCast (μ := μ)).mono'
      measurable_from_top.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    split_ifs <;> simp
  · split_ifs <;> simp

private lemma summable_tailMean_truncLaw (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hm : 1 < offspringMean μ)
    (hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ) :
    Summable (fun j : ℕ ↦
      (offspringMean μ)⁻¹ *
        ∫ x : ℕ, (if (offspringMean μ) ^ j < (x : ℝ) then (x : ℝ) else 0) ∂μ) := by
  set m := offspringMean μ
  have hm_pos : 0 < m := by linarith
  have hlogm_pos : 0 < Real.log m := Real.log_pos hm
  let g : ℕ → ℕ → ℝ := fun j x ↦ if m ^ j < (x : ℝ) then (x : ℝ) else 0
  have hg_nn : ∀ j x, 0 ≤ g j x := fun j x ↦ by dsimp [g]; split_ifs <;> positivity
  have hg_int : ∀ j, Integrable (g j) μ := fun j ↦
    (HasFiniteOffspringMean.integrable_natCast (μ := μ)).mono'
      measurable_from_top.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hg_nn j x)]; dsimp [g]; split_ifs <;> simp)
  have hpt_le : ∀ x : ℕ,
      ∑' j : ℕ, ENNReal.ofReal (g j x) ≤
        ENNReal.ofReal ((Real.log m)⁻¹ * ((x : ℝ) * Real.log (x : ℝ)) + (x : ℝ)) := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx_ne
    · have h0 : ∀ j : ℕ, g j 0 = 0 := fun j ↦ by
        dsimp [g]; rw [ite_eq_right_iff]; intro hlt
        exact absurd hlt (not_lt.mpr (by simpa using pow_nonneg hm_pos.le j))
      simp [h0]
    · have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx_ne)
      have hx_ge1 : (1 : ℝ) ≤ x := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx_ne)
      have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg hx_ge1
      let K : ℕ := Nat.floor (Real.log (x : ℝ) / Real.log m) + 1
      have hsub : ∀ j : ℕ, K ≤ j → g j x = 0 := fun j hj ↦ by
        dsimp [g]; rw [ite_eq_right_iff]; intro hlt
        have hj_lt : (j : ℝ) < Real.log (x : ℝ) / Real.log m := by
          have hlog_lt := Real.log_lt_log (pow_pos hm_pos j) hlt
          rw [Real.log_pow] at hlog_lt
          exact (lt_div_iff₀ hlogm_pos).mpr hlog_lt
        have hj_lt_K : j < K := Nat.lt_succ_of_le (Nat.le_floor hj_lt.le)
        omega
      have hfin : ∑' j : ℕ, ENNReal.ofReal (g j x) =
          ∑ j ∈ Finset.range K, ENNReal.ofReal (g j x) :=
        tsum_eq_sum fun j hj ↦ by
          simp only [Finset.mem_range, not_lt] at hj; simp [hsub j hj]
      rw [hfin, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hg_nn j x)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∑ j ∈ Finset.range K, g j x
          ≤ ∑ _ ∈ Finset.range K, (x : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ by dsimp [g]; split_ifs <;> simp
        _ = (K : ℝ) * (x : ℝ) := by simp
        _ ≤ (Real.log (x : ℝ) / Real.log m + 1) * (x : ℝ) := by
            gcongr
            dsimp [K]
            push_cast
            have hfl : (Nat.floor (Real.log (x : ℝ) / Real.log m) : ℝ) ≤
                Real.log (x : ℝ) / Real.log m :=
              Nat.floor_le (div_nonneg hlogx_nn hlogm_pos.le)
            linarith
        _ = (Real.log m)⁻¹ * ((x : ℝ) * Real.log (x : ℝ)) + (x : ℝ) := by ring
  have htsum_ne_top :
      ∑' j : ℕ, ENNReal.ofReal (∫ x : ℕ, g j x ∂μ) ≠ ⊤ := by
    have heq : (fun j : ℕ ↦ ENNReal.ofReal (∫ x : ℕ, g j x ∂μ)) =
        fun j : ℕ ↦ ∫⁻ x : ℕ, ENNReal.ofReal (g j x) ∂μ := funext fun j ↦
      ofReal_integral_eq_lintegral_ofReal (hg_int j) (ae_of_all _ (hg_nn j))
    rw [heq, ← lintegral_tsum (f := fun j x ↦ ENNReal.ofReal (g j x))
      fun j ↦ (ENNReal.measurable_ofReal.comp measurable_from_top).aemeasurable]
    have hdom_int : Integrable (fun x : ℕ ↦
        (Real.log m)⁻¹ * ((x : ℝ) * Real.log (x : ℝ)) + (x : ℝ)) μ :=
      (hlog.const_mul _).add (HasFiniteOffspringMean.integrable_natCast (μ := μ))
    have hdom_nn : ∀ x : ℕ,
        0 ≤ (Real.log m)⁻¹ * ((x : ℝ) * Real.log (x : ℝ)) + (x : ℝ) := fun x ↦ by
      rcases eq_or_ne x 0 with rfl | hx_ne
      · simp
      · have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx_ne)
        have h1 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg hx1
        positivity
    have hle : ∫⁻ x : ℕ, ∑' j : ℕ, ENNReal.ofReal (g j x) ∂μ ≤
        ENNReal.ofReal (∫ x : ℕ, ((Real.log m)⁻¹ * ((x : ℝ) * Real.log (x : ℝ)) + (x : ℝ)) ∂μ) :=
      by
      rw [ofReal_integral_eq_lintegral_ofReal hdom_int (ae_of_all _ hdom_nn)]
      exact lintegral_mono hpt_le
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  let s : ℕ → ℝ≥0 := fun j ↦ ⟨∫ x : ℕ, g j x ∂μ, integral_nonneg (hg_nn j)⟩
  have htsum_coe : ∑' j : ℕ, (s j : ℝ≥0∞) ≠ ⊤ := by
    rwa [show (fun j : ℕ ↦ (s j : ℝ≥0∞)) = fun j ↦ ENNReal.ofReal (∫ x : ℕ, g j x ∂μ) from
      funext fun j ↦ (ENNReal.ofReal_eq_coe_nnreal (integral_nonneg (hg_nn j))).symm]
  have hs_sum : Summable s := ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_coe
  exact (NNReal.summable_coe.mpr hs_sum).mul_left m⁻¹

private lemma prod_one_sub_ge_one_sub_sum {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1)
    (n : ℕ) :
    1 - ∑ k ∈ Finset.range n, a k ≤ ∏ k ∈ Finset.range n, (1 - a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 : 0 ≤ 1 - a n := sub_nonneg.mpr (ha1 n)
    have h2 : 0 ≤ (∑ k ∈ Finset.range n, a k) * a n :=
      mul_nonneg (Finset.sum_nonneg fun k _ ↦ ha0 k) (ha0 n)
    have hmul := mul_le_mul_of_nonneg_right ih h1
    linarith

private lemma integral_sq_truncAtDepth_div_pow_le (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (hm : 1 < offspringMean μ) (N n : ℕ) :
    ∫ ω, ((ulamHarrisGenSize (truncAtDepth (offspringMean μ) N ω) n : ℝ) /
        (offspringMean μ) ^ n) ^ 2 ∂gwTreeMeasure μ ≤
      1 + (offspringMean μ) ^ N / (offspringMean μ - 1) := by
  set m := offspringMean μ
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  let ν := truncLaw μ m N
  have hν : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ isProbabilityMeasure_truncLaw μ m N k
  have h2ν : ∀ k, Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) (ν k) :=
    fun k ↦ integrable_sq_truncLaw μ hm_pos.le N k
  have hmν : ∀ k, offspringMean (ν k) ≤ m := fun k ↦ offspringMean_truncLaw_le μ m N k
  have hmeas_trunc : Measurable (fun ω ↦ ulamHarrisGenSize (truncAtDepth m N ω) n) :=
    (measurable_ulamHarrisGenSize n).comp (measurable_truncAtDepth m N)
  have hmap_Z : (gwTreeMeasure μ).map (fun ω ↦ ulamHarrisGenSize (truncAtDepth m N ω) n) =
      varEnvGenMeasure ν n := by
    dsimp [varEnvGenMeasure]
    rw [← gwTreeMeasure_map_truncAtDepth μ m N,
      Measure.map_map (measurable_ulamHarrisGenSize n) (measurable_truncAtDepth m N)]
    rfl
  have h2gen := integrable_sq_varEnvGenMeasure ν hν h2ν n
  have hlhs : ∫ ω, ((ulamHarrisGenSize (truncAtDepth m N ω) n : ℝ) / m ^ n) ^ 2 ∂gwTreeMeasure μ =
      (∫ z : ℕ, (z : ℝ) ^ 2 ∂varEnvGenMeasure ν n) / m ^ (2 * n) := by
    have hmap_int : ∫ z : ℕ, (z : ℝ) ^ 2 ∂varEnvGenMeasure ν n =
        ∫ ω, (ulamHarrisGenSize (truncAtDepth m N ω) n : ℝ) ^ 2 ∂gwTreeMeasure μ := by
      rw [← hmap_Z, integral_map hmeas_trunc.aemeasurable measurable_from_top.aestronglyMeasurable]
    simp_rw [div_pow, integral_div, ← hmap_int, ← pow_mul, mul_comm n 2]
  rw [hlhs]
  have hvar_prob := isProbabilityMeasure_varEnvGenMeasure ν hν n
  have hvar := var_varEnvGenMeasure_div_pow_le ν hν h2ν hm_pos hmν n
  rw [var_eq_integral_sq_sub h2gen] at hvar
  have hmξ_le : offspringMean (varEnvGenMeasure ν n) ≤ m ^ n := by
    rw [offspringMean_varEnvGenMeasure ν hν h2ν n]
    calc ∏ k ∈ Finset.range n, offspringMean (ν k)
        ≤ ∏ _ ∈ Finset.range n, m := Finset.prod_le_prod₀
          (fun k _ ↦ offspringMean_nonneg _) (fun k _ ↦ hmν k)
      _ = m ^ n := by simp
  have hmean_div : (offspringMean (varEnvGenMeasure ν n)) ^ 2 / m ^ (2 * n) ≤ 1 := by
    rw [div_le_one (pow_pos hm_pos (2 * n))]
    calc (offspringMean (varEnvGenMeasure ν n)) ^ 2 ≤ (m ^ n) ^ 2 :=
          pow_le_pow_left₀ (offspringMean_nonneg _) hmξ_le 2
      _ = m ^ (2 * n) := by rw [← pow_mul, mul_comm]
  have hsum_int :
      ∑ k ∈ Finset.range n, m⁻¹ ^ k * ∫ x : ℕ, (x : ℝ) ^ 2 ∂(ν k) =
        ∫ x : ℕ, (∑ k ∈ Finset.range n,
          m⁻¹ ^ k * if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) ^ 2 else 0) ∂μ := by
    have hterm : ∀ k : ℕ, ∫ x : ℕ, (x : ℝ) ^ 2 ∂(ν k) =
        ∫ x : ℕ, (if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) ^ 2 else 0) ∂μ := fun k ↦ by
      dsimp only [ν]
      rw [truncLaw, integral_map (measurable_of_countable _).aemeasurable
        measurable_from_top.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; split_ifs <;> simp
    have hint_k : ∀ k : ℕ,
        Integrable (fun x : ℕ ↦ m⁻¹ ^ k * if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) ^ 2 else 0) μ :=
      fun k ↦ by
        refine ((HasFiniteOffspringMean.integrable_natCast (μ := μ)).const_mul
          (m⁻¹ ^ k * m ^ (k + N))).mono' measurable_from_top.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        split_ifs with hx
        · calc m⁻¹ ^ k * (x : ℝ) ^ 2 = m⁻¹ ^ k * ((x : ℝ) * (x : ℝ)) := by ring
            _ ≤ m⁻¹ ^ k * (m ^ (k + N) * (x : ℝ)) := by gcongr
            _ = m⁻¹ ^ k * m ^ (k + N) * (x : ℝ) := by ring
        · rw [mul_zero]; positivity
    simp_rw [hterm, ← integral_const_mul]
    rw [← integral_finsetSum (Finset.range n) fun k _ ↦ hint_k k]
  have hpt : ∀ x : ℕ,
      (∑ k ∈ Finset.range n, m⁻¹ ^ k * if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) ^ 2 else 0) ≤
        (m ^ (N + 1) / (m - 1)) * (x : ℝ) := fun x ↦ by
    classical
    let S := (Finset.range n).filter (fun k ↦ (x : ℝ) ≤ m ^ (k + N))
    by_cases hS : S.Nonempty
    · let k₀ := S.min' hS
      have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS
      have hk₀_le : (x : ℝ) ≤ m ^ (k₀ + N) := (Finset.mem_filter.mp hk₀_mem).2
      have hx_div : (x : ℝ) * m⁻¹ ^ k₀ ≤ m ^ N := by
        rw [pow_add] at hk₀_le
        calc (x : ℝ) * m⁻¹ ^ k₀ ≤ (m ^ k₀ * m ^ N) * m⁻¹ ^ k₀ := by gcongr
          _ = m ^ N * (m ^ k₀ * m⁻¹ ^ k₀) := by ring
          _ = m ^ N := by rw [← mul_pow, mul_inv_cancel₀ hm_pos.ne', one_pow, mul_one]
      have hgeom : ∑ j ∈ Finset.range (n - k₀), m⁻¹ ^ j ≤ m / (m - 1) := by
        have hinv_lt : m⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm
        rw [geom_sum_eq hinv_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        refine (div_le_div_of_nonneg_right
          (sub_le_self 1 (pow_nonneg (inv_nonneg.mpr hm_pos.le) _))
          (sub_pos.mpr hinv_lt).le).trans_eq
          (by rw [show 1 - m⁻¹ = (m - 1) / m by field_simp [hm_pos.ne'], one_div_div])
      have hS_sub : S ⊆ (Finset.range (n - k₀)).image (fun j ↦ k₀ + j) := fun k hk ↦ by
        have hk_n : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have hk₀_k : k₀ ≤ k := Finset.min'_le S k hk
        exact Finset.mem_image.mpr ⟨k - k₀, Finset.mem_range.mpr (by omega), by omega⟩
      have hsum_S : ∑ k ∈ Finset.range n,
            (m⁻¹ ^ k * if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) ^ 2 else 0) =
          ∑ k ∈ S, m⁻¹ ^ k * (x : ℝ) ^ 2 := by
        dsimp only [S]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      calc ∑ k ∈ Finset.range n,
            (m⁻¹ ^ k * if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) ^ 2 else 0)
          = ∑ k ∈ S, m⁻¹ ^ k * (x : ℝ) ^ 2 := hsum_S
        _ ≤ ∑ k ∈ (Finset.range (n - k₀)).image (fun j ↦ k₀ + j), m⁻¹ ^ k * (x : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity
        _ = (x : ℝ) * ((x : ℝ) * m⁻¹ ^ k₀) * ∑ j ∈ Finset.range (n - k₀), m⁻¹ ^ j := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ add_left_cancel h, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add]; ring
        _ ≤ (x : ℝ) * m ^ N * (m / (m - 1)) := by gcongr
        _ = (m ^ (N + 1) / (m - 1)) * (x : ℝ) := by rw [pow_succ]; ring
    · have hzero : ∀ k ∈ Finset.range n,
          m⁻¹ ^ k * (if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) ^ 2 else 0) = 0 := fun k hk ↦ by
        have hnot : ¬ (x : ℝ) ≤ m ^ (k + N) := fun hx ↦ hS ⟨k, Finset.mem_filter.mpr ⟨hk, hx⟩⟩
        simp only [hnot, ↓reduceIte, mul_zero]
      rw [Finset.sum_eq_zero hzero]
      positivity
  have hsum_le : m⁻¹ ^ 2 * ∑ k ∈ Finset.range n, m⁻¹ ^ k * ∫ x : ℕ, (x : ℝ) ^ 2 ∂(ν k) ≤
      m ^ N / (m - 1) := by
    rw [hsum_int]
    have h_int_lhs : Integrable (fun x : ℕ ↦
        ∑ k ∈ Finset.range n, m⁻¹ ^ k * if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) ^ 2 else 0) μ :=
      integrable_finsetSum (Finset.range n) fun k _ ↦ by
        refine ((HasFiniteOffspringMean.integrable_natCast (μ := μ)).const_mul
          (m⁻¹ ^ k * m ^ (k + N))).mono' measurable_from_top.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        split_ifs with hx
        · calc m⁻¹ ^ k * (x : ℝ) ^ 2 = m⁻¹ ^ k * ((x : ℝ) * (x : ℝ)) := by ring
            _ ≤ m⁻¹ ^ k * (m ^ (k + N) * (x : ℝ)) := by gcongr
            _ = m⁻¹ ^ k * m ^ (k + N) * (x : ℝ) := by ring
        · rw [mul_zero]; positivity
    have h_mono := integral_mono h_int_lhs
      ((HasFiniteOffspringMean.integrable_natCast (μ := μ)).const_mul _) hpt
    rw [integral_const_mul, ← offspringMean_def] at h_mono
    calc m⁻¹ ^ 2 * ∫ x : ℕ, ∑ k ∈ Finset.range n,
            m⁻¹ ^ k * if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) ^ 2 else 0 ∂μ
        ≤ m⁻¹ ^ 2 * ((m ^ (N + 1) / (m - 1)) * m) := by gcongr
      _ = m ^ N / (m - 1) := by
          rw [pow_add, pow_one]
          field_simp [hm_pos.ne', hm1_pos.ne']
  have hsplit : (∫ z : ℕ, (z : ℝ) ^ 2 ∂varEnvGenMeasure ν n) / m ^ (2 * n) =
      ((∫ z : ℕ, (z : ℝ) ^ 2 ∂varEnvGenMeasure ν n) -
          (offspringMean (varEnvGenMeasure ν n)) ^ 2) / m ^ (2 * n) +
        (offspringMean (varEnvGenMeasure ν n)) ^ 2 / m ^ (2 * n) := by ring
  rw [hsplit]
  linarith [hvar.trans hsum_le, hmean_div]

/-- **Kesten–Stigum $L^1$ theorem (unit limit expectation)**: for any supercritical probability
measure `μ` on `ℕ` (`1 < offspringMean μ`) satisfying the $L \log L$ condition
`Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ`, the Galton–Watson martingale limit has unit
expectation: `∫ ω, gwMartingaleLimit μ ω ∂gwTreeMeasure μ = 1`. -/
theorem integral_gwMartingaleLimit_eq_one_of_llogl (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < offspringMean μ) (hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ) :
    ∫ ω, gwMartingaleLimit μ ω ∂gwTreeMeasure μ = 1 := by
  have hfin : HasFiniteOffspringMean μ := hasFiniteOffspringMean_of_integrable_mul_log μ hlog
  set m := offspringMean μ
  have hm_pos : 0 < m := by linarith
  have hupper := integral_gwMartingaleLimit_le_one_of_hasFiniteOffspringMean μ hm_pos
  have hae_lim := ae_tendsto_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm_pos
  have hae_nn := ae_nonneg_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm_pos
  have hW_int := integrable_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm_pos
  let r : ℕ → ℝ := fun j ↦
    m⁻¹ * ∫ x : ℕ, (if m ^ j < (x : ℝ) then (x : ℝ) else 0) ∂μ
  have hr_sum := summable_tailMean_truncLaw μ hm hlog
  have hr_ge : ∀ N n : ℕ, 1 - ∑' j : ℕ, r (j + N) ≤
      ∫ ω, (ulamHarrisGenSize (truncAtDepth m N ω) n : ℝ) / m ^ n ∂gwTreeMeasure μ := by
    intro N n
    let ν := truncLaw μ m N
    have hν : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ isProbabilityMeasure_truncLaw μ m N k
    have h2ν : ∀ k, Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) (ν k) :=
      fun k ↦ integrable_sq_truncLaw μ hm_pos.le N k
    have hmeas_trunc : Measurable (fun ω ↦ ulamHarrisGenSize (truncAtDepth m N ω) n) :=
      (measurable_ulamHarrisGenSize n).comp (measurable_truncAtDepth m N)
    have hmap_Z : (gwTreeMeasure μ).map (fun ω ↦ ulamHarrisGenSize (truncAtDepth m N ω) n) =
        varEnvGenMeasure ν n := by
      dsimp [varEnvGenMeasure]
      rw [← gwTreeMeasure_map_truncAtDepth μ m N,
        Measure.map_map (measurable_ulamHarrisGenSize n) (measurable_truncAtDepth m N)]
      rfl
    have hmean_eq :
        ∫ ω, (ulamHarrisGenSize (truncAtDepth m N ω) n : ℝ) / m ^ n ∂gwTreeMeasure μ =
          ∏ k ∈ Finset.range n, (1 - r (k + N)) := by
      rw [integral_div, ← integral_map hmeas_trunc.aemeasurable
          measurable_from_top.aestronglyMeasurable,
        hmap_Z, ← offspringMean_def, offspringMean_varEnvGenMeasure ν hν h2ν n,
        show m ^ n = ∏ _k ∈ Finset.range n, m by simp [Finset.prod_const],
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hsplit_k :
          offspringMean (ν k) = m - m * r (k + N) := by
        dsimp only [r, ν]
        rw [truncLaw, offspringMean_def,
          integral_map (measurable_of_countable _).aemeasurable
            measurable_from_top.aestronglyMeasurable,
          mul_inv_cancel_left₀ hm_pos.ne']
        have h_add :
            ∫ x : ℕ, (if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) else 0) ∂μ +
              ∫ x : ℕ, (if m ^ (k + N) < (x : ℝ) then (x : ℝ) else 0) ∂μ = m := by
          have hint1 : Integrable (fun x : ℕ ↦ if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) else 0) μ :=
            (HasFiniteOffspringMean.integrable_natCast (μ := μ)).mono'
              measurable_from_top.aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
                split_ifs <;> simp)
          have hint2 : Integrable (fun x : ℕ ↦ if m ^ (k + N) < (x : ℝ) then (x : ℝ) else 0) μ :=
            (HasFiniteOffspringMean.integrable_natCast (μ := μ)).mono'
              measurable_from_top.aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
                split_ifs <;> simp)
          have h_sum_eq :
              ∫ x : ℕ, ((if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) else 0) +
                if m ^ (k + N) < (x : ℝ) then (x : ℝ) else 0) ∂μ = ∫ x : ℕ, (x : ℝ) ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            by_cases hx : (x : ℝ) ≤ m ^ (k + N)
            · simp [hx, not_lt.mpr hx]
            · simp [hx, lt_of_not_ge hx]
          rw [← integral_add hint1 hint2, h_sum_eq, ← offspringMean_def]
        have hcast :
            ∫ x : ℕ, ((if (x : ℝ) ≤ m ^ (k + N) then x else 0 : ℕ) : ℝ) ∂μ =
              ∫ x : ℕ, (if (x : ℝ) ≤ m ^ (k + N) then (x : ℝ) else 0) ∂μ :=
          integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; split_ifs <;> simp)
        linarith
      rw [hsplit_k]; field_simp [hm_pos.ne']
    have hr0 : ∀ j, 0 ≤ r j := fun j ↦
      mul_nonneg (inv_nonneg.mpr hm_pos.le) (integral_nonneg fun x ↦ by split_ifs <;> positivity)
    have hr1 : ∀ j, r j ≤ 1 := fun j ↦ by
      dsimp [r]
      have hint_j : Integrable (fun x : ℕ ↦ if m ^ j < (x : ℝ) then (x : ℝ) else 0) μ :=
        (HasFiniteOffspringMean.integrable_natCast (μ := μ)).mono'
          measurable_from_top.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
            split_ifs <;> simp)
      have hle_m := integral_mono hint_j (HasFiniteOffspringMean.integrable_natCast (μ := μ))
        fun x ↦ by dsimp only; split_ifs <;> simp
      rw [← offspringMean_def] at hle_m
      calc m⁻¹ * ∫ x : ℕ, (if m ^ j < (x : ℝ) then (x : ℝ) else 0) ∂μ
          ≤ m⁻¹ * m := by gcongr
        _ = 1 := inv_mul_cancel₀ hm_pos.ne'
    rw [hmean_eq]
    have hprod := prod_one_sub_ge_one_sub_sum (fun k ↦ hr0 (k + N)) (fun k ↦ hr1 (k + N)) n
    have hsum_le_tsum : ∑ k ∈ Finset.range n, r (k + N) ≤ ∑' j : ℕ, r (j + N) := by
      have hsumm : Summable (fun j ↦ r (j + N)) := (summable_nat_add_iff N).mpr hr_sum
      exact hsumm.sum_le_tsum (Finset.range n) (fun k _ ↦ hr0 (k + N))
    linarith
  have hlower_N : ∀ N : ℕ,
      1 - ∑' j : ℕ, r (j + N) ≤ ∫ ω, gwMartingaleLimit μ ω ∂gwTreeMeasure μ := by
    intro N
    set C := 1 + m ^ N / (m - 1)
    have h_K : ∀ k : ℕ,
        1 - ∑' j : ℕ, r (j + N) - C / ((k : ℝ) + 1) ≤
          ∫ ω, gwMartingaleLimit μ ω ∂gwTreeMeasure μ := by
      intro k
      set K : ℝ := (k : ℝ) + 1
      have hK_pos : 0 < K := by positivity
      have hstep : ∀ n : ℕ,
          1 - ∑' j : ℕ, r (j + N) - C / K ≤
            ∫ ω, min (gwMartingale μ n ω) K ∂gwTreeMeasure μ := by
        intro n
        let Y : (List ℕ → ℕ) → ℝ := fun ω ↦
          (ulamHarrisGenSize (truncAtDepth m N ω) n : ℝ) / m ^ n
        have hY_meas : Measurable Y :=
          (measurable_from_top.comp ((measurable_ulamHarrisGenSize n).comp
            (measurable_truncAtDepth m N))).div_const _
        have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm_pos.le n)
        have hY_le_W : ∀ ω, Y ω ≤ gwMartingale μ n ω := fun ω ↦ by
          dsimp only [Y]; rw [gwMartingale_def]
          gcongr
          exact ulamHarrisGenSize_mono (truncAtDepth_le m N ω) n
        have hY_int : Integrable Y (gwTreeMeasure μ) :=
          (integrable_gwMartingale μ n).mono' hY_meas.aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (hY_nn ω)]
              exact hY_le_W ω)
        have hY_sq_int : Integrable (fun ω ↦ (Y ω) ^ 2) (gwTreeMeasure μ) := by
          have hmeas_trunc : Measurable (fun ω ↦ ulamHarrisGenSize (truncAtDepth m N ω) n) :=
            (measurable_ulamHarrisGenSize n).comp (measurable_truncAtDepth m N)
          have hmap_Z : (gwTreeMeasure μ).map (fun ω ↦ ulamHarrisGenSize (truncAtDepth m N ω) n) =
              varEnvGenMeasure (truncLaw μ m N) n := by
            dsimp [varEnvGenMeasure]
            rw [← gwTreeMeasure_map_truncAtDepth μ m N,
              Measure.map_map (measurable_ulamHarrisGenSize n) (measurable_truncAtDepth m N)]
            rfl
          have hν : ∀ j, IsProbabilityMeasure (truncLaw μ m N j) :=
            fun j ↦ isProbabilityMeasure_truncLaw μ m N j
          have h2gen := integrable_sq_varEnvGenMeasure (truncLaw μ m N) hν
            (fun j ↦ integrable_sq_truncLaw μ hm_pos.le N j) n
          have h2div : Integrable (fun z : ℕ ↦ ((z : ℝ) / m ^ n) ^ 2)
              (varEnvGenMeasure (truncLaw μ m N) n) := by
            simpa [div_pow] using h2gen.div_const _
          rw [← hmap_Z] at h2div
          exact (integrable_map_measure measurable_from_top.aestronglyMeasurable
            hmeas_trunc.aemeasurable).mp h2div
        have hmin_int : Integrable (fun ω ↦ min (Y ω) K) (gwTreeMeasure μ) :=
          Integrable.of_bound (hY_meas.min measurable_const).aestronglyMeasurable K
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (le_min (hY_nn ω) hK_pos.le)]
              exact min_le_right _ _)
        have hWmin_int : Integrable (fun ω ↦ min (gwMartingale μ n ω) K) (gwTreeMeasure μ) :=
          Integrable.of_bound
            ((measurable_gwMartingale μ n).min measurable_const).aestronglyMeasurable
            K (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (le_min (gwMartingale_nonneg μ n ω) hK_pos.le)]
              exact min_le_right _ _)
        have hpt_Y : ∀ ω, Y ω ≤ min (Y ω) K + (Y ω) ^ 2 / K := fun ω ↦ by
          by_cases hle : Y ω ≤ K
          · rw [min_eq_left hle]
            linarith [div_nonneg (sq_nonneg (Y ω)) hK_pos.le]
          · have hlt : K < Y ω := lt_of_not_ge hle
            have h1 : Y ω ≤ (Y ω) ^ 2 / K := by
              rw [le_div_iff₀ hK_pos, sq]
              exact mul_le_mul_of_nonneg_left hlt.le (hY_nn ω)
            linarith [le_min (hY_nn ω) hK_pos.le]
        have hsum_int : Integrable (fun ω ↦ min (Y ω) K + (Y ω) ^ 2 / K) (gwTreeMeasure μ) := by
          rw [← Pi.add_def]
          exact hmin_int.add (hY_sq_int.div_const K)
        have h_mono := integral_mono hY_int hsum_int hpt_Y
        have hr_n := hr_ge N n
        rw [integral_div] at hr_n
        rw [integral_add hmin_int (hY_sq_int.div_const K), integral_div, integral_div] at h_mono
        have hsq_bd := integral_sq_truncAtDepth_div_pow_le μ hm N n
        have hmin_le : ∫ ω, min (Y ω) K ∂gwTreeMeasure μ ≤
            ∫ ω, min (gwMartingale μ n ω) K ∂gwTreeMeasure μ :=
          integral_mono hmin_int hWmin_int fun ω ↦ min_le_min_right K (hY_le_W ω)
        have hdiv_le : (∫ ω, (Y ω) ^ 2 ∂gwTreeMeasure μ) / K ≤ C / K :=
          div_le_div_of_nonneg_right hsq_bd hK_pos.le
        linarith [hr_n]
      have htend_min : Tendsto (fun n ↦ ∫ ω, min (gwMartingale μ n ω) K ∂gwTreeMeasure μ)
          atTop (𝓝 (∫ ω, min (gwMartingaleLimit μ ω) K ∂gwTreeMeasure μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ K)
          (fun n ↦ ((measurable_gwMartingale μ n).min measurable_const).aestronglyMeasurable)
          (integrable_const K) (fun n ↦ Eventually.of_forall fun ω ↦ ?_) ?_
        · rw [Real.norm_of_nonneg (le_min (gwMartingale_nonneg μ n ω) hK_pos.le)]
          exact min_le_right _ _
        · filter_upwards [hae_lim] with ω hω
          exact hω.min tendsto_const_nhds
      have hle_min : 1 - ∑' j : ℕ, r (j + N) - C / K ≤
          ∫ ω, min (gwMartingaleLimit μ ω) K ∂gwTreeMeasure μ :=
        ge_of_tendsto htend_min (Eventually.of_forall fun n ↦ hstep n)
      have hmin_le_W : ∫ ω, min (gwMartingaleLimit μ ω) K ∂gwTreeMeasure μ ≤
          ∫ ω, gwMartingaleLimit μ ω ∂gwTreeMeasure μ := by
        have hWmin_int : Integrable (fun ω ↦ min (gwMartingaleLimit μ ω) K) (gwTreeMeasure μ) :=
          Integrable.of_bound
            ((measurable_gwMartingaleLimit μ).min measurable_const).aestronglyMeasurable
            K (by
              filter_upwards [hae_nn] with ω hω
              rw [Real.norm_of_nonneg (le_min hω hK_pos.le)]
              exact min_le_right _ _)
        exact integral_mono hWmin_int hW_int fun ω ↦ min_le_left _ _
      exact hle_min.trans hmin_le_W
    have hK_tend : Tendsto (fun k : ℕ ↦ 1 - ∑' j : ℕ, r (j + N) - C / ((k : ℝ) + 1))
        atTop (𝓝 (1 - ∑' j : ℕ, r (j + N))) := by
      have hdiv0 : Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hdiv0
    exact le_of_tendsto hK_tend (Eventually.of_forall h_K)
  have htail_tend : Tendsto (fun N : ℕ ↦ 1 - ∑' j : ℕ, r (j + N)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, r (j + N)) atTop (𝓝 0) := by
      have heq : (fun N : ℕ ↦ ∑' j : ℕ, r (j + N)) =
          fun N : ℕ ↦ (∑' j : ℕ, r j) - ∑ j ∈ Finset.range N, r j := funext fun N ↦ by
        rw [← hr_sum.sum_add_tsum_nat_add N]; ring
      rw [heq]
      change Tendsto (fun N : ℕ ↦ (∑' j : ℕ, r j) - ∑ j ∈ Finset.range N, r j) atTop (𝓝 0)
      have hr_sum' : Summable r := hr_sum
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' j : ℕ, r j)).sub hr_sum'.hasSum.tendsto_sum_nat
    simpa using tendsto_const_nhds.sub h0
  exact le_antisymm hupper (le_of_tendsto htail_tend (Eventually.of_forall hlower_N))

/-- $L^1$ convergence `eLpNorm (gwMartingale μ n - gwMartingaleLimit μ) 1 (gwTreeMeasure μ) → 0`
under the $L \log L$ condition (`1 < offspringMean μ`). -/
theorem tendsto_eLpNorm_one_gwMartingaleLimit_of_llogl (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < offspringMean μ) (hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ) :
    Tendsto (fun n ↦ eLpNorm (gwMartingale μ n - gwMartingaleLimit μ) 1 (gwTreeMeasure μ))
      atTop (𝓝 0) := by
  have hfin : HasFiniteOffspringMean μ := hasFiniteOffspringMean_of_integrable_mul_log μ hlog
  have hm_pos : 0 < offspringMean μ := by linarith
  have hL1 := MeasureTheory.tendsto_integral_abs_sub_of_tendsto_ae
    (integrable_gwMartingale μ)
    (integrable_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm_pos)
    (fun n ↦ ae_of_all _ (gwMartingale_nonneg μ n))
    (ae_nonneg_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm_pos)
    (ae_tendsto_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm_pos)
    (by
      rw [integral_gwMartingaleLimit_eq_one_of_llogl μ hm hlog]
      exact tendsto_const_nhds.congr fun n ↦ (integral_gwMartingale μ hm_pos n).symm)
  have heq : (fun n ↦ eLpNorm (gwMartingale μ n - gwMartingaleLimit μ) 1 (gwTreeMeasure μ)) =
      fun n ↦ ENNReal.ofReal (∫ ω, |gwMartingale μ n ω - gwMartingaleLimit μ ω| ∂gwTreeMeasure μ) :=
    funext fun n ↦ by
      have hm_sub : AEStronglyMeasurable (gwMartingale μ n - gwMartingaleLimit μ)
          (gwTreeMeasure μ) :=
        ((measurable_gwMartingale μ n).sub (measurable_gwMartingaleLimit μ)).aestronglyMeasurable
      have hint_sub : Integrable (fun ω ↦ |gwMartingale μ n ω - gwMartingaleLimit μ ω|)
          (gwTreeMeasure μ) :=
        ((integrable_gwMartingale μ n).sub
          (integrable_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm_pos)).abs
      rw [eLpNorm_one_eq_lintegral_eNorm hm_sub]
      simp_rw [Pi.sub_apply, ← ofReal_norm, Real.norm_eq_abs]
      exact (ofReal_integral_eq_lintegral_ofReal hint_sub
        (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
  rw [heq]
  have hcomp :
      (fun n ↦ ENNReal.ofReal
          (∫ ω, |gwMartingale μ n ω - gwMartingaleLimit μ ω| ∂gwTreeMeasure μ)) =
        ENNReal.ofReal ∘
          (fun n ↦ ∫ ω, |gwMartingale μ n ω - gwMartingaleLimit μ ω| ∂gwTreeMeasure μ) := rfl
  rw [hcomp]
  simpa [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hL1

private lemma exists_two_le_singleton_ne_zero_of_one_lt_offspringMean (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (hm : 1 < offspringMean μ) :
    ∃ k : ℕ, 2 ≤ k ∧ μ {k} ≠ 0 := by
  by_contra! hall
  have hmean : offspringMean μ = μ.real {1} := by
    rw [offspringMean_def,
      integral_countable (HasFiniteOffspringMean.integrable_natCast (μ := μ)),
      tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [Measure.real, hall k hk]
  have hle1 : μ.real {1} ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  linarith

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Under `1 < offspringMean μ` and the $L \log L$ condition, the event `{W_∞ = 0}` has
probability equal to the extinction probability `gwExtinctionProb μ`. -/
theorem gwTreeMeasure_real_gwMartingaleLimit_eq_zero_of_llogl (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hm : 1 < offspringMean μ)
    (hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ) :
    (gwTreeMeasure μ).real {ω | gwMartingaleLimit μ ω = 0} = gwExtinctionProb μ := by
  have hfin : HasFiniteOffspringMean μ := hasFiniteOffspringMean_of_integrable_mul_log μ hlog
  have hsup : IsSupercriticalOffspring μ := ⟨hfin, hm⟩
  set m := offspringMean μ
  set P := gwTreeMeasure μ
  have hm_pos : 0 < m := by linarith
  let S : Set (List ℕ → ℕ) := {ω | gwMartingaleLimit μ ω = 0}
  have hmS : MeasurableSet S := (measurable_gwMartingaleLimit μ) (measurableSet_singleton 0)
  have hae_lim := ae_tendsto_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm_pos
  have hae_nn := ae_nonneg_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm_pos
  have hae_shift_lim : ∀ i : ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ gwMartingale μ n (ulamHarrisShift [i] ω)) atTop
        (𝓝 (gwMartingaleLimit μ (ulamHarrisShift [i] ω))) := fun i ↦
    (measurePreserving_ulamHarrisShift_gwTreeMeasure μ [i]).quasiMeasurePreserving.ae hae_lim
  have hae_shift_nn : ∀ i : ℕ, ∀ᵐ ω ∂P, 0 ≤ gwMartingaleLimit μ (ulamHarrisShift [i] ω) :=
    fun i ↦ (measurePreserving_ulamHarrisShift_gwTreeMeasure μ [i]).quasiMeasurePreserving.ae
      hae_nn
  have hae_branch : ∀ᵐ ω ∂P, gwMartingaleLimit μ ω =
      m⁻¹ * ∑ i ∈ Finset.range (ω []), gwMartingaleLimit μ (ulamHarrisShift [i] ω) := by
    filter_upwards [hae_lim, ae_all_iff.mpr hae_shift_lim] with ω hω hω_shift
    have hshift1 : Tendsto (fun n ↦ gwMartingale μ (n + 1) ω) atTop (𝓝 (gwMartingaleLimit μ ω)) :=
      (tendsto_add_atTop_iff_nat 1).mpr hω
    have hrhs : Tendsto (fun n ↦ m⁻¹ * ∑ i ∈ Finset.range (ω []),
        gwMartingale μ n (ulamHarrisShift [i] ω)) atTop
        (𝓝 (m⁻¹ * ∑ i ∈ Finset.range (ω []), gwMartingaleLimit μ (ulamHarrisShift [i] ω))) :=
      (tendsto_finset_sum' _ fun i _ ↦ hω_shift i).const_mul m⁻¹
    have heq : (fun n ↦ gwMartingale μ (n + 1) ω) =
        fun n ↦ m⁻¹ * ∑ i ∈ Finset.range (ω []), gwMartingale μ n (ulamHarrisShift [i] ω) := by
      ext n
      rw [gwMartingale_def, ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift, Nat.cast_sum, pow_succ,
        Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [gwMartingale_def]; ring
    rw [heq] at hshift1
    exact tendsto_nhds_unique hshift1 hrhs
  have hae_iff : ∀ᵐ ω ∂P, (ω ∈ S ↔ ∀ i ∈ Finset.range (ω []), ulamHarrisShift [i] ω ∈ S) := by
    filter_upwards [hae_branch, ae_all_iff.mpr hae_shift_nn] with ω hbr hnn
    change gwMartingaleLimit μ ω = 0 ↔
      ∀ i ∈ Finset.range (ω []), gwMartingaleLimit μ (ulamHarrisShift [i] ω) = 0
    rw [hbr, mul_eq_zero, inv_eq_zero, or_iff_right hm_pos.ne',
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i]
  let E : Set (List ℕ → ℕ) := {ω | ∀ i ∈ Finset.range (ω []), ulamHarrisShift [i] ω ∈ S}
  have hSE : S =ᵐ[P] E := by
    filter_upwards [hae_iff] with ω hω
    exact hω
  have hS_ae_E : P S = P E := measure_congr hSE
  let F : Set (ℕ × (ℕ → List ℕ → ℕ)) := {p | ∀ i ∈ Finset.range p.1, p.2 i ∈ S}
  have hmF : MeasurableSet F := by
    have hEq : F = ⋃ k : ℕ, ({k} ×ˢ Set.pi (Finset.range k : Set ℕ) fun _ ↦ S) := by
      ext ⟨k, g⟩
      simp only [F, mem_ofPred, mem_iUnion, mem_prod, mem_singleton_iff, Set.mem_pi,
        Finset.mem_coe, exists_eq_left']
    rw [hEq]
    exact MeasurableSet.iUnion fun k ↦ (measurableSet_singleton k).prod
      (MeasurableSet.pi (Finset.range k).countable_toSet fun _ _ ↦ hmS)
  have hmap_apply : P E = (μ.prod (Measure.infinitePi (fun _ : ℕ ↦ P))) F := by
    rw [← gwTreeMeasure_map_root_shift μ, Measure.map_apply
      ((measurable_pi_apply []).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])) hmF]
    rfl
  have hF_sum : (μ.prod (Measure.infinitePi (fun _ : ℕ ↦ P))) F = ∑' k : ℕ, μ {k} * P S ^ k := by
    have hEq : F = ⋃ k : ℕ, ({k} ×ˢ Set.pi (Finset.range k : Set ℕ) fun _ ↦ S) := by
      ext ⟨k, g⟩
      simp only [F, mem_ofPred, mem_iUnion, mem_prod, mem_singleton_iff, Set.mem_pi,
        Finset.mem_coe, exists_eq_left']
    rw [hEq, measure_iUnion]
    · refine tsum_congr fun k ↦ ?_
      rw [Measure.prod_prod, Measure.infinitePi_pi _ fun _ _ ↦ hmS, Finset.prod_const,
        Finset.card_range]
    · intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ⟨k, g⟩ hk₁ hk₂
      exact hne (hk₁.1.symm.trans hk₂.1)
    · intro k
      exact (measurableSet_singleton k).prod
        (MeasurableSet.pi (Finset.range k).countable_toSet fun _ _ ↦ hmS)
  set q := P.real S
  have hq_mem : q ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hpgf_q : TauCeti.Probability.pgf id μ q = q := by
    have hsum : HasSum (fun k : ℕ ↦ μ.real {k} * q ^ k) (TauCeti.Probability.pgf id μ q) :=
      TauCeti.Probability.hasSum_pgf μ (abs_le.mpr ⟨by linarith [hq_mem.1], hq_mem.2⟩)
    have h_en : (P S).toReal = (∑' k : ℕ, μ {k} * P S ^ k).toReal := by
      conv_lhs => rw [hS_ae_E, hmap_apply, hF_sum]
    have hsumm_real : Summable (fun k : ℕ ↦ μ.real {k} * q ^ k) := hsum.summable
    have htoReal : (∑' k : ℕ, μ {k} * P S ^ k).toReal = ∑' k : ℕ, μ.real {k} * q ^ k := by
      have hterm : (fun k : ℕ ↦ μ {k} * P S ^ k) =
          fun k : ℕ ↦ ENNReal.ofReal (μ.real {k} * q ^ k) := funext fun k ↦ by
        rw [ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_pow hq_mem.1,
          ofReal_measureReal, ofReal_measureReal]
      rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg measureReal_nonneg
        (pow_nonneg hq_mem.1 k)) hsumm_real,
        ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ mul_nonneg measureReal_nonneg
          (pow_nonneg hq_mem.1 k))]
    have hq_eq : q = (P S).toReal := rfl
    exact hsum.tsum_eq.symm.trans (htoReal.symm.trans (h_en.symm.trans hq_eq.symm))
  have hq_lt1 : q < 1 := by
    refine lt_of_le_of_ne hq_mem.2 fun h1 ↦ ?_
    have hP_S : P S = 1 := by
      have := ofReal_measureReal (μ := P) (s := S)
      rw [show P.real S = q from rfl, h1, ENNReal.ofReal_one] at this
      exact this.symm
    have hSc : P Sᶜ = 0 := by rw [measure_compl hmS (measure_ne_top P _), hP_S, measure_univ]; simp
    have hae0 : ∀ᵐ ω ∂P, gwMartingaleLimit μ ω = 0 := by
      rwa [ae_iff, show {ω | ¬ gwMartingaleLimit μ ω = 0} = Sᶜ from rfl]
    have hint0 : ∫ ω, gwMartingaleLimit μ ω ∂P = 0 := by rw [integral_congr_ae hae0, integral_zero]
    linarith [integral_gwMartingaleLimit_eq_one_of_llogl μ hm hlog]
  have hq_ge : gwExtinctionProb μ ≤ q :=
    (isLeast_gwExtinctionProb μ).2 ⟨hq_mem, hpgf_q⟩
  refine le_antisymm ?_ hq_ge
  by_contra! hlt
  have hsupp := exists_two_le_singleton_ne_zero_of_one_lt_offspringMean μ hm
  have hlt_pgf := pgf_lt_self_of_mem_Ioo μ hsupp
    (gwExtinctionProb_lt_one_of_isSupercriticalOffspring μ) ⟨hlt, hq_lt1⟩
  linarith

/-- Under `1 < offspringMean μ` and the $L \log L$ condition, the survival limit event
`{0 < W_∞}` has probability equal to `gwSurvivalProb μ`. -/
theorem gwTreeMeasure_real_gwMartingaleLimit_pos_of_llogl (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hm : 1 < offspringMean μ)
    (hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ) :
    (gwTreeMeasure μ).real {ω | 0 < gwMartingaleLimit μ ω} = gwSurvivalProb μ := by
  have hfin : HasFiniteOffspringMean μ := hasFiniteOffspringMean_of_integrable_mul_log μ hlog
  have hm_pos : 0 < offspringMean μ := by linarith
  set P := gwTreeMeasure μ
  have hm0 : MeasurableSet {ω | gwMartingaleLimit μ ω = 0} :=
    (measurable_gwMartingaleLimit μ) (measurableSet_singleton 0)
  have hae_eq : ({ω | 0 < gwMartingaleLimit μ ω} : Set (List ℕ → ℕ)) =ᵐ[P]
      {ω | gwMartingaleLimit μ ω = 0}ᶜ := by
    filter_upwards [ae_nonneg_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm_pos] with ω hω
    change 0 < gwMartingaleLimit μ ω ↔ ¬ (gwMartingaleLimit μ ω = 0)
    exact ⟨fun h heq ↦ absurd heq h.ne', fun hne ↦ lt_of_le_of_ne hω (Ne.symm hne)⟩
  rw [measureReal_def, measure_congr hae_eq, ← measureReal_def,
    probReal_compl_eq_one_sub hm0, gwTreeMeasure_real_gwMartingaleLimit_eq_zero_of_llogl μ hm hlog,
    ← gwSurvivalProb_def]

/-- When `μ {0} = 0`, `1 < offspringMean μ`, and `μ` satisfies the $L \log L$ condition, the
martingale limit is positive almost surely: `∀ᵐ ω ∂gwTreeMeasure μ, 0 < gwMartingaleLimit μ ω`. -/
theorem ae_pos_gwMartingaleLimit_of_llogl (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < offspringMean μ) (hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ)
    (h0 : μ {0} = 0) :
    ∀ᵐ ω ∂gwTreeMeasure μ, 0 < gwMartingaleLimit μ ω := by
  have hfin : HasFiniteOffspringMean μ := hasFiniteOffspringMean_of_integrable_mul_log μ hlog
  have hm_pos : 0 < offspringMean μ := by linarith
  have hq0 : gwExtinctionProb μ = 0 := by
    refine le_antisymm (gwExtinctionProb_le_of_pgf_le μ ⟨le_rfl, zero_le_one⟩ ?_)
      (gwExtinctionProb_mem_Icc μ).1
    rw [TauCeti.Probability.pgf_zero, measureReal_def, h0, ENNReal.toReal_zero]
  have hreal0 : (gwTreeMeasure μ).real {ω | gwMartingaleLimit μ ω = 0} = 0 := by
    rw [gwTreeMeasure_real_gwMartingaleLimit_eq_zero_of_llogl μ hm hlog, hq0]
  have hnull : gwTreeMeasure μ {ω | gwMartingaleLimit μ ω = 0} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)
  have hae_ne : ∀ᵐ ω ∂gwTreeMeasure μ, gwMartingaleLimit μ ω ≠ 0 := by
    simpa [ae_iff] using hnull
  filter_upwards [ae_nonneg_gwMartingaleLimit_of_hasFiniteOffspringMean μ hm_pos, hae_ne]
    with ω hnn hne
  exact lt_of_le_of_ne hnn (Ne.symm hne)

end KestenStigumL1

/-! ### 3. Nontrivial witnesses -/

section Witnesses

/-- Non-vacuity witness for the Kesten–Stigum $L \log L$ theorem on both
`binaryOffspringMeasure 0 (1 / 2) (1 / 2)` (`m = 3 / 2`, `μ {0} = 0`, `W_∞ > 0` a.s.) and
`binaryOffspringMeasure (1 / 4) 0 (3 / 4)` (`m = 3 / 2`, `q_ext = 1 / 3`, `p_surv = 2 / 3`). -/
theorem exists_nontrivial_kestenStigum_witness :
    (∃ (μ : Measure ℕ), IsProbabilityMeasure μ ∧ 1 < offspringMean μ ∧ μ {0} = 0 ∧
      Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ ∧
      ∫ ω, gwMartingaleLimit μ ω ∂gwTreeMeasure μ = 1 ∧
      (∀ᵐ ω ∂gwTreeMeasure μ, 0 < gwMartingaleLimit μ ω)) ∧
    (∃ (μ : Measure ℕ), IsProbabilityMeasure μ ∧ 1 < offspringMean μ ∧
      Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ ∧
      ∫ ω, gwMartingaleLimit μ ω ∂gwTreeMeasure μ = 1 ∧
      (gwTreeMeasure μ).real {ω | gwMartingaleLimit μ ω = 0} = 1 / 3 ∧
      (gwTreeMeasure μ).real {ω | 0 < gwMartingaleLimit μ ω} = 2 / 3) := by
  have hint_bdd : ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν], ν (Ioi 2) = 0 →
      Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν := fun ν _ hν2 ↦ by
    have hae : ∀ᵐ k : ℕ ∂ν, k ≤ 2 := by
      rw [ae_iff]; rwa [show {k : ℕ | ¬ k ≤ 2} = Ioi 2 from by ext k; simp [mem_Ioi]]
    refine Integrable.of_bound (by fun_prop) (2 * Real.log 2) ?_
    filter_upwards [hae] with k hk
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · simp only [Nat.cast_zero, zero_mul, norm_zero]; positivity
    · simp only [Nat.cast_one, Real.log_one, mul_zero, norm_zero]; positivity
    · rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))]
      simp
  let μ₁ := binaryOffspringMeasure 0 (1 / 2) (1 / 2)
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hm₁ : 1 < offspringMean μ₁ := by
    rw [offspringMean_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num)]; norm_num
  have h0₁ : μ₁ {0} = 0 := by simp [μ₁, binaryOffspringMeasure_apply]
  have hIoi₁ : μ₁ (Ioi 2) = 0 := by
    have hi0 : (0 : ℕ) ∉ Ioi 2 := by simp
    have hi1 : (1 : ℕ) ∉ Ioi 2 := by simp
    have hi2 : (2 : ℕ) ∉ Ioi 2 := by simp
    simp [μ₁, binaryOffspringMeasure_apply, hi0, hi1, hi2]
  have hlog₁ := hint_bdd μ₁ hIoi₁
  let μ₂ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  have hprob₂ : IsProbabilityMeasure μ₂ :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hm₂ : 1 < offspringMean μ₂ := by
    rw [offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]; norm_num
  have hIoi₂ : μ₂ (Ioi 2) = 0 := by
    have hi0 : (0 : ℕ) ∉ Ioi 2 := by simp
    have hi1 : (1 : ℕ) ∉ Ioi 2 := by simp
    have hi2 : (2 : ℕ) ∉ Ioi 2 := by simp
    simp [μ₂, binaryOffspringMeasure_apply, hi0, hi1, hi2]
  have hlog₂ := hint_bdd μ₂ hIoi₂
  have hq₂ : gwExtinctionProb μ₂ = 1 / 3 := by
    rw [gwExtinctionProb_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)]
    norm_num
  have hp₂ : gwSurvivalProb μ₂ = 2 / 3 := by rw [gwSurvivalProb_def, hq₂]; norm_num
  refine ⟨⟨μ₁, hprob₁, hm₁, h0₁, hlog₁, integral_gwMartingaleLimit_eq_one_of_llogl μ₁ hm₁ hlog₁,
      ae_pos_gwMartingaleLimit_of_llogl μ₁ hm₁ hlog₁ h0₁⟩,
    ⟨μ₂, hprob₂, hm₂, hlog₂, integral_gwMartingaleLimit_eq_one_of_llogl μ₂ hm₂ hlog₂, ?_, ?_⟩⟩
  · rw [gwTreeMeasure_real_gwMartingaleLimit_eq_zero_of_llogl μ₂ hm₂ hlog₂, hq₂]
  · rw [gwTreeMeasure_real_gwMartingaleLimit_pos_of_llogl μ₂ hm₂ hlog₂, hp₂]

end Witnesses

end ProbabilityTheory

end
