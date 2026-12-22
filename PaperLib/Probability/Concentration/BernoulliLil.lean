module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.Concentration.BoundedLil
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Khintchine Law of the Iterated Logarithm and De Moivre–Laplace Limit for Bernoulli Sequences

This module develops finite-horizon binomial laws, the strong law of large numbers, the
De Moivre–Laplace central limit theorem, and Khintchine's exact law of the iterated logarithm
under standard Lean axioms for mutually independent `ℕ`-valued Bernoulli sequences
`X : ℕ → Ω → ℕ` with success parameter `p ∈ (0, 1)`:

1. **Normalized Bernoulli iterated-logarithm ratio `ProbabilityTheory.bernoulliLilRatio`**:
   defines `((∑ n ∈ Finset.range N, (X n ω : ℝ)) - N * p) / √(2 * N * p * (1 - p) * log (log N))`
   together with its `_def`, `@[simp]` `_apply`, and degenerate boundary evaluation lemmas.
2. **Finite-set binomial laws and strong law of large numbers**: derives exact `Bin(s.card, p)`
   and `Bin(N, p)` partial-sum laws from `TauCeti.Probability.Distributions.Binomial.Basic` and
   almost-sure `S_N / N → p` (as well as `(1 + S_N) / N → p`) convergence from Etemadi's strong
   law (`Mathlib.Probability.StrongLaw`).
3. **De Moivre–Laplace central limit theorem**: specializes the weighted i.i.d. Lindeberg–Feller
   theorem (`PaperLib.Probability.CentralLimitTheorem.LindebergFeller`) to show convergence in
   distribution of `(S_N - N * p) / √(N * p * (1 - p))` to `gaussianReal 0 1`.
4. **Exact Khintchine law of the iterated logarithm (`limsup = 1` and `liminf = -1`)**: combines
   the scalar bounded upper LIL (`PaperLib.Probability.Concentration.BoundedLil`) with Petrov's
   quantitative binomial local limit theorem
   (`PaperLib.Probability.CentralLimitTheorem.BinomialLocal`) and the second Borel–Cantelli
   lemma across independent geometric blocks `[M^j, M^{j+1})`, then applies Bernoulli negation
   symmetry `X'_n = 1 - X_n` and guarded `Filter.limsup`/`Filter.liminf` boundedness.
5. **Nontrivial product-space witness and boundary sharpness**: constructs a fair-coin infinite
   product witness on `ℕ → ℕ` and verifies that `0 < p < 1` is sharp at `p = 0` and `p = 1`.

## Main declarations

- `ProbabilityTheory.bernoulliLilRatio`, `ProbabilityTheory.bernoulliLilRatio_def`,
  `ProbabilityTheory.bernoulliLilRatio_apply`, `ProbabilityTheory.bernoulliLilRatio_zero_left`,
  `ProbabilityTheory.bernoulliLilRatio_one_left`,
  `ProbabilityTheory.bernoulliLilRatio_zero_right`: normalized Bernoulli LIL ratio and boundary
  evaluations.
- `ProbabilityTheory.iIndepFun.hasLaw_sum_finset_bernoulli`,
  `ProbabilityTheory.iIndepFun.hasLaw_sum_range_bernoulli`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_bernoulli_div`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_one_add_sum_range_bernoulli_div`: exact binomial
  partial-sum laws and strong law of large numbers.
- `ProbabilityTheory.iIndepFun.tendstoInDistribution_bernoulli_sum`,
  `ProbabilityTheory.iIndepFun.tendstoInDistribution_bernoulli_sum_id`: De Moivre–Laplace central
  limit theorem.
- `ProbabilityTheory.iIndepFun.ae_eventually_abs_bernoulliLilRatio_le`,
  `ProbabilityTheory.iIndepFun.ae_frequently_le_bernoulliLilRatio`,
  `ProbabilityTheory.iIndepFun.ae_frequently_bernoulliLilRatio_le`,
  `ProbabilityTheory.iIndepFun.ae_isBoundedUnder_bernoulliLilRatio`,
  `ProbabilityTheory.iIndepFun.ae_limsup_bernoulliLilRatio_eq_one`,
  `ProbabilityTheory.iIndepFun.ae_liminf_bernoulliLilRatio_eq_neg_one`: Khintchine law of the
  iterated logarithm.
- `ProbabilityTheory.exists_nontrivial_bernoulliLil_witness`,
  `ProbabilityTheory.not_ae_limsup_bernoulliLilRatio_eq_one_of_zero`,
  `ProbabilityTheory.not_ae_limsup_bernoulliLilRatio_eq_one_of_one`: product-measure witness and
  endpoint sharpness at `p = 0` and `p = 1`.

## References

* Sanghoon Kwon, *Exact renewal laws for minimal common-denominator profiles in simultaneous
  Laurent-series approximation*, arXiv:2608.06299 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Normalized Bernoulli iterated-logarithm ratio -/

section Ratio

/-- Normalized Khintchine iterated-logarithm ratio for an `ℕ`-valued sequence `X : ℕ → Ω → ℕ` at
parameter `p : ℝ` and horizon `N : ℕ`:
`((∑ n ∈ Finset.range N, (X n ω : ℝ)) - N * p) / √(2 * N * p * (1 - p) * log (log N))`. -/
noncomputable def bernoulliLilRatio {Ω : Type*} (p : ℝ) (X : ℕ → Ω → ℕ) (N : ℕ) (ω : Ω) : ℝ :=
  ((∑ n ∈ Finset.range N, (X n ω : ℝ)) - (N : ℝ) * p) /
    Real.sqrt (2 * (N : ℝ) * p * (1 - p) * Real.log (Real.log (N : ℝ)))

/-- Unapplied function-valued unfolding of `ProbabilityTheory.bernoulliLilRatio`. -/
theorem bernoulliLilRatio_def {Ω : Type*} (p : ℝ) (X : ℕ → Ω → ℕ) :
    bernoulliLilRatio p X = fun N ω ↦
      ((∑ n ∈ Finset.range N, (X n ω : ℝ)) - (N : ℝ) * p) /
        Real.sqrt (2 * (N : ℝ) * p * (1 - p) * Real.log (Real.log (N : ℝ))) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.bernoulliLilRatio`. -/
@[simp]
theorem bernoulliLilRatio_apply {Ω : Type*} (p : ℝ) (X : ℕ → Ω → ℕ) (N : ℕ) (ω : Ω) :
    bernoulliLilRatio p X N ω =
      ((∑ n ∈ Finset.range N, (X n ω : ℝ)) - (N : ℝ) * p) /
        Real.sqrt (2 * (N : ℝ) * p * (1 - p) * Real.log (Real.log (N : ℝ))) := by rfl

/-- At `p = 0`, the denominator of `bernoulliLilRatio` vanishes, so the ratio evaluates to `0`. -/
theorem bernoulliLilRatio_zero_left {Ω : Type*} (X : ℕ → Ω → ℕ) (N : ℕ) (ω : Ω) :
    bernoulliLilRatio 0 X N ω = 0 := by simp

/-- At `p = 1`, the factor `1 - p` vanishes, so `bernoulliLilRatio` evaluates to `0`. -/
theorem bernoulliLilRatio_one_left {Ω : Type*} (X : ℕ → Ω → ℕ) (N : ℕ) (ω : Ω) :
    bernoulliLilRatio 1 X N ω = 0 := by simp

/-- At horizon `N = 0`, `bernoulliLilRatio` evaluates to `0`. -/
theorem bernoulliLilRatio_zero_right {Ω : Type*} (p : ℝ) (X : ℕ → Ω → ℕ) (ω : Ω) :
    bernoulliLilRatio p X 0 ω = 0 := by simp

end Ratio

/-! ### 2. Bernoulli moment helpers, finite-time binomial laws, and strong law -/

section Helpers

private lemma ae_eq_zero_or_one_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {Y : Ω → ℕ} (hY : HasLaw Y (bernoulliMeasure 1 0 p) P) :
    ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1 := by
  rw [ae_iff]
  have hmeas : MeasurableSet {m : ℕ | ¬ (m = 0 ∨ m = 1)} := MeasurableSet.of_discrete
  have hmap : P {ω | ¬ (Y ω = 0 ∨ Y ω = 1)} =
      bernoulliMeasure (1 : ℕ) 0 p {m : ℕ | ¬ (m = 0 ∨ m = 1)} := by
    rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hY.aemeasurable hmeas]; rfl
  rw [hmap, bernoulliMeasure_def]; simp

private lemma ae_le_one_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {Y : Ω → ℕ} (hY : HasLaw Y (bernoulliMeasure 1 0 p) P) :
    ∀ᵐ ω ∂P, Y ω ≤ 1 := by
  filter_upwards [ae_eq_zero_or_one_of_hasLaw_bernoulli hY] with ω hω
  rcases hω with h0 | h1 <;> omega

private lemma ae_abs_cast_sub_le_one_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {Y : Ω → ℕ} (hY : HasLaw Y (bernoulliMeasure 1 0 p) P) :
    ∀ᵐ ω ∂P, |(Y ω : ℝ) - (p : ℝ)| ≤ 1 := by
  have hp0 : 0 ≤ (p : ℝ) := p.property.1
  have hp1 : (p : ℝ) ≤ 1 := p.property.2
  filter_upwards [ae_eq_zero_or_one_of_hasLaw_bernoulli hY] with ω hω
  rcases hω with h0 | h1
  · rw [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hp0]; exact hp1
  · rw [h1, Nat.cast_one, abs_of_nonneg (sub_nonneg.mpr hp1)]; linarith

private lemma integrable_cast_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} {Y : Ω → ℕ}
    (hY : HasLaw Y (bernoulliMeasure 1 0 p) P) : Integrable (fun ω ↦ (Y ω : ℝ)) P := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (Measurable.of_discrete.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_le_one_of_hasLaw_bernoulli hY] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hω

private lemma integral_cast_sub_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} {Y : Ω → ℕ}
    (hY : HasLaw Y (bernoulliMeasure 1 0 p) P) : ∫ ω, ((Y ω : ℝ) - (p : ℝ)) ∂P = 0 := by
  have hcast : HasLaw (fun ω ↦ (Y ω : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) P := by
    simpa [Function.comp_def] using (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p).comp hY
  rw [integral_sub (integrable_cast_of_hasLaw_bernoulli hY) (integrable_const _),
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hcast, integral_const,
    probReal_univ, one_smul, sub_self]

private lemma integral_sq_cast_sub_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {Y : Ω → ℕ} (hY : HasLaw Y (bernoulliMeasure 1 0 p) P) :
    ∫ ω, ((Y ω : ℝ) - (p : ℝ)) ^ 2 ∂P = (p : ℝ) * (1 - (p : ℝ)) := by
  have hcast : HasLaw (fun ω ↦ (Y ω : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) P := by
    simpa [Function.comp_def] using (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p).comp hY
  have hf : AEStronglyMeasurable (fun x : ℝ ↦ (x - (p : ℝ)) ^ 2)
      (P.map (fun ω ↦ (Y ω : ℝ))) :=
    ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
  have hint := (integral_map hcast.aemeasurable hf).symm
  have hi1 : Integrable (fun x : ℝ ↦ (x - (p : ℝ)) ^ 2)
      (unitInterval.toNNReal p • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hi0 : Integrable (fun x : ℝ ↦ (x - (p : ℝ)) ^ 2)
      (unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [show (∫ ω, ((Y ω : ℝ) - (p : ℝ)) ^ 2 ∂P) =
      ∫ x : ℝ, (x - (p : ℝ)) ^ 2 ∂P.map (fun ω ↦ (Y ω : ℝ)) from hint,
    hcast.map_eq, bernoulliMeasure_def, integral_add_measure hi1 hi0,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, smul_eq_mul, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  ring

private lemma hasLaw_one_sub_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {Y : Ω → ℕ} (hY : HasLaw Y (bernoulliMeasure 1 0 p) P) :
    HasLaw (fun ω ↦ 1 - Y ω) (bernoulliMeasure 1 0 (unitInterval.symm p)) P := by
  have hf : Measurable (fun m : ℕ ↦ 1 - m) := Measurable.of_discrete
  have hber : HasLaw (fun m : ℕ ↦ 1 - m) (bernoulliMeasure 1 0 (unitInterval.symm p))
      (bernoulliMeasure 1 0 p) := by
    refine ⟨hf.aemeasurable, ?_⟩
    rw [bernoulliMeasure_def, bernoulliMeasure_def, Measure.map_add _ _ hf,
      Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable,
      Measure.map_dirac' hf 1, Measure.map_dirac' hf 0, unitInterval.symm_symm, add_comm]
  simpa [Function.comp_def] using hber.comp hY

private lemma iIndepFun_sum_finset_of_disjoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    {T : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on T)) :
    iIndepFun (fun j ω ↦ ∑ i ∈ T j, X i ω) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let B : ℕ → Ω → ℕ := fun j ω ↦ ∑ i ∈ T j, X i ω
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction with
  | empty => simp
  | insert j₀ S hj₀ ih =>
    have hsets_S : ∀ j, j ∈ S → MeasurableSet (sets j) :=
      fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)
    have hsets_j0 : MeasurableSet (sets j₀) := hsets j₀ (Finset.mem_insert_self j₀ S)
    have hdisj_j0 : Disjoint (T j₀) (S.biUnion T) := by
      rw [Finset.disjoint_biUnion_right]; exact fun j hj ↦ hdisj (ne_of_mem_of_not_mem hj hj₀).symm
    have hind_pair := hindep.indepFun_finset (T j₀) (S.biUnion T) hdisj_j0 hmeas
    let φ : (T j₀ → ℕ) → ℕ := fun v ↦ ∑ i : T j₀, v i
    let ψ : (S.biUnion T → ℕ) → (S → ℕ) := fun w j ↦
      ∑ i : T j.val, w ⟨i.val, Finset.mem_biUnion.mpr ⟨j.val, j.property, i.property⟩⟩
    have hφ : Measurable φ := by unfold φ; fun_prop
    have hψ : Measurable ψ := by unfold ψ; fun_prop
    have hind_comp := hind_pair.comp hφ hψ
    have hB_eq : φ ∘ (fun ω (i : T j₀) ↦ X i ω) = B j₀ := by
      ext ω; dsimp only [φ, B, Function.comp_apply]; rw [Finset.univ_eq_attach]
      exact (T j₀).sum_attach fun i ↦ X i ω
    have hBS_eq : ψ ∘ (fun ω (i : S.biUnion T) ↦ X i ω) = fun ω (j : S) ↦ B j.val ω := by
      ext ω j; dsimp only [ψ, B, Function.comp_apply]; rw [Finset.univ_eq_attach]
      exact (T j.val).sum_attach fun i ↦ X i ω
    rw [hB_eq, hBS_eq] at hind_comp
    have hrest_meas : MeasurableSet (Set.univ.pi fun j : S ↦ sets j.val) :=
      MeasurableSet.univ_pi fun j ↦ hsets_S j.val j.property
    have hrest_pre :
        ((fun ω (j : S) ↦ B j.val ω) ⁻¹' (Set.univ.pi fun j : S ↦ sets j.val)) =
          ⋂ j ∈ S, B j ⁻¹' sets j := by ext ω; simp
    rw [Finset.set_biInter_insert, Finset.prod_insert hj₀, ← hrest_pre,
      hind_comp.measure_inter_preimage_eq_mul _ _ hsets_j0 hrest_meas, hrest_pre, ih hsets_S]

end Helpers

namespace iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For mutually independent Bernoulli(`p`) random variables `(X i)`, the sum over any finite
index set `s : Finset ι` has the exact `Bin(s.card, p)` law. -/
theorem hasLaw_sum_finset_bernoulli {ι : Type*} {p : unitInterval} {X : ι → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (bernoulliMeasure 1 0 p) P) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (binomial s.card p) P := by
  have h := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli (hindep.restrict s)
    (fun i : s ↦ hX i.val)
  have hsum : (fun ω ↦ ∑ i : s, s.restrict X i ω) = fun ω ↦ ∑ i ∈ s, X i ω := by
    ext ω; dsimp only [Finset.restrict]; rw [Finset.univ_eq_attach]
    exact s.sum_attach fun i ↦ X i ω
  rwa [Fintype.card_coe, hsum] at h

/-- For mutually independent Bernoulli(`p`) random variables `(X n)`, the partial sum over
`Finset.range N` has the exact `Bin(N, p)` law. -/
theorem hasLaw_sum_range_bernoulli {p : unitInterval} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P) (N : ℕ) :
    HasLaw (fun ω ↦ ∑ n ∈ Finset.range N, X n ω) (binomial N p) P := by
  simpa using hindep.hasLaw_sum_finset_bernoulli hX (Finset.range N)

/-- **Strong law of large numbers for Bernoulli sequences**: if `(X n)` are mutually independent
with common law `Ber(1, 0, p)`, then almost surely `(∑ n ∈ Finset.range N, (X n ω : ℝ)) / N → p`
as `N → ∞`. -/
theorem ae_tendsto_sum_range_bernoulli_div {p : unitInterval} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, (X n ω : ℝ)) / (N : ℝ))
      Filter.atTop (𝓝 (p : ℝ)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun n ω ↦ (X n ω : ℝ)
  have hY : ∀ n, HasLaw (Y n) (bernoulliMeasure (1 : ℝ) 0 p) P := fun n ↦ by
    simpa [Y, Function.comp_def] using
      (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p).comp (hX n)
  have hindY : iIndepFun Y P := by
    simpa [Y, Function.comp_def] using
      hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hident : ∀ n, IdentDistrib (Y n) (Y 0) P P := fun n ↦
    ⟨(hY n).aemeasurable, (hY 0).aemeasurable, by rw [(hY n).map_eq, (hY 0).map_eq]⟩
  have hmean : P[Y 0] = (p : ℝ) := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hY 0)
  simpa [Y, hmean] using strong_law_ae_real Y (integrable_cast_of_hasLaw_bernoulli (hX 0))
    (fun _ _ hij ↦ hindY.indepFun hij) hident

/-- Shifted strong law of large numbers for Bernoulli sequences: almost surely
`(1 + ∑ n ∈ Finset.range N, (X n ω : ℝ)) / N → p` as `N → ∞`. -/
theorem ae_tendsto_one_add_sum_range_bernoulli_div {p : unitInterval} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun N : ℕ ↦ (1 + ∑ n ∈ Finset.range N, (X n ω : ℝ)) / (N : ℝ))
      Filter.atTop (𝓝 (p : ℝ)) := by
  have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hindep.ae_tendsto_sum_range_bernoulli_div hX] with ω hω
  refine (by simpa using hinv.add hω : Filter.Tendsto
    (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) + (∑ n ∈ Finset.range N, (X n ω : ℝ)) / (N : ℝ))
    Filter.atTop (𝓝 (p : ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _; rw [add_div]

/-! ### 3. De Moivre–Laplace central limit theorem -/

/-- **De Moivre–Laplace central limit theorem**: for mutually independent Bernoulli(`p`) random
variables `(X n)` with `0 < p < 1`, the standardized partial sums
`((∑ n ∈ Finset.range N, (X n ω : ℝ)) - N * p) / √(N * p * (1 - p))` converge in distribution as
`N → ∞` to any standard Gaussian target `Z` (`HasLaw Z (gaussianReal 0 1) P'`). -/
theorem tendstoInDistribution_bernoulli_sum [IsProbabilityMeasure P] {p : unitInterval}
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦
        ((∑ n ∈ Finset.range N, (X n ω : ℝ)) - (N : ℝ) * (p : ℝ)) /
          Real.sqrt ((N : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
      Filter.atTop Z (fun _ ↦ P) P' := by
  have hv_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  let σ : ℝ := Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))
  let W : ℕ → Ω → ℝ := fun j ω ↦ ((X j ω : ℝ) - (p : ℝ)) / σ
  have hW_meas : Measurable (fun m : ℕ ↦ ((m : ℝ) - (p : ℝ)) / σ) := Measurable.of_discrete
  have hindW : iIndepFun W P := by
    simpa [W, Function.comp_def] using
      hindep.comp (fun _ ↦ fun m : ℕ ↦ ((m : ℝ) - (p : ℝ)) / σ) (fun _ ↦ hW_meas)
  have hidentW : ∀ j, IdentDistrib (W j) (W 0) P P := fun j ↦ by
    have hidX : IdentDistrib (X j) (X 0) P P :=
      ⟨(hX j).aemeasurable, (hX 0).aemeasurable, by rw [(hX j).map_eq, (hX 0).map_eq]⟩
    simpa [W, Function.comp_def] using hidX.comp hW_meas
  have hmeanW : ∫ ω, W 0 ω ∂P = 0 := by
    simp only [W, div_eq_mul_inv, mul_comm _ σ⁻¹]
    rw [integral_const_mul, integral_cast_sub_of_hasLaw_bernoulli (hX 0), mul_zero]
  have hsqW : ∫ ω, W 0 ω ^ 2 ∂P = 1 := by
    have hrew : (fun ω ↦ W 0 ω ^ 2) = fun ω ↦ (σ ^ 2)⁻¹ * ((X 0 ω : ℝ) - (p : ℝ)) ^ 2 := by
      ext ω; dsimp only [W]; ring
    rw [hrew, integral_const_mul, integral_sq_cast_sub_of_hasLaw_bernoulli (hX 0),
      Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  let c : ℕ → ℕ → ℝ := fun N _ ↦ if N = 0 then 0 else 1 / Real.sqrt (N : ℝ)
  have hc_sq : Filter.Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, c N j ^ 2)
      Filter.atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : N ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    simp only [c, hN0, ↓reduceIte, one_div, inv_pow, Real.sq_sqrt hN_pos.le, sum_const,
      card_range, nsmul_eq_mul, NNReal.coe_one]
    exact (mul_inv_cancel₀ hN_pos.ne').symm
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ∀ j < N, |c N j| ≤ ε := by
    intro ε hε
    filter_upwards [eventually_ge_atTop (⌈ε⁻¹ ^ 2⌉₊ + 1)] with N hN j _
    have hN0 : N ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsq_le : ε⁻¹ ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈ε⁻¹ ^ 2⌉₊ ≤ N))
    simp only [c, hN0, ↓reduceIte, one_div, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hN_pos)]
    exact inv_le_of_inv_le₀ hε ((Real.le_sqrt (by positivity) hN_pos.le).mpr hsq_le)
  have hclt := tendstoInDistribution_sum_mul_of_identDistrib (k := id) (v := 1)
    hmeanW hsqW hindW hidentW hc_sq hc_max hZ
  have heq : (fun (N : ℕ) (ω : Ω) ↦ ∑ j ∈ Finset.range N, c N j * W j ω) =
      fun (N : ℕ) (ω : Ω) ↦
        ((∑ n ∈ Finset.range N, (X n ω : ℝ)) - (N : ℝ) * (p : ℝ)) /
          Real.sqrt ((N : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
    ext N ω
    by_cases hN0 : N = 0
    · subst hN0; simp [c]
    · have hsqrt_split :
          Real.sqrt ((N : ℝ) * (p : ℝ) * (1 - (p : ℝ))) = Real.sqrt (N : ℝ) * σ := by
        rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg N)]
      simp only [c, hN0, ↓reduceIte, W, hsqrt_split]
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      ring
  simpa only [id_eq, heq] using hclt

/-- Specialized **De Moivre–Laplace central limit theorem** with target `(ℝ, gaussianReal 0 1)`
and `Z = id`. -/
theorem tendstoInDistribution_bernoulli_sum_id [IsProbabilityMeasure P] {p : unitInterval}
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦
        ((∑ n ∈ Finset.range N, (X n ω : ℝ)) - (N : ℝ) * (p : ℝ)) /
          Real.sqrt ((N : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
  hindep.tendstoInDistribution_bernoulli_sum hX hp0 hp1 ⟨measurable_id.aemeasurable, Measure.map_id⟩

end iIndepFun

/-! ### 4. Khintchine law of the iterated logarithm (`limsup = 1` and `liminf = -1`) -/

section LowerLilHelpers

private lemma add_one_le_two_pow (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc j + 2 ≤ 2 * (j + 1) := by omega
      _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (j + 1) := by ring

private lemma geom_factor_ge_one_sub {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {M : ℕ}
    (hM16 : 16 ≤ M) (hMδ : (6 / δ) ^ 2 ≤ (M : ℝ)) :
    1 - δ ≤ Real.sqrt (1 - 1 / (M : ℝ)) * (1 - δ / 2) - 2 / Real.sqrt (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have h1_sub_nn : 0 ≤ 1 - 1 / (M : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hM_ge_one hM_pos.le)
  have h1_sub_le : 1 - 1 / (M : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  have hsqrt_ge : 1 - 1 / (M : ℝ) ≤ Real.sqrt (1 - 1 / (M : ℝ)) :=
    (Real.le_sqrt h1_sub_nn h1_sub_nn).mpr (by nlinarith)
  have hsqrtM_le_M : Real.sqrt (M : ℝ) ≤ (M : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hM_pos.le)
  have hinvM_le : 1 / (M : ℝ) ≤ 1 / Real.sqrt (M : ℝ) :=
    one_div_le_one_div_of_le hsqrtM_pos hsqrtM_le_M
  have h6δ_le : 6 / δ ≤ Real.sqrt (M : ℝ) := (Real.le_sqrt (by positivity) hM_pos.le).mpr hMδ
  have h3_le : 3 / Real.sqrt (M : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hsqrtM_pos (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left h6δ_le hδ0.le
    rw [mul_div_cancel₀ _ hδ0.ne'] at hmul; linarith
  have hprod_ge : (1 - 1 / (M : ℝ)) * (1 - δ / 2) ≤
      Real.sqrt (1 - 1 / (M : ℝ)) * (1 - δ / 2) :=
    mul_le_mul_of_nonneg_right hsqrt_ge (by linarith)
  have hexpand : 1 - δ / 2 - 1 / (M : ℝ) ≤ (1 - 1 / (M : ℝ)) * (1 - δ / 2) := by
    have : 0 ≤ (1 / (M : ℝ)) * (δ / 2) := by positivity
    nlinarith
  have h12 : 1 / Real.sqrt (M : ℝ) + 2 / Real.sqrt (M : ℝ) = 3 / Real.sqrt (M : ℝ) := by ring
  linarith

private lemma pairwise_disjoint_Ico_pow {M : ℕ} (hM : 2 ≤ M) :
    Pairwise (Disjoint on fun j : ℕ ↦ Finset.Ico (M ^ j) (M ^ (j + 1))) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (by omega)).symm
  change Disjoint (Finset.Ico (M ^ i) (M ^ (i + 1))) (Finset.Ico (M ^ j) (M ^ (j + 1)))
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [Finset.mem_Ico] at hxi hxj
  have hpow : M ^ (i + 1) ≤ M ^ j := Nat.pow_le_pow_right (by omega) hlt
  omega

private lemma tsum_measure_eq_top_of_eventually_inv_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω} {c : ℝ} (hc : 0 < c) {J₀ : ℕ}
    (hbound : ∀ j ≥ J₀, c * ((j + 1 : ℕ) : ℝ)⁻¹ ≤ P.real (E j)) : (∑' j : ℕ, P (E j)) = ∞ := by
  by_contra hne
  have hsum_real : Summable (fun j : ℕ ↦ P.real (E j)) := by
    refine summable_of_sum_range_le (fun _ ↦ measureReal_nonneg) (c := (∑' j, P (E j)).toReal)
      fun K ↦ ?_
    have hfin : ∀ j ∈ Finset.range K, P (E j) ≠ ∞ := fun j _ ↦ measure_ne_top P (E j)
    have htoReal := ENNReal.toReal_mono hne (sum_le_tsum (Finset.range K))
    rwa [ENNReal.toReal_sum hfin] at htoReal
  have hminor : Summable (fun m : ℕ ↦ c * ((m + J₀ + 1 : ℕ) : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ hbound (m + J₀) (Nat.le_add_left J₀ m)) ((summable_nat_add_iff J₀).mpr hsum_real)
  have hinv_shift : Summable (fun m : ℕ ↦ ((m + (J₀ + 1) : ℕ) : ℝ)⁻¹) :=
    (hminor.mul_left c⁻¹).congr fun m ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul,
      add_assoc]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (J₀ + 1)).mp hinv_shift)

private lemma ae_frequently_of_measure_limsup_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω}
    (hE_meas : ∀ j, MeasurableSet (E j)) (hlim : P (Filter.limsup E Filter.atTop) = 1) :
    ∀ᵐ ω ∂P, ∃ᶠ j : ℕ in Filter.atTop, ω ∈ E j := by
  have hmeas_lim : MeasurableSet (Filter.limsup E Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ hE_meas i
  have hcompl : P (Filter.limsup E Filter.atTop)ᶜ = 0 := by
    rw [measure_compl hmeas_lim (measure_ne_top P _), measure_univ, hlim, tsub_self]
  filter_upwards [ae_iff.mpr hcompl] with ω hω
  rwa [Filter.mem_limsup_iff_frequently_mem] at hω

private lemma binomial_singleton_ge_inv_succ {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {M j Δ : ℕ} (hM16 : 16 ≤ M)
    (hΔ_one : 1 ≤ Δ) (hσ_16δ : 16 / δ ≤ Real.sqrt ((Δ : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
    (hσ_petrov : 60000 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) ≤
      Real.sqrt ((Δ : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
    {k : ℕ}
    (hk : k ∈ Finset.Ico
      ⌈(Δ : ℝ) * (p : ℝ) +
        (1 - δ / 2) * Real.sqrt ((Δ : ℝ) * (p : ℝ) * (1 - (p : ℝ))) *
          Real.sqrt (2 * Real.log (Real.log ((M ^ (j + 1) : ℕ) : ℝ)))⌉₊
      (⌈(Δ : ℝ) * (p : ℝ) +
        (1 - δ / 2) * Real.sqrt ((Δ : ℝ) * (p : ℝ) * (1 - (p : ℝ))) *
          Real.sqrt (2 * Real.log (Real.log ((M ^ (j + 1) : ℕ) : ℝ)))⌉₊ +
        ⌊(δ / 8) * Real.sqrt ((Δ : ℝ) * (p : ℝ) * (1 - (p : ℝ)))⌋₊)) :
    1 / (6 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) *
      Real.sqrt ((Δ : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) ≤ (binomial Δ p).real {k} := by
  let v : ℝ := (Δ : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  let σ : ℝ := Real.sqrt v
  let ll : ℝ := Real.log (Real.log ((M ^ (j + 1) : ℕ) : ℝ))
  let k₀ : ℕ := ⌈(Δ : ℝ) * (p : ℝ) + (1 - δ / 2) * σ * Real.sqrt (2 * ll)⌉₊
  let L : ℕ := ⌊(δ / 8) * σ⌋₊
  change k ∈ Finset.Ico k₀ (k₀ + L) at hk; rw [Finset.mem_Ico] at hk
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hv_pos : 0 < v := by
    dsimp only [v]; have : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_one; positivity
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv_pos.le
  have hN_ge_16 : 16 ≤ M ^ (j + 1) :=
    (show 16 ≤ M ^ 1 by simpa using hM16).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hll_gt_one : 1 < ll := one_lt_log_log_of_sixteen_le hN_ge_16
  have hsqrt2ll_ge_one : 1 ≤ Real.sqrt (2 * ll) :=
    (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
  have harg_nn : 0 ≤ (Δ : ℝ) * (p : ℝ) + (1 - δ / 2) * σ * Real.sqrt (2 * ll) := by
    have : 0 ≤ 1 - δ / 2 := by linarith
    positivity
  have hk0_ge : (Δ : ℝ) * (p : ℝ) + (1 - δ / 2) * σ * Real.sqrt (2 * ll) ≤ (k₀ : ℝ) :=
    Nat.le_ceil _
  have hk0_le : (k₀ : ℝ) ≤ (Δ : ℝ) * (p : ℝ) + (1 - δ / 2) * σ * Real.sqrt (2 * ll) + 1 :=
    (Nat.ceil_lt_add_one harg_nn).le
  have hL_le : (L : ℝ) ≤ (δ / 8) * σ := Nat.floor_le (by positivity)
  have hk_ge_k0 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hk_le_k0L : (k : ℝ) ≤ (k₀ : ℝ) + (L : ℝ) := by exact_mod_cast hk.2.le
  have hdiff_nn : 0 ≤ (k : ℝ) - (Δ : ℝ) * (p : ℝ) := by
    have : 0 ≤ (1 - δ / 2) * σ * Real.sqrt (2 * ll) := by
      have : 0 ≤ 1 - δ / 2 := by linarith
      positivity
    linarith
  have hone_le_δ8σ : 1 ≤ (δ / 8) * σ * Real.sqrt (2 * ll) := by
    have h8δ := mul_le_mul_of_nonneg_left hσ_16δ (show (0 : ℝ) ≤ δ / 8 by positivity)
    rw [show (δ / 8) * (16 / δ) = 2 by field_simp [hδ0.ne']; ring] at h8δ
    calc (1 : ℝ) ≤ (δ / 8) * σ * 1 := by linarith
      _ ≤ (δ / 8) * σ * Real.sqrt (2 * ll) :=
        mul_le_mul_of_nonneg_left hsqrt2ll_ge_one (by positivity)
  have hδ8σ_le : (δ / 8) * σ ≤ (δ / 8) * σ * Real.sqrt (2 * ll) := by
    simpa using mul_le_mul_of_nonneg_left hsqrt2ll_ge_one (show 0 ≤ (δ / 8) * σ by positivity)
  have hdiff_le : (k : ℝ) - (Δ : ℝ) * (p : ℝ) ≤ σ * Real.sqrt (2 * ll) := by
    have h1 : (k : ℝ) - (Δ : ℝ) * (p : ℝ) ≤ (1 - δ / 4) * σ * Real.sqrt (2 * ll) := by linarith
    have h2 : (1 - δ / 4) * σ * Real.sqrt (2 * ll) ≤ 1 * σ * Real.sqrt (2 * ll) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hσ_pos.le) (by positivity)
    linarith
  have hsq_le : ((k : ℝ) - (Δ : ℝ) * (p : ℝ)) ^ 2 / (2 * v) ≤ ll := by
    have hsq : ((k : ℝ) - (Δ : ℝ) * (p : ℝ)) ^ 2 ≤ 2 * v * ll := by
      calc ((k : ℝ) - (Δ : ℝ) * (p : ℝ)) ^ 2 ≤ (σ * Real.sqrt (2 * ll)) ^ 2 :=
            pow_le_pow_left₀ hdiff_nn hdiff_le 2
        _ = 2 * v * ll := by rw [mul_pow, hσ_sq, Real.sq_sqrt (by linarith)]; ring
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hexp_ge : (((j + 1 : ℕ) : ℝ) * Real.log (M : ℝ))⁻¹ ≤
      Real.exp (-((k : ℝ) - (Δ : ℝ) * (p : ℝ)) ^ 2 / (2 * v)) := by
    have hlog_pow : Real.log ((M ^ (j + 1) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.log (M : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hneg_ge : -ll ≤ -((k : ℝ) - (Δ : ℝ) * (p : ℝ)) ^ 2 / (2 * v) := by
      rw [neg_div, neg_le_neg_iff]; exact hsq_le
    calc (((j + 1 : ℕ) : ℝ) * Real.log (M : ℝ))⁻¹
        = Real.exp (-ll) := by
          dsimp only [ll]; rw [Real.exp_neg, Real.exp_log (by rw [hlog_pow]; positivity), hlog_pow]
      _ ≤ Real.exp (-((k : ℝ) - (Δ : ℝ) * (p : ℝ)) ^ 2 / (2 * v)) := Real.exp_le_exp.mpr hneg_ge
  have h2pi_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [Real.pi_lt_four]⟩
  have hpref_ge : 1 / (3 * σ) ≤ 1 / Real.sqrt (2 * Real.pi * v) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [Real.sqrt_mul (by positivity) v]; exact mul_le_mul_of_nonneg_right h2pi_le hσ_pos.le
  have hgauss_ge : 1 / (3 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) * σ) ≤
      (1 / Real.sqrt (2 * Real.pi * v)) *
        Real.exp (-((k : ℝ) - (Δ : ℝ) * (p : ℝ)) ^ 2 / (2 * v)) := by
    calc 1 / (3 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) * σ)
        = (1 / (3 * σ)) * (((j + 1 : ℕ) : ℝ) * Real.log (M : ℝ))⁻¹ := by
            field_simp [hlogM_pos.ne', hj1_pos.ne', hσ_pos.ne']
      _ ≤ (1 / Real.sqrt (2 * Real.pi * v)) *
            Real.exp (-((k : ℝ) - (Δ : ℝ) * (p : ℝ)) ^ 2 / (2 * v)) :=
          mul_le_mul hpref_ge hexp_ge (by positivity) (by positivity)
  have herr_le : 10000 / v ≤ 1 / (6 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) * σ) := by
    rw [← hσ_sq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right (show 60000 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ σ
      from hσ_petrov) hσ_pos.le
    linarith
  have hpetrov := abs_binomial_real_singleton_sub_gaussian_le hΔ_one hp0 hp1 k
  have hpetrov_lower : (1 / Real.sqrt (2 * Real.pi * v)) *
      Real.exp (-((k : ℝ) - (Δ : ℝ) * (p : ℝ)) ^ 2 / (2 * v)) - 10000 / v ≤
        (binomial Δ p).real {k} := by
    dsimp only [v] at *; linarith [(abs_sub_le_iff.mp hpetrov).2]
  have hdiff_half : 1 / (3 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) * σ) -
      1 / (6 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) * σ) =
        1 / (6 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) * σ) := by
    field_simp [hlogM_pos.ne', hj1_pos.ne', hσ_pos.ne']; ring
  change 1 / (6 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) * σ) ≤ (binomial Δ p).real {k}
  linarith

private lemma block_event_prob_ge_inv_succ {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {M : ℕ} (hM16 : 16 ≤ M) :
    ∃ (c : ℝ) (J₀ : ℕ), 0 < c ∧
      ∀ j ≥ J₀,
        let Δ : ℕ := M ^ (j + 1) - M ^ j
        let v : ℝ := (Δ : ℝ) * (p : ℝ) * (1 - (p : ℝ))
        let σ : ℝ := Real.sqrt v
        let ll : ℝ := Real.log (Real.log ((M ^ (j + 1) : ℕ) : ℝ))
        let k₀ : ℕ := ⌈(Δ : ℝ) * (p : ℝ) + (1 - δ / 2) * σ * Real.sqrt (2 * ll)⌉₊
        let L : ℕ := ⌊(δ / 8) * σ⌋₊
        c * ((j + 1 : ℕ) : ℝ)⁻¹ ≤ (binomial Δ p).real (↑(Finset.Ico k₀ (k₀ + L)) : Set ℕ) := by
  have hpq : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  let c₀ : ℝ := Real.sqrt (15 * ((p : ℝ) * (1 - (p : ℝ))))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  let K₁ : ℕ := ⌈max (16 / (δ * c₀)) (60000 * Real.log (M : ℝ) / c₀)⌉₊
  refine ⟨δ / (96 * Real.log (M : ℝ)), K₁, by positivity, ?_⟩
  intro j hj Δ v σ ll k₀ L
  have hΔ_ge : 15 * 16 ^ j ≤ Δ := by
    have hΔ_eq : Δ = (M - 1) * M ^ j := by dsimp only [Δ]; rw [pow_succ', Nat.sub_mul, one_mul]
    rw [hΔ_eq]; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hM16 j)
  have hΔ_one : 1 ≤ Δ := by have := Nat.one_le_pow j 16 (by norm_num); omega
  have hv_pos : 0 < v := by
    dsimp only [v]; have : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_one; positivity
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hσ_growth : c₀ * ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ σ := by
    have h16 : ((16 : ℝ) ^ j) = ((4 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2j : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast add_one_le_two_pow j
    have h4j : ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ j :=
      (mul_le_mul h2j h2j (by positivity) (by positivity)).trans_eq
        (by rw [← mul_pow]; norm_num)
    have hv_ge : (c₀ * (4 : ℝ) ^ j) ^ 2 ≤ v := by
      have hΔ_cast : (15 : ℝ) * (16 : ℝ) ^ j ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge
      calc (c₀ * (4 : ℝ) ^ j) ^ 2 = (15 * (16 : ℝ) ^ j) * ((p : ℝ) * (1 - (p : ℝ))) := by
            rw [mul_pow, Real.sq_sqrt (by positivity), h16]; ring
        _ ≤ v := by dsimp only [v]; nlinarith
    calc c₀ * ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)
        ≤ c₀ * (4 : ℝ) ^ j := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4j hc₀_pos.le
      _ ≤ σ := (Real.le_sqrt (by positivity) hv_pos.le).mpr hv_ge
  have hj1_ge_K1 : (K₁ : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K₁ ≤ j + 1)
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hj1_ge_one : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
  have hσ_ge_16δ : 16 / δ ≤ σ := by
    have hK_raw : 16 / (δ * c₀) ≤ (K₁ : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    have hK_ge := mul_le_mul_of_nonneg_left hK_raw hc₀_pos.le
    rw [show c₀ * (16 / (δ * c₀)) = 16 / δ by field_simp [hc₀_pos.ne']] at hK_ge
    calc 16 / δ ≤ c₀ * (K₁ : ℝ) := hK_ge
      _ ≤ c₀ * ((j + 1 : ℕ) : ℝ) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hj1_ge_K1 hc₀_pos.le
      _ ≤ c₀ * ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hj1_ge_one (by positivity)
      _ ≤ σ := hσ_growth
  have hσ_ge_petrov : 60000 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ σ := by
    have hK_raw : 60000 * Real.log (M : ℝ) / c₀ ≤ (K₁ : ℝ) :=
      (le_max_right _ _).trans (Nat.le_ceil _)
    have hK_ge := mul_le_mul_of_nonneg_left hK_raw hc₀_pos.le
    rw [mul_div_cancel₀ _ hc₀_pos.ne'] at hK_ge
    calc 60000 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ)
        ≤ (c₀ * (K₁ : ℝ)) * ((j + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hK_ge hj1_pos.le
      _ ≤ (c₀ * ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj1_ge_K1 hc₀_pos.le) hj1_pos.le
      _ ≤ σ := hσ_growth
  have hL_ge : (δ / 16) * σ ≤ (L : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left hσ_ge_16δ (show (0 : ℝ) ≤ δ / 8 by positivity)
    rw [show (δ / 8) * (16 / δ) = 2 by field_simp [hδ0.ne']; ring] at h2
    have hlt := Nat.lt_floor_add_one ((δ / 8) * σ)
    dsimp only [L]; linarith
  have hmeas_union : (binomial Δ p).real (↑(Finset.Ico k₀ (k₀ + L)) : Set ℕ) =
      ∑ k ∈ Finset.Ico k₀ (k₀ + L), (binomial Δ p).real {k} := by
    have hset : (↑(Finset.Ico k₀ (k₀ + L)) : Set ℕ) =
        ⋃ k ∈ Finset.Ico k₀ (k₀ + L), ({k} : Set ℕ) := by ext m; simp
    rw [hset, measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  rw [hmeas_union]
  calc (δ / (96 * Real.log (M : ℝ))) * ((j + 1 : ℕ) : ℝ)⁻¹
      = ((δ / 16) * σ) * (1 / (6 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) * σ)) := by
          field_simp [hlogM_pos.ne', hj1_pos.ne', hσ_pos.ne']; ring
    _ ≤ (L : ℝ) * (1 / (6 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) * σ)) :=
        mul_le_mul_of_nonneg_right hL_ge (by positivity)
    _ = ∑ _k ∈ Finset.Ico k₀ (k₀ + L),
          (1 / (6 * Real.log (M : ℝ) * ((j + 1 : ℕ) : ℝ) * σ)) := by simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Ico k₀ (k₀ + L), (binomial Δ p).real {k} :=
        Finset.sum_le_sum fun k hk ↦
          binomial_singleton_ge_inv_succ hp0 hp1 hδ0 hδ1 hM16 hΔ_one hσ_ge_16δ hσ_ge_petrov hk

private lemma ratio_ge_one_sub_of_block_and_prefix {Ω : Type*} {p δ δ₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hδ_le : δ₀ ≤ δ) {M j : ℕ} (hM16 : 16 ≤ M) (hj1 : 1 ≤ j)
    (hM_factor : 1 - δ₀ ≤ Real.sqrt (1 - 1 / (M : ℝ)) * (1 - δ₀ / 2) - 2 / Real.sqrt (M : ℝ))
    {X₀ : ℕ → Ω → ℕ} {ω : Ω}
    (hup_Mj : |bernoulliLilRatio p X₀ (M ^ j) ω| ≤ 1 + 1)
    (hBj_ceil : ((M ^ (j + 1) - M ^ j : ℕ) : ℝ) * p +
      (1 - δ₀ / 2) * Real.sqrt (((M ^ (j + 1) - M ^ j : ℕ) : ℝ) * p * (1 - p)) *
        Real.sqrt (2 * Real.log (Real.log ((M ^ (j + 1) : ℕ) : ℝ))) ≤
      (∑ i ∈ Finset.Ico (M ^ j) (M ^ (j + 1)), X₀ i ω : ℕ)) :
    1 - δ ≤ bernoulliLilRatio p X₀ (M ^ (j + 1)) ω := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMj_ge_16 : 16 ≤ M ^ j :=
    (show 16 ≤ M ^ 1 by simpa using hM16).trans (Nat.pow_le_pow_right (by omega) hj1)
  have hMj1_ge_16 : 16 ≤ M ^ (j + 1) :=
    hMj_ge_16.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))
  let N : ℕ := M ^ (j + 1)
  let Δ : ℕ := M ^ (j + 1) - M ^ j
  let ll : ℝ := Real.log (Real.log (N : ℝ))
  have hle_pow : M ^ j ≤ M ^ (j + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ j)
  have hΔ_cast : (Δ : ℝ) = (1 - 1 / (M : ℝ)) * (N : ℝ) := by
    dsimp only [Δ, N]; rw [Nat.cast_sub hle_pow, pow_succ', Nat.cast_mul]; field_simp [hM_pos.ne']
  have hMj_cast : ((M ^ j : ℕ) : ℝ) = (1 / (M : ℝ)) * (N : ℝ) := by
    dsimp only [N]; rw [pow_succ', Nat.cast_mul]; field_simp [hM_pos.ne']
  have hll_prev_pos : 0 < Real.log (Real.log ((M ^ j : ℕ) : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hMj_ge_16)
  have hll_pos : 0 < ll := lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hMj1_ge_16)
  have hll_mono : Real.log (Real.log ((M ^ j : ℕ) : ℝ)) ≤ ll := by
    dsimp only [ll, N]
    have hcast_le : ((M ^ j : ℕ) : ℝ) ≤ ((M ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hle_pow
    exact Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < M ^ j)))
      (Real.log_le_log (by positivity) hcast_le)
  let D : ℝ := Real.sqrt (2 * (N : ℝ) * p * (1 - p) * ll)
  have hD_pos : 0 < D := by
    dsimp only [D]; have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < M ^ (j + 1))
    positivity
  have hD_sq : D ^ 2 = 2 * (N : ℝ) * p * (1 - p) * ll := Real.sq_sqrt (by positivity)
  let D_prev : ℝ :=
    Real.sqrt (2 * ((M ^ j : ℕ) : ℝ) * p * (1 - p) * Real.log (Real.log ((M ^ j : ℕ) : ℝ)))
  have hD_prev_pos : 0 < D_prev := by
    dsimp only [D_prev]
    have : (0 : ℝ) < ((M ^ j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M ^ j)
    positivity
  have hD_prev_le : D_prev ≤ (1 / Real.sqrt (M : ℝ)) * D := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc D_prev ^ 2
        = 2 * ((M ^ j : ℕ) : ℝ) * p * (1 - p) * Real.log (Real.log ((M ^ j : ℕ) : ℝ)) :=
          Real.sq_sqrt (by positivity)
      _ ≤ 2 * ((M ^ j : ℕ) : ℝ) * p * (1 - p) * ll :=
          mul_le_mul_of_nonneg_left hll_mono (by positivity)
      _ = ((1 / Real.sqrt (M : ℝ)) * D) ^ 2 := by
          rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hM_pos.le, hD_sq, hMj_cast]; ring
  rw [bernoulliLilRatio_apply, abs_div, abs_of_pos hD_prev_pos,
    div_le_iff₀ hD_prev_pos] at hup_Mj
  have hpref_ge : -((2 / Real.sqrt (M : ℝ)) * D) ≤
      (∑ n ∈ Finset.range (M ^ j), (X₀ n ω : ℝ)) - ((M ^ j : ℕ) : ℝ) * p := by
    refine (abs_le.mp ?_).1
    calc |(∑ n ∈ Finset.range (M ^ j), (X₀ n ω : ℝ)) - ((M ^ j : ℕ) : ℝ) * p|
        ≤ 2 * D_prev := by linarith
      _ ≤ 2 * ((1 / Real.sqrt (M : ℝ)) * D) := mul_le_mul_of_nonneg_left hD_prev_le (by norm_num)
      _ = (2 / Real.sqrt (M : ℝ)) * D := by ring
  have hσ_ll_eq : Real.sqrt ((Δ : ℝ) * p * (1 - p)) * Real.sqrt (2 * ll) =
      Real.sqrt (1 - 1 / (M : ℝ)) * D := by
    have h1_nn : 0 ≤ 1 - 1 / (M : ℝ) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ M)) hM_pos.le)
    calc Real.sqrt ((Δ : ℝ) * p * (1 - p)) * Real.sqrt (2 * ll)
        = Real.sqrt (((Δ : ℝ) * p * (1 - p)) * (2 * ll)) :=
          (Real.sqrt_mul (by positivity) (2 * ll)).symm
      _ = Real.sqrt ((1 - 1 / (M : ℝ)) * D ^ 2) := by congr 1; rw [hΔ_cast, hD_sq]; ring
      _ = Real.sqrt (1 - 1 / (M : ℝ)) * D := by rw [Real.sqrt_mul h1_nn, Real.sqrt_sq hD_pos.le]
  have hblock_ge : Real.sqrt (1 - 1 / (M : ℝ)) * (1 - δ₀ / 2) * D ≤
      ((∑ i ∈ Finset.Ico (M ^ j) (M ^ (j + 1)), X₀ i ω : ℕ) : ℝ) - (Δ : ℝ) * p := by
    have h1 : (1 - δ₀ / 2) * (Real.sqrt ((Δ : ℝ) * p * (1 - p)) * Real.sqrt (2 * ll)) ≤
        ((∑ i ∈ Finset.Ico (M ^ j) (M ^ (j + 1)), X₀ i ω : ℕ) : ℝ) - (Δ : ℝ) * p := by
      dsimp only [Δ, ll, N] at *; linarith
    rw [hσ_ll_eq] at h1; linarith
  have hsplit_sum : (∑ n ∈ Finset.range N, (X₀ n ω : ℝ)) - (N : ℝ) * p =
      ((∑ n ∈ Finset.range (M ^ j), (X₀ n ω : ℝ)) - ((M ^ j : ℕ) : ℝ) * p) +
        (((∑ i ∈ Finset.Ico (M ^ j) (M ^ (j + 1)), X₀ i ω : ℕ) : ℝ) - (Δ : ℝ) * p) := by
    have hsum := Finset.sum_range_add_sum_Ico (fun n ↦ (X₀ n ω : ℝ)) hle_pow
    have hN_add : (N : ℝ) = ((M ^ j : ℕ) : ℝ) + (Δ : ℝ) := by
      dsimp only [N, Δ]; rw [Nat.cast_sub hle_pow]; ring
    dsimp only [N]
    rw [← hsum, Nat.cast_sum, show ((M ^ (j + 1) : ℕ) : ℝ) = ((M ^ j : ℕ) : ℝ) + (Δ : ℝ)
      from hN_add]
    ring
  rw [bernoulliLilRatio_apply]
  change 1 - δ ≤ ((∑ n ∈ Finset.range N, (X₀ n ω : ℝ)) - (N : ℝ) * p) / D
  refine (le_div_iff₀ hD_pos).mpr ?_
  calc (1 - δ) * D ≤ (1 - δ₀) * D := mul_le_mul_of_nonneg_right (by linarith) hD_pos.le
    _ ≤ (Real.sqrt (1 - 1 / (M : ℝ)) * (1 - δ₀ / 2) - 2 / Real.sqrt (M : ℝ)) * D :=
        mul_le_mul_of_nonneg_right hM_factor hD_pos.le
    _ ≤ (∑ n ∈ Finset.range N, (X₀ n ω : ℝ)) - (N : ℝ) * p := by rw [hsplit_sum]; linarith

end LowerLilHelpers

namespace iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Upper Khintchine law of the iterated logarithm for Bernoulli sequences**: if `(X n)` are
mutually independent with law `Ber(1, 0, p)` (`0 < p < 1`), then for every `ε > 0`, almost surely
eventually `|bernoulliLilRatio p X N ω| ≤ 1 + ε`. -/
theorem ae_eventually_abs_bernoulliLilRatio_le {p : unitInterval} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in Filter.atTop, |bernoulliLilRatio (p : ℝ) X N ω| ≤ 1 + ε := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  let σ : ℝ := Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hp0 h1p)
  let Y : ℕ → Ω → ℝ := fun n ω ↦ (X n ω : ℝ) - (p : ℝ)
  have hY_meas : ∀ n, AEMeasurable (Y n) P := fun n ↦
    (Measurable.of_discrete.comp_aemeasurable (hX n).aemeasurable).sub_const _
  have hindY : iIndepFun Y P := by
    simpa [Y, Function.comp_def] using
      hindep.comp (fun _ ↦ fun m : ℕ ↦ (m : ℝ) - (p : ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hmeanY : ∀ n, ∫ ω, Y n ω ∂P = 0 := fun n ↦ integral_cast_sub_of_hasLaw_bernoulli (hX n)
  have hbY : ∀ n, ∀ᵐ ω ∂P, |Y n ω| ≤ (1 : ℝ) := fun n ↦
    ae_abs_cast_sub_le_one_of_hasLaw_bernoulli (hX n)
  have hvarY : ∀ n, ∫ ω, Y n ω ^ 2 ∂P ≤ σ ^ 2 := fun n ↦ by
    rw [integral_sq_cast_sub_of_hasLaw_bernoulli (hX n), Real.sq_sqrt (mul_pos hp0 h1p).le]
  filter_upwards [hindY.ae_eventually_abs_sum_range_le_of_abs_le hY_meas hmeanY hbY hvarY
      hσ_pos.le hε] with ω hω
  filter_upwards [hω, eventually_ge_atTop 16] with N hN hN16
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hN16)
  let D : ℝ := Real.sqrt (2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * Real.log (Real.log (N : ℝ)))
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hD_eq : D = Real.sqrt 2 * σ * Real.sqrt ((N : ℝ) * Real.log (Real.log (N : ℝ))) := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
    calc 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * Real.log (Real.log (N : ℝ))
        = 2 * ((p : ℝ) * (1 - (p : ℝ))) * ((N : ℝ) * Real.log (Real.log (N : ℝ))) := by ring
      _ = (Real.sqrt 2 * σ * Real.sqrt ((N : ℝ) * Real.log (Real.log (N : ℝ)))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
            Real.sq_sqrt (mul_pos hp0 h1p).le, Real.sq_sqrt (by positivity)]
  have hsum_eq : ∑ n ∈ Finset.range N, Y n ω =
      (∑ n ∈ Finset.range N, (X n ω : ℝ)) - (N : ℝ) * (p : ℝ) := by simp [Y, Finset.sum_sub_distrib]
  rw [bernoulliLilRatio_apply, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos, hD_eq, ← hsum_eq]
  linarith

/-- **Lower Khintchine law of the iterated logarithm for Bernoulli sequences**: if `(X n)` are
mutually independent with law `Ber(1, 0, p)` (`0 < p < 1`), then for every `δ > 0`, almost surely
`1 - δ ≤ bernoulliLilRatio p X N ω` holds for infinitely many `N : ℕ`. -/
theorem ae_frequently_le_bernoulliLilRatio {p : unitInterval} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∃ᶠ N : ℕ in Filter.atTop, 1 - δ ≤ bernoulliLilRatio (p : ℝ) X N ω := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let X₀ : ℕ → Ω → ℕ := fun n ↦ (hX n).aemeasurable.mk (X n)
  have hX₀_meas : ∀ n, Measurable (X₀ n) := fun n ↦ (hX n).aemeasurable.measurable_mk
  have hX_ae : ∀ n, X n =ᵐ[P] X₀ n := fun n ↦ (hX n).aemeasurable.ae_eq_mk
  have hindep₀ : iIndepFun X₀ P := hindep.congr hX_ae
  have hX₀ : ∀ n, HasLaw (X₀ n) (bernoulliMeasure 1 0 p) P := fun n ↦ (hX n).congr (hX_ae n).symm
  let δ₀ : ℝ := min δ (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_right _ _
  have hδ₀_le : δ₀ ≤ δ := min_le_left _ _
  let M : ℕ := max 16 ⌈(6 / δ₀) ^ 2⌉₊
  have hM16 : 16 ≤ M := le_max_left _ _
  have hMδ : (6 / δ₀) ^ 2 ≤ (M : ℝ) := by
    have hM2 : ⌈(6 / δ₀) ^ 2⌉₊ ≤ M := le_max_right 16 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hM2)
  have hM_factor := geom_factor_ge_one_sub hδ₀_pos hδ₀_half hM16 hMδ
  let T : ℕ → Finset ℕ := fun j ↦ Finset.Ico (M ^ j) (M ^ (j + 1))
  let B : ℕ → Ω → ℕ := fun j ω ↦ ∑ i ∈ T j, X₀ i ω
  have hindB : iIndepFun B P :=
    iIndepFun_sum_finset_of_disjoint hindep₀ hX₀_meas
      (pairwise_disjoint_Ico_pow (by omega : 2 ≤ M))
  let Δ : ℕ → ℕ := fun j ↦ M ^ (j + 1) - M ^ j
  have hB_law : ∀ j, HasLaw (B j) (binomial (Δ j) p) P := fun j ↦ by
    have hcard : (T j).card = Δ j := Nat.card_Ico (M ^ j) (M ^ (j + 1))
    simpa [B, hcard] using hindep₀.hasLaw_sum_finset_bernoulli hX₀ (T j)
  let σ : ℕ → ℝ := fun j ↦ Real.sqrt ((Δ j : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
  let ll : ℕ → ℝ := fun j ↦ Real.log (Real.log ((M ^ (j + 1) : ℕ) : ℝ))
  let k₀ : ℕ → ℕ := fun j ↦
    ⌈(Δ j : ℝ) * (p : ℝ) + (1 - δ₀ / 2) * σ j * Real.sqrt (2 * ll j)⌉₊
  let I : ℕ → Finset ℕ := fun j ↦ Finset.Ico (k₀ j) (k₀ j + ⌊(δ₀ / 8) * σ j⌋₊)
  let E : ℕ → Set Ω := fun j ↦ B j ⁻¹' (I j : Set ℕ)
  have hB_meas : ∀ j, Measurable (B j) := fun j ↦ Finset.measurable_sum (T j) fun i _ ↦ hX₀_meas i
  have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦ MeasurableSet.of_discrete.preimage (hB_meas j)
  have hE_indep : iIndepSet E P := (iIndepSet_iff_meas_biInter hE_meas).mpr fun S ↦
    hindB.measure_inter_preimage_eq_mul S fun _ _ ↦ MeasurableSet.of_discrete
  obtain ⟨c, J₀, hc_pos, hprob_ge⟩ :=
    block_event_prob_ge_inv_succ hp0 hp1 hδ₀_pos hδ₀_half hM16
  have hE_prob : ∀ j ≥ J₀, c * ((j + 1 : ℕ) : ℝ)⁻¹ ≤ P.real (E j) := fun j hj ↦ by
    rw [show P.real (E j) = (binomial (Δ j) p).real (I j : Set ℕ) from
      (hB_law j).measureReal_eq (p := fun m : ℕ ↦ m ∈ (I j : Set ℕ)) MeasurableSet.of_discrete]
    exact hprob_ge j hj
  have hfreqE : ∀ᵐ ω ∂P, ∃ᶠ j : ℕ in Filter.atTop, ω ∈ E j :=
    ae_frequently_of_measure_limsup_eq_one hE_meas (measure_limsup_eq_one hE_meas hE_indep
      (tsum_measure_eq_top_of_eventually_inv_le hc_pos hE_prob))
  filter_upwards [ae_all_iff.mpr hX_ae, hfreqE,
      hindep₀.ae_eventually_abs_bernoulliLilRatio_le hX₀ hp0 hp1 zero_lt_one]
    with ω hω_eq hω_freq hω_up
  rcases Filter.eventually_atTop.mp hω_up with ⟨N₁, hN₁⟩
  rw [Filter.frequently_atTop] at hω_freq ⊢
  intro N₀
  obtain ⟨j, hj_ge, hjE⟩ := hω_freq (max 1 (max N₀ N₁))
  have hj1 : 1 ≤ j := (le_max_left _ _).trans hj_ge
  have hjN0 : N₀ ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj_ge
  have hjN1 : N₁ ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj_ge
  have hj_le_Mj : j ≤ M ^ j :=
    (Nat.le_succ j).trans ((add_one_le_two_pow j).trans (Nat.pow_le_pow_left (by omega) j))
  refine ⟨M ^ (j + 1), hjN0.trans (hj_le_Mj.trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))), ?_⟩
  have hcongr_N : bernoulliLilRatio (p : ℝ) X (M ^ (j + 1)) ω =
      bernoulliLilRatio (p : ℝ) X₀ (M ^ (j + 1)) ω := by simp [bernoulliLilRatio_apply, hω_eq]
  rw [hcongr_N]
  have hBj_ceil : (Δ j : ℝ) * (p : ℝ) + (1 - δ₀ / 2) * σ j * Real.sqrt (2 * ll j) ≤ (B j ω : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Ico.mp hjE).1)
  exact ratio_ge_one_sub_of_block_and_prefix hp0 hp1 hδ₀_le hM16 hj1 hM_factor
    (hN₁ (M ^ j) (hjN1.trans hj_le_Mj)) hBj_ceil

/-- **Lower-tail Khintchine oscillation for Bernoulli sequences**: by symmetry `X' n := 1 - X n`,
for every `δ > 0`, almost surely `bernoulliLilRatio p X N ω ≤ -1 + δ` holds for infinitely many
`N : ℕ`. -/
theorem ae_frequently_bernoulliLilRatio_le {p : unitInterval} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∃ᶠ N : ℕ in Filter.atTop, bernoulliLilRatio (p : ℝ) X N ω ≤ -1 + δ := by
  let X' : ℕ → Ω → ℕ := fun n ω ↦ 1 - X n ω
  have hindep' : iIndepFun X' P := by
    simpa [X', Function.comp_def] using
      hindep.comp (fun _ ↦ fun m : ℕ ↦ 1 - m) (fun _ ↦ Measurable.of_discrete)
  have hX' : ∀ n, HasLaw (X' n) (bernoulliMeasure 1 0 (unitInterval.symm p)) P := fun n ↦
    hasLaw_one_sub_bernoulli (hX n)
  have hq0 : 0 < ((unitInterval.symm p : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; exact sub_pos.mpr hp1
  have hq1 : ((unitInterval.symm p : unitInterval) : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]; linarith
  filter_upwards [ae_all_iff.mpr fun n ↦ ae_le_one_of_hasLaw_bernoulli (hX n),
      hindep'.ae_frequently_le_bernoulliLilRatio hX' hq0 hq1 hδ] with ω hω_le hω_freq
  refine hω_freq.mono fun N hN ↦ ?_
  have hcast_sum : ∑ n ∈ Finset.range N, (X' n ω : ℝ) =
      (N : ℝ) - ∑ n ∈ Finset.range N, (X n ω : ℝ) := by
    have hterm : ∀ n ∈ Finset.range N, (X' n ω : ℝ) = 1 - (X n ω : ℝ) := fun n _ ↦ by
      dsimp only [X']; rw [Nat.cast_sub (hω_le n), Nat.cast_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  have hratio_neg : bernoulliLilRatio ((unitInterval.symm p : unitInterval) : ℝ) X' N ω =
      -bernoulliLilRatio (p : ℝ) X N ω := by
    rw [bernoulliLilRatio_apply, bernoulliLilRatio_apply, unitInterval.coe_symm_eq, hcast_sum]
    have hden :
        2 * (N : ℝ) * (1 - (p : ℝ)) * (1 - (1 - (p : ℝ))) * Real.log (Real.log (N : ℝ)) =
          2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * Real.log (Real.log (N : ℝ)) := by ring
    rw [hden, ← neg_div]; congr 1; ring
  rw [hratio_neg] at hN; linarith

/-- Almost-sure order boundedness and coboundedness of `bernoulliLilRatio` along `Filter.atTop`,
guarding `Filter.limsup` and `Filter.liminf` on the conditionally complete lattice `ℝ`. -/
theorem ae_isBoundedUnder_bernoulliLilRatio {p : unitInterval} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂P,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦ bernoulliLilRatio (p : ℝ) X N ω) ∧
        Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
          (fun N : ℕ ↦ bernoulliLilRatio (p : ℝ) X N ω) ∧
        Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun N : ℕ ↦ bernoulliLilRatio (p : ℝ) X N ω) ∧
        Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
          (fun N : ℕ ↦ bernoulliLilRatio (p : ℝ) X N ω) := by
  filter_upwards [hindep.ae_eventually_abs_bernoulliLilRatio_le hX hp0 hp1 zero_lt_one] with ω hω
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ ↦ bernoulliLilRatio (p : ℝ) X N ω) :=
    ⟨2, by rw [Filter.eventually_map]; exact hω.mono fun _ hN ↦ by linarith [(abs_le.mp hN).2]⟩
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ bernoulliLilRatio (p : ℝ) X N ω) :=
    ⟨-2, by rw [Filter.eventually_map]; exact hω.mono fun _ hN ↦ by linarith [(abs_le.mp hN).1]⟩
  exact ⟨hbdd_le, hbdd_ge.isCoboundedUnder_le, hbdd_ge, hbdd_le.isCoboundedUnder_ge⟩

/-- **Khintchine law of the iterated logarithm (`limsup = 1`)**: for mutually independent
Bernoulli(`p`) random variables `(X n)` with `0 < p < 1`, almost surely
`Filter.limsup (fun N : ℕ ↦ bernoulliLilRatio p X N ω) Filter.atTop = 1`. -/
theorem ae_limsup_bernoulliLilRatio_eq_one {p : unitInterval} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂P, Filter.limsup (fun N : ℕ ↦ bernoulliLilRatio (p : ℝ) X N ω) Filter.atTop = 1 := by
  have hup_all : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ N : ℕ in Filter.atTop,
      |bernoulliLilRatio (p : ℝ) X N ω| ≤ 1 + 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr fun k ↦ hindep.ae_eventually_abs_bernoulliLilRatio_le hX hp0 hp1 (by positivity)
  have hlow_all : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ᶠ N : ℕ in Filter.atTop,
      1 - 1 / ((k : ℝ) + 1) ≤ bernoulliLilRatio (p : ℝ) X N ω :=
    ae_all_iff.mpr fun k ↦ hindep.ae_frequently_le_bernoulliLilRatio hX hp0 hp1 (by positivity)
  filter_upwards [hindep.ae_isBoundedUnder_bernoulliLilRatio hX hp0 hp1, hup_all, hlow_all]
    with ω ⟨hbdd_le, hcobdd_le, _, _⟩ hup hlow
  let L : ℝ := Filter.limsup (fun N : ℕ ↦ bernoulliLilRatio (p : ℝ) X N ω) Filter.atTop
  have htend_inv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_antisymm
    (ge_of_tendsto (by simpa using tendsto_const_nhds.add htend_inv)
      (Filter.Eventually.of_forall fun k ↦
        Filter.limsup_le_of_le hcobdd_le ((hup k).mono fun _ hN ↦ (abs_le.mp hN).2)))
    (le_of_tendsto (by simpa using tendsto_const_nhds.sub htend_inv)
      (Filter.Eventually.of_forall fun k ↦ Filter.le_limsup_of_frequently_le (hlow k) hbdd_le))

/-- **Khintchine law of the iterated logarithm (`liminf = -1`)**: for mutually independent
Bernoulli(`p`) random variables `(X n)` with `0 < p < 1`, almost surely
`Filter.liminf (fun N : ℕ ↦ bernoulliLilRatio p X N ω) Filter.atTop = -1`. -/
theorem ae_liminf_bernoulliLilRatio_eq_neg_one {p : unitInterval} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂P, Filter.liminf (fun N : ℕ ↦ bernoulliLilRatio (p : ℝ) X N ω) Filter.atTop = -1 := by
  have hup_all : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ N : ℕ in Filter.atTop,
      |bernoulliLilRatio (p : ℝ) X N ω| ≤ 1 + 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr fun k ↦ hindep.ae_eventually_abs_bernoulliLilRatio_le hX hp0 hp1 (by positivity)
  have hlow_all : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ᶠ N : ℕ in Filter.atTop,
      bernoulliLilRatio (p : ℝ) X N ω ≤ -1 + 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr fun k ↦ hindep.ae_frequently_bernoulliLilRatio_le hX hp0 hp1 (by positivity)
  filter_upwards [hindep.ae_isBoundedUnder_bernoulliLilRatio hX hp0 hp1, hup_all, hlow_all]
    with ω ⟨_, _, hbdd_ge, hcobdd_ge⟩ hup hlow
  let L : ℝ := Filter.liminf (fun N : ℕ ↦ bernoulliLilRatio (p : ℝ) X N ω) Filter.atTop
  have hL_ge : ∀ k : ℕ, -1 - 1 / ((k : ℝ) + 1) ≤ L := fun k ↦
    Filter.le_liminf_of_le hcobdd_ge ((hup k).mono fun _ hN ↦ by linarith [(abs_le.mp hN).1])
  have htend_inv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_antisymm
    (ge_of_tendsto (by simpa using tendsto_const_nhds.add htend_inv)
      (Filter.Eventually.of_forall fun k ↦ Filter.liminf_le_of_frequently_le (hlow k) hbdd_ge))
    (le_of_tendsto (by simpa using tendsto_const_nhds.sub htend_inv)
      (Filter.Eventually.of_forall hL_ge))

end iIndepFun

/-! ### 5. Nontrivial infinite-product witness and boundary sharpness -/

section Witnesses

/-- **Nontrivial Bernoulli LIL witness**: on the fair-coin infinite product space
`(ℕ → ℕ, (Ber(1, 0, 1/2))^ℕ)`, the coordinate projections `X n ω = ω n` satisfy all hypotheses
and conclusions of the binomial partial-sum law, strong law, De Moivre–Laplace CLT, and exact
Khintchine law of the iterated logarithm (`limsup = 1`, `liminf = -1`). -/
theorem exists_nontrivial_bernoulliLil_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ∃ (P : Measure (ℕ → ℕ)) (X : ℕ → (ℕ → ℕ) → ℕ),
      Nontrivial (ℕ → ℕ) ∧ IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P) ∧
        (∀ N, HasLaw (fun ω ↦ ∑ n ∈ Finset.range N, X n ω) (binomial N p) P) ∧
        (∀ᵐ ω ∂P, Filter.Tendsto
          (fun N : ℕ ↦ (∑ n ∈ Finset.range N, (X n ω : ℝ)) / (N : ℝ))
          Filter.atTop (𝓝 (1 / 2 : ℝ))) ∧
        (∀ᵐ ω ∂P,
          Filter.limsup (fun N : ℕ ↦ bernoulliLilRatio (1 / 2 : ℝ) X N ω) Filter.atTop = 1 ∧
            Filter.liminf (fun N : ℕ ↦ bernoulliLilRatio (1 / 2 : ℝ) X N ω)
              Filter.atTop = -1) := by
  intro p
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p
  let X : ℕ → (ℕ → ℕ) → ℕ := fun n ω ↦ ω n
  have hindX : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p)
      (X := fun _ (m : ℕ) ↦ m) fun _ ↦ measurable_id
  have hlawX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) P := fun n ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p) n).hasLaw
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  have hae_both : ∀ᵐ ω ∂P,
      Filter.limsup (fun N : ℕ ↦ bernoulliLilRatio (1 / 2 : ℝ) X N ω) Filter.atTop = 1 ∧
        Filter.liminf (fun N : ℕ ↦ bernoulliLilRatio (1 / 2 : ℝ) X N ω) Filter.atTop = -1 := by
    filter_upwards [hindX.ae_limsup_bernoulliLilRatio_eq_one hlawX hp0 hp1,
      hindX.ae_liminf_bernoulliLilRatio_eq_neg_one hlawX hp0 hp1] with _ hsup hinf
    exact ⟨hsup, hinf⟩
  exact ⟨P, X, inferInstance, inferInstance, hindX, hlawX,
    hindX.hasLaw_sum_range_bernoulli hlawX, hindX.ae_tendsto_sum_range_bernoulli_div hlawX,
    hae_both⟩

/-- **Boundary sharpness at `p = 0`**: on the degenerate `Ber(1, 0, 0)^ℕ` product space, `(X n)`
are mutually independent with law `Ber(1, 0, 0)`, yet `bernoulliLilRatio 0 X N ω = 0` identically
and `limsup = 1` fails almost surely, confirming that `0 < p` is necessary. -/
theorem not_ae_limsup_bernoulliLilRatio_eq_one_of_zero :
    let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 0
    let X : ℕ → (ℕ → ℕ) → ℕ := fun n ω ↦ ω n
    IsProbabilityMeasure P ∧ iIndepFun X P ∧
      (∀ n, HasLaw (X n) (bernoulliMeasure 1 0 0) P) ∧
      (∀ N ω, bernoulliLilRatio 0 X N ω = 0) ∧
      ¬ (∀ᵐ ω ∂P,
          Filter.limsup (fun N : ℕ ↦ bernoulliLilRatio 0 X N ω) Filter.atTop = 1) := by
  intro P X
  have hindX : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 0)
      (X := fun _ (m : ℕ) ↦ m) fun _ ↦ measurable_id
  have hlawX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 0) P := fun n ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 0) n).hasLaw
  refine ⟨inferInstance, hindX, hlawX, fun N ω ↦ bernoulliLilRatio_zero_left X N ω, ?_⟩
  intro hae; rcases hae.exists with ⟨ω, hω⟩
  simp only [bernoulliLilRatio_zero_left, Filter.limsup_const] at hω; norm_num at hω

/-- **Boundary sharpness at `p = 1`**: on the degenerate `Ber(1, 0, 1)^ℕ` product space, `(X n)`
are mutually independent with law `Ber(1, 0, 1)`, yet `bernoulliLilRatio 1 X N ω = 0` identically
and `limsup = 1` fails almost surely, confirming that `p < 1` is necessary. -/
theorem not_ae_limsup_bernoulliLilRatio_eq_one_of_one :
    let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 1
    let X : ℕ → (ℕ → ℕ) → ℕ := fun n ω ↦ ω n
    IsProbabilityMeasure P ∧ iIndepFun X P ∧
      (∀ n, HasLaw (X n) (bernoulliMeasure 1 0 1) P) ∧
      (∀ N ω, bernoulliLilRatio 1 X N ω = 0) ∧
      ¬ (∀ᵐ ω ∂P,
          Filter.limsup (fun N : ℕ ↦ bernoulliLilRatio 1 X N ω) Filter.atTop = 1) := by
  intro P X
  have hindX : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 1)
      (X := fun _ (m : ℕ) ↦ m) fun _ ↦ measurable_id
  have hlawX : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 1) P := fun n ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 1) n).hasLaw
  refine ⟨inferInstance, hindX, hlawX, fun N ω ↦ bernoulliLilRatio_one_left X N ω, ?_⟩
  intro hae; rcases hae.exists with ⟨ω, hω⟩
  simp only [bernoulliLilRatio_one_left, Filter.limsup_const] at hω; norm_num at hω

end Witnesses

end ProbabilityTheory
