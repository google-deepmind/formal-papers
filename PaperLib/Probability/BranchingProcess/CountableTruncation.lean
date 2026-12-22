module

public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.Probability.BranchingProcess.CountableLimit

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Countable-Offspring Truncation Bounds and Full-Vector Kesten–Stigum Convergence

Establishes exponential offspring truncation, generation-`t` canonical independence, truncated
conditional variance bounds, and the full-vector Kesten–Stigum limit theorem for multitype
stochastic substitution processes with countable choice spaces `[∀ i, Countable (κ i)]`:

1. `truncOffspring`, `truncOffspring_le`, `sum_truncOffspring_le`, and
   `countableOffspringMeanMatrix_truncOffspring_le`: exponential truncation of countable offspring
   maps and dominated-convergence control of the truncated mean matrix.
2. `canonicalGenSigma`, `measurable_canonicalSubstStep_gen`, `canonical_pop_integral_bound`,
   `tsum_lintegral_trunc_noise_sq_le`, `integral_mul_trunc_noise_eq_zero`, and
   `sum_div_pow_le_substMartingale`: generation-`t` canonical `σ`-algebra independence, population
   growth bounds, and summable truncated second-moment noise estimates.
3. `ae_tendsto_div_pow_countable` and `ae_tendsto_sum_div_pow_countable`: almost-sure coordinate and
   total convergence `(α t ω j : ℝ) / ρ ^ t → l j * substLimit α r ρ ω` under first-moment
   summability alone via path-law transfer and exponential truncation at `ρ ^ t`.

Every theorem in this module is proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.truncOffspring`, `ProbabilityTheory.truncOffspring_def`,
  `ProbabilityTheory.truncOffspring_le`, `ProbabilityTheory.sum_truncOffspring_le`,
  `ProbabilityTheory.countableOffspringMeanMatrix_truncOffspring_le`
* `ProbabilityTheory.canonicalGenSigma`, `ProbabilityTheory.canonicalGenSigma_def`,
  `ProbabilityTheory.canonicalGenSigma_le_succ`, `ProbabilityTheory.canonicalGenSigma_le`,
  `ProbabilityTheory.measurable_canonicalSubstStep_gen`
* `ProbabilityTheory.canonical_pop_integral_bound`,
  `ProbabilityTheory.tsum_lintegral_trunc_noise_sq_le`,
  `ProbabilityTheory.integral_mul_trunc_noise_eq_zero`,
  `ProbabilityTheory.sum_div_pow_le_substMartingale`
* `ProbabilityTheory.ae_tendsto_div_pow_countable`,
  `ProbabilityTheory.ae_tendsto_sum_div_pow_countable`

## References

* Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai, Yu-Liang Wu, *Projected Spread Models*,
  arXiv:2501.01091 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Exponential truncation bounds and canonical single-step variance -/

section TruncationHelpers

private lemma integrable_of_bdd {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  .of_bound hf.aestronglyMeasurable C (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))

private lemma integrable_sq_of_bdd {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable (fun ω ↦ (f ω) ^ 2) μ :=
  integrable_of_bdd (hf.pow_const 2) (C := C ^ 2) fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2

private lemma summable_pmf_mul_of_le {α : Type*} (q : PMF α) {f g : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hle : ∀ a, f a ≤ g a) (hs : Summable fun a ↦ (q a).toReal * g a) :
    Summable fun a ↦ (q a).toReal * f a :=
  .of_nonneg_of_le (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hf a))
    (fun a ↦ mul_le_mul_of_nonneg_left (hle a) ENNReal.toReal_nonneg) hs

private lemma summable_pmf_mul_indicator {α : Type*} (q : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hs : Summable fun a ↦ (q a).toReal * f a) (U : Set α) :
    Summable fun a ↦ (q a).toReal * U.indicator f a :=
  summable_pmf_mul_of_le q (fun a ↦ Set.indicator_nonneg (fun _ _ ↦ hf _) a)
    (fun a ↦ Set.indicator_le_self' (fun _ _ ↦ hf _) a) hs

private lemma tsum_pmf_mul_ofReal {α : Type*} (q : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hs : Summable fun a ↦ (q a).toReal * f a) :
    (∑' a : α, q a * ENNReal.ofReal (f a)) = ENNReal.ofReal (∑' a : α, (q a).toReal * f a) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hf a)) hs]
  exact tsum_congr fun a ↦ by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (q.apply_ne_top a)]

/-- Upper bound on the total normalized population `(∑ i, x i) / ρ ^ t` by a scalar multiple of the
Kesten–Stigum projection `(∑ i, x i * r i) / ρ ^ t` whenever `r` is strictly positive. -/
theorem sum_div_pow_le_substMartingale {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℕ) {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (t : ℕ) :
    (∑ i : ι, (x i : ℝ)) / ρ ^ t ≤
      (Finset.univ.inf' Finset.univ_nonempty r)⁻¹ * ((∑ i : ι, (x i : ℝ) * r i) / ρ ^ t) := by
  set rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i
  rw [← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (pow_nonneg hρ0 t)
  exact (show (x i : ℝ) = rmin⁻¹ * ((x i : ℝ) * rmin) by field_simp [hrmin.ne']).le.trans <| by
    gcongr; exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Truncated offspring map zeroing out draws whose total offspring size `∑ l, offspring i k l`
exceeds the cutoff `B`. -/
def truncOffspring {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (B : ℝ) (i : ι) (k : κ i) : ι → ℕ :=
  have := Classical.propDecidable; if ∑ l : ι, (offspring i k l : ℝ) ≤ B then offspring i k else 0

/-- Definitional unfolding of `truncOffspring`. -/
theorem truncOffspring_def {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (B : ℝ) (i : ι) (k : κ i) :
    truncOffspring offspring B i k =
      have := Classical.propDecidable
      if ∑ l : ι, (offspring i k l : ℝ) ≤ B then offspring i k else 0 := by
  rfl

/-- Coordinatewise domination `truncOffspring offspring B i k j ≤ offspring i k j`. -/
theorem truncOffspring_le {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (B : ℝ) (i : ι) (k : κ i) (j : ι) :
    truncOffspring offspring B i k j ≤ offspring i k j := by
  dsimp only [truncOffspring]; split_ifs <;> simp

/-- Total truncated offspring bound `∑ l, truncOffspring offspring B i k l ≤ B` for `0 ≤ B`. -/
theorem sum_truncOffspring_le {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) {B : ℝ} (hB : 0 ≤ B) (i : ι) (k : κ i) :
    ∑ l : ι, (truncOffspring offspring B i k l : ℝ) ≤ B := by
  dsimp only [truncOffspring]; split_ifs with h <;> simp [h, hB]

/-- First-moment summability, entrywise monotonicity, and exact tail formula for the truncated
offspring mean matrix `countableOffspringMeanMatrix p (truncOffspring offspring B)`. -/
theorem countableOffspringMeanMatrix_truncOffspring_le {ι : Type*} [Fintype ι]
    {κ : ι → Type*} (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (B : ℝ) (i j : ι) :
    Summable (fun k ↦ (p i k).toReal * (truncOffspring offspring B i k j : ℝ)) ∧
      countableOffspringMeanMatrix p (truncOffspring offspring B) i j ≤
        countableOffspringMeanMatrix p offspring i j ∧
      countableOffspringMeanMatrix p offspring i j -
          countableOffspringMeanMatrix p (truncOffspring offspring B) i j =
        ∑' k : κ i, (p i k).toReal * {k : κ i | B < ∑ l : ι, (offspring i k l : ℝ)}.indicator
          (fun k ↦ (offspring i k j : ℝ)) k := by
  classical
  have hle (k) : (truncOffspring offspring B i k j : ℝ) ≤ (offspring i k j : ℝ) :=
    Nat.cast_le.mpr (truncOffspring_le _ B i k j)
  have hs := summable_pmf_mul_of_le (p i) (fun _ ↦ Nat.cast_nonneg _) hle (hsumm i j)
  refine ⟨hs, ?_, ?_⟩
  · simpa only [countableOffspringMeanMatrix_apply] using
      hs.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hle k) ENNReal.toReal_nonneg) (hsumm i j)
  · simp only [countableOffspringMeanMatrix_apply]; rw [← (hsumm i j).tsum_sub hs]
    exact tsum_congr fun k ↦ by
      dsimp only [truncOffspring]; split_ifs with hk
      · simp [not_lt.mpr hk]
      · simp [lt_of_not_ge hk]

private lemma tsum_ennreal_indicator_pow_lt_le {ρ S : ℝ} (hρ : 1 < ρ) :
    (∑' t : ℕ, {t : ℕ | ρ ^ t < S}.indicator (fun t ↦ ENNReal.ofReal (ρ ^ t)) t) ≤
      ENNReal.ofReal ((ρ / (ρ - 1)) * S) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have hρs : 0 < ρ - 1 := sub_pos.mpr hρ
  by_cases hS1 : S ≤ 1; · simp [Set.indicator_of_notMem, hS1.trans (one_le_pow₀ hρ.le)]
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hρ).eventually_ge_atTop S)
  have hex : ∃ t : ℕ, S ≤ ρ ^ t := ⟨N₀, hN₀ N₀ le_rfl⟩; let N := Nat.find hex
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ by
    have hs : S ≤ ρ ^ N := Nat.find_spec hex; rw [h, pow_zero] at hs; linarith
  rw [tsum_eq_sum (s := Finset.range N) fun t ht ↦ Set.indicator_of_notMem (by
    simp only [Set.mem_ofPred_eq, not_lt]
    exact (Nat.find_spec hex).trans (pow_le_pow_right₀ hρ.le
      (not_lt.mp (Finset.mem_range.not.mp ht)))) _]
  refine (Finset.sum_le_sum fun t _ ↦ Set.indicator_le_self _ _ t).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ pow_nonneg hρ0.le _, geom_sum_eq hρ.ne']
  have hm : ρ ^ (N - 1) < S := not_le.mp (Nat.find_min hex (Nat.sub_lt hN0 zero_lt_one))
  have hpow : ρ ^ N = ρ * ρ ^ (N - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hN0, pow_succ']
  exact ENNReal.ofReal_le_ofReal <| (div_le_div_of_nonneg_right (by linarith : ρ ^ N - 1 ≤ ρ ^ N)
    hρs.le).trans ((by rw [div_eq_mul_inv, hpow]; ring :
      ρ ^ N / (ρ - 1) = (ρ / (ρ - 1)) * ρ ^ (N - 1)) ▸
    mul_le_mul_of_nonneg_left hm.le (div_nonneg hρ0.le hρs.le))

private lemma tsum_ennreal_indicator_le_mul_pow_inv_le {A ρ S : ℝ} (hA : 0 < A) (hρ : 1 < ρ)
    (hS : 0 ≤ S) :
    (∑' t : ℕ, {t : ℕ | S ≤ A * ρ ^ t}.indicator
        (fun t ↦ ENNReal.ofReal (S ^ 2 * (ρ⁻¹) ^ t)) t) ≤
      ENNReal.ofReal (A * (ρ / (ρ - 1)) * S) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have hρs : 0 < ρ - 1 := sub_pos.mpr hρ
  rcases eq_or_lt_of_le hS with rfl | hS_pos; · simp
  obtain ⟨t, ht⟩ :=
    eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hρ).eventually_ge_atTop (S / A))
  let hex : ∃ t : ℕ, S ≤ A * ρ ^ t := ⟨t, (div_le_iff₀' hA).mp (ht t le_rfl)⟩
  let t₀ := Nat.find hex; let g (s : ℕ) : ℝ := S ^ 2 * (ρ⁻¹) ^ s
  have hs_ind (U : Set ℕ) : Summable (U.indicator g) := .of_nonneg_of_le
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
    (fun _ ↦ Set.indicator_le_self' (fun _ _ ↦ by positivity) _)
    ((summable_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ)).mul_left _)
  have hinv_le : (ρ⁻¹) ^ t₀ ≤ A * S⁻¹ := by
    rw [inv_pow]; simpa [inv_div, div_eq_mul_inv] using
      inv_anti₀ (div_pos hS_pos hA) ((div_le_iff₀' hA).mpr (Nat.find_spec hex))
  rw [tsum_congr (g := fun t ↦ ENNReal.ofReal ({t : ℕ | S ≤ A * ρ ^ t}.indicator g t))
      fun t ↦ by by_cases ht' : S ≤ A * ρ ^ t <;> simp [ht', g],
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
      (hs_ind _)]
  refine ENNReal.ofReal_le_ofReal <| ((hs_ind _).tsum_le_tsum (Set.indicator_le_indicator_of_subset
    (s := {t : ℕ | S ≤ A * ρ ^ t}) (t := {t : ℕ | t₀ ≤ t})
    (fun _ hs ↦ not_lt.mp fun hlt ↦ Nat.find_min hex hlt hs) (fun _ ↦ by positivity))
    (hs_ind _)).trans ?_
  have htail : (∑' s : ℕ, {t : ℕ | t₀ ≤ t}.indicator g s) = ∑' m : ℕ, g (m + t₀) := by
    have h := (hs_ind {t : ℕ | t₀ ≤ t}).sum_add_tsum_nat_add t₀
    rw [Finset.sum_eq_zero fun s hs ↦ Set.indicator_of_notMem (by simp [Finset.mem_range.mp hs]) _,
      zero_add] at h
    exact h.symm.trans (tsum_congr fun m ↦ Set.indicator_of_mem (Nat.le_add_left t₀ m) _)
  rw [htail]; simp_rw [g, pow_add, show ∀ m : ℕ, S ^ 2 * ((ρ⁻¹) ^ m * (ρ⁻¹) ^ t₀) =
    (S ^ 2 * (ρ⁻¹) ^ t₀) * (ρ⁻¹) ^ m from fun _ ↦ by ring, tsum_mul_left,
    tsum_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ),
    show (1 - ρ⁻¹)⁻¹ = ρ / (ρ - 1) by field_simp [hρ0.ne', hρs.ne']]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (sq_nonneg S))
    (div_nonneg hρ0.le hρs.le)).trans_eq (by field_simp [hS_pos.ne'])

section CanonicalSigma
variable {ι : Type*} (κ : ι → Type*) [∀ i, MeasurableSpace (κ i)]

/-- Generation-`t` innovation `σ`-algebra on `CanonicalSubstSample ι κ`, generated by coordinates
`(t, i, r)`. -/
@[instance_reducible]
def canonicalGenSigma (t : ℕ) : MeasurableSpace (CanonicalSubstSample ι κ) :=
  ⨆ u ∈ {u : ℕ × ι × ℕ | u.1 = t},
    MeasurableSpace.comap (fun ω : CanonicalSubstSample ι κ ↦ ω u) inferInstance

/-- Definitional unfolding of `canonicalGenSigma`. -/
theorem canonicalGenSigma_def (t : ℕ) :
    canonicalGenSigma κ t =
      ⨆ u ∈ {u : ℕ × ι × ℕ | u.1 = t},
        MeasurableSpace.comap (fun ω : CanonicalSubstSample ι κ ↦ ω u) inferInstance := by
  rfl

/-- Generation-`t` innovations are measurable with respect to `canonicalSubstFiltration κ (t + 1)`.
-/
theorem canonicalGenSigma_le_succ (t : ℕ) :
    canonicalGenSigma κ t ≤ canonicalSubstFiltration κ (t + 1) :=
  iSup₂_le fun _ hu ↦ canonicalSubstFiltration_def (κ := κ) (t + 1) ▸ le_biSup
    (fun v : ℕ × ι × ℕ ↦ MeasurableSpace.comap (fun ω : CanonicalSubstSample ι κ ↦ ω v)
      inferInstance) (by simp only [Set.mem_ofPred_eq] at hu ⊢; omega)

/-- Generation-`t` innovations are measurable with respect to the ambient product `σ`-algebra. -/
theorem canonicalGenSigma_le (t : ℕ) :
    canonicalGenSigma κ t ≤ (inferInstance : MeasurableSpace _) :=
  (canonicalGenSigma_le_succ κ t).trans ((canonicalSubstFiltration κ).le (t + 1))

private lemma measurable_canonicalEval_gen {κ : ι → Type*} [∀ i, MeasurableSpace (κ i)]
    (t : ℕ) (i : ι) (r : ℕ) :
    Measurable[canonicalGenSigma κ t] (fun ω : CanonicalSubstSample ι κ ↦ ω (t, i, r) i) :=
  (measurable_pi_apply i).comp (measurable_iff_comap_le.mpr (le_biSup (fun u : ℕ × ι × ℕ ↦
    MeasurableSpace.comap (fun ω : CanonicalSubstSample ι κ ↦ ω u) inferInstance) rfl))

section
variable {κ} [Fintype ι] (p : ∀ i, PMF (κ i))

private lemma iIndepFun_canonicalCoords :
    iIndepFun (fun u (ω : CanonicalSubstSample ι κ) ↦ ω u) (canonicalSubstMeasure p) := by
  simpa [canonicalSubstMeasure_def] using iIndepFun_infinitePi
    (P := fun _ : ℕ × ι × ℕ ↦ Measure.pi (fun j ↦ (p j).toMeasure))
    (X := fun _ f ↦ f) (fun _ ↦ measurable_id)

private lemma indep_canonicalSubstFiltration_gen (t : ℕ) :
    Indep (canonicalSubstFiltration κ t) (canonicalGenSigma κ t) (canonicalSubstMeasure p) := by
  rw [canonicalSubstFiltration_def]
  exact indep_iSup_of_disjoint (fun u ↦ (measurable_pi_apply u).comap_le)
    (iIndepFun_canonicalCoords p).iIndep (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_irrefl t (h2 ▸ h1))

private lemma indepFun_indicator_gen (t : ℕ) {A : Set (CanonicalSubstSample ι κ)}
    (hA : MeasurableSet[canonicalSubstFiltration κ t] A) {H f : CanonicalSubstSample ι κ → ℝ}
    (hH : Measurable[canonicalSubstFiltration κ t] H) (hf : Measurable[canonicalGenSigma κ t] f) :
    IndepFun (A.indicator H) f (canonicalSubstMeasure p) :=
  indepFun_iff_measure_inter_preimage_eq_mul.mpr fun _ _ hs₁ hs₂ ↦
    (Indep_iff _ _ _).mp (indep_canonicalSubstFiltration_gen p t) _ _ ((hH.indicator hA) hs₁)
      (hf hs₂)

private lemma iIndepFun_canonicalEval_sigma (t : ℕ) :
    iIndepFun (fun q : Σ _ : ι, ℕ ↦ fun ω : CanonicalSubstSample ι κ ↦ ω (t, q.1, q.2) q.1)
      (canonicalSubstMeasure p) :=
  ((iIndepFun_canonicalCoords p).precomp (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all :
    Function.Injective fun q : Σ _ : ι, ℕ ↦ (t, q.1, q.2))).comp
    (fun q f ↦ f q.1) (fun q ↦ measurable_pi_apply q.1)

private lemma map_canonicalEval_eq (t : ℕ) (i : ι) (r : ℕ) :
    (canonicalSubstMeasure p).map (fun ω ↦ ω (t, i, r) i) = (p i).toMeasure := by
  change (canonicalSubstMeasure p).map ((fun f : ∀ j, κ j ↦ f i) ∘ fun ω ↦ ω (t, i, r)) = _
  rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply (t, i, r)),
    show (canonicalSubstMeasure p).map (fun ω ↦ ω (t, i, r)) =
        Measure.pi (fun j ↦ (p j).toMeasure) by
      simpa [canonicalSubstMeasure_def] using Measure.infinitePi_map_eval
        (fun _ : ℕ × ι × ℕ ↦ Measure.pi (fun j ↦ (p j).toMeasure)) (t, i, r),
    (measurePreserving_eval (fun j ↦ (p j).toMeasure) i).map_eq]

end

/-- For fixed generation `t` and parent vector `m : ι → ℕ`, the canonical transition map
`canonicalSubstStep off' t m` is measurable with respect to `canonicalGenSigma κ t`. -/
theorem measurable_canonicalSubstStep_gen {κ : ι → Type*} [Fintype ι] [∀ i, Countable (κ i)]
    [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)]
    (off' : ∀ i, κ i → (ι → ℕ)) (t : ℕ) (m : ι → ℕ) :
    Measurable[canonicalGenSigma κ t] (canonicalSubstStep off' t m) :=
  @measurable_pi_iff _ _ _ (canonicalGenSigma κ t) _ |>.mpr fun j ↦ by
    simp only [canonicalSubstStep_apply]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun q _ ↦
      (measurable_of_countable (fun k ↦ off' i k j)).comp (measurable_canonicalEval_gen t i q)

end CanonicalSigma

private lemma measurable_comp_countable {Ω α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m1 m2 m : MeasurableSpace Ω} {mβ : MeasurableSpace β}
    (hm1 : m1 ≤ m) (hm2 : m2 ≤ m) {γ : Ω → α} (hγ : Measurable[m1] γ)
    {f : α → Ω → β} (hf : ∀ a, Measurable[m2] (f a)) : Measurable[m] (fun ω ↦ f (γ ω) ω) :=
  fun s hs ↦ by
    rw [show (fun ω ↦ f (γ ω) ω) ⁻¹' s = ⋃ a : α, (γ ⁻¹' {a} ∩ f a ⁻¹' s) by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, ha, h⟩ ↦ ha ▸ h⟩]
    exact .iUnion fun a ↦ (hm1 _ (hγ (measurableSet_singleton a))).inter (hm2 _ (hf a hs))

private lemma canonicalSubstStep_bounded_moments {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)]
    (p : ∀ i, PMF (κ i)) (off' : ∀ i, κ i → (ι → ℕ)) {B : ℝ} (hB : 0 ≤ B)
    (hoff' : ∀ i k, ∑ l : ι, (off' i k l : ℝ) ≤ B) (t : ℕ) (n : ι → ℕ) (v : ι → ℝ) :
    let ν := canonicalSubstMeasure p; let M' := countableOffspringMeanMatrix p off'
    let D := fun ω : CanonicalSubstSample ι κ ↦
      (∑ j : ι, (canonicalSubstStep off' t n ω j : ℝ) * v j) - ∑ i : ι, (n i : ℝ) * (M' *ᵥ v) i
    Measurable[canonicalGenSigma κ t] D ∧ (∃ C ≥ 0, ∀ ω, |D ω| ≤ C) ∧ ∫ ω, D ω ∂ν = 0 ∧
      ∫ ω, (D ω) ^ 2 ∂ν ≤ (∑ j : ι, |v j|) ^ 2 * ∑ i : ι, (n i : ℝ) *
        ∑' k : κ i, (p i k).toReal * (∑ l : ι, (off' i k l : ℝ)) ^ 2 := by
  classical
  intro ν M' D; let g (i : ι) (k : κ i) : ℝ := ∑ j : ι, (off' i k j : ℝ) * v j
  let V := ∑ j : ι, |v j|; have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let μX (i : ι) : ℝ := (M' *ᵥ v) i
  have hg_abs (i : ι) (k : κ i) : |g i k| ≤ (∑ l : ι, (off' i k l : ℝ)) * V :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun l ↦ (off' i k l : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)).trans_eq
      (Finset.mul_sum _ _ _).symm
  have hg_bdd (i : ι) (k : κ i) : |g i k| ≤ B * V :=
    (hg_abs i k).trans (mul_le_mul_of_nonneg_right (hoff' i k) hV_nn)
  have hg_int (i : ι) : Integrable (g i) (p i).toMeasure :=
    integrable_of_bdd (measurable_of_countable _) (hg_bdd i)
  have hμX_eq (i : ι) : ∫ k, g i k ∂(p i).toMeasure = μX i := by
    rw [PMF.integral_eq_tsum _ _ (hg_int i)]
    have hs (j : ι) : Summable fun k : κ i ↦ (p i k).toReal * ((off' i k j : ℝ) * v j) :=
      ((summable_pmf_mul_of_le (p i) (fun _ ↦ Nat.cast_nonneg _) (fun k ↦ (Finset.single_le_sum
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)).trans (hoff' i k))
        ((ENNReal.summable_toReal (p i).tsum_coe_ne_top).mul_right B)).mul_right (v j)).congr
        fun _ ↦ by ring
    simp only [smul_eq_mul, g, Finset.mul_sum]; rw [Summable.tsum_finsetSum fun j _ ↦ hs j]
    simp only [μX, Matrix.mulVec, dotProduct, M', countableOffspringMeanMatrix_apply,
      ← tsum_mul_right]; exact Finset.sum_congr rfl fun j _ ↦ tsum_congr fun _ ↦ by ring
  let Y (q : Σ _ : ι, ℕ) (ω : CanonicalSubstSample ι κ) : ℝ := g q.1 (ω (t, q.1, q.2) q.1) - μX q.1
  have hmY_gen (q : Σ _ : ι, ℕ) : Measurable[canonicalGenSigma κ t] (Y q) :=
    ((measurable_of_countable (g q.1)).comp (measurable_canonicalEval_gen t q.1 q.2)).sub
      measurable_const
  have hm_ev (q : Σ _ : ι, ℕ) :=
    (measurable_canonicalEval_gen t q.1 q.2).mono (canonicalGenSigma_le κ t) le_rfl
  have hmY (q) := (hmY_gen q).mono (canonicalGenSigma_le κ t) le_rfl
  have hY_bdd (q : Σ _ : ι, ℕ) (ω) : |Y q ω| ≤ B * V + |μX q.1| :=
    (abs_sub _ _).trans (add_le_add (hg_bdd q.1 _) le_rfl)
  have hY_int (q) : Integrable (Y q) ν := integrable_of_bdd (hmY q) (hY_bdd q)
  have hY_mean (q : Σ _ : ι, ℕ) : ∫ ω, Y q ω ∂ν = 0 := by
    have hmap := (integral_map (hm_ev q).aemeasurable (measurable_of_countable
      (g q.1)).aestronglyMeasurable (μ := ν)).symm.trans
      (by rw [map_canonicalEval_eq p t q.1 q.2, hμX_eq q.1])
    rw [integral_sub (((map_canonicalEval_eq p t q.1 q.2).symm ▸ hg_int q.1).comp_measurable
      (hm_ev q)) (integrable_const _), integral_const, probReal_univ, one_smul, hmap, sub_self]
  have hY_sq_le (q : Σ _ : ι, ℕ) : ∫ ω, (Y q ω) ^ 2 ∂ν ≤
      V ^ 2 * ∑' k : κ q.1, (p q.1 k).toReal * (∑ l : ι, (off' q.1 k l : ℝ)) ^ 2 := by
    have hint_g2 : Integrable (fun ω ↦ (g q.1 (ω (t, q.1, q.2) q.1)) ^ 2) ν :=
      integrable_sq_of_bdd ((measurable_of_countable (g q.1)).comp (hm_ev q))
        fun _ ↦ hg_bdd q.1 _
    have hmap := integral_map (hm_ev q).aemeasurable
      (measurable_of_countable (fun k ↦ (g q.1 k) ^ 2)).aestronglyMeasurable (μ := ν)
    rw [map_canonicalEval_eq p t q.1 q.2] at hmap
    have hs2 : Summable fun k : κ q.1 ↦ (p q.1 k).toReal * (∑ l : ι, (off' q.1 k l : ℝ)) ^ 2 :=
      summable_pmf_mul_of_le (p q.1) (fun _ ↦ sq_nonneg _) (fun k ↦ pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (hoff' q.1 k) 2)
        ((ENNReal.summable_toReal (p q.1).tsum_coe_ne_top).mul_right (B ^ 2))
    have hpt (k : κ q.1) : (g q.1 k) ^ 2 ≤ V ^ 2 * (∑ l : ι, (off' q.1 k l : ℝ)) ^ 2 :=
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hg_abs q.1 k) 2)).trans_eq
        (by ring)
    refine ((integral_mono (integrable_sq_of_bdd (hmY q) (hY_bdd q)) (hint_g2.sub
        ((hY_int q).const_mul (2 * μX q.1))) fun ω ↦ by
          dsimp only [Pi.sub_apply, Y]; linarith [sq_nonneg (μX q.1)]).trans_eq <| by
        simp only [Pi.sub_apply]; rw [integral_sub hint_g2 ((hY_int q).const_mul _),
          integral_const_mul, hY_mean q, mul_zero, sub_zero]).trans ?_
    rw [← hmap, PMF.integral_eq_tsum (p q.1) _
      (integrable_sq_of_bdd (measurable_of_countable _) (hg_bdd q.1))]
    simpa only [smul_eq_mul, ← tsum_mul_left] using (summable_pmf_mul_of_le (p q.1)
      (fun _ ↦ sq_nonneg _) hpt ((hs2.mul_left (V ^ 2)).congr fun _ ↦ by ring)).tsum_le_tsum
      (fun k ↦ (mul_le_mul_of_nonneg_left (hpt k) ENNReal.toReal_nonneg).trans_eq (by ring))
      (hs2.mul_left (V ^ 2))
  let S_idx : Finset (Σ _ : ι, ℕ) := Finset.univ.sigma fun i ↦ Finset.range (n i)
  have hD_eq (ω) : D ω = ∑ q ∈ S_idx, Y q ω := by
    rw [Finset.sum_sigma, show D ω = (∑ i : ι, ∑ r ∈ Finset.range (n i), g i (ω (t, i, r) i)) -
        ∑ i : ι, (n i : ℝ) * μX i by
      dsimp only [D]; simp_rw [canonicalSubstStep_apply, Nat.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨funext hD_eq ▸ Finset.measurable_sum S_idx fun q _ ↦ hmY_gen q,
    ⟨∑ q ∈ S_idx, (B * V + |μX q.1|), Finset.sum_nonneg fun _ _ ↦ by positivity, fun ω ↦
      hD_eq ω ▸ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ hY_bdd q ω)⟩,
    by simp_rw [hD_eq]; rw [integral_finsetSum S_idx fun q _ ↦ hY_int q]
       exact Finset.sum_eq_zero fun q _ ↦ hY_mean q, ?_⟩
  have hY_indep : iIndepFun Y ν := (iIndepFun_canonicalEval_sigma p t).comp
    (fun q k ↦ g q.1 k - μX q.1) (fun q ↦ (measurable_of_countable (g q.1)).sub measurable_const)
  have hprod_int (q₁ q₂) : Integrable (fun ω ↦ Y q₁ ω * Y q₂ ω) ν := integrable_of_bdd
    ((hmY q₁).mul (hmY q₂)) (C := (B * V + |μX q₁.1|) * (B * V + |μX q₂.1|)) fun ω ↦
      (abs_mul _ _).trans_le (mul_le_mul (hY_bdd q₁ ω) (hY_bdd q₂ ω) (abs_nonneg _) (by positivity))
  simp_rw [show ∀ ω, (D ω) ^ 2 = ∑ q₁ ∈ S_idx, ∑ q₂ ∈ S_idx, Y q₁ ω * Y q₂ ω from
    fun ω ↦ by rw [hD_eq ω, sq, Finset.sum_mul_sum]]
  rw [integral_finsetSum S_idx fun q₁ _ ↦ integrable_finsetSum S_idx fun q₂ _ ↦ hprod_int q₁ q₂]
  refine (Finset.sum_congr rfl fun q₁ hq₁ ↦ by
    rw [integral_finsetSum S_idx fun q₂ _ ↦ hprod_int q₁ q₂, Finset.sum_eq_single q₁ (fun q₂ _ hne ↦
      by rw [(hY_indep.indepFun hne.symm).integral_fun_mul_eq_mul_integral
        (hmY q₁).aestronglyMeasurable (hmY q₂).aestronglyMeasurable, hY_mean q₁, zero_mul])
      fun hnot ↦ (hnot hq₁).elim]; simp [sq]).trans_le ((Finset.sum_le_sum fun q _ ↦
      hY_sq_le q).trans_eq ?_)
  rw [Finset.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (∑ _ ∈ Finset.range (n i),
    V ^ 2 * ∑' k : κ i, (p i k).toReal * (∑ l : ι, (off' i k l : ℝ)) ^ 2) = _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma tsum_measure_mul_sum_le {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω}
    {ν : Measure Ω} {γ : Ω → (ι → ℕ)} (hγ : Measurable γ)
    (hint : Integrable (fun ω ↦ ∑ j : ι, (γ ω j : ℝ)) ν)
    {K : ℝ} (hK : ∫ ω, ∑ j : ι, (γ ω j : ℝ) ∂ν ≤ K) (a : ι → ℝ≥0∞) :
    (∑' m : ι → ℕ, ν {ω | γ ω = m} * ∑ i : ι, (m i : ℝ≥0∞) * a i) ≤
      ENNReal.ofReal K * ∑ i : ι, a i := by
  let A (m : ι → ℕ) : Set Ω := {ω | γ ω = m}; have hAm := measurableSet_eq_const_of_measurable hγ
  have hcoord (i : ι) : ∑' m : ι → ℕ, ν (A m) * (m i : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    rw [tsum_congr (g := fun m ↦ ∫⁻ ω in A m, (γ ω i : ℝ≥0∞) ∂ν) fun m ↦ by
        rw [mul_comm, ← setLIntegral_const (A m) (m i : ℝ≥0∞)]
        exact setLIntegral_congr_fun (hAm m) fun ω hω ↦ by have hγm : γ ω = m := hω; rw [hγm],
      ← lintegral_iUnion hAm
        fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2),
      show (⋃ m : ι → ℕ, A m) = Set.univ by ext ω; simp [A], Measure.restrict_univ]
    exact (lintegral_mono fun ω ↦ (ENNReal.ofReal_natCast _).symm.trans_le
      (ENNReal.ofReal_le_ofReal (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.mem_univ i)))).trans <| (ofReal_integral_eq_lintegral_ofReal hint
          (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal hK)
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [ENNReal.tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hcoord i) zero_le

private lemma setLIntegral_ofReal_eq_of_filtration_gen {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, MeasurableSpace (κ i)] (p : ∀ i, PMF (κ i)) (t : ℕ)
    {A : Set (CanonicalSubstSample ι κ)} (hA : MeasurableSet[canonicalSubstFiltration κ t] A)
    {f : CanonicalSubstSample ι κ → ℝ} (hf : Measurable[canonicalGenSigma κ t] f)
    (hnn : ∀ ω, 0 ≤ f ω) (hbf : ∃ C ≥ 0, ∀ ω, |f ω| ≤ C) :
    ∫⁻ ω in A, ENNReal.ofReal (f ω) ∂(canonicalSubstMeasure p) =
      (canonicalSubstMeasure p) A * ENNReal.ofReal (∫ ω, f ω ∂(canonicalSubstMeasure p)) := by
  rcases hbf with ⟨C, _, hC⟩; let ν := canonicalSubstMeasure p
  have hAm := (canonicalSubstFiltration κ).le t A hA
  have hset : ∫ ω in A, f ω ∂ν = ν.real A * ∫ ω, f ω ∂ν := by
    rw [← integral_indicator hAm, ← (by ext ω; by_cases hω : ω ∈ A <;> simp [hω] :
        (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * f ω) = A.indicator f),
      (indepFun_indicator_gen p t hA measurable_const hf).integral_fun_mul_eq_mul_integral
        ((measurable_const.indicator hA).mono ((canonicalSubstFiltration κ).le t)
          le_rfl).aestronglyMeasurable
        (hf.mono (canonicalGenSigma_le κ t) le_rfl).aestronglyMeasurable,
      integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_bdd (μ := ν)
      (hf.mono (canonicalGenSigma_le κ t) le_rfl) hC).integrableOn (.of_forall hnn), hset,
    Measure.real, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top ν A)]

/-- Orthogonality against `ℱ t`-measurable factors for the centered truncated generation-`t`
increment `((∑ j, canonicalSubstStep (truncOffspring offspring B) t (γ ω) ω j * v j) -
∑ i, γ ω i * (M' *ᵥ v) i) / d`. -/
theorem integral_mul_trunc_noise_eq_zero {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) {B : ℝ} (hB : 0 ≤ B)
    (t : ℕ) (γ : CanonicalSubstSample ι κ → (ι → ℕ))
    (hγ : Measurable[canonicalSubstFiltration κ t] γ) (v : ι → ℝ) (d : ℝ)
    {H : CanonicalSubstSample ι κ → ℝ} (hHm : Measurable[canonicalSubstFiltration κ t] H) :
    let off' := truncOffspring offspring B; let M' := countableOffspringMeanMatrix p off'
    let Δ : CanonicalSubstSample ι κ → ℝ := fun ω ↦
      ((∑ j : ι, (canonicalSubstStep off' t (γ ω) ω j : ℝ) * v j) -
        ∑ i : ι, (γ ω i : ℝ) * (M' *ᵥ v) i) / d
    Integrable (fun ω ↦ H ω * Δ ω) (canonicalSubstMeasure p) →
      ∫ ω, H ω * Δ ω ∂(canonicalSubstMeasure p) = 0 := by
  intro off' M' Δ hint_prod; let ν := canonicalSubstMeasure p
  let A (m : ι → ℕ) : Set (CanonicalSubstSample ι κ) := {ω | γ ω = m}
  have hAm_t := measurableSet_eq_const_of_measurable hγ; change ∫ ω, H ω * Δ ω ∂ν = 0
  rw [← Measure.restrict_univ (μ := ν), ← (show (⋃ m, A m) = Set.univ by ext ω; simp [A]),
    integral_iUnion (fun m ↦ (canonicalSubstFiltration κ).le t _ (hAm_t m))
      (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))
      hint_prod.integrableOn]
  suffices ∀ m : ι → ℕ, ∫ ω in A m, H ω * Δ ω ∂ν = 0 by rw [tsum_congr this, tsum_zero]
  intro m; obtain ⟨hmD, _, hDm0, _⟩ :=
    canonicalSubstStep_bounded_moments p off' hB (sum_truncOffspring_le offspring hB) t m v
  rw [← integral_indicator ((canonicalSubstFiltration κ).le t _ (hAm_t m)),
    show (A m).indicator (fun ω ↦ H ω * Δ ω) = fun ω ↦ (A m).indicator H ω *
      (((∑ j : ι, (canonicalSubstStep off' t m ω j : ℝ) * v j) -
        ∑ i : ι, (m i : ℝ) * (M' *ᵥ v) i) / d) from funext fun ω ↦ by
      by_cases hω : ω ∈ A m
      · have hm : γ ω = m := hω; simp [hω, Δ, hm]
      · simp [hω],
    (indepFun_indicator_gen p t (hAm_t m) hHm (hmD.div_const d)).integral_fun_mul_eq_mul_integral
      ((hHm.indicator (hAm_t m)).mono ((canonicalSubstFiltration κ).le t)
        le_rfl).aestronglyMeasurable
      ((hmD.div_const d).mono (canonicalGenSigma_le κ t) le_rfl).aestronglyMeasurable,
    integral_div, hDm0, zero_div, mul_zero]

end TruncationHelpers

/-! ### 2. Full-vector Kesten–Stigum convergence under first-moment summability -/

section FullVectorCountable

private lemma tsum_pmf_mul_ofReal_const_mul {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    {C : ℝ} (hC : 0 ≤ C) (i : ι) :
    (∑' k : κ i, p i k * ENNReal.ofReal (C * ∑ l : ι, (offspring i k l : ℝ))) =
      ENNReal.ofReal (C * ∑' k : κ i, (p i k).toReal * ∑ l : ι, (offspring i k l : ℝ)) := by
  have hs : Summable fun k : κ i ↦ (p i k).toReal * (C * ∑ l : ι, (offspring i k l : ℝ)) :=
    (((summable_sum fun l _ ↦ hsumm i l).congr fun _ ↦ (Finset.mul_sum _ _ _).symm).mul_left
      C).congr fun _ ↦ by ring
  rw [tsum_pmf_mul_ofReal (p i) (fun _ ↦ by positivity) hs, ← tsum_mul_left]
  exact congrArg ENNReal.ofReal (tsum_congr fun _ ↦ by ring)

private lemma tendsto_zero_of_lintegral_sq_tsum_ne_top {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (d : ℕ → Ω → ℝ) (hdm : ∀ t, Measurable (d t))
    (htsum : (∑' t : ℕ, ∫⁻ ω, ENNReal.ofReal ((d t ω) ^ 2) ∂μ) ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ d t ω) atTop (𝓝 0) := by
  have hne : (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal ((d t ω) ^ 2) ∂μ) ≠ ⊤ := (lintegral_tsum fun t ↦
    (ENNReal.measurable_ofReal.comp ((hdm t).pow_const 2)).aemeasurable).trans_ne htsum
  filter_upwards [ae_lt_top (.tsum fun t ↦
    ENNReal.measurable_ofReal.comp ((hdm t).pow_const 2)) hne] with ω hω
  have hs : Summable fun t : ℕ ↦ (d t ω) ^ 2 := by
    simpa [Real.coe_toNNReal _ (sq_nonneg _)] using
      NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hs.tendsto_atTop_zero.sqrt)

private lemma tendsto_inv_pow_smul_pow_eq_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsPrimitive) {r l : ι → ℝ} (hr : ∀ i, 0 < r i)
    {ρ : ℝ} (hρ : 0 < ρ) (hAr : A *ᵥ r = ρ • r) (hlA : l ᵥ* A = ρ • l) (hlr : l ⬝ᵥ r = 1) :
    Tendsto (fun k : ℕ ↦ (ρ⁻¹ ^ k) • A ^ k) atTop (𝓝 (Matrix.vecMulVec r l)) := by
  obtain ⟨r', l', _, _, _, _, _, _, hlim⟩ := Matrix.exists_perronProjection_of_isPrimitive hA
  rw [Matrix.perronRoot_eq_of_isIrreducible_mulVec hA.isIrreducible hρ.le hr hAr] at hlim
  have hpr (k : ℕ) : (ρ⁻¹ ^ k • A ^ k) *ᵥ r = r := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ, mul_smul, Matrix.smul_mulVec, ← smul_mul_assoc,
        ← Matrix.mulVec_mulVec, hAr, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hρ.ne',
        one_smul, ih]
  have hpl (k : ℕ) : l ᵥ* (ρ⁻¹ ^ k • A ^ k) = l := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', mul_smul, Matrix.vecMul_smul, ← mul_smul_comm,
        ← Matrix.vecMul_vecMul, hlA, Matrix.smul_vecMul, smul_smul, inv_mul_cancel₀ hρ.ne',
        one_smul, ih]
  have hvr := tendsto_nhds_unique (((by fun_prop : Continuous fun M : Matrix ι ι ℝ ↦ M *ᵥ r).tendsto
    _).comp hlim) (tendsto_const_nhds.congr fun k ↦ (hpr k).symm)
  have hvl := tendsto_nhds_unique (((by fun_prop : Continuous fun M : Matrix ι ι ℝ ↦ l ᵥ* M).tendsto
    _).comp hlim) (tendsto_const_nhds.congr fun k ↦ (hpl k).symm)
  have hr_eq : (l' ⬝ᵥ r) • r' = r := (funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring).trans hvr
  have hl_eq : (l ⬝ᵥ r') • l' = l := (funext fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring).trans hvl
  have hdot1 : (l' ⬝ᵥ r) * (l ⬝ᵥ r') = 1 := by
    rw [← hr_eq] at hlr; simpa [dotProduct_smul, smul_eq_mul, mul_comm] using hlr
  suffices Matrix.vecMulVec r l = Matrix.vecMulVec r' l' by rwa [this]
  ext i j; rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, ← hr_eq, ← hl_eq]
  dsimp; linear_combination (r' i * l' j) * hdot1

/-- Exponential generation-`t` expectation bound `∫ ω, ∑ i, β t ω i ≤ C * ρ ^ t` and global
integrability for `canonicalSubstProcess offspring n` under `countableOffspringMeanMatrix p
offspring *ᵥ r = ρ • r`. -/
theorem canonical_pop_integral_bound {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → Type*}
    [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hMr : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r) (n : ι → ℕ) :
    let β := canonicalSubstProcess offspring n; let ν := canonicalSubstMeasure p
    let C := (Finset.univ.inf' Finset.univ_nonempty r)⁻¹ * ∫ ω, substMartingale β r ρ 0 ω ∂ν
    0 ≤ C ∧ (∀ t, Integrable (fun ω ↦ ∑ i, (β t ω i : ℝ)) ν) ∧
      ∀ t, ∫ ω, ∑ i, (β t ω i : ℝ) ∂ν ≤ C * ρ ^ t := by
  intro β ν C
  have hcan := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring n
  have h0 : Integrable (fun ω ↦ ∑ i, (β 0 ω i : ℝ)) ν := by
    simp only [β, canonicalSubstProcess_zero]; exact integrable_const _
  exact ⟨mul_nonneg (inv_nonneg.mpr ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      hr i).le) (integral_nonneg fun ω ↦ substMartingale_nonneg β (fun i ↦ (hr i).le) hρ0.le 0 ω),
    integrable_sum_of_integrable_zero_countable hsumm hcan h0,
    fun t ↦ (integral_sum_le_pow_countable hsumm hcan hr hρ0 hMr h0 t).trans_eq (by ring)⟩

private lemma canonical_ae_eventually_trunc_eq {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → Type*}
    [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hMr : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r) (n : ι → ℕ) :
    let β := canonicalSubstProcess offspring n
    ∀ᵐ ω ∂(canonicalSubstMeasure p), ∀ᶠ t in atTop,
      β (t + 1) ω = canonicalSubstStep (truncOffspring offspring (ρ ^ t)) t (β t ω) ω := by
  classical
  intro β; let ν := canonicalSubstMeasure p; have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hcan := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring n
  obtain ⟨hCpop_nn, hβ_int, hβ_bd⟩ := canonical_pop_integral_bound p offspring hsumm hr hρ0 hMr n
  set Cpop := (Finset.univ.inf' Finset.univ_nonempty r)⁻¹ * ∫ ω, substMartingale β r ρ 0 ω ∂ν
  let S (i : ι) (k : κ i) : ℝ := ∑ l : ι, (offspring i k l : ℝ)
  let E (t : ℕ) := {ω : CanonicalSubstSample ι κ |
    β (t + 1) ω ≠ canonicalSubstStep (truncOffspring offspring (ρ ^ t)) t (β t ω) ω}
  suffices (∑' t : ℕ, ν (E t)) ≠ ⊤ from
    (ae_eventually_notMem this).mono fun _ hω ↦ hω.mono fun _ ht ↦ not_ne_iff.mp ht
  have hEt (t : ℕ) : ν (E t) ≤ ∑ i : ι, ENNReal.ofReal Cpop * ∑' k : κ i, p i k *
      {t : ℕ | ρ ^ t < S i k}.indicator (fun s ↦ ENNReal.ofReal (ρ ^ s)) t := by
    let B (m : ι → ℕ) : Set (CanonicalSubstSample ι κ) :=
      ⋃ i : ι, ⋃ q ∈ Finset.range (m i), {ω | ρ ^ t < S i (ω (t, i, q) i)}
    have hsub : E t ⊆ ⋃ m : ι → ℕ, ({ω | β t ω = m} ∩ B m) := fun ω hω ↦ by
      refine Set.mem_iUnion.mpr ⟨β t ω, rfl, ?_⟩; by_contra hnot
      simp only [B, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq] at hnot; push Not at hnot
      refine hω (funext fun j ↦ ?_); dsimp only [β]
      rw [canonicalSubstProcess_succ, canonicalSubstStep_apply, canonicalSubstStep_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q hq ↦ by
        dsimp only [truncOffspring]; split_ifs with h'
        exacts [rfl, (h' (hnot i q (Finset.mem_range.mp hq))).elim]
    have hBm_gen (m : ι → ℕ) : MeasurableSet[canonicalGenSigma κ t] (B m) :=
      .iUnion fun i ↦ .biUnion (Finset.range (m i)).countable_toSet fun q _ ↦
        ((measurable_of_countable (S i)).comp (measurable_canonicalEval_gen t i q))
          measurableSet_Ioi
    have hBm_le (m : ι → ℕ) : ν (B m) ≤
        ∑ i : ι, (m i : ℝ≥0∞) * ∑' k : κ i, {k : κ i | ρ ^ t < S i k}.indicator (p i) k :=
      (measure_iUnion_fintype_le ν _).trans ((Finset.sum_le_sum fun i _ ↦
        measure_biUnion_finset_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        have hev (q : ℕ) : ν {ω | ρ ^ t < S i (ω (t, i, q) i)} =
            ∑' k : κ i, {k : κ i | ρ ^ t < S i k}.indicator (p i) k := by
          change ν ((fun ω ↦ ω (t, i, q) i) ⁻¹' {k : κ i | ρ ^ t < S i k}) = _
          rw [← Measure.map_apply ((measurable_canonicalEval_gen t i q).mono
              (canonicalGenSigma_le κ t) le_rfl) (Set.Countable.measurableSet (Set.to_countable _)),
            map_canonicalEval_eq p t i q, PMF.toMeasure_apply_eq_tsum]
        simp_rw [hev, Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_congr fun m ↦ (Indep_iff _ _ _).mp (indep_canonicalSubstFiltration_gen p t) _ _
      (measurableSet_eq_const_of_measurable (hcan.adapted t) m) (hBm_gen m)]
    refine ((CompleteLattice.summable.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_left (hBm_le m)
      zero_le) CompleteLattice.summable).trans (tsum_measure_mul_sum_le ((hcan.adapted t).mono
      ((canonicalSubstFiltration κ).le t) le_rfl) (hβ_int t) (hβ_bd t) _)).trans_eq ?_
    rw [ENNReal.ofReal_mul hCpop_nn, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← ENNReal.tsum_mul_left]
    exact congrArg _ (tsum_congr fun k ↦ by by_cases hk : ρ ^ t < S i k <;> simp [hk, mul_comm])
  have htot : (∑' t : ℕ, ν (E t)) ≤ ∑ i : ι, ENNReal.ofReal Cpop *
      ENNReal.ofReal ((ρ / (ρ - 1)) * ∑' k : κ i, (p i k).toReal * S i k) := by
    refine (CompleteLattice.summable.tsum_le_tsum hEt CompleteLattice.summable).trans ?_
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [ENNReal.tsum_mul_left, tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ((CompleteLattice.summable.tsum_le_tsum (fun _ ↦
      mul_le_mul_of_nonneg_left (tsum_ennreal_indicator_pow_lt_le hρ) zero_le)
      CompleteLattice.summable).trans_eq (tsum_pmf_mul_ofReal_const_mul p offspring hsumm
        (div_nonneg hρ0.le (sub_pos.mpr hρ).le) i)) zero_le
  exact ne_of_lt (lt_of_le_of_lt htot (ENNReal.sum_lt_top.mpr fun _ _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))

/-- Summable `L^2` bound over all generations `t : ℕ` for the centered truncated noise `Z t` of
any adapted sequence `γ t` whose mean total size satisfies `∫ ω, ∑ j, γ t ω j ≤ Cpop * ρ ^ t`. -/
theorem tsum_lintegral_trunc_noise_sq_le {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    {c ρ Cpop : ℝ} (hc : 0 < c) (hρ : 1 < ρ) (hCpop : 0 ≤ Cpop)
    {γ : ℕ → CanonicalSubstSample ι κ → (ι → ℕ)}
    (hγ_adapt : ∀ t, Measurable[canonicalSubstFiltration κ t] (γ t))
    (hγ_int : ∀ t, Integrable (fun ω ↦ ∑ j : ι, (γ t ω j : ℝ)) (canonicalSubstMeasure p))
    (hγ_bd : ∀ t, ∫ ω, ∑ j : ι, (γ t ω j : ℝ) ∂(canonicalSubstMeasure p) ≤ Cpop * ρ ^ t)
    (v : ι → ℝ) :
    let off_t (t : ℕ) := truncOffspring offspring (c * ρ ^ t)
    let M_t (t : ℕ) := countableOffspringMeanMatrix p (off_t t)
    let Z (t : ℕ) (ω : CanonicalSubstSample ι κ) : ℝ :=
      ((∑ j : ι, (canonicalSubstStep (off_t t) t (γ t ω) ω j : ℝ) * v j) -
        ∑ i : ι, (γ t ω i : ℝ) * (M_t t *ᵥ v) i) / ρ ^ (t + 1)
    (∀ t, Measurable (Z t)) ∧
      (∑' t : ℕ, ∫⁻ ω, ENNReal.ofReal ((Z t ω) ^ 2) ∂(canonicalSubstMeasure p)) ≤
        ENNReal.ofReal ((∑ j : ι, |v j|) ^ 2 * Cpop * ρ⁻¹ ^ 2 * c * (ρ / (ρ - 1)) *
          ∑ i : ι, ∑' k : κ i, (p i k).toReal * ∑ l : ι, (offspring i k l : ℝ)) := by
  classical
  intro off_t M_t Z; let ν := canonicalSubstMeasure p; let ℱ := canonicalSubstFiltration κ
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; let V : ℝ := ∑ j : ι, |v j|
  let S (i : ι) (k : κ i) : ℝ := ∑ l : ι, (offspring i k l : ℝ)
  let D_m (t : ℕ) (m : ι → ℕ) (ω : CanonicalSubstSample ι κ) : ℝ :=
    (∑ j : ι, (canonicalSubstStep (off_t t) t m ω j : ℝ) * v j) -
      ∑ i : ι, (m i : ℝ) * (M_t t *ᵥ v) i
  have hBt (t : ℕ) : 0 ≤ c * ρ ^ t := by positivity
  have hmZ (t : ℕ) : Measurable (Z t) := .div_const (fun s hs ↦ by
    rw [show (fun ω ↦ D_m t (γ t ω) ω) ⁻¹' s = ⋃ m : ι → ℕ, ({ω | γ t ω = m} ∩ (D_m t m ⁻¹' s)) by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hm, h⟩ ↦ hm.symm ▸ h⟩]
    exact .iUnion fun m ↦ (measurableSet_eq_const_of_measurable ((hγ_adapt t).mono (ℱ.le t) le_rfl)
      m).inter ((canonicalSubstStep_bounded_moments p (off_t t) (hBt t)
        (sum_truncOffspring_le offspring (hBt t)) t m v).1.mono (canonicalGenSigma_le κ t) le_rfl
        hs)) _
  refine ⟨hmZ, ?_⟩
  have hZt (t : ℕ) : ∫⁻ ω, ENNReal.ofReal ((Z t ω) ^ 2) ∂ν ≤
      ENNReal.ofReal (V ^ 2 * Cpop * ρ⁻¹ ^ 2) * ∑ i : ι, ∑' k : κ i, p i k *
        {t : ℕ | S i k ≤ c * ρ ^ t}.indicator
          (fun s ↦ ENNReal.ofReal ((S i k) ^ 2 * (ρ⁻¹) ^ s)) t := by
    let A (m : ι → ℕ) := {ω : CanonicalSubstSample ι κ | γ t ω = m}
    have hAm_t (m) := measurableSet_eq_const_of_measurable (hγ_adapt t) m
    have hAm (m) := ℱ.le t _ (hAm_t m)
    rw [← Measure.restrict_univ (μ := ν), ← (show (⋃ m, A m) = Set.univ by ext ω; simp [A]),
      lintegral_iUnion hAm fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)]
    have hslice (m : ι → ℕ) : ∫⁻ ω in A m, ENNReal.ofReal ((Z t ω) ^ 2) ∂ν ≤
        ENNReal.ofReal ((ρ ^ (t + 1))⁻¹ ^ 2 * V ^ 2) * (ν (A m) * ∑ i : ι, (m i : ℝ≥0∞) *
          ENNReal.ofReal (∑' k : κ i, (p i k).toReal * (∑ l : ι, (off_t t i k l : ℝ)) ^ 2)) := by
      obtain ⟨hmD, ⟨C, _, hCb⟩, _, hDsq⟩ := canonicalSubstStep_bounded_moments p (off_t t) (hBt t)
        (sum_truncOffspring_le offspring (hBt t)) t m v
      rw [setLIntegral_congr_fun (hAm m) (g := fun ω ↦ ENNReal.ofReal (((ρ ^ (t + 1))⁻¹ ^ 2) *
          (D_m t m ω) ^ 2)) fun ω hω ↦ by
            have hγm : γ t ω = m := hω; simp only [Z, D_m, hγm, div_eq_inv_mul, mul_pow],
        setLIntegral_ofReal_eq_of_filtration_gen p t (hAm_t m) ((hmD.pow_const 2).const_mul _)
          (fun _ ↦ by positivity) ⟨(ρ ^ (t + 1))⁻¹ ^ 2 * C ^ 2, by positivity, fun ω ↦ by
            rw [abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left
              (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCb ω) 2) (sq_nonneg _)⟩,
        integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hDsq (sq_nonneg _))) zero_le).trans_eq ?_
      rw [← mul_assoc ((ρ ^ (t + 1))⁻¹ ^ 2), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (tsum_nonneg fun _ ↦ by positivity)), mul_left_comm (ν (A m)), Finset.mul_sum]
      exact congrArg (ENNReal.ofReal _ * ·) (by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast])
    calc ∑' m : ι → ℕ, ∫⁻ ω in A m, ENNReal.ofReal ((Z t ω) ^ 2) ∂ν
        ≤ ENNReal.ofReal ((ρ ^ (t + 1))⁻¹ ^ 2 * V ^ 2) * (ENNReal.ofReal (Cpop * ρ ^ t) *
            ∑ i : ι, ENNReal.ofReal (∑' k : κ i,
              (p i k).toReal * (∑ l : ι, (off_t t i k l : ℝ)) ^ 2)) := by
          refine (CompleteLattice.summable.tsum_le_tsum hslice CompleteLattice.summable).trans ?_
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (tsum_measure_mul_sum_le
            ((hγ_adapt t).mono (ℱ.le t) le_rfl) (hγ_int t) (hγ_bd t) _) zero_le
      _ = _ := by
          have hpow : ((ρ ^ (t + 1))⁻¹ ^ 2 * V ^ 2) * (Cpop * ρ ^ t) =
              (V ^ 2 * Cpop * ρ⁻¹ ^ 2) * (ρ⁻¹) ^ t := by
            rw [pow_succ]; simp only [inv_pow]; field_simp [hρ0.ne']; ring
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hpow, ENNReal.ofReal_mul
            (by positivity), Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hs_sq : Summable fun k : κ i ↦
              (p i k).toReal * ((ρ⁻¹) ^ t * (∑ l : ι, (off_t t i k l : ℝ)) ^ 2) :=
            summable_pmf_mul_of_le (p i) (fun _ ↦ by positivity) (fun k ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
                (sum_truncOffspring_le offspring (hBt t) i k) 2) (by positivity))
              ((ENNReal.summable_toReal (p i).tsum_coe_ne_top).mul_right
                ((ρ⁻¹) ^ t * (c * ρ ^ t) ^ 2))
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← tsum_mul_left,
            tsum_congr (fun _ ↦ mul_left_comm _ _ _),
            ← tsum_pmf_mul_ofReal (p i) (fun _ ↦ by positivity) hs_sq]
          exact congrArg _ (tsum_congr fun k ↦ by
            by_cases hk : S i k ≤ c * ρ ^ t
            · rw [Set.indicator_of_mem (show t ∈ {s : ℕ | S i k ≤ c * ρ ^ s} from hk)]
              simp only [off_t, truncOffspring, S, hk, ↓reduceIte, mul_comm ((ρ⁻¹) ^ t)]
            · simp [off_t, truncOffspring, S, hk])
  calc ∑' t : ℕ, ∫⁻ ω, ENNReal.ofReal ((Z t ω) ^ 2) ∂ν
      ≤ ENNReal.ofReal (V ^ 2 * Cpop * ρ⁻¹ ^ 2) * ∑ i : ι, ∑' k : κ i, p i k *
          ∑' t : ℕ, {t : ℕ | S i k ≤ c * ρ ^ t}.indicator
            (fun s ↦ ENNReal.ofReal ((S i k) ^ 2 * (ρ⁻¹) ^ s)) t := by
        refine (CompleteLattice.summable.tsum_le_tsum hZt CompleteLattice.summable).trans_eq ?_
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
          rw [tsum_comm]; exact tsum_congr fun _ ↦ ENNReal.tsum_mul_left)
    _ ≤ ENNReal.ofReal (V ^ 2 * Cpop * ρ⁻¹ ^ 2) *
          ∑ i : ι, ENNReal.ofReal (c * (ρ / (ρ - 1)) * ∑' k : κ i, (p i k).toReal * S i k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          (CompleteLattice.summable.tsum_le_tsum (fun _ ↦ mul_le_mul_of_nonneg_left
            (tsum_ennreal_indicator_le_mul_pow_inv_le hc hρ
              (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) zero_le)
            CompleteLattice.summable).trans_eq (tsum_pmf_mul_ofReal_const_mul p offspring hsumm
              (mul_nonneg hc.le (div_nonneg hρ0.le (sub_pos.mpr hρ).le)) i)) zero_le
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (mul_nonneg hc.le
            (div_nonneg hρ0.le (sub_pos.mpr hρ).le)) (tsum_nonneg fun _ ↦ mul_nonneg
            ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))),
          ← ENNReal.ofReal_mul (by positivity), ← Finset.mul_sum]
        exact congrArg ENNReal.ofReal (by ring)

private lemma canonical_ae_tendsto_one_step_div_pow_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hMr : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r) (n : ι → ℕ) (v : ι → ℝ) :
    let β := canonicalSubstProcess offspring n; let M := countableOffspringMeanMatrix p offspring
    ∀ᵐ ω ∂(canonicalSubstMeasure p), Tendsto (fun t ↦
      ((∑ j : ι, (β (t + 1) ω j : ℝ) * v j) - ∑ i : ι, (β t ω i : ℝ) * (M *ᵥ v) i) /
        ρ ^ (t + 1)) atTop (𝓝 0) := by
  intro β M; let ν := canonicalSubstMeasure p; have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hcan := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring n
  obtain ⟨hCpop_nn, hβ_int, hβ_bd⟩ := canonical_pop_integral_bound p offspring hsumm hr hρ0 hMr n
  have hsq_bd := tsum_lintegral_trunc_noise_sq_le p offspring hsumm zero_lt_one hρ hCpop_nn
    hcan.adapted hβ_int hβ_bd v
  let M_t (t : ℕ) := countableOffspringMeanMatrix p (truncOffspring offspring (ρ ^ t))
  have hnoise_ae : ∀ᵐ ω ∂ν, Tendsto (fun t ↦
      ((∑ j : ι, (canonicalSubstStep (truncOffspring offspring (ρ ^ t)) t (β t ω) ω j : ℝ) * v j)
        - ∑ i : ι, (β t ω i : ℝ) * (M_t t *ᵥ v) i) / ρ ^ (t + 1)) atTop (𝓝 0) := by
    simpa only [one_mul, M_t] using tendsto_zero_of_lintegral_sq_tsum_ne_top _ hsq_bd.1
      (ne_of_lt (lt_of_le_of_lt hsq_bd.2 ENNReal.ofReal_lt_top))
  have htrunc_lim (i j : ι) : Tendsto (fun t : ℕ ↦ M i j - M_t t i j) atTop (𝓝 0) := by
    simp_rw [M, M_t, (countableOffspringMeanMatrix_truncOffspring_le p offspring hsumm _ i j).2.2]
    refine tsum_zero (α := ℝ) ▸ tendsto_tsum_of_dominated_convergence (hsumm i j) (fun k ↦
      tendsto_const_nhds.congr' <| ((tendsto_pow_atTop_atTop_of_one_lt hρ).eventually_ge_atTop
        (∑ l : ι, (offspring i k l : ℝ))).mono fun t ht ↦ by simp [Set.indicator, not_lt.mpr ht])
      (.of_forall fun _ k ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) k))]
        exact mul_le_mul_of_nonneg_left (Set.indicator_le_self' (fun _ _ ↦ Nat.cast_nonneg _) k)
          ENNReal.toReal_nonneg)
  have hbias_vec (i : ι) : Tendsto (fun t : ℕ ↦ (M_t t *ᵥ v) i - (M *ᵥ v) i) atTop (𝓝 0) := by
    simp_rw [show ∀ t : ℕ, (M_t t *ᵥ v) i - (M *ᵥ v) i = ∑ j : ι, -(M i j - M_t t i j) * v j from
      fun _ ↦ by simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
                 exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦ (htrunc_lim i j).neg.mul_const (v j)
  filter_upwards [canonical_ae_eventually_trunc_eq p offspring hsumm hr hρ hMr n,
    hnoise_ae, ae_tendsto_substLimit_countable hsumm hcan (fun i ↦ (hr i).le) hρ0 hMr]
    with ω htrunc hnoise hW
  have h1 : Tendsto (fun t ↦ (∑ j, ((β (t + 1) ω j : ℝ) -
      (canonicalSubstStep (truncOffspring offspring (ρ ^ t)) t (β t ω) ω j : ℝ)) * v j) /
      ρ ^ (t + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (htrunc.mono fun t ht ↦ by dsimp only [β]; rw [ht]; simp)
  have h3 : Tendsto (fun t : ℕ ↦
      (∑ i : ι, (β t ω i : ℝ) * ((M_t t *ᵥ v) i - (M *ᵥ v) i)) / ρ ^ (t + 1)) atTop (𝓝 0) := by
    simp_rw [show ∀ t : ℕ, (∑ i : ι, (β t ω i : ℝ) * ((M_t t *ᵥ v) i - (M *ᵥ v) i)) / ρ ^ (t + 1)
        = ∑ i : ι, ρ⁻¹ * (((β t ω i : ℝ) / ρ ^ t) * ((M_t t *ᵥ v) i - (M *ᵥ v) i)) from fun _ ↦
      by rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
         rw [pow_succ]; field_simp [hρ0.ne']]
    rw [show (0 : ℝ) = ∑ _i : ι, 0 by simp]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    rw [show (0 : ℝ) = ρ⁻¹ * 0 by simp]
    refine (squeeze_zero_norm (a := fun t ↦ (r i)⁻¹ * substMartingale β r ρ t ω *
      |(M_t t *ᵥ v) i - (M *ᵥ v) i|) (fun t ↦ ?_)
      (by simpa using (hW.const_mul (r i)⁻¹).mul (hbias_vec i).abs)).const_mul ρ⁻¹
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0.le t))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc (β t ω i : ℝ) / ρ ^ t = (r i)⁻¹ * (((β t ω i : ℝ) * r i) / ρ ^ t) := by
          field_simp [(hr i).ne']
      _ ≤ (r i)⁻¹ * substMartingale β r ρ t ω := by
          rw [substMartingale_def]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Finset.single_le_sum
            (fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr l).le) (Finset.mem_univ i))
            (pow_nonneg hρ0.le t)) (inv_nonneg.mpr (hr i).le)
  refine ((h1.add hnoise).add h3).congr (fun t ↦ ?_) |>.trans (by simp)
  rw [← add_div, ← add_div]; congr 1; simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring

private lemma canonical_ae_tendsto_div_pow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    {r l : ι → ℝ} (hr : ∀ i, 0 < r i) (hlr : l ⬝ᵥ r = 1) {ρ : ℝ} (hρ : 1 < ρ)
    (hMr : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hlM : l ᵥ* countableOffspringMeanMatrix p offspring = ρ • l)
    (hprim : (countableOffspringMeanMatrix p offspring).IsPrimitive) (n : ι → ℕ) :
    let β := canonicalSubstProcess offspring n
    ∀ᵐ ω ∂(canonicalSubstMeasure p), ∀ j : ι,
      Tendsto (fun t ↦ (β t ω j : ℝ) / ρ ^ t) atTop (𝓝 (l j * substLimit β r ρ ω)) := by
  intro β; have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  set M := countableOffspringMeanMatrix p offspring
  have hmat := tendsto_inv_pow_smul_pow_eq_vecMulVec hprim hr hρ0 hMr hlM hlr
  set rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i
  have hcan := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring n
  refine ae_all_iff.mpr fun j ↦ ?_; set e : ι → ℝ := Pi.single j (1 : ℝ)
  have hk_step (k : ℕ) : ∀ᵐ ω ∂(canonicalSubstMeasure p), Tendsto (fun t ↦
      ((∑ i, (β (t + k) ω i : ℝ) * e i) - ∑ i, (β t ω i : ℝ) * (M ^ k *ᵥ e) i) /
        ρ ^ (t + k)) atTop (𝓝 0) := by
    induction k with
    | zero => exact .of_forall fun _ ↦ by simp
    | succ k ih =>
      filter_upwards [ih, canonical_ae_tendsto_one_step_div_pow_zero p offspring hsumm hr hρ hMr n
        (M ^ k *ᵥ e)] with ω h_ih h_one
      refine (((tendsto_add_atTop_iff_nat 1).mpr h_ih).add (h_one.const_mul (ρ ^ k)⁻¹)).congr
        (fun t ↦ ?_) |>.trans (by simp)
      rw [show (t + 1) + k = t + (k + 1) by omega,
        show M ^ (k + 1) *ᵥ e = M *ᵥ (M ^ k *ᵥ e) by rw [pow_succ', Matrix.mulVec_mulVec],
        show ρ ^ (t + (k + 1)) = ρ ^ (t + 1) * ρ ^ k by
          rw [show t + (k + 1) = (t + 1) + k by omega, pow_add]]
      field_simp [hρ0.ne']; ring
  filter_upwards [ae_tendsto_substLimit_countable hsumm hcan (fun i ↦ (hr i).le) hρ0 hMr,
    ae_all_iff.mpr hk_step] with ω hW hsub
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hW 1 one_pos
  let M₀ : ℝ := max (rmin⁻¹ * (substLimit β r ρ ω + 1))
    ((Finset.range (T₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T₀)⟩
      (fun t ↦ ∑ i, (β t ω i : ℝ) / ρ ^ t) + 1)
  have hM₀ (t : ℕ) : ∑ i, (β t ω i : ℝ) / ρ ^ t ≤ M₀ := by
    by_cases ht : t < T₀ + 1
    · exact ((Finset.le_sup' (fun s ↦ ∑ i, (β s ω i : ℝ) / ρ ^ s)
        (Finset.mem_range.mpr ht)).trans (lt_add_one _).le).trans (le_max_right _ _)
    · have hWt : substMartingale β r ρ t ω ≤ substLimit β r ρ ω + 1 := by
        have := (Real.dist_eq _ _).symm ▸ hT₀ t (by omega); linarith [(abs_lt.mp this).2]
      exact ((Finset.sum_div (s := Finset.univ) (f := fun i ↦ (β t ω i : ℝ)) (ρ ^ t)).symm ▸
        substMartingale_def β r ρ t ω ▸ sum_div_pow_le_substMartingale (β t ω) hr hρ0.le t).trans
        ((mul_le_mul_of_nonneg_left hWt (inv_nonneg.mpr hrmin.le)).trans (le_max_left _ _))
  have hM0_pos : 0 < M₀ + 1 := add_pos_of_nonneg_of_pos ((Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0.le 0)).trans (hM₀ 0)) zero_lt_one
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr fun i ↦
    (((continuous_apply j |>.comp (continuous_apply (ι := ι) (A := fun _ ↦ ι → ℝ) i)).tendsto
      _).comp hmat).eventually (Metric.ball_mem_nhds _
        (div_pos hε (mul_pos three_pos hM0_pos)))).exists
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (hsub k) (ε / 3) (by positivity)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hW (ε / (3 * (|l j| + 1))) (by positivity)
  refine ⟨max T₁ T₂ + k, fun m hm ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left k _) hm)
  have hsplit : (β (t + k) ω j : ℝ) / ρ ^ (t + k) - l j * substLimit β r ρ ω =
      (((∑ i, (β (t + k) ω i : ℝ) * e i) - ∑ i, (β t ω i : ℝ) * (M ^ k *ᵥ e) i) / ρ ^ (t + k)) +
        (∑ i, ((β t ω i : ℝ) / ρ ^ t) * ((ρ⁻¹ ^ k • M ^ k) i j - r i * l j)) +
        l j * (substMartingale β r ρ t ω - substLimit β r ρ ω) := by
    have h1 : ∑ i, (β (t + k) ω i : ℝ) * e i = (β (t + k) ω j : ℝ) := by simp [e, Pi.single_apply]
    have h2 : (∑ i, (β t ω i : ℝ) * (M ^ k *ᵥ e) i) / ρ ^ (t + k) =
        ∑ i, ((β t ω i : ℝ) / ρ ^ t) * ((ρ⁻¹ ^ k • M ^ k) i j) := by
      simp only [Matrix.mulVec, dotProduct, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, inv_pow,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; field_simp [hρ0.ne']
    have h3 : ∑ i, ((β t ω i : ℝ) / ρ ^ t) * (r i * l j) = l j * substMartingale β r ρ t ω := by
      simp only [substMartingale_def, div_eq_inv_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [h1, sub_div, h2, mul_sub, Finset.sum_sub_distrib, h3]; ring
  rw [Real.dist_eq, hsplit]
  have hb1 : |((∑ i, (β (t + k) ω i : ℝ) * e i) - ∑ i, (β t ω i : ℝ) * (M ^ k *ᵥ e) i) /
      ρ ^ (t + k)| < ε / 3 := by have hlt := hT₁ t (by omega); rwa [Real.dist_eq, sub_zero] at hlt
  have hb2 : |∑ i, ((β t ω i : ℝ) / ρ ^ t) * ((ρ⁻¹ ^ k • M ^ k) i j - r i * l j)| < ε / 3 :=
    calc |∑ i, ((β t ω i : ℝ) / ρ ^ t) * ((ρ⁻¹ ^ k • M ^ k) i j - r i * l j)|
        ≤ ∑ i, ((β t ω i : ℝ) / ρ ^ t) * |(ρ⁻¹ ^ k • M ^ k) i j - r i * l j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun _ _ ↦ by
            rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0.le _))]
      _ ≤ (∑ i, (β t ω i : ℝ) / ρ ^ t) * (ε / (3 * (M₀ + 1))) := by
          rw [Finset.sum_mul]; gcongr with i _; exact (Real.dist_eq _ _ ▸ hk i).le
      _ < (M₀ + 1) * (ε / (3 * (M₀ + 1))) := mul_lt_mul_of_pos_right
          ((hM₀ t).trans_lt (lt_add_one _)) (div_pos hε (mul_pos three_pos hM0_pos))
      _ = ε / 3 := by field_simp [hM0_pos.ne']
  have hb3 : |l j * (substMartingale β r ρ t ω - substLimit β r ρ ω)| < ε / 3 := by
    rw [abs_mul]; have hlt := (Real.dist_eq _ _).symm ▸ hT₂ t (by omega)
    calc |l j| * |substMartingale β r ρ t ω - substLimit β r ρ ω|
        ≤ |l j| * (ε / (3 * (|l j| + 1))) := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
      _ < (|l j| + 1) * (ε / (3 * (|l j| + 1))) := by gcongr; linarith
      _ = ε / 3 := by field_simp [(show |l j| + 1 ≠ 0 by positivity)]
  exact (abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt
    ((abs_add_le _ _).trans (add_lt_add hb1 hb2).le) hb3 |>.trans_eq (by ring))

/-- **Full-vector Kesten–Stigum convergence for countable offspring spaces**: for a primitive
supercritical stochastic substitution process on a finite measure space with countable choice
spaces `[∀ i, Countable (κ i)]`, summable first moments, and normalized positive right and left
Perron eigenvectors `r, l` (`l ⬝ᵥ r = 1`, `M *ᵥ r = ρ • r`, `l ᵥ* M = ρ • l`, `1 < ρ`), every
coordinate `(α t ω j : ℝ) / ρ ^ t` converges almost surely to `l j * substLimit α r ρ ω`. -/
theorem ae_tendsto_div_pow_countable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Countable (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r l : ι → ℝ} (hr : ∀ i, 0 < r i) (hlr : l ⬝ᵥ r = 1) {ρ : ℝ} (hρ : 1 < ρ)
    (hMr : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hlM : l ᵥ* countableOffspringMeanMatrix p offspring = ρ • l)
    (hprim : (countableOffspringMeanMatrix p offspring).IsPrimitive) :
    ∀ᵐ ω ∂μ, ∀ j : ι,
      Tendsto (fun t ↦ (α t ω j : ℝ) / ρ ^ t) atTop (𝓝 (l j * substLimit α r ρ ω)) := by
  have : Nonempty ι := by by_contra! h; simp [dotProduct] at hlr
  let _ : ∀ i, MeasurableSpace (κ i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (κ i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let S_good : Set (ℕ → (ι → ℕ)) := {z | ∀ j : ι, Tendsto (fun t ↦ (z t j : ℝ) / ρ ^ t)
    atTop (𝓝 (l j * substLimit (fun t x ↦ x t) r ρ z))}
  have hm_Good : MeasurableSet S_good := by
    have hm_lim := measurable_substLimit
      (fun t ↦ measurable_pi_apply (X := fun _ : ℕ ↦ ι → ℕ) t) r ρ
    rw [show S_good = ⋂ j : ι, ⋂ m : ℕ, ⋃ N : ℕ, ⋂ t ≥ N,
        {z | |(z t j : ℝ) / ρ ^ t - l j * substLimit (fun t x ↦ x t) r ρ z| <
          1 / ((m : ℝ) + 1)} by
      ext z; simp only [S_good, Metric.tendsto_atTop, Real.dist_eq, Set.mem_ofPred_eq,
        Set.mem_iInter, Set.mem_iUnion]
      refine ⟨fun h j m ↦ h j _ (by positivity), fun h j ε hε ↦ ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := h j m
      exact ⟨N, fun t ht ↦ (hN t ht).trans hm⟩]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.biInter (Set.to_countable _) fun t _ ↦
        (continuous_abs.measurable.comp (((measurable_from_top.comp
          ((measurable_pi_apply j).comp (measurable_pi_apply t))).div_const _).sub
          (hm_lim.const_mul (l j)))) measurableSet_Iio
  refine ae_of_forall_init_eq (hproc.adapted 0) fun n hn ↦ ?_
  let A : Set Ω := {ω | α 0 ω = n}; let μn : Measure Ω := (μ A)⁻¹ • μ.restrict A
  have hAm0 := measurableSet_eq_const_of_measurable (hproc.adapted 0) n
  have : IsProbabilityMeasure μn := ⟨by
    simp only [μn, smul_apply, smul_eq_mul, Measure.restrict_apply .univ, Set.univ_inter]
    exact ENNReal.inv_mul_cancel hn (measure_ne_top μ A)⟩
  have hinit : ∀ᵐ ω ∂μn, α 0 ω = n := by
    rw [ae_iff]; simp [μn, Measure.restrict_apply' (ℱ.le 0 A hAm0),
      show {ω | ¬ α 0 ω = n} ∩ A = ∅ by ext; simp [A]]
  have hcompl := congrArg (fun m : Measure (ℕ → (ι → ℕ)) ↦ m S_goodᶜ)
    (map_process_eq_canonicalSubstProcess_countable
      (isStochasticSubstitutionProcess_cond hproc hAm0) hinit)
  rw [Measure.map_apply (Measurable.of_eval fun t ↦ (hproc.adapted t).mono (ℱ.le t) le_rfl)
      hm_Good.compl,
    Measure.map_apply (Measurable.of_eval fun t ↦
      ((isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring n).adapted
        t).mono ((canonicalSubstFiltration κ).le t) le_rfl) hm_Good.compl] at hcompl
  exact (ae_iff.mpr (hcompl.trans (ae_iff.mp ((canonical_ae_tendsto_div_pow p offspring hsumm hr hlr
    hρ hMr hlM hprim n).mono fun _ hω ↦ hω)))).mono fun _ hω ↦ hω

/-- Total normalized population `(∑ j, (α t ω j : ℝ)) / ρ ^ t` converges almost surely to
`(∑ j, l j) * substLimit α r ρ ω` for countable offspring choice spaces under first-moment
summability. -/
theorem ae_tendsto_sum_div_pow_countable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Countable (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r l : ι → ℝ} (hr : ∀ i, 0 < r i) (hlr : l ⬝ᵥ r = 1) {ρ : ℝ} (hρ : 1 < ρ)
    (hMr : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hlM : l ᵥ* countableOffspringMeanMatrix p offspring = ρ • l)
    (hprim : (countableOffspringMeanMatrix p offspring).IsPrimitive) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ (∑ j, (α t ω j : ℝ)) / ρ ^ t) atTop
      (𝓝 ((∑ j, l j) * substLimit α r ρ ω)) := by
  filter_upwards [ae_tendsto_div_pow_countable hsumm hproc hr hlr hρ hMr hlM hprim] with ω hω
  exact (((continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j).tendsto _).comp
    (tendsto_pi_nhds.mpr hω)).congr (fun _ ↦ by simp [Finset.sum_div]) |>.trans
    (by simp [Finset.sum_mul])

end FullVectorCountable

end ProbabilityTheory
