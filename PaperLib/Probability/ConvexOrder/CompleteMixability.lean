module

public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Beta.Cdf
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Statistics.Dependence.Quadrant.Hoeffding
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Probability.Distributions.Exponential.Quantile

/-!
# Complete Mixability, Antithetic Variance Minimization, and Tail-Splitting Couplings

Complete mixability of real laws, bivariate antithetic variance minimization, sharp Wang–Wang
thresholds for decreasing densities and `Beta(1, β)`, and tail-splitting variance asymptotics.

## Main declarations

* `IsConstantSumCoupling`, `IsCompletelyMixable`, `isCompletelyMixable_uniformMeasure`.
* `exchangeableGaussianWeight`, `isCompletelyMixable_gaussianReal`, `_even_paired`, `_odd_block`.
* `covariance_antitheticCoupling_le`, `variance_add_antitheticCoupling_le`,
  `variance_add_antitheticCoupling_expMeasure_one` (`4 - π ^ 2 / 3 ∈ (0.7101, 0.7102)`).
* `not_isCompletelyMixable_of_pos_tail`, `scaledBetaMeasure`,
  `not_isCompletelyMixable_scaledBetaMeasure_of_lt`,
  `decreasingDensity_ae_eq_const_of_half_le_mean`, `isCompletelyMixable_decreasingStepDensity`.
* `variance_twoRegime_eq`, `variance_selfSimilar_tailSplit`, `tailSplitVar`, `expSmallLPPVar`,
  `paretoSmallLPPVar`.

## References

* Jinghui Chen, Edward Furman, X. Sheldon Lin, *Static marginal expected shortfall: Systemic
  risk measurement under dependence uncertainty*, arXiv:2504.19953 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Complete Mixability Core, Symmetric Laws, and Uniform Laws -/

/-- A family `W : Fin N → Ω → ℝ` on `(Ω, P)` is a **constant-sum coupling** of `ν` with center `c`
if each `W i` is measurable with law `ν` and `∑ i, W i ω = N * c` for all `ω`. -/
def IsConstantSumCoupling {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (ν : Measure ℝ) (c : ℝ) (W : Fin N → Ω → ℝ) : Prop :=
  (∀ i, Measurable (W i)) ∧ (∀ i, P.map (W i) = ν) ∧ (∀ ω, ∑ i : Fin N, W i ω = (N : ℝ) * c)

/-- Definitional expansion of `ProbabilityTheory.IsConstantSumCoupling`. -/
theorem isConstantSumCoupling_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (ν : Measure ℝ) (c : ℝ) (W : Fin N → Ω → ℝ) : IsConstantSumCoupling P ν c W ↔
    (∀ i, Measurable (W i)) ∧ (∀ i, P.map (W i) = ν) ∧ (∀ ω, ∑ i, W i ω = (N : ℝ) * c) := Iff.rfl

@[simp, grind =]
theorem isConstantSumCoupling_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (ν : Measure ℝ) (c : ℝ) (W : Fin N → Ω → ℝ) : IsConstantSumCoupling P ν c W ↔
    (∀ i, Measurable (W i)) ∧ (∀ i, P.map (W i) = ν) ∧ (∀ ω, ∑ i, W i ω = (N : ℝ) * c) := Iff.rfl

/-- Any constant-sum coupling on a probability space has zero sum variance. -/
theorem IsConstantSumCoupling.variance_sum_eq_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} {c : ℝ} {W : Fin N → Ω → ℝ}
    (hW : IsConstantSumCoupling P ν c W) : Var[fun ω ↦ ∑ i : Fin N, W i ω; P] = 0 := by
  rw [show (fun ω ↦ ∑ i : Fin N, W i ω) = fun _ ↦ (N : ℝ) * c from funext hW.2.2,
    variance_eq_integral aemeasurable_const]; simp [integral_const, probReal_univ]

/-- For `1 ≤ N` and integrable `ν`, any constant-sum coupling center equals the mean of `ν`. -/
theorem IsConstantSumCoupling.integral_eq_center {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} {c : ℝ} {W : Fin N → Ω → ℝ}
    (hN : 1 ≤ N) (hν : Integrable id ν) (hW : IsConstantSumCoupling P ν c W) : ∫ x, x ∂ν = c := by
  have hInt : ∀ i : Fin N, Integrable (W i) P := fun i ↦
    (integrable_map_measure aestronglyMeasurable_id (hW.1 i).aemeasurable).mp (hW.2.1 i ▸ hν)
  have hSum : ∑ i : Fin N, ∫ ω, W i ω ∂P = (N : ℝ) * c := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hInt i]
    simp_rw [hW.2.2, integral_const, probReal_univ, one_smul]
  simp_rw [show ∀ i : Fin N, ∫ ω, W i ω ∂P = ∫ x, x ∂ν from fun i ↦ by
      rw [← hW.2.1 i]; exact (integral_map (hW.1 i).aemeasurable aestronglyMeasurable_id).symm,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) hSum

/-- A real law `ν` is **`N`-completely mixable** with center `c` if some probability space supports
an `N`-fold constant-sum coupling of `ν` with sum `N * c`. -/
def IsCompletelyMixable (N : ℕ) (ν : Measure ℝ) (c : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ W : Fin N → Ω → ℝ, IsConstantSumCoupling P ν c W

/-- Definitional expansion of `ProbabilityTheory.IsCompletelyMixable`. -/
theorem isCompletelyMixable_def (N : ℕ) (ν : Measure ℝ) (c : ℝ) : IsCompletelyMixable N ν c ↔
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ ∃ W : Fin N → Ω → ℝ, IsConstantSumCoupling P ν c W := Iff.rfl

@[simp, grind =]
theorem isCompletelyMixable_iff (N : ℕ) (ν : Measure ℝ) (c : ℝ) : IsCompletelyMixable N ν c ↔
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ ∃ W : Fin N → Ω → ℝ, IsConstantSumCoupling P ν c W := Iff.rfl

/-- Complete mixability is equivariant under affine maps `x ↦ a * x + b`. -/
theorem IsCompletelyMixable.affine {N : ℕ} {ν : Measure ℝ} {c : ℝ}
    (h : IsCompletelyMixable N ν c) (a b : ℝ) :
    IsCompletelyMixable N (ν.map fun x ↦ a * x + b) (a * c + b) := by
  rcases h with ⟨Ω, mΩ, P, hP, W, hmeas, hlaw, hsum⟩
  exact ⟨Ω, mΩ, P, hP, fun i ω ↦ a * W i ω + b,
    fun i ↦ (measurable_const.mul (hmeas i)).add measurable_const, fun i ↦ by
      change P.map ((fun x ↦ a * x + b) ∘ W i) = _
      rw [← Measure.map_map (by fun_prop) (hmeas i), hlaw i],
    fun ω ↦ by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum ω, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring⟩

/-- Complete mixability is additive in the index `N`. -/
theorem IsCompletelyMixable.add_index {M N : ℕ} {ν : Measure ℝ} {c : ℝ}
    (hM : IsCompletelyMixable M ν c) (hN : IsCompletelyMixable N ν c) :
    IsCompletelyMixable (M + N) ν c := by
  rcases hM with ⟨Ω₁, _, P₁, _, W₁, hm₁, hl₁, hs₁⟩
  rcases hN with ⟨Ω₂, _, P₂, _, W₂, hm₂, hl₂, hs₂⟩
  let W : Fin (M + N) → Ω₁ × Ω₂ → ℝ := Fin.addCases (fun i ω ↦ W₁ i ω.1) (fun j ω ↦ W₂ j ω.2)
  exact ⟨Ω₁ × Ω₂, Prod.instMeasurableSpace, P₁.prod P₂, inferInstance, W,
    Fin.addCases (fun i ↦ by simp only [W, Fin.addCases_left]; exact (hm₁ i).comp measurable_fst)
      (fun j ↦ by simp only [W, Fin.addCases_right]; exact (hm₂ j).comp measurable_snd),
    Fin.addCases (fun i ↦ by
      simp only [W, Fin.addCases_left]; change (P₁.prod P₂).map (W₁ i ∘ Prod.fst) = ν
      rw [← Measure.map_map (hm₁ i) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
        hl₁]) (fun j ↦ by
      simp only [W, Fin.addCases_right]; change (P₁.prod P₂).map (W₂ j ∘ Prod.snd) = ν
      rw [← Measure.map_map (hm₂ j) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
        hl₂]),
    fun ω ↦ by rw [Fin.sum_univ_add]; simp only [W, Fin.addCases_left, Fin.addCases_right,
      hs₁ ω.1, hs₂ ω.2, Nat.cast_add]; ring⟩

/-- Every probability law symmetric around `c` is `2`-completely mixable with center `c`. -/
theorem isCompletelyMixable_two_of_symmetric {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ}
    (hsym : ν.map (fun x ↦ 2 * c - x) = ν) : IsCompletelyMixable 2 ν c :=
  ⟨ℝ, inferInstance, ν, inferInstance, ![id, fun x ↦ 2 * c - x],
    fun i ↦ by fin_cases i <;> dsimp <;> fun_prop,
    fun i ↦ by fin_cases i; exacts [by simp, by simpa using hsym],
    fun x ↦ by simp [Fin.sum_univ_two]⟩

/-- Every probability law symmetric around `c` is `(2 * k)`-completely mixable for `1 ≤ k`. -/
theorem isCompletelyMixable_two_mul_of_symmetric {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ}
    (hsym : ν.map (fun x ↦ 2 * c - x) = ν) {k : ℕ} (hk : 1 ≤ k) :
    IsCompletelyMixable (2 * k) ν c := by
  induction k, hk using Nat.le_induction with
  | base => simpa using isCompletelyMixable_two_of_symmetric hsym
  | succ _ _ ih =>
    rw [Nat.mul_add, mul_one]; exact ih.add_index (isCompletelyMixable_two_of_symmetric hsym)

private lemma map_eq_uniformMeasure_zero_one_of_Ioo {f : ℝ → ℝ} (hf : Measurable f) (c : ℝ)
    (hlo : ∀ u ∈ Set.Ioc (0 : ℝ) 1, u ≠ c → 0 < f u) (hhi : ∀ u ∈ Set.Ioc (0 : ℝ) 1, f u ≤ 1)
    (hmid : ∀ x ∈ Set.Ioo (0 : ℝ) 1, volume (f ⁻¹' Set.Iic x ∩ Set.Ioc 0 1) = ENNReal.ofReal x) :
    (uniformMeasure 0 1).map f = uniformMeasure 0 1 := by
  apply Measure.eq_of_cdf; ext x
  rw [cdf_eq_real, map_measureReal_apply hf measurableSet_Iic, measureReal_def,
    cdf_uniformMeasure zero_lt_one, show uniformMeasure 0 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) by
      rw [uniformMeasure_eq_smul]; norm_num, Measure.restrict_apply (measurableSet_Iic.preimage hf)]
  by_cases hx0 : x ≤ 0
  · rw [measure_mono_null (s := f ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1) (t := {c})
      (fun u ⟨h1, h2⟩ ↦ by by_contra hne; exact not_lt.mpr (h1.trans hx0) (hlo u h2 hne)) (by simp),
      ENNReal.toReal_zero, ite_eq_left hx0]
  · push Not at hx0; by_cases hx1 : 1 ≤ x
    · rw [show f ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 from
          Set.ext fun u ↦ ⟨fun h ↦ h.2, fun hu ↦ ⟨(hhi u hu).trans hx1, hu⟩⟩, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal zero_le_one, ite_eq_right (not_le.mpr hx0), ite_eq_left hx1]
    · rw [hmid x ⟨hx0, not_le.mp hx1⟩, ENNReal.toReal_ofReal hx0.le,
        ite_eq_right (not_le.mpr hx0), ite_eq_right hx1]; ring

private lemma uniformMeasure_zero_one_cyclic_three :
    IsCompletelyMixable 3 (uniformMeasure 0 1) (1 / 2) := by
  let f₁ : ℝ → ℝ := fun u ↦ if u < 1 / 2 then u + 1 / 2 else u - 1 / 2
  let f₂ : ℝ → ℝ := fun u ↦ if u < 1 / 2 then 1 - 2 * u else 2 - 2 * u
  have hf₁m : Measurable f₁ :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) (by fun_prop)
  have hf₂m : Measurable f₂ :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) (by fun_prop)
  have hlaw₁ : (uniformMeasure 0 1).map f₁ = uniformMeasure 0 1 :=
    map_eq_uniformMeasure_zero_one_of_Ioo hf₁m (1 / 2)
      (fun u hu hne ↦ by
        by_cases h : u < 1 / 2
        · simp only [f₁, h, ite_true]; linarith [hu.1]
        · simp only [f₁, h, ite_false]; exact sub_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hne.symm))
      (fun _ hu ↦ by dsimp [f₁]; split_ifs <;> linarith [hu.1, hu.2]) fun x ⟨hx0, hx1⟩ ↦ by
      by_cases hxh : x < 1 / 2
      · rw [show f₁ ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Icc (1 / 2 : ℝ) (x + 1 / 2) by
            ext u; by_cases h : u < 1 / 2 <;> simp only [mem_inter_iff, mem_preimage, mem_Iic,
              mem_Ioc, mem_Icc, f₁, h, ite_true, ite_false]
            · exact ⟨fun ⟨_, _, _⟩ ↦ by linarith, fun ⟨_, _⟩ ↦ by linarith⟩
            · exact ⟨fun ⟨_, _, _⟩ ↦ ⟨not_lt.mp h, by linarith⟩,
                fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩, Real.volume_Icc]
        congr 1; ring
      · rw [show f₁ ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 =
            Set.Ioc (0 : ℝ) (x - 1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1 by
            ext u; by_cases h : u < 1 / 2 <;> simp only [mem_inter_iff, mem_preimage, mem_Iic,
              mem_Ioc, mem_union, mem_Icc, f₁, h, ite_true, ite_false]
            · exact ⟨fun ⟨_, hu1, _⟩ ↦ Or.inl ⟨hu1, by linarith⟩, fun h' ↦ h'.elim
                (fun ⟨a, _⟩ ↦ ⟨by linarith, a, by linarith⟩) fun ⟨_, _⟩ ↦ by linarith⟩
            · exact ⟨fun ⟨_, _, hu2⟩ ↦ Or.inr ⟨not_lt.mp h, hu2⟩, fun h' ↦ h'.elim
                (fun ⟨_, _⟩ ↦ by linarith) fun ⟨_, b⟩ ↦ ⟨by linarith, by linarith, b⟩⟩,
          measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
            measurableSet_Icc, Real.volume_Ioc, Real.volume_Icc,
          ← ENNReal.ofReal_add (by linarith) (by norm_num)]; congr 1; ring
  have hlaw₂ : (uniformMeasure 0 1).map f₂ = uniformMeasure 0 1 :=
    map_eq_uniformMeasure_zero_one_of_Ioo hf₂m 1
      (fun u hu hne ↦ by
        by_cases h : u < 1 / 2
        · simp only [f₂, h, ite_true]; linarith
        · simp only [f₂, h, ite_false]; linarith [lt_of_le_of_ne hu.2 hne])
      (fun _ hu ↦ by dsimp [f₂]; split_ifs <;> linarith [hu.1, hu.2]) fun x ⟨hx0, hx1⟩ ↦ by
      rw [show f₂ ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 =
          Set.Ico ((1 - x) / 2) (1 / 2) ∪ Set.Icc (1 - x / 2) 1 by
          ext u; by_cases h : u < 1 / 2 <;> simp only [mem_inter_iff, mem_preimage, mem_Iic,
            mem_Ioc, mem_union, mem_Ico, mem_Icc, f₂, h, ite_true, ite_false]
          · exact ⟨fun ⟨_, _, _⟩ ↦ Or.inl ⟨by linarith, trivial⟩, fun h' ↦ h'.elim
              (fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩) fun ⟨_, _⟩ ↦ by linarith⟩
          · exact ⟨fun ⟨_, _, hu2⟩ ↦ Or.inr ⟨by linarith, hu2⟩, fun h' ↦ h'.elim
              (fun ⟨_, b⟩ ↦ b.elim) fun ⟨_, b⟩ ↦ ⟨by linarith, by linarith, b⟩⟩,
        measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
          measurableSet_Icc, Real.volume_Ico, Real.volume_Icc,
        ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  refine ⟨ℝ, inferInstance, uniformMeasure 0 1, inferInstance, ![id, f₁, f₂],
    fun i ↦ by fin_cases i; exacts [measurable_id, hf₁m, hf₂m],
    fun i ↦ by fin_cases i; exacts [by simp, hlaw₁, hlaw₂], fun u ↦ ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, id_eq, f₁, f₂]; split_ifs <;> norm_num <;> ring

/-- `uniformMeasure 0 1` is `N`-completely mixable with center `1 / 2` for every `2 ≤ N`. -/
theorem isCompletelyMixable_uniformMeasure_zero_one {N : ℕ} (hN : 2 ≤ N) :
    IsCompletelyMixable N (uniformMeasure 0 1) (1 / 2) := by
  have h2 : IsCompletelyMixable 2 (uniformMeasure 0 1) (1 / 2) :=
    isCompletelyMixable_two_of_symmetric <| by
      rw [show (fun t : ℝ ↦ 2 * (1 / 2 : ℝ) - t) = fun t ↦ 1 - t from funext fun _ ↦ by ring]
      exact map_eq_uniformMeasure_zero_one_of_Ioo (by fun_prop) 1
        (fun _ hu hne ↦ sub_pos.mpr (lt_of_le_of_ne hu.2 hne)) (fun _ hu ↦ by linarith [hu.1])
        fun x ⟨hx0, hx1⟩ ↦ by
        rw [show (fun t : ℝ ↦ 1 - t) ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Icc (1 - x) 1 by
            ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Icc]
            exact ⟨fun ⟨_, _, hu2⟩ ↦ ⟨by linarith, hu2⟩,
              fun ⟨_, h2⟩ ↦ ⟨by linarith, by linarith, h2⟩⟩, Real.volume_Icc]; congr 1; ring
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hN with rfl | hlt; · exact h2
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | _
    · exact uniformMeasure_zero_one_cyclic_three
    · rw [show n = (n - 2) + 2 by omega]; exact (ih (n - 2) (by omega) (by omega)).add_index h2

/-- Every uniform law `uniformMeasure a b` (`a < b`) is `N`-completely mixable (`2 ≤ N`). -/
theorem isCompletelyMixable_uniformMeasure {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N) :
    IsCompletelyMixable N (uniformMeasure a b) ((a + b) / 2) := by
  have h := (isCompletelyMixable_uniformMeasure_zero_one hN).affine (b - a) a
  rwa [show (uniformMeasure 0 1).map (fun x ↦ (b - a) * x + a) = uniformMeasure a b by
      simpa only [add_comm] using map_uniformMeasure_affine hab,
    show (b - a) * (1 / 2 : ℝ) + a = (a + b) / 2 by ring] at h

/-! ### 2. Exchangeable and Non-Exchangeable Gaussian Zero-Sum Couplings -/

/-- Exchangeable zero-sum Gaussian weight `(N * z i - ∑ j, z j) / √(N * (N - 1))`. -/
def exchangeableGaussianWeight (N : ℕ) (i : Fin N) (z : Fin N → ℝ) : ℝ :=
  ((N : ℝ) * z i - ∑ j : Fin N, z j) / Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))

/-- Definitional expansion of `ProbabilityTheory.exchangeableGaussianWeight`. -/
theorem exchangeableGaussianWeight_def (N : ℕ) (i : Fin N) (z : Fin N → ℝ) :
    exchangeableGaussianWeight N i z =
      ((N : ℝ) * z i - ∑ j : Fin N, z j) / Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) := rfl

@[simp, grind =]
theorem exchangeableGaussianWeight_apply (N : ℕ) (i : Fin N) (z : Fin N → ℝ) :
    exchangeableGaussianWeight N i z =
      ((N : ℝ) * z i - ∑ j : Fin N, z j) / Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) := rfl

/-- The exchangeable Gaussian weights sum identically to `0`. -/
theorem sum_exchangeableGaussianWeight (N : ℕ) (z : Fin N → ℝ) :
    ∑ i : Fin N, exchangeableGaussianWeight N i z = 0 := by
  simp only [exchangeableGaussianWeight_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sub_self, zero_div]

private def exchangeableCoeff (N : ℕ) (i k : Fin N) : ℝ :=
  ((if k = i then (N : ℝ) else 0) - 1) / Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))

private lemma exchangeableGaussianWeight_eq_sum (N : ℕ) (i : Fin N) (z : Fin N → ℝ) :
    exchangeableGaussianWeight N i z = ∑ j : Fin N, exchangeableCoeff N i j * z j := by
  classical
  simp only [exchangeableGaussianWeight_apply, exchangeableCoeff, div_mul_eq_mul_div,
    ← Finset.sum_div, sub_mul, one_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma map_eval_pi_gaussianReal {N : ℕ} (k : Fin N) :
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map (fun z : Fin N → ℝ ↦ z k) =
      gaussianReal 0 1 :=
  (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) k).map_eq

private lemma sum_exchangeableCoeff_mul {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    ∑ k : Fin N, exchangeableCoeff N i k * exchangeableCoeff N j k =
      if i = j then 1 else -1 / ((N : ℝ) - 1) := by
  classical
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  rw [show ∑ k : Fin N, exchangeableCoeff N i k * exchangeableCoeff N j k =
        (∑ k : Fin N, ((if k = i then (N : ℝ) else 0) - 1) *
          ((if k = j then (N : ℝ) else 0) - 1)) / (Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))) ^ 2 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [exchangeableCoeff]; ring,
    show ∑ k : Fin N, ((if k = i then (N : ℝ) else 0) - 1) *
        ((if k = j then (N : ℝ) else 0) - 1) = (if i = j then (N : ℝ) ^ 2 else 0) - (N : ℝ) by
      simp_rw [show ∀ k : Fin N, ((if k = i then (N : ℝ) else 0) - 1) *
          ((if k = j then (N : ℝ) else 0) - 1) = (if k = i then (if k = j then (N : ℝ) ^ 2 else 0)
            else 0) - (if k = i then (N : ℝ) else 0) - (if k = j then (N : ℝ) else 0) + 1 from
          fun _ ↦ by split_ifs <;> ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]; ring, Real.sq_sqrt (mul_pos hN0 hN1).le]
  by_cases hij : i = j
  · simp only [hij, ite_true]; field_simp [hN0.ne', hN1.ne']
  · simp only [hij, ite_false]; field_simp [hN0.ne', hN1.ne']; ring

private lemma hasLaw_finset_sum_mul_pi_gaussianReal {N : ℕ} (a : Fin N → ℝ) (s : Finset (Fin N)) :
    HasLaw (fun z : Fin N → ℝ ↦ ∑ j ∈ s, a j * z j)
      (gaussianReal 0 (NNReal.mk (∑ j ∈ s, (a j) ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) := by
  classical
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  have hind := iIndepFun_pi (μ := fun _ : Fin N ↦ gaussianReal 0 1) (X := fun j x ↦ a j * x)
    fun j ↦ (measurable_const_mul (a j)).aemeasurable
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const.aemeasurable, by simp⟩
  | insert k t hkt ih =>
    have hcoord : HasLaw (fun z : Fin N → ℝ ↦ a k * z k)
        (gaussianReal 0 (NNReal.mk ((a k) ^ 2) (sq_nonneg _))) P := by
      simpa [mul_zero, mul_one] using gaussianReal_const_mul
        (⟨(measurable_pi_apply k).aemeasurable, map_eval_pi_gaussianReal k⟩ :
          HasLaw (fun z : Fin N → ℝ ↦ z k) (gaussianReal 0 1) P) (a k)
    refine ⟨(Finset.measurable_sum _ fun j _ ↦
        (measurable_const_mul (a j)).comp (measurable_pi_apply j)).aemeasurable, ?_⟩
    convert gaussianReal_add_gaussianReal_of_indepFun
      ((show (∑ j ∈ t, fun z : Fin N → ℝ ↦ a j * z j) = fun z ↦ ∑ j ∈ t, a j * z j by ext; simp)
        ▸ (iIndepFun.indepFun_finsetSum_of_notMem hind (s := t) (i := k)
            (fun j ↦ (measurable_const_mul (a j)).comp (measurable_pi_apply j)) hkt).symm)
      hcoord ih using 1
    · congr 1; ext; simp [Finset.sum_insert hkt]
    · congr 1; · ring
      · ext; simp [Finset.sum_insert hkt]

/-- Each coordinate of the exchangeable Gaussian zero-sum coupling has law `gaussianReal 0 1`. -/
theorem map_exchangeableGaussianWeight {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map (exchangeableGaussianWeight N i) =
      gaussianReal 0 1 := by
  rw [show exchangeableGaussianWeight N i = fun z ↦ ∑ j : Fin N, exchangeableCoeff N i j * z j from
      funext (exchangeableGaussianWeight_eq_sum N i),
    (hasLaw_finset_sum_mul_pi_gaussianReal (exchangeableCoeff N i) Finset.univ).map_eq]
  congr 1; ext; change ∑ k : Fin N, (exchangeableCoeff N i k) ^ 2 = 1
  simp_rw [sq]; simpa using sum_exchangeableCoeff_mul hN i i

/-- Distinct exchangeable Gaussian zero-sum coordinates have covariance `-1 / (N - 1)`. -/
theorem covariance_exchangeableGaussianWeight {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    cov[exchangeableGaussianWeight N i, exchangeableGaussianWeight N j;
      Measure.pi fun _ : Fin N ↦ gaussianReal 0 1] = -1 / ((N : ℝ) - 1) := by
  classical
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  have hmem : ∀ (c : Fin N → ℝ) (k : Fin N), MemLp (fun z : Fin N → ℝ ↦ c k * z k) 2 P :=
    fun c k ↦ ((memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply k).aemeasurable
      ).mp (by rw [map_eval_pi_gaussianReal k]; exact memLp_id_gaussianReal' 2 (by simp))).const_mul
      _
  change cov[exchangeableGaussianWeight N i, exchangeableGaussianWeight N j; P] = _
  rw [show exchangeableGaussianWeight N i = ∑ k : Fin N, fun z ↦ exchangeableCoeff N i k * z k by
        ext z; rw [Finset.sum_apply]; exact exchangeableGaussianWeight_eq_sum N i z,
      show exchangeableGaussianWeight N j = ∑ k : Fin N, fun z ↦ exchangeableCoeff N j k * z k by
        ext z; rw [Finset.sum_apply]; exact exchangeableGaussianWeight_eq_sum N j z,
      covariance_sum_sum (hmem (exchangeableCoeff N i)) (hmem (exchangeableCoeff N j))]
  have hind := iIndepFun_pi (μ := fun _ : Fin N ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
    fun _ ↦ aemeasurable_id
  simp_rw [show ∀ k l : Fin N, cov[fun z ↦ exchangeableCoeff N i k * z k,
      fun z ↦ exchangeableCoeff N j l * z l; P] =
      if k = l then exchangeableCoeff N i k * exchangeableCoeff N j k else 0 from fun k l ↦ by
    rw [covariance_const_mul_left, covariance_const_mul_right]
    by_cases hkl : k = l
    · subst hkl; rw [ite_eq_left rfl, covariance_self (measurable_pi_apply k).aemeasurable,
        ← variance_id_map (measurable_pi_apply k).aemeasurable, map_eval_pi_gaussianReal k,
        variance_id_gaussianReal]; simp
    · rw [ite_eq_right hkl, (hind.indepFun hkl).covariance_eq_zero
        (by simpa using hmem (fun _ ↦ 1) k) (by simpa using hmem (fun _ ↦ 1) l)]; simp,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simpa [hij] using sum_exchangeableCoeff_mul hN i j

/-- The exchangeable Gaussian coupling is a zero-sum constant-sum coupling of `gaussianReal 0 1`. -/
theorem isConstantSumCoupling_exchangeableGaussianWeight {N : ℕ} (hN : 2 ≤ N) :
    IsConstantSumCoupling (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) (gaussianReal 0 1) 0
      (exchangeableGaussianWeight N) :=
  ⟨fun i ↦ ((measurable_const.mul (measurable_pi_apply i)).sub
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)).div_const _,
    map_exchangeableGaussianWeight hN, fun z ↦ by rw [sum_exchangeableGaussianWeight, mul_zero]⟩

/-- Every Gaussian law `gaussianReal μ v` is `N`-completely mixable with center `μ` (`2 ≤ N`). -/
theorem isCompletelyMixable_gaussianReal {N : ℕ} (hN : 2 ≤ N) (μ : ℝ) (v : ℝ≥0) :
    IsCompletelyMixable N (gaussianReal μ v) μ := by
  have h := IsCompletelyMixable.affine
    ⟨Fin N → ℝ, inferInstance, Measure.pi fun _ : Fin N ↦ gaussianReal 0 1, inferInstance,
      exchangeableGaussianWeight N, isConstantSumCoupling_exchangeableGaussianWeight hN⟩
    (Real.sqrt v) μ
  simpa [show (gaussianReal 0 1).map (fun x ↦ Real.sqrt v * x + μ) = gaussianReal μ v by
    change (gaussianReal 0 1).map ((fun y ↦ y + μ) ∘ (fun x ↦ Real.sqrt v * x)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]; congr 1; · ring
    · ext; simp [Real.sq_sqrt v.coe_nonneg]] using h

/-- Non-exchangeable Gaussian zero-sum coupling for `N = 2 * k` (`1 ≤ k`) from opposite pairs. -/
theorem isCompletelyMixable_gaussianReal_even_paired {k : ℕ} (hk : 1 ≤ k) :
    IsCompletelyMixable (2 * k) (gaussianReal 0 1) 0 :=
  isCompletelyMixable_two_mul_of_symmetric (by
    rw [show (fun x : ℝ ↦ 2 * (0 : ℝ) - x) = fun x ↦ -x from funext fun _ ↦ by ring,
      gaussianReal_map_neg, neg_zero]) hk

/-- Non-exchangeable Gaussian coupling for `N = 2 * k + 3` from one `N = 3` block and `k` pairs. -/
theorem isCompletelyMixable_gaussianReal_odd_block {k : ℕ} :
    IsCompletelyMixable (2 * k + 3) (gaussianReal 0 1) 0 := by
  have h3 := isCompletelyMixable_gaussianReal (N := 3) (by omega) 0 1
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simpa using h3
  exact (isCompletelyMixable_gaussianReal_even_paired hk).add_index h3

/-! ### 3. Antithetic Bivariate Variance Minimization and the Exact `Exp(1)` Value -/

private lemma memLp_fst_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id 2 μ) : MemLp Prod.fst 2 π :=
  (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
    (by rw [← Measure.fst, hπ.fst_eq]; exact hμ)

private lemma memLp_snd_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hν : MemLp id 2 ν) : MemLp Prod.snd 2 π :=
  (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
    (by rw [← Measure.snd, hπ.snd_eq]; exact hν)

/-- **Bivariate antithetic covariance minimization**: `μ.antitheticCoupling ν` minimizes
coordinate covariance among all couplings of square-integrable laws `μ, ν` on `ℝ`. -/
theorem covariance_antitheticCoupling_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    cov[Prod.fst, Prod.snd; μ.antitheticCoupling ν] ≤ cov[Prod.fst, Prod.snd; π] := by
  have _ := hπ.isProbabilityMeasure; have ha := μ.isCoupling_antitheticCoupling ν
  have hfa := memLp_fst_of_isCoupling ha hμ; have hsa := memLp_snd_of_isCoupling ha hν
  have hfπ := memLp_fst_of_isCoupling hπ hμ; have hsπ := memLp_snd_of_isCoupling hπ hν
  rw [covariance_fst_snd_eq_integral_jointCdf_sub hfa hsa,
    covariance_fst_snd_eq_integral_jointCdf_sub hfπ hsπ]
  refine integral_mono (integrable_jointCdf_sub hfa hsa)
    (integrable_jointCdf_sub hfπ hsπ) fun p ↦ ?_
  rw [ha.fst_eq, ha.snd_eq, hπ.fst_eq, hπ.snd_eq, jointCdf_antitheticCoupling]
  exact sub_le_sub_right (frechetLower_le_jointCdf hπ p.1 p.2) _

private lemma variance_add_fst_snd_of_isCoupling {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {ρ : Measure (ℝ × ℝ)} (hρ : TauCeti.IsCoupling ρ μ μ) :
    Var[fun z : ℝ × ℝ ↦ z.1 + z.2; ρ] = 2 * Var[id; μ] + 2 * cov[Prod.fst, Prod.snd; ρ] := by
  have _ := hρ.isProbabilityMeasure
  rw [show (fun z : ℝ × ℝ ↦ z.1 + z.2) = Prod.fst + Prod.snd from rfl,
    variance_add (memLp_fst_of_isCoupling hρ hμ) (memLp_snd_of_isCoupling hρ hμ),
    ← variance_id_map measurable_fst.aemeasurable, ← Measure.fst, hρ.fst_eq,
    ← variance_id_map measurable_snd.aemeasurable, ← Measure.snd, hρ.snd_eq]; ring

/-- **Bivariate antithetic variance minimization**: `μ.antitheticCoupling μ` minimizes
`Var[z.1 + z.2]` among all self-couplings of a square-integrable law `μ` on `ℝ`. -/
theorem variance_add_antitheticCoupling_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ μ) :
    Var[fun z : ℝ × ℝ ↦ z.1 + z.2; μ.antitheticCoupling μ] ≤
      Var[fun z : ℝ × ℝ ↦ z.1 + z.2; π] := by
  rw [variance_add_fst_snd_of_isCoupling hμ (μ.isCoupling_antitheticCoupling μ),
    variance_add_fst_snd_of_isCoupling hμ hπ]
  linarith [covariance_antitheticCoupling_le hμ hμ hπ]

private lemma lintegral_Ioo_neg_log_mul_pow_div (n : ℕ) :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log u) * u ^ (n + 1) / ((n : ℝ) + 1)) =
      ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2)) := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have heq : (fun t : ℝ ↦ (1 * Real.exp (-(1 * t))) •
        (t * Real.exp (-(((n : ℝ) + 1) * t)) / ((n : ℝ) + 1))) = fun t ↦
      ((((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹) • ((((n : ℝ) + 2) * Real.exp (-(((n : ℝ) + 2) * t))) • t)
    := by ext t; simp only [smul_eq_mul, one_mul]; rw [show Real.exp (-t) * (t *
        Real.exp (-(((n : ℝ) + 1) * t)) / ((n : ℝ) + 1)) = t * Real.exp (-(((n : ℝ) + 2) * t)) /
        ((n : ℝ) + 1) by rw [mul_div_assoc', mul_left_comm, ← Real.exp_add]; congr 3; ring]
          field_simp [hn1.ne', hn2.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun u ↦ ENNReal.ofReal ((expMeasure 1).quantile
        (1 - u) * Real.exp (-(((n : ℝ) + 1) * (expMeasure 1).quantile (1 - u))) / ((n : ℝ) + 1)))
      fun u hu ↦ by dsimp only; rw [quantile_expMeasure one_pos ⟨by linarith [hu.2],
        by linarith [hu.1]⟩, sub_sub_cancel, div_one, mul_neg, neg_neg, mul_comm ((n : ℝ) + 1),
        Real.exp_mul, Real.exp_log hu.1, show u ^ ((n : ℝ) + 1) = u ^ (n + 1) by norm_cast],
    ← lintegral_map (f := fun t : ℝ ↦ ENNReal.ofReal (t * Real.exp (-(((n : ℝ) + 1) * t)) /
      ((n : ℝ) + 1))) (by fun_prop) (by fun_prop),
    show (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
        (fun u ↦ (expMeasure 1).quantile (1 - u)) = expMeasure 1 by
      have h := ((expMeasure 1).isCoupling_antitheticCoupling (expMeasure 1)).snd_eq
      rwa [Measure.snd, Measure.antitheticCoupling_def,
        Measure.map_map measurable_snd (by fun_prop)] at h,
    ← ofReal_integral_eq_lintegral_ofReal (by
      rw [integrable_expMeasure_iff_integrableOn_Ioi one_pos, heq]
      exact ((integrable_expMeasure_iff_integrableOn_Ioi hn2 (fun x : ℝ ↦ x)).mp
        (by simpa using integrable_pow_expMeasure hn2 1)).smul ((((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹))
      ((ae_pos_expMeasure 1).mono fun _ ht ↦ div_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)
        hn1.le),
    integral_expMeasure_eq_integral_Ioi one_pos, heq, integral_smul,
    ← integral_expMeasure_eq_integral_Ioi hn2, integral_id_expMeasure hn2, smul_eq_mul]
  congr 1; field_simp

private lemma integral_Ioo_neg_log_mul_neg_log_one_sub :
    ∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log u) * (-Real.log (1 - u)) = 2 - Real.pi ^ 2 / 6 := by
  have hsum_real : HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2))
      (2 - Real.pi ^ 2 / 6) := by
    have htele : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦
        sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))]
      simp_rw [show ∀ m : ℕ, ∑ n ∈ Finset.range m, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
        1 - 1 / ((m : ℝ) + 1) from fun m ↦ by
          have := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) m
          simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using this]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    refine (show HasSum (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) -
        1 / ((n : ℝ) + 2) ^ 2) (2 - Real.pi ^ 2 / 6) by
      convert htele.sub (by simpa [Finset.sum_range_succ, Nat.cast_add] using
        (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two :
        HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1)) using 1; ring
      ).congr_fun fun n ↦ by field_simp [show (n : ℝ) + 1 ≠ 0 by positivity,
        show (n : ℝ) + 2 ≠ 0 by positivity]; ring
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
        mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le))
          (neg_nonneg.mpr (Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1]))))
      (by fun_prop),
    setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      have hlog : HasSum (fun n : ℕ ↦ (-Real.log u) * u ^ (n + 1) / ((n : ℝ) + 1))
          ((-Real.log u) * (-Real.log (1 - u))) :=
        ((Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hu.1]; exact hu.2)).mul_left
          (-Real.log u)).congr_fun fun _ ↦ by ring
      rw [← hlog.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ div_nonneg (mul_nonneg
        (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) (pow_nonneg hu.1.le _)) (by positivity))
        hlog.summable],
    lintegral_tsum (f := fun (n : ℕ) (u : ℝ) ↦ ENNReal.ofReal ((-Real.log u) * u ^ (n + 1) /
      ((n : ℝ) + 1))) fun _ ↦ (by fun_prop)]
  simp_rw [lintegral_Ioo_neg_log_mul_pow_div]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real.summable, hsum_real.tsum_eq,
    ENNReal.toReal_ofReal (by have := Real.pi_lt_d4; have := Real.pi_pos; nlinarith)]

/-- **Exact antithetic variance for `Exp(1)`**: `Var[W₁ + W₂] = 4 - π ^ 2 / 3`. -/
theorem variance_add_antitheticCoupling_expMeasure_one :
    Var[fun z : ℝ × ℝ ↦ z.1 + z.2; (expMeasure 1).antitheticCoupling (expMeasure 1)] =
      4 - Real.pi ^ 2 / 3 := by
  let μ := expMeasure 1; let π := μ.antitheticCoupling μ
  have _ := isProbabilityMeasure_expMeasure one_pos
  have ha := μ.isCoupling_antitheticCoupling μ; have hμ := memLp_id_expMeasure one_pos
  rw [variance_add_fst_snd_of_isCoupling hμ ha,
    covariance_eq_sub (memLp_fst_of_isCoupling ha hμ) (memLp_snd_of_isCoupling ha hμ)]
  simp only [Pi.mul_apply]
  rw [show ∫ z, z.1 ∂π = 1 by simpa [μ] using (ha.fst_eq ▸ (integral_map measurable_fst.aemeasurable
        aestronglyMeasurable_id (μ := π)).symm : ∫ z, z.1 ∂π = ∫ x, x ∂μ),
    show ∫ z, z.2 ∂π = 1 by simpa [μ] using (ha.snd_eq ▸ (integral_map measurable_snd.aemeasurable
        aestronglyMeasurable_id (μ := π)).symm : ∫ z, z.2 ∂π = ∫ x, x ∂μ),
    show ∫ z, z.1 * z.2 ∂π = 2 - Real.pi ^ 2 / 6 by
      rw [show π = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
            (fun t ↦ (μ.quantile t, μ.quantile (1 - t))) from μ.antitheticCoupling_def μ,
        integral_map (by fun_prop) (by fun_prop),
        setIntegral_congr_fun measurableSet_Ioo (g := fun t ↦ (-Real.log t) * (-Real.log (1 - t)))
          fun t ht ↦ by rw [quantile_expMeasure one_pos ht,
            quantile_expMeasure one_pos ⟨by linarith [ht.2], by linarith [ht.1]⟩]; simp [mul_comm],
        integral_Ioo_neg_log_mul_neg_log_one_sub]]; simp; ring

/-- Numerical enclosure `4 - π ^ 2 / 3 ∈ (0.7101, 0.7102)`. -/
theorem variance_add_antitheticCoupling_expMeasure_one_mem_Ioo :
    Var[fun z : ℝ × ℝ ↦ z.1 + z.2; (expMeasure 1).antitheticCoupling (expMeasure 1)] ∈
      Set.Ioo (0.7101 : ℝ) 0.7102 := by
  rw [variance_add_antitheticCoupling_expMeasure_one]
  have := Real.pi_gt_d6; have := Real.pi_lt_d6; constructor <;> nlinarith

/-- The minimal bivariate `Exp(1)` sum variance is strictly below the marginal variance `1`. -/
theorem variance_add_antitheticCoupling_expMeasure_one_lt_one :
    Var[fun z : ℝ × ℝ ↦ z.1 + z.2; (expMeasure 1).antitheticCoupling (expMeasure 1)] < 1 :=
  variance_add_antitheticCoupling_expMeasure_one_mem_Ioo.2.trans (by norm_num)

/-! ### 4. Wang–Wang Decreasing Densities, Sharp `Beta(1, β)` Threshold, and Counterexample -/

/-- **Necessary tail obstruction**: a law on `[0, ∞)` with positive mass above `N * c` is not
`N`-completely mixable with center `c`. -/
theorem not_isCompletelyMixable_of_pos_tail {N : ℕ} {ν : Measure ℝ} {c : ℝ}
    (hN : 1 ≤ N) (hsupp : ν (Set.Iio 0) = 0) (htail : 0 < ν (Set.Ioi ((N : ℝ) * c))) :
    ¬ IsCompletelyMixable N ν c := by
  rintro ⟨Ω, _, P, _, W, hmeas, hlaw, hsum⟩; let i₀ : Fin N := ⟨0, by omega⟩
  have hPA : 0 < P (W i₀ ⁻¹' Set.Ioi ((N : ℝ) * c)) := by
    rwa [← Measure.map_apply (hmeas i₀) measurableSet_Ioi, hlaw i₀]
  refine hPA.ne' (measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null fun i ↦ by
    rw [← Measure.map_apply (hmeas i) measurableSet_Iio, hlaw i, hsupp]))
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Iio, not_exists, not_lt] at hnot
  have := Finset.single_le_sum (fun i _ ↦ hnot i) (Finset.mem_univ i₀)
  have : (N : ℝ) * c < W i₀ ω := hω; linarith [hsum ω]

/-- Negative witness: `expMeasure 1` is not `N`-completely mixable with center `1` (`1 ≤ N`). -/
theorem not_isCompletelyMixable_expMeasure_one {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsCompletelyMixable N (expMeasure 1) 1 :=
  not_isCompletelyMixable_of_pos_tail hN
    (measure_mono_null (show Set.Iio (0 : ℝ) ⊆ {x | ¬ 0 < x} from
      fun _ hx h ↦ by linarith [mem_Iio.mp hx]) (ae_iff.mp (ae_pos_expMeasure 1)))
    (by rw [measure_Ioi_expMeasure one_pos, ite_eq_left (by positivity)]
        exact ENNReal.ofReal_pos.mpr (Real.exp_pos _))

/-- Negative witness for `IsConstantSumCoupling` on `expMeasure 1` (`1 ≤ N`). -/
theorem not_isConstantSumCoupling_expMeasure_one {Ω : Type} [MeasurableSpace Ω] {N : ℕ}
    (hN : 1 ≤ N) (P : Measure Ω) [IsProbabilityMeasure P] (W : Fin N → Ω → ℝ) :
    ¬ IsConstantSumCoupling P (expMeasure 1) 1 W :=
  fun hW ↦ not_isCompletelyMixable_expMeasure_one hN ⟨Ω, _, P, inferInstance, W, hW⟩

/-- Scaled `Beta(1, β)` law on `[0, b]`, defined as `(betaMeasure 1 β).map (fun x ↦ b * x)`. -/
def scaledBetaMeasure (b β : ℝ) : Measure ℝ := (betaMeasure 1 β).map (fun x ↦ b * x)

/-- Definitional expansion of `ProbabilityTheory.scaledBetaMeasure`. -/
theorem scaledBetaMeasure_def (b β : ℝ) :
    scaledBetaMeasure b β = (betaMeasure 1 β).map (fun x ↦ b * x) := rfl

@[simp, grind =]
theorem scaledBetaMeasure_apply (b β : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    scaledBetaMeasure b β s = betaMeasure 1 β ((fun x ↦ b * x) ⁻¹' s) :=
  Measure.map_apply (measurable_const_mul b) hs

/-- For `0 < β`, `scaledBetaMeasure b β` is a probability measure. -/
theorem isProbabilityMeasure_scaledBetaMeasure {b β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (scaledBetaMeasure b β) := by
  have _ := isProbabilityMeasureBeta one_pos hβ
  exact ⟨by rw [scaledBetaMeasure_apply _ _ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Survival function of `scaledBetaMeasure b β` on `[0, b]`: `S(x) = (1 - x / b) ^ β`. -/
theorem survivalFun_scaledBetaMeasure {b β x : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (hx : x ∈ Set.Icc 0 b) : survivalFun (scaledBetaMeasure b β) x = (1 - x / b) ^ β := by
  have _ := isProbabilityMeasureBeta one_pos hβ
  have _ := isProbabilityMeasure_scaledBetaMeasure (b := b) hβ
  rw [survivalFun_def, cdf_eq_real, scaledBetaMeasure_def,
    map_measureReal_apply (measurable_const_mul b) measurableSet_Iic,
    show (fun t : ℝ ↦ b * t) ⁻¹' Set.Iic x = Set.Iic (x / b) by
      ext t; simp only [mem_preimage, mem_Iic, le_div_iff₀' hb],
    measureReal_Iic_betaMeasure one_pos hβ,
    TauCeti.regularizedIncompleteBeta_one_left hβ (div_nonneg hx.1 hb.le)
      ((div_le_one hb).mpr hx.2)]; ring

/-- Mean of `scaledBetaMeasure b β`: `∫ x, x ∂scaledBetaMeasure b β = b / (β + 1)`. -/
theorem integral_id_scaledBetaMeasure {b β : ℝ} (hβ : 0 < β) :
    ∫ x, x ∂scaledBetaMeasure b β = b / (β + 1) := by
  rw [scaledBetaMeasure_def,
    integral_map (f := fun x ↦ x) (measurable_const_mul b).aemeasurable aestronglyMeasurable_id,
    integral_const_mul, integral_id_betaMeasure one_pos hβ]; ring

/-- **Sharp Wang–Wang threshold for `Beta(1, β)`**:
`b / (β + 1) ∈ [b / N, b - b / N] ↔ β + 1 ≤ N`. -/
theorem scaledBetaMeasure_mean_mem_wangWang_iff {b β : ℝ} {N : ℕ}
    (hb : 0 < b) (hβ : 1 ≤ β) (hN : 2 ≤ N) :
    b / (β + 1) ∈ Set.Icc (b / (N : ℝ)) (b - b / (N : ℝ)) ↔ β + 1 ≤ (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨fun ⟨hlo, _⟩ ↦ by rw [div_le_div_iff₀ (by linarith) (by linarith)] at hlo; nlinarith,
    fun hle ↦ ⟨by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith, by
      have : b / (β + 1) ≤ b / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith
      have : b / (N : ℝ) ≤ b / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith
      linarith⟩⟩

/-- At `β = 1`, `scaledBetaMeasure b 1` is `N`-completely mixable with center `b / 2` (`2 ≤ N`). -/
theorem isCompletelyMixable_scaledBetaMeasure_one (b : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    IsCompletelyMixable N (scaledBetaMeasure b 1) (b / 2) := by
  have hbeta1 : betaMeasure 1 1 = uniformMeasure 0 1 := by
    have _ := isProbabilityMeasureBeta one_pos one_pos
    apply Measure.eq_of_cdf; ext x
    rw [cdf_betaMeasure_eq one_pos one_pos, cdf_uniformMeasure zero_lt_one]
    by_cases hx0 : x ≤ 0
    · rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos one_ne_zero 1 hx0, ite_eq_left hx0]
    · push Not at hx0; by_cases hx1 : 1 ≤ x
      · rw [TauCeti.regularizedIncompleteBeta_eq_one_of_one_le zero_le_one one_pos hx1,
          ite_eq_right (not_le.mpr hx0), ite_eq_left hx1]
      · rw [TauCeti.regularizedIncompleteBeta_one_right one_pos hx0.le (not_le.mp hx1).le,
          Real.rpow_one, ite_eq_right (not_le.mpr hx0), ite_eq_right hx1]; ring
  have h := (isCompletelyMixable_uniformMeasure_zero_one hN).affine b 0
  rwa [show (uniformMeasure 0 1).map (fun x ↦ b * x + 0) = scaledBetaMeasure b 1 by
      simp [scaledBetaMeasure_def, hbeta1], show b * (1 / 2 : ℝ) + 0 = b / 2 by ring] at h

/-- **Sharp counterexample for `Beta(1, β)`**: for `1 < β` and `N < β + 1`, `scaledBetaMeasure b β`
is not `N`-completely mixable at its mean `b / (β + 1)`. -/
theorem not_isCompletelyMixable_scaledBetaMeasure_of_lt {b β : ℝ} {N : ℕ}
    (hb : 0 < b) (hβ : 1 < β) (hN : 1 ≤ N) (hlt : (N : ℝ) < β + 1) :
    ¬ IsCompletelyMixable N (scaledBetaMeasure b β) (b / (β + 1)) := by
  have hβ0 : 0 < β := by linarith
  have _ := isProbabilityMeasure_scaledBetaMeasure (b := b) hβ0
  refine not_isCompletelyMixable_of_pos_tail hN (by
    rw [scaledBetaMeasure_apply _ _ measurableSet_Iio,
      show (fun x : ℝ ↦ b * x) ⁻¹' Set.Iio 0 = Set.Iio 0 by ext x; simp [hb]]
    exact measure_mono_null (show Set.Iio (0 : ℝ) ⊆ {x | x ∉ Set.Ioo 0 1} from
      fun _ hx h ↦ by linarith [mem_Iio.mp hx, h.1]) (ae_iff.mp (ae_mem_Ioo_betaMeasure 1 β))) ?_
  have hxb : (N : ℝ) * (b / (β + 1)) / b < 1 := by
    rw [div_lt_one hb, mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  exact (ENNReal.toReal_pos_iff.mp (by
    rw [← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_def,
      survivalFun_scaledBetaMeasure hb hβ0 ⟨by positivity, by linarith [(div_lt_one hb).mp hxb]⟩]
    exact Real.rpow_pos_of_pos (sub_pos.mpr hxb) β)).1

private lemma chebyshev_decreasing_nonpos {b x : ℝ} {f : ℝ → ℝ} (hb : 0 < b)
    (hf_anti : AntitoneOn f (Set.Icc 0 b)) (hx : x ∈ Set.Icc 0 b) :
    (x - b / 2) * (f x - f (b / 2)) ≤ 0 := by
  have hmid : b / 2 ∈ Set.Icc 0 b := ⟨by linarith, by linarith⟩
  rcases le_total x (b / 2) with hle | hge
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr (hf_anti hx hmid hle))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) (sub_nonpos.mpr (hf_anti hmid hx hge))

private lemma chebyshev_decreasing_spec {b : ℝ} {f : ℝ → ℝ} (hb : 0 < b)
    (hf_int : IntegrableOn f (Set.Icc 0 b)) (hf_one : ∫ x in Set.Icc 0 b, f x = 1) :
    IntegrableOn (fun x ↦ (x - b / 2) * (f x - f (b / 2))) (Set.Icc 0 b) ∧
      ∫ x in Set.Icc 0 b, (x - b / 2) * (f x - f (b / 2)) =
        (∫ x in Set.Icc 0 b, x * f x) - b / 2 := by
  have hxf : IntegrableOn (fun x ↦ x * f x) (Set.Icc 0 b) :=
    hf_int.bdd_mul continuous_id.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have h1 : IntegrableOn (fun x ↦ (x - b / 2) * f x) (Set.Icc 0 b) :=
    (show (fun x ↦ (x - b / 2) * f x) = fun x ↦ x * f x - (b / 2) * f x from
      funext fun _ ↦ by ring) ▸ hxf.sub (hf_int.const_mul _)
  have h2 : IntegrableOn (fun x ↦ (x - b / 2) * f (b / 2)) (Set.Icc 0 b) :=
    ((continuous_id.sub continuous_const).mul continuous_const).continuousOn.integrableOn_Icc
  have hexp : (fun x ↦ (x - b / 2) * (f x - f (b / 2))) =
      fun x ↦ (x - b / 2) * f x - (x - b / 2) * f (b / 2) := funext fun _ ↦ by ring
  refine ⟨hexp ▸ h1.sub h2, ?_⟩
  rw [hexp, integral_sub h1 h2, integral_mul_const, show ∫ x in Set.Icc 0 b, (x - b / 2) = 0 by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb.le,
        intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (continuous_id.intervalIntegrable _ _)
          intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring, zero_mul, sub_zero, show (fun x ↦ (x - b / 2) * f x) = fun x ↦ x * f x - (b / 2) * f x
        from funext fun _ ↦ by ring, integral_sub hxf (hf_int.const_mul _), integral_const_mul,
    hf_one, mul_one]

/-- Every decreasing probability density `f` supported on `[0, b]` has mean in `[0, b / 2]`. -/
theorem decreasingDensity_mean_mem_Icc {b : ℝ} {f : ℝ → ℝ} (hb : 0 < b)
    (hf_int : IntegrableOn f (Set.Icc 0 b)) (hf_nn : ∀ x ∈ Set.Icc 0 b, 0 ≤ f x)
    (hf_anti : AntitoneOn f (Set.Icc 0 b)) (hf_one : ∫ x in Set.Icc 0 b, f x = 1) :
    ∫ x in Set.Icc 0 b, x * f x ∈ Set.Icc 0 (b / 2) :=
  ⟨setIntegral_nonneg measurableSet_Icc fun x hx ↦ mul_nonneg hx.1 (hf_nn x hx), by
    have := setIntegral_nonpos (μ := volume) measurableSet_Icc
      fun _ hx ↦ chebyshev_decreasing_nonpos hb hf_anti hx
    linarith [(chebyshev_decreasing_spec hb hf_int hf_one).2]⟩

/-- **Upper-mean rigidity**: a decreasing density `f` on `[0, b]` with mean `≥ b / 2` satisfies
`f = b⁻¹` a.e. on `[0, b]` and its law is `2`-completely mixable with center `b / 2`. -/
theorem decreasingDensity_ae_eq_const_of_half_le_mean {b : ℝ} {f : ℝ → ℝ} (hb : 0 < b)
    (hf_int : IntegrableOn f (Set.Icc 0 b)) (hf_nn : ∀ x ∈ Set.Icc 0 b, 0 ≤ f x)
    (hf_anti : AntitoneOn f (Set.Icc 0 b)) (hf_one : ∫ x in Set.Icc 0 b, f x = 1)
    (hmean : b / 2 ≤ ∫ x in Set.Icc 0 b, x * f x) :
    (∀ᵐ x ∂volume.restrict (Set.Icc 0 b), f x = b⁻¹) ∧
      IsCompletelyMixable 2
        ((volume.restrict (Set.Icc 0 b)).withDensity fun x ↦ ENNReal.ofReal (f x)) (b / 2) := by
  obtain ⟨hint_prod, hcheb⟩ := chebyshev_decreasing_spec hb hf_int hf_one
  have hae_const : ∀ᵐ x ∂volume.restrict (Set.Icc 0 b), f x = f (b / 2) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Icc fun _ hx ↦
          neg_nonneg.mpr (chebyshev_decreasing_nonpos hb hf_anti hx)) hint_prod.neg).mp
        (by rw [integral_neg]
            linarith [(decreasingDensity_mean_mem_Icc hb hf_int hf_nn hf_anti hf_one).2]),
      ae_restrict_of_ae (volume.ae_ne (b / 2))] with x hx hne
    exact sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp hx)).resolve_left (sub_ne_zero.mpr hne))
  have hae_inv : ∀ᵐ x ∂volume.restrict (Set.Icc 0 b), f x = b⁻¹ :=
    hae_const.mono fun _ hx ↦ hx.trans (by
      have h1 : ∫ x in Set.Icc 0 b, f x = b * f (b / 2) := by
        rw [integral_congr_ae hae_const, setIntegral_const, measureReal_def, Real.volume_Icc,
          sub_zero, ENNReal.toReal_ofReal hb.le, smul_eq_mul]
      rw [hf_one] at h1; field_simp [hb.ne'] at h1 ⊢; linarith)
  refine ⟨hae_inv, ?_⟩
  rw [show (volume.restrict (Set.Icc 0 b)).withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      uniformMeasure 0 b by rw [withDensity_congr_ae (hae_inv.mono fun _ hx ↦
      congrArg ENNReal.ofReal hx), withDensity_const, uniformMeasure_eq_smul, sub_zero,
      ENNReal.ofReal_inv_of_pos hb, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]]
  simpa using isCompletelyMixable_uniformMeasure hb (le_refl 2)

/-- Two-step decreasing density on `[0, b]` attaining mean `μ ∈ (0, b / 2]`. -/
def decreasingStepDensity (μ x : ℝ) : ℝ := if x ∈ Set.Icc 0 (2 * μ) then (2 * μ)⁻¹ else 0

/-- Definitional expansion of `ProbabilityTheory.decreasingStepDensity`. -/
theorem decreasingStepDensity_def (μ x : ℝ) :
    decreasingStepDensity μ x = if x ∈ Set.Icc 0 (2 * μ) then (2 * μ)⁻¹ else 0 := rfl

@[simp, grind =]
theorem decreasingStepDensity_apply (μ x : ℝ) :
    decreasingStepDensity μ x = if x ∈ Set.Icc 0 (2 * μ) then (2 * μ)⁻¹ else 0 := rfl

/-- The decreasing step-density family on `[0, b]` attains every mean `μ ∈ [b / N, b / 2]`
(`2 ≤ N`) with an explicit `N`-completely mixable coupling. -/
theorem isCompletelyMixable_decreasingStepDensity {b μ : ℝ} {N : ℕ}
    (hb : 0 < b) (hN : 2 ≤ N) (hμ : μ ∈ Set.Icc (b / (N : ℝ)) (b / 2)) :
    AntitoneOn (decreasingStepDensity μ) (Set.Icc 0 b) ∧
      (∀ x ∈ Set.Icc 0 b, 0 ≤ decreasingStepDensity μ x) ∧
      (∫ x in Set.Icc 0 b, decreasingStepDensity μ x = 1) ∧
      (∫ x in Set.Icc 0 b, x * decreasingStepDensity μ x = μ) ∧
      IsCompletelyMixable N ((volume.restrict (Set.Icc 0 b)).withDensity
        fun x ↦ ENNReal.ofReal (decreasingStepDensity μ x)) μ := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le (div_pos hb (by positivity)) hμ.1
  have h2μ_pos : 0 < 2 * μ := by linarith
  have hsub : Set.Icc 0 (2 * μ) ⊆ Set.Icc 0 b := Set.Icc_subset_Icc_right (by linarith [hμ.2])
  have hind : ∀ x, decreasingStepDensity μ x = (Set.Icc 0 (2 * μ)).indicator (fun _ ↦ (2 * μ)⁻¹) x
    := fun x ↦ by by_cases hx : x ∈ Set.Icc 0 (2 * μ) <;> simp [decreasingStepDensity, hx]
  refine ⟨fun x hx y hy hxy ↦ by
      simp only [decreasingStepDensity_apply]; by_cases hy' : y ≤ 2 * μ
      · rw [ite_eq_left ⟨hy.1, hy'⟩, ite_eq_left ⟨hx.1, hxy.trans hy'⟩]
      · rw [ite_eq_right fun h ↦ hy' h.2]; split_ifs <;> positivity,
    fun _ _ ↦ by simp only [decreasingStepDensity_apply]; split_ifs <;> positivity,
    by simp_rw [hind]; rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
        setIntegral_const, measureReal_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal h2μ_pos.le, smul_eq_mul, mul_inv_cancel₀ h2μ_pos.ne'],
    by simp_rw [show ∀ x, x * decreasingStepDensity μ x =
          (Set.Icc 0 (2 * μ)).indicator (fun t ↦ t * (2 * μ)⁻¹) x from fun x ↦ by
            rw [hind]; by_cases hx : x ∈ Set.Icc 0 (2 * μ) <;> simp [hx]]
       rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2μ_pos.le,
        intervalIntegral.integral_mul_const, integral_id]; field_simp [hμ_pos.ne']; ring,
    by rw [show (volume.restrict (Set.Icc 0 b)).withDensity
            (fun x ↦ ENNReal.ofReal (decreasingStepDensity μ x)) = uniformMeasure 0 (2 * μ) by
          rw [show (fun x ↦ ENNReal.ofReal (decreasingStepDensity μ x)) =
              (Set.Icc 0 (2 * μ)).indicator fun _ ↦ ENNReal.ofReal (2 * μ)⁻¹ by
                ext x; rw [hind]; by_cases hx : x ∈ Set.Icc 0 (2 * μ) <;> simp [hx],
            withDensity_indicator measurableSet_Icc, withDensity_const,
            Measure.restrict_restrict_of_subset hsub, uniformMeasure_eq_smul, sub_zero,
            ENNReal.ofReal_inv_of_pos h2μ_pos, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]]
       simpa [zero_add, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using
         isCompletelyMixable_uniformMeasure h2μ_pos hN⟩

/-! ### 5. Recursive Bernoulli Tail-Splitting Variance and Asymptotics -/

private lemma memLp_cond_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Set Ω} (hH0 : 0 < P.real H) {S : Ω → ℝ} (hS : MemLp S 2 P) : MemLp S 2 P[|H] :=
  (hS.restrict H).smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hH0).1.ne')

private lemma integral_eq_add_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Set Ω} (hHm : MeasurableSet H) (hH0 : 0 < P.real H)
    (hH1 : P.real H < 1) {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, f ω ∂P = P.real H * (∫ ω, f ω ∂P[|H]) + P.real Hᶜ * (∫ ω, f ω ∂P[|Hᶜ]) := by
  have hmul : ∀ {A : Set Ω}, 0 < P.real A → P.real A * (∫ ω, f ω ∂P[|A]) = ∫ ω in A, f ω ∂P :=
    fun hA ↦ by rw [cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc,
      ← measureReal_def, mul_inv_cancel₀ hA.ne', one_mul]
  rw [hmul hH0, hmul (by rw [probReal_compl_eq_one_sub hHm]; linarith), integral_add_compl hHm hf]

/-- **Two-regime law of total variance** on a measurable event `H` with `0 < P.real H < 1`. -/
theorem variance_twoRegime_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Set Ω} (hHm : MeasurableSet H) (hH0 : 0 < P.real H)
    (hH1 : P.real H < 1) {S : Ω → ℝ} (hS : MemLp S 2 P) :
    Var[S; P] = P.real H * Var[S; P[|H]] + P.real Hᶜ * Var[S; P[|Hᶜ]] +
      P.real H * P.real Hᶜ * ((∫ ω, S ω ∂P[|H]) - (∫ ω, S ω ∂P[|Hᶜ])) ^ 2 := by
  have hPHc_pos : 0 < P.real Hᶜ := by rw [probReal_compl_eq_one_sub hHm]; linarith
  have _ := cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp hH0).1.ne'
  have _ := cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp hPHc_pos).1.ne'
  rw [variance_eq_sub hS, variance_eq_sub (memLp_cond_of_memLp hH0 hS),
    variance_eq_sub (memLp_cond_of_memLp hPHc_pos hS), integral_eq_add_cond hHm hH0 hH1 (f := S ^ 2)
      ((memLp_two_iff_integrable_sq hS.aestronglyMeasurable).mp hS),
    integral_eq_add_cond hHm hH0 hH1 (hS.integrable one_le_two), probReal_compl_eq_one_sub hHm]
  ring

/-- **Self-similar tail-splitting fixed point**:
`Var[S; P] = N ^ 2 * P.real H * (m_hi - m_lo) ^ 2`. -/
theorem variance_selfSimilar_tailSplit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Set Ω} (hHm : MeasurableSet H) (hH0 : 0 < P.real H)
    (hH1 : P.real H < 1) {S : Ω → ℝ} (hS : MemLp S 2 P) {N : ℕ} {m_hi m_lo : ℝ}
    (hself : Var[S; P[|H]] = Var[S; P]) (hzero : Var[S; P[|Hᶜ]] = 0)
    (hhi : ∫ ω, S ω ∂P[|H] = (N : ℝ) * m_hi) (hlo : ∫ ω, S ω ∂P[|Hᶜ] = (N : ℝ) * m_lo) :
    Var[S; P] = (N : ℝ) ^ 2 * P.real H * (m_hi - m_lo) ^ 2 := by
  have htot := variance_twoRegime_eq hHm hH0 hH1 hS
  rw [hself, hzero, hhi, hlo, probReal_compl_eq_one_sub hHm] at htot
  exact mul_left_cancel₀ (by linarith : 1 - P.real H ≠ 0) (by linarith :
    (1 - P.real H) * Var[S; P] = (1 - P.real H) * ((N : ℝ) ^ 2 * P.real H * (m_hi - m_lo) ^ 2))

/-- Self-similar Bernoulli tail-splitting variance `N ^ 2 * ν(b, ∞) * (E[X|X>b] - E[X|X≤b]) ^ 2`. -/
def tailSplitVar (ν : Measure ℝ) (N : ℕ) (b : ℝ) : ℝ :=
  (N : ℝ) ^ 2 * ν.real (Set.Ioi b) * ((∫ x, x ∂ν[|Set.Ioi b]) - (∫ x, x ∂ν[|Set.Iic b])) ^ 2

/-- Definitional expansion of `ProbabilityTheory.tailSplitVar`. -/
theorem tailSplitVar_def (ν : Measure ℝ) (N : ℕ) (b : ℝ) : tailSplitVar ν N b =
    (N : ℝ) ^ 2 * ν.real (Set.Ioi b) * ((∫ x, x ∂ν[|Set.Ioi b]) - (∫ x, x ∂ν[|Set.Iic b])) ^ 2 :=
  rfl

@[simp, grind =]
theorem tailSplitVar_apply (ν : Measure ℝ) (N : ℕ) (b : ℝ) : tailSplitVar ν N b =
    (N : ℝ) ^ 2 * ν.real (Set.Ioi b) * ((∫ x, x ∂ν[|Set.Ioi b]) - (∫ x, x ∂ν[|Set.Iic b])) ^ 2 :=
  rfl

private lemma cond_mean_sub_Ioi_Iic {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {b : ℝ} (hp0 : 0 < ν.real (Set.Ioi b)) (hp1 : ν.real (Set.Ioi b) < 1) :
    (∫ x, x ∂ν[|Set.Ioi b]) - (∫ x, x ∂ν[|Set.Iic b]) =
      ((∫ x, x ∂ν[|Set.Ioi b]) - ∫ x, x ∂ν) / (1 - ν.real (Set.Ioi b)) := by
  have hpart := integral_eq_add_cond measurableSet_Ioi hp0 hp1 hν
  rw [probReal_compl_eq_one_sub measurableSet_Ioi, Set.compl_Ioi] at hpart
  simp only [id_eq] at hpart; rw [eq_div_iff (by linarith : 1 - ν.real (Set.Ioi b) ≠ 0)]; linarith

/-- Recursive tail-splitting variance sequence for `expMeasure 1` at cutoff `b = N`. -/
def expSmallLPPVar (N : ℕ) : ℝ := tailSplitVar (expMeasure 1) N (N : ℝ)

/-- Definitional expansion of `ProbabilityTheory.expSmallLPPVar`. -/
theorem expSmallLPPVar_def (N : ℕ) : expSmallLPPVar N = tailSplitVar (expMeasure 1) N (N : ℝ) := rfl

@[simp, grind =]
theorem expSmallLPPVar_apply (N : ℕ) : expSmallLPPVar N = tailSplitVar (expMeasure 1) N (N : ℝ) :=
  rfl

/-- Exact closed form `expSmallLPPVar N = N ^ 4 * exp (-N) / (1 - exp (-N)) ^ 2` (`1 ≤ N`). -/
theorem expSmallLPPVar_eq {N : ℕ} (hN : 1 ≤ N) :
    expSmallLPPVar N = (N : ℝ) ^ 4 * Real.exp (-(N : ℝ)) / (1 - Real.exp (-(N : ℝ))) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have _ := isProbabilityMeasure_expMeasure one_pos
  have hp : (expMeasure 1).real (Set.Ioi (N : ℝ)) = Real.exp (-(N : ℝ)) := by
    rw [measureReal_Ioi_expMeasure one_pos, ite_eq_left hNpos.le, one_mul]
  have hp0 : 0 < (expMeasure 1).real (Set.Ioi (N : ℝ)) := hp ▸ Real.exp_pos _
  have hhi : ∫ x, x ∂(expMeasure 1)[|Set.Ioi (N : ℝ)] = (N : ℝ) + 1 := by
    have hsub := (integral_map (φ := fun x : ℝ ↦ x - (N : ℝ))
      (measurable_id.sub measurable_const).aemeasurable aestronglyMeasurable_id
      (μ := (expMeasure 1)[|Set.Ioi (N : ℝ)])).symm
    simp only [id_eq] at hsub
    rw [map_sub_cond_expMeasure one_pos hNpos.le, integral_id_expMeasure one_pos, inv_one] at hsub
    have _ := cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp hp0).1.ne'
    have hint : Integrable (fun x : ℝ ↦ x) (expMeasure 1)[|Set.Ioi (N : ℝ)] :=
      (memLp_cond_of_memLp hp0 (memLp_id_expMeasure one_pos)).integrable one_le_two
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hsub; linarith
  rw [expSmallLPPVar_def, tailSplitVar_apply,
    cond_mean_sub_Ioi_Iic ((memLp_id_expMeasure one_pos).integrable one_le_two) hp0
      (hp ▸ Real.exp_lt_one_iff.mpr (by linarith)), hhi, integral_id_expMeasure one_pos, hp]
  field_simp [(sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -(N : ℝ) < 0))).ne']; ring

/-- Sharp exponential asymptotic: `expSmallLPPVar N / (N ^ 4 * exp (-N)) → 1`. -/
theorem tendsto_expSmallLPPVar_div :
    Tendsto (fun N : ℕ ↦ expSmallLPPVar N / ((N : ℝ) ^ 4 * Real.exp (-(N : ℝ)))) atTop (𝓝 1) := by
  have hlim : Tendsto (fun N : ℕ ↦ (1 - Real.exp (-(N : ℝ)))⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))))).inv₀
      (by norm_num)).pow 2
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  dsimp only; rw [expSmallLPPVar_eq hN]
  field_simp [show (N : ℝ) ^ 4 * Real.exp (-(N : ℝ)) ≠ 0 by positivity]

/-- The exponential tail-splitting variance vanishes as `N → ∞`. -/
theorem tendsto_expSmallLPPVar_zero : Tendsto expSmallLPPVar atTop (𝓝 0) := by
  have hmul := tendsto_expSmallLPPVar_div.mul
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at hmul
  exact hmul.congr' ((eventually_ge_atTop 1).mono fun _ hN ↦ div_mul_cancel₀ _ (by positivity))

/-- Recursive tail-splitting variance sequence for `paretoMeasure 1 α` at cutoff `b = N`. -/
def paretoSmallLPPVar (α : ℝ) (N : ℕ) : ℝ := tailSplitVar (paretoMeasure 1 α) N (N : ℝ)

/-- Definitional expansion of `ProbabilityTheory.paretoSmallLPPVar`. -/
theorem paretoSmallLPPVar_def (α : ℝ) (N : ℕ) :
    paretoSmallLPPVar α N = tailSplitVar (paretoMeasure 1 α) N (N : ℝ) := rfl

@[simp, grind =]
theorem paretoSmallLPPVar_apply (α : ℝ) (N : ℕ) :
    paretoSmallLPPVar α N = tailSplitVar (paretoMeasure 1 α) N (N : ℝ) := rfl

private lemma measureReal_Ioi_paretoMeasure_one {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    (paretoMeasure 1 α).real (Set.Ioi x) = x ^ (-α) := by
  have _ := isProbabilityMeasure_paretoMeasure one_pos hα
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_paretoMeasure_eq one_pos hα,
    ite_eq_right (not_lt.mpr hx), one_div, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]; ring

private lemma cond_Ioi_paretoMeasure {α b : ℝ} (hα : 0 < α) (hb : 1 < b) :
    (paretoMeasure 1 α)[|Set.Ioi b] = paretoMeasure b α := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have _ := isProbabilityMeasure_paretoMeasure one_pos hα
  have _ := isProbabilityMeasure_paretoMeasure hb0 hα
  have htail := measureReal_Ioi_paretoMeasure_one hα hb.le
  have _ := cond_isProbabilityMeasure
    (ENNReal.toReal_pos_iff.mp (htail ▸ Real.rpow_pos_of_pos hb0 (-α))).1.ne'
  apply Measure.eq_of_cdf; ext x; rw [cdf_eq_real, cdf_paretoMeasure_eq hb0 hα]
  by_cases hxb : x < b
  · rw [measureReal_def, cond_apply measurableSet_Ioi,
      show Set.Ioi b ∩ Set.Iic x = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ ↦ by
        linarith [mem_Ioi.mp h1, mem_Iic.mp h2],
      measure_empty, mul_zero, ENNReal.toReal_zero, ite_eq_left hxb]
  · push Not at hxb; have hx0 : 0 < x := hb0.trans_le hxb
    rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
      show (paretoMeasure 1 α)[|Set.Ioi b].real (Set.Ioi x) = (b / x) ^ α by
        rw [measureReal_def, cond_apply measurableSet_Ioi,
          Set.inter_eq_right.mpr fun _ ht ↦ lt_of_le_of_lt hxb ht, ENNReal.toReal_mul,
          ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, htail,
          measureReal_Ioi_paretoMeasure_one hα (hb.le.trans hxb), Real.rpow_neg hb0.le,
          Real.rpow_neg hx0.le, Real.div_rpow hb0.le hx0.le]
        field_simp [(Real.rpow_pos_of_pos hb0 α).ne', (Real.rpow_pos_of_pos hx0 α).ne'],
      ite_eq_right (not_lt.mpr hxb)]

/-- Exact closed form for `paretoSmallLPPVar α N` (`1 < α`, `2 ≤ N`). -/
theorem paretoSmallLPPVar_eq {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N) :
    paretoSmallLPPVar α N =
      (α / (α - 1)) ^ 2 * (N : ℝ) ^ (2 - α) * ((N : ℝ) - 1) ^ 2 / (1 - (N : ℝ) ^ (-α)) ^ 2 := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  have hα0 : 0 < α := zero_lt_one.trans hα
  have _ := isProbabilityMeasure_paretoMeasure one_pos hα0
  have hp := measureReal_Ioi_paretoMeasure_one hα0 hN1.le
  rw [paretoSmallLPPVar_def, tailSplitVar_apply,
    cond_mean_sub_Ioi_Iic ((integrable_id_paretoMeasure_iff one_pos hα0).mpr hα)
      (hp ▸ Real.rpow_pos_of_pos hN0 _)
      (by rw [hp, Real.rpow_neg hN0.le]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hN1 hα0)),
    cond_Ioi_paretoMeasure hα0 hN1, integral_id_paretoMeasure hN0 hα,
    integral_id_paretoMeasure one_pos hα, hp,
    show α * (N : ℝ) / (α - 1) - α * 1 / (α - 1) = (α / (α - 1)) * ((N : ℝ) - 1) by
      field_simp [(sub_pos.mpr hα).ne'], div_pow, mul_pow, ← mul_div_assoc, ← mul_assoc,
    show (N : ℝ) ^ 2 * (N : ℝ) ^ (-α) = (N : ℝ) ^ (2 - α) by
      rw [← Real.rpow_two, ← Real.rpow_add hN0, sub_eq_add_neg]]; ring

/-- Sharp Pareto asymptotic: `paretoSmallLPPVar α N / ((α / (α - 1)) ^ 2 * N ^ (4 - α)) → 1`. -/
theorem tendsto_paretoSmallLPPVar_div {α : ℝ} (hα : 1 < α) :
    Tendsto (fun N : ℕ ↦ paretoSmallLPPVar α N / ((α / (α - 1)) ^ 2 * (N : ℝ) ^ (4 - α)))
      atTop (𝓝 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1 : Tendsto (fun N : ℕ ↦ (1 - (N : ℝ)⁻¹) ^ 2 / (1 - (N : ℝ) ^ (-α)) ^ 2) atTop (𝓝 1) := by
    have h : Tendsto (fun N : ℕ ↦ (1 - (N : ℝ)⁻¹) ^ 2 / (1 - (N : ℝ) ^ (-α)) ^ 2) atTop
        (𝓝 (((1 : ℝ) - 0) ^ 2 / ((1 : ℝ) - 0) ^ 2)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).pow 2).div
        (((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop)).pow 2) (by norm_num)
    simpa using h
  refine h1.congr' ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
  dsimp only; have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  rw [paretoSmallLPPVar_eq hα hN,
    show (N : ℝ) ^ (4 - α) = (N : ℝ) ^ (2 - α) * (N : ℝ) ^ 2 by
      rw [← Real.rpow_two, ← Real.rpow_add hN0]; congr 1; ring,
    show (N : ℝ) - 1 = (N : ℝ) * (1 - (N : ℝ)⁻¹) by field_simp [hN0.ne'], mul_pow]
  field_simp [pow_ne_zero 2 (div_pos hα0 (sub_pos.mpr hα)).ne',
    (Real.rpow_pos_of_pos hN0 (2 - α)).ne', hN0.ne']

/-- For Pareto laws with finite fourth moment (`4 < α`), `paretoSmallLPPVar α N → 0`. -/
theorem tendsto_paretoSmallLPPVar_zero {α : ℝ} (hα : 4 < α) :
    Tendsto (paretoSmallLPPVar α) atTop (𝓝 0) := by
  have hmul := (tendsto_paretoSmallLPPVar_div (by linarith)).mul (show
    Tendsto (fun N : ℕ ↦ (α / (α - 1)) ^ 2 * (N : ℝ) ^ (4 - α)) atTop (𝓝 0) by
      simpa using (((tendsto_rpow_neg_atTop (by linarith : 0 < α - 4)).comp
        tendsto_natCast_atTop_atTop).congr fun _ ↦ by dsimp; congr 1; ring).const_mul
        ((α / (α - 1)) ^ 2))
  rw [one_mul] at hmul
  exact hmul.congr' ((eventually_ge_atTop 2).mono fun N hN ↦ div_mul_cancel₀ _
    (mul_ne_zero (pow_ne_zero 2 (div_pos (by linarith) (by linarith)).ne')
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (N : ℝ)) _).ne'))

end ProbabilityTheory

end
