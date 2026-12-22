module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Probability.RandomMatrixUniversality.BulkUniversality
import PaperLib.Probability.RandomMatrixUniversality.EdgeProof
import PaperLib.Probability.RandomMatrixUniversality.FourMomentEdge
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Tracy--Widom Edge Universality and Heavy-Tailed Edge Failure

Soft-edge universality for generalized Wigner ensembles and sharp fourth-moment counterexamples:
proved under standard Lean axioms, Airy Fredholm CDFs (`F₁`, `F₂`) and unit-variance symmetric
Pareto laws; proved (under standard Lean axioms)
`tracy_widom_goe_edge_universality` and its GOE consequences; canonical megatheorem
`tracy_widom_gue_edge_universality` with `@[megatheorem_corollary]` GUE consequences; (Lean with
standard axioms)
`1 × 1`/`2 × 2` Gaussian edge laws; and heavy-tailed (`α ∈ (2, 4)`) hollow Pareto edge-failure
counterexamples (with Fréchet(`α`) limits for both `β = 1` and `β = 2`).

## Main declarations

* standard Lean axioms Fredholm CDFs and symmetric Pareto laws: `airyFredholmTerm`,
  `tracyWidomGUECdf`,
  `airyHankelFredholmTerm`, `tracyWidomGOECdf`, `symmParetoScale`, `symmParetoMeasure`,
  `integrable_rpow_abs_symmParetoMeasure_iff`, `not_integrable_pow_four_symmParetoMeasure`,
  `symmParetoMeasure_real_abs_ge`, `symmParetoMeasure_real_abs_le`.
* Proved (under standard Lean axioms) `TW₁` edge universality and consequences:
  `tracy_widom_goe_edge_universality`,
  `tracy_widom_goe_of_subexp_tail`, `tracy_widom_goe_lower_edge_universality`,
  `goe_tracy_widom_edge_law`, `wignerMatrix_real_tracy_widom_edge_law`.
* Canonical `megatheorem` pillar (`β = 2`): `tracy_widom_gue_edge_universality`.
* Proved `@[megatheorem_corollary]` `TW₂` consequences: `tracy_widom_gue_of_subexp_tail`,
  `tracy_widom_gue_lower_edge_universality`, `gue_tracy_widom_edge_law`,
  `wignerMatrix_complex_tracy_widom_edge_law`.
* standard Lean axioms `1 × 1` and `2 × 2` Gaussian base-case witnesses:
  `goe_gue_one_largest_eigenvalue_hasLaw`, `goe_two_largest_eigenvalue_eq`,
  `gue_two_largest_eigenvalue_eq`, `goe_two_largest_eigenvalue_mean_eq`,
  `gue_two_largest_eigenvalue_mean_eq`, `goe_two_largest_eigenvalue_mean_pos`,
  `gue_two_largest_eigenvalue_mean_pos`.
* Under standard Lean axioms, heavy-tailed (`α ∈ (2, 4)`) Pareto edge-failure counterexamples:
  `hollowSymmMatrix`,
  `hollowSymmMeasure`, `isGeneralizedWignerMatrix_hollowSymmMatrix`, `paretoEdgeScale`,
  `heavy_tailed_pareto_real_edge_failure`, `hollowHermMatrix`, `hollowHermMeasure`,
  `isGeneralizedWignerMatrix_hollowHermMatrix`, `paretoEdgeScaleComplex`,
  `heavy_tailed_pareto_complex_edge_failure`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Tracy--Widom Fredholm CDFs and unit-variance symmetric Pareto laws -/

private lemma integral_pi_fin_zero_det (t : ℝ) (M : (Fin 0 → ℝ) → Matrix (Fin 0) (Fin 0) ℝ) :
    ∫ x in Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Ioi t), (M x).det = 1 := by
  simp only [Matrix.det_isEmpty, integral_const, smul_eq_mul, mul_one,
    show Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Ioi t) = Set.univ by ext x; simp,
    Measure.restrict_univ, Measure.real_def]
  change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ).toReal = 1; simp

private lemma integral_pi_fin_one_det (t : ℝ) (f : ℝ → ℝ)
    (M : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ) (hM : ∀ x, M x 0 0 = f (x 0)) :
    ∫ x in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioi t), (M x).det = ∫ u in Set.Ioi t, f u := by
  simp_rw [Matrix.det_unique, Fin.default_eq_zero, hM]
  rw [show Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioi t) =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioi t by ext x; simp [Fin.forall_fin_one]]
  exact (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding f (Set.Ioi t)

/-- The `k`-th Fredholm determinant integral term of the GUE Tracy--Widom CDF `F₂`. -/
def airyFredholmTerm (k : ℕ) (s : ℝ) : ℝ :=
  ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
    (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det

/-- Definitional expansion of `ProbabilityTheory.airyFredholmTerm`. -/
theorem airyFredholmTerm_def (k : ℕ) (s : ℝ) :
    airyFredholmTerm k s = ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
      (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det := (rfl)

/-- The `k = 0` Airy Fredholm term equals `1`. -/
@[simp, grind =] theorem airyFredholmTerm_zero (s : ℝ) : airyFredholmTerm 0 s = 1 :=
  integral_pi_fin_zero_det s _

/-- The `k = 1` Airy Fredholm term equals `∫_{t > s} K_{Ai}(t, t) dt`. -/
theorem airyFredholmTerm_one (s : ℝ) :
    airyFredholmTerm 1 s = ∫ t in Set.Ioi s, (airyKernel (t : ℂ) (t : ℂ)).re :=
  integral_pi_fin_one_det s _ _ fun _ ↦ rfl

/-- The GUE (`β = 2`) Tracy--Widom CDF `F₂(s)` given by the Airy Fredholm expansion. -/
def tracyWidomGUECdf (s : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) * airyFredholmTerm k s

/-- Definitional expansion of `ProbabilityTheory.tracyWidomGUECdf`. -/
theorem tracyWidomGUECdf_def (s : ℝ) :
    tracyWidomGUECdf s = ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) * airyFredholmTerm k s := (rfl)

/-- The `k`-th Ferrari--Spohn Hankel Airy Fredholm integral term of the GOE Tracy--Widom CDF. -/
def airyHankelFredholmTerm (k : ℕ) (s : ℝ) : ℝ :=
  ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
    (Matrix.of fun i j : Fin k ↦ (TauCeti.airyAi (x i + x j + s)).re).det

/-- Definitional expansion of `ProbabilityTheory.airyHankelFredholmTerm`. -/
theorem airyHankelFredholmTerm_def (k : ℕ) (s : ℝ) :
    airyHankelFredholmTerm k s = ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
      (Matrix.of fun i j : Fin k ↦ (TauCeti.airyAi (x i + x j + s)).re).det := (rfl)

/-- The `k = 0` Hankel Airy Fredholm term equals `1`. -/
@[simp, grind =] theorem airyHankelFredholmTerm_zero (s : ℝ) : airyHankelFredholmTerm 0 s = 1 :=
  integral_pi_fin_zero_det 0 _

/-- The `k = 1` Hankel Airy Fredholm term equals `∫_{t > 0} Ai(2 t + s) dt`. -/
theorem airyHankelFredholmTerm_one (s : ℝ) :
    airyHankelFredholmTerm 1 s = ∫ t in Set.Ioi (0 : ℝ), (TauCeti.airyAi (t + t + s)).re :=
  integral_pi_fin_one_det 0 _ _ fun _ ↦ rfl

/-- The GOE (`β = 1`) Tracy--Widom CDF `F₁(s)` given by the Ferrari--Spohn Hankel expansion. -/
def tracyWidomGOECdf (s : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) * airyHankelFredholmTerm k s

/-- Definitional expansion of `ProbabilityTheory.tracyWidomGOECdf`. -/
theorem tracyWidomGOECdf_def (s : ℝ) :
    tracyWidomGOECdf s =
      ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) * airyHankelFredholmTerm k s := (rfl)

/-- Scale parameter `t_α = √((α - 2) / α)` normalizing symmetric Pareto(`α`) to variance `1`. -/
def symmParetoScale (α : ℝ) : ℝ := Real.sqrt ((α - 2) / α)

/-- Definitional expansion of `ProbabilityTheory.symmParetoScale`. -/
theorem symmParetoScale_def (α : ℝ) : symmParetoScale α = Real.sqrt ((α - 2) / α) := (rfl)

/-- For `2 < α`, `symmParetoScale α` is strictly positive. -/
theorem symmParetoScale_pos {α : ℝ} (hα : 2 < α) : 0 < symmParetoScale α :=
  Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- For `2 < α`, `(symmParetoScale α) ^ 2 = (α - 2) / α`. -/
theorem symmParetoScale_sq {α : ℝ} (hα : 2 < α) : symmParetoScale α ^ 2 = (α - 2) / α :=
  Real.sq_sqrt (div_nonneg (by linarith) (by linarith))

/-- Unit-variance symmetric Pareto law with tail exponent `α`. -/
def symmParetoMeasure (α : ℝ) : Measure ℝ :=
  ((1 / 2 : ENNReal) • paretoMeasure (symmParetoScale α) α) +
    ((1 / 2 : ENNReal) • (paretoMeasure (symmParetoScale α) α).map Neg.neg)

/-- Definitional expansion of `ProbabilityTheory.symmParetoMeasure`. -/
theorem symmParetoMeasure_def (α : ℝ) :
    symmParetoMeasure α = ((1 / 2 : ENNReal) • paretoMeasure (symmParetoScale α) α) +
      ((1 / 2 : ENNReal) • (paretoMeasure (symmParetoScale α) α).map Neg.neg) := (rfl)

private lemma symmParetoMeasure_apply (α : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    symmParetoMeasure α s = (1 / 2 : ENNReal) * paretoMeasure (symmParetoScale α) α s +
      (1 / 2 : ENNReal) * paretoMeasure (symmParetoScale α) α (Neg.neg ⁻¹' s) := by
  simp only [symmParetoMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.map_apply measurable_neg hs]

/-- For every `2 < α`, `symmParetoMeasure α` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_symmParetoMeasure {α : ℝ} (hα : 2 < α) :
    IsProbabilityMeasure (symmParetoMeasure α) := by
  have _ := isProbabilityMeasure_paretoMeasure (symmParetoScale_pos hα) (by linarith)
  exact ⟨by rw [symmParetoMeasure_apply α MeasurableSet.univ, Set.preimage_univ, measure_univ];
            simpa using ENNReal.add_halves 1⟩

/-- `symmParetoMeasure α` is invariant under negation `x ↦ -x` for every `α : ℝ`. -/
theorem symmParetoMeasure_map_neg (α : ℝ) :
    (symmParetoMeasure α).map Neg.neg = symmParetoMeasure α := by
  rw [symmParetoMeasure_def, Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_map measurable_neg measurable_neg,
    show Neg.neg ∘ (Neg.neg : ℝ → ℝ) = id from funext neg_neg, Measure.map_id, add_comm]

/-- Exact real-power integrability criterion under `symmParetoMeasure α` (`2 < α`). -/
theorem integrable_rpow_abs_symmParetoMeasure_iff {α : ℝ} (hα : 2 < α) (q : ℝ) :
    Integrable (fun y : ℝ ↦ |y| ^ q) (symmParetoMeasure α) ↔ q < α := by
  have ht := symmParetoScale_pos hα
  rw [symmParetoMeasure_def, integrable_add_measure, integrable_smul_measure (by simp) (by simp),
    integrable_smul_measure (by simp) (by simp),
    integrable_map_measure (continuous_abs.measurable.pow_const q).aestronglyMeasurable
      measurable_neg.aemeasurable]
  simp only [Function.comp_def, abs_neg, and_self]
  exact (integrable_congr ((ae_paretoMeasure_mem_Ici _ α).mono fun y hy ↦ by
    rw [abs_of_nonneg (ht.le.trans hy)])).trans
      (integrable_rpow_paretoMeasure_iff ht (by linarith) q)

/-- For `2 < α ≤ 4`, the fourth moment of `symmParetoMeasure α` diverges. -/
theorem not_integrable_pow_four_symmParetoMeasure {α : ℝ} (hα2 : 2 < α) (hα4 : α ≤ 4) :
    ¬ Integrable (fun y : ℝ ↦ |y| ^ 4) (symmParetoMeasure α) := by
  rw [show (fun y : ℝ ↦ |y| ^ 4) = fun y : ℝ ↦ |y| ^ (4 : ℝ) from funext fun y ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
    integrable_rpow_abs_symmParetoMeasure_iff hα2 4]; linarith

/-- For `2 < α`, the identity lies in `L²(symmParetoMeasure α)`. -/
theorem memLp_two_symmParetoMeasure {α : ℝ} (hα : 2 < α) : MemLp id 2 (symmParetoMeasure α) := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable,
    show (fun y : ℝ ↦ id y ^ 2) = fun y : ℝ ↦ |y| ^ (2 : ℝ) from funext fun y ↦ by
      rw [id_eq, Real.rpow_two, sq_abs], integrable_rpow_abs_symmParetoMeasure_iff hα 2]; exact hα

/-- By negation symmetry, `symmParetoMeasure α` has mean `0`. -/
theorem integral_id_symmParetoMeasure (α : ℝ) : ∫ y : ℝ, y ∂symmParetoMeasure α = 0 := by
  have h1 : ∫ y : ℝ, y ∂symmParetoMeasure α = -∫ y : ℝ, y ∂symmParetoMeasure α := by
    conv_lhs => rw [← symmParetoMeasure_map_neg α]
    exact (integral_map (μ := symmParetoMeasure α) (f := id)
      measurable_neg.aemeasurable measurable_id.aestronglyMeasurable).trans
      (integral_neg (f := fun x : ℝ ↦ x))
  linarith

/-- For `2 < α`, `symmParetoMeasure α` has unit second moment `∫ y² = 1`. -/
theorem integral_sq_symmParetoMeasure {α : ℝ} (hα : 2 < α) :
    ∫ y : ℝ, y ^ 2 ∂symmParetoMeasure α = 1 := by
  have ht := symmParetoScale_pos hα
  have hp := (integrable_sq_paretoMeasure_iff ht (by linarith)).mpr hα
  have hn : Integrable (fun y : ℝ ↦ y ^ 2) ((paretoMeasure (symmParetoScale α) α).map Neg.neg) := by
    rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]; simpa [Function.comp_def]
  rw [symmParetoMeasure_def, integral_add_measure (hp.smul_measure (by simp))
      (hn.smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    integral_map measurable_neg.aemeasurable (by fun_prop)]
  simp only [neg_sq, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [integral_pow_paretoMeasure ht (n := 2) (by norm_cast), Nat.cast_ofNat,
    symmParetoScale_sq hα]
  field_simp [(show α ≠ 0 by linarith), (show α - 2 ≠ 0 by linarith)]; norm_num

private lemma paretoMeasure_singleton_zero {t α : ℝ} (x : ℝ) : paretoMeasure t α {x} = 0 := by
  rw [paretoMeasure_eq_withDensity_ofReal, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]

/-- Exact two-sided tail probability of `symmParetoMeasure α` (`2 < α`) above `t_α`. -/
theorem symmParetoMeasure_real_abs_ge {α : ℝ} (hα : 2 < α) {x : ℝ} (hx : symmParetoScale α ≤ x) :
    (symmParetoMeasure α).real {y : ℝ | x ≤ |y|} = (symmParetoScale α / x) ^ α := by
  set t := symmParetoScale α; have ht := symmParetoScale_pos hα; have hα0 : 0 < α := by linarith
  have hx0 : 0 < x := ht.trans_le hx; have _ := isProbabilityMeasure_paretoMeasure ht hα0
  have hae : ({y : ℝ | x ≤ |y|} : Set ℝ) =ᵐ[paretoMeasure t α] Set.Ioi x := by
    have hne : ∀ᵐ y : ℝ ∂paretoMeasure t α, y ≠ x := by
      rw [ae_iff]; simpa using paretoMeasure_singleton_zero (t := t) (α := α) x
    filter_upwards [(ae_paretoMeasure_mem_Ici t α).and hne] with y ⟨hty, hyx⟩
    simp only [Set.mem_Ioi, abs_of_nonneg (ht.le.trans hty)]
    exact ⟨fun h ↦ lt_of_le_of_ne h hyx.symm, le_of_lt⟩
  have htail : paretoMeasure t α {y : ℝ | x ≤ |y|} = ENNReal.ofReal ((t / x) ^ α) := by
    have h := cdf_paretoMeasure_eq (t := t) ht hα0 x
    rw [ite_eq_right (not_lt.mpr hx), cdf_eq_real] at h
    have hle : (t / x) ^ α ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hx0).mpr hx) hα0.le
    rw [measure_congr hae, ← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
      measure_univ, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def, h,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]; ring_nf
  rw [Measure.real_def, symmParetoMeasure_apply α
      (measurableSet_le measurable_const continuous_abs.measurable),
    show Neg.neg ⁻¹' {y : ℝ | x ≤ |y|} = {y : ℝ | x ≤ |y|} by ext y; simp, htail, ← add_mul,
    ENNReal.add_halves, one_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Exact closed-ball probability `{y | |y| ≤ x}` under `symmParetoMeasure α` (`2 < α`). -/
theorem symmParetoMeasure_real_abs_le {α : ℝ} (hα : 2 < α) {x : ℝ} (hx : symmParetoScale α ≤ x) :
    (symmParetoMeasure α).real {y : ℝ | |y| ≤ x} = 1 - (symmParetoScale α / x) ^ α := by
  have _ := isProbabilityMeasure_symmParetoMeasure hα
  have hne (c : ℝ) : ∀ᵐ y : ℝ ∂symmParetoMeasure α, y ≠ c := by
    rw [ae_iff]; simp only [ne_eq, Decidable.not_not, Set.ofPred_eq_eq_singleton]
    rw [symmParetoMeasure_apply α (measurableSet_singleton c),
      show Neg.neg ⁻¹' ({c} : Set ℝ) = {-c} by ext y; simp, paretoMeasure_singleton_zero,
      paretoMeasure_singleton_zero, mul_zero, add_zero]
  have hlt_ae : ({y : ℝ | x < |y|} : Set ℝ) =ᵐ[symmParetoMeasure α] {y : ℝ | x ≤ |y|} := by
    filter_upwards [(hne x).and (hne (-x))] with y ⟨h1, h2⟩
    refine ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_⟩
    rcases eq_or_eq_neg_of_abs_eq heq.symm with rfl | rfl <;> [exact h1 rfl; exact h2 rfl]
  rw [show {y : ℝ | |y| ≤ x} = {y : ℝ | x < |y|}ᶜ by ext y; simp,
    probReal_compl_eq_one_sub (measurableSet_lt measurable_const continuous_abs.measurable),
    measureReal_congr hlt_ae, symmParetoMeasure_real_abs_ge hα hx]

/-! ### Canonical megatheorems and `@[megatheorem_corollary]` consequences -/

/-- **Tracy--Widom `TW₁` edge universality** for real symmetric asymptotic generalized Wigner
ensembles under uniform `(4 + ε)`-moment bounds (`ε > 0`, `M > 0`). -/
theorem tracy_widom_goe_edge_universality
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hsym : ∀ N, 0 < N → IsRealSymmetricEnsemble (H N))
    (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N))
    (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M) (s : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      Filter.atTop (nhds (tracyWidomGOECdf s)) := by
  have heq : tracyWidomGOECdf s = airyHankelCdf s := by
    rw [tracyWidomGOECdf_def, airyHankelCdf_eq_series]
    simp_rw [airyHankelFredholmTerm_def]
  rw [heq]
  exact (tracy_widom_goe_edge_universality_zfc P H hε hM hW hsym hmem hmom s).congr fun n ↦ by
    rw [← one_mul ((P (n + 1)).real _), ← probReal_univ (μ := P (n + 1)), probReal_univ, one_mul]

/-- **Tracy--Widom `TW₂` edge universality** for complex Hermitian asymptotic generalized Wigner
ensembles under uniform `(4 + ε)`-moment bounds (`ε > 0`, `M > 0`). -/
theorem tracy_widom_gue_edge_universality
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hsym : ∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N))
    (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N))
    (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M) (s : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      Filter.atTop (nhds (tracyWidomGUECdf s)) := by
  have hcdf : tracyWidomGUECdf s = airyFredholmSeries s := by
    simp only [tracyWidomGUECdf_def, airyFredholmTerm_def, airyFredholmSeries_def]
  rw [hcdf]
  exact tracy_widom_gue_edge_universality_airy P H hε hM hW hsym hmem hmom s

section EdgeCorollaries
variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  (P : ∀ N, Measure (Ω N)) (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
private lemma lower_edge_congr {c₁ c₂ c₃ s L : ℝ}
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hneg : Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).neg.isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (nhds L)) :
    Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (-((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨n, by simp⟩ - 2) ≤ s})
      atTop (nhds L) :=
  hneg.congr fun n ↦ congrArg (P (n + 1)).real (Set.ext fun ω ↦ by
    simp only [Set.mem_ofPred_eq]
    rw [((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀_neg_zero (Nat.succ_pos n)]; rfl)
variable [∀ N, IsProbabilityMeasure (P N)]
private lemma five_moment_of_subexp_tail {N : ℕ} {c₁ c₂ c₃ ϑ B : ℝ}
    (hW : IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (htail : ∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    (i j : Fin N) :
    MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + 1)) (P N) ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + 1 : ℝ) ∂(P N) ≤
        B * Real.Gamma ((5 : ℝ) / ϑ + 1) :=
  have hae : AEMeasurable (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) :=
    ((((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW).2.2.2.2.1 i j).const_mul _).aemeasurable
  ⟨by rw [show ENNReal.ofReal (4 + 1 : ℝ) = ((5 : ℕ) : ENNReal) by norm_num]
      exact (htail i j).memLp_of_nat hae 5,
    by simp_rw [show (4 + 1 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
       exact (htail i j).integral_norm_pow_le hae 5⟩
section Subexp
variable {c₁ c₂ c₃ ϑ B : ℝ} (hϑ : 0 < ϑ) (hB : 0 < B)
  (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
include hϑ hB
/-- **Subexponential real symmetric edge universality**: subexponential tails imply `TW₁`. -/
theorem tracy_widom_goe_of_subexp_tail (hsym : ∀ N, 0 < N → IsRealSymmetricEnsemble (H N))
    (htail : ∀ N, 0 < N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (nhds (tracyWidomGOECdf s)) :=
  tracy_widom_goe_edge_universality P H zero_lt_one
    (mul_pos hB (Real.Gamma_pos_of_pos (by positivity))) hW hsym
    (fun N hN i j ↦ (five_moment_of_subexp_tail P H (hW N hN) (htail N hN) i j).1)
    (fun N hN i j ↦ (five_moment_of_subexp_tail P H (hW N hN) (htail N hN) i j).2) s

/-- **Subexponential complex Hermitian edge universality**: subexponential tails imply `TW₂`. -/
theorem tracy_widom_gue_of_subexp_tail (hsym : ∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N))
    (htail : ∀ N, 0 < N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (nhds (tracyWidomGUECdf s)) :=
  tracy_widom_gue_edge_universality P H zero_lt_one
    (mul_pos hB (Real.Gamma_pos_of_pos (by positivity))) hW hsym
    (fun N hN i j ↦ (five_moment_of_subexp_tail P H (hW N hN) (htail N hN) i j).1)
    (fun N hN i j ↦ (five_moment_of_subexp_tail P H (hW N hN) (htail N hN) i j).2) s
end Subexp
section Lower
variable {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
  (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
include hε hM
/-- **Lower-edge `TW₁` universality**: `N^{2/3} (-λ_{\min}(H_N) - 2) → F₁(s)`. -/
theorem tracy_widom_goe_lower_edge_universality (hsym : ∀ N, 0 < N → IsRealSymmetricEnsemble (H N))
    (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N))
    (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (-((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨n, by simp⟩ - 2) ≤ s})
      atTop (nhds (tracyWidomGOECdf s)) :=
  lower_edge_congr P H hW <| tracy_widom_goe_edge_universality P (fun N ω ↦ -H N ω) hε hM
    (fun N hN ↦ (hW N hN).neg) (fun N hN ↦ (hsym N hN).neg)
    (fun N hN i j ↦ by convert (hmem N hN i j).neg using 1; ext ω; simp)
    (fun N hN i j ↦ by simpa only [Matrix.neg_apply, mul_neg, norm_neg] using hmom N hN i j) s

/-- **Lower-edge `TW₂` universality**: `N^{2/3} (-λ_{\min}(H_N) - 2) → F₂(s)`. -/
theorem tracy_widom_gue_lower_edge_universality
    (hsym : ∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N))
    (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N))
    (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (-((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨n, by simp⟩ - 2) ≤ s})
      atTop (nhds (tracyWidomGUECdf s)) :=
  lower_edge_congr P H hW <| tracy_widom_gue_edge_universality P (fun N ω ↦ -H N ω) hε hM
    (fun N hN ↦ (hW N hN).neg) (fun N hN ↦ (hsym N hN).neg)
    (fun N hN i j ↦ by convert (hmem N hN i j).neg using 1; ext ω; simp)
    (fun N hN i j ↦ by simpa only [Matrix.neg_apply, mul_neg, norm_neg] using hmom N hN i j) s
end Lower
end EdgeCorollaries

/-- **GOE Tracy--Widom edge law**: unrescaled `GOE(N)` converges to `tracyWidomGOECdf`. -/
theorem goe_tracy_widom_edge_law (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (gaussianMatrixMeasure (n + 1)).real {g | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
      ((isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (nhds (tracyWidomGOECdf s)) :=
  tracy_widom_goe_of_subexp_tail gaussianMatrixMeasure (gaussianEnsemble 1) zero_lt_one
    (by positivity) isAsymptoticWignerMatrix_gaussianEnsemble_one
    (fun N _ ↦ isRealSymmetricEnsemble_gaussianEnsemble_one N) hasSubexpTail_gaussianEnsemble_one s

/-- **GUE Tracy--Widom edge law**: `GUE(N)` converges to `tracyWidomGUECdf`. -/
theorem gue_tracy_widom_edge_law (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (gaussianMatrixMeasure (n + 1)).real {g | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
      ((isHermitian_gaussianEnsemble 2 (n + 1) g).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (nhds (tracyWidomGUECdf s)) :=
  tracy_widom_gue_of_subexp_tail gaussianMatrixMeasure (gaussianEnsemble 2) zero_lt_one
    (by positivity)
    (fun N hN ↦ (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN).isAsymptoticWignerMatrix)
    (fun N _ ↦ isComplexHermitianEnsemble_gaussianEnsemble_two N)
    hasSubexpTail_gaussianEnsemble_two s

private lemma isAsymptoticWignerMatrix_wignerMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : TauCeti.StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ} {σ2 : ℝ}
    (hξ_meas : ∀ ij, Measurable (ξ ij)) (hη_meas : ∀ i, Measurable (η i))
    (hindep : iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem2 : ∀ ij, MemLp (ξ ij) 2 P) (hη_mem2 : ∀ i, MemLp (η i) 2 P)
    (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0) (hη_mean : ∀ i, ∫ ω, η i ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = 1) (hη_var : ∀ i, ∫ ω, η i ω ^ 2 ∂P = σ2)
    {N : ℕ} (hN : 0 < N) :
    IsAsymptoticWignerMatrix (TauCeti.wignerMatrix ξ η N) P 1 (max 1 σ2) |σ2 - 1| := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmeas (i j : Fin N) : Measurable fun ω ↦ TauCeti.wignerMatrix ξ η N ω i j := by
    rcases lt_trichotomy i.val j.val with h | h | h
    · simp_rw [TauCeti.wignerMatrix_apply_of_lt _ _ _ h]; exact (hξ_meas _).const_mul _
    · obtain rfl := Fin.ext h; simp_rw [TauCeti.wignerMatrix_apply_self]
      exact (Complex.measurable_ofReal.comp (hη_meas _)).const_mul _
    · simp_rw [TauCeti.wignerMatrix_apply_of_gt _ _ _ h]
      exact (continuous_star.measurable.comp (hξ_meas _)).const_mul _
  let e : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → TauCeti.StrictUpper ⊕ ℕ := fun p ↦
    if h : p.val.1.val < p.val.2.val then Sum.inl ⟨(p.val.1.val, p.val.2.val), h⟩ else Sum.inr
        p.val.1.val
  have he : Function.Injective e := fun p q hpq ↦ by
    dsimp only [e] at hpq; split_ifs at hpq with hp hq hq
    · simp only [Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hpq
      exact Subtype.ext (Prod.ext (Fin.ext hpq.1) (Fin.ext hpq.2))
    · simp only [Sum.inr.injEq] at hpq
      have hp' : p.val.1 = p.val.2 := le_antisymm p.property (not_lt.mp hp)
      have hq' : q.val.1 = q.val.2 := le_antisymm q.property (not_lt.mp hq)
      have h1 : p.val.1 = q.val.1 := Fin.ext hpq
      exact Subtype.ext (Prod.ext h1 (hp'.symm.trans (h1.trans hq')))
  have hind : iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
      fun ω ↦ TauCeti.wignerMatrix ξ η N ω p.val.1 p.val.2) P := by
    refine ((hindep.precomp he).comp (fun _ z ↦ ((Real.sqrt N : ℂ)⁻¹) * z)
      (fun _ ↦ measurable_const_mul _)).congr fun p ↦ .of_forall fun ω ↦ ?_
    dsimp only [Function.comp_apply, e]; split_ifs with h
    · exact (TauCeti.wignerMatrix_apply_of_lt ξ η ω h).symm
    · have heq : p.val.1 = p.val.2 := le_antisymm p.property (not_lt.mp h)
      rw [← heq]; exact (TauCeti.wignerMatrix_apply_self ξ η ω p.val.1).symm
  have hsq (i j : Fin N) :
      ∫ ω, ‖TauCeti.wignerMatrix ξ η N ω i j‖ ^ 2 ∂P = (if i = j then σ2 else 1) / N := by
    have hs : ‖(Real.sqrt N : ℂ)⁻¹‖ ^ 2 = (N : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    rcases lt_trichotomy i.val j.val with h | h | h
    · simp only [TauCeti.wignerMatrix_apply_of_lt _ _ _ h, norm_mul, mul_pow, hs,
        integral_const_mul, hξ_var, Fin.ne_of_lt h, ↓reduceIte, mul_one, one_div]
    · obtain rfl := Fin.ext h
      simp_rw [TauCeti.wignerMatrix_apply_self, norm_mul, mul_pow, hs, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      rw [integral_const_mul, hη_var]; simp [inv_mul_eq_div]
    · simp only [TauCeti.wignerMatrix_apply_of_gt _ _ _ h, norm_mul, norm_star, mul_pow, hs,
        integral_const_mul, hξ_var, Fin.ne_of_gt h, ↓reduceIte, mul_one, one_div]
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨zero_lt_one, le_max_left _ _, abs_nonneg _,
    fun ω ↦ TauCeti.wignerMatrix_isHermitian ξ η ω N,
    hmeas, hind,
    fun i j ↦ TauCeti.memLp_wignerMatrix_apply (fun ij _ ↦ hξ_mem2 ij) (fun k _ ↦ hη_mem2 k) i j,
    fun i j ↦ TauCeti.integral_wignerMatrix_apply_eq_zero
      (fun ij _ ↦ hξ_mean ij) (fun k _ ↦ hη_mean k) i j, fun i ↦ ?_,
    fun i j hij ↦ by rw [hsq, ite_eq_right hij], fun i j ↦ by
      rw [hsq]; exact div_le_div_of_nonneg_right
        (by split_ifs <;> [exact le_max_right _ _; exact le_max_left _ _]) (Nat.cast_nonneg N)⟩
  simp_rw [hsq i]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl,
    Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm],
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one,
    show σ2 / (N : ℝ) + ((N : ℝ) - 1) * (1 / (N : ℝ)) - 1 = (σ2 - 1) / (N : ℝ) by
      field_simp [hNpos.ne']; ring,
    abs_div, abs_of_pos hNpos]

private lemma wignerMatrix_four_plus_eps_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : TauCeti.StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ} {ε M : ℝ}
    (hξ_mem : ∀ ij, MemLp (ξ ij) (ENNReal.ofReal (4 + ε)) P)
    (hη_mem : ∀ i, MemLp (η i) (ENNReal.ofReal (4 + ε)) P)
    (hξ_mom : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ (4 + ε) ∂P ≤ M)
    (hη_mom : ∀ i, ∫ ω, |η i ω| ^ (4 + ε) ∂P ≤ M)
    {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * TauCeti.wignerMatrix ξ η N ω i j)
      (ENNReal.ofReal (4 + ε)) P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * TauCeti.wignerMatrix ξ η N ω i j‖ ^ (4 + ε) ∂P ≤ M := by
  have hsn : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp_rw [TauCeti.wignerMatrix_apply_of_lt _ _ _ h, mul_inv_cancel_left₀ hsn]
    exact ⟨hξ_mem _, hξ_mom _⟩
  · obtain rfl := Fin.ext h
    simp_rw [TauCeti.wignerMatrix_apply_self, mul_inv_cancel_left₀ hsn]
    exact ⟨(hη_mem _).ofReal, by simpa only [Complex.norm_real, Real.norm_eq_abs] using hη_mom _⟩
  · simp_rw [TauCeti.wignerMatrix_apply_of_gt _ _ _ h, mul_inv_cancel_left₀ hsn]
    exact ⟨(hξ_mem _).star, by simpa only [norm_star] using hξ_mom _⟩

/-- **Standard real symmetric Wigner edge law**: `TauCeti.wignerMatrix` with real entries,
off-diagonal variance `1`, diagonal variance `σ2`, and uniform `(4 + ε)`-moment bound obeys `TW₁`.
-/
theorem wignerMatrix_real_tracy_widom_edge_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : TauCeti.StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ) {σ2 ε M : ℝ}
    (hε : 0 < ε) (hM : 0 < M)
    (hξ_meas : ∀ ij, Measurable (ξ ij)) (hη_meas : ∀ i, Measurable (η i))
    (hindep : iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hreal : ∀ ij ω, (ξ ij ω).im = 0)
    (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0) (hη_mean : ∀ i, ∫ ω, η i ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = 1) (hη_var : ∀ i, ∫ ω, η i ω ^ 2 ∂P = σ2)
    (hξ_mem : ∀ ij, MemLp (ξ ij) (ENNReal.ofReal (4 + ε)) P)
    (hη_mem : ∀ i, MemLp (η i) (ENNReal.ofReal (4 + ε)) P)
    (hξ_mom : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ (4 + ε) ∂P ≤ M)
    (hη_mom : ∀ i, ∫ ω, |η i ω| ^ (4 + ε) ∂P ≤ M) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        ((TauCeti.wignerMatrix_isHermitian ξ η ω (n + 1)).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (nhds (tracyWidomGOECdf s)) := by
  have h2le : (2 : ENNReal) ≤ ENNReal.ofReal (4 + ε) := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact tracy_widom_goe_edge_universality (fun _ ↦ P) (TauCeti.wignerMatrix ξ η) hε hM
    (fun N hN ↦ isAsymptoticWignerMatrix_wignerMatrix hξ_meas hη_meas hindep
      (fun ij ↦ (hξ_mem ij).mono_exponent h2le) (fun i ↦ (hη_mem i).mono_exponent h2le)
      hξ_mean hη_mean hξ_var hη_var hN)
    (fun N _ ↦ by
      rw [isRealSymmetricEnsemble_def]; intro ω i j
      rcases lt_trichotomy i.val j.val with h | h | h
      · rw [TauCeti.wignerMatrix_apply_of_lt _ _ _ h, ← Complex.ofReal_inv, Complex.mul_im]
        simp [hreal]
      · obtain rfl := Fin.ext h
        rw [TauCeti.wignerMatrix_apply_self, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
        exact Complex.ofReal_im _
      · rw [TauCeti.wignerMatrix_apply_of_gt _ _ _ h, ← Complex.ofReal_inv, Complex.mul_im]
        simp [hreal])
    (fun N hN i j ↦ (wignerMatrix_four_plus_eps_moment hξ_mem hη_mem hξ_mom hη_mom hN i j).1)
    (fun N hN i j ↦ (wignerMatrix_four_plus_eps_moment hξ_mem hη_mem hξ_mom hη_mom hN i j).2) s

/-- **Standard complex Hermitian Wigner edge law**: `TauCeti.wignerMatrix` with independent
equal-variance real/imaginary parts, off-diagonal variance `1`, diagonal variance `σ2`, and
uniform `(4 + ε)`-moment bound obeys `TW₂`. -/
theorem wignerMatrix_complex_tracy_widom_edge_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : TauCeti.StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ) {σ2 ε M : ℝ}
    (hε : 0 < ε) (hM : 0 < M)
    (hξ_meas : ∀ ij, Measurable (ξ ij)) (hη_meas : ∀ i, Measurable (η i))
    (hindep : iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hcplx : ∀ ij, IndepFun (fun ω ↦ (ξ ij ω).re) (fun ω ↦ (ξ ij ω).im) P ∧
      ∫ ω, (ξ ij ω).re ^ 2 ∂P = ∫ ω, (ξ ij ω).im ^ 2 ∂P)
    (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0) (hη_mean : ∀ i, ∫ ω, η i ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = 1) (hη_var : ∀ i, ∫ ω, η i ω ^ 2 ∂P = σ2)
    (hξ_mem : ∀ ij, MemLp (ξ ij) (ENNReal.ofReal (4 + ε)) P)
    (hη_mem : ∀ i, MemLp (η i) (ENNReal.ofReal (4 + ε)) P)
    (hξ_mom : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ (4 + ε) ∂P ≤ M)
    (hη_mom : ∀ i, ∫ ω, |η i ω| ^ (4 + ε) ∂P ≤ M) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        ((TauCeti.wignerMatrix_isHermitian ξ η ω (n + 1)).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (nhds (tracyWidomGUECdf s)) := by
  have h2le : (2 : ENNReal) ≤ ENNReal.ofReal (4 + ε) := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact tracy_widom_gue_edge_universality (fun _ ↦ P) (TauCeti.wignerMatrix ξ η) hε hM
    (fun N hN ↦ isAsymptoticWignerMatrix_wignerMatrix hξ_meas hη_meas hindep
      (fun ij ↦ (hξ_mem ij).mono_exponent h2le) (fun i ↦ (hη_mem i).mono_exponent h2le)
      hξ_mean hη_mean hξ_var hη_var hN)
    (fun N _ ↦ by
      rw [isComplexHermitianEnsemble_def]; intro i j hij
      have hre (ω) : (TauCeti.wignerMatrix ξ η N ω i j).re =
          (Real.sqrt N)⁻¹ * (ξ ⟨(i.val, j.val), hij⟩ ω).re := by
        rw [TauCeti.wignerMatrix_apply_of_lt _ _ _ hij, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      have him (ω) : (TauCeti.wignerMatrix ξ η N ω i j).im =
          (Real.sqrt N)⁻¹ * (ξ ⟨(i.val, j.val), hij⟩ ω).im := by
        rw [TauCeti.wignerMatrix_apply_of_lt _ _ _ hij, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
      simp_rw [hre, him, mul_pow, integral_const_mul]
      exact ⟨(hcplx _).1.comp (measurable_const_mul _) (measurable_const_mul _),
        congrArg ((Real.sqrt N)⁻¹ ^ 2 * ·) (hcplx _).2⟩)
    (fun N hN i j ↦ (wignerMatrix_four_plus_eps_moment hξ_mem hη_mem hξ_mom hη_mom hN i j).1)
    (fun N hN i j ↦ (wignerMatrix_four_plus_eps_moment hξ_mem hη_mem hξ_mom hη_mom hN i j).2) s

/-! ### Base-case (under standard Lean axioms) witnesses: `1 × 1` and `2 × 2` GOE / GUE edge laws -/

/-- **Base case (`N = 1`)**: `1 × 1` GOE has law `N(0, 2)` and `1 × 1` GUE has law `N(0, 1)`. -/
theorem goe_gue_one_largest_eigenvalue_hasLaw :
    HasLaw (fun g ↦ (isHermitian_gaussianEnsemble 1 1 g).eigenvalues₀ 0)
      (gaussianReal 0 2) (gaussianMatrixMeasure 1) ∧
    HasLaw (fun g ↦ (isHermitian_gaussianEnsemble 2 1 g).eigenvalues₀ 0)
      (gaussianReal 0 1) (gaussianMatrixMeasure 1) := by
  have heq (β : ℕ) : (fun g ↦ (isHermitian_gaussianEnsemble β 1 g).eigenvalues₀ 0) =
      fun g ↦ (gaussianEnsemble β 1 g 0 0).re :=
    funext fun g ↦ (isHermitian_gaussianEnsemble β 1 g).eigenvalues₀_fin_one
  rw [heq 1, heq 2]
  let ev (p : Fin 1 × Fin 1) (g : Fin 1 × Fin 1 → ℝ) : ℝ := g p
  have hlaw := hasLaw_eval_gaussianMatrixMeasure 1 (0, 0)
  exact ⟨gaussianEnsemble_one_zero_zero_hasLaw ev hlaw,
    gaussianEnsemble_two_zero_zero_hasLaw ev hlaw⟩

/-- Exact formula for the largest eigenvalue of `2 × 2` GOE in terms of the Gaussian array `g`. -/
theorem goe_two_largest_eigenvalue_eq (g : Fin 2 × Fin 2 → ℝ) :
    (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 = (g (0, 0) + g (1, 1)) / 2 +
      Real.sqrt ((g (0, 0) - g (1, 1)) ^ 2 + 2 * g (0, 1) ^ 2) / 2 := by
  rw [(isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀_fin_two_zero]
  have hdiag (i : Fin 2) : (gaussianEnsemble 1 2 g i i).re = g (i, i) := by
    rw [gaussianEnsemble_apply_self_of_eq_one g rfl i]; simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  have h01 : ‖gaussianEnsemble 1 2 g 0 1‖ ^ 2 = g (0, 1) ^ 2 / 2 := by
    rw [gaussianEnsemble_apply_of_lt_of_eq_one g rfl (by decide : (0 : Fin 2) < 1), norm_mul,
      mul_pow, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Nat.cast_ofNat, Real.sq_sqrt zero_le_two, sq_abs]
    ring
  rw [hdiag 0, hdiag 1, h01]; ring_nf

/-- Exact formula for the largest eigenvalue of `2 × 2` GUE in terms of the Gaussian array `g`. -/
theorem gue_two_largest_eigenvalue_eq (g : Fin 2 × Fin 2 → ℝ) :
    (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 =
      (g (0, 0) + g (1, 1)) / (2 * Real.sqrt 2) +
      Real.sqrt (((g (0, 0) - g (1, 1)) / Real.sqrt 2) ^ 2 + g (0, 1) ^ 2 + g (1, 0) ^ 2) / 2 := by
  rw [(isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀_fin_two_zero]
  have hdiag (i : Fin 2) : (gaussianEnsemble 2 2 g i i).re = g (i, i) / Real.sqrt 2 := by
    rw [gaussianEnsemble_apply_self_of_ne_one g (by decide) i, Nat.cast_ofNat,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
  have h01 : ‖gaussianEnsemble 2 2 g 0 1‖ ^ 2 = (g (0, 1) ^ 2 + g (1, 0) ^ 2) / 4 := by
    rw [gaussianEnsemble_apply_of_lt_of_ne_one g (by decide) (by decide : (0 : Fin 2) < 1),
      norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Nat.cast_ofNat, Real.sq_sqrt zero_le_two,
      Complex.norm_sq_add_I_mul_div_sqrt_two]; ring
  rw [hdiag 0, hdiag 1, h01, show (g (0, 0) / Real.sqrt 2 - g (1, 1) / Real.sqrt 2) ^ 2 +
      4 * ((g (0, 1) ^ 2 + g (1, 0) ^ 2) / 4) =
    ((g (0, 0) - g (1, 1)) / Real.sqrt 2) ^ 2 + g (0, 1) ^ 2 + g (1, 0) ^ 2 by ring]; ring

private lemma gaussian_coord_integrable (p : Fin 2 × Fin 2) :
    Integrable (fun g : Fin 2 × Fin 2 → ℝ ↦ g p) (gaussianMatrixMeasure 2) :=
  ((hasLaw_eval_gaussianMatrixMeasure 2 p).memLp (memLp_id_gaussianReal 1)).integrable le_rfl

private lemma integral_two_diag_sum_zero (d : ℝ) :
    ∫ g : Fin 2 × Fin 2 → ℝ, (g (0, 0) + g (1, 1)) / d ∂gaussianMatrixMeasure 2 = 0 := by
  have h00 := gaussian_coord_integrable (0, 0); have h11 := gaussian_coord_integrable (1, 1)
  rw [integral_div, integral_add h00 h11, (hasLaw_eval_gaussianMatrixMeasure 2 (0, 0)).integral_eq,
    (hasLaw_eval_gaussianMatrixMeasure 2 (1, 1)).integral_eq, integral_id_gaussianReal]; simp

/-- **Base case (`N = 2`, exact GOE expectation)**: `E[λ_max(GOE(2))] = √π / 2`. -/
theorem goe_two_largest_eigenvalue_mean_eq :
    ∫ g, (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 ∂gaussianMatrixMeasure 2 =
      Real.sqrt Real.pi / 2 := by
  have hsplit (g : Fin 2 × Fin 2 → ℝ) : (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 =
      (g (0, 0) + g (1, 1)) / 2 + ((isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 -
        (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 1) / 2 := by
    rw [(isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀_fin_two_gap,
      (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀_fin_two_zero]
    have hdiag (i : Fin 2) : (gaussianEnsemble 1 2 g i i).re = g (i, i) := by
      rw [gaussianEnsemble_apply_self_of_eq_one g rfl i]
      simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [hdiag 0, hdiag 1]; ring
  have hlaw := goe_two_gap_hasLaw_chiMeasure
  have hgap_int : Integrable (fun g ↦ (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 -
      (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 1) (gaussianMatrixMeasure 2) :=
    (integrable_map_measure (g := fun x : ℝ ↦ x) aestronglyMeasurable_id hlaw.aemeasurable).mp
      (by rw [hlaw.map_eq]; simpa only [pow_one] using integrable_pow_chiMeasure 2 (Real.sqrt 2) 1)
  have hdiag_int : Integrable (fun g : Fin 2 × Fin 2 → ℝ ↦ (g (0, 0) + g (1, 1)) / 2)
      (gaussianMatrixMeasure 2) :=
    ((gaussian_coord_integrable (0, 0)).add (gaussian_coord_integrable (1, 1))).div_const 2
  rw [show (fun g ↦ (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0) =
      fun g ↦ (g (0, 0) + g (1, 1)) / 2 + ((isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 -
        (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 1) / 2 from funext hsplit,
    integral_add hdiag_int (hgap_int.div_const 2),
    integral_two_diag_sum_zero, zero_add, integral_div, hlaw.integral_eq,
    integral_id_chiMeasure (by norm_num) (Real.sqrt_pos.mpr zero_lt_two),
    Real.mul_self_sqrt zero_le_two, show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one]
  ring

/-- **Base case (`N = 2`, exact GUE expectation)**: `E[λ_max(GUE(2))] = √(2 / π)`. -/
theorem gue_two_largest_eigenvalue_mean_eq :
    ∫ g, (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 ∂gaussianMatrixMeasure 2 =
      Real.sqrt (2 / Real.pi) := by
  have hsplit (g : Fin 2 × Fin 2 → ℝ) : (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 =
      (g (0, 0) + g (1, 1)) / (2 * Real.sqrt 2) +
        ((isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 -
          (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 1) / 2 := by
    rw [(isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀_fin_two_gap,
      (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀_fin_two_zero]
    have hdiag (i : Fin 2) : (gaussianEnsemble 2 2 g i i).re = g (i, i) / Real.sqrt 2 := by
      rw [gaussianEnsemble_apply_self_of_ne_one g (by decide) i, Nat.cast_ofNat,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
    rw [hdiag 0, hdiag 1]; ring
  have hlaw := gue_two_gap_hasLaw_chiMeasure
  have hgap_int : Integrable (fun g ↦ (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 -
      (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 1) (gaussianMatrixMeasure 2) :=
    (integrable_map_measure (g := fun x : ℝ ↦ x) aestronglyMeasurable_id hlaw.aemeasurable).mp
      (by rw [hlaw.map_eq]; simpa only [pow_one] using integrable_pow_chiMeasure 3 1 1)
  have hdiag_int : Integrable (fun g : Fin 2 × Fin 2 → ℝ ↦ (g (0, 0) + g (1, 1)) /
      (2 * Real.sqrt 2)) (gaussianMatrixMeasure 2) :=
    ((gaussian_coord_integrable (0, 0)).add (gaussian_coord_integrable (1, 1))).div_const _
  rw [show (fun g ↦ (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0) =
      fun g ↦ (g (0, 0) + g (1, 1)) / (2 * Real.sqrt 2) +
        ((isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 -
          (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 1) / 2 from funext hsplit,
    integral_add hdiag_int (hgap_int.div_const 2),
    integral_two_diag_sum_zero, zero_add, integral_div, hlaw.integral_eq,
    integral_id_chiMeasure (by norm_num) zero_lt_one,
    show (3 + 1 : ℝ) / 2 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Real.sqrt_div zero_le_two]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- **Base case (`N = 2`, GOE positivity)**: expected largest eigenvalue of `GOE(2)` is `> 0`. -/
theorem goe_two_largest_eigenvalue_mean_pos :
    0 < ∫ g, (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 ∂gaussianMatrixMeasure 2 := by
  rw [goe_two_largest_eigenvalue_mean_eq]; positivity

/-- **Base case (`N = 2`, GUE positivity)**: expected largest eigenvalue of `GUE(2)` is `> 0`. -/
theorem gue_two_largest_eigenvalue_mean_pos :
    0 < ∫ g, (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 ∂gaussianMatrixMeasure 2 := by
  rw [gue_two_largest_eigenvalue_mean_eq]; positivity

/-! ### Heavy-tailed (`α ∈ (2, 4)`) hollow symmetric Pareto edge-failure counterexamples -/

private abbrev Upper (N : ℕ) := {ij : Fin N × Fin N // ij.1 < ij.2}

private abbrev UpperLe (N : ℕ) := {ij : Fin N × Fin N // ij.1 ≤ ij.2}

private lemma card_upperOffDiag_real (n : ℕ) :
    (Fintype.card (Upper (n + 2)) : ℝ) = ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) / 2 := by
  have h2 : 2 * Fintype.card (Upper (n + 2)) = (n + 2) * (n + 2 - 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right,
      Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.card_filter,
        show Finset.univ.filter (fun i : Fin (n + 2) ↦ i < j) = Finset.Iio j by ext i; simp,
        Fin.card_Iio],
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) (n + 2), mul_comm, Finset.sum_range_id_mul_two]
  have : (2 : ℝ) * (Fintype.card (Upper (n + 2)) : ℝ) =
      ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) := by
    zify [show 1 ≤ n + 2 by omega] at h2; exact_mod_cast h2
  linarith

private lemma iIndepFun_extend_zero_diag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {X : Upper N → Ω → ℂ} (hX : iIndepFun X P)
    {Y : UpperLe N → Ω → ℂ} (hYlt : ∀ p : UpperLe N, (h : p.val.1 < p.val.2) → Y p = X ⟨p.val, h⟩)
    (hYeq : ∀ p : UpperLe N, p.val.1 = p.val.2 → Y p = fun _ ↦ 0) : iIndepFun Y P := by
  classical
  let e : Upper N ↪ UpperLe N :=
      ⟨fun q ↦ ⟨q.val, q.property.le⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩
  have hYe (q : Upper N) : Y (e q) = X q := hYlt (e q) q.property
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  by_cases hzero : ∃ p ∈ S, p.val.1 = p.val.2 ∧ (0 : ℂ) ∉ sets p
  · rcases hzero with ⟨p0, hp0, heq, hnot0⟩
    have hempty : Y p0 ⁻¹' sets p0 = ∅ := by ext ω; simp [hYeq p0 heq, hnot0]
    have hlhs : (⋂ p ∈ S, Y p ⁻¹' sets p) = ∅ :=
      Set.eq_empty_of_subset_empty ((Set.biInter_subset_of_mem hp0).trans hempty.subset)
    rw [hlhs, measure_empty, Finset.prod_eq_zero hp0 (by rw [hempty, measure_empty])]
  · push Not at hzero; let T := S.preimage e e.injective.injOn
    have hEq_univ (p) (hp : p ∈ S) (hnot : p ∉ T.map e) : Y p ⁻¹' sets p = Set.univ := by
      have heq : p.val.1 = p.val.2 := le_antisymm p.property (not_lt.mp fun hlt ↦ hnot <|
        Finset.mem_map.mpr ⟨⟨p.val, hlt⟩, Finset.mem_preimage.mpr hp, rfl⟩)
      ext ω; simp [hYeq p heq, hzero p hp heq]
    have h1 : (⋂ p ∈ S, Y p ⁻¹' sets p) = ⋂ q ∈ T, X q ⁻¹' sets (e q) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h q hq ↦ by simpa [hYe q] using h (e q) (Finset.mem_preimage.mp hq),
        fun h p hp ↦ ?_⟩
      by_cases hlt : p.val.1 < p.val.2
      · simpa [hYlt p hlt, show e ⟨p.val, hlt⟩ = p from rfl] using
          h ⟨p.val, hlt⟩ (Finset.mem_preimage.mpr hp)
      · have := hEq_univ p hp fun hm ↦ by
          rcases Finset.mem_map.mp hm with ⟨q, _, rfl⟩; exact hlt q.property
        simp [← Set.mem_preimage, this]
    rw [h1, ← Finset.prod_subset (Finset.map_subset_iff_subset_preimage.mpr subset_rfl)
        (fun p hp hnot ↦ by rw [hEq_univ p hp hnot, measure_univ]), Finset.prod_map,
      Finset.prod_congr rfl fun q _ ↦ by rw [hYe q]]
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX) T fun q hq ↦
      hsets (e q) (Finset.mem_preimage.mp hq)

private lemma isGeneralizedWignerMatrix_of_hollow_pi {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {N : ℕ} (hN : 2 ≤ N)
    (f : E → ℂ) (hf_meas : Measurable f) (hf_mem : MemLp f 2 μ)
    (hf_mean : ∫ z, f z ∂μ = 0) (hf_var : ∫ z, ‖f z‖ ^ 2 ∂μ = ((N : ℝ) - 1)⁻¹)
    {H : (Upper N → E) → Matrix (Fin N) (Fin N) ℂ} (hherm : ∀ ω, (H ω).IsHermitian)
    (hH_lt : ∀ ω i j (h : i < j), H ω i j = f (ω ⟨(i, j), h⟩))
    (hH_gt : ∀ ω i j (h : j < i), H ω i j = star (f (ω ⟨(j, i), h⟩)))
    (hH_diag : ∀ ω i, H ω i i = 0) : IsGeneralizedWignerMatrix H (Measure.pi fun _ ↦ μ) 1 2 := by
  let P := Measure.pi fun _ : Upper N ↦ μ; have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hmean_p (p : Upper N) : ∫ ω, f (ω p) ∂P = 0 :=
    ((measurePreserving_eval (fun _ ↦ μ) p).hasLaw.integral_comp
      hf_meas.aestronglyMeasurable).trans hf_mean
  have hvar_p (p : Upper N) : ∫ ω, ‖f (ω p)‖ ^ 2 ∂P = ((N : ℝ) - 1)⁻¹ :=
    ((measurePreserving_eval (fun _ ↦ μ) p).hasLaw.integral_comp
      (f := fun z ↦ ‖f z‖ ^ 2) (by fun_prop)).trans hf_var
  have he (i j : Fin N) : Measurable (fun ω ↦ H ω i j) ∧ MemLp (fun ω ↦ H ω i j) 2 P ∧
      ∫ ω, H ω i j ∂P = 0 ∧ ∫ ω, ‖H ω i j‖ ^ 2 ∂P = if i = j then 0 else ((N : ℝ) - 1)⁻¹ := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp_rw [hH_lt _ _ _ h]; rw [ite_eq_right h.ne]
      exact ⟨hf_meas.comp (measurable_pi_apply _),
        hf_mem.comp_measurePreserving (measurePreserving_eval _ _), hmean_p _, hvar_p _⟩
    · simp_rw [hH_diag]; exact ⟨measurable_const, memLp_const 0, by simp, by simp⟩
    · simp_rw [hH_gt _ _ _ h, norm_star]; rw [ite_eq_right h.ne']
      exact ⟨(continuous_star.measurable.comp hf_meas).comp (measurable_pi_apply _),
        (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf_mem).comp_measurePreserving
          (measurePreserving_eval _ _),
        by simp_rw [Complex.star_def]; rw [integral_conj, hmean_p _, map_zero], hvar_p _⟩
  rw [isGeneralizedWignerMatrix_def]
  refine ⟨zero_lt_one, by norm_num, hherm, fun i j ↦ (he i j).1,
    iIndepFun_extend_zero_diag ((iIndepFun_pi (X := fun _ ↦ (id : E → E))
        fun _ ↦ aemeasurable_id).comp (fun _ ↦ f) (fun _ ↦ hf_meas))
      (fun p hlt ↦ funext fun ω ↦ hH_lt ω p.val.1 p.val.2 hlt)
      (fun p heq ↦ funext fun ω ↦ by rw [heq]; exact hH_diag ω _),
    fun i j ↦ (he i j).2.1, fun i j ↦ (he i j).2.2.1, fun i ↦ ?_, fun i j hij ↦ by
      rw [(he i j).2.2.2, ite_eq_right hij, one_div]; exact inv_anti₀ hN1 (by linarith),
    fun i j ↦ by
      rw [(he i j).2.2.2]; split_ifs
      · positivity
      · rw [← one_div, div_le_div_iff₀ hN1 (by linarith : (0 : ℝ) < N)]; linarith⟩
  rw [Finset.sum_congr rfl fun j _ ↦ (he i j).2.2.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj).symm,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
    mul_inv_cancel₀ hN1.ne']

private lemma measureReal_pi_ball_pareto {E : Type*} [MeasurableSpace E] {α u : ℝ} (hα : 2 < α)
    (hu : symmParetoScale α ≤ u) {μ : Measure E} [IsProbabilityMeasure μ] {proj : E → ℝ}
    (hproj : MeasurePreserving proj μ (symmParetoMeasure α)) (n : ℕ) :
    (Measure.pi fun _ : Upper (n + 2) ↦ μ).real {ω | ∀ p, |proj (ω p)| ≤ u} =
      (1 - (symmParetoScale α / u) ^ α) ^ Fintype.card (Upper (n + 2)) := by
  have _ := isProbabilityMeasure_symmParetoMeasure hα
  rw [show ({ω : Upper (n + 2) → E | ∀ p, |proj (ω p)| ≤ u}) =
      Set.pi Set.univ fun _ ↦ proj ⁻¹' {y : ℝ | |y| ≤ u} by ext ω; simp,
    Measure.real_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow,
    hproj.measure_preimage (measurableSet_le continuous_abs.measurable
      measurable_const).nullMeasurableSet, ← Measure.real_def, symmParetoMeasure_real_abs_le hα hu]

private lemma tendsto_one_sub_pow_exp {m : ℕ → ℕ} {p : ℕ → ℝ} {L : ℝ}
    (hp0 : ∀ᶠ n in atTop, 0 ≤ p n) (hp_zero : Tendsto p atTop (nhds 0))
    (hmp : Tendsto (fun n ↦ (m n : ℝ) * p n) atTop (nhds L)) :
    Tendsto (fun n ↦ (1 - p n) ^ m n) atTop (nhds (Real.exp (-L))) := by
  have h1p : Tendsto (fun n ↦ 1 - p n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hp_zero
  have hpos : ∀ᶠ n in atTop, 0 < 1 - p n := h1p.eventually (Ioi_mem_nhds zero_lt_one)
  have hlog : Tendsto (fun n ↦ (m n : ℝ) * Real.log (1 - p n)) atTop (nhds (-L)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hmp.neg.div h1p one_ne_zero) hmp.neg
      ((hp0.and hpos).mono fun n ⟨_, h1⟩ ↦ by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1); rw [Real.log_inv] at hinv
        have : (1 - p n)⁻¹ - 1 = p n / (1 - p n) := by field_simp [h1.ne']; ring
        simpa [mul_div_assoc, neg_div] using mul_le_mul_of_nonneg_left
          (show -(p n / (1 - p n)) ≤ Real.log (1 - p n) by linarith) (Nat.cast_nonneg (m n)))
      (hpos.mono fun n h1 ↦ by
        simpa [mul_neg] using mul_le_mul_of_nonneg_left
          (show Real.log (1 - p n) ≤ -p n by linarith [Real.log_le_sub_one_of_pos h1])
          (Nat.cast_nonneg (m n)))
  exact (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr' (hpos.mono fun n h1 ↦ by
    simp [Real.exp_natCast_mul, Real.exp_log h1])

private lemma tendsto_nat_add_two_cast : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)

private lemma tendsto_hollow_pareto_edge_zero {E : Type*} [MeasurableSpace E]
    {α c₀ : ℝ} (hα : α ∈ Set.Ioo (2 : ℝ) 4) (hc₀ : 0 < c₀)
    {μ : Measure E} [IsProbabilityMeasure μ] {proj : E → ℝ}
    (hproj : MeasurePreserving proj μ (symmParetoMeasure α))
    {H : ∀ N, (Upper N → E) → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ N ω, (H N ω).IsHermitian) (hdiag : ∀ N ω i, H N ω i i = 0)
    (hle : ∀ n ω (p : Upper (n + 2)),
      |proj (ω p)| / (c₀ * Real.sqrt (((n + 2 : ℕ) : ℝ) - 1)) ≤ ‖H (n + 2) ω p.val.1 p.val.2‖) :
    (∀ M : ℝ, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Upper (n + 2) ↦ μ).real
      {ω | (hH (n + 2) ω).eigenvalues₀ ⟨0, by simp⟩ ≤ M}) atTop (nhds 0)) ∧
    (∀ s : ℝ, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Upper (n + 2) ↦ μ).real
      {ω | ((n + 2 : ℝ) ^ ((2 : ℝ) / 3)) * ((hH (n + 2) ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (nhds 0)) := by
  have hα2 : 2 < α := hα.1; have hα4 : α < 4 := hα.2; have hα0 : 0 < α := by linarith
  have ht := symmParetoScale_pos hα2; let N (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)
  have hM_lim (M : ℝ) (hM : 0 < M) :
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Upper (n + 2) ↦ μ).real
        {ω | (hH (n + 2) ω).eigenvalues₀ ⟨0, by simp⟩ ≤ M}) atTop (nhds 0) := by
    let c : ℝ := M * c₀; have hc : 0 < c := mul_pos hM hc₀
    let u (n : ℕ) : ℝ := c * Real.sqrt (N n - 1)
    have hu_ge : ∀ᶠ n in atTop, symmParetoScale α ≤ u n :=
      (Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_nat_add_two_cast.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))) |>.congr
          fun n ↦ by dsimp [N]; rw [← Real.sqrt_eq_rpow, sub_eq_add_neg])).eventually_ge_atTop _
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop
        (by positivity : 0 < (symmParetoScale α / c) ^ α / 4)
        ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 2 - α / 2)).comp tendsto_nat_add_two_cast))))
    filter_upwards [hu_ge] with n hn
    have hN2 : (2 : ℝ) ≤ N n := by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hNpos : 0 < N n := zero_lt_two.trans_le hN2; have hN1pos : 0 < N n - 1 := by linarith
    have hsub : {ω | (hH (n + 2) ω).eigenvalues₀ ⟨0, by simp⟩ ≤ M} ⊆
        {ω | ∀ p, |proj (ω p)| ≤ u n} := fun ω hω p ↦ by
      have := (div_le_iff₀ (mul_pos hc₀ (Real.sqrt_pos.mpr hN1pos))).mp (((hle n ω p).trans
        ((hH (n + 2) ω).norm_apply_le_eigenvalues₀_zero_of_diag_zero (hdiag (n +
            2) ω) p.val.1 p.val.2)
        ).trans hω)
      dsimp only [u, c, N] at *; linarith
    refine (measureReal_mono hsub).trans ((measureReal_pi_ball_pareto hα2 hn hproj n).trans_le ?_)
    set q : ℝ := (symmParetoScale α / u n) ^ α; set m : ℕ := Fintype.card (Upper (n + 2))
    have hq1 : q ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one (ht.trans_le hn)).mpr hn)
      hα0.le
    refine (by rw [show -((m : ℝ) * q) = (m : ℝ) * (-q) by ring, Real.exp_natCast_mul]
               exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) _ :
        (1 - q) ^ m ≤ Real.exp (-((m : ℝ) * q))).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hm_ge : N n ^ 2 / 4 ≤ (m : ℝ) := by rw [card_upperOffDiag_real]; dsimp [N]; nlinarith
    have hq_ge : (symmParetoScale α / c) ^ α / (N n) ^ (α / 2) ≤ q := by
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left ht.le (mul_pos hc (Real.sqrt_pos.mpr hN1pos))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : N n - 1 ≤ N n)) hc.le))
        hα0.le)
      rw [div_mul_eq_div_div (symmParetoScale α) c, Real.div_rpow (by positivity)
        (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le,
        show ((1 : ℝ) / 2) * α = α / 2 by ring]
    refine le_trans ?_ (mul_le_mul hm_ge hq_ge (by positivity) (by positivity))
    dsimp only [Function.comp_apply, N] at *
    rw [Real.rpow_sub hNpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring_nf; rfl
  refine ⟨fun M ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono fun ω hω ↦ hω.trans (le_max_left M 1))
      (hM_lim (max M 1) (lt_of_lt_of_le zero_lt_one (le_max_right M 1))),
    fun s ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono fun ω hω ↦ ?_) (hM_lim (2 + max s 0 + 1) (by positivity))⟩
  have hN1 : (1 : ℝ) ≤ (n + 2 : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  have h1 := (le_div_iff₀' (zero_lt_one.trans_le hN1)).mpr hω
  have h2 := (div_le_iff₀ (zero_lt_one.trans_le hN1)).mpr
    ((le_max_left s 0).trans (le_mul_of_one_le_right (le_max_right s 0) hN1))
  change (hH (n + 2) ω).eigenvalues₀ ⟨0, by simp⟩ ≤ 2 + max s 0 + 1; linarith

/-- Hollow real symmetric matrix with `0` diagonal and off-diagonal entries `x(i, j) / √(N - 1)`. -/
def hollowSymmMatrix (N : ℕ) (x : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if hij : i < j then ((x ⟨(i, j), hij⟩ / Real.sqrt ((N : ℝ) - 1) : ℝ) : ℂ)
    else if hji : j < i then ((x ⟨(j, i), hji⟩ / Real.sqrt ((N : ℝ) - 1) : ℝ) : ℂ) else 0

/-- Definitional expansion of `ProbabilityTheory.hollowSymmMatrix`. -/
theorem hollowSymmMatrix_def (N : ℕ) (x : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    hollowSymmMatrix N x = Matrix.of fun i j ↦
      if hij : i < j then ((x ⟨(i, j), hij⟩ / Real.sqrt ((N : ℝ) - 1) : ℝ) : ℂ)
      else if hji : j < i then ((x ⟨(j, i), hji⟩ / Real.sqrt ((N : ℝ) - 1) : ℝ) : ℂ)
      else 0 := (rfl)

/-- Product measure of i.i.d. `symmParetoMeasure α` off-diagonal entries for `hollowSymmMatrix`. -/
def hollowSymmMeasure (α : ℝ) (N : ℕ) : Measure ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
  Measure.pi fun _ ↦ symmParetoMeasure α

/-- Definitional expansion of `ProbabilityTheory.hollowSymmMeasure`. -/
theorem hollowSymmMeasure_def (α : ℝ) (N : ℕ) :
    hollowSymmMeasure α N = Measure.pi fun _ ↦ symmParetoMeasure α := (rfl)

/-- Every realization of `hollowSymmMatrix` is Hermitian. -/
theorem isHermitian_hollowSymmMatrix (N : ℕ) (x : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :
    (hollowSymmMatrix N x).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, hollowSymmMatrix_def, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h <;> first | simp [h, not_lt.mpr h.le] | simp

/-- Every diagonal entry of `hollowSymmMatrix` is `0`. -/
@[simp, grind =]
theorem hollowSymmMatrix_diag (N : ℕ) (x : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) (i : Fin N) :
    hollowSymmMatrix N x i i = 0 := by simp [hollowSymmMatrix_def]

/-- `hollowSymmMatrix N` belongs to the real symmetric (`β = 1`) symmetry class. -/
theorem isRealSymmetricEnsemble_hollowSymmMatrix (N : ℕ) :
    IsRealSymmetricEnsemble (hollowSymmMatrix N) := by
  rw [isRealSymmetricEnsemble_def]; intro x i j
  simp only [hollowSymmMatrix_def, Matrix.of_apply]; split_ifs <;> simp

/-- For `N ≥ 2` and `2 < α`, `hollowSymmMatrix N` under `hollowSymmMeasure α N` is a generalized
Wigner matrix with variance bounds `(1, 2)`. -/
theorem isGeneralizedWignerMatrix_hollowSymmMatrix {α : ℝ} (hα : 2 < α) {N : ℕ} (hN : 2 ≤ N) :
    IsGeneralizedWignerMatrix (hollowSymmMatrix N) (hollowSymmMeasure α N) 1 2 := by
  have _ := isProbabilityMeasure_symmParetoMeasure hα
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  refine isGeneralizedWignerMatrix_of_hollow_pi hN
    (fun y : ℝ ↦ ((y / Real.sqrt ((N : ℝ) - 1) : ℝ) : ℂ)) (by fun_prop)
    (by convert Complex.ofRealCLM.comp_memLp' ((memLp_two_symmParetoMeasure hα).const_mul
          (Real.sqrt ((N : ℝ) - 1))⁻¹) using 1; ext y; simp [div_eq_inv_mul])
    (by rw [integral_complex_ofReal, integral_div, integral_id_symmParetoMeasure]; simp)
    (by simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hN1.le]
        rw [integral_div, integral_sq_symmParetoMeasure hα, one_div])
    (isHermitian_hollowSymmMatrix N) (fun x i j hij ↦ by simp [hollowSymmMatrix_def, hij])
    (fun x i j hji ↦ by simp [hollowSymmMatrix_def, not_lt.mpr hji.le, hji])
    (hollowSymmMatrix_diag N)

/-- Extreme-value scaling `a_N = t_α 2^{-1/α} N^{2/α - 1/2}` for the maximal off-diagonal entry
of an `N × N` real symmetric hollow Pareto(`α`) matrix. -/
def paretoEdgeScale (α : ℝ) (N : ℕ) : ℝ :=
  symmParetoScale α * (2 : ℝ) ^ (-(1 / α)) * (N : ℝ) ^ (2 / α - 1 / 2)

/-- Definitional expansion of `ProbabilityTheory.paretoEdgeScale`. -/
theorem paretoEdgeScale_def (α : ℝ) (N : ℕ) : paretoEdgeScale α N =
    symmParetoScale α * (2 : ℝ) ^ (-(1 / α)) * (N : ℝ) ^ (2 / α - 1 / 2) := (rfl)

/-- For `2 < α` and `0 < N`, `paretoEdgeScale α N` is strictly positive. -/
theorem paretoEdgeScale_pos {α : ℝ} (hα : 2 < α) {N : ℕ} (hN : 0 < N) :
    0 < paretoEdgeScale α N :=
  mul_pos (mul_pos (symmParetoScale_pos hα) (Real.rpow_pos_of_pos zero_lt_two _))
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)

/-- **Sharpness counterexample (`β = 1`, `α ∈ (2, 4)`)**: hollow real symmetric Pareto(`α`) Wigner
matrices satisfy `IsGeneralizedWignerMatrix ... 1 2` and `IsRealSymmetricEnsemble` while failing
the fourth-moment condition, their largest eigenvalue diverges above every `M : ℝ`, Tracy--Widom
rescaling collapses to `0`, and the rescaled maximal entry obeys the exact Fréchet(`α`)
extreme-value law `exp(-r^{-α})`. -/
theorem heavy_tailed_pareto_real_edge_failure {α : ℝ} (hα : α ∈ Set.Ioo (2 : ℝ) 4) :
    (∀ N : ℕ, 2 ≤ N →
      IsGeneralizedWignerMatrix (hollowSymmMatrix N) (hollowSymmMeasure α N) 1 2 ∧
      IsRealSymmetricEnsemble (hollowSymmMatrix N)) ∧
    ¬ Integrable (fun y : ℝ ↦ |y| ^ 4) (symmParetoMeasure α) ∧
    (∀ M : ℝ, Filter.Tendsto (fun n : ℕ ↦ (hollowSymmMeasure α (n + 2)).real
      {x | (isHermitian_hollowSymmMatrix (n + 2) x).eigenvalues₀ ⟨0, by simp⟩ ≤ M})
      Filter.atTop (nhds 0)) ∧
    (∀ s : ℝ, Filter.Tendsto (fun n : ℕ ↦ (hollowSymmMeasure α (n + 2)).real
      {x | ((n + 2 : ℝ) ^ ((2 : ℝ) / 3)) *
        ((isHermitian_hollowSymmMatrix (n + 2) x).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      Filter.atTop (nhds 0)) ∧
    (∀ r : ℝ, 0 < r → Filter.Tendsto (fun n : ℕ ↦ (hollowSymmMeasure α (n + 2)).real
      {x | (Finset.univ.sup' ⟨⟨(0, 1), by simp⟩, Finset.mem_univ _⟩
        fun p : {ij : Fin (n + 2) × Fin (n + 2) // ij.1 < ij.2} ↦
          ‖hollowSymmMatrix (n + 2) x p.val.1 p.val.2‖) / paretoEdgeScale α (n + 2) ≤ r})
      Filter.atTop (nhds (Real.exp (-(r ^ (-α)))))) := by
  have hα2 : 2 < α := hα.1; have hα4 : α < 4 := hα.2; have hα0 : 0 < α := by linarith
  have ht := symmParetoScale_pos hα2; have _ := isProbabilityMeasure_symmParetoMeasure hα2
  let N (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)
  have hnorm (n : ℕ) (x) (p : Upper (n + 2)) :
      ‖hollowSymmMatrix (n + 2) x p.val.1 p.val.2‖ = |x p| / Real.sqrt (N n - 1) := by
    simp only [hollowSymmMatrix_def, Matrix.of_apply, dite_eq_left p.property, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), N]
  have hedge := tendsto_hollow_pareto_edge_zero hα zero_lt_one (MeasurePreserving.id _)
    isHermitian_hollowSymmMatrix hollowSymmMatrix_diag
    (fun n x p ↦ by rw [hnorm n x p, one_mul]; exact le_rfl)
  refine ⟨fun N hN ↦ ⟨isGeneralizedWignerMatrix_hollowSymmMatrix hα2 hN,
      isRealSymmetricEnsemble_hollowSymmMatrix N⟩,
    not_integrable_pow_four_symmParetoMeasure hα.1 hα.2.le, hedge.1, hedge.2, fun r hr ↦ ?_⟩
  let u (n : ℕ) : ℝ := Real.sqrt (N n - 1) * paretoEdgeScale α (n + 2) * r
  let q (n : ℕ) : ℝ := (symmParetoScale α / u n) ^ α
  have hu_top : Tendsto u atTop atTop := tendsto_atTop_mono (fun n ↦ by
    dsimp only [Function.comp_apply, u]; rw [paretoEdgeScale_def]
    have h1 : (1 : ℝ) ≤ Real.sqrt (N n - 1) :=
      Real.one_le_sqrt.mpr (by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    nlinarith [(by dsimp [N]; positivity :
      0 ≤ symmParetoScale α * (2 : ℝ) ^ (-(1 / α)) * N n ^ (2 / α - 1 / 2) * r)])
    (Tendsto.const_mul_atTop
      (mul_pos (mul_pos ht (Real.rpow_pos_of_pos zero_lt_two (-(1 / α)))) hr)
      ((tendsto_rpow_atTop (show (0 : ℝ) < 2 / α - 1 / 2 by
        rw [sub_pos, div_lt_div_iff₀ zero_lt_two hα0]; linarith)).comp tendsto_nat_add_two_cast))
  have hu_ge : ∀ᶠ n in atTop, symmParetoScale α ≤ u n := hu_top.eventually_ge_atTop _
  have hq_zero : Tendsto q atTop (nhds 0) := by
    simpa [q, Function.comp_def, Real.zero_rpow hα0.ne'] using
      (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto.comp
        (tendsto_const_nhds.div_atTop hu_top)
  have hmq : Tendsto (fun n : ℕ ↦ (Fintype.card (Upper (n + 2)) : ℝ) * q n)
      atTop (nhds (r ^ (-α))) := by
    have hrat : Tendsto (fun n : ℕ ↦ (N n - 1) / N n) atTop (nhds 1) :=
      (show Tendsto (fun n : ℕ ↦ 1 - (N n)⁻¹) atTop (nhds 1) by
        simpa [N] using tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp tendsto_nat_add_two_cast)).congr'
        (Eventually.of_forall fun n ↦ by field_simp [(by dsimp [N]; positivity : N n ≠ 0)])
    refine (show Tendsto (fun n : ℕ ↦ ((N n - 1) / N n) ^ (1 - α / 2) * r ^ (-α))
        atTop (nhds (r ^ (-α))) by
      simpa [Real.one_rpow] using ((Real.continuousAt_rpow_const 1 _
        (Or.inl one_ne_zero)).tendsto.comp hrat).mul
          (tendsto_const_nhds (x := r ^ (-α)))).congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [q, u, N]
    have hNpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hN1pos : (0 : ℝ) < (n + 2 : ℕ) - 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.div_rpow ht.le (mul_pos (mul_pos (Real.sqrt_pos.mpr hN1pos)
        (paretoEdgeScale_pos hα2 (Nat.succ_pos _))) hr).le, paretoEdgeScale_def,
      Real.mul_rpow (by positivity) hr.le, Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow ht.le (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hN1pos.le, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul hNpos.le, show ((1 : ℝ) / 2) * α = α / 2 by ring,
      show -(1 / α) * α = -1 by field_simp [hα0.ne'], Real.rpow_neg_one,
      show (2 / α - 1 / 2) * α = 1 + (1 - α / 2) by field_simp [hα0.ne']; ring,
      Real.rpow_add hNpos, Real.rpow_one, card_upperOffDiag_real, Real.rpow_neg hr.le,
      Real.div_rpow hN1pos.le hNpos.le, Real.rpow_sub hN1pos, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos ht _).ne', (Real.rpow_pos_of_pos hr _).ne', hNpos.ne',
      (Real.rpow_pos_of_pos hNpos _).ne', (Real.rpow_pos_of_pos hN1pos _).ne']
  refine (tendsto_one_sub_pow_exp
    (hu_ge.mono fun n hn ↦ Real.rpow_nonneg (div_nonneg ht.le (ht.le.trans hn)) _)
    hq_zero hmq).congr' (hu_ge.mono fun n hn ↦ ?_)
  rw [← measureReal_pi_ball_pareto hα2 hn (MeasurePreserving.id _) n]; congr 1; ext x
  have hsq : 0 < Real.sqrt (N n - 1) :=
    Real.sqrt_pos.mpr (by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  simp only [Set.mem_ofPred_eq, id_eq]; rw [div_le_iff₀ (paretoEdgeScale_pos hα2 (Nat.succ_pos _))]
  refine ⟨fun h ↦ Finset.sup'_le _ _ fun p _ ↦ by
      rw [hnorm n x p, div_le_iff₀ hsq]; have := h p; dsimp only [u] at this; linarith,
    fun h p ↦ by
      have hp := (Finset.le_sup' (f := fun p : Upper (n + 2) ↦
        ‖hollowSymmMatrix (n + 2) x p.val.1 p.val.2‖) (Finset.mem_univ p)).trans h
      rw [hnorm n x p, div_le_iff₀ hsq] at hp; dsimp only [u]; linarith⟩

/-- Hollow complex Hermitian matrix with `0` diagonal and upper-triangular entries
`(x(i, j) + I * y(i, j)) / √(2 (N - 1))`. -/
def hollowHermMatrix (N : ℕ) (ω : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ × ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if hij : i < j then (((ω ⟨(i, j), hij⟩).1 : ℂ) + Complex.I * ((ω ⟨(i, j), hij⟩).2 : ℂ)) /
      (Real.sqrt (2 * ((N : ℝ) - 1)) : ℝ)
    else if hji : j < i then (((ω ⟨(j, i), hji⟩).1 : ℂ) - Complex.I * ((ω ⟨(j, i), hji⟩).2 : ℂ)) /
      (Real.sqrt (2 * ((N : ℝ) - 1)) : ℝ) else 0

/-- Definitional expansion of `ProbabilityTheory.hollowHermMatrix`. -/
theorem hollowHermMatrix_def (N : ℕ) (ω : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ × ℝ) :
    hollowHermMatrix N ω = Matrix.of fun i j ↦
      if hij : i < j then (((ω ⟨(i, j), hij⟩).1 : ℂ) + Complex.I * ((ω ⟨(i, j), hij⟩).2 : ℂ)) /
        (Real.sqrt (2 * ((N : ℝ) - 1)) : ℝ)
      else if hji : j < i then (((ω ⟨(j, i), hji⟩).1 : ℂ) - Complex.I * ((ω ⟨(j, i), hji⟩).2 : ℂ))
        / (Real.sqrt (2 * ((N : ℝ) - 1)) : ℝ) else 0 := (rfl)

/-- Product measure of i.i.d. `(symmParetoMeasure α).prod (symmParetoMeasure α)` off-diagonal
entries for `hollowHermMatrix`. -/
def hollowHermMeasure (α : ℝ) (N : ℕ) : Measure ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ × ℝ) :=
  Measure.pi fun _ ↦ (symmParetoMeasure α).prod (symmParetoMeasure α)

/-- Definitional expansion of `ProbabilityTheory.hollowHermMeasure`. -/
theorem hollowHermMeasure_def (α : ℝ) (N : ℕ) : hollowHermMeasure α N =
    Measure.pi fun _ ↦ (symmParetoMeasure α).prod (symmParetoMeasure α) := (rfl)

/-- Every realization of `hollowHermMatrix` is Hermitian. -/
theorem isHermitian_hollowHermMatrix (N : ℕ) (ω : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ × ℝ) :
    (hollowHermMatrix N ω).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, hollowHermMatrix_def, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h <;>
    first | simp [h, not_lt.mpr h.le, sub_eq_add_neg] | simp

/-- Every diagonal entry of `hollowHermMatrix` is `0`. -/
@[simp, grind =]
theorem hollowHermMatrix_diag (N : ℕ) (ω : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ × ℝ)
    (i : Fin N) : hollowHermMatrix N ω i i = 0 := by simp [hollowHermMatrix_def]

/-- `hollowHermMatrix N` belongs to the complex Hermitian (`β = 2`) symmetry class. -/
theorem isComplexHermitianEnsemble_hollowHermMatrix {α : ℝ} (hα : 2 < α) (N : ℕ) :
    IsComplexHermitianEnsemble (hollowHermMatrix N) (hollowHermMeasure α N) := by
  have _ := isProbabilityMeasure_symmParetoMeasure hα
  rw [isComplexHermitianEnsemble_def, hollowHermMeasure_def]; intro i j hij
  set s := Real.sqrt (2 * ((N : ℝ) - 1)); let idx : Upper N := ⟨(i, j), hij⟩
  let μ := (symmParetoMeasure α).prod (symmParetoMeasure α)
  simp_rw [show ∀ ω, (hollowHermMatrix N ω i j).re = (ω idx).1 / s from fun ω ↦ by
      rw [hollowHermMatrix_def, Matrix.of_apply, dite_eq_left hij, Complex.div_ofReal_re]
      simp [idx, s],
    show ∀ ω, (hollowHermMatrix N ω i j).im = (ω idx).2 / s from fun ω ↦ by
      rw [hollowHermMatrix_def, Matrix.of_apply, dite_eq_left hij, Complex.div_ofReal_im]
      simp [idx, s]]
  have heval := measurePreserving_eval (fun _ : Upper N ↦ μ) idx
  have hfst := (measurePreserving_fst.comp heval).hasLaw
  have hsnd := (measurePreserving_snd.comp heval).hasLaw
  exact ⟨(show IndepFun (Prod.fst ∘ Function.eval idx) (Prod.snd ∘ Function.eval idx)
      (Measure.pi fun _ : Upper N ↦ μ) by
        rw [indepFun_iff_map_prod_eq_prod_map_map hfst.aemeasurable hsnd.aemeasurable,
          hfst.map_eq, hsnd.map_eq]; exact heval.map_eq
    ).comp (measurable_id.div_const s) (measurable_id.div_const s),
    (hfst.integral_comp (f := fun y : ℝ ↦ (y / s) ^ 2) (by fun_prop)).trans
      (hsnd.integral_comp (f := fun y : ℝ ↦ (y / s) ^ 2) (by fun_prop)).symm⟩

/-- For `N ≥ 2` and `2 < α`, `hollowHermMatrix N` under `hollowHermMeasure α N` is a generalized
Wigner matrix with variance bounds `(1, 2)`. -/
theorem isGeneralizedWignerMatrix_hollowHermMatrix {α : ℝ} (hα : 2 < α) {N : ℕ} (hN : 2 ≤ N) :
    IsGeneralizedWignerMatrix (hollowHermMatrix N) (hollowHermMeasure α N) 1 2 := by
  have _ := isProbabilityMeasure_symmParetoMeasure hα; have hL2 := memLp_two_symmParetoMeasure hα
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  let μ := (symmParetoMeasure α).prod (symmParetoMeasure α); let s := Real.sqrt (2 * ((N : ℝ) - 1))
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (symmParetoMeasure α) μ := measurePreserving_fst.hasLaw
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (symmParetoMeasure α) μ := measurePreserving_snd.hasLaw
  have hm1 : MemLp (fun z : ℝ × ℝ ↦ (z.1 : ℂ)) 2 μ := Complex.ofRealCLM.comp_memLp' (hfst.memLp hL2)
  have hm2 : MemLp (fun z : ℝ × ℝ ↦ Complex.I * (z.2 : ℂ)) 2 μ :=
    (Complex.ofRealCLM.comp_memLp' (hsnd.memLp hL2)).const_mul _
  refine isGeneralizedWignerMatrix_of_hollow_pi hN
    (fun z : ℝ × ℝ ↦ ((z.1 : ℂ) + Complex.I * (z.2 : ℂ)) / (s : ℝ)) (by fun_prop)
    (by convert (hm1.add hm2).const_mul ((s : ℝ) : ℂ)⁻¹ using 1; ext z; simp [div_eq_inv_mul])
    (by rw [integral_div, integral_add (hm1.integrable one_le_two) (hm2.integrable one_le_two),
          integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, hfst.integral_eq,
          hsnd.integral_eq, integral_id_symmParetoMeasure]; simp)
    (by simp_rw [show ∀ z : ℝ × ℝ, ‖((z.1 : ℂ) + Complex.I * (z.2 : ℂ)) / (s : ℝ)‖ ^ 2 =
            (z.1 ^ 2 + z.2 ^ 2) / (2 * ((N : ℝ) - 1)) from fun z ↦ by
            rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
              Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
            simp; ring]
        rw [integral_div, integral_add (hfst.memLp hL2).integrable_sq
            (hsnd.memLp hL2).integrable_sq,
          show ∫ z, z.1 ^ 2 ∂μ = 1 from (hfst.integral_comp (f := fun y : ℝ ↦ y ^ 2)
            (by fun_prop)).trans (integral_sq_symmParetoMeasure hα),
          show ∫ z, z.2 ^ 2 ∂μ = 1 from (hsnd.integral_comp (f := fun y : ℝ ↦ y ^ 2)
            (by fun_prop)).trans (integral_sq_symmParetoMeasure hα)]
        field_simp [hN1.ne']; norm_num)
    (isHermitian_hollowHermMatrix N) (fun ω i j hij ↦ by simp [hollowHermMatrix_def, hij, s])
    (fun ω i j hji ↦ by simp [hollowHermMatrix_def, not_lt.mpr hji.le, hji, sub_eq_add_neg, s])
    (hollowHermMatrix_diag N)

/-- Extreme-value scaling `a_N^{(2)} = t_α 2^{-1/2} N^{2/α - 1/2}` for the maximal off-diagonal
entry of an `N × N` complex Hermitian hollow Pareto(`α`) matrix. -/
def paretoEdgeScaleComplex (α : ℝ) (N : ℕ) : ℝ :=
  symmParetoScale α * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (2 / α - 1 / 2)

/-- Definitional expansion of `ProbabilityTheory.paretoEdgeScaleComplex`. -/
theorem paretoEdgeScaleComplex_def (α : ℝ) (N : ℕ) : paretoEdgeScaleComplex α N =
    symmParetoScale α * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (2 / α - 1 / 2) := (rfl)

/-- For `2 < α` and `0 < N`, `paretoEdgeScaleComplex α N` is strictly positive. -/
theorem paretoEdgeScaleComplex_pos {α : ℝ} (hα : 2 < α) {N : ℕ} (hN : 0 < N) :
    0 < paretoEdgeScaleComplex α N :=
  mul_pos (mul_pos (symmParetoScale_pos hα) (Real.rpow_pos_of_pos zero_lt_two _))
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)

private lemma symmParetoMeasure_real_abs_gt {α : ℝ} (hα : 2 < α) {x : ℝ}
    (hx : symmParetoScale α ≤ x) :
    (symmParetoMeasure α).real {y : ℝ | x < |y|} = (symmParetoScale α / x) ^ α := by
  have _ := isProbabilityMeasure_symmParetoMeasure hα
  have h := symmParetoMeasure_real_abs_le hα hx
  rw [show {y : ℝ | |y| ≤ x} = {y : ℝ | x < |y|}ᶜ by ext y; simp,
    probReal_compl_eq_one_sub (measurableSet_lt measurable_const continuous_abs.measurable)] at h
  linarith

private lemma symmParetoMeasure_prod_norm_tail_bounds {α δ v : ℝ} (hα : 2 < α)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (htv : symmParetoScale α ≤ Real.sqrt δ * v) :
    let μ := (symmParetoMeasure α).prod (symmParetoMeasure α)
    let p := μ.real {z : ℝ × ℝ | v < Real.sqrt (z.1 ^ 2 + z.2 ^ 2)}
    let q := (symmParetoScale α / v) ^ α
    2 * q - q ^ 2 ≤ p ∧ p ≤ 2 * (1 - δ) ^ (-(α / 2)) * q + (δ ^ (-(α / 2))) ^ 2 * q ^ 2 := by
  have hα0 : 0 < α := by linarith
  have ht := symmParetoScale_pos hα
  have _ := isProbabilityMeasure_symmParetoMeasure hα
  have hδ0 : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ.1
  have h1δ0 : 0 < 1 - δ := by linarith [hδ.2]
  have hv0 : 0 < v := by nlinarith
  have hv : symmParetoScale α ≤ v :=
    htv.trans (mul_le_of_le_one_left hv0.le (Real.sqrt_le_one.mpr (by linarith [hδ.2])))
  have hv1δ : symmParetoScale α ≤ Real.sqrt (1 - δ) * v :=
    htv.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hδ.2])) hv0.le)
  set ν := symmParetoMeasure α; set μ := ν.prod ν; set q := (symmParetoScale α / v) ^ α
  have hprod (A B : Set ℝ) : μ.real (A ×ˢ B) = ν.real A * ν.real B := by
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  have hscale (c : ℝ) (hc : 0 < c) (hcv : symmParetoScale α ≤ Real.sqrt c * v) :
      ν.real {y : ℝ | Real.sqrt c * v < |y|} = c ^ (-(α / 2)) * q := by
    rw [symmParetoMeasure_real_abs_gt hα hcv, mul_comm (Real.sqrt c) v, ← div_div,
      Real.div_rpow (by positivity) (Real.sqrt_nonneg c), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hc.le, show ((1 : ℝ) / 2) * α = α / 2 by ring,
      Real.rpow_neg hc.le, div_eq_inv_mul]
  set S : Set ℝ := {y : ℝ | v < |y|}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hS : ν.real S = q := symmParetoMeasure_real_abs_gt hα hv
  have hSc : ν.real Sᶜ = 1 - q := by rw [probReal_compl_eq_one_sub hSm, hS]
  have hsub_lo : S ×ˢ Set.univ ∪ Sᶜ ×ˢ S ⊆ {z : ℝ × ℝ | v < Real.sqrt (z.1 ^ 2 + z.2 ^ 2)} := by
    rintro z (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact (show v < |z.1| from h1).trans_le
        (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
    · exact (show v < |z.2| from h2).trans_le
        (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
  have hlo : 2 * q - q ^ 2 ≤ μ.real {z : ℝ × ℝ | v < Real.sqrt (z.1 ^ 2 + z.2 ^ 2)} := by
    calc 2 * q - q ^ 2 = q * 1 + (1 - q) * q := by ring
      _ = μ.real (S ×ˢ Set.univ) + μ.real (Sᶜ ×ˢ S) := by
          rw [hprod, hprod, hS, hSc, probReal_univ]
      _ = μ.real (S ×ˢ Set.univ ∪ Sᶜ ×ˢ S) :=
          (measureReal_union (μ := μ) (s₁ := S ×ˢ Set.univ) (s₂ := Sᶜ ×ˢ S)
            (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1) (hSm.compl.prod hSm)).symm
      _ ≤ μ.real {z : ℝ × ℝ | v < Real.sqrt (z.1 ^ 2 + z.2 ^ 2)} := measureReal_mono hsub_lo
  set A : Set ℝ := {y : ℝ | Real.sqrt (1 - δ) * v < |y|}
  set B : Set ℝ := {y : ℝ | Real.sqrt δ * v < |y|}
  have hsub_hi :
      {z : ℝ × ℝ | v < Real.sqrt (z.1 ^ 2 + z.2 ^ 2)} ⊆
        (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ A) ∪ (B ×ˢ B) := by
    intro z hz; by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, Set.mem_ofPred_eq,
      not_or, not_and, not_lt, A, B] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    have hsq : v ^ 2 < z.1 ^ 2 + z.2 ^ 2 := (Real.lt_sqrt hv0.le).mp hz
    have hsq_le (x c : ℝ) (hc : 0 ≤ c) (hx : |x| ≤ Real.sqrt c * v) : x ^ 2 ≤ c * v ^ 2 := by
      rw [← sq_abs]
      calc |x| ^ 2 ≤ (Real.sqrt c * v) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
        _ = c * v ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]
    by_cases hb1 : Real.sqrt δ * v < |z.1|
    · have h1' := hsq_le z.1 (1 - δ) h1δ0.le h1
      have h2' := hsq_le z.2 δ hδ.1.le (h3 hb1)
      linarith
    · have h1' := hsq_le z.1 δ hδ.1.le (not_lt.mp hb1)
      have h2' := hsq_le z.2 (1 - δ) h1δ0.le h2
      linarith
  refine ⟨hlo, ?_⟩
  calc μ.real {z : ℝ × ℝ | v < Real.sqrt (z.1 ^ 2 + z.2 ^ 2)}
      ≤ μ.real ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ A) ∪ (B ×ˢ B)) := measureReal_mono hsub_hi
    _ ≤ μ.real ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ A)) + μ.real (B ×ˢ B) := measureReal_union_le _ _
    _ ≤ (μ.real (A ×ˢ Set.univ) + μ.real (Set.univ ×ˢ A)) + μ.real (B ×ˢ B) :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ = 2 * (1 - δ) ^ (-(α / 2)) * q + (δ ^ (-(α / 2))) ^ 2 * q ^ 2 := by
        rw [hprod, hprod, hprod, probReal_univ, mul_one, one_mul,
          hscale (1 - δ) h1δ0 hv1δ, hscale δ hδ.1 htv]; ring

/-- **Sharpness counterexample (`β = 2`, `α ∈ (2, 4)`)**: hollow complex Hermitian Pareto(`α`)
Wigner matrices satisfy `IsGeneralizedWignerMatrix ... 1 2` and `IsComplexHermitianEnsemble` while
failing the fourth-moment condition, their largest eigenvalue diverges above every `M : ℝ`,
Tracy--Widom rescaling collapses to `0`, and the rescaled maximal entry obeys the exact
Fréchet(`α`) extreme-value law `exp(-r^{-α})`. -/
theorem heavy_tailed_pareto_complex_edge_failure {α : ℝ} (hα : α ∈ Set.Ioo (2 : ℝ) 4) :
    (∀ N : ℕ, 2 ≤ N →
      IsGeneralizedWignerMatrix (hollowHermMatrix N) (hollowHermMeasure α N) 1 2 ∧
      IsComplexHermitianEnsemble (hollowHermMatrix N) (hollowHermMeasure α N)) ∧
    ¬ Integrable (fun y : ℝ ↦ |y| ^ 4) (symmParetoMeasure α) ∧
    (∀ M : ℝ, Filter.Tendsto (fun n : ℕ ↦ (hollowHermMeasure α (n + 2)).real
      {ω | (isHermitian_hollowHermMatrix (n + 2) ω).eigenvalues₀ ⟨0, by simp⟩ ≤ M})
      Filter.atTop (nhds 0)) ∧
    (∀ s : ℝ, Filter.Tendsto (fun n : ℕ ↦ (hollowHermMeasure α (n + 2)).real
      {ω | ((n + 2 : ℝ) ^ ((2 : ℝ) / 3)) *
        ((isHermitian_hollowHermMatrix (n + 2) ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      Filter.atTop (nhds 0)) ∧
    (∀ r : ℝ, 0 < r → Filter.Tendsto (fun n : ℕ ↦ (hollowHermMeasure α (n + 2)).real
      {ω | (Finset.univ.sup' ⟨⟨(0, 1), by simp⟩, Finset.mem_univ _⟩
        fun p : {ij : Fin (n + 2) × Fin (n + 2) // ij.1 < ij.2} ↦
          ‖hollowHermMatrix (n + 2) ω p.val.1 p.val.2‖) / paretoEdgeScaleComplex α (n + 2) ≤ r})
      Filter.atTop (nhds (Real.exp (-(r ^ (-α)))))) := by
  have hα2 : 2 < α := hα.1; have hα4 : α < 4 := hα.2; have hα0 : 0 < α := by linarith
  have ht := symmParetoScale_pos hα2; have _ := isProbabilityMeasure_symmParetoMeasure hα2
  have hedge := tendsto_hollow_pareto_edge_zero hα (Real.sqrt_pos.mpr zero_lt_two)
    (μ := (symmParetoMeasure α).prod (symmParetoMeasure α)) measurePreserving_fst
    isHermitian_hollowHermMatrix hollowHermMatrix_diag fun n ω p ↦ by
      have habs := Complex.abs_re_le_norm (hollowHermMatrix (n + 2) ω p.val.1 p.val.2)
      rwa [show (hollowHermMatrix (n + 2) ω p.val.1 p.val.2).re =
            (ω p).1 / Real.sqrt (2 * (((n + 2 : ℕ) : ℝ) - 1)) by
            rw [hollowHermMatrix_def, Matrix.of_apply, dite_eq_left p.property,
                Complex.div_ofReal_re]
            simp,
        abs_div, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul zero_le_two] at habs
  refine ⟨fun N hN ↦ ⟨isGeneralizedWignerMatrix_hollowHermMatrix hα2 hN,
      isComplexHermitianEnsemble_hollowHermMatrix hα2 N⟩,
    not_integrable_pow_four_symmParetoMeasure hα.1 hα.2.le, hedge.1, hedge.2, fun r hr ↦ ?_⟩
  let N (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)
  let μ := (symmParetoMeasure α).prod (symmParetoMeasure α)
  let m (n : ℕ) : ℕ := Fintype.card (Upper (n + 2))
  let v (n : ℕ) : ℝ := Real.sqrt (2 * (N n - 1)) * paretoEdgeScaleComplex α (n + 2) * r
  let p (n : ℕ) : ℝ := μ.real {z : ℝ × ℝ | v n < Real.sqrt (z.1 ^ 2 + z.2 ^ 2)}
  let q (n : ℕ) : ℝ := (symmParetoScale α / v n) ^ α
  have hv_eq (n : ℕ) :
      v n = Real.sqrt (N n - 1) * symmParetoScale α * N n ^ (2 / α - 1 / 2) * r := by
    dsimp only [v]; rw [paretoEdgeScaleComplex_def, Real.sqrt_mul zero_le_two,
      Real.sqrt_eq_rpow (2 : ℝ)]
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add zero_lt_two]; norm_num
    calc (2 : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (N n - 1) *
          (symmParetoScale α * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N n ^ (2 / α - 1 / 2)) * r
        = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
          (Real.sqrt (N n - 1) * symmParetoScale α * N n ^ (2 / α - 1 / 2) * r) := by ring
      _ = Real.sqrt (N n - 1) * symmParetoScale α * N n ^ (2 / α - 1 / 2) * r := by
          rw [h2, one_mul]
  have hv_top : Tendsto v atTop atTop := tendsto_atTop_mono (fun n ↦ by
    dsimp only [Function.comp_apply]; rw [hv_eq n]
    have h1 : (1 : ℝ) ≤ Real.sqrt (N n - 1) :=
      Real.one_le_sqrt.mpr (by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    nlinarith [(by dsimp [N]; positivity : 0 ≤ symmParetoScale α * N n ^ (2 / α - 1 / 2) * r)])
    (Tendsto.const_mul_atTop (mul_pos ht hr)
      ((tendsto_rpow_atTop (show (0 : ℝ) < 2 / α - 1 / 2 by
        rw [sub_pos, div_lt_div_iff₀ zero_lt_two hα0]; linarith)).comp tendsto_nat_add_two_cast))
  have hq_zero : Tendsto q atTop (nhds 0) := by
    simpa [q, Function.comp_def, Real.zero_rpow hα0.ne'] using
      (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto.comp
        (tendsto_const_nhds.div_atTop hv_top)
  have hmq : Tendsto (fun n : ℕ ↦ (m n : ℝ) * q n) atTop (nhds ((1 / 2) * r ^ (-α))) := by
    have hrat : Tendsto (fun n : ℕ ↦ (N n - 1) / N n) atTop (nhds 1) :=
      (show Tendsto (fun n : ℕ ↦ 1 - (N n)⁻¹) atTop (nhds 1) by
        simpa [N] using tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp tendsto_nat_add_two_cast)).congr'
        (Eventually.of_forall fun n ↦ by field_simp [(by dsimp [N]; positivity : N n ≠ 0)])
    refine (show Tendsto (fun n : ℕ ↦ (1 / 2) * ((N n - 1) / N n) ^ (1 - α / 2) * r ^ (-α))
        atTop (nhds ((1 / 2) * r ^ (-α))) by
      simpa [Real.one_rpow] using (tendsto_const_nhds.mul ((Real.continuousAt_rpow_const 1 _
        (Or.inl one_ne_zero)).tendsto.comp hrat)).mul
          (tendsto_const_nhds (x := r ^ (-α)))).congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [q, m]; rw [hv_eq n]
    have hNpos : (0 : ℝ) < N n := by dsimp [N]; positivity
    have hN1pos : (0 : ℝ) < N n - 1 := by
      dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.div_rpow ht.le (by positivity),
      Real.mul_rpow (by positivity) hr.le, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (Real.sqrt_nonneg _) ht.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hN1pos.le, ← Real.rpow_mul hNpos.le,
      show ((1 : ℝ) / 2) * α = α / 2 by ring,
      show (2 / α - 1 / 2) * α = 1 + (1 - α / 2) by field_simp [hα0.ne']; ring,
      Real.rpow_add hNpos, Real.rpow_one, card_upperOffDiag_real, Real.rpow_neg hr.le,
      Real.div_rpow hN1pos.le hNpos.le, Real.rpow_sub hN1pos, Real.rpow_one]
    dsimp only [N]
    field_simp [(Real.rpow_pos_of_pos ht _).ne', (Real.rpow_pos_of_pos hr _).ne', hNpos.ne',
      (Real.rpow_pos_of_pos hNpos _).ne', (Real.rpow_pos_of_pos hN1pos _).ne']
  have hmp : Tendsto (fun n : ℕ ↦ (m n : ℝ) * p n) atTop (nhds (r ^ (-α))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let L : ℝ := r ^ (-α)
    have hf_cont : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ (-(α / 2)) * L) 0 := by
      have h1 : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ (-(α / 2))) 0 :=
        (Real.continuousAt_rpow_const (1 - (0 : ℝ)) (-(α / 2)) (Or.inl (by norm_num))).comp
          (continuous_const.sub continuous_id).continuousAt
      exact h1.mul continuousAt_const
    have hmem : (fun δ : ℝ ↦ (1 - δ) ^ (-(α / 2)) * L) ⁻¹' Set.Iio (L + ε / 2) ∈ 𝓝 (0 : ℝ) :=
      hf_cont.preimage_mem_nhds (Iio_mem_nhds (by simp [Real.one_rpow, half_pos hε]))
    rcases Metric.nhds_basis_ball.mem_iff.mp hmem with ⟨ρ, hρ, hρ_sub⟩
    set δ : ℝ := min (ρ / 2) (1 / 4)
    have hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      ⟨lt_min (half_pos hρ) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have hδ_lt : (1 - δ) ^ (-(α / 2)) * L < L + ε / 2 :=
      hρ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
                 exact (min_le_left _ _).trans_lt (half_lt_self hρ))
    have hlo_lim : Tendsto (fun n : ℕ ↦ 2 * ((m n : ℝ) * q n) - ((m n : ℝ) * q n) * q n)
        atTop (nhds L) := by
      simpa [L] using (hmq.const_mul 2).sub (hmq.mul hq_zero)
    have hhi_lim : Tendsto (fun n : ℕ ↦
        2 * (1 - δ) ^ (-(α / 2)) * ((m n : ℝ) * q n) +
          (δ ^ (-(α / 2))) ^ 2 * ((m n : ℝ) * q n) * q n)
        atTop (nhds ((1 - δ) ^ (-(α / 2)) * L)) := by
      convert (hmq.const_mul (2 * (1 - δ) ^ (-(α / 2)))).add
        ((hmq.const_mul ((δ ^ (-(α / 2))) ^ 2)).mul hq_zero) using 1
      · congr 1; dsimp [L]; ring
    have hev : ∀ᶠ n in atTop, dist ((m n : ℝ) * p n) L < ε := by
      filter_upwards [(Tendsto.const_mul_atTop (Real.sqrt_pos.mpr hδ.1) hv_top).eventually_ge_atTop
          (symmParetoScale α),
        hlo_lim.eventually (Ioi_mem_nhds (sub_lt_self L hε)),
        hhi_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))]
        with n htv hlo_n hhi_n
      obtain ⟨hlo_p, hhi_p⟩ := symmParetoMeasure_prod_norm_tail_bounds hα2 hδ htv
      have hm0 : (0 : ℝ) ≤ (m n : ℝ) := Nat.cast_nonneg _
      have h1 : L - ε < (m n : ℝ) * p n := by
        have := mul_le_mul_of_nonneg_left hlo_p hm0; nlinarith
      have h2 : (m n : ℝ) * p n < L + ε := by
        have := mul_le_mul_of_nonneg_left hhi_p hm0; nlinarith
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    exact eventually_atTop.mp hev
  have hm_pos (n : ℕ) : (0 : ℝ) < (m n : ℝ) := by
    dsimp only [m]; rw [card_upperOffDiag_real]
    have h2 : (2 : ℝ) ≤ N n := by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [N] at h2; nlinarith
  have hm_top : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by
      dsimp only [m]; rw [card_upperOffDiag_real]
      have h2 : (2 : ℝ) ≤ N n := by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp only [N] at h2; nlinarith)
      (Tendsto.atTop_div_const zero_lt_two tendsto_nat_add_two_cast)
  have hp_zero : Tendsto p atTop (nhds 0) :=
    (hmp.div_atTop hm_top).congr fun n ↦ mul_div_cancel_left₀ (p n) (hm_pos n).ne'
  refine (tendsto_one_sub_pow_exp (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    hp_zero hmp).congr fun n ↦ ?_
  have hsq : 0 < Real.sqrt (2 * (N n - 1)) :=
    Real.sqrt_pos.mpr (by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hnorm_p (ω) (idx : Upper (n + 2)) :
      ‖hollowHermMatrix (n + 2) ω idx.val.1 idx.val.2‖ =
        Real.sqrt ((ω idx).1 ^ 2 + (ω idx).2 ^ 2) / Real.sqrt (2 * (N n - 1)) := by
    rw [hollowHermMatrix_def, Matrix.of_apply, dite_eq_left idx.property, norm_div,
        Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    congr 1; simp [pow_two]
  have hset : {ω : Upper (n + 2) → ℝ × ℝ |
      (Finset.univ.sup' ⟨⟨(0, 1), by simp⟩, Finset.mem_univ _⟩
        fun idx : Upper (n + 2) ↦ ‖hollowHermMatrix (n + 2) ω idx.val.1 idx.val.2‖) /
        paretoEdgeScaleComplex α (n + 2) ≤ r} =
      Set.pi Set.univ fun _ : Upper (n + 2) ↦
        {z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ v n} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    rw [div_le_iff₀ (paretoEdgeScaleComplex_pos hα2 (Nat.succ_pos _))]
    refine ⟨fun h idx ↦ ?_, fun h ↦ Finset.sup'_le _ _ fun idx _ ↦ ?_⟩
    · have hp := (Finset.le_sup' (f := fun idx : Upper (n + 2) ↦
        ‖hollowHermMatrix (n + 2) ω idx.val.1 idx.val.2‖) (Finset.mem_univ idx)).trans h
      rw [hnorm_p ω idx, div_le_iff₀ hsq] at hp; dsimp only [v]; linarith
    · rw [hnorm_p ω idx, div_le_iff₀ hsq]; have := h idx; dsimp only [v] at this; linarith
  have hmeas_lt : MeasurableSet {z : ℝ × ℝ | v n < Real.sqrt (z.1 ^ 2 + z.2 ^ 2)} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hcompl : μ.real {z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ v n} = 1 - p n := by
    rw [show {z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ v n} =
        {z : ℝ × ℝ | v n < Real.sqrt (z.1 ^ 2 + z.2 ^ 2)}ᶜ by ext z; simp,
      probReal_compl_eq_one_sub hmeas_lt]
  symm
  rw [hollowHermMeasure_def, hset, Measure.real_def, Measure.pi_pi, Finset.prod_const,
    Finset.card_univ, ENNReal.toReal_pow, ← Measure.real_def, hcompl]

end ProbabilityTheory
