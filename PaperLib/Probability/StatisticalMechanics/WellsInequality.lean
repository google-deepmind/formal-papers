module

public import PaperLib.Probability.StatisticalMechanics.RealSpinGinibre
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Wells' Inequality for Real-Valued Symmetric Spin Systems

This module formalizes **Wells' inequality** (Bricmont–Lebowitz–Pfister 1981, Appendix) for finite
product spin systems with symmetric, compactly supported, non-degenerate single-site probability
measures `ν` on `ℝ` (`ν ≠ Measure.dirac 0`) and ferromagnetic polynomial interactions:

1. **Scaled Rademacher measures (`scaledRademacherMeasure`)**: the symmetric two-point probability
   measure `(1 / 2) (δ_{-a} + δ_a)` realized as the pushforward of
   `TauCeti.Probability.rademacherMeasure` under `x ↦ a * x`, together with its symmetry, compact
   support, integration formula, and rescaling invariance for `gksTiltMeasure`.
2. **Monomial GKS cone (`IsGKSMonomialConeFun`)**: finite nonnegative linear combinations of finite
   coordinate monomial products `∏ i ∈ s k, x i ^ p k i`, shown to embed into `IsGKSConeFun`
   and closed under algebraic operations and coordinate re-indexing.
3. **Wells' inequality (`wells_gksTiltMeasure_ge`, `wells_pi_ge`)**: for every symmetric,
   compactly supported probability measure `ν ≠ Measure.dirac 0` on `ℝ`, there exists a scale
   `a > 0` (depending only on `ν`) such that for every finite index type `ι` and any `H, F` in the
   monomial GKS cone,
   `∫ x, F x ∂gksTiltMeasure (fun _ ↦ scaledRademacherMeasure a) H ≤
     ∫ x, F x ∂gksTiltMeasure (fun _ ↦ ν) H`.

## Main declarations

- `ProbabilityTheory.scaledRademacherMeasure`, `ProbabilityTheory.scaledRademacherMeasure_def`,
  `ProbabilityTheory.scaledRademacherMeasure_eq`, `ProbabilityTheory.scaledRademacherMeasure_one`,
  `ProbabilityTheory.isCompact_support_scaledRademacherMeasure`,
  `ProbabilityTheory.integral_scaledRademacherMeasure`,
  `ProbabilityTheory.integrable_scaledRademacherMeasure`.
- `ProbabilityTheory.IsGKSMonomialConeFun` (`_def`, `_iff`, `.isGKSConeFun`, `.measurable`,
  `.bddOn_pi_Icc`, `.integrable_of_isCompact_support`, `.integrable_exp_of_isCompact_support`,
  `_zero`, `_const`, `_smul`, `_add`, `_sum`, `_mul`, `_pow`, `_prod`, `_proj`, `_pow_proj`,
  `_linearComb`, `.comp_reindex`).
- `ProbabilityTheory.integral_gksTiltMeasure_scaledRademacher`.
- `ProbabilityTheory.wells_gksTiltMeasure_ge`, `ProbabilityTheory.wells_pi_ge`,
  `ProbabilityTheory.wells_threePoint_twoSite_witness`.

## References

* Tobias Schmidt, Mark Sellke, *On Anti-Confinement Estimates for Self-Repelling Random Walks*,
  arXiv:2602.14497 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Scaled Rademacher Measures -/

section ScaledRademacher

/-- The symmetric two-point probability measure `(1 / 2) (δ_{-a} + δ_a)` on `ℝ`, defined as the
pushforward of `TauCeti.Probability.rademacherMeasure` under `x ↦ a * x`. -/
def scaledRademacherMeasure (a : ℝ) : Measure ℝ :=
  TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ a * x)

/-- Definitional unfolding of `scaledRademacherMeasure`. -/
theorem scaledRademacherMeasure_def (a : ℝ) :
    scaledRademacherMeasure a = TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ a * x) := by
  rw [scaledRademacherMeasure]

/-- Explicit Dirac-mass decomposition of `scaledRademacherMeasure a`. -/
theorem scaledRademacherMeasure_eq (a : ℝ) :
    scaledRademacherMeasure a =
      (1 / 2 : ℝ≥0) • Measure.dirac (-a) + (1 / 2 : ℝ≥0) • Measure.dirac a := by
  have hm : Measurable (fun x : ℝ ↦ a * x) := measurable_const_mul a
  rw [scaledRademacherMeasure_def, TauCeti.Probability.rademacherMeasure_eq,
    Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm]
  simp only [mul_neg, mul_one]

/-- At unit scale `a = 1`, `scaledRademacherMeasure 1` coincides with `rademacherMeasure`. -/
@[simp]
theorem scaledRademacherMeasure_one :
    scaledRademacherMeasure 1 = TauCeti.Probability.rademacherMeasure := by
  rw [scaledRademacherMeasure_eq, TauCeti.Probability.rademacherMeasure_eq]

instance instIsProbabilityMeasureScaledRademacher (a : ℝ) :
    IsProbabilityMeasure (scaledRademacherMeasure a) := by
  rw [scaledRademacherMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const_mul a).aemeasurable).mpr
    inferInstance

instance instIsNegInvariantScaledRademacher (a : ℝ) :
    (scaledRademacherMeasure a).IsNegInvariant := by
  refine ⟨?_⟩
  have hmap : (scaledRademacherMeasure a).map (fun x : ℝ ↦ -x) = scaledRademacherMeasure a := by
    rw [scaledRademacherMeasure_eq, Measure.map_add _ _ measurable_neg,
      Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]
  simpa [Measure.neg_def] using hmap

/-- Every `scaledRademacherMeasure a` has compact topological support (contained in `{-a, a}`). -/
theorem isCompact_support_scaledRademacherMeasure (a : ℝ) :
    IsCompact (scaledRademacherMeasure a).support := by
  refine ({-a, a} : Set ℝ).toFinite.isCompact.of_isClosed_subset Measure.isClosed_support ?_
  intro x hx
  by_contra hnx
  have hopen : IsOpen ({-a, a} : Set ℝ)ᶜ :=
    ({-a, a} : Set ℝ).toFinite.isClosed.isOpen_compl
  have hzero : scaledRademacherMeasure a ({-a, a} : Set ℝ)ᶜ = 0 := by
    rw [scaledRademacherMeasure_eq, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hopen.measurableSet, Measure.dirac_apply' _ hopen.measurableSet]
    simp
  exact (Measure.notMem_support_iff_exists.mpr ⟨_, hopen.mem_nhds hnx, hzero⟩) hx

/-- Integration against `scaledRademacherMeasure a` averages evaluation at `-a` and `a`. -/
theorem integral_scaledRademacherMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂scaledRademacherMeasure a = (1 / 2 : ℝ) • f (-a) + (1 / 2 : ℝ) • f a := by
  have h1 : Integrable f (Measure.dirac (-a)) := integrable_dirac eNorm_lt_top
  have h2 : Integrable f (Measure.dirac a) := integrable_dirac eNorm_lt_top
  rw [scaledRademacherMeasure_eq, ENNReal.smul_def, ENNReal.smul_def,
    integral_add_measure (h1.smul_measure ENNReal.coe_ne_top)
      (h2.smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.coe_toReal]
  norm_num [NNReal.coe_div]

/-- Every function is integrable against `scaledRademacherMeasure a`. -/
@[simp]
theorem integrable_scaledRademacherMeasure {E : Type*} [NormedAddCommGroup E]
    (a : ℝ) (f : ℝ → E) :
    Integrable f (scaledRademacherMeasure a) := by
  rw [scaledRademacherMeasure_eq, ENNReal.smul_def, ENNReal.smul_def]
  exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top |>.add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top)

end ScaledRademacher

/-! ### 2. Monomial GKS Cone Functions -/

section MonomialCone

/-- A function `F : (ι → ℝ) → ℝ` belongs to the **monomial GKS cone** if it is a finite
nonnegative linear combination of finite products of natural powers `∏ i ∈ s k, x i ^ p k i`. -/
def IsGKSMonomialConeFun {ι : Type*} (F : (ι → ℝ) → ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (s : Fin n → Finset ι) (p : Fin n → ι → ℕ),
    (∀ k, 0 ≤ w k) ∧ ∀ x, F x = ∑ k, w k * ∏ i ∈ s k, x i ^ p k i

/-- Definitional unfolding of `IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_def {ι : Type*} (F : (ι → ℝ) → ℝ) : IsGKSMonomialConeFun F =
    (∃ (n : ℕ) (w : Fin n → ℝ) (s : Fin n → Finset ι) (p : Fin n → ι → ℕ),
      (∀ k, 0 ≤ w k) ∧ ∀ x, F x = ∑ k, w k * ∏ i ∈ s k, x i ^ p k i) := by
  rw [IsGKSMonomialConeFun]

/-- Characterization of `IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_iff {ι : Type*} {F : (ι → ℝ) → ℝ} : IsGKSMonomialConeFun F ↔
    ∃ (n : ℕ) (w : Fin n → ℝ) (s : Fin n → Finset ι) (p : Fin n → ι → ℕ),
      (∀ k, 0 ≤ w k) ∧ ∀ x, F x = ∑ k, w k * ∏ i ∈ s k, x i ^ p k i := by
  rw [IsGKSMonomialConeFun]

/-- Every function in the monomial GKS cone belongs to the GKS cone `IsGKSConeFun`. -/
theorem IsGKSMonomialConeFun.isGKSConeFun {ι : Type*} {F : (ι → ℝ) → ℝ}
    (hF : IsGKSMonomialConeFun F) : IsGKSConeFun F := by
  rcases hF with ⟨n, w, s, p, hw, hrepr⟩
  exact ⟨n, w, s, fun k i x ↦ x ^ p k i, hw,
    fun k i ↦ isGKSBasicFun_pow isGKSBasicFun_id (p k i), hrepr⟩

/-- Every function in the monomial GKS cone is Borel measurable. -/
theorem IsGKSMonomialConeFun.measurable {ι : Type*} {F : (ι → ℝ) → ℝ}
    (hF : IsGKSMonomialConeFun F) : Measurable F :=
  hF.isGKSConeFun.measurable

/-- Every function in the monomial GKS cone is bounded on compact coordinate boxes. -/
theorem IsGKSMonomialConeFun.bddOn_pi_Icc {ι : Type*} {F : (ι → ℝ) → ℝ}
    (hF : IsGKSMonomialConeFun F) (a b : ι → ℝ) :
    ∃ C : ℝ, ∀ x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)), |F x| ≤ C :=
  hF.isGKSConeFun.bddOn_pi_Icc a b

/-- Every function in the monomial GKS cone is integrable against `Measure.pi μ` when each
single-site measure `μ i` is finite and compactly supported. -/
theorem IsGKSMonomialConeFun.integrable_of_isCompact_support {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)] (hsupp : ∀ i, IsCompact (μ i).support)
    {F : (ι → ℝ) → ℝ} (hF : IsGKSMonomialConeFun F) :
    Integrable F (Measure.pi μ) :=
  hF.isGKSConeFun.integrable_of_isCompact_support hsupp

/-- For every `F` in the monomial GKS cone, `Real.exp ∘ F` is integrable against `Measure.pi μ`
when each single-site measure `μ i` is finite and compactly supported. -/
theorem IsGKSMonomialConeFun.integrable_exp_of_isCompact_support {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)] (hsupp : ∀ i, IsCompact (μ i).support)
    {F : (ι → ℝ) → ℝ} (hF : IsGKSMonomialConeFun F) :
    Integrable (fun x ↦ Real.exp (F x)) (Measure.pi μ) :=
  hF.isGKSConeFun.integrable_exp_of_isCompact_support hsupp

/-- The zero function belongs to the monomial GKS cone. -/
theorem isGKSMonomialConeFun_zero {ι : Type*} :
    IsGKSMonomialConeFun (fun _ : ι → ℝ ↦ (0 : ℝ)) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun _ ↦ by simp⟩

/-- Any nonnegative constant belongs to the monomial GKS cone. -/
theorem isGKSMonomialConeFun_const {ι : Type*} {c : ℝ} (hc : 0 ≤ c) :
    IsGKSMonomialConeFun (fun _ : ι → ℝ ↦ c) :=
  ⟨1, fun _ ↦ c, fun _ ↦ ∅, fun _ _ ↦ 0, fun _ ↦ hc, fun _ ↦ by simp⟩

/-- Scaling a monomial GKS cone function by a nonnegative constant preserves
`IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_smul {ι : Type*} {c : ℝ} (hc : 0 ≤ c) {F : (ι → ℝ) → ℝ}
    (hF : IsGKSMonomialConeFun F) :
    IsGKSMonomialConeFun (fun x ↦ c * F x) := by
  rcases hF with ⟨n, w, s, p, hw, hrepr⟩
  refine ⟨n, fun k ↦ c * w k, s, p, fun k ↦ mul_nonneg hc (hw k), fun x ↦ ?_⟩
  dsimp only; rw [hrepr x, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The sum of two monomial GKS cone functions belongs to the monomial GKS cone. -/
theorem isGKSMonomialConeFun_add {ι : Type*} {F G : (ι → ℝ) → ℝ}
    (hF : IsGKSMonomialConeFun F) (hG : IsGKSMonomialConeFun G) :
    IsGKSMonomialConeFun (fun x ↦ F x + G x) := by
  rcases hF with ⟨n₁, w₁, s₁, p₁, hw₁, hrepr₁⟩
  rcases hG with ⟨n₂, w₂, s₂, p₂, hw₂, hrepr₂⟩
  refine ⟨n₁ + n₂, Fin.addCases w₁ w₂, Fin.addCases s₁ s₂, Fin.addCases p₁ p₂, ?_, fun x ↦ ?_⟩
  · intro k; cases k using Fin.addCases with
    | left k => simpa using hw₁ k
    | right k => simpa using hw₂ k
  · dsimp only; rw [hrepr₁ x, hrepr₂ x, Fin.sum_univ_add]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Any finite sum of monomial GKS cone functions belongs to the monomial GKS cone. -/
theorem isGKSMonomialConeFun_sum {ι κ : Type*} (t : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ j ∈ t, IsGKSMonomialConeFun (F j)) :
    IsGKSMonomialConeFun (fun x ↦ ∑ j ∈ t, F j x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isGKSMonomialConeFun_zero
  | insert a t ha ih =>
    simpa only [Finset.sum_insert ha] using isGKSMonomialConeFun_add
      (hF a (Finset.mem_insert_self a t)) (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma isGKSMonomialConeFun_single_mul {ι : Type*} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (s₁ s₂ : Finset ι) (p₁ p₂ : ι → ℕ) :
    IsGKSMonomialConeFun
      (fun x ↦ (w₁ * ∏ i ∈ s₁, x i ^ p₁ i) * (w₂ * ∏ i ∈ s₂, x i ^ p₂ i)) := by
  classical
  let q : ι → ℕ := fun i ↦ (if i ∈ s₁ then p₁ i else 0) + (if i ∈ s₂ then p₂ i else 0)
  refine ⟨1, fun _ ↦ w₁ * w₂, fun _ ↦ s₁ ∪ s₂, fun _ ↦ q,
    fun _ ↦ mul_nonneg hw₁ hw₂, fun x ↦ ?_⟩
  have hp1 : (∏ i ∈ s₁ ∪ s₂, x i ^ (if i ∈ s₁ then p₁ i else 0)) = ∏ i ∈ s₁, x i ^ p₁ i := by
    rw [← Finset.prod_subset Finset.subset_union_left fun i _ hi ↦ by simp [hi]]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  have hp2 : (∏ i ∈ s₁ ∪ s₂, x i ^ (if i ∈ s₂ then p₂ i else 0)) = ∏ i ∈ s₂, x i ^ p₂ i := by
    rw [← Finset.prod_subset Finset.subset_union_right fun i _ hi ↦ by simp [hi]]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, q, pow_add,
    Finset.prod_mul_distrib]
  rw [hp1, hp2]
  ring

/-- The pointwise product of two monomial GKS cone functions belongs to the monomial GKS cone. -/
theorem isGKSMonomialConeFun_mul {ι : Type*} {F G : (ι → ℝ) → ℝ}
    (hF : IsGKSMonomialConeFun F) (hG : IsGKSMonomialConeFun G) :
    IsGKSMonomialConeFun (fun x ↦ F x * G x) := by
  rcases hF with ⟨n₁, w₁, s₁, p₁, hw₁, hrepr₁⟩
  rcases hG with ⟨n₂, w₂, s₂, p₂, hw₂, hrepr₂⟩
  rw [show (fun x ↦ F x * G x) = fun x ↦ ∑ k₁ : Fin n₁, ∑ k₂ : Fin n₂,
      (w₁ k₁ * ∏ i ∈ s₁ k₁, x i ^ p₁ k₁ i) * (w₂ k₂ * ∏ i ∈ s₂ k₂, x i ^ p₂ k₂ i) from by
    ext x; rw [hrepr₁ x, hrepr₂ x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.mul_sum _ _ _]
  exact isGKSMonomialConeFun_sum Finset.univ fun k₁ _ ↦ isGKSMonomialConeFun_sum Finset.univ
    fun k₂ _ ↦ isGKSMonomialConeFun_single_mul (hw₁ k₁) (hw₂ k₂) (s₁ k₁) (s₂ k₂) (p₁ k₁) (p₂ k₂)

/-- Every natural-number power of a monomial GKS cone function belongs to the monomial GKS cone. -/
theorem isGKSMonomialConeFun_pow {ι : Type*} {F : (ι → ℝ) → ℝ}
    (hF : IsGKSMonomialConeFun F) (m : ℕ) :
    IsGKSMonomialConeFun (fun x ↦ F x ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using isGKSMonomialConeFun_const zero_le_one
  | succ m ih => simpa only [pow_succ] using isGKSMonomialConeFun_mul ih hF

/-- Any finite product of monomial GKS cone functions belongs to the monomial GKS cone. -/
theorem isGKSMonomialConeFun_prod {ι κ : Type*} (t : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ j ∈ t, IsGKSMonomialConeFun (F j)) :
    IsGKSMonomialConeFun (fun x ↦ ∏ j ∈ t, F j x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using isGKSMonomialConeFun_const zero_le_one
  | insert a t ha ih =>
    simpa only [Finset.prod_insert ha] using isGKSMonomialConeFun_mul
      (hF a (Finset.mem_insert_self a t)) (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Every coordinate monomial `x ↦ x i ^ d` belongs to the monomial GKS cone. -/
theorem isGKSMonomialConeFun_pow_proj {ι : Type*} (i : ι) (d : ℕ) :
    IsGKSMonomialConeFun (fun x : ι → ℝ ↦ x i ^ d) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ {i}, fun _ _ ↦ d, fun _ ↦ zero_le_one, fun _ ↦ by simp⟩

/-- Every coordinate projection `x ↦ x i` belongs to the monomial GKS cone. -/
theorem isGKSMonomialConeFun_proj {ι : Type*} (i : ι) :
    IsGKSMonomialConeFun (fun x : ι → ℝ ↦ x i) := by
  simpa only [pow_one] using isGKSMonomialConeFun_pow_proj i 1

/-- Any finite nonnegative linear combination of monomial GKS cone functions belongs to the
monomial GKS cone. -/
theorem isGKSMonomialConeFun_linearComb {ι κ : Type*} (t : Finset κ) {c : κ → ℝ}
    (hc : ∀ j ∈ t, 0 ≤ c j) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ j ∈ t, IsGKSMonomialConeFun (F j)) :
    IsGKSMonomialConeFun (fun x ↦ ∑ j ∈ t, c j * F j x) :=
  isGKSMonomialConeFun_sum t fun j hj ↦ isGKSMonomialConeFun_smul (hc j hj) (hF j hj)

/-- Re-indexing coordinates along an equivalence `e : ι ≃ κ` preserves `IsGKSMonomialConeFun`. -/
theorem IsGKSMonomialConeFun.comp_reindex {ι κ : Type*} {F : (ι → ℝ) → ℝ}
    (hF : IsGKSMonomialConeFun F) (e : ι ≃ κ) :
    IsGKSMonomialConeFun (fun y : κ → ℝ ↦ F (y ∘ e)) := by
  rcases hF with ⟨n, w, s, p, hw, hrepr⟩
  refine ⟨n, w, fun k ↦ (s k).map e.toEmbedding, fun k j ↦ p k (e.symm j), hw, fun y ↦ ?_⟩
  dsimp only; rw [hrepr (y ∘ e)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.prod_map]; exact congrArg (w k * ·) (Finset.prod_congr rfl fun i _ ↦ by simp)

end MonomialCone

/-! ### 3. Rescaling Invariance for Tilted Rademacher Measures -/

section Rescaling

/-- Expectation under `gksTiltMeasure (fun _ ↦ scaledRademacherMeasure a) H` equals the
rescaled expectation under `gksTiltMeasure (fun _ ↦ TauCeti.Probability.rademacherMeasure)` with
Hamiltonian `σ ↦ H (fun i ↦ a * σ i)` and observable `σ ↦ F (fun i ↦ a * σ i)`. -/
theorem integral_gksTiltMeasure_scaledRademacher {ι : Type*} [Fintype ι] (a : ℝ)
    {H F : (ι → ℝ) → ℝ} (hH : Measurable H) (hF : Measurable F) :
    ∫ x, F x ∂gksTiltMeasure (fun _ : ι ↦ scaledRademacherMeasure a) H =
      ∫ σ, F (fun i ↦ a * σ i) ∂gksTiltMeasure
        (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) (fun σ ↦ H (fun i ↦ a * σ i)) := by
  let scale : (ι → ℝ) → (ι → ℝ) := fun σ i ↦ a * σ i
  have hscale_meas : Measurable scale :=
    Measurable.of_eval fun i ↦ (measurable_const_mul a).comp (measurable_pi_apply i)
  have hpi : (Measure.pi (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)).map scale =
      Measure.pi (fun _ : ι ↦ scaledRademacherMeasure a) := by
    have hsf : ∀ _ : ι, SigmaFinite
        (TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ a * x)) := fun _ ↦ by
      rw [← scaledRademacherMeasure_def]
      infer_instance
    simp_rw [scaledRademacherMeasure_def]
    exact Measure.pi_map_pi (μ := fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) (hμ := hsf)
      (fun _ ↦ (measurable_const_mul a).aemeasurable)
  rw [integral_gksTiltMeasure, integral_gksTiltMeasure, ← hpi,
    integral_map hscale_meas.aemeasurable (f := fun x ↦ F x * Real.exp (H x))
      (hF.mul hH.exp).aestronglyMeasurable,
    integral_map hscale_meas.aemeasurable (f := fun x ↦ Real.exp (H x))
      hH.exp.aestronglyMeasurable]

end Rescaling

/-! ### 4. Wells' Inequality -/

section WellsProof

private lemma exists_pos_Ici_of_ne_dirac_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [ν.IsNegInvariant] (hne : ν ≠ Measure.dirac 0) :
    ∃ c : ℝ, 0 < c ∧ 0 < ν (Set.Ici c) := by
  by_contra! hzero
  have hIoi_null : ν (Set.Ioi (0 : ℝ)) = 0 := by
    have hcov : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
        exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩
        exact lt_of_lt_of_le (by positivity) hn
    rw [hcov]
    exact measure_iUnion_null fun n ↦ le_antisymm (hzero _ (by positivity)) zero_le
  have hIio_null : ν (Set.Iio (0 : ℝ)) = 0 := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
    rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ioi,
      Measure.map_neg_eq_self, hIoi_null]
  have hcompl_null : ν ({(0 : ℝ)}ᶜ) = 0 := by
    have hcov : ({(0 : ℝ)}ᶜ : Set ℝ) = Set.Ioi 0 ∪ Set.Iio 0 := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_Ioi, Set.mem_Iio, ne_iff_gt_or_lt]
    rw [hcov]
    exact measure_union_null hIoi_null hIio_null
  apply hne
  ext s hs
  have hdisj : Disjoint (s ∩ {0}) (s ∩ {0}ᶜ) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.2
  have hunion : s = (s ∩ {0}) ∪ (s ∩ {0}ᶜ) := (Set.inter_union_compl s {0}).symm
  have h0_compl_eq : ν (s ∩ {0}ᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right hcompl_null
  have h_univ : ν {0} = 1 := by
    have h := measure_compl (measurableSet_singleton (0 : ℝ)).compl (measure_ne_top ν _)
    rw [compl_compl, hcompl_null, measure_univ, tsub_zero] at h
    exact h
  rw [Measure.dirac_apply' _ hs]
  nth_rw 1 [hunion]
  rw [measure_union hdisj (hs.inter (measurableSet_singleton 0).compl), h0_compl_eq, add_zero]
  by_cases h0 : (0 : ℝ) ∈ s
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h0), h_univ]
    simp [h0]
  · rw [(Set.disjoint_singleton_right.mpr h0).inter_eq]
    simp [h0]

private lemma exists_Icc_compl_null_of_isCompact_support {ν : Measure ℝ}
    (hsupp : IsCompact ν.support) :
    ∃ R : ℝ, 0 ≤ R ∧ ν (Set.Icc (-R) R)ᶜ = 0 := by
  obtain ⟨r₀, hr₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hsupp.isBounded
  refine ⟨max r₀ 0, le_max_right _ _, ?_⟩
  refine measure_mono_null (fun y (hy : y ∈ (Set.Icc (-max r₀ 0) (max r₀ 0))ᶜ) ↦ ?_)
    ν.measure_compl_support
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le] at hy
  intro hsupp_y
  have hy_ball := (hr₀ hsupp_y).trans (le_max_left r₀ 0)
  rw [Real.dist_eq, sub_zero] at hy_ball
  obtain ⟨h1, h2⟩ := abs_le.mp hy_ball
  exact not_le_of_gt (hy h1) h2

private lemma two_pow_le_add_pow_even (x a : ℝ) (k : ℕ) :
    2 * x ^ (2 * k) ≤ (x + a) ^ (2 * k) + (x - a) ^ (2 * k) := by
  have hconv := (Even.convexOn_pow (even_two_mul k)).2 (Set.mem_univ (x + a))
    (Set.mem_univ (x - a)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • (x + a) + (1 / 2 : ℝ) • (x - a) = x := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hconv
  simp only [smul_eq_mul] at hconv
  linarith

private lemma odd_pair_integrand_eq (x a : ℝ) (r s : ℕ) :
    (x + a) ^ r * (x - a) ^ s + (x - a) ^ r * (x + a) ^ s =
      (x ^ 2 - a ^ 2) ^ (min r s) *
        ((x + a) ^ (max r s - min r s) + (x - a) ^ (max r s - min r s)) := by
  rcases le_total r s with hrs | hrs
  · rw [min_eq_left hrs, max_eq_right hrs]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrs
    rw [hd, Nat.add_sub_cancel_left, pow_add, pow_add]
    have hsq : (x + a) ^ r * (x - a) ^ r = (x ^ 2 - a ^ 2) ^ r := by
      rw [← mul_pow]; congr 1; ring
    have hsq' : (x - a) ^ r * (x + a) ^ r = (x ^ 2 - a ^ 2) ^ r := by
      rw [mul_comm, hsq]
    calc (x + a) ^ r * ((x - a) ^ r * (x - a) ^ d) +
          (x - a) ^ r * ((x + a) ^ r * (x + a) ^ d)
        = ((x + a) ^ r * (x - a) ^ r) * (x - a) ^ d +
            ((x - a) ^ r * (x + a) ^ r) * (x + a) ^ d := by ring
      _ = (x ^ 2 - a ^ 2) ^ r * ((x + a) ^ d + (x - a) ^ d) := by rw [hsq, hsq']; ring
  · rw [min_eq_right hrs, max_eq_left hrs]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrs
    rw [hd, Nat.add_sub_cancel_left, pow_add, pow_add]
    have hsq : (x + a) ^ s * (x - a) ^ s = (x ^ 2 - a ^ 2) ^ s := by
      rw [← mul_pow]; congr 1; ring
    have hsq' : (x - a) ^ s * (x + a) ^ s = (x ^ 2 - a ^ 2) ^ s := by
      rw [mul_comm, hsq]
    calc ((x + a) ^ s * (x + a) ^ d) * (x - a) ^ s +
          ((x - a) ^ s * (x - a) ^ d) * (x + a) ^ s
        = ((x + a) ^ s * (x - a) ^ s) * (x + a) ^ d +
            ((x - a) ^ s * (x + a) ^ s) * (x - a) ^ d := by ring
      _ = (x ^ 2 - a ^ 2) ^ s * ((x + a) ^ d + (x - a) ^ d) := by rw [hsq, hsq']; ring

private lemma wells_1d_kernel_nonneg {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hsupp : IsCompact ν.support) {c q a : ℝ} (hc : 0 < c) (hq : q = ν.real (Set.Ici c))
    (hq_pos : 0 < q) (ha_eq : a = c * Real.sqrt (q / 2)) (r s : ℕ) :
    0 ≤ ∫ x, ∫ y, (x + y) ^ r * (x - y) ^ s ∂(scaledRademacherMeasure a) ∂ν := by
  have hIic_neg : ν (Set.Iic (-c)) = ν (Set.Ici c) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ici c = Set.Iic (-c) := by ext x; simp
    rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ici, Measure.map_neg_eq_self]
  have hdisj_c : Disjoint (Set.Ici c) (Set.Iic (-c)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [Set.mem_Ici.1 hx1, Set.mem_Iic.1 hx2]
  have h2q_eq : 2 * q = ν.real (Set.Ici c ∪ Set.Iic (-c)) := by
    rw [measureReal_union hdisj_c measurableSet_Iic, hq, Measure.real_def, Measure.real_def,
      hIic_neg]
    ring
  have h2q_le : 2 * q ≤ 1 := by
    rw [h2q_eq]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  have hq_le : q ≤ 1 / 2 := by linarith
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have ha_le : a ≤ c / 2 := by
    rw [ha_eq]
    have hsq_le : Real.sqrt (q / 2) ≤ 1 / 2 := by
      calc Real.sqrt (q / 2) ≤ Real.sqrt (1 / 4) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = 1 / 2 := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith
  let g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ((x + a) ^ r * (x - a) ^ s + (x - a) ^ r * (x + a) ^ s)
  have hinner : ∫ x, ∫ y, (x + y) ^ r * (x - y) ^ s ∂(scaledRademacherMeasure a) ∂ν =
      ∫ x, g x ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [integral_scaledRademacherMeasure]
    simp only [g, smul_eq_mul, ← sub_eq_add_neg]
    ring
  rw [hinner]
  obtain ⟨R, hR_nn, hR_null⟩ := exists_Icc_compl_null_of_isCompact_support hsupp
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable g ν := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hg_cont.continuousOn
    refine Integrable.of_mem_Icc (-M) M hg_cont.aemeasurable ?_
    filter_upwards [ae_iff.mpr hR_null] with x hx
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM x hx)
  by_cases hrs_odd : Odd (r + s)
  · have hg_odd : Function.Odd g := fun x ↦ by
      simp only [g]
      have h1 : (-x + a) ^ r * (-x - a) ^ s =
          (-1 : ℝ) ^ (r + s) * ((x - a) ^ r * (x + a) ^ s) := by
        rw [show -x + a = (-1 : ℝ) * (x - a) from by ring,
          show -x - a = (-1 : ℝ) * (x + a) from by ring, mul_pow, mul_pow, pow_add]
        ring
      have h2 : (-x - a) ^ r * (-x + a) ^ s =
          (-1 : ℝ) ^ (r + s) * ((x + a) ^ r * (x - a) ^ s) := by
        rw [show -x - a = (-1 : ℝ) * (x + a) from by ring,
          show -x + a = (-1 : ℝ) * (x - a) from by ring, mul_pow, mul_pow, pow_add]
        ring
      rw [h1, h2, hrs_odd.neg_one_pow]
      ring
    rw [MeasureTheory.integral_eq_zero_of_odd (ae_of_all _ hg_odd)]
  · rw [Nat.not_odd_iff_even] at hrs_odd
    by_cases hr_even : Even r
    · have hs_even : Even s := (Nat.even_add.1 hrs_odd).mp hr_even
      refine integral_nonneg fun x ↦ mul_nonneg (by norm_num) (add_nonneg ?_ ?_)
      · exact mul_nonneg (hr_even.pow_nonneg _) (hs_even.pow_nonneg _)
      · exact mul_nonneg (hr_even.pow_nonneg _) (hs_even.pow_nonneg _)
    · rw [Nat.not_even_iff_odd] at hr_even
      have hs_odd : Odd s := by
        by_contra hs_ne
        rw [Nat.not_odd_iff_even] at hs_ne
        exact (Nat.not_even_iff_odd.mpr hr_even) ((Nat.even_add.1 hrs_odd).mpr hs_ne)
      let m := min r s
      let M := max r s
      have hm_odd : Odd m := by
        rcases le_total r s with h | h <;> simp [m, h, hr_even, hs_odd]
      have hM_odd : Odd M := by
        rcases le_total r s with h | h <;> simp [M, h, hr_even, hs_odd]
      have hMm_even : Even (M - m) := by
        obtain ⟨k, hk⟩ := hm_odd
        obtain ⟨l, hl⟩ := hM_odd
        have hm_le : m ≤ M := min_le_max
        refine ⟨l - k, ?_⟩
        omega
      obtain ⟨k, hk2⟩ := even_iff_exists_two_mul.1 hMm_even
      have hg_eq : ∀ x : ℝ, g x = (1 / 2 : ℝ) * (x ^ 2 - a ^ 2) ^ m *
          ((x + a) ^ (2 * k) + (x - a) ^ (2 * k)) := fun x ↦ by
        simp only [g, odd_pair_integrand_eq x a r s, m, M, ← hk2]
        ring
      let A : Set ℝ := {x : ℝ | a ≤ |x|}
      let B : Set ℝ := {x : ℝ | |x| < a}
      let C : Set ℝ := {x : ℝ | c ≤ |x|}
      have hA_meas : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
      have hB_meas : MeasurableSet B := measurableSet_lt continuous_abs.measurable measurable_const
      have hC_meas : MeasurableSet C := measurableSet_le measurable_const continuous_abs.measurable
      have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun x h1 h2 ↦
        not_le_of_gt (show |x| < a from h2) (show a ≤ |x| from h1)
      have hAB_univ : A ∪ B = Set.univ := by
        ext x; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_or_gt a |x|
      have hsplit : ∫ x, g x ∂ν = (∫ x in A, g x ∂ν) + ∫ x in B, g x ∂ν := by
        rw [← setIntegral_univ, ← hAB_univ,
          setIntegral_union hAB_disj hB_meas hg_int.integrableOn hg_int.integrableOn]
      have hg_A_nn : ∀ x ∈ A, 0 ≤ g x := fun x hx ↦ by
        rw [hg_eq]
        have hx2 : 0 ≤ x ^ 2 - a ^ 2 := by
          have : a ^ 2 ≤ x ^ 2 := by
            rw [← sq_abs x]
            exact pow_le_pow_left₀ ha_pos.le hx 2
          linarith
        exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx2 m))
          (add_nonneg ((even_two_mul k).pow_nonneg _) ((even_two_mul k).pow_nonneg _))
      have hCA : C ⊆ A := fun x hx ↦ le_trans (by linarith) (show c ≤ |x| from hx)
      have hca_pos : 0 < c ^ 2 - a ^ 2 := by
        have h1 : a < c := by linarith
        have : a ^ 2 < c ^ 2 := pow_lt_pow_left₀ h1 ha_pos.le (by norm_num)
        linarith
      have h_on_C : ∀ x ∈ C, (c ^ 2 - a ^ 2) ^ m * c ^ (2 * k) ≤ g x := fun x hx ↦ by
        rw [hg_eq]
        have hx2 : c ^ 2 - a ^ 2 ≤ x ^ 2 - a ^ 2 := by
          have : c ^ 2 ≤ x ^ 2 := by
            rw [← sq_abs x]
            exact pow_le_pow_left₀ hc.le hx 2
          linarith
        have hpow1 : (c ^ 2 - a ^ 2) ^ m ≤ (x ^ 2 - a ^ 2) ^ m :=
          pow_le_pow_left₀ hca_pos.le hx2 m
        have hpow2 : 2 * c ^ (2 * k) ≤ (x + a) ^ (2 * k) + (x - a) ^ (2 * k) := by
          have hxc : c ^ (2 * k) ≤ x ^ (2 * k) := by
            rw [← (even_two_mul k).pow_abs x]
            exact pow_le_pow_left₀ hc.le hx (2 * k)
          linarith [two_pow_le_add_pow_even x a k]
        calc (c ^ 2 - a ^ 2) ^ m * c ^ (2 * k)
            = (1 / 2 : ℝ) * (c ^ 2 - a ^ 2) ^ m * (2 * c ^ (2 * k)) := by ring
          _ ≤ (1 / 2 : ℝ) * (x ^ 2 - a ^ 2) ^ m * ((x + a) ^ (2 * k) + (x - a) ^ (2 * k)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by norm_num)) hpow2
                (by positivity) (mul_nonneg (by norm_num) (pow_nonneg (hca_pos.le.trans hx2) m))
      have hC_eq : C = Set.Ici c ∪ Set.Iic (-c) := by
        ext x
        simp only [C, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs']
        exact or_comm
      have hνC : ν.real C = 2 * q := by rw [hC_eq, ← h2q_eq]
      have hint_A : 2 * q * ((c ^ 2 - a ^ 2) ^ m * c ^ (2 * k)) ≤ ∫ x in A, g x ∂ν := by
        calc 2 * q * ((c ^ 2 - a ^ 2) ^ m * c ^ (2 * k))
            = ∫ _ in C, ((c ^ 2 - a ^ 2) ^ m * c ^ (2 * k)) ∂ν := by
              rw [setIntegral_const, smul_eq_mul, hνC]
          _ ≤ ∫ x in C, g x ∂ν := setIntegral_mono_on (integrableOn_const)
              hg_int.integrableOn hC_meas h_on_C
          _ ≤ ∫ x in A, g x ∂ν := setIntegral_mono_set hg_int.integrableOn
              (ae_restrict_of_forall_mem hA_meas hg_A_nn) hCA.eventuallySubset
      have h_on_B : ∀ x ∈ B, -(2 ^ (2 * k) * a ^ (2 * m + 2 * k)) ≤ g x := fun x hx ↦ by
        rw [hg_eq]
        have hx_abs : |x| < a := hx
        have hx_neg : -a < x := (abs_lt.1 hx_abs).1
        have hx_pos : x < a := (abs_lt.1 hx_abs).2
        have hsq_eq : (x ^ 2 - a ^ 2) ^ m = -((a ^ 2 - x ^ 2) ^ m) := by
          rw [show x ^ 2 - a ^ 2 = -(a ^ 2 - x ^ 2) from by ring, hm_odd.neg_pow]
        have hax_nn : 0 ≤ a ^ 2 - x ^ 2 := by
          have : x ^ 2 ≤ a ^ 2 := by
            rw [← sq_abs x]
            exact pow_le_pow_left₀ (abs_nonneg x) hx_abs.le 2
          linarith
        have hax_le : (a ^ 2 - x ^ 2) ^ m ≤ a ^ (2 * m) := by
          have h1 : a ^ 2 - x ^ 2 ≤ a ^ 2 := by linarith [sq_nonneg x]
          have h2 := pow_le_pow_left₀ hax_nn h1 m
          simpa [pow_mul] using h2
        have hsum_le : (x + a) ^ (2 * k) + (x - a) ^ (2 * k) ≤ 2 * (2 * a) ^ (2 * k) := by
          have h1 : (x + a) ^ (2 * k) ≤ (2 * a) ^ (2 * k) := by
            rw [← (even_two_mul k).pow_abs (x + a)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_le.2 ⟨by linarith, by linarith⟩) (2 * k)
          have h2 : (x - a) ^ (2 * k) ≤ (2 * a) ^ (2 * k) := by
            rw [← (even_two_mul k).pow_abs (x - a)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_le.2 ⟨by linarith, by linarith⟩) (2 * k)
          linarith
        have hprod_le : (a ^ 2 - x ^ 2) ^ m * ((x + a) ^ (2 * k) + (x - a) ^ (2 * k)) ≤
            a ^ (2 * m) * (2 * (2 * a) ^ (2 * k)) :=
          mul_le_mul hax_le hsum_le (add_nonneg ((even_two_mul k).pow_nonneg _)
            ((even_two_mul k).pow_nonneg _)) (by positivity)
        have hring : (1 / 2 : ℝ) * (a ^ (2 * m) * (2 * (2 * a) ^ (2 * k))) =
            2 ^ (2 * k) * a ^ (2 * m + 2 * k) := by
          rw [mul_pow, pow_add]; ring
        rw [hsq_eq]
        nlinarith
      have hνB_le : ν.real B ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans (by simp)
      have hint_B : -(2 ^ (2 * k) * a ^ (2 * m + 2 * k)) ≤ ∫ x in B, g x ∂ν := by
        calc -(2 ^ (2 * k) * a ^ (2 * m + 2 * k))
            ≤ ν.real B * -(2 ^ (2 * k) * a ^ (2 * m + 2 * k)) := by
              nlinarith [show (0 : ℝ) ≤ 2 ^ (2 * k) * a ^ (2 * m + 2 * k) by positivity]
          _ = ∫ _ in B, -(2 ^ (2 * k) * a ^ (2 * m + 2 * k)) ∂ν := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ x in B, g x ∂ν := setIntegral_mono_on (integrableOn_const)
              hg_int.integrableOn hB_meas h_on_B
      have hcmp : 2 ^ (2 * k) * a ^ (2 * m + 2 * k) ≤
          2 * q * ((c ^ 2 - a ^ 2) ^ m * c ^ (2 * k)) := by
        have ha2_eq : a ^ 2 = c ^ 2 * (q / 2) := by
          rw [ha_eq, mul_pow, Real.sq_sqrt (by positivity)]
        have hratio1 : a ^ 2 / (c ^ 2 - a ^ 2) ≤ 2 * q := by
          rw [div_le_iff₀ hca_pos]
          have hca_eq : c ^ 2 - a ^ 2 = c ^ 2 * (1 - q / 2) := by rw [ha2_eq]; ring
          rw [hca_eq, ha2_eq]
          have hnum : c ^ 2 * (q / 2) ≤ 2 * q * (c ^ 2 * (1 - q / 2)) := by
            have hq34 : (1 / 2 : ℝ) ≤ 2 * (1 - q / 2) := by linarith
            nlinarith [sq_pos_of_pos hc, hq_pos]
          exact hnum
        have hm_pos : 1 ≤ m := hm_odd.pos
        have hratio1_pow : (a ^ 2 / (c ^ 2 - a ^ 2)) ^ m ≤ 2 * q := by
          have hle1 : a ^ 2 / (c ^ 2 - a ^ 2) ≤ 1 := hratio1.trans h2q_le
          exact (pow_le_of_le_one (div_nonneg (sq_nonneg a) hca_pos.le) hle1
            (by omega : m ≠ 0)).trans hratio1
        have hratio2_pow : (2 * a / c) ^ (2 * k) ≤ 1 := by
          refine pow_le_one₀ (by positivity) ?_
          rw [div_le_one hc]
          linarith
        have hid : 2 ^ (2 * k) * a ^ (2 * m + 2 * k) =
            (a ^ 2 / (c ^ 2 - a ^ 2)) ^ m * (2 * a / c) ^ (2 * k) *
              ((c ^ 2 - a ^ 2) ^ m * c ^ (2 * k)) := by
          have hne1 : (c ^ 2 - a ^ 2) ≠ 0 := hca_pos.ne'
          have hne2 : c ≠ 0 := hc.ne'
          rw [div_pow, div_pow, mul_pow, ← pow_mul, pow_add]
          field_simp
        rw [hid]
        have hprod_le : (a ^ 2 / (c ^ 2 - a ^ 2)) ^ m * (2 * a / c) ^ (2 * k) ≤ 2 * q := by
          calc (a ^ 2 / (c ^ 2 - a ^ 2)) ^ m * (2 * a / c) ^ (2 * k)
              ≤ (a ^ 2 / (c ^ 2 - a ^ 2)) ^ m * 1 :=
                mul_le_mul_of_nonneg_left hratio2_pow (by positivity)
            _ = (a ^ 2 / (c ^ 2 - a ^ 2)) ^ m := mul_one _
            _ ≤ 2 * q := hratio1_pow
        exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
      rw [hsplit]
      linarith

private def boolSignW (b : Bool) : ℝ := if b then 1 else -1

private lemma boolSignW_val (b : Bool) : boolSignW b = 1 ∨ boolSignW b = -1 := by
  cases b <;> simp [boolSignW]

private lemma boolSignW_not (b : Bool) : boolSignW (!b) = -boolSignW b := by
  cases b <;> norm_num [boolSignW]

private lemma ginibre_prod_add_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Finset ι) (a a' : ι → ℝ) (ε : ℝ) :
    (2 : ℝ) ^ Fintype.card ι * ((∏ i ∈ u, a i) + ε * (∏ i ∈ u, a' i)) =
      ∑ η : ι → Bool,
        (1 + ε * ∏ i ∈ u, boolSignW (η i)) * ∏ i ∈ u, (a i + boolSignW (η i) * a' i) := by
  induction u using Finset.induction_on generalizing ε with
  | empty =>
    simp only [Finset.prod_empty, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  | insert j u hj ih =>
    have ih1 := ih 1; have ihneg := ih (-1)
    have hsplit : ∀ η : ι → Bool,
        (1 + ε * ∏ i ∈ insert j u, boolSignW (η i)) *
          ∏ i ∈ insert j u, (a i + boolSignW (η i) * a' i) =
        ((a j + ε * (∏ i ∈ u, boolSignW (η i)) * a' j) *
            ∏ i ∈ u, (a i + boolSignW (η i) * a' i)) +
          boolSignW (η j) * ((a' j + ε * (∏ i ∈ u, boolSignW (η i)) * a j) *
            ∏ i ∈ u, (a i + boolSignW (η i) * a' i)) := fun η ↦ by
      rw [Finset.prod_insert hj, Finset.prod_insert hj]; cases η j <;> simp [boolSignW] <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hzero : (∑ η : ι → Bool, boolSignW (η j) *
        ((a' j + ε * (∏ i ∈ u, boolSignW (η i)) * a j) *
          ∏ i ∈ u, (a i + boolSignW (η i) * a' i))) = 0 := by
      let τ : (ι → Bool) → (ι → Bool) := fun η ↦ Function.update η j (!η j)
      have hτ_inv : Function.Involutive τ := fun η ↦ by ext i; by_cases hi : i = j <;> simp [τ, hi]
      have hflip : ∀ η : ι → Bool,
          boolSignW (τ η j) * ((a' j + ε * (∏ i ∈ u, boolSignW (τ η i)) * a j) *
            ∏ i ∈ u, (a i + boolSignW (τ η i) * a' i)) =
          -(boolSignW (η j) * ((a' j + ε * (∏ i ∈ u, boolSignW (η i)) * a j) *
            ∏ i ∈ u, (a i + boolSignW (η i) * a' i))) := fun η ↦ by
        have hp1 : (∏ i ∈ u, boolSignW (τ η i)) = ∏ i ∈ u, boolSignW (η i) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [τ, show i ≠ j from fun h ↦ hj (h ▸ hi)]
        have hp2 : (∏ i ∈ u, (a i + boolSignW (τ η i) * a' i)) =
            ∏ i ∈ u, (a i + boolSignW (η i) * a' i) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [τ, show i ≠ j from fun h ↦ hj (h ▸ hi)]
        rw [hp1, hp2]; simp only [τ, Function.update_self, boolSignW_not]; ring
      have hsum := Equiv.sum_comp hτ_inv.toPerm (fun η ↦ boolSignW (η j) *
        ((a' j + ε * (∏ i ∈ u, boolSignW (η i)) * a j) *
          ∏ i ∈ u, (a i + boolSignW (η i) * a' i)))
      have hsum' : (∑ η : ι → Bool, boolSignW (η j) *
          ((a' j + ε * (∏ i ∈ u, boolSignW (η i)) * a j) *
            ∏ i ∈ u, (a i + boolSignW (η i) * a' i))) =
          -∑ η : ι → Bool, boolSignW (η j) *
            ((a' j + ε * (∏ i ∈ u, boolSignW (η i)) * a j) *
              ∏ i ∈ u, (a i + boolSignW (η i) * a' i)) := by
        calc _ = ∑ η : ι → Bool, boolSignW (τ η j) *
              ((a' j + ε * (∏ i ∈ u, boolSignW (τ η i)) * a j) *
                ∏ i ∈ u, (a i + boolSignW (τ η i) * a' i)) := hsum.symm
          _ = _ := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun η _ ↦ hflip η
      linarith
    rw [hzero, add_zero]
    have hmain : (∑ η : ι → Bool, (a j + ε * (∏ i ∈ u, boolSignW (η i)) * a' j) *
          ∏ i ∈ u, (a i + boolSignW (η i) * a' i)) =
        (1 / 2 : ℝ) * a j * ((∑ η : ι → Bool,
            (1 + 1 * ∏ i ∈ u, boolSignW (η i)) * ∏ i ∈ u, (a i + boolSignW (η i) * a' i)) +
          (∑ η : ι → Bool,
            (1 + (-1) * ∏ i ∈ u, boolSignW (η i)) * ∏ i ∈ u, (a i + boolSignW (η i) * a' i))) +
        (1 / 2 : ℝ) * ε * a' j * ((∑ η : ι → Bool,
            (1 + 1 * ∏ i ∈ u, boolSignW (η i)) * ∏ i ∈ u, (a i + boolSignW (η i) * a' i)) -
          (∑ η : ι → Bool,
            (1 + (-1) * ∏ i ∈ u, boolSignW (η i)) * ∏ i ∈ u, (a i + boolSignW (η i) * a' i))) := by
      simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun η _ ↦ by ring
    rw [hmain, ← ih1, ← ihneg, Finset.prod_insert hj, Finset.prod_insert hj]; ring

private lemma bool_fin_prod_eq (d : ℕ) (τ : Fin d → Bool) (x y : ℝ) :
    (∏ k : Fin d, (x + boolSignW (τ k) * y)) =
      (x + y) ^ (Finset.univ.filter fun k : Fin d ↦ τ k = true).card *
        (x - y) ^ (Finset.univ.filter fun k : Fin d ↦ τ k = false).card := by
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin d ↦ τ k = true)
      (Finset.univ.filter fun k : Fin d ↦ τ k = false) := by
    rw [Finset.disjoint_filter]; intro k _ h1 h2; simp [h1] at h2
  have hunion : Finset.univ = (Finset.univ.filter fun k : Fin d ↦ τ k = true) ∪
      (Finset.univ.filter fun k : Fin d ↦ τ k = false) := by
    ext k; cases hk : τ k <;> simp [hk]
  nth_rw 1 [hunion, Finset.prod_union hdisj]
  have h1 : (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ τ k = true), (x + boolSignW (τ k) * y)) =
      (x + y) ^ (Finset.univ.filter fun k : Fin d ↦ τ k = true).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun k hk ↦ by
      simp [(Finset.mem_filter.1 hk).2, boolSignW]
  have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ τ k = false), (x + boolSignW (τ k) * y)) =
      (x - y) ^ (Finset.univ.filter fun k : Fin d ↦ τ k = false).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun k hk ↦ by
      simp [(Finset.mem_filter.1 hk).2, boolSignW, sub_eq_add_neg]
  rw [h1, h2]

private lemma integrable_1d_add_sub_pow {ν μ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hν : IsCompact ν.support) (hμ : IsCompact μ.support) (r s : ℕ) :
    Integrable (fun z : ℝ × ℝ ↦ (z.1 + z.2) ^ r * (z.1 - z.2) ^ s) (ν.prod μ) := by
  obtain ⟨R₁, hR₁, hbox₁⟩ := exists_Icc_compl_null_of_isCompact_support hν
  obtain ⟨R₂, hR₂, hbox₂⟩ := exists_Icc_compl_null_of_isCompact_support hμ
  let R := max R₁ R₂
  have hbox₁' : ν (Set.Icc (-R) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc
      (neg_le_neg (le_max_left R₁ R₂)) (le_max_left R₁ R₂))) hbox₁
  have hbox₂' : μ (Set.Icc (-R) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc
      (neg_le_neg (le_max_right R₁ R₂)) (le_max_right R₁ R₂))) hbox₂
  have hmeas : Measurable (fun z : ℝ × ℝ ↦ (z.1 + z.2) ^ r * (z.1 - z.2) ^ s) := by fun_prop
  refine Integrable.of_mem_Icc (-((2 * R) ^ r * (2 * R) ^ s)) ((2 * R) ^ r * (2 * R) ^ s)
    hmeas.aemeasurable ?_
  have hprod : ∀ᵐ z ∂(ν.prod μ), z ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)]
    filter_upwards [ae_iff.mpr hbox₁'] with x hx
    filter_upwards [ae_iff.mpr hbox₂'] with y hy
    exact ⟨hx, hy⟩
  filter_upwards [hprod] with z hz
  refine abs_le.mp ?_
  have hz1 : |z.1| ≤ R := abs_le.mpr hz.1
  have hz2 : |z.2| ≤ R := abs_le.mpr hz.2
  rw [abs_mul, abs_pow, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_add_le z.1 z.2).trans (by linarith)) r)
    (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub z.1 z.2).trans (by linarith)) s)
    (by positivity) (by positivity)

private lemma integrable_1d_pow_sum_prod {ν μ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hν : IsCompact ν.support) (hμ : IsCompact μ.support) {L : ℕ} (p : Fin L → ℕ)
    (δ : Fin L → ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ ∏ l : Fin L, (z.1 ^ p l + δ l * z.2 ^ p l)) (ν.prod μ) := by
  obtain ⟨R₁, hR₁, hbox₁⟩ := exists_Icc_compl_null_of_isCompact_support hν
  obtain ⟨R₂, hR₂, hbox₂⟩ := exists_Icc_compl_null_of_isCompact_support hμ
  let R := max R₁ R₂
  have hbox₁' : ν (Set.Icc (-R) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc
      (neg_le_neg (le_max_left R₁ R₂)) (le_max_left R₁ R₂))) hbox₁
  have hbox₂' : μ (Set.Icc (-R) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc
      (neg_le_neg (le_max_right R₁ R₂)) (le_max_right R₁ R₂))) hbox₂
  have hmeas : Measurable (fun z : ℝ × ℝ ↦ ∏ l : Fin L, (z.1 ^ p l + δ l * z.2 ^ p l)) := by
    fun_prop
  let B := ∏ l : Fin L, (R ^ p l + |δ l| * R ^ p l)
  refine Integrable.of_mem_Icc (-B) B hmeas.aemeasurable ?_
  have hprod : ∀ᵐ z ∂(ν.prod μ), z ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)]
    filter_upwards [ae_iff.mpr hbox₁'] with x hx
    filter_upwards [ae_iff.mpr hbox₂'] with y hy
    exact ⟨hx, hy⟩
  filter_upwards [hprod] with z hz
  refine abs_le.mp ?_
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ ?_
  have h1 : |z.1 ^ p l| ≤ R ^ p l := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hz.1) _
  have h2 : |δ l * z.2 ^ p l| ≤ |δ l| * R ^ p l := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hz.2) _)
      (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma wells_1d_prod_pow_nonneg {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hsupp : IsCompact ν.support) {c q a : ℝ} (hc : 0 < c) (hq : q = ν.real (Set.Ici c))
    (hq_pos : 0 < q) (ha_eq : a = c * Real.sqrt (q / 2)) {L : ℕ} (p : Fin L → ℕ)
    {δ : Fin L → ℝ} (hδ : ∀ l, δ l = 1 ∨ δ l = -1) :
    0 ≤ ∫ x, ∫ y, (∏ l : Fin L, (x ^ p l + δ l * y ^ p l))
      ∂(scaledRademacherMeasure a) ∂ν := by
  classical
  let μ := scaledRademacherMeasure a
  have hμ_supp : IsCompact μ.support := isCompact_support_scaledRademacherMeasure a
  let w : (l : Fin L) → (Fin (p l) → Bool) → ℝ := fun l τ ↦
    (1 / (2 : ℝ) ^ (p l)) * (1 + δ l * ∏ k : Fin (p l), boolSignW (τ k))
  let r : (l : Fin L) → (Fin (p l) → Bool) → ℕ := fun l τ ↦
    (Finset.univ.filter fun k : Fin (p l) ↦ τ k = true).card
  let s : (l : Fin L) → (Fin (p l) → Bool) → ℕ := fun l τ ↦
    (Finset.univ.filter fun k : Fin (p l) ↦ τ k = false).card
  have hw_nn : ∀ l τ, 0 ≤ w l τ := fun l τ ↦ by
    refine mul_nonneg (by positivity) ?_
    have hprod_bs : (∏ k : Fin (p l), boolSignW (τ k)) = 1 ∨
        (∏ k : Fin (p l), boolSignW (τ k)) = -1 := by
      refine Finset.prod_induction (fun k ↦ boolSignW (τ k)) (fun t ↦ t = 1 ∨ t = -1)
        ?_ (Or.inl rfl) fun k _ ↦ boolSignW_val _
      rintro u v (rfl | rfl) (rfl | rfl) <;> norm_num
    rcases hδ l with h1 | h1 <;> rcases hprod_bs with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hfactor : ∀ l (x y : ℝ), x ^ p l + δ l * y ^ p l =
      ∑ τ : Fin (p l) → Bool, w l τ * ((x + y) ^ r l τ * (x - y) ^ s l τ) := fun l x y ↦ by
    have hgin := ginibre_prod_add_mul_eq Finset.univ (fun _ : Fin (p l) ↦ x)
      (fun _ : Fin (p l) ↦ y) (δ l)
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ] at hgin
    have hpow : (2 : ℝ) ^ p l ≠ 0 := pow_ne_zero _ two_ne_zero
    calc x ^ p l + δ l * y ^ p l
        = (1 / (2 : ℝ) ^ p l) * ((2 : ℝ) ^ p l * (x ^ p l + δ l * y ^ p l)) := by field_simp
      _ = (1 / (2 : ℝ) ^ p l) * ∑ τ : Fin (p l) → Bool,
            (1 + δ l * ∏ k : Fin (p l), boolSignW (τ k)) *
              ∏ k : Fin (p l), (x + boolSignW (τ k) * y) := by rw [hgin]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [bool_fin_prod_eq (p l) τ x y]
        dsimp only [w, r, s]
        ring
  let W : ((l : Fin L) → (Fin (p l) → Bool)) → ℝ := fun Φ ↦ ∏ l : Fin L, w l (Φ l)
  let Rexp : ((l : Fin L) → (Fin (p l) → Bool)) → ℕ := fun Φ ↦ ∑ l : Fin L, r l (Φ l)
  let Sexp : ((l : Fin L) → (Fin (p l) → Bool)) → ℕ := fun Φ ↦ ∑ l : Fin L, s l (Φ l)
  have hexp : ∀ x y : ℝ, (∏ l : Fin L, (x ^ p l + δ l * y ^ p l)) =
      ∑ Φ : (l : Fin L) → (Fin (p l) → Bool),
        W Φ * ((x + y) ^ Rexp Φ * (x - y) ^ Sexp Φ) := fun x y ↦ by
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    simp only [W, Rexp, Sexp, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hterm_int : ∀ Φ : (l : Fin L) → (Fin (p l) → Bool),
      Integrable (fun z : ℝ × ℝ ↦ W Φ * ((z.1 + z.2) ^ Rexp Φ * (z.1 - z.2) ^ Sexp Φ))
        (ν.prod μ) := fun Φ ↦
    (integrable_1d_add_sub_pow hsupp hμ_supp (Rexp Φ) (Sexp Φ)).const_mul _
  have hfull : (∫ x, ∫ y, (∏ l : Fin L, (x ^ p l + δ l * y ^ p l)) ∂μ ∂ν) =
      ∑ Φ : (l : Fin L) → (Fin (p l) → Bool),
        W Φ * ∫ x, ∫ y, (x + y) ^ Rexp Φ * (x - y) ^ Sexp Φ ∂μ ∂ν := by
    have h_lhs_int := integrable_1d_pow_sum_prod hsupp hμ_supp p δ
    rw [← integral_prod _ h_lhs_int]
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun Φ _ ↦ hterm_int Φ]
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    rw [integral_prod _ (hterm_int Φ)]
    simp_rw [integral_const_mul]
  rw [hfull]
  refine Finset.sum_nonneg fun Φ _ ↦ mul_nonneg (Finset.prod_nonneg fun l _ ↦ hw_nn l (Φ l)) ?_
  exact wells_1d_kernel_nonneg hsupp hc hq hq_pos ha_eq (Rexp Φ) (Sexp Φ)

private lemma ae_mem_pi_Icc_of_isCompact {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] (hsupp : ∀ i, IsCompact (μ i).support) :
    ∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧
      ∀ᵐ x ∂Measure.pi μ, x ∈ Set.univ.pi (fun i ↦ Set.Icc (-r i) (r i)) := by
  classical
  choose r hr_nn hr_null using fun i ↦ exists_Icc_compl_null_of_isCompact_support (hsupp i)
  refine ⟨r, hr_nn, ?_⟩
  rw [ae_iff]
  have hsub : {x : ι → ℝ | ¬ x ∈ Set.univ.pi (fun i ↦ Set.Icc (-r i) (r i))} ⊆
      ⋃ i : ι, Set.univ.pi (fun j ↦ if j = i then (Set.Icc (-r i) (r i))ᶜ else Set.univ) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
    rcases hx with ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
    intro j; split_ifs with hji
    · subst hji; exact hi
    · trivial
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hr_null i])

private lemma ae_prod_mem_prod_box {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hν : ∀ᵐ y ∂ν, y ∈ t) :
    ∀ᵐ z ∂(μ.prod ν), z ∈ s ×ˢ t := by
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (hs.prod ht)]
  filter_upwards [hμ] with x hx; filter_upwards [hν] with y hy; exact ⟨hx, hy⟩

private lemma integrable_wells_dup_mul_add_pow {ι : Type*} [Countable ι] {μ₁ μ₂ : Measure (ι → ℝ)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {r₁ r₂ : ι → ℝ}
    (hr₁ : ∀ i, 0 ≤ r₁ i) (_hr₂ : ∀ i, 0 ≤ r₂ i)
    (hb₁ : ∀ᵐ x ∂μ₁, x ∈ Set.univ.pi (fun i ↦ Set.Icc (-r₁ i) (r₁ i)))
    (hb₂ : ∀ᵐ y ∂μ₂, y ∈ Set.univ.pi (fun i ↦ Set.Icc (-r₂ i) (r₂ i)))
    {L : ℕ} (s : Fin L → Finset ι) (p : Fin L → ι → ℕ) {ε : Fin L → ℝ}
    (hε : ∀ l, ε l = 1 ∨ ε l = -1) {H : (ι → ℝ) → ℝ} (hH : IsGKSMonomialConeFun H) (n : ℕ) :
    Integrable (fun z : (ι → ℝ) × (ι → ℝ) ↦
      (∏ l : Fin L, ((∏ i ∈ s l, z.1 i ^ p l i) + ε l * (∏ i ∈ s l, z.2 i ^ p l i))) *
        (H z.1 + H z.2) ^ n) (μ₁.prod μ₂) := by
  obtain ⟨CH₁, hCH₁⟩ := hH.bddOn_pi_Icc (-r₁) r₁
  obtain ⟨CH₂, hCH₂⟩ := hH.bddOn_pi_Icc (-r₂) r₂
  let R : ι → ℝ := fun i ↦ max (r₁ i) (r₂ i)
  have hmeas : Measurable (fun z : (ι → ℝ) × (ι → ℝ) ↦
      (∏ l : Fin L, ((∏ i ∈ s l, z.1 i ^ p l i) + ε l * (∏ i ∈ s l, z.2 i ^ p l i))) *
        (H z.1 + H z.2) ^ n) :=
    (Finset.measurable_prod Finset.univ fun l _ ↦
      (Finset.measurable_prod (s l) fun i _ ↦
        ((measurable_pi_apply i).comp measurable_fst).pow_const _).add
        ((Finset.measurable_prod (s l) fun i _ ↦
          ((measurable_pi_apply i).comp measurable_snd).pow_const _).const_mul (ε l))).mul
      (((hH.measurable.comp measurable_fst).add
        (hH.measurable.comp measurable_snd)).pow_const n)
  let B : ℝ := (∏ l : Fin L, 2 * ∏ i ∈ s l, R i ^ p l i) * (max CH₁ 0 + max CH₂ 0) ^ n
  refine Integrable.of_mem_Icc (-B) B hmeas.aemeasurable ?_
  filter_upwards [ae_prod_mem_prod_box (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hb₁ hb₂] with z hz
  refine abs_le.mp ?_
  have hprod_le :
      |∏ l : Fin L, ((∏ i ∈ s l, z.1 i ^ p l i) + ε l * (∏ i ∈ s l, z.2 i ^ p l i))| ≤
        ∏ l : Fin L, 2 * ∏ i ∈ s l, R i ^ p l i := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ ?_
    have hε_abs : |ε l| = 1 := by rcases hε l with h | h <;> simp [h]
    have h1 : |∏ i ∈ s l, z.1 i ^ p l i| ≤ ∏ i ∈ s l, R i ^ p l i := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_le.mpr (hz.1 i (Set.mem_univ i))).trans (le_max_left _ _)) _
    have h2 : |∏ i ∈ s l, z.2 i ^ p l i| ≤ ∏ i ∈ s l, R i ^ p l i := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_le.mpr (hz.2 i (Set.mem_univ i))).trans (le_max_right _ _)) _
    calc |(∏ i ∈ s l, z.1 i ^ p l i) + ε l * (∏ i ∈ s l, z.2 i ^ p l i)|
        ≤ |∏ i ∈ s l, z.1 i ^ p l i| + |ε l * (∏ i ∈ s l, z.2 i ^ p l i)| := abs_add_le _ _
      _ = |∏ i ∈ s l, z.1 i ^ p l i| + |∏ i ∈ s l, z.2 i ^ p l i| := by
          rw [abs_mul, hε_abs, one_mul]
      _ ≤ (∏ i ∈ s l, R i ^ p l i) + (∏ i ∈ s l, R i ^ p l i) := add_le_add h1 h2
      _ = 2 * ∏ i ∈ s l, R i ^ p l i := (two_mul _).symm
  have hH_le : |(H z.1 + H z.2) ^ n| ≤ (max CH₁ 0 + max CH₂ 0) ^ n := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le (H z.1) (H z.2)).trans
      (add_le_add ((hCH₁ z.1 hz.1).trans (le_max_left CH₁ 0))
        ((hCH₂ z.2 hz.2).trans (le_max_left CH₂ 0)))) n
  dsimp only [B]; rw [abs_mul]
  exact mul_le_mul hprod_le hH_le (abs_nonneg _) (Finset.prod_nonneg fun l _ ↦
    mul_nonneg zero_le_two (Finset.prod_nonneg fun i _ ↦
      pow_nonneg (le_trans (hr₁ i) (le_max_left _ _)) _))

private lemma wells_duplicate_prod_nonneg {ι : Type*} [Fintype ι] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [ν.IsNegInvariant] (hsupp : IsCompact ν.support)
    {c q a : ℝ} (hc : 0 < c) (hq : q = ν.real (Set.Ici c)) (hq_pos : 0 < q)
    (ha_eq : a = c * Real.sqrt (q / 2)) {L : ℕ} (s : Fin L → Finset ι) (p : Fin L → ι → ℕ)
    {ε : Fin L → ℝ} (hε : ∀ l, ε l = 1 ∨ ε l = -1) :
    0 ≤ ∫ x, ∫ y, (∏ l : Fin L, ((∏ i ∈ s l, x i ^ p l i) + ε l * (∏ i ∈ s l, y i ^ p l i)))
      ∂(Measure.pi (fun _ : ι ↦ scaledRademacherMeasure a)) ∂(Measure.pi (fun _ : ι ↦ ν)) := by
  classical
  let μ := scaledRademacherMeasure a
  let Pν := Measure.pi (fun _ : ι ↦ ν)
  let Pμ := Measure.pi (fun _ : ι ↦ μ)
  have hμ_supp : IsCompact μ.support := isCompact_support_scaledRademacherMeasure a
  let q_exp : Fin L → ι → ℕ := fun l i ↦ if i ∈ s l then p l i else 0
  have hpad : ∀ l (z : ι → ℝ), (∏ i ∈ s l, z i ^ p l i) = ∏ i : ι, z i ^ q_exp l i := fun l z ↦ by
    rw [← Finset.prod_subset (s l).subset_univ fun i _ hi ↦ by simp [q_exp, hi]]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [q_exp, hi]
  simp_rw [hpad]
  let w : Fin L → (ι → Bool) → ℝ := fun l η ↦
    (1 / (2 : ℝ) ^ Fintype.card ι) * (1 + ε l * ∏ i : ι, boolSignW (η i))
  have hgin : ∀ l (x y : ι → ℝ),
      (∏ i : ι, x i ^ q_exp l i) + ε l * (∏ i : ι, y i ^ q_exp l i) =
        ∑ η : ι → Bool, w l η *
          ∏ i : ι, (x i ^ q_exp l i + boolSignW (η i) * y i ^ q_exp l i) := fun l x y ↦ by
    have h := ginibre_prod_add_mul_eq Finset.univ (fun i ↦ x i ^ q_exp l i)
      (fun i ↦ y i ^ q_exp l i) (ε l)
    have hpow : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
    calc _ = (1 / (2 : ℝ) ^ Fintype.card ι) * ((2 : ℝ) ^ Fintype.card ι *
          ((∏ i : ι, x i ^ q_exp l i) + ε l * (∏ i : ι, y i ^ q_exp l i))) := by field_simp
      _ = (1 / (2 : ℝ) ^ Fintype.card ι) * ∑ η : ι → Bool,
          (1 + ε l * ∏ i : ι, boolSignW (η i)) *
            ∏ i : ι, (x i ^ q_exp l i + boolSignW (η i) * y i ^ q_exp l i) := by rw [h]
      _ = _ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun η _ ↦ by dsimp only [w]; ring
  let Ω : Finset (Fin L → ι → Bool) := Finset.univ
  let W : (Fin L → ι → Bool) → ℝ := fun φ ↦ ∏ l : Fin L, w l (φ l)
  have hexpand : ∀ x y : ι → ℝ,
      (∏ l : Fin L, ((∏ i : ι, x i ^ q_exp l i) + ε l * (∏ i : ι, y i ^ q_exp l i))) =
        ∑ φ ∈ Ω, W φ *
          ∏ i : ι, ∏ l : Fin L, (x i ^ q_exp l i + boolSignW (φ l i) * y i ^ q_exp l i) :=
    fun x y ↦ by
      simp_rw [hgin]; rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun φ _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_comm]
  obtain ⟨r₁, hr₁, hb₁⟩ := ae_mem_pi_Icc_of_isCompact (fun _ : ι ↦ hsupp)
  obtain ⟨r₂, hr₂, hb₂⟩ := ae_mem_pi_Icc_of_isCompact (fun _ : ι ↦ hμ_supp)
  let R : ι → ℝ := fun i ↦ max (r₁ i) (r₂ i)
  let M : ℝ := ∏ i : ι, ∏ l : Fin L, (2 * R i ^ q_exp l i)
  have hterm_prod_int : ∀ φ : Fin L → ι → Bool,
      Integrable (fun z : (ι → ℝ) × (ι → ℝ) ↦
        ∏ i : ι, ∏ l : Fin L, (z.1 i ^ q_exp l i + boolSignW (φ l i) * z.2 i ^ q_exp l i))
        (Pν.prod Pμ) := fun φ ↦ by
    have hmeas : Measurable (fun z : (ι → ℝ) × (ι → ℝ) ↦
        ∏ i : ι, ∏ l : Fin L, (z.1 i ^ q_exp l i + boolSignW (φ l i) * z.2 i ^ q_exp l i)) := by
      fun_prop
    refine Integrable.of_mem_Icc (-M) M hmeas.aemeasurable ?_
    filter_upwards [ae_prod_mem_prod_box (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hb₁ hb₂] with z hz
    refine abs_le.mp ?_; rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    rw [Finset.abs_prod]; refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ ?_
    have hbs : |boolSignW (φ l i)| = 1 := by rcases boolSignW_val (φ l i) with h | h <;> simp [h]
    have hz1 : |z.1 i ^ q_exp l i| ≤ R i ^ q_exp l i := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_le.mpr (hz.1 i (Set.mem_univ i))).trans (le_max_left _ _)) _
    have hz2 : |z.2 i ^ q_exp l i| ≤ R i ^ q_exp l i := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_le.mpr (hz.2 i (Set.mem_univ i))).trans (le_max_right _ _)) _
    calc |z.1 i ^ q_exp l i + boolSignW (φ l i) * z.2 i ^ q_exp l i|
        ≤ |z.1 i ^ q_exp l i| + |boolSignW (φ l i) * z.2 i ^ q_exp l i| := abs_add_le _ _
      _ = |z.1 i ^ q_exp l i| + |z.2 i ^ q_exp l i| := by rw [abs_mul, hbs, one_mul]
      _ ≤ R i ^ q_exp l i + R i ^ q_exp l i := add_le_add hz1 hz2
      _ = 2 * R i ^ q_exp l i := (two_mul _).symm
  have hterm_int : ∀ φ : Fin L → ι → Bool,
      Integrable (fun z : (ι → ℝ) × (ι → ℝ) ↦
        W φ * ∏ i : ι, ∏ l : Fin L, (z.1 i ^ q_exp l i + boolSignW (φ l i) * z.2 i ^ q_exp l i))
        (Pν.prod Pμ) := fun φ ↦ (hterm_prod_int φ).const_mul (W φ)
  have hsum_int :
      (∫ x, ∫ y, (∏ l : Fin L, ((∏ i : ι, x i ^ q_exp l i) +
          ε l * (∏ i : ι, y i ^ q_exp l i))) ∂Pμ ∂Pν) =
        ∑ φ ∈ Ω, W φ * ∏ i : ι, ∫ x_i, ∫ y_i,
          (∏ l : Fin L, (x_i ^ q_exp l i + boolSignW (φ l i) * y_i ^ q_exp l i)) ∂μ ∂ν := by
    simp_rw [hexpand]
    rw [← integral_prod _ (integrable_finsetSum Ω fun φ _ ↦ hterm_int φ),
      integral_finsetSum Ω fun φ _ ↦ hterm_int φ]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [integral_const_mul, integral_prod _ (hterm_prod_int φ)]; congr 1
    simp_rw [show ∀ x : ι → ℝ,
        (∫ y : ι → ℝ, ∏ i : ι, ∏ l : Fin L,
            (x i ^ q_exp l i + boolSignW (φ l i) * y i ^ q_exp l i) ∂Pμ) =
          ∏ i : ι, ∫ y_i : ℝ, ∏ l : Fin L,
            (x i ^ q_exp l i + boolSignW (φ l i) * y_i ^ q_exp l i) ∂μ
        from fun x ↦ integral_fintype_prod_eq_prod fun i y_i ↦
          ∏ l : Fin L, (x i ^ q_exp l i + boolSignW (φ l i) * y_i ^ q_exp l i)]
    exact integral_fintype_prod_eq_prod fun i x_i ↦ ∫ y_i : ℝ,
      ∏ l : Fin L, (x_i ^ q_exp l i + boolSignW (φ l i) * y_i ^ q_exp l i) ∂μ
  rw [hsum_int]
  refine Finset.sum_nonneg fun φ _ ↦ mul_nonneg ?_ (Finset.prod_nonneg fun i _ ↦ ?_)
  · refine Finset.prod_nonneg fun l _ ↦ mul_nonneg (by positivity) ?_
    have hprod_bs : (∏ i : ι, boolSignW (φ l i)) = 1 ∨ (∏ i : ι, boolSignW (φ l i)) = -1 := by
      refine Finset.prod_induction (fun i ↦ boolSignW (φ l i))
        (fun x ↦ x = 1 ∨ x = -1) ?_ (Or.inl rfl) fun i _ ↦ boolSignW_val _
      rintro u v (rfl | rfl) (rfl | rfl) <;> norm_num
    rcases hε l with h1 | h1 <;> rcases hprod_bs with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · exact wells_1d_prod_pow_nonneg hsupp hc hq hq_pos ha_eq (fun l ↦ q_exp l i)
      (fun l ↦ boolSignW_val (φ l i))

private lemma wells_duplicate_prod_mul_add_pow_nonneg {ι : Type*} [Fintype ι] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [ν.IsNegInvariant] (hsupp : IsCompact ν.support)
    {c q a : ℝ} (hc : 0 < c) (hq : q = ν.real (Set.Ici c)) (hq_pos : 0 < q)
    (ha_eq : a = c * Real.sqrt (q / 2)) {H : (ι → ℝ) → ℝ} (hH : IsGKSMonomialConeFun H)
    (n : ℕ) :
    ∀ {L : ℕ} (s : Fin L → Finset ι) (p : Fin L → ι → ℕ) {ε : Fin L → ℝ},
      (∀ l, ε l = 1 ∨ ε l = -1) →
      0 ≤ ∫ x, ∫ y,
        (∏ l : Fin L, ((∏ i ∈ s l, x i ^ p l i) + ε l * (∏ i ∈ s l, y i ^ p l i))) *
          (H x + H y) ^ n
        ∂(Measure.pi (fun _ : ι ↦ scaledRademacherMeasure a)) ∂(Measure.pi (fun _ : ι ↦ ν)) := by
  let μ := scaledRademacherMeasure a
  let Pν := Measure.pi (fun _ : ι ↦ ν)
  let Pμ := Measure.pi (fun _ : ι ↦ μ)
  have hμ_supp : IsCompact μ.support := isCompact_support_scaledRademacherMeasure a
  obtain ⟨r₁, hr₁, hb₁⟩ := ae_mem_pi_Icc_of_isCompact (fun _ : ι ↦ hsupp)
  obtain ⟨r₂, hr₂, hb₂⟩ := ae_mem_pi_Icc_of_isCompact (fun _ : ι ↦ hμ_supp)
  induction n with
  | zero =>
    intro L s p ε hε
    simpa only [pow_zero, mul_one] using
      wells_duplicate_prod_nonneg hsupp hc hq hq_pos ha_eq s p hε
  | succ n ih =>
    intro L s p ε hε
    have hH_cone : IsGKSMonomialConeFun H := hH
    obtain ⟨nH, wH, sH, pH, hwH, hreprH⟩ := hH
    let D : Fin L → (ι → ℝ) → (ι → ℝ) → ℝ := fun l x y ↦
      (∏ i ∈ s l, x i ^ p l i) + ε l * (∏ i ∈ s l, y i ^ p l i)
    let term : Fin nH → (ι → ℝ) → (ι → ℝ) → ℝ := fun k x y ↦
      wH k * ((∏ l : Fin L, D l x y) *
        ((∏ i ∈ sH k, x i ^ pH k i) + 1 * (∏ i ∈ sH k, y i ^ pH k i)) * (H x + H y) ^ n)
    have hexp : ∀ x y : ι → ℝ,
        (∏ l : Fin L, D l x y) * (H x + H y) ^ (n + 1) = ∑ k : Fin nH, term k x y := fun x y ↦ by
      have hH_sum : H x + H y = ∑ k : Fin nH,
          wH k * ((∏ i ∈ sH k, x i ^ pH k i) + 1 * (∏ i ∈ sH k, y i ^ pH k i)) := by
        rw [hreprH x, hreprH y, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [pow_succ, ← mul_assoc]; nth_rw 2 [hH_sum]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [term]; ring
    let s' : Fin nH → Fin (L + 1) → Finset ι := fun k ↦ Fin.snoc s (sH k)
    let p' : Fin nH → Fin (L + 1) → ι → ℕ := fun k ↦ Fin.snoc p (pH k)
    let ε' : Fin (L + 1) → ℝ := Fin.snoc ε 1
    have hε' : ∀ l, ε' l = 1 ∨ ε' l = -1 := fun l ↦ by
      induction l using Fin.lastCases with
      | last => exact Or.inl (by simp [ε'])
      | cast l => simpa [ε'] using hε l
    have hrew : ∀ k x y,
        (∏ l : Fin (L + 1),
            ((∏ i ∈ s' k l, x i ^ p' k l i) + ε' l * (∏ i ∈ s' k l, y i ^ p' k l i))) =
          (∏ l : Fin L, D l x y) *
            ((∏ i ∈ sH k, x i ^ pH k i) + 1 * (∏ i ∈ sH k, y i ^ pH k i)) := fun k x y ↦ by
      rw [Fin.prod_univ_castSucc]; simp only [s', p', ε', D, Fin.snoc_castSucc, Fin.snoc_last]
    have hterm_int : ∀ k : Fin nH,
        Integrable (fun z : (ι → ℝ) × (ι → ℝ) ↦ term k z.1 z.2) (Pν.prod Pμ) := fun k ↦ by
      simpa only [term, hrew] using (integrable_wells_dup_mul_add_pow hr₁ hr₂ hb₁ hb₂
        (s' k) (p' k) hε' hH_cone n).const_mul (wH k)
    change 0 ≤ ∫ x, ∫ y, (∏ l : Fin L, D l x y) * (H x + H y) ^ (n + 1) ∂Pμ ∂Pν
    simp_rw [hexp]
    rw [← integral_prod _ (integrable_finsetSum Finset.univ fun k _ ↦ hterm_int k),
      integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [integral_prod _ (hterm_int k)]; simp_rw [term, integral_const_mul]
    exact mul_nonneg (hwH k) (by simpa only [hrew] using ih (s' k) (p' k) hε')

private lemma wells_diff_mul_add_pow_nonneg {ι : Type*} [Fintype ι] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [ν.IsNegInvariant] (hsupp : IsCompact ν.support)
    {c q a : ℝ} (hc : 0 < c) (hq : q = ν.real (Set.Ici c)) (hq_pos : 0 < q)
    (ha_eq : a = c * Real.sqrt (q / 2))
    {H F : (ι → ℝ) → ℝ} (hH : IsGKSMonomialConeFun H) (hF : IsGKSMonomialConeFun F) (n : ℕ) :
    0 ≤ ∫ z : (ι → ℝ) × (ι → ℝ), (F z.1 - F z.2) * (H z.1 + H z.2) ^ n
      ∂((Measure.pi (fun _ : ι ↦ ν)).prod
        (Measure.pi (fun _ : ι ↦ scaledRademacherMeasure a))) := by
  let μ := scaledRademacherMeasure a
  let Pν := Measure.pi (fun _ : ι ↦ ν)
  let Pμ := Measure.pi (fun _ : ι ↦ μ)
  have hμ_supp : IsCompact μ.support := isCompact_support_scaledRademacherMeasure a
  obtain ⟨r₁, hr₁, hb₁⟩ := ae_mem_pi_Icc_of_isCompact (fun _ : ι ↦ hsupp)
  obtain ⟨r₂, hr₂, hb₂⟩ := ae_mem_pi_Icc_of_isCompact (fun _ : ι ↦ hμ_supp)
  obtain ⟨nF, wF, sF, pF, hwF, hreprF⟩ := hF
  let term : Fin nF → (ι → ℝ) → (ι → ℝ) → ℝ := fun k x y ↦
    wF k * (((∏ i ∈ sF k, x i ^ pF k i) + (-1) * (∏ i ∈ sF k, y i ^ pF k i)) * (H x + H y) ^ n)
  have hexp : ∀ z : (ι → ℝ) × (ι → ℝ),
      (F z.1 - F z.2) * (H z.1 + H z.2) ^ n = ∑ k : Fin nF, term k z.1 z.2 := fun z ↦ by
    rw [hreprF z.1, hreprF z.2, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [term]; ring
  let s1 : Fin nF → Fin 1 → Finset ι := fun k _ ↦ sF k
  let p1 : Fin nF → Fin 1 → ι → ℕ := fun k _ ↦ pF k
  have hrew1 : ∀ k (x y : ι → ℝ),
      (∏ l : Fin 1, ((∏ i ∈ s1 k l, x i ^ p1 k l i) +
        (-1 : ℝ) * (∏ i ∈ s1 k l, y i ^ p1 k l i))) =
        (∏ i ∈ sF k, x i ^ pF k i) + (-1) * (∏ i ∈ sF k, y i ^ pF k i) := fun k x y ↦ by
    dsimp only [s1, p1]; rw [Fin.prod_univ_one]
  have hterm_int : ∀ k : Fin nF,
      Integrable (fun z : (ι → ℝ) × (ι → ℝ) ↦ term k z.1 z.2) (Pν.prod Pμ) := fun k ↦ by
    simpa only [term, hrew1 k] using (integrable_wells_dup_mul_add_pow hr₁ hr₂ hb₁ hb₂
      (s1 k) (p1 k) (ε := fun _ ↦ -1) (fun _ ↦ Or.inr rfl) hH n).const_mul (wF k)
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [integral_prod _ (hterm_int k)]; simp_rw [term, integral_const_mul]
  exact mul_nonneg (hwF k) (by
    simpa only [hrew1 k] using wells_duplicate_prod_mul_add_pow_nonneg hsupp hc hq hq_pos ha_eq
      hH n (s1 k) (p1 k) (ε := fun _ ↦ -1) (fun _ ↦ Or.inr rfl))

private lemma tendsto_integral_mul_exp_series_prod {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure α} {Q : Measure β} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {A B : α × β → ℝ} (hA_meas : Measurable A) (hB_meas : Measurable B)
    {CA CB : ℝ} (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hbound : ∀ᵐ z ∂(P.prod Q), |A z| ≤ CA ∧ |B z| ≤ CB) :
    Tendsto (fun N ↦ ∫ z, A z * ∑ m ∈ Finset.range N, B z ^ m / (m.factorial : ℝ) ∂(P.prod Q))
      atTop (𝓝 (∫ z, A z * Real.exp (B z) ∂(P.prod Q))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ CA * Real.exp CB)
    (fun N ↦ (hA_meas.mul (Finset.measurable_sum (Finset.range N) fun m _ ↦
      (hB_meas.pow_const m).div_const _)).aestronglyMeasurable)
    (integrable_const _) (fun N ↦ ?_) (Filter.Eventually.of_forall fun z ↦
      (by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (B z) :
        HasSum (fun m : ℕ ↦ B z ^ m / (m.factorial : ℝ)) (Real.exp (B z))).tendsto_sum_nat.const_mul
        (A z))
  filter_upwards [hbound] with z hz; rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul hz.1 ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun m _ ↦ ?_).trans (Real.sum_le_exp_of_nonneg hCB N))) (abs_nonneg _) hCA
  rw [abs_div, abs_pow, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz.2 m) (by positivity)

private lemma integral_mul_exp_series_prod_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure α} {Q : Measure β} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {A B : α × β → ℝ} (hA_meas : Measurable A) (hB_meas : Measurable B)
    {CA CB : ℝ} (hCA : 0 ≤ CA) (_ : 0 ≤ CB)
    (hbound : ∀ᵐ z ∂(P.prod Q), |A z| ≤ CA ∧ |B z| ≤ CB) (N : ℕ) :
    (∫ z, A z * ∑ m ∈ Finset.range N, B z ^ m / (m.factorial : ℝ) ∂(P.prod Q)) =
      ∑ m ∈ Finset.range N, (m.factorial : ℝ)⁻¹ * ∫ z, A z * B z ^ m ∂(P.prod Q) := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum (Finset.range N) fun m _ ↦ by
    refine Integrable.of_mem_Icc (-(CA * (CB ^ m / (m.factorial : ℝ))))
      (CA * (CB ^ m / (m.factorial : ℝ)))
      (hA_meas.mul ((hB_meas.pow_const m).div_const _)).aemeasurable ?_
    filter_upwards [hbound] with z hz
    refine abs_le.mp ?_; rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
    exact mul_le_mul hz.1
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz.2 m) (by positivity))
      (by positivity) hCA]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [show (fun z ↦ A z * (B z ^ m / (m.factorial : ℝ))) =
      fun z ↦ (m.factorial : ℝ)⁻¹ * (A z * B z ^ m) from by ext z; ring, integral_const_mul]

private lemma integrable_mul_exp_of_monomial {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] (hsupp : ∀ i, IsCompact (μ i).support)
    {H F : (ι → ℝ) → ℝ} (hH : IsGKSMonomialConeFun H) (hF : IsGKSMonomialConeFun F) :
    Integrable (fun x ↦ F x * Real.exp (H x)) (Measure.pi μ) := by
  obtain ⟨r, _, hbox⟩ := ae_mem_pi_Icc_of_isCompact hsupp
  obtain ⟨CF, hCF⟩ := hF.bddOn_pi_Icc (-r) r; obtain ⟨CH, hCH⟩ := hH.bddOn_pi_Icc (-r) r
  refine Integrable.of_mem_Icc (-(max CF 0 * Real.exp (max CH 0)))
    (max CF 0 * Real.exp (max CH 0)) (hF.measurable.mul hH.measurable.exp).aemeasurable ?_
  filter_upwards [hbox] with x hx
  refine abs_le.mp ?_; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul ((hCF x hx).trans (le_max_left CF 0))
    (Real.exp_le_exp.mpr ((le_abs_self (H x)).trans ((hCH x hx).trans (le_max_left CH 0))))
    (Real.exp_pos _).le (le_max_right CF 0)

/-- **Wells' inequality**: for any symmetric, compactly supported Borel probability measure `ν` on
`ℝ` with `ν ≠ Measure.dirac 0`, there exists a scale `a > 0` (depending only on `ν`) such that
for every finite index type `ι` and any `H, F` in the monomial GKS cone, expectations under the
`ν`-product tilted measure dominate expectations under the `scaledRademacherMeasure a` tilted
measure. -/
theorem wells_gksTiltMeasure_ge {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hsupp : IsCompact ν.support) (hne : ν ≠ Measure.dirac 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ {ι : Type*} [Fintype ι] {H F : (ι → ℝ) → ℝ},
      IsGKSMonomialConeFun H → IsGKSMonomialConeFun F →
      ∫ y, F y ∂gksTiltMeasure (fun _ : ι ↦ scaledRademacherMeasure a) H ≤
        ∫ x, F x ∂gksTiltMeasure (fun _ : ι ↦ ν) H := by
  obtain ⟨c, hc, hIc_pos⟩ := exists_pos_Ici_of_ne_dirac_zero hne
  let q := ν.real (Set.Ici c)
  have hq_pos : 0 < q := ENNReal.toReal_pos hIc_pos.ne' (measure_ne_top ν _)
  let a := c * Real.sqrt (q / 2)
  have ha_pos : 0 < a := by positivity
  refine ⟨a, ha_pos, fun {ι} _ {H F} hH hF ↦ ?_⟩
  let μ := scaledRademacherMeasure a
  let Pν := Measure.pi (fun _ : ι ↦ ν)
  let Pμ := Measure.pi (fun _ : ι ↦ μ)
  have hμ_supp : IsCompact μ.support := isCompact_support_scaledRademacherMeasure a
  have hZν : 0 < ∫ x, Real.exp (H x) ∂Pν :=
    integral_exp_pos (hH.integrable_exp_of_isCompact_support fun _ ↦ hsupp)
  have hZμ : 0 < ∫ y, Real.exp (H y) ∂Pμ :=
    integral_exp_pos (hH.integrable_exp_of_isCompact_support fun _ ↦ hμ_supp)
  rw [integral_gksTiltMeasure, integral_gksTiltMeasure, div_le_div_iff₀ hZμ hZν]
  obtain ⟨r₁, _, hb₁⟩ := ae_mem_pi_Icc_of_isCompact (fun _ : ι ↦ hsupp)
  obtain ⟨r₂, _, hb₂⟩ := ae_mem_pi_Icc_of_isCompact (fun _ : ι ↦ hμ_supp)
  obtain ⟨CF₁, hCF₁⟩ := hF.bddOn_pi_Icc (-r₁) r₁
  obtain ⟨CF₂, hCF₂⟩ := hF.bddOn_pi_Icc (-r₂) r₂
  obtain ⟨CH₁, hCH₁⟩ := hH.bddOn_pi_Icc (-r₁) r₁
  obtain ⟨CH₂, hCH₂⟩ := hH.bddOn_pi_Icc (-r₂) r₂
  let A : (ι → ℝ) × (ι → ℝ) → ℝ := fun z ↦ F z.1 - F z.2
  let B : (ι → ℝ) × (ι → ℝ) → ℝ := fun z ↦ H z.1 + H z.2
  have hA : Measurable A :=
    (hF.measurable.comp measurable_fst).sub (hF.measurable.comp measurable_snd)
  have hB : Measurable B :=
    (hH.measurable.comp measurable_fst).add (hH.measurable.comp measurable_snd)
  have hbound : ∀ᵐ z ∂(Pν.prod Pμ),
      |A z| ≤ max CF₁ 0 + max CF₂ 0 ∧ |B z| ≤ max CH₁ 0 + max CH₂ 0 := by
    filter_upwards [ae_prod_mem_prod_box (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hb₁ hb₂] with z hz
    refine ⟨(abs_sub _ _).trans (add_le_add ((hCF₁ z.1 hz.1).trans (le_max_left _ _))
        ((hCF₂ z.2 hz.2).trans (le_max_left _ _))),
      (abs_add_le _ _).trans (add_le_add ((hCH₁ z.1 hz.1).trans (le_max_left _ _))
        ((hCH₂ z.2 hz.2).trans (le_max_left _ _)))⟩
  have hlim_nn : 0 ≤ ∫ z, (F z.1 - F z.2) * Real.exp (H z.1 + H z.2) ∂(Pν.prod Pμ) := by
    refine ge_of_tendsto (tendsto_integral_mul_exp_series_prod hA hB (by positivity) (by positivity)
      hbound) (Eventually.of_forall fun N ↦ ?_)
    rw [integral_mul_exp_series_prod_eq hA hB (by positivity) (by positivity) hbound N]
    exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity)
      (wells_diff_mul_add_pow_nonneg hsupp hc rfl hq_pos rfl hH hF n)
  have hFν_exp := integrable_mul_exp_of_monomial (fun _ ↦ hsupp) hH hF
  have hFμ_exp := integrable_mul_exp_of_monomial (fun _ ↦ hμ_supp) hH hF
  have hν_exp := hH.integrable_exp_of_isCompact_support (fun _ ↦ hsupp)
  have hμ_exp := hH.integrable_exp_of_isCompact_support (fun _ ↦ hμ_supp)
  have hsub : (fun z : (ι → ℝ) × (ι → ℝ) ↦ (F z.1 - F z.2) * Real.exp (H z.1 + H z.2)) =
      fun z ↦ (F z.1 * Real.exp (H z.1)) * Real.exp (H z.2) -
        Real.exp (H z.1) * (F z.2 * Real.exp (H z.2)) := by
    ext z; rw [Real.exp_add]; ring
  rw [hsub, integral_sub (hFν_exp.mul_prod hμ_exp) (hν_exp.mul_prod hFμ_exp),
    integral_prod_mul (fun x ↦ F x * Real.exp (H x)) (fun y ↦ Real.exp (H y)),
    integral_prod_mul (fun x ↦ Real.exp (H x)) (fun y ↦ F y * Real.exp (H y))] at hlim_nn
  linarith

/-- **Untilt base-measure version of Wells' inequality**: for any symmetric, compactly supported
probability measure `ν ≠ Measure.dirac 0` on `ℝ`, there exists `a > 0` such that expectations of
monomial GKS cone functions under `Measure.pi (fun _ ↦ ν)` dominate those under
`Measure.pi (fun _ ↦ scaledRademacherMeasure a)`. -/
theorem wells_pi_ge {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hsupp : IsCompact ν.support) (hne : ν ≠ Measure.dirac 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ},
      IsGKSMonomialConeFun F →
      ∫ y, F y ∂Measure.pi (fun _ : ι ↦ scaledRademacherMeasure a) ≤
        ∫ x, F x ∂Measure.pi (fun _ : ι ↦ ν) := by
  obtain ⟨a, ha, hwells⟩ := wells_gksTiltMeasure_ge hsupp hne
  refine ⟨a, ha, fun {ι} _ {F} hF ↦ ?_⟩
  have h0 : IsGKSMonomialConeFun (0 : (ι → ℝ) → ℝ) := isGKSMonomialConeFun_zero
  have h := hwells h0 hF
  simp only [gksTiltMeasure_def, Pi.zero_apply, Real.exp_zero, MeasureTheory.integral_const,
    probReal_univ, one_smul, div_one, ENNReal.ofReal_one] at h
  rwa [show (fun _ : ι → ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one, withDensity_one] at h

/-! ### 5. Concrete Intended-Domain Witness -/

/-- Concrete two-site witness for Wells' inequality: for the three-point symmetric probability
measure `ν = (1 / 2) δ_0 + (1 / 4) δ_2 + (1 / 4) δ_{-2}` (which is compactly supported and
distinct from `δ_0`), there exists `a > 0` such that the ferromagnetic correlation
`∫ x, x 0 * x 1` under `gksTiltMeasure (fun _ ↦ ν) (fun x ↦ x 0 * x 1)` dominates that under
`gksTiltMeasure (fun _ ↦ scaledRademacherMeasure a) (fun x ↦ x 0 * x 1)` (which is strictly
positive). -/
theorem wells_threePoint_twoSite_witness :
    let ν : Measure ℝ :=
      (1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac 2 +
        (1 / 4 : ℝ≥0) • Measure.dirac (-2)
    ∃ a : ℝ, 0 < a ∧
      0 < ∫ y, y 0 * y 1 ∂gksTiltMeasure (fun _ : Fin 2 ↦ scaledRademacherMeasure a)
        (fun x ↦ x 0 * x 1) ∧
      ∫ y, y 0 * y 1 ∂gksTiltMeasure (fun _ : Fin 2 ↦ scaledRademacherMeasure a)
          (fun x ↦ x 0 * x 1) ≤
        ∫ x, x 0 * x 1 ∂gksTiltMeasure (fun _ : Fin 2 ↦ ν) (fun x ↦ x 0 * x 1) := by
  let ν : Measure ℝ :=
    (1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac 2 +
      (1 / 4 : ℝ≥0) • Measure.dirac (-2)
  change ∃ a : ℝ, 0 < a ∧
    0 < ∫ y, y 0 * y 1 ∂gksTiltMeasure (fun _ : Fin 2 ↦ scaledRademacherMeasure a)
      (fun x ↦ x 0 * x 1) ∧
    ∫ y, y 0 * y 1 ∂gksTiltMeasure (fun _ : Fin 2 ↦ scaledRademacherMeasure a)
        (fun x ↦ x 0 * x 1) ≤
      ∫ x, x 0 * x 1 ∂gksTiltMeasure (fun _ : Fin 2 ↦ ν) (fun x ↦ x 0 * x 1)
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, ENNReal.smul_def,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    norm_cast
    norm_num⟩
  have hneg : ν.IsNegInvariant := ⟨by
    have hmap : ν.map (fun x : ℝ ↦ -x) = ν := by
      simp only [ν, Measure.map_add _ _ measurable_neg,
        Measure.map_smul _ measurable_neg.aemeasurable,
        Measure.map_dirac' measurable_neg, neg_zero, neg_neg]
      abel
    simpa [Measure.neg_def] using hmap⟩
  have hsupp : IsCompact ν.support := by
    refine ({(0 : ℝ), 2, -2} : Set ℝ).toFinite.isCompact.of_isClosed_subset
      Measure.isClosed_support ?_
    intro x hx
    by_contra hnx
    have hopen : IsOpen ({(0 : ℝ), 2, -2} : Set ℝ)ᶜ :=
      ({(0 : ℝ), 2, -2} : Set ℝ).toFinite.isClosed.isOpen_compl
    have hzero : ν ({(0 : ℝ), 2, -2} : Set ℝ)ᶜ = 0 := by
      simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ hopen.measurableSet]
      simp
    exact (Measure.notMem_support_iff_exists.mpr ⟨_, hopen.mem_nhds hnx, hzero⟩) hx
  have hne : ν ≠ Measure.dirac 0 := by
    intro h
    have h2 : ν {2} = 0 := by rw [h]; simp
    simp [ν] at h2
  obtain ⟨a, ha_pos, hwells⟩ := wells_gksTiltMeasure_ge hsupp hne
  have hcone : IsGKSMonomialConeFun (fun x : Fin 2 → ℝ ↦ x 0 * x 1) :=
    isGKSMonomialConeFun_mul (isGKSMonomialConeFun_proj 0) (isGKSMonomialConeFun_proj 1)
  refine ⟨a, ha_pos, ?_, hwells hcone hcone⟩
  let H : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
  have hres : ∫ y, H y ∂gksTiltMeasure (fun _ : Fin 2 ↦ scaledRademacherMeasure a) H =
      ∫ σ, (a * σ 0) * (a * σ 1) ∂gksTiltMeasure
        (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
        (fun σ ↦ (a * σ 0) * (a * σ 1)) :=
    integral_gksTiltMeasure_scaledRademacher a hcone.measurable hcone.measurable
  rw [show (fun y : Fin 2 → ℝ ↦ y 0 * y 1) = H from rfl, hres, integral_gksTiltMeasure]
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo fun _ ↦ ℝ
  let P := Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
  have hmp : MeasurePreserving e P
      (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) :=
    measurePreserving_piFinTwo _
  have hint_prod : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      Integrable f (TauCeti.Probability.rademacherMeasure.prod
        TauCeti.Probability.rademacherMeasure) := fun f hf ↦ by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    exact ⟨ae_of_all _ fun _ ↦ TauCeti.Probability.integrable_rademacherMeasure _,
      TauCeti.Probability.integrable_rademacherMeasure _⟩
  have hnum : (∫ σ, (a * σ 0) * (a * σ 1) * Real.exp ((a * σ 0) * (a * σ 1)) ∂P) =
      a ^ 2 * (Real.exp (a ^ 2) - Real.exp (-(a ^ 2))) / 2 := by
    rw [← hmp.symm.integral_comp']
    have heq : (fun p : ℝ × ℝ ↦
        (a * (e.symm p) 0) * (a * (e.symm p) 1) *
          Real.exp ((a * (e.symm p) 0) * (a * (e.symm p) 1))) =
        fun p : ℝ × ℝ ↦ (a * p.1) * (a * p.2) * Real.exp ((a * p.1) * (a * p.2)) := by
      ext p; simp [e]
    rw [heq, integral_prod_symm _ (hint_prod _ (by fun_prop))]
    simp_rw [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul]
    ring_nf
  have hden : (∫ σ, Real.exp ((a * σ 0) * (a * σ 1)) ∂P) =
      (Real.exp (a ^ 2) + Real.exp (-(a ^ 2))) / 2 := by
    rw [← hmp.symm.integral_comp']
    have heq : (fun p : ℝ × ℝ ↦ Real.exp ((a * (e.symm p) 0) * (a * (e.symm p) 1))) =
        fun p : ℝ × ℝ ↦ Real.exp ((a * p.1) * (a * p.2)) := by
      ext p; simp [e]
    rw [heq, integral_prod_symm _ (hint_prod _ (by fun_prop))]
    simp_rw [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul]
    ring_nf
  rw [hnum, hden]
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
  have hexp_lt : Real.exp (-(a ^ 2)) < Real.exp (a ^ 2) := Real.exp_lt_exp.mpr (by linarith)
  positivity

end WellsProof

end ProbabilityTheory
