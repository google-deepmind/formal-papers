module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Ginibre's GKS Correlation Inequalities for Real-Valued Symmetric Spins

This module develops Ginibre's Griffiths–Kelly–Sherman (GKS) correlation inequalities for
real-valued spin systems on finite product spaces `ι → ℝ` equipped with finite,
negation-invariant, compactly supported single-site measures `μ : ι → Measure ℝ`:

1. **Basic 1D GKS functions (`IsGKSBasicFun`)**: functions `f : ℝ → ℝ` that are nonnegative and
   monotone on `[0, ∞)` and either even or odd on `ℝ`. We establish Borel measurability (via
   `Set.OrdConnected.measurableSet` on `(0, ∞)`, `(-∞, 0)`, and `{0}`), boundedness on compact
   intervals (`bddOn_Icc`), and closure under nonnegative constants, `id`, nonnegative scalar
   multiplication, pointwise products, and natural powers.
2. **GKS cone functions (`IsGKSConeFun`)**: finite nonnegative linear combinations of finite
   coordinate products of `IsGKSBasicFun`s. We prove measurability, boundedness on compact product
   boxes (`bddOn_pi_Icc`), integrability of `F` and `Real.exp ∘ F` under `Measure.pi μ` when each
   `μ i` is finite with compact support, closure under algebraic operations, coordinate evaluation,
   projections, nonnegative linear combinations, and index re-indexing (`comp_reindex`).
3. **Ginibre's duplicate-variable inequalities (`gks_integral_nonneg`, `gks_integral_mul_ge`)**:
   by folding each symmetric 1D measure onto `[0, ∞)` via
   `μ₊ = μ|_{(0, ∞)} + (1/2) μ|_{\{0\}}`, expanding duplicate-variable product differences via
   Ginibre's algebraic identity, and splitting `[0, ∞) × [0, ∞)` across the diagonal, we prove
   `0 ≤ ∫ x, F x ∂Measure.pi μ` and
   `(∫ x, F x ∂Measure.pi μ) * (∫ x, G x ∂Measure.pi μ) ≤
     (Measure.pi μ).real Set.univ * ∫ x, F x * G x ∂Measure.pi μ`.
4. **Exponentially tilted Gibbs measures (`gksTiltMeasure`)**: normalizing `Measure.pi μ` by
   `∫ x, Real.exp (H x) ∂Measure.pi μ` yields a probability measure
   (`isProbabilityMeasure_gksTiltMeasure`) whenever each `μ i` is nonzero, satisfying GKS
   positivity (`gksTiltMeasure_expect_nonneg`), positive correlation
   (`gksTiltMeasure_expect_mul_ge`), cone-order monotonicity (`gksTiltMeasure_expect_mono`,
   `gksTiltMeasure_expect_mono_add`), and domination over the untitled base expectation
   (`gksTiltMeasure_expect_ge_base`).

## Main declarations

- `ProbabilityTheory.IsGKSBasicFun` (`_def`, `_iff`, `.nonneg_of_nonneg`, `.monotoneOn`,
  `.even_or_odd`, `.abs_eq`, `.measurable`, `.bddOn_Icc`, `_const`, `_id`, `_pow`, `_smul`, `_mul`).
- `ProbabilityTheory.IsGKSConeFun` (`_def`, `_iff`, `.measurable`, `.bddOn_pi_Icc`,
  `.integrable_of_isCompact_support`, `.integrable_exp_of_isCompact_support`, `_zero`, `_const`,
  `_smul`, `_add`, `_mul`, `_pow`, `_sum`, `_prod`, `_coord`, `_proj`, `_linearComb`,
  `.comp_reindex`).
- `ProbabilityTheory.gks_integral_nonneg`, `ProbabilityTheory.gks_integral_mul_ge`,
  `ProbabilityTheory.gks_integral_mul_ge_of_isProbabilityMeasure`.
- `ProbabilityTheory.gksTiltMeasure`, `ProbabilityTheory.gksTiltMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_gksTiltMeasure`,
  `ProbabilityTheory.integral_gksTiltMeasure`, `ProbabilityTheory.gksTiltMeasure_expect_nonneg`,
  `ProbabilityTheory.gksTiltMeasure_expect_mul_ge`, `ProbabilityTheory.gksTiltMeasure_expect_mono`,
  `ProbabilityTheory.gksTiltMeasure_expect_mono_add`,
  `ProbabilityTheory.gksTiltMeasure_expect_ge_base`,
  `ProbabilityTheory.gksTiltMeasure_expect_ge_pi`.
- `ProbabilityTheory.gks_realSpin_twoSite_witness`: nontrivial two-site ferromagnetic witness.

## References

* Tobias Schmidt, Mark Sellke, *On Anti-Confinement Estimates for Self-Repelling Random Walks*,
  arXiv:2602.14497 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. One-Dimensional Basic GKS Functions -/

section BasicFun

/-- A real function `f : ℝ → ℝ` is a **basic GKS function** if it is nonnegative and monotone on
`[0, ∞)` and either even or odd on `ℝ`. -/
def IsGKSBasicFun (f : ℝ → ℝ) : Prop :=
  (∀ x ≥ 0, 0 ≤ f x) ∧ MonotoneOn f (Set.Ici 0) ∧ (Function.Even f ∨ Function.Odd f)

/-- Definitional unfolding of `IsGKSBasicFun`. -/
theorem isGKSBasicFun_def (f : ℝ → ℝ) : IsGKSBasicFun f =
    ((∀ x ≥ 0, 0 ≤ f x) ∧ MonotoneOn f (Set.Ici 0) ∧ (Function.Even f ∨ Function.Odd f)) := rfl

/-- Characterization of `IsGKSBasicFun`. -/
@[simp, grind =]
theorem isGKSBasicFun_iff {f : ℝ → ℝ} : IsGKSBasicFun f ↔
    (∀ x ≥ 0, 0 ≤ f x) ∧ MonotoneOn f (Set.Ici 0) ∧ (Function.Even f ∨ Function.Odd f) := Iff.rfl

/-- A basic GKS function is nonnegative on `[0, ∞)`. -/
theorem IsGKSBasicFun.nonneg_of_nonneg {f : ℝ → ℝ} (hf : IsGKSBasicFun f) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := hf.1 x hx

/-- A basic GKS function is monotone on `[0, ∞)`. -/
theorem IsGKSBasicFun.monotoneOn {f : ℝ → ℝ} (hf : IsGKSBasicFun f) :
    MonotoneOn f (Set.Ici 0) := hf.2.1

/-- A basic GKS function is either even or odd. -/
theorem IsGKSBasicFun.even_or_odd {f : ℝ → ℝ} (hf : IsGKSBasicFun f) :
    Function.Even f ∨ Function.Odd f := hf.2.2

/-- For every basic GKS function `f` and every `x : ℝ`, `|f x| = f |x|`. -/
theorem IsGKSBasicFun.abs_eq {f : ℝ → ℝ} (hf : IsGKSBasicFun f) (x : ℝ) :
    |f x| = f |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (hf.nonneg_of_nonneg hx)]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    rw [abs_of_nonpos hx]
    rcases hf.even_or_odd with heven | hodd
    · rw [← heven x, abs_of_nonneg (hf.nonneg_of_nonneg hnx)]
    · have hfx : f x = -f (-x) := by linarith [hodd x]
      rw [hfx, abs_neg, abs_of_nonneg (hf.nonneg_of_nonneg hnx)]

private lemma abs_basic_le_of_abs_le {f : ℝ → ℝ} (hf : IsGKSBasicFun f) {R x : ℝ}
    (hR : 0 ≤ R) (hx : |x| ≤ R) : |f x| ≤ f R := by
  rw [hf.abs_eq]; exact hf.monotoneOn (abs_nonneg _) hR hx

/-- Every basic GKS function is Borel measurable, proved by decomposing sublevel sets across
`(0, ∞)`, `(-∞, 0)`, and `{0}` via `Set.OrdConnected.measurableSet`. -/
theorem IsGKSBasicFun.measurable {f : ℝ → ℝ} (hf : IsGKSBasicFun f) : Measurable f := by
  refine measurable_of_Iic fun c ↦ ?_
  have hcover : f ⁻¹' Set.Iic c =
      (f ⁻¹' Set.Iic c ∩ Set.Ioi 0) ∪ (f ⁻¹' Set.Iic c ∩ Set.Iio 0) ∪
        (f ⁻¹' Set.Iic c ∩ {0}) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
      Set.mem_Ioi, Set.mem_Iio, Set.mem_singleton_iff]
    rcases lt_trichotomy x 0 with hx | rfl | hx <;> tauto
  have hpos : (f ⁻¹' Set.Iic c ∩ Set.Ioi 0).OrdConnected := ⟨fun _ hx _ hy _ hz ↦
    ⟨(hf.monotoneOn (hx.2.trans_le hz.1).le hy.2.le hz.2).trans hy.1, hx.2.trans_le hz.1⟩⟩
  have hneg : (f ⁻¹' Set.Iic c ∩ Set.Iio 0).OrdConnected := ⟨fun x hx y hy z hz ↦ by
    have hz0 : z < 0 := hz.2.trans_lt hy.2
    refine ⟨?_, hz0⟩
    rcases hf.even_or_odd with heven | hodd
    · have hle : f z ≤ f x := by
        rw [← heven z, ← heven x]
        exact hf.monotoneOn (neg_nonneg.mpr hz0.le) (neg_nonneg.mpr hx.2.le) (neg_le_neg hz.1)
      exact hle.trans hx.1
    · have h1 : f (-y) ≤ f (-z) :=
        hf.monotoneOn (neg_nonneg.mpr hy.2.le) (neg_nonneg.mpr hz0.le) (neg_le_neg hz.2)
      have hy1 : f y ≤ c := hy.1; change f z ≤ c; linarith [hodd y, hodd z, hy1]⟩
  have hzero : (f ⁻¹' Set.Iic c ∩ {0}).OrdConnected := ⟨fun _ hx _ hy _ hz ↦ by
    obtain rfl : _ = 0 := hx.2; obtain rfl : _ = 0 := hy.2
    obtain rfl : _ = 0 := le_antisymm hz.2 hz.1; exact hx⟩
  rw [hcover]; exact (hpos.measurableSet.union hneg.measurableSet).union hzero.measurableSet

/-- Every basic GKS function is bounded on every closed interval `[a, b]`. -/
theorem IsGKSBasicFun.bddOn_Icc {f : ℝ → ℝ} (hf : IsGKSBasicFun f) (a b : ℝ) :
    ∃ C : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ C :=
  ⟨f (max |a| |b|), fun _ hx ↦ abs_basic_le_of_abs_le hf
    (le_trans (abs_nonneg a) (le_max_left |a| |b|))
    (abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
      by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩)⟩

/-- Any nonnegative constant function is a basic GKS function. -/
theorem isGKSBasicFun_const {c : ℝ} (hc : 0 ≤ c) : IsGKSBasicFun (fun _ : ℝ ↦ c) :=
  ⟨fun _ _ ↦ hc, monotoneOn_const, Or.inl fun _ ↦ rfl⟩

/-- The identity function `id : ℝ → ℝ` is a basic GKS function. -/
theorem isGKSBasicFun_id : IsGKSBasicFun id :=
  ⟨fun _ hx ↦ hx, monotoneOn_id, Or.inr fun _ ↦ rfl⟩

/-- Scaling a basic GKS function by a nonnegative constant preserves `IsGKSBasicFun`. -/
theorem isGKSBasicFun_smul {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ} (hf : IsGKSBasicFun f) :
    IsGKSBasicFun (fun x ↦ c * f x) :=
  ⟨fun _ hx ↦ mul_nonneg hc (hf.nonneg_of_nonneg hx),
    fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hf.monotoneOn hx hy hxy) hc,
    hf.even_or_odd.imp (fun he x ↦ by simp [he x]) (fun ho x ↦ by simp [ho x])⟩

/-- The pointwise product of two basic GKS functions is a basic GKS function. -/
theorem isGKSBasicFun_mul {f g : ℝ → ℝ} (hf : IsGKSBasicFun f) (hg : IsGKSBasicFun g) :
    IsGKSBasicFun (fun x ↦ f x * g x) := by
  refine ⟨fun _ hx ↦ mul_nonneg (hf.nonneg_of_nonneg hx) (hg.nonneg_of_nonneg hx),
    fun _ hx _ hy hxy ↦ mul_le_mul (hf.monotoneOn hx hy hxy) (hg.monotoneOn hx hy hxy)
      (hg.nonneg_of_nonneg hx) (hf.nonneg_of_nonneg hy), ?_⟩
  rcases hf.even_or_odd with hfe | hfo <;> rcases hg.even_or_odd with hge | hgo
  · exact Or.inl fun x ↦ by simp [hfe x, hge x]
  · exact Or.inr fun x ↦ by simp [hfe x, hgo x]
  · exact Or.inr fun x ↦ by simp [hfo x, hge x]
  · exact Or.inl fun x ↦ by simp [hfo x, hgo x]

/-- Every natural-number power of a basic GKS function is a basic GKS function. -/
theorem isGKSBasicFun_pow {f : ℝ → ℝ} (hf : IsGKSBasicFun f) (n : ℕ) :
    IsGKSBasicFun (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using isGKSBasicFun_const zero_le_one
  | succ n ih => simpa only [pow_succ] using isGKSBasicFun_mul ih hf

end BasicFun

/-! ### 2. Multivariate GKS Cone Functions -/

section ConeFun

/-- A function `F : (ι → ℝ) → ℝ` belongs to the **GKS cone** if it is a finite nonnegative
linear combination of finite coordinate products of basic 1D GKS functions. -/
def IsGKSConeFun {ι : Type*} (F : (ι → ℝ) → ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (s : Fin n → Finset ι) (f : Fin n → ι → ℝ → ℝ),
    (∀ k, 0 ≤ w k) ∧ (∀ k i, IsGKSBasicFun (f k i)) ∧
      ∀ x, F x = ∑ k, w k * ∏ i ∈ s k, f k i (x i)

/-- Definitional unfolding of `IsGKSConeFun`. -/
theorem isGKSConeFun_def {ι : Type*} (F : (ι → ℝ) → ℝ) : IsGKSConeFun F =
    (∃ (n : ℕ) (w : Fin n → ℝ) (s : Fin n → Finset ι) (f : Fin n → ι → ℝ → ℝ),
      (∀ k, 0 ≤ w k) ∧ (∀ k i, IsGKSBasicFun (f k i)) ∧
        ∀ x, F x = ∑ k, w k * ∏ i ∈ s k, f k i (x i)) := rfl

/-- Characterization of `IsGKSConeFun`. -/
@[simp, grind =]
theorem isGKSConeFun_iff {ι : Type*} {F : (ι → ℝ) → ℝ} : IsGKSConeFun F ↔
    ∃ (n : ℕ) (w : Fin n → ℝ) (s : Fin n → Finset ι) (f : Fin n → ι → ℝ → ℝ),
      (∀ k, 0 ≤ w k) ∧ (∀ k i, IsGKSBasicFun (f k i)) ∧
        ∀ x, F x = ∑ k, w k * ∏ i ∈ s k, f k i (x i) := Iff.rfl

/-- Every function in the GKS cone is Borel measurable on `ι → ℝ`. -/
theorem IsGKSConeFun.measurable {ι : Type*} {F : (ι → ℝ) → ℝ} (hF : IsGKSConeFun F) :
    Measurable F := by
  rcases hF with ⟨n, w, s, f, _, hf, hrepr⟩
  rw [show F = fun x ↦ ∑ k : Fin n, w k * ∏ i ∈ s k, f k i (x i) from funext hrepr]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.const_mul
    (Finset.measurable_prod (s k) fun i _ ↦ (hf k i).measurable.comp (measurable_pi_apply i)) (w k)

/-- Every function in the GKS cone is bounded on every compact coordinate box
`Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))`. -/
theorem IsGKSConeFun.bddOn_pi_Icc {ι : Type*} {F : (ι → ℝ) → ℝ} (hF : IsGKSConeFun F)
    (a b : ι → ℝ) :
    ∃ C : ℝ, ∀ x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)), |F x| ≤ C := by
  rcases hF with ⟨n, w, s, f, hw, hf, hrepr⟩
  choose C hC using fun k i ↦ (hf k i).bddOn_Icc (a i) (b i)
  refine ⟨∑ k : Fin n, w k * ∏ i ∈ s k, max (C k i) 0, fun x hx ↦ ?_⟩
  rw [hrepr x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hw k), Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    fun i _ ↦ (hC k i (x i) (hx i (Set.mem_univ i))).trans (le_max_left _ _)) (hw k)

private lemma exists_Icc_compl_eq_zero_of_isCompact_support {ν : Measure ℝ}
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

private lemma ae_mem_pi_Icc_of_isCompact_support {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, SigmaFinite (μ i)] (hsupp : ∀ i, IsCompact (μ i).support) :
    ∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧
      ∀ᵐ x ∂Measure.pi μ, x ∈ Set.univ.pi (fun i ↦ Set.Icc (-r i) (r i)) := by
  classical
  choose r hr_nn hr_null using fun i ↦ exists_Icc_compl_eq_zero_of_isCompact_support (hsupp i)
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

private lemma ae_prod_mem_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hν : ∀ᵐ y ∂ν, y ∈ t) :
    ∀ᵐ z ∂(μ.prod ν), z ∈ s ×ˢ t := by
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (hs.prod ht)]
  filter_upwards [hμ] with x hx; filter_upwards [hν] with y hy; exact ⟨hx, hy⟩

/-- Every function in the GKS cone is integrable with respect to `Measure.pi μ` whenever each
coordinate measure `μ i` is finite and compactly supported. -/
theorem IsGKSConeFun.integrable_of_isCompact_support {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {F : (ι → ℝ) → ℝ} (hF : IsGKSConeFun F) :
    Integrable F (Measure.pi μ) := by
  obtain ⟨r, _, hbox⟩ := ae_mem_pi_Icc_of_isCompact_support hsupp
  obtain ⟨C, hC⟩ := hF.bddOn_pi_Icc (-r) r
  exact Integrable.of_mem_Icc (-C) C hF.measurable.aemeasurable
    (by filter_upwards [hbox] with x hx; exact abs_le.mp (hC x hx))

/-- For every function `F` in the GKS cone, `Real.exp ∘ F` is integrable with respect to
`Measure.pi μ` whenever each coordinate measure `μ i` is finite and compactly supported. -/
theorem IsGKSConeFun.integrable_exp_of_isCompact_support {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {F : (ι → ℝ) → ℝ} (hF : IsGKSConeFun F) :
    Integrable (fun x ↦ Real.exp (F x)) (Measure.pi μ) := by
  obtain ⟨r, _, hbox⟩ := ae_mem_pi_Icc_of_isCompact_support hsupp
  obtain ⟨C, hC⟩ := hF.bddOn_pi_Icc (-r) r
  exact Integrable.of_mem_Icc (Real.exp (-C)) (Real.exp C) hF.measurable.exp.aemeasurable
    (by filter_upwards [hbox] with x hx
        exact ⟨Real.exp_le_exp.mpr (abs_le.mp (hC x hx)).1,
          Real.exp_le_exp.mpr (abs_le.mp (hC x hx)).2⟩)

/-- The zero function belongs to the GKS cone. -/
theorem isGKSConeFun_zero {ι : Type*} : IsGKSConeFun (fun _ : ι → ℝ ↦ (0 : ℝ)) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun _ ↦ by simp⟩

/-- Any nonnegative constant function belongs to the GKS cone. -/
theorem isGKSConeFun_const {ι : Type*} {c : ℝ} (hc : 0 ≤ c) :
    IsGKSConeFun (fun _ : ι → ℝ ↦ c) :=
  ⟨1, fun _ ↦ c, fun _ ↦ ∅, fun _ _ _ ↦ 1, fun _ ↦ hc,
    fun _ _ ↦ isGKSBasicFun_const zero_le_one, fun _ ↦ by simp⟩

/-- Scaling a GKS cone function by a nonnegative constant preserves `IsGKSConeFun`. -/
theorem isGKSConeFun_smul {ι : Type*} {c : ℝ} (hc : 0 ≤ c) {F : (ι → ℝ) → ℝ}
    (hF : IsGKSConeFun F) :
    IsGKSConeFun (fun x ↦ c * F x) := by
  rcases hF with ⟨n, w, s, f, hw, hf, hrepr⟩
  refine ⟨n, fun k ↦ c * w k, s, f, fun k ↦ mul_nonneg hc (hw k), hf, fun x ↦ ?_⟩
  dsimp only; rw [hrepr x, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The sum of two GKS cone functions belongs to the GKS cone. -/
theorem isGKSConeFun_add {ι : Type*} {F G : (ι → ℝ) → ℝ}
    (hF : IsGKSConeFun F) (hG : IsGKSConeFun G) :
    IsGKSConeFun (fun x ↦ F x + G x) := by
  rcases hF with ⟨n₁, w₁, s₁, f₁, hw₁, hf₁, hrepr₁⟩
  rcases hG with ⟨n₂, w₂, s₂, f₂, hw₂, hf₂, hrepr₂⟩
  refine ⟨n₁ + n₂, Fin.addCases w₁ w₂, Fin.addCases s₁ s₂, Fin.addCases f₁ f₂, ?_, ?_, fun x ↦ ?_⟩
  · intro k; cases k using Fin.addCases with
    | left k => simpa using hw₁ k
    | right k => simpa using hw₂ k
  · intro k i; cases k using Fin.addCases with
    | left k => simpa using hf₁ k i
    | right k => simpa using hf₂ k i
  · dsimp only; rw [hrepr₁ x, hrepr₂ x, Fin.sum_univ_add]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Any finite sum of GKS cone functions belongs to the GKS cone. -/
theorem isGKSConeFun_sum {ι κ : Type*} (t : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ j ∈ t, IsGKSConeFun (F j)) :
    IsGKSConeFun (fun x ↦ ∑ j ∈ t, F j x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isGKSConeFun_zero
  | insert a t ha ih =>
    simpa only [Finset.sum_insert ha] using isGKSConeFun_add (hF a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma isGKSConeFun_single_mul {ι : Type*} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (s₁ s₂ : Finset ι) {f₁ f₂ : ι → ℝ → ℝ}
    (hf₁ : ∀ i, IsGKSBasicFun (f₁ i)) (hf₂ : ∀ i, IsGKSBasicFun (f₂ i)) :
    IsGKSConeFun (fun x ↦ (w₁ * ∏ i ∈ s₁, f₁ i (x i)) * (w₂ * ∏ i ∈ s₂, f₂ i (x i))) := by
  classical
  let g : ι → ℝ → ℝ := fun i y ↦
    (if i ∈ s₁ then f₁ i y else 1) * (if i ∈ s₂ then f₂ i y else 1)
  have hg : ∀ i, IsGKSBasicFun (g i) := fun i ↦ isGKSBasicFun_mul
    (by split_ifs; exacts [hf₁ i, isGKSBasicFun_const zero_le_one])
    (by split_ifs; exacts [hf₂ i, isGKSBasicFun_const zero_le_one])
  refine ⟨1, fun _ ↦ w₁ * w₂, fun _ ↦ s₁ ∪ s₂, fun _ ↦ g,
    fun _ ↦ mul_nonneg hw₁ hw₂, fun _ ↦ hg, fun x ↦ ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, g,
    Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.union_inter_cancel_left,
    Finset.union_inter_cancel_right]
  ring

/-- The pointwise product of two GKS cone functions belongs to the GKS cone. -/
theorem isGKSConeFun_mul {ι : Type*} {F G : (ι → ℝ) → ℝ}
    (hF : IsGKSConeFun F) (hG : IsGKSConeFun G) :
    IsGKSConeFun (fun x ↦ F x * G x) := by
  rcases hF with ⟨n₁, w₁, s₁, f₁, hw₁, hf₁, hrepr₁⟩
  rcases hG with ⟨n₂, w₂, s₂, f₂, hw₂, hf₂, hrepr₂⟩
  rw [show (fun x ↦ F x * G x) = fun x ↦ ∑ k₁ : Fin n₁, ∑ k₂ : Fin n₂,
      (w₁ k₁ * ∏ i ∈ s₁ k₁, f₁ k₁ i (x i)) * (w₂ k₂ * ∏ i ∈ s₂ k₂, f₂ k₂ i (x i)) from by
    ext x; rw [hrepr₁ x, hrepr₂ x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.mul_sum _ _ _]
  exact isGKSConeFun_sum Finset.univ fun k₁ _ ↦ isGKSConeFun_sum Finset.univ fun k₂ _ ↦
    isGKSConeFun_single_mul (hw₁ k₁) (hw₂ k₂) (s₁ k₁) (s₂ k₂) (hf₁ k₁) (hf₂ k₂)

/-- Every natural-number power of a GKS cone function belongs to the GKS cone. -/
theorem isGKSConeFun_pow {ι : Type*} {F : (ι → ℝ) → ℝ} (hF : IsGKSConeFun F) (m : ℕ) :
    IsGKSConeFun (fun x ↦ F x ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using isGKSConeFun_const zero_le_one
  | succ m ih => simpa only [pow_succ] using isGKSConeFun_mul ih hF

/-- Any finite product of GKS cone functions belongs to the GKS cone. -/
theorem isGKSConeFun_prod {ι κ : Type*} (t : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ j ∈ t, IsGKSConeFun (F j)) :
    IsGKSConeFun (fun x ↦ ∏ j ∈ t, F j x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using isGKSConeFun_const zero_le_one
  | insert a t ha ih =>
    simpa only [Finset.prod_insert ha] using isGKSConeFun_mul (hF a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Composing a 1D basic GKS function with coordinate evaluation `x ↦ x i` yields a GKS cone
function. -/
theorem isGKSConeFun_coord {ι : Type*} (i : ι) {g : ℝ → ℝ} (hg : IsGKSBasicFun g) :
    IsGKSConeFun (fun x : ι → ℝ ↦ g (x i)) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ {i}, fun _ _ ↦ g, fun _ ↦ zero_le_one, fun _ _ ↦ hg, fun _ ↦ by simp⟩

/-- Every coordinate projection `x ↦ x i` belongs to the GKS cone. -/
theorem isGKSConeFun_proj {ι : Type*} (i : ι) :
    IsGKSConeFun (fun x : ι → ℝ ↦ x i) :=
  isGKSConeFun_coord i isGKSBasicFun_id

/-- Any finite nonnegative linear combination of GKS cone functions belongs to the GKS cone. -/
theorem isGKSConeFun_linearComb {ι κ : Type*} (t : Finset κ) {c : κ → ℝ}
    (hc : ∀ j ∈ t, 0 ≤ c j) {F : κ → (ι → ℝ) → ℝ} (hF : ∀ j ∈ t, IsGKSConeFun (F j)) :
    IsGKSConeFun (fun x ↦ ∑ j ∈ t, c j * F j x) :=
  isGKSConeFun_sum t fun j hj ↦ isGKSConeFun_smul (hc j hj) (hF j hj)

/-- Re-indexing coordinates along an equivalence `e : ι ≃ κ` preserves `IsGKSConeFun`. -/
theorem IsGKSConeFun.comp_reindex {ι κ : Type*} {F : (ι → ℝ) → ℝ} (hF : IsGKSConeFun F)
    (e : ι ≃ κ) :
    IsGKSConeFun (fun y : κ → ℝ ↦ F (y ∘ e)) := by
  rcases hF with ⟨n, w, s, f, hw, hf, hrepr⟩
  refine ⟨n, w, fun k ↦ (s k).map e.toEmbedding, fun k j ↦ f k (e.symm j), hw,
    fun k j ↦ hf k (e.symm j), fun y ↦ ?_⟩
  dsimp only; rw [hrepr (y ∘ e)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.prod_map]; exact congrArg (w k * ·) (Finset.prod_congr rfl fun i _ ↦ by simp)

end ConeFun

/-! ### 3. Ginibre's Duplicate-Variable Inequalities -/

section DuplicateInequality

private noncomputable def posHalfMeasure (ν : Measure ℝ) : Measure ℝ :=
  ν.restrict (Set.Ioi 0) + (ENNReal.ofReal (1 / 2)) • ν.restrict {0}

private instance instIsFiniteMeasurePosHalfMeasure (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (posHalfMeasure ν) := ⟨by
  rw [posHalfMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  exact ENNReal.add_lt_top.mpr
    ⟨measure_lt_top _ _, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩

private lemma posHalfMeasure_compl_Ici (ν : Measure ℝ) :
    posHalfMeasure ν (Set.Ici 0)ᶜ = 0 := by
  rw [Set.compl_Ici, posHalfMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    show Set.Iio (0 : ℝ) ∩ Set.Ioi 0 = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦
      not_lt_of_gt h.2 h.1,
    show Set.Iio (0 : ℝ) ∩ {0} = ∅ from by ext; simp]
  simp

private lemma posHalfMeasure_restrict_Ici (ν : Measure ℝ) :
    (posHalfMeasure ν).restrict (Set.Ici 0) = posHalfMeasure ν :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (posHalfMeasure_compl_Ici ν))

private lemma posHalfMeasure_Icc_compl_eq_zero (ν : Measure ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hν : ν (Set.Icc (-R) R)ᶜ = 0) :
    posHalfMeasure ν (Set.Icc 0 R)ᶜ = 0 := by
  have hcompl : (Set.Icc (0 : ℝ) R)ᶜ = Set.Iio 0 ∪ Set.Ioi R := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and, not_le]
    exact ⟨fun h ↦ (lt_or_ge x 0).imp_right h,
      fun h ↦ h.elim (fun hx h0 ↦ absurd (hx.trans_le h0) (lt_irrefl x)) fun hx _ ↦ hx⟩
  rw [hcompl]
  refine measure_union_null
    (measure_mono_null (fun x (hx : x < 0) ↦ not_le.mpr hx) (posHalfMeasure_compl_Ici ν)) ?_
  rw [posHalfMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi,
    measure_mono_null (fun x (hx : x ∈ Set.Ioi R ∩ Set.Ioi (0 : ℝ)) ↦ by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le]; intro _; exact hx.1) hν,
    show Set.Ioi R ∩ {(0 : ℝ)} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      by rcases hx with ⟨hx, rfl⟩; exact absurd hx (not_lt_of_ge hR)]
  simp

private lemma integral_eq_setIntegral_Ici_posHalfMeasure {ν : Measure ℝ}
    [ν.IsNegInvariant] {h : ℝ → ℝ} (hh : Integrable h ν) :
    ∫ x, h x ∂ν = ∫ x in Set.Ici 0, (h x + h (-x)) ∂(posHalfMeasure ν) := by
  have hh_neg : Integrable (fun x ↦ h (-x)) ν :=
    (⟨measurable_neg, ν.neg_eq_self⟩ : MeasurePreserving Neg.neg ν ν).integrable_comp_of_integrable
      hh
  have hIio : (∫ x in Set.Ioi (0 : ℝ), h (-x) ∂ν) = ∫ x in Set.Iio (0 : ℝ), h x ∂ν := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self (Set.indicator (Set.Iio 0) h) ν]
    congr 1 with x; by_cases hx : 0 < x <;> simp [hx]
  have hsplit_lhs : ∫ x, h x ∂ν =
      (∫ x in Set.Ioi (0 : ℝ), h x ∂ν) + (∫ x in {(0 : ℝ)}, h x ∂ν) +
        (∫ x in Set.Iio (0 : ℝ), h x ∂ν) := by
    rw [← setIntegral_univ, ← Set.Ici_union_Iio, setIntegral_union (Set.Ici_disjoint_Iio le_rfl)
      measurableSet_Iio hh.integrableOn hh.integrableOn,
      ← show Set.Ioi (0 : ℝ) ∪ {0} = Set.Ici 0 from by ext x; simp [le_iff_lt_or_eq, or_comm],
      setIntegral_union (Set.disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton 0) hh.integrableOn hh.integrableOn]
  have hrhs : ∫ x in Set.Ici 0, (h x + h (-x)) ∂(posHalfMeasure ν) =
      (∫ x in Set.Ioi (0 : ℝ), h x ∂ν) + (∫ x in Set.Ioi (0 : ℝ), h (-x) ∂ν) +
        (∫ x in {(0 : ℝ)}, h x ∂ν) := by
    have hadd_int : Integrable (fun x ↦ h x + h (-x)) ν := hh.add hh_neg
    have h0_eq : (∫ x in {(0 : ℝ)}, (h x + h (-x)) ∂ν) = ∫ x in {(0 : ℝ)}, (h x + h x) ∂ν :=
      setIntegral_congr_fun (measurableSet_singleton 0) fun x hx ↦ by rw [hx, neg_zero]
    rw [posHalfMeasure_restrict_Ici, posHalfMeasure, integral_add_measure hadd_int.integrableOn
        (hadd_int.integrableOn.smul_measure ENNReal.ofReal_lt_top.ne),
      integral_smul_measure, integral_add hh.integrableOn hh_neg.integrableOn, h0_eq,
      integral_add hh.integrableOn hh.integrableOn]
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]; ring
  rw [hsplit_lhs, hrhs, hIio]; ring

private lemma integrable_prod_basic_sum_1d_scaled {P₁ P₂ : Measure ℝ}
    [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    {L : ℕ} {ψ : Fin L → ℝ → ℝ} (hψ : ∀ l, IsGKSBasicFun (ψ l))
    {δ : Fin L → ℝ} (hδ : ∀ l, δ l = 1 ∨ δ l = -1)
    {R : ℝ} (hR : 0 ≤ R) (hP₁ : P₁ (Set.Icc (-R) R)ᶜ = 0) (hP₂ : P₂ (Set.Icc (-R) R)ᶜ = 0)
    {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    Integrable (fun p : ℝ × ℝ ↦ ∏ l : Fin L, (ψ l (a * p.1) + δ l * ψ l (b * p.2)))
      (P₁.prod P₂) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ∏ l : Fin L, (ψ l (a * p.1) + δ l * ψ l (b * p.2))) :=
    Finset.measurable_prod Finset.univ fun l _ ↦
      ((hψ l).measurable.comp (measurable_fst.const_mul a)).add
        (((hψ l).measurable.comp (measurable_snd.const_mul b)).const_mul (δ l))
  let B : ℝ := ∏ l : Fin L, 2 * ψ l R
  refine Integrable.of_mem_Icc (-B) B hmeas.aemeasurable ?_
  filter_upwards [ae_prod_mem_prod measurableSet_Icc measurableSet_Icc
    (ae_iff.mpr hP₁) (ae_iff.mpr hP₂)] with p hp
  refine abs_le.mp ?_; rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ ?_
  have hp1 : |a * p.1| ≤ R := by
    rw [abs_mul, show |a| = 1 from by rcases ha with rfl | rfl <;> simp, one_mul]
    exact abs_le.mpr hp.1
  have hp2 : |b * p.2| ≤ R := by
    rw [abs_mul, show |b| = 1 from by rcases hb with rfl | rfl <;> simp, one_mul]
    exact abs_le.mpr hp.2
  have hδ_abs : |δ l| = 1 := by rcases hδ l with h | h <;> simp [h]
  calc |ψ l (a * p.1) + δ l * ψ l (b * p.2)|
      ≤ |ψ l (a * p.1)| + |δ l * ψ l (b * p.2)| := abs_add_le _ _
    _ = |ψ l (a * p.1)| + |ψ l (b * p.2)| := by rw [abs_mul, hδ_abs, one_mul]
    _ ≤ ψ l R + ψ l R := add_le_add (abs_basic_le_of_abs_le (hψ l) hR hp1)
        (abs_basic_le_of_abs_le (hψ l) hR hp2)
    _ = 2 * ψ l R := (two_mul _).symm

private lemma integral_prod_posHalfMeasure_nonneg {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : IsCompact ν.support) {L : ℕ} {ψ : Fin L → ℝ → ℝ}
    (hψ : ∀ l, IsGKSBasicFun (ψ l)) {δ : Fin L → ℝ} (hδ : ∀ l, δ l = 1 ∨ δ l = -1) :
    0 ≤ ∫ p : ℝ × ℝ, (∏ l : Fin L, (ψ l p.1 + δ l * ψ l p.2))
      ∂((posHalfMeasure ν).prod (posHalfMeasure ν)) := by
  let νp := posHalfMeasure ν; let P := νp.prod νp
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ ∏ l : Fin L, (ψ l p.1 + δ l * ψ l p.2)
  change 0 ≤ ∫ p, Ψ p ∂P
  obtain ⟨R, hR_nn, hν_box⟩ := exists_Icc_compl_eq_zero_of_isCompact_support hsupp
  have hνp_sym : νp (Set.Icc (-R) R)ᶜ = 0 := measure_mono_null
    (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc (neg_nonpos.mpr hR_nn) le_rfl))
    (posHalfMeasure_Icc_compl_eq_zero ν hR_nn hν_box)
  have hΨ_int : Integrable Ψ P := by
    simpa only [Ψ, one_mul] using integrable_prod_basic_sum_1d_scaled hψ hδ hR_nn
      hνp_sym hνp_sym (Or.inl rfl) (Or.inl rfl)
  have hP_Ici : ∀ᵐ p ∂P, p ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
    ae_prod_mem_prod measurableSet_Ici measurableSet_Ici
      (ae_iff.mpr (posHalfMeasure_compl_Ici ν)) (ae_iff.mpr (posHalfMeasure_compl_Ici ν))
  let S : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Ici 0
  let S₁ : Set (ℝ × ℝ) := S ∩ {p | p.2 ≤ p.1}
  let S₂ : Set (ℝ × ℝ) := S ∩ {p | p.1 < p.2}
  let S₂' : Set (ℝ × ℝ) := S ∩ {p | p.2 < p.1}
  let D : Set (ℝ × ℝ) := S ∩ {p | p.1 = p.2}
  have hS_meas : MeasurableSet S := measurableSet_Ici.prod measurableSet_Ici
  have hS₂_meas : MeasurableSet S₂ := hS_meas.inter (measurableSet_lt measurable_fst measurable_snd)
  have hS₂'_meas : MeasurableSet S₂' :=
    hS_meas.inter (measurableSet_lt measurable_snd measurable_fst)
  have hD_meas : MeasurableSet D :=
    hS_meas.inter (measurableSet_eq_fun measurable_fst measurable_snd)
  have hS_eq : S = S₁ ∪ S₂ := by
    ext p; simp only [S, S₁, S₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hp ↦ (le_or_gt p.2 p.1).elim (fun h ↦ Or.inl ⟨hp, h⟩) (fun h ↦ Or.inr ⟨hp, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hS₁_eq : S₁ = S₂' ∪ D := by
    ext p; simp only [S₁, S₂', D, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hp, hle⟩ ↦
        (lt_or_eq_of_le hle).elim (fun h ↦ Or.inl ⟨hp, h⟩) (fun h ↦ Or.inr ⟨hp, h.symm⟩),
      fun h ↦ h.elim (fun ⟨hp, h⟩ ↦ ⟨hp, h.le⟩) (fun ⟨hp, h⟩ ↦ ⟨hp, h.ge⟩)⟩
  have hS₂_int : (∫ p in S₂, Ψ p ∂P) = ∫ p in S₂', Ψ (Prod.swap p) ∂P := by
    have hpre : Prod.swap ⁻¹' S₂ = S₂' := by
      ext p; simp only [Set.mem_preimage, Prod.fst_swap, Prod.snd_swap, S₂, S₂', S,
        Set.mem_inter_iff, Set.mem_prod, Set.mem_Ici, Set.mem_ofPred_eq]; tauto
    rw [← hpre, ← Measure.measurePreserving_swap.setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding Ψ S₂]
  have hΨ_swap : Integrable (fun p ↦ Ψ (Prod.swap p)) P :=
    (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hΨ_int
  have hS_disj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun p h1 h2 ↦
    absurd (lt_of_lt_of_le (h2.2 : p.1 < p.2) (h1.2 : p.2 ≤ p.1)) (lt_irrefl p.1)
  have hS₁_disj : Disjoint S₂' D := Set.disjoint_left.mpr fun p h1 h2 ↦
    ne_of_gt (h1.2 : p.2 < p.1) (h2.2 : p.1 = p.2)
  have hsplit : (∫ p, Ψ p ∂P) =
      (∫ p in S₂', (Ψ p + Ψ (Prod.swap p)) ∂P) + (∫ p in D, Ψ p ∂P) := by
    nth_rw 1 [← Measure.restrict_eq_self_of_ae_mem hP_Ici]; change (∫ p in S, Ψ p ∂P) = _
    rw [hS_eq, setIntegral_union hS_disj hS₂_meas hΨ_int.integrableOn hΨ_int.integrableOn,
      hS₁_eq, setIntegral_union hS₁_disj hD_meas hΨ_int.integrableOn hΨ_int.integrableOn,
      hS₂_int, integral_add hΨ_int.integrableOn hΨ_swap.integrableOn]; ring
  rw [hsplit]
  have hΨ_nn_S₁ : ∀ p ∈ S₁, 0 ≤ Ψ p := fun p hp ↦ Finset.prod_nonneg fun l _ ↦ by
    have hle : ψ l p.2 ≤ ψ l p.1 := (hψ l).monotoneOn hp.1.2 hp.1.1 hp.2
    have hnn : 0 ≤ ψ l p.2 := (hψ l).nonneg_of_nonneg hp.1.2
    rcases hδ l with h | h <;> rw [h] <;> linarith
  refine add_nonneg (setIntegral_nonneg hS₂'_meas fun p hp ↦ ?_)
    (setIntegral_nonneg hD_meas fun p hp ↦ hΨ_nn_S₁ p (hS₁_eq ▸ Or.inr hp))
  have hΨ_nn : 0 ≤ Ψ p := hΨ_nn_S₁ p (hS₁_eq ▸ Or.inl hp)
  have hswap_eq : Ψ (Prod.swap p) = (∏ l : Fin L, δ l) * Ψ p := by
    simp only [Ψ, Prod.fst_swap, Prod.snd_swap, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ ↦ by rcases hδ l with h | h <;> rw [h] <;> ring
  have hprod_δ : (∏ l : Fin L, δ l) = 1 ∨ (∏ l : Fin L, δ l) = -1 := by
    refine Finset.prod_induction δ (fun x ↦ x = 1 ∨ x = -1) ?_ (Or.inl rfl) fun l _ ↦ hδ l
    rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  rw [hswap_eq, ← one_add_mul]; rcases hprod_δ with h | h <;> rw [h] <;> nlinarith

private lemma integral_prod_symm_nonneg_1d {ν : Measure ℝ} [IsFiniteMeasure ν]
    [ν.IsNegInvariant] (hsupp : IsCompact ν.support) {L : ℕ} {ψ : Fin L → ℝ → ℝ}
    (hψ : ∀ l, IsGKSBasicFun (ψ l)) {η : Fin L → ℝ} (hη : ∀ l, η l = 1 ∨ η l = -1) :
    0 ≤ ∫ x, ∫ y, (∏ l : Fin L, (ψ l x + η l * ψ l y)) ∂ν ∂ν := by
  classical
  let νp := posHalfMeasure ν
  let Φ : ℝ × ℝ → ℝ := fun p ↦ ∏ l : Fin L, (ψ l p.1 + η l * ψ l p.2)
  change 0 ≤ ∫ x, ∫ y, Φ (x, y) ∂ν ∂ν
  obtain ⟨R, hR_nn, hν_box⟩ := exists_Icc_compl_eq_zero_of_isCompact_support hsupp
  have hνp_sym : νp (Set.Icc (-R) R)ᶜ = 0 := measure_mono_null
    (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc (neg_nonpos.mpr hR_nn) le_rfl))
    (posHalfMeasure_Icc_compl_eq_zero ν hR_nn hν_box)
  have hΦ_int_prod : Integrable Φ (ν.prod ν) := by
    simpa only [Φ, one_mul] using
      integrable_prod_basic_sum_1d_scaled hψ hη hR_nn hν_box hν_box (Or.inl rfl) (Or.inl rfl)
  have hstep1 : (∫ x, ∫ y, Φ (x, y) ∂ν ∂ν) = ∫ x, ∫ y, (Φ (x, y) + Φ (x, -y)) ∂νp ∂ν := by
    refine integral_congr_ae ?_; filter_upwards [hΦ_int_prod.prod_right_ae] with x hx
    rw [integral_eq_setIntegral_Ici_posHalfMeasure hx, posHalfMeasure_restrict_Ici]
  have h1 := integrable_prod_basic_sum_1d_scaled hψ hη hR_nn hν_box hνp_sym
    (Or.inl rfl) (Or.inl rfl)
  have h2 := integrable_prod_basic_sum_1d_scaled hψ hη hR_nn hν_box hνp_sym
    (Or.inl rfl) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at h1 h2
  have hΨ_int_prod : Integrable (fun p : ℝ × ℝ ↦ Φ p + Φ (p.1, -p.2)) (ν.prod νp) := h1.add h2
  have h11 := integrable_prod_basic_sum_1d_scaled hψ hη hR_nn hνp_sym hνp_sym
    (Or.inl rfl) (Or.inl rfl)
  have h1n := integrable_prod_basic_sum_1d_scaled hψ hη hR_nn hνp_sym hνp_sym
    (Or.inl rfl) (Or.inr rfl)
  have hn1 := integrable_prod_basic_sum_1d_scaled hψ hη hR_nn hνp_sym hνp_sym
    (Or.inr rfl) (Or.inl rfl)
  have hnn := integrable_prod_basic_sum_1d_scaled hψ hη hR_nn hνp_sym hνp_sym
    (Or.inr rfl) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at h11 h1n hn1 hnn
  have hint_all : Integrable
      (fun p : ℝ × ℝ ↦ Φ p + Φ (p.1, -p.2) + Φ (-p.1, p.2) + Φ (-p.1, -p.2)) (νp.prod νp) :=
    ((h11.add h1n).add hn1).add hnn
  have hstep2 : (∫ x, ∫ y, (Φ (x, y) + Φ (x, -y)) ∂νp ∂ν) =
      ∫ p : ℝ × ℝ,
        (Φ p + Φ (p.1, -p.2) + Φ (-p.1, p.2) + Φ (-p.1, -p.2)) ∂(νp.prod νp) := by
    rw [integral_integral_swap hΨ_int_prod]
    have hinner : (∫ y, ∫ x, (Φ (x, y) + Φ (x, -y)) ∂ν ∂νp) =
        ∫ y, ∫ x, (Φ (x, y) + Φ (x, -y) + Φ (-x, y) + Φ (-x, -y)) ∂νp ∂νp := by
      refine integral_congr_ae ?_; filter_upwards [hΨ_int_prod.prod_left_ae] with y hy
      rw [integral_eq_setIntegral_Ici_posHalfMeasure hy, posHalfMeasure_restrict_Ici]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [hinner, ← integral_prod_symm _ hint_all]
  let s : Fin L → ℝ := fun l ↦ if Function.Even (ψ l) then 1 else -1
  have hs_val : ∀ l, s l = 1 ∨ s l = -1 := fun l ↦ by
    dsimp only [s]; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
  have hs_neg : ∀ l z, ψ l (-z) = s l * ψ l z := fun l z ↦ by
    dsimp only [s]; split_ifs with heven
    · rw [heven z, one_mul]
    · have hodd : Function.Odd (ψ l) := (hψ l).even_or_odd.resolve_left heven; rw [hodd z]; ring
  have hpoint : ∀ p : ℝ × ℝ,
      Φ p + Φ (p.1, -p.2) + Φ (-p.1, p.2) + Φ (-p.1, -p.2) =
        (1 + ∏ l : Fin L, s l) *
          ((∏ l : Fin L, (ψ l p.1 + η l * ψ l p.2)) +
           (∏ l : Fin L, (ψ l p.1 + (η l * s l) * ψ l p.2))) := fun p ↦ by
    have h1' : Φ (p.1, -p.2) = ∏ l : Fin L, (ψ l p.1 + (η l * s l) * ψ l p.2) :=
      Finset.prod_congr rfl fun l _ ↦ by dsimp only [Φ]; rw [hs_neg l p.2]; ring
    have h2' : Φ (-p.1, p.2) =
        (∏ l : Fin L, s l) * (∏ l : Fin L, (ψ l p.1 + (η l * s l) * ψ l p.2)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ ↦ by
        dsimp only [Φ]; rw [hs_neg l p.1]; rcases hs_val l with h | h <;> rw [h] <;> ring
    have h3' : Φ (-p.1, -p.2) =
        (∏ l : Fin L, s l) * (∏ l : Fin L, (ψ l p.1 + η l * ψ l p.2)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ ↦ by
        dsimp only [Φ]; rw [hs_neg l p.1, hs_neg l p.2]; ring
    rw [h1', h2', h3']; dsimp only [Φ]; ring
  rw [hstep1, hstep2]; simp_rw [hpoint, integral_const_mul]
  have hpref : 0 ≤ 1 + ∏ l : Fin L, s l := by
    have hprod_s : (∏ l : Fin L, s l) = 1 ∨ (∏ l : Fin L, s l) = -1 := by
      refine Finset.prod_induction s (fun x ↦ x = 1 ∨ x = -1) ?_ (Or.inl rfl) fun l _ ↦ hs_val l
      rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
    rcases hprod_s with h | h <;> rw [h] <;> norm_num
  have hηs : ∀ l, η l * s l = 1 ∨ η l * s l = -1 := fun l ↦ by
    rcases hη l with h1 | h1 <;> rcases hs_val l with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hint2 := integrable_prod_basic_sum_1d_scaled hψ hηs hR_nn hνp_sym hνp_sym
    (Or.inl rfl) (Or.inl rfl)
  simp only [one_mul] at hint2
  rw [integral_add h11 hint2]
  exact mul_nonneg hpref (add_nonneg
    (integral_prod_posHalfMeasure_nonneg hsupp hψ hη)
    (integral_prod_posHalfMeasure_nonneg hsupp hψ hηs))

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private lemma boolSign_val (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]

private lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

private lemma ginibre_prod_add_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Finset ι) (a a' : ι → ℝ) (ε : ℝ) :
    (2 : ℝ) ^ Fintype.card ι * ((∏ i ∈ u, a i) + ε * (∏ i ∈ u, a' i)) =
      ∑ η : ι → Bool,
        (1 + ε * ∏ i ∈ u, boolSign (η i)) * ∏ i ∈ u, (a i + boolSign (η i) * a' i) := by
  induction u using Finset.induction_on generalizing ε with
  | empty =>
    simp only [Finset.prod_empty, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  | insert j u hj ih =>
    have ih1 := ih 1; have ihneg := ih (-1)
    have hsplit : ∀ η : ι → Bool,
        (1 + ε * ∏ i ∈ insert j u, boolSign (η i)) *
          ∏ i ∈ insert j u, (a i + boolSign (η i) * a' i) =
        ((a j + ε * (∏ i ∈ u, boolSign (η i)) * a' j) *
            ∏ i ∈ u, (a i + boolSign (η i) * a' i)) +
          boolSign (η j) * ((a' j + ε * (∏ i ∈ u, boolSign (η i)) * a j) *
            ∏ i ∈ u, (a i + boolSign (η i) * a' i)) := fun η ↦ by
      rw [Finset.prod_insert hj, Finset.prod_insert hj]; cases η j <;> simp [boolSign] <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hzero : (∑ η : ι → Bool, boolSign (η j) *
        ((a' j + ε * (∏ i ∈ u, boolSign (η i)) * a j) *
          ∏ i ∈ u, (a i + boolSign (η i) * a' i))) = 0 := by
      let τ : (ι → Bool) → (ι → Bool) := fun η ↦ Function.update η j (!η j)
      have hτ_inv : Function.Involutive τ := fun η ↦ by ext i; by_cases hi : i = j <;> simp [τ, hi]
      have hflip : ∀ η : ι → Bool,
          boolSign (τ η j) * ((a' j + ε * (∏ i ∈ u, boolSign (τ η i)) * a j) *
            ∏ i ∈ u, (a i + boolSign (τ η i) * a' i)) =
          -(boolSign (η j) * ((a' j + ε * (∏ i ∈ u, boolSign (η i)) * a j) *
            ∏ i ∈ u, (a i + boolSign (η i) * a' i))) := fun η ↦ by
        have hp1 : (∏ i ∈ u, boolSign (τ η i)) = ∏ i ∈ u, boolSign (η i) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [τ, show i ≠ j from fun h ↦ hj (h ▸ hi)]
        have hp2 : (∏ i ∈ u, (a i + boolSign (τ η i) * a' i)) =
            ∏ i ∈ u, (a i + boolSign (η i) * a' i) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [τ, show i ≠ j from fun h ↦ hj (h ▸ hi)]
        rw [hp1, hp2]; simp only [τ, Function.update_self, boolSign_not]; ring
      have hsum := Equiv.sum_comp hτ_inv.toPerm (fun η ↦ boolSign (η j) *
        ((a' j + ε * (∏ i ∈ u, boolSign (η i)) * a j) *
          ∏ i ∈ u, (a i + boolSign (η i) * a' i)))
      have hsum' : (∑ η : ι → Bool, boolSign (η j) *
          ((a' j + ε * (∏ i ∈ u, boolSign (η i)) * a j) *
            ∏ i ∈ u, (a i + boolSign (η i) * a' i))) =
          -∑ η : ι → Bool, boolSign (η j) *
            ((a' j + ε * (∏ i ∈ u, boolSign (η i)) * a j) *
              ∏ i ∈ u, (a i + boolSign (η i) * a' i)) := by
        calc _ = ∑ η : ι → Bool, boolSign (τ η j) *
              ((a' j + ε * (∏ i ∈ u, boolSign (τ η i)) * a j) *
                ∏ i ∈ u, (a i + boolSign (τ η i) * a' i)) := hsum.symm
          _ = _ := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun η _ ↦ hflip η
      linarith
    rw [hzero, add_zero]
    have hmain : (∑ η : ι → Bool, (a j + ε * (∏ i ∈ u, boolSign (η i)) * a' j) *
          ∏ i ∈ u, (a i + boolSign (η i) * a' i)) =
        (1 / 2 : ℝ) * a j * ((∑ η : ι → Bool,
            (1 + 1 * ∏ i ∈ u, boolSign (η i)) * ∏ i ∈ u, (a i + boolSign (η i) * a' i)) +
          (∑ η : ι → Bool,
            (1 + (-1) * ∏ i ∈ u, boolSign (η i)) * ∏ i ∈ u, (a i + boolSign (η i) * a' i))) +
        (1 / 2 : ℝ) * ε * a' j * ((∑ η : ι → Bool,
            (1 + 1 * ∏ i ∈ u, boolSign (η i)) * ∏ i ∈ u, (a i + boolSign (η i) * a' i)) -
          (∑ η : ι → Bool,
            (1 + (-1) * ∏ i ∈ u, boolSign (η i)) * ∏ i ∈ u, (a i + boolSign (η i) * a' i))) := by
      simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun η _ ↦ by ring
    rw [hmain, ← ih1, ← ihneg, Finset.prod_insert hj, Finset.prod_insert hj]; ring

private lemma abs_prod_basic_le {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    (hf : ∀ i, IsGKSBasicFun (f i)) {r x : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hx : x ∈ Set.univ.pi (fun i ↦ Set.Icc (-r i) (r i))) :
    |∏ i ∈ s, f i (x i)| ≤ ∏ i ∈ s, f i (r i) := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
    abs_basic_le_of_abs_le (hf i) (hr i) (abs_le.mpr (hx i (Set.mem_univ i)))

private lemma integrable_dupProd_mul_add_pow {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] (hsupp : ∀ i, IsCompact (μ i).support)
    {L : ℕ} (s : Fin L → Finset ι) (f : Fin L → ι → ℝ → ℝ)
    (hf : ∀ l i, IsGKSBasicFun (f l i)) {ε : Fin L → ℝ} (hε : ∀ l, ε l = 1 ∨ ε l = -1)
    {H : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) (n : ℕ) :
    Integrable (fun z : (ι → ℝ) × (ι → ℝ) ↦
      (∏ l : Fin L, ((∏ i ∈ s l, f l i (z.1 i)) + ε l * (∏ i ∈ s l, f l i (z.2 i)))) *
        (H z.1 + H z.2) ^ n) ((Measure.pi μ).prod (Measure.pi μ)) := by
  obtain ⟨r, hr_nn, hbox⟩ := ae_mem_pi_Icc_of_isCompact_support hsupp
  obtain ⟨CH, hCH⟩ := hH.bddOn_pi_Icc (-r) r
  have hmeas : Measurable (fun z : (ι → ℝ) × (ι → ℝ) ↦
      (∏ l : Fin L, ((∏ i ∈ s l, f l i (z.1 i)) + ε l * (∏ i ∈ s l, f l i (z.2 i)))) *
        (H z.1 + H z.2) ^ n) :=
    (Finset.measurable_prod Finset.univ fun l _ ↦
      (Finset.measurable_prod (s l) fun i _ ↦
        (hf l i).measurable.comp ((measurable_pi_apply i).comp measurable_fst)).add
        ((Finset.measurable_prod (s l) fun i _ ↦
          (hf l i).measurable.comp ((measurable_pi_apply i).comp measurable_snd)).const_mul
          (ε l))).mul
      (((hH.measurable.comp measurable_fst).add
        (hH.measurable.comp measurable_snd)).pow_const n)
  let B : ℝ := (∏ l : Fin L, 2 * ∏ i ∈ s l, f l i (r i)) * (2 * max CH 0) ^ n
  refine Integrable.of_mem_Icc (-B) B hmeas.aemeasurable ?_
  filter_upwards [ae_prod_mem_prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hbox hbox] with z hz
  refine abs_le.mp ?_
  have hprod_le :
      |∏ l : Fin L, ((∏ i ∈ s l, f l i (z.1 i)) + ε l * (∏ i ∈ s l, f l i (z.2 i)))| ≤
        ∏ l : Fin L, 2 * ∏ i ∈ s l, f l i (r i) := by
    rw [Finset.abs_prod]; refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ ?_
    have hε_abs : |ε l| = 1 := by rcases hε l with h | h <;> simp [h]
    calc |(∏ i ∈ s l, f l i (z.1 i)) + ε l * (∏ i ∈ s l, f l i (z.2 i))|
        ≤ |∏ i ∈ s l, f l i (z.1 i)| + |ε l * (∏ i ∈ s l, f l i (z.2 i))| := abs_add_le _ _
      _ = |∏ i ∈ s l, f l i (z.1 i)| + |∏ i ∈ s l, f l i (z.2 i)| := by
          rw [abs_mul, hε_abs, one_mul]
      _ ≤ (∏ i ∈ s l, f l i (r i)) + (∏ i ∈ s l, f l i (r i)) :=
          add_le_add (abs_prod_basic_le (hf l) hr_nn hz.1) (abs_prod_basic_le (hf l) hr_nn hz.2)
      _ = 2 * ∏ i ∈ s l, f l i (r i) := (two_mul _).symm
  have hH_le : |(H z.1 + H z.2) ^ n| ≤ (2 * max CH 0) ^ n := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg (H z.1 + H z.2)) ((abs_add_le (H z.1) (H z.2)).trans
      (by linarith [(hCH z.1 hz.1).trans (le_max_left CH 0),
        (hCH z.2 hz.2).trans (le_max_left CH 0)])) n
  dsimp only [B]; rw [abs_mul]
  exact mul_le_mul hprod_le hH_le (abs_nonneg _) (Finset.prod_nonneg fun l _ ↦
    mul_nonneg zero_le_two (Finset.prod_nonneg fun i _ ↦ (hf l i).nonneg_of_nonneg (hr_nn i)))

private lemma gks_duplicate_prod_nonneg {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {L : ℕ} (s : Fin L → Finset ι) (f : Fin L → ι → ℝ → ℝ)
    (hf : ∀ l i, IsGKSBasicFun (f l i)) {ε : Fin L → ℝ} (hε : ∀ l, ε l = 1 ∨ ε l = -1) :
    0 ≤ ∫ x, ∫ y,
      (∏ l : Fin L, ((∏ i ∈ s l, f l i (x i)) + ε l * (∏ i ∈ s l, f l i (y i))))
      ∂Measure.pi μ ∂Measure.pi μ := by
  classical
  let g : Fin L → ι → ℝ → ℝ := fun l i y ↦ if i ∈ s l then f l i y else 1
  have hg : ∀ l i, IsGKSBasicFun (g l i) := fun l i ↦ by
    dsimp only [g]; split_ifs; exacts [hf l i, isGKSBasicFun_const zero_le_one]
  have hpad : ∀ l (z : ι → ℝ), (∏ i ∈ s l, f l i (z i)) = ∏ i : ι, g l i (z i) := fun l z ↦ by
    dsimp only [g]; nth_rw 1 [← Finset.univ_inter (s l)]; rw [← Finset.prod_ite_mem]
  simp_rw [hpad]
  let w : Fin L → (ι → Bool) → ℝ := fun l η ↦
    (1 / (2 : ℝ) ^ Fintype.card ι) * (1 + ε l * ∏ i : ι, boolSign (η i))
  have hgin : ∀ l (x y : ι → ℝ),
      (∏ i : ι, g l i (x i)) + ε l * (∏ i : ι, g l i (y i)) =
        ∑ η : ι → Bool, w l η * ∏ i : ι, (g l i (x i) + boolSign (η i) * g l i (y i)) :=
    fun l x y ↦ by
      have h := ginibre_prod_add_mul_eq Finset.univ (fun i ↦ g l i (x i))
        (fun i ↦ g l i (y i)) (ε l)
      have hpow : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
      calc _ = (1 / (2 : ℝ) ^ Fintype.card ι) * ((2 : ℝ) ^ Fintype.card ι *
            ((∏ i : ι, g l i (x i)) + ε l * (∏ i : ι, g l i (y i)))) := by field_simp
        _ = (1 / (2 : ℝ) ^ Fintype.card ι) * ∑ η : ι → Bool,
            (1 + ε l * ∏ i : ι, boolSign (η i)) *
              ∏ i : ι, (g l i (x i) + boolSign (η i) * g l i (y i)) := by rw [h]
        _ = _ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun η _ ↦ by dsimp only [w]; ring
  let Ω : Finset (Fin L → ι → Bool) := Finset.univ
  let W : (Fin L → ι → Bool) → ℝ := fun p ↦ ∏ l : Fin L, w l (p l)
  have hexpand : ∀ x y : ι → ℝ,
      (∏ l : Fin L, ((∏ i : ι, g l i (x i)) + ε l * (∏ i : ι, g l i (y i)))) =
        ∑ p ∈ Ω, W p * ∏ i : ι, ∏ l : Fin L, (g l i (x i) + boolSign (p l i) * g l i (y i)) :=
    fun x y ↦ by
      simp_rw [hgin]; rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_comm]
  obtain ⟨r, hr_nn, hbox⟩ := ae_mem_pi_Icc_of_isCompact_support hsupp
  let M : ℝ := ∏ i : ι, ∏ l : Fin L, 2 * g l i (r i)
  have hterm_prod_int : ∀ p : Fin L → ι → Bool,
      Integrable (fun z : (ι → ℝ) × (ι → ℝ) ↦
        ∏ i : ι, ∏ l : Fin L, (g l i (z.1 i) + boolSign (p l i) * g l i (z.2 i)))
        ((Measure.pi μ).prod (Measure.pi μ)) := fun p ↦ by
    have hmeas : Measurable (fun z : (ι → ℝ) × (ι → ℝ) ↦
        ∏ i : ι, ∏ l : Fin L, (g l i (z.1 i) + boolSign (p l i) * g l i (z.2 i))) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ Finset.measurable_prod Finset.univ fun l _ ↦
        ((hg l i).measurable.comp ((measurable_pi_apply i).comp measurable_fst)).add
          (((hg l i).measurable.comp ((measurable_pi_apply i).comp measurable_snd)).const_mul _)
    refine Integrable.of_mem_Icc (-M) M hmeas.aemeasurable ?_
    filter_upwards [ae_prod_mem_prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hbox hbox] with z hz
    refine abs_le.mp ?_; rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    rw [Finset.abs_prod]; refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ ?_
    have hbs : |boolSign (p l i)| = 1 := by rcases boolSign_val (p l i) with h | h <;> simp [h]
    calc |g l i (z.1 i) + boolSign (p l i) * g l i (z.2 i)|
        ≤ |g l i (z.1 i)| + |boolSign (p l i) * g l i (z.2 i)| := abs_add_le _ _
      _ = |g l i (z.1 i)| + |g l i (z.2 i)| := by rw [abs_mul, hbs, one_mul]
      _ ≤ g l i (r i) + g l i (r i) := add_le_add
          (abs_basic_le_of_abs_le (hg l i) (hr_nn i) (abs_le.mpr (hz.1 i (Set.mem_univ i))))
          (abs_basic_le_of_abs_le (hg l i) (hr_nn i) (abs_le.mpr (hz.2 i (Set.mem_univ i))))
      _ = 2 * g l i (r i) := (two_mul _).symm
  have hterm_int : ∀ p : Fin L → ι → Bool,
      Integrable (fun z : (ι → ℝ) × (ι → ℝ) ↦
        W p * ∏ i : ι, ∏ l : Fin L, (g l i (z.1 i) + boolSign (p l i) * g l i (z.2 i)))
        ((Measure.pi μ).prod (Measure.pi μ)) := fun p ↦ (hterm_prod_int p).const_mul (W p)
  have hsum_int :
      (∫ x, ∫ y, (∏ l : Fin L, ((∏ i : ι, g l i (x i)) + ε l * (∏ i : ι, g l i (y i))))
          ∂Measure.pi μ ∂Measure.pi μ) =
        ∑ p ∈ Ω, W p * ∏ i : ι, ∫ x_i, ∫ y_i,
          (∏ l : Fin L, (g l i x_i + boolSign (p l i) * g l i y_i)) ∂(μ i) ∂(μ i) := by
    simp_rw [hexpand]
    rw [← integral_prod _ (integrable_finsetSum Ω fun p _ ↦ hterm_int p),
      integral_finsetSum Ω fun p _ ↦ hterm_int p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_const_mul, integral_prod _ (hterm_prod_int p)]; congr 1
    simp_rw [show ∀ x : ι → ℝ,
        (∫ y : ι → ℝ, ∏ i : ι, ∏ l : Fin L, (g l i (x i) + boolSign (p l i) * g l i (y i))
            ∂Measure.pi μ) =
          ∏ i : ι, ∫ y_i : ℝ, ∏ l : Fin L, (g l i (x i) + boolSign (p l i) * g l i y_i) ∂(μ i)
        from fun x ↦ integral_fintype_prod_eq_prod fun i y_i ↦
          ∏ l : Fin L, (g l i (x i) + boolSign (p l i) * g l i y_i)]
    exact integral_fintype_prod_eq_prod fun i x_i ↦ ∫ y_i : ℝ,
      ∏ l : Fin L, (g l i x_i + boolSign (p l i) * g l i y_i) ∂(μ i)
  rw [hsum_int]
  refine Finset.sum_nonneg fun p _ ↦ mul_nonneg ?_ (Finset.prod_nonneg fun i _ ↦ ?_)
  · refine Finset.prod_nonneg fun l _ ↦ mul_nonneg (by positivity) ?_
    have hprod_bs : (∏ i : ι, boolSign (p l i)) = 1 ∨ (∏ i : ι, boolSign (p l i)) = -1 := by
      refine Finset.prod_induction (fun i ↦ boolSign (p l i))
        (fun x ↦ x = 1 ∨ x = -1) ?_ (Or.inl rfl) fun i _ ↦ boolSign_val _
      rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
    rcases hε l with h1 | h1 <;> rcases hprod_bs with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · exact integral_prod_symm_nonneg_1d (hsupp i) (fun l ↦ hg l i) (fun l ↦ boolSign_val (p l i))

private lemma IsGKSBasicFun.integral_nonneg {ν : Measure ℝ} [ν.IsNegInvariant]
    {g : ℝ → ℝ} (hg : IsGKSBasicFun g) :
    0 ≤ ∫ x, g x ∂ν := by
  rcases hg.even_or_odd with heven | hodd
  · refine MeasureTheory.integral_nonneg fun x ↦ ?_
    rcases le_total 0 x with hx | hx
    · exact hg.nonneg_of_nonneg hx
    · rw [← heven x]; exact hg.nonneg_of_nonneg (neg_nonneg.mpr hx)
  · rw [MeasureTheory.integral_eq_zero_of_odd (ae_of_all _ hodd)]

/-- **First GKS inequality**: for a finite product `Measure.pi μ` of finite, negation-invariant,
compactly supported measures on `ℝ`, every function `F` in the GKS cone has nonnegative integral
`0 ≤ ∫ x, F x ∂Measure.pi μ`. -/
theorem gks_integral_nonneg {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {F : (ι → ℝ) → ℝ} (hF : IsGKSConeFun F) :
    0 ≤ ∫ x, F x ∂Measure.pi μ := by
  classical
  rcases hF with ⟨n, w, s, f, hw, hf, hrepr⟩
  have hterm_int : ∀ k : Fin n,
      Integrable (fun x : ι → ℝ ↦ w k * ∏ i ∈ s k, f k i (x i)) (Measure.pi μ) := fun k ↦
    (isGKSConeFun_smul (hw k) (isGKSConeFun_prod (s k) fun i _ ↦
      isGKSConeFun_coord i (hf k i))).integrable_of_isCompact_support hsupp
  rw [funext hrepr, integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [integral_const_mul]; refine mul_nonneg (hw k) ?_
  let g : ι → ℝ → ℝ := fun i y ↦ if i ∈ s k then f k i y else 1
  have hg : ∀ i, IsGKSBasicFun (g i) := fun i ↦ by
    dsimp only [g]; split_ifs; exacts [hf k i, isGKSBasicFun_const zero_le_one]
  have hpad : ∀ x : ι → ℝ, (∏ i ∈ s k, f k i (x i)) = ∏ i : ι, g i (x i) := fun x ↦ by
    dsimp only [g]; nth_rw 1 [← Finset.univ_inter (s k)]; rw [← Finset.prod_ite_mem]
  simp_rw [hpad, integral_fintype_prod_eq_prod]
  exact Finset.prod_nonneg fun i _ ↦ (hg i).integral_nonneg

private lemma gks_duplicate_prod_mul_add_pow_nonneg {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {H : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) (n : ℕ) :
    ∀ {L : ℕ} (s : Fin L → Finset ι) (f : Fin L → ι → ℝ → ℝ),
      (∀ l i, IsGKSBasicFun (f l i)) → ∀ {ε : Fin L → ℝ}, (∀ l, ε l = 1 ∨ ε l = -1) →
      0 ≤ ∫ x, ∫ y,
        (∏ l : Fin L, ((∏ i ∈ s l, f l i (x i)) + ε l * (∏ i ∈ s l, f l i (y i)))) *
          (H x + H y) ^ n
        ∂Measure.pi μ ∂Measure.pi μ := by
  induction n with
  | zero =>
    intro L s f hf ε hε
    simpa only [pow_zero, mul_one] using gks_duplicate_prod_nonneg hsupp s f hf hε
  | succ n ih =>
    intro L s f hf ε hε
    have hH_cone : IsGKSConeFun H := hH
    obtain ⟨nH, wH, sH, fH, hwH, hfH, hreprH⟩ := hH
    let P := Measure.pi μ
    let D : Fin L → (ι → ℝ) → (ι → ℝ) → ℝ := fun l x y ↦
      (∏ i ∈ s l, f l i (x i)) + ε l * (∏ i ∈ s l, f l i (y i))
    let term : Fin nH → (ι → ℝ) → (ι → ℝ) → ℝ := fun k x y ↦
      wH k * ((∏ l : Fin L, D l x y) *
        ((∏ i ∈ sH k, fH k i (x i)) + 1 * (∏ i ∈ sH k, fH k i (y i))) * (H x + H y) ^ n)
    have hexp : ∀ x y : ι → ℝ,
        (∏ l : Fin L, D l x y) * (H x + H y) ^ (n + 1) = ∑ k : Fin nH, term k x y := fun x y ↦ by
      have hH_sum : H x + H y = ∑ k : Fin nH,
          wH k * ((∏ i ∈ sH k, fH k i (x i)) + 1 * (∏ i ∈ sH k, fH k i (y i))) := by
        rw [hreprH x, hreprH y, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [pow_succ, ← mul_assoc]; nth_rw 2 [hH_sum]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [term]; ring
    let s' : Fin nH → Fin (L + 1) → Finset ι := fun k ↦ Fin.snoc s (sH k)
    let f' : Fin nH → Fin (L + 1) → ι → ℝ → ℝ := fun k ↦ Fin.snoc f (fH k)
    let ε' : Fin (L + 1) → ℝ := Fin.snoc ε 1
    have hf' : ∀ k l i, IsGKSBasicFun (f' k l i) := fun k l i ↦ by
      induction l using Fin.lastCases with
      | last => simpa [f'] using hfH k i
      | cast l => simpa [f'] using hf l i
    have hε' : ∀ l, ε' l = 1 ∨ ε' l = -1 := fun l ↦ by
      induction l using Fin.lastCases with
      | last => exact Or.inl (by simp [ε'])
      | cast l => simpa [ε'] using hε l
    have hrew : ∀ k x y,
        (∏ l : Fin (L + 1),
            ((∏ i ∈ s' k l, f' k l i (x i)) + ε' l * (∏ i ∈ s' k l, f' k l i (y i)))) =
          (∏ l : Fin L, D l x y) *
            ((∏ i ∈ sH k, fH k i (x i)) + 1 * (∏ i ∈ sH k, fH k i (y i))) := fun k x y ↦ by
      rw [Fin.prod_univ_castSucc]; simp only [s', f', ε', D, Fin.snoc_castSucc, Fin.snoc_last]
    have hterm_int : ∀ k : Fin nH,
        Integrable (fun z : (ι → ℝ) × (ι → ℝ) ↦ term k z.1 z.2) (P.prod P) := fun k ↦ by
      simpa only [term, hrew] using (integrable_dupProd_mul_add_pow hsupp (s' k) (f' k) (hf' k) hε'
        hH_cone n).const_mul (wH k)
    change 0 ≤ ∫ x, ∫ y, (∏ l : Fin L, D l x y) * (H x + H y) ^ (n + 1) ∂P ∂P
    simp_rw [hexp]
    rw [← integral_prod _ (integrable_finsetSum Finset.univ fun k _ ↦ hterm_int k),
      integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [integral_prod _ (hterm_int k)]; simp_rw [term, integral_const_mul]
    exact mul_nonneg (hwH k) (by simpa only [hrew] using ih (s' k) (f' k) (hf' k) hε')

private lemma gks_dup_diff_mul_add_pow_nonneg {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {H F G : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) (hF : IsGKSConeFun F) (hG : IsGKSConeFun G)
    (n : ℕ) :
    0 ≤ ∫ z : (ι → ℝ) × (ι → ℝ),
      (F z.1 - F z.2) * (G z.1 - G z.2) * (H z.1 + H z.2) ^ n
      ∂((Measure.pi μ).prod (Measure.pi μ)) := by
  obtain ⟨nF, wF, sF, fF, hwF, hfF, hreprF⟩ := hF
  obtain ⟨nG, wG, sG, fG, hwG, hfG, hreprG⟩ := hG
  let P := Measure.pi μ
  let term : Fin nF → Fin nG → (ι → ℝ) → (ι → ℝ) → ℝ := fun k₁ k₂ x y ↦
    (wF k₁ * wG k₂) *
      (((∏ i ∈ sF k₁, fF k₁ i (x i)) + (-1) * (∏ i ∈ sF k₁, fF k₁ i (y i))) *
       ((∏ i ∈ sG k₂, fG k₂ i (x i)) + (-1) * (∏ i ∈ sG k₂, fG k₂ i (y i))) * (H x + H y) ^ n)
  have hexp : ∀ z : (ι → ℝ) × (ι → ℝ),
      (F z.1 - F z.2) * (G z.1 - G z.2) * (H z.1 + H z.2) ^ n =
        ∑ k₁ : Fin nF, ∑ k₂ : Fin nG, term k₁ k₂ z.1 z.2 := fun z ↦ by
    rw [hreprF z.1, hreprF z.2, hreprG z.1, hreprG z.2]
    simp_rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun (k₁ : Fin nF) _ ↦
      Finset.sum_congr rfl fun (k₂ : Fin nG) _ ↦ by dsimp only [term]; ring
  let sPair : Fin nF → Fin nG → Fin 2 → Finset ι := fun k₁ k₂ ↦ ![sF k₁, sG k₂]
  let fPair : Fin nF → Fin nG → Fin 2 → ι → ℝ → ℝ := fun k₁ k₂ ↦ ![fF k₁, fG k₂]
  have hfPair : ∀ k₁ k₂ l i, IsGKSBasicFun (fPair k₁ k₂ l i) := fun k₁ k₂ l i ↦ by
    fin_cases l; exacts [hfF k₁ i, hfG k₂ i]
  have hrew2 : ∀ k₁ k₂ (x y : ι → ℝ),
      (∏ l : Fin 2, ((∏ i ∈ sPair k₁ k₂ l, fPair k₁ k₂ l i (x i)) +
        (-1 : ℝ) * (∏ i ∈ sPair k₁ k₂ l, fPair k₁ k₂ l i (y i)))) =
        ((∏ i ∈ sF k₁, fF k₁ i (x i)) + (-1) * (∏ i ∈ sF k₁, fF k₁ i (y i))) *
        ((∏ i ∈ sG k₂, fG k₂ i (x i)) + (-1) * (∏ i ∈ sG k₂, fG k₂ i (y i))) := fun k₁ k₂ x y ↦ by
    dsimp only [sPair, fPair]; rw [Fin.prod_univ_two]; rfl
  have hterm_int : ∀ k₁ k₂,
      Integrable (fun z : (ι → ℝ) × (ι → ℝ) ↦ term k₁ k₂ z.1 z.2) (P.prod P) := fun k₁ k₂ ↦ by
    simpa only [term, hrew2 k₁ k₂] using (integrable_dupProd_mul_add_pow hsupp (sPair k₁ k₂)
      (fPair k₁ k₂) (hfPair k₁ k₂) (ε := fun _ ↦ -1) (fun _ ↦ Or.inr rfl) hH n).const_mul
      (wF k₁ * wG k₂)
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun k₁ _ ↦
    integrable_finsetSum Finset.univ fun k₂ _ ↦ hterm_int k₁ k₂]
  refine Finset.sum_nonneg fun k₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k₂ _ ↦ hterm_int k₁ k₂]
  refine Finset.sum_nonneg fun k₂ _ ↦ ?_
  rw [integral_prod _ (hterm_int k₁ k₂)]; simp_rw [term, integral_const_mul]
  exact mul_nonneg (mul_nonneg (hwF k₁) (hwG k₂)) (by
    simpa only [hrew2 k₁ k₂] using gks_duplicate_prod_mul_add_pow_nonneg hsupp hH n
      (sPair k₁ k₂) (fPair k₁ k₂) (hfPair k₁ k₂) (ε := fun _ ↦ -1) (fun _ ↦ Or.inr rfl))

private lemma integrable_mul_exp_of_cone {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] (hsupp : ∀ i, IsCompact (μ i).support)
    {H F : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) (hF : IsGKSConeFun F) :
    Integrable (fun x ↦ F x * Real.exp (H x)) (Measure.pi μ) := by
  obtain ⟨r, _, hbox⟩ := ae_mem_pi_Icc_of_isCompact_support hsupp
  obtain ⟨CF, hCF⟩ := hF.bddOn_pi_Icc (-r) r; obtain ⟨CH, hCH⟩ := hH.bddOn_pi_Icc (-r) r
  refine Integrable.of_mem_Icc (-(max CF 0 * Real.exp (max CH 0)))
    (max CF 0 * Real.exp (max CH 0)) (hF.measurable.mul hH.measurable.exp).aemeasurable ?_
  filter_upwards [hbox] with x hx
  refine abs_le.mp ?_; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul ((hCF x hx).trans (le_max_left CF 0))
    (Real.exp_le_exp.mpr ((le_abs_self (H x)).trans ((hCH x hx).trans (le_max_left CH 0))))
    (Real.exp_pos _).le (le_max_right CF 0)

private lemma integral_dup_diff_mul_exp {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] (hsupp : ∀ i, IsCompact (μ i).support)
    {H F G : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) (hF : IsGKSConeFun F) (hG : IsGKSConeFun G) :
    (∫ z : (ι → ℝ) × (ι → ℝ),
        (F z.1 - F z.2) * (G z.1 - G z.2) * Real.exp (H z.1 + H z.2)
        ∂((Measure.pi μ).prod (Measure.pi μ))) =
      2 * ((∫ x, Real.exp (H x) ∂Measure.pi μ) *
          (∫ x, F x * G x * Real.exp (H x) ∂Measure.pi μ) -
        (∫ x, F x * Real.exp (H x) ∂Measure.pi μ) *
          (∫ x, G x * Real.exp (H x) ∂Measure.pi μ)) := by
  have hF_exp := integrable_mul_exp_of_cone hsupp hH hF
  have hG_exp := integrable_mul_exp_of_cone hsupp hH hG
  have hFG_exp := integrable_mul_exp_of_cone hsupp hH (isGKSConeFun_mul hF hG)
  have h_exp : Integrable (fun x ↦ Real.exp (H x)) (Measure.pi μ) :=
    hH.integrable_exp_of_isCompact_support hsupp
  let f1 : (ι → ℝ) × (ι → ℝ) → ℝ := fun z ↦ F z.1 * G z.1 * Real.exp (H z.1) * Real.exp (H z.2)
  let f2 : (ι → ℝ) × (ι → ℝ) → ℝ := fun z ↦ Real.exp (H z.1) * (F z.2 * G z.2 * Real.exp (H z.2))
  let f3 : (ι → ℝ) × (ι → ℝ) → ℝ := fun z ↦ F z.1 * Real.exp (H z.1) * (G z.2 * Real.exp (H z.2))
  let f4 : (ι → ℝ) × (ι → ℝ) → ℝ := fun z ↦ G z.1 * Real.exp (H z.1) * (F z.2 * Real.exp (H z.2))
  have j1 : Integrable f1 ((Measure.pi μ).prod (Measure.pi μ)) := hFG_exp.mul_prod h_exp
  have j2 : Integrable f2 ((Measure.pi μ).prod (Measure.pi μ)) := h_exp.mul_prod hFG_exp
  have j3 : Integrable f3 ((Measure.pi μ).prod (Measure.pi μ)) := hF_exp.mul_prod hG_exp
  have j4 : Integrable f4 ((Measure.pi μ).prod (Measure.pi μ)) := hG_exp.mul_prod hF_exp
  have j12 : Integrable (fun z ↦ f1 z + f2 z) ((Measure.pi μ).prod (Measure.pi μ)) := j1.add j2
  have j123 : Integrable (fun z ↦ f1 z + f2 z - f3 z) ((Measure.pi μ).prod (Measure.pi μ)) :=
    j12.sub j3
  have hsub1 : (fun z : (ι → ℝ) × (ι → ℝ) ↦
      (F z.1 - F z.2) * (G z.1 - G z.2) * Real.exp (H z.1 + H z.2)) =
      fun z ↦ f1 z + f2 z - f3 z - f4 z := by
    ext z; dsimp only [f1, f2, f3, f4]; rw [Real.exp_add]; ring
  rw [hsub1, integral_sub j123 j4, integral_sub j12 j3, integral_add j1 j2]
  simp only [f1, f2, f3, f4,
    integral_prod_mul (fun x ↦ F x * G x * Real.exp (H x)) (fun y ↦ Real.exp (H y)),
    integral_prod_mul (fun x ↦ Real.exp (H x)) (fun y ↦ F y * G y * Real.exp (H y)),
    integral_prod_mul (fun x ↦ F x * Real.exp (H x)) (fun y ↦ G y * Real.exp (H y)),
    integral_prod_mul (fun x ↦ G x * Real.exp (H x)) (fun y ↦ F y * Real.exp (H y))]
  ring

/-- **Second GKS inequality (duplicate-variable inequality)**: for a finite product `Measure.pi μ`
of finite, negation-invariant, compactly supported measures on `ℝ` and any two functions `F, G` in
the GKS cone,
`(∫ x, F x ∂Measure.pi μ) * (∫ x, G x ∂Measure.pi μ) ≤
  (Measure.pi μ).real Set.univ * ∫ x, F x * G x ∂Measure.pi μ`. -/
theorem gks_integral_mul_ge {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {F G : (ι → ℝ) → ℝ} (hF : IsGKSConeFun F) (hG : IsGKSConeFun G) :
    (∫ x, F x ∂Measure.pi μ) * (∫ x, G x ∂Measure.pi μ) ≤
      (Measure.pi μ).real Set.univ * ∫ x, F x * G x ∂Measure.pi μ := by
  have hnn := gks_dup_diff_mul_add_pow_nonneg hsupp (isGKSConeFun_zero (ι := ι)) hF hG 0
  have heq := integral_dup_diff_mul_exp hsupp (isGKSConeFun_zero (ι := ι)) hF hG
  simp only [pow_zero, mul_one] at hnn
  simp only [add_zero, Real.exp_zero, mul_one, MeasureTheory.integral_const, smul_eq_mul,
    mul_comm ((Measure.pi μ).real Set.univ)] at heq
  linarith

/-- **Second GKS inequality for probability product measures**: when each `μ i` is a probability
measure, `(∫ x, F x ∂Measure.pi μ) * (∫ x, G x ∂Measure.pi μ) ≤ ∫ x, F x * G x ∂Measure.pi μ`. -/
theorem gks_integral_mul_ge_of_isProbabilityMeasure {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {F G : (ι → ℝ) → ℝ} (hF : IsGKSConeFun F) (hG : IsGKSConeFun G) :
    (∫ x, F x ∂Measure.pi μ) * (∫ x, G x ∂Measure.pi μ) ≤
      ∫ x, F x * G x ∂Measure.pi μ := by
  simpa using gks_integral_mul_ge hsupp hF hG

end DuplicateInequality

/-! ### 4. Exponentially Tilted GKS Measures and Correlation Inequalities -/

section TiltedMeasure

/-- The **GKS exponentially tilted measure** with respect to a Hamiltonian `H : (ι → ℝ) → ℝ`
and single-site measures `μ : ι → Measure ℝ`, obtained by normalizing `Measure.pi μ` by the
partition function `∫ x, Real.exp (H x) ∂Measure.pi μ`. -/
noncomputable def gksTiltMeasure {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    (H : (ι → ℝ) → ℝ) : Measure (ι → ℝ) :=
  (Measure.pi μ).withDensity
    (fun x ↦ ENNReal.ofReal (Real.exp (H x) / ∫ y, Real.exp (H y) ∂Measure.pi μ))

/-- Definitional unfolding of `gksTiltMeasure`. -/
theorem gksTiltMeasure_def {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    (H : (ι → ℝ) → ℝ) :
    gksTiltMeasure μ H =
      (Measure.pi μ).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (H x) / ∫ y, Real.exp (H y) ∂Measure.pi μ)) :=
  rfl

private lemma gksTiltMeasure_eq_tilted {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    (H : (ι → ℝ) → ℝ) :
    gksTiltMeasure μ H = (Measure.pi μ).tilted H := rfl

/-- When each coordinate measure `μ i` is finite, nonzero, and compactly supported, and `H`
belongs to the GKS cone, `gksTiltMeasure μ H` is a probability measure. -/
theorem isProbabilityMeasure_gksTiltMeasure {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, NeZero (μ i)]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {H : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) :
    IsProbabilityMeasure (gksTiltMeasure μ H) := by
  have hne : NeZero (Measure.pi μ) := ⟨fun h0 ↦ by
    have huniv : Measure.pi μ Set.univ = 0 := by rw [h0, FunLike.coe_zero, Pi.zero_apply]
    rw [Measure.pi_univ, Finset.prod_eq_zero_iff] at huniv
    rcases huniv with ⟨i, _, hi⟩
    exact NeZero.ne (μ i) (Measure.measure_univ_eq_zero.mp hi)⟩
  rw [gksTiltMeasure_eq_tilted]
  exact isProbabilityMeasure_tilted (hH.integrable_exp_of_isCompact_support hsupp)

/-- Ratio formula for Bochner expectations under `gksTiltMeasure μ H`. -/
theorem integral_gksTiltMeasure {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    (H G : (ι → ℝ) → ℝ) :
    ∫ x, G x ∂gksTiltMeasure μ H =
      (∫ x, G x * Real.exp (H x) ∂Measure.pi μ) / ∫ y, Real.exp (H y) ∂Measure.pi μ := by
  rw [gksTiltMeasure_eq_tilted, integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp (H _)) (G _)]
  exact integral_div _ _

private lemma tendsto_integral_mul_exp_series {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {A B : α → ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    {CA CB : ℝ} (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hbound : ∀ᵐ z ∂P, |A z| ≤ CA ∧ |B z| ≤ CB) :
    Tendsto (fun N ↦ ∫ z, A z * ∑ m ∈ Finset.range N, B z ^ m / (m.factorial : ℝ) ∂P)
      atTop (𝓝 (∫ z, A z * Real.exp (B z) ∂P)) := by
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

private lemma integral_mul_exp_series_eq {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {A B : α → ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    {CA CB : ℝ} (hCA : 0 ≤ CA) (_ : 0 ≤ CB)
    (hbound : ∀ᵐ z ∂P, |A z| ≤ CA ∧ |B z| ≤ CB) (N : ℕ) :
    (∫ z, A z * ∑ m ∈ Finset.range N, B z ^ m / (m.factorial : ℝ) ∂P) =
      ∑ m ∈ Finset.range N, (m.factorial : ℝ)⁻¹ * ∫ z, A z * B z ^ m ∂P := by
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

private lemma gks_integral_mul_exp_nonneg {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {H F : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) (hF : IsGKSConeFun F) :
    0 ≤ ∫ x, F x * Real.exp (H x) ∂Measure.pi μ := by
  obtain ⟨r, _, hbox⟩ := ae_mem_pi_Icc_of_isCompact_support hsupp
  obtain ⟨CF, hCF⟩ := hF.bddOn_pi_Icc (-r) r; obtain ⟨CH, hCH⟩ := hH.bddOn_pi_Icc (-r) r
  have hbound : ∀ᵐ x ∂Measure.pi μ, |F x| ≤ max CF 0 ∧ |H x| ≤ max CH 0 := by
    filter_upwards [hbox] with x hx
    exact ⟨(hCF x hx).trans (le_max_left CF 0), (hCH x hx).trans (le_max_left CH 0)⟩
  refine ge_of_tendsto (tendsto_integral_mul_exp_series hF.measurable hH.measurable
    (le_max_right CF 0) (le_max_right CH 0) hbound) (Eventually.of_forall fun N ↦ ?_)
  rw [integral_mul_exp_series_eq hF.measurable hH.measurable
    (le_max_right CF 0) (le_max_right CH 0) hbound N]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity)
    (gks_integral_nonneg hsupp (isGKSConeFun_mul hF (isGKSConeFun_pow hH n)))

private lemma gks_integral_mul_exp_ge {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {H F G : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) (hF : IsGKSConeFun F) (hG : IsGKSConeFun G) :
    (∫ x, F x * Real.exp (H x) ∂Measure.pi μ) * (∫ x, G x * Real.exp (H x) ∂Measure.pi μ) ≤
      (∫ x, Real.exp (H x) ∂Measure.pi μ) * (∫ x, F x * G x * Real.exp (H x) ∂Measure.pi μ) := by
  let P := Measure.pi μ
  obtain ⟨r, _, hbox⟩ := ae_mem_pi_Icc_of_isCompact_support hsupp
  obtain ⟨CF, hCF⟩ := hF.bddOn_pi_Icc (-r) r
  obtain ⟨CG, hCG⟩ := hG.bddOn_pi_Icc (-r) r; obtain ⟨CH, hCH⟩ := hH.bddOn_pi_Icc (-r) r
  let A : (ι → ℝ) × (ι → ℝ) → ℝ := fun z ↦ (F z.1 - F z.2) * (G z.1 - G z.2)
  let B : (ι → ℝ) × (ι → ℝ) → ℝ := fun z ↦ H z.1 + H z.2
  have hA : Measurable A := ((hF.measurable.comp measurable_fst).sub
    (hF.measurable.comp measurable_snd)).mul
    ((hG.measurable.comp measurable_fst).sub (hG.measurable.comp measurable_snd))
  have hB : Measurable B :=
    (hH.measurable.comp measurable_fst).add (hH.measurable.comp measurable_snd)
  have hbound : ∀ᵐ z ∂(P.prod P),
      |A z| ≤ (2 * max CF 0) * (2 * max CG 0) ∧ |B z| ≤ 2 * max CH 0 := by
    filter_upwards [ae_prod_mem_prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hbox hbox] with z hz
    have hdF : |F z.1 - F z.2| ≤ 2 * max CF 0 := (abs_sub (F z.1) (F z.2)).trans
      (by linarith [(hCF z.1 hz.1).trans (le_max_left CF 0),
        (hCF z.2 hz.2).trans (le_max_left CF 0)])
    have hdG : |G z.1 - G z.2| ≤ 2 * max CG 0 := (abs_sub (G z.1) (G z.2)).trans
      (by linarith [(hCG z.1 hz.1).trans (le_max_left CG 0),
        (hCG z.2 hz.2).trans (le_max_left CG 0)])
    have hsH : |H z.1 + H z.2| ≤ 2 * max CH 0 := (abs_add_le (H z.1) (H z.2)).trans
      (by linarith [(hCH z.1 hz.1).trans (le_max_left CH 0),
        (hCH z.2 hz.2).trans (le_max_left CH 0)])
    exact ⟨by rw [abs_mul]; exact mul_le_mul hdF hdG (abs_nonneg _) (by positivity), hsH⟩
  have hlim_nn : 0 ≤ ∫ z, (F z.1 - F z.2) * (G z.1 - G z.2) * Real.exp (H z.1 + H z.2)
      ∂(P.prod P) := by
    refine ge_of_tendsto (tendsto_integral_mul_exp_series hA hB (by positivity) (by positivity)
      hbound) (Eventually.of_forall fun N ↦ ?_)
    rw [integral_mul_exp_series_eq hA hB (by positivity) (by positivity) hbound N]
    exact Finset.sum_nonneg fun n _ ↦
      mul_nonneg (by positivity) (gks_dup_diff_mul_add_pow_nonneg hsupp hH hF hG n)
  rw [integral_dup_diff_mul_exp hsupp hH hF hG] at hlim_nn; linarith

/-- **First GKS inequality for exponentially tilted measures**: for any GKS cone Hamiltonian `H`
and observable `F`, `0 ≤ ∫ x, F x ∂gksTiltMeasure μ H`. -/
theorem gksTiltMeasure_expect_nonneg {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {H F : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) (hF : IsGKSConeFun F) :
    0 ≤ ∫ x, F x ∂gksTiltMeasure μ H := by
  rw [integral_gksTiltMeasure]
  exact div_nonneg (gks_integral_mul_exp_nonneg hsupp hH hF)
    (MeasureTheory.integral_nonneg fun y ↦ (Real.exp_pos (H y)).le)

/-- **Second GKS inequality for exponentially tilted measures**: for any GKS cone Hamiltonian `H`
and observables `F, G`,
`(∫ x, F x ∂gksTiltMeasure μ H) * (∫ x, G x ∂gksTiltMeasure μ H) ≤
  ∫ x, F x * G x ∂gksTiltMeasure μ H`. -/
theorem gksTiltMeasure_expect_mul_ge {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {H F G : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) (hF : IsGKSConeFun F) (hG : IsGKSConeFun G) :
    (∫ x, F x ∂gksTiltMeasure μ H) * (∫ x, G x ∂gksTiltMeasure μ H) ≤
      ∫ x, F x * G x ∂gksTiltMeasure μ H := by
  rw [integral_gksTiltMeasure, integral_gksTiltMeasure, integral_gksTiltMeasure]
  rcases eq_or_lt_of_le (MeasureTheory.integral_nonneg fun y ↦ (Real.exp_pos (H y)).le :
      0 ≤ ∫ y, Real.exp (H y) ∂Measure.pi μ) with hZ0 | hZpos
  · rw [← hZ0]; simp
  · rw [div_mul_div_comm, ← sq, div_le_div_iff₀ (sq_pos_of_pos hZpos) hZpos]
    have hmul := gks_integral_mul_exp_ge hsupp hH hF hG; nlinarith

/-- **GKS monotonicity under additive Hamiltonian perturbations**: adding a GKS cone potential `H₂`
to `H₁` increases the expectation of every GKS cone observable `F`. -/
theorem gksTiltMeasure_expect_mono_add {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {H₁ H₂ F : (ι → ℝ) → ℝ} (hH₁ : IsGKSConeFun H₁) (hH₂ : IsGKSConeFun H₂)
    (hF : IsGKSConeFun F) :
    ∫ x, F x ∂gksTiltMeasure μ H₁ ≤ ∫ x, F x ∂gksTiltMeasure μ (H₁ + H₂) := by
  have hH₁₂ : IsGKSConeFun (H₁ + H₂) := isGKSConeFun_add hH₁ hH₂
  rw [integral_gksTiltMeasure, integral_gksTiltMeasure]
  rcases eq_zero_or_neZero (Measure.pi μ) with hP0 | hPne
  · simp [hP0]
  · have hZ₁ : 0 < ∫ y, Real.exp (H₁ y) ∂Measure.pi μ :=
      integral_exp_pos (hH₁.integrable_exp_of_isCompact_support hsupp)
    have hZ₁₂ : 0 < ∫ y, Real.exp ((H₁ + H₂) y) ∂Measure.pi μ :=
      integral_exp_pos (hH₁₂.integrable_exp_of_isCompact_support hsupp)
    rw [div_le_div_iff₀ hZ₁ hZ₁₂]
    obtain ⟨r, _, hbox⟩ := ae_mem_pi_Icc_of_isCompact_support hsupp
    obtain ⟨CF, hCF⟩ := hF.bddOn_pi_Icc (-r) r
    obtain ⟨C₁, hC₁⟩ := hH₁.bddOn_pi_Icc (-r) r; obtain ⟨C₂, hC₂⟩ := hH₂.bddOn_pi_Icc (-r) r
    let A₁ : (ι → ℝ) → ℝ := fun x ↦ Real.exp (H₁ x)
    let A₂ : (ι → ℝ) → ℝ := fun x ↦ F x * Real.exp (H₁ x)
    have hA₁ : Measurable A₁ := hH₁.measurable.exp
    have hA₂ : Measurable A₂ := hF.measurable.mul hH₁.measurable.exp
    have hb₁ : ∀ᵐ x ∂Measure.pi μ, |A₁ x| ≤ Real.exp (max C₁ 0) ∧ |H₂ x| ≤ max C₂ 0 := by
      filter_upwards [hbox] with x hx; rw [abs_of_pos (Real.exp_pos _)]
      exact ⟨Real.exp_le_exp.mpr ((le_abs_self (H₁ x)).trans ((hC₁ x hx).trans (le_max_left C₁ 0))),
        (hC₂ x hx).trans (le_max_left C₂ 0)⟩
    have hb₂ : ∀ᵐ x ∂Measure.pi μ,
        |A₂ x| ≤ max CF 0 * Real.exp (max C₁ 0) ∧ |H₂ x| ≤ max C₂ 0 := by
      filter_upwards [hbox] with x hx; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact ⟨mul_le_mul ((hCF x hx).trans (le_max_left CF 0))
        (Real.exp_le_exp.mpr ((le_abs_self (H₁ x)).trans ((hC₁ x hx).trans (le_max_left C₁ 0))))
        (Real.exp_pos _).le (le_max_right CF 0), (hC₂ x hx).trans (le_max_left C₂ 0)⟩
    have htend₁ : Tendsto (fun N ↦ ∫ x, A₁ x *
        ∑ m ∈ Finset.range N, H₂ x ^ m / (m.factorial : ℝ) ∂Measure.pi μ)
        atTop (𝓝 (∫ x, Real.exp ((H₁ + H₂) x) ∂Measure.pi μ)) := by
      simpa only [A₁, Pi.add_apply, Real.exp_add] using tendsto_integral_mul_exp_series
        hA₁ hH₂.measurable (Real.exp_pos _).le (le_max_right C₂ 0) hb₁
    have htend₂ : Tendsto (fun N ↦ ∫ x, A₂ x *
        ∑ m ∈ Finset.range N, H₂ x ^ m / (m.factorial : ℝ) ∂Measure.pi μ)
        atTop (𝓝 (∫ x, F x * Real.exp ((H₁ + H₂) x) ∂Measure.pi μ)) := by
      simpa only [A₂, Pi.add_apply, Real.exp_add, mul_assoc] using tendsto_integral_mul_exp_series
        hA₂ hH₂.measurable (mul_nonneg (le_max_right CF 0) (Real.exp_pos _).le)
        (le_max_right C₂ 0) hb₂
    refine le_of_tendsto_of_tendsto (htend₁.const_mul (∫ x, A₂ x ∂Measure.pi μ))
      (htend₂.mul_const (∫ x, A₁ x ∂Measure.pi μ)) (Eventually.of_forall fun N ↦ ?_)
    dsimp only
    rw [integral_mul_exp_series_eq hA₁ hH₂.measurable (Real.exp_pos _).le (le_max_right C₂ 0) hb₁ N,
      integral_mul_exp_series_eq hA₂ hH₂.measurable
        (mul_nonneg (le_max_right CF 0) (Real.exp_pos _).le) (le_max_right C₂ 0) hb₂ N,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hmul := gks_integral_mul_exp_ge hsupp hH₁ hF (isGKSConeFun_pow hH₂ m)
    rw [show (∫ x, A₁ x * H₂ x ^ m ∂Measure.pi μ) = ∫ x, H₂ x ^ m * Real.exp (H₁ x) ∂Measure.pi μ
        from integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [A₁]; ring),
      show (∫ x, A₂ x * H₂ x ^ m ∂Measure.pi μ) =
        ∫ x, F x * H₂ x ^ m * Real.exp (H₁ x) ∂Measure.pi μ from
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [A₂]; ring)]
    dsimp only [A₁, A₂] at hmul ⊢
    nlinarith [show (0 : ℝ) ≤ (m.factorial : ℝ)⁻¹ from by positivity]

/-- **GKS monotonicity in the Hamiltonian**: whenever `H₁` and `H₂ - H₁` both belong to the GKS
cone, tilting by `H₂` yields a larger expectation than tilting by `H₁` for every `F` in the GKS
cone. -/
theorem gksTiltMeasure_expect_mono {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {H₁ H₂ F : (ι → ℝ) → ℝ} (hH₁ : IsGKSConeFun H₁)
    (hH : IsGKSConeFun (fun x ↦ H₂ x - H₁ x)) (hF : IsGKSConeFun F) :
    ∫ x, F x ∂gksTiltMeasure μ H₁ ≤ ∫ x, F x ∂gksTiltMeasure μ H₂ := by
  rw [show H₂ = H₁ + (fun x ↦ H₂ x - H₁ x) from funext fun x ↦ by simp]
  exact gksTiltMeasure_expect_mono_add hsupp hH₁ hH hF

/-- **GKS domination over the zero-Hamiltonian base measure**: for any GKS cone Hamiltonian `H`
and observable `F`, the expectation under `gksTiltMeasure μ H` dominates the expectation under the
normalized zero-tilt base measure `gksTiltMeasure μ 0`. -/
theorem gksTiltMeasure_expect_ge_base {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {H F : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) (hF : IsGKSConeFun F) :
    ∫ x, F x ∂gksTiltMeasure μ 0 ≤ ∫ x, F x ∂gksTiltMeasure μ H := by
  have h0 : IsGKSConeFun (0 : (ι → ℝ) → ℝ) := isGKSConeFun_zero
  simpa only [zero_add] using gksTiltMeasure_expect_mono_add hsupp h0 hH hF

/-- **GKS domination over the base product probability measure**: when each single-site measure
`μ i` is a probability measure, tilting by a GKS cone Hamiltonian `H` increases the expectation of
every GKS cone observable `F` relative to `Measure.pi μ`. -/
theorem gksTiltMeasure_expect_ge_pi {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, (μ i).IsNegInvariant]
    (hsupp : ∀ i, IsCompact (μ i).support)
    {H F : (ι → ℝ) → ℝ} (hH : IsGKSConeFun H) (hF : IsGKSConeFun F) :
    ∫ x, F x ∂Measure.pi μ ≤ ∫ x, F x ∂gksTiltMeasure μ H := by
  simpa only [gksTiltMeasure_eq_tilted, tilted_zero] using
    gksTiltMeasure_expect_ge_base hsupp hH hF

end TiltedMeasure

/-! ### 5. Concrete Intended-Domain Witness -/

section Witness

/-- Concrete nontrivial two-site ferromagnetic witness on `Fin 2` with symmetric Rademacher
single-site measures and ferromagnetic coupling `H(x) = x 0 * x 1`, confirming that
`gksTiltMeasure μ H` is a probability measure with strictly positive pair correlation. -/
theorem gks_realSpin_twoSite_witness :
    let μ : Fin 2 → Measure ℝ := fun _ ↦ Measure.dirac 1 + Measure.dirac (-1)
    let H : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    let F : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    IsProbabilityMeasure (gksTiltMeasure μ H) ∧
      0 < ∫ x, F x ∂gksTiltMeasure μ H := by
  intro μ H F
  have hne : ∀ i : Fin 2, NeZero (μ i) := fun i ↦ ⟨fun h ↦ by
    have h1 : μ i {1} = 0 := by rw [h]; simp
    simp [μ] at h1⟩
  have hsupp : ∀ i : Fin 2, IsCompact (μ i).support := fun i ↦
    ({1, -1} : Set ℝ).toFinite.isCompact.of_isClosed_subset Measure.isClosed_support fun x hx ↦ by
      by_contra hnx
      exact (Measure.notMem_support_iff_exists.mpr
        ⟨_, ({1, -1} : Set ℝ).toFinite.isClosed.isOpen_compl.mem_nhds hnx, by simp [μ]⟩) hx
  refine ⟨@isProbabilityMeasure_gksTiltMeasure _ _ μ inferInstance hne hsupp H
    (isGKSConeFun_mul (isGKSConeFun_proj 0) (isGKSConeFun_proj 1)), ?_⟩
  rw [integral_gksTiltMeasure]
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo fun _ ↦ ℝ
  have hmp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (μ 1)) := measurePreserving_piFinTwo μ
  have hprod_eq : (μ 0).prod (μ 1) =
      Measure.dirac (1, 1) + Measure.dirac (1, -1) +
        (Measure.dirac (-1, 1) + Measure.dirac (-1, -1)) := by
    simp only [μ, Measure.prod_add, Measure.add_prod, Measure.dirac_prod_dirac]; abel
  have hi : ∀ (φ : ℝ × ℝ → ℝ) (a b : ℝ), Integrable φ (Measure.dirac (a, b)) :=
    fun _ _ _ ↦ integrable_dirac eNorm_lt_top
  have hsum : ∀ φ : ℝ × ℝ → ℝ, (∫ p : ℝ × ℝ, φ p ∂((μ 0).prod (μ 1))) =
      φ (1, 1) + φ (1, -1) + (φ (-1, 1) + φ (-1, -1)) := fun φ ↦ by
    rw [hprod_eq, integral_add_measure ((hi φ 1 1).add_measure (hi φ 1 (-1)))
        ((hi φ (-1) 1).add_measure (hi φ (-1) (-1))),
      integral_add_measure (hi φ 1 1) (hi φ 1 (-1)),
      integral_add_measure (hi φ (-1) 1) (hi φ (-1) (-1))]; simp only [integral_dirac]
  have hnum : (∫ x, F x * Real.exp (H x) ∂Measure.pi μ) = 2 * (Real.exp 1 - Real.exp (-1)) := by
    rw [← hmp.symm.integral_comp', show (fun p : ℝ × ℝ ↦ F (e.symm p) * Real.exp (H (e.symm p))) =
      fun p : ℝ × ℝ ↦ (p.1 * p.2) * Real.exp (p.1 * p.2) from by ext p; simp [F, H, e], hsum]
    norm_num; ring
  have hden : (∫ y, Real.exp (H y) ∂Measure.pi μ) = 2 * (Real.exp 1 + Real.exp (-1)) := by
    rw [← hmp.symm.integral_comp', show (fun p : ℝ × ℝ ↦ Real.exp (H (e.symm p))) =
      fun p : ℝ × ℝ ↦ Real.exp (p.1 * p.2) from by ext p; simp [H, e], hsum]; norm_num; ring
  rw [hnum, hden]
  exact div_pos (by linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]) (by positivity)

end Witness

end ProbabilityTheory
