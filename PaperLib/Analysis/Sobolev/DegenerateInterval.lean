module

public import PaperLib.Analysis.Sobolev.DegenerateWeight
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Degenerate Weighted Second-Order Hilbert Sobolev Space on the Unit Interval

This module constructs the weighted second-order Hilbert Sobolev space $H^2_\sigma(0, 1)$
(`MeasureTheory.DegenerateH2`) associated with a degenerate diffusion weight
$\sigma \colon \mathbb{R} \to \mathbb{R}$ on $(0, 1)$ under standard Lean axioms
(F. Alabau-Boussouira, P. Cannarsa, and G. Leugering, *SIAM J. Control Optim.* 55 (2017),
2052--2087; P. Cannarsa, P. Martinez, and J. Vancostenoble, *Mem. Amer. Math. Soc.* 239 (2016),
no. 1133):

1. **Closed weak-derivative graph construction**:
   `MeasureTheory.degenerateH2Submodule` cuts out pairs $(u, \xi)$ inside
   `WithLp 2 (TauCeti.W1p volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ 2 × Lp ℝ 2 (volume.restrict (Ioo 0 1)))`
   satisfying $\int_0^1 u'(x) \varphi'(x)\,dx = -\int_0^1 (\xi(x)/\sqrt{\sigma(x)}) \varphi(x)\,dx$
   for all $\varphi \in \mathcal{D}(0, 1)$, making `MeasureTheory.DegenerateH2` a complete real
   Hilbert space.
2. **Continuous linear projections and boundary value traces**:
   the continuous linear operators `toW1pL`, `valueL`, `derivL`, `weightedSecondDerivL`,
   `weightedCurvatureL`, `repL`, `evalZeroL`, and `evalOneL`, together with weak-derivative
   uniqueness (`ext`, `toW1pL_injective`, `valueL_injective`).
3. **Hilbert inner product and norm decompositions**:
   exact integral expansion of $\langle u, v \rangle$ (`inner_eq`), squared norm decomposition
   $\|u\|^2 = \|\sqrt{\sigma} u''\|_{L^2}^2 + \|u'\|_{L^2}^2 + \|u\|_{L^2}^2$ (`norm_sq_eq`), and
   contractive component bounds.

## Main declarations

* `MeasureTheory.degenerateH2Submodule`, `MeasureTheory.mem_degenerateH2Submodule_iff`,
  `MeasureTheory.DegenerateH2`
* `MeasureTheory.DegenerateH2.toW1pL`, `MeasureTheory.DegenerateH2.valueL`,
  `MeasureTheory.DegenerateH2.derivL`, `MeasureTheory.DegenerateH2.weightedSecondDerivL`,
  `MeasureTheory.DegenerateH2.weightedCurvatureL`, `MeasureTheory.DegenerateH2.repL`,
  `MeasureTheory.DegenerateH2.evalZeroL`, `MeasureTheory.DegenerateH2.evalOneL`
* `MeasureTheory.DegenerateH2.hasWeakLineDerivOn_derivL`, `MeasureTheory.DegenerateH2.ext`,
  `MeasureTheory.DegenerateH2.inner_eq`, `MeasureTheory.DegenerateH2.norm_sq_eq`

## References

* Ben Bakary Junior Siriki, Adama Coulibaly, *Boundary Stabilization of a Degenerate
  Euler-Bernoulli Beam under Axial Force and Time Delay*, arXiv:2512.18179 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

local instance instFactOneLeTwoDegH2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instIsFiniteMeasureIoo01DegH2 :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩

/-- Local `InnerProductSpace ℝ` instance on `W^{1,2}(0, 1)`. -/
local instance instInnerProductSpaceW1p01DegH2 :
    InnerProductSpace ℝ (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) := inferInstance

private lemma exists_pos_le_on_tsupport {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    (φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    ∃ δ > 0, ∀ x ∈ tsupport (φ : ℝ → ℝ), δ ≤ σ x := by
  by_cases hne : (tsupport (φ : ℝ → ℝ)).Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ :=
      φ.hasCompactSupport.isCompact.exists_isMinOn hne
        (hσ.continuousOn_Icc.mono (φ.tsupport_subset.trans Ioo_subset_Icc_self))
    exact ⟨σ x₀, hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self (φ.tsupport_subset hx₀)),
      fun x hx ↦ hmin hx⟩
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    exact False.elim (hne ⟨x, hx⟩)

private lemma memLp_weightedTest {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    (φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    MemLp (fun x ↦ (φ : ℝ → ℝ) x / Real.sqrt (σ x)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_on_tsupport hσ φ
  have hcont : ContinuousOn (fun x ↦ (φ : ℝ → ℝ) x / Real.sqrt (σ x)) (Set.Ioo 0 1) := by
    refine φ.continuous.continuousOn.div
      (Real.continuous_sqrt.comp_continuousOn (hσ.continuousOn_Icc.mono Ioo_subset_Icc_self))
      fun x hx ↦ (Real.sqrt_pos.mpr (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx))).ne'
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    φ.continuous.continuousOn
  refine MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Ioo) (max M 0 / Real.sqrt δ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
  by_cases hsupp : x ∈ tsupport (φ : ℝ → ℝ)
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : |(φ : ℝ → ℝ) x| ≤ max M 0 := (hM x hsupp).trans (le_max_left M 0)
    have h2 : Real.sqrt δ ≤ Real.sqrt (σ x) := Real.sqrt_le_sqrt (hle x hsupp)
    exact div_le_div₀ (le_max_right M 0) h1 (Real.sqrt_pos.mpr hδ) h2
  · rw [image_eq_zero_of_notMem_tsupport hsupp, zero_div, norm_zero]
    positivity

private def degH2TestFunctional {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    (φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    WithLp 2 (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ×
      Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) →L[ℝ] ℝ :=
  let dφ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
  ((innerSL ℝ (TauCeti.testFunctionLp (mu := volume) 2 dφ)).comp
      (TauCeti.W1p.gradient.comp
        (WithLp.fstL 2 ℝ (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
          (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))))) +
    (innerSL ℝ ((memLp_weightedTest hσ φ).toLp _)).comp
      (WithLp.sndL 2 ℝ (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
        (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))))

private lemma degH2TestFunctional_apply {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    (φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ))
    (p : WithLp 2 (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ×
      Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))) :
    degH2TestFunctional hσ φ p =
      (∫ x in Set.Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient p.fst x * deriv (φ : ℝ → ℝ) x) +
      ∫ x in Set.Ioo (0 : ℝ) 1, (p.snd x / Real.sqrt (σ x)) * (φ : ℝ → ℝ) x := by
  let dφ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
  have hdφ : ∀ x, (dφ : ℝ → ℝ) x = deriv (φ : ℝ → ℝ) x := fun x ↦ by
    simpa using (TestFunction.lineDerivCLM_apply_of_le (n := ⊤) (k := ⊤) (v := (1 : ℝ))
      (f := φ) (x := x) le_top)
  simp only [degH2TestFunctional, add_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply, L2.inner_def]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 dφ] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    change _ * (TauCeti.testFunctionLp (mu := volume) 2 dφ x) = _
    rw [hx, hdφ x]
  · refine integral_congr_ae ?_
    filter_upwards [(memLp_weightedTest hσ φ).coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring

/-- The closed weak-derivative graph submodule inside
`WithLp 2 (TauCeti.W1p volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ 2 × Lp ℝ 2 (volume.restrict (Set.Ioo 0 1)))`
cutting out pairs `(u, ξ)` such that `ξ / √σ` is the weak derivative of `u'` on `(0, 1)`. -/
def degenerateH2Submodule {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    ClosedSubmodule ℝ
      (WithLp 2 (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ×
        Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))) :=
  ⨅ φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ),
    (⊥ : ClosedSubmodule ℝ ℝ).comap (degH2TestFunctional hσ φ)

/-- Membership characterization for `degenerateH2Submodule`. -/
theorem mem_degenerateH2Submodule_iff {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    (p : WithLp 2 (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ×
      Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))) :
    p ∈ degenerateH2Submodule hσ ↔
      ∀ φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ),
        ∫ x in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient p.fst x * deriv (φ : ℝ → ℝ) x =
          -∫ x in Set.Ioo (0 : ℝ) 1, (p.snd x / Real.sqrt (σ x)) * (φ : ℝ → ℝ) x := by
  simp only [degenerateH2Submodule, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap,
    ClosedSubmodule.mem_bot, degH2TestFunctional_apply]
  exact forall_congr' fun _ ↦ add_eq_zero_iff_eq_neg

/-- The weighted degenerate second-order Hilbert Sobolev space `H^2_σ(0, 1)`, consisting of
`u ∈ H^1(0, 1)` whose weak first derivative admits a weak derivative `u''` on `(0, 1)` with
`√σ u'' ∈ L^2(0, 1)`. -/
def DegenerateH2 {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) : Type :=
  ↥(degenerateH2Submodule hσ).toSubmodule

namespace DegenerateH2

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

private abbrev AmbientPair :=
  WithLp 2 (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ×
    Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))

/-- Normed additive commutative group structure on `DegenerateH2 hσ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DegenerateH2 hσ) :=
  inferInstanceAs (NormedAddCommGroup ↥(degenerateH2Submodule hσ).toSubmodule)

/-- Additive commutative group structure on `DegenerateH2 hσ`. -/
instance instAddCommGroup : AddCommGroup (DegenerateH2 hσ) :=
  inferInstanceAs (AddCommGroup ↥(degenerateH2Submodule hσ).toSubmodule)

/-- Real Hilbert inner product space structure on `DegenerateH2 hσ`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (DegenerateH2 hσ) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(degenerateH2Submodule hσ).toSubmodule)

/-- Real module structure on `DegenerateH2 hσ`. -/
instance instModuleReal : Module ℝ (DegenerateH2 hσ) :=
  inferInstanceAs (Module ℝ ↥(degenerateH2Submodule hσ).toSubmodule)

/-- Completeness of `DegenerateH2 hσ` inherited from its closed graph submodule. -/
instance instCompleteSpace : CompleteSpace (DegenerateH2 hσ) :=
  (degenerateH2Submodule hσ).isClosed.completeSpace_coe

private def subtypeL (hσ : IsDegenerateWeight σ) : DegenerateH2 hσ →L[ℝ] AmbientPair :=
  (degenerateH2Submodule hσ).toSubmodule.subtypeL

private lemma subtypeL_injective : Function.Injective (subtypeL hσ) :=
  Subtype.val_injective

private lemma subtypeL_mem (u : DegenerateH2 hσ) : subtypeL hσ u ∈ degenerateH2Submodule hσ :=
  u.property

private lemma inner_subtypeL (u v : DegenerateH2 hσ) :
    ⟪subtypeL hσ u, subtypeL hσ v⟫_ℝ = ⟪u, v⟫_ℝ := rfl

private lemma norm_subtypeL (u : DegenerateH2 hσ) : ‖subtypeL hσ u‖ = ‖u‖ := rfl

/-- Constructor building an element of `DegenerateH2 hσ` from `u ∈ H¹(0, 1)` and `ξ ∈ L²(0, 1)`
satisfying the weak second-derivative identity against all test functions on `(0, 1)`. -/
def ofPair (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (ξ : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (h : ∀ φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      ∫ x in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u x * deriv (φ : ℝ → ℝ) x =
        -∫ x in Set.Ioo (0 : ℝ) 1, (ξ x / Real.sqrt (σ x)) * (φ : ℝ → ℝ) x) :
    DegenerateH2 hσ :=
  ⟨WithLp.toLp 2 (u, ξ), (mem_degenerateH2Submodule_iff hσ (WithLp.toLp 2 (u, ξ))).mpr h⟩

/-- Continuous linear forgetful projection `DegenerateH2 hσ →L[ℝ] H^1(0, 1)`. -/
def toW1pL : DegenerateH2 hσ →L[ℝ] TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  (WithLp.fstL 2 ℝ (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))).comp (subtypeL hσ)

private lemma toW1pL_eq_fst (u : DegenerateH2 hσ) : toW1pL u = (subtypeL hσ u).ofLp.1 := (rfl)

/-- Continuous linear `L^2(0, 1)` value projection `u ↦ u` on `DegenerateH2 hσ`. -/
def valueL : DegenerateH2 hσ →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  TauCeti.W1p.value.comp toW1pL

/-- Continuous linear `L^2(0, 1)` first-derivative projection `u ↦ u'` on `DegenerateH2 hσ`. -/
def derivL : DegenerateH2 hσ →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  TauCeti.W1p.gradient.comp toW1pL

/-- Continuous linear `L^2(0, 1)` projection `u ↦ √σ u''` on `DegenerateH2 hσ`. -/
def weightedSecondDerivL : DegenerateH2 hσ →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (WithLp.sndL 2 ℝ (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))).comp (subtypeL hσ)

private lemma weightedSecondDerivL_eq_snd (u : DegenerateH2 hσ) :
    weightedSecondDerivL u = (subtypeL hσ u).ofLp.2 := (rfl)

/-- `toW1pL` of `ofPair u ξ h` recovers `u`. -/
@[grind =]
theorem toW1pL_ofPair (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (ξ : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (h : ∀ φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      ∫ x in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u x * deriv (φ : ℝ → ℝ) x =
        -∫ x in Set.Ioo (0 : ℝ) 1, (ξ x / Real.sqrt (σ x)) * (φ : ℝ → ℝ) x) :
    toW1pL (ofPair (hσ := hσ) u ξ h) = u := (rfl)

/-- `weightedSecondDerivL` of `ofPair u ξ h` recovers `ξ`. -/
@[simp, grind =]
theorem weightedSecondDerivL_ofPair (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (ξ : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (h : ∀ φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      ∫ x in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient u x * deriv (φ : ℝ → ℝ) x =
        -∫ x in Set.Ioo (0 : ℝ) 1, (ξ x / Real.sqrt (σ x)) * (φ : ℝ → ℝ) x) :
    weightedSecondDerivL (ofPair (hσ := hσ) u ξ h) = ξ := (rfl)

/-- Relation `valueL u = W1p.value (toW1pL u)`. -/
@[simp, grind =]
theorem valueL_apply_eq_w1p_value (u : DegenerateH2 hσ) :
    valueL u = TauCeti.W1p.value (toW1pL u) := (rfl)

/-- Relation `derivL u = W1p.gradient (toW1pL u)`. -/
@[simp, grind =]
theorem derivL_apply_eq_w1p_gradient (u : DegenerateH2 hσ) :
    derivL u = TauCeti.W1p.gradient (toW1pL u) := (rfl)

/-- Distributional integration-by-parts identity for `u : DegenerateH2 hσ` against test
functions on `(0, 1)`. -/
theorem integral_derivL_mul_deriv_eq (u : DegenerateH2 hσ)
    (φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    ∫ x in Set.Ioo (0 : ℝ) 1, derivL u x * deriv (φ : ℝ → ℝ) x =
      -∫ x in Set.Ioo (0 : ℝ) 1, (weightedSecondDerivL u x / Real.sqrt (σ x)) * (φ : ℝ → ℝ) x := by
  rw [derivL_apply_eq_w1p_gradient]
  exact (mem_degenerateH2Submodule_iff hσ (subtypeL hσ u)).mp (subtypeL_mem u) φ

private lemma locallyIntegrableOn_weightedSecondDeriv_div_sqrt (u : DegenerateH2 hσ) :
    LocallyIntegrableOn (fun x ↦ weightedSecondDerivL u x / Real.sqrt (σ x))
      (Set.Ioo (0 : ℝ) 1) volume := by
  rw [locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed]
  intro K hK hKcomp
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  obtain ⟨x₀, hx₀, hmin⟩ := hKcomp.exists_isMinOn hKne
    (hσ.continuousOn_Icc.mono (hK.trans Ioo_subset_Icc_self))
  have hδ : 0 < σ x₀ := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self (hK hx₀))
  have hxi_Ioo : IntegrableOn (weightedSecondDerivL u : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp (weightedSecondDerivL u)).integrable (by norm_num)
  have hxi_int : IntegrableOn (weightedSecondDerivL u : ℝ → ℝ) K volume := hxi_Ioo.mono_set hK
  have hcont_inv : ContinuousOn (fun x ↦ (Real.sqrt (σ x))⁻¹) K :=
    (Real.continuous_sqrt.comp_continuousOn
      (hσ.continuousOn_Icc.mono (hK.trans Ioo_subset_Icc_self))).inv₀ fun x hx ↦
        (Real.sqrt_pos.mpr (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self (hK hx)))).ne'
  refine (hxi_int.norm.const_mul (Real.sqrt (σ x₀))⁻¹).mono'
    (hxi_int.aestronglyMeasurable.mul (hcont_inv.aestronglyMeasurable hKcomp.measurableSet)) ?_
  filter_upwards [ae_restrict_mem hKcomp.measurableSet] with x hx
  rw [div_eq_mul_inv, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt (hmin hx))) (abs_nonneg _)

/-- For every `u : DegenerateH2 hσ`, `weightedSecondDerivL u / √σ` is the weak line derivative
of `derivL u` on `(0, 1)`. -/
theorem hasWeakLineDerivOn_derivL (u : DegenerateH2 hσ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (derivL u) (fun x ↦ weightedSecondDerivL u x / Real.sqrt (σ x)) 1 := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, Lp.locallyIntegrableOn (derivL u) (by norm_num),
    locallyIntegrableOn_weightedSecondDeriv_div_sqrt u, fun φ ↦ ?_⟩
  have hid := integral_derivL_mul_deriv_eq u φ
  have hL : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (derivL u : ℝ → ℝ) x =
      ∫ x in Set.Ioo (0 : ℝ) 1, derivL u x * deriv (φ : ℝ → ℝ) x := by
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have hR : ∫ x, (φ : ℝ → ℝ) x • (weightedSecondDerivL u x / Real.sqrt (σ x)) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (weightedSecondDerivL u x / Real.sqrt (σ x)) * (φ : ℝ → ℝ) x := by
    rw [← TauCeti.setIntegral_smul_eq_integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  rw [hL, hR, hid]

/-- Two elements of `DegenerateH2 hσ` with equal `H^1(0, 1)` projections are equal. -/
@[ext]
theorem ext {u v : DegenerateH2 hσ} (h : toW1pL u = toW1pL v) : u = v := by
  apply subtypeL_injective
  apply (WithLp.equiv 2 _).injective
  refine Prod.ext h ?_
  change weightedSecondDerivL u = weightedSecondDerivL v
  apply Lp.ext
  have hw_u := hasWeakLineDerivOn_derivL u
  have hw_v : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (derivL u) (fun x ↦ weightedSecondDerivL v x / Real.sqrt (σ x)) 1 := by
    have hgrad : derivL u = derivL v := by
      rw [derivL_apply_eq_w1p_gradient, derivL_apply_eq_w1p_gradient, h]
    rw [hgrad]
    exact hasWeakLineDerivOn_derivL v
  filter_upwards [hw_u.ae_eq hw_v, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  have hpos : (Real.sqrt (σ x)) ≠ 0 :=
    (Real.sqrt_pos.mpr (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hxIoo))).ne'
  exact (div_left_inj₀ hpos).mp hx

/-- The forgetful map `toW1pL` is injective. -/
theorem toW1pL_injective : Function.Injective (toW1pL (hσ := hσ)) :=
  fun _ _ ↦ ext

/-- The `L^2(0, 1)` value projection `valueL` is injective. -/
theorem valueL_injective : Function.Injective (valueL (hσ := hσ)) := fun u v h ↦ by
  rw [valueL_apply_eq_w1p_value, valueL_apply_eq_w1p_value] at h
  exact ext (TauCeti.W1p.ext_value h)

private lemma memLp_sqrt_mul_weightedSecondDeriv (hσ : IsDegenerateWeight σ)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    MemLp (fun x ↦ Real.sqrt (σ x) * f x) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp_continuousOn hσ.continuousOn_Icc)
  have hcont : ContinuousOn (fun x ↦ Real.sqrt (σ x)) (Set.Ioo 0 1) :=
    Real.continuous_sqrt.comp_continuousOn (hσ.continuousOn_Icc.mono Ioo_subset_Icc_self)
  refine (Lp.memLp f).of_le_mul (c := max M 0)
    ((hcont.aestronglyMeasurable measurableSet_Ioo).mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((hM x (Ioo_subset_Icc_self hx)).trans (le_max_left M 0)) (abs_nonneg _)

private def mulSqrtLpL (hσ : IsDegenerateWeight σ) :
    Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  let hex := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp_continuousOn hσ.continuousOn_Icc)
  let M : ℝ := max hex.choose 0
  LinearMap.mkContinuous
    { toFun f := (memLp_sqrt_mul_weightedSecondDeriv hσ f).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        simp only [hx, Pi.add_apply, mul_add]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    M fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [(memLp_sqrt_mul_weightedSecondDeriv hσ f).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
      rw [LinearMap.coe_mk, AddHom.coe_mk, hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((hex.choose_spec x (Ioo_subset_Icc_self hxIoo)).trans (le_max_left _ 0)) (abs_nonneg _)

/-- Continuous linear `L^2(0, 1)` projection `u ↦ σ u'' = √σ (√σ u'')` on `DegenerateH2 hσ`. -/
def weightedCurvatureL : DegenerateH2 hσ →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (mulSqrtLpL hσ).comp weightedSecondDerivL

/-- Almost everywhere on `(0, 1)`, `weightedCurvatureL u` equals
`x ↦ √(σ x) * weightedSecondDerivL u x`. -/
theorem weightedCurvatureL_ae_eq (u : DegenerateH2 hσ) :
    (weightedCurvatureL u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ Real.sqrt (σ x) * weightedSecondDerivL u x :=
  (memLp_sqrt_mul_weightedSecondDeriv hσ (weightedSecondDerivL u)).coeFn_toLp

/-- Continuous representative operator `DegenerateH2 hσ →L[ℝ] C([0, 1], ℝ)`. -/
def repL : DegenerateH2 hσ →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := 2) (zero_lt_one : (0 : ℝ) < 1)).comp toW1pL

/-- Definitional formula for `repL`. -/
theorem repL_def (u : DegenerateH2 hσ) :
    repL u = TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) (toW1pL u) := (rfl)

/-- Almost everywhere on `(0, 1)`, `valueL u` agrees with `repL u`. -/
theorem valueL_ae_eq_repL (u : DegenerateH2 hσ) :
    (valueL u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ repL u (projIcc (0 : ℝ) 1 zero_le_one x) := by
  rw [valueL_apply_eq_w1p_value]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) (toW1pL u)

/-- Continuous left-endpoint trace `u ↦ u(0)` on `DegenerateH2 hσ`. -/
def evalZeroL : DegenerateH2 hσ →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).comp repL

/-- Evaluation of `evalZeroL` on `repL`. -/
@[simp, grind =]
theorem evalZeroL_apply (u : DegenerateH2 hσ) :
    evalZeroL u = repL u ⟨0, left_mem_Icc.2 zero_le_one⟩ := (rfl)

/-- Continuous right-endpoint trace `u ↦ u(1)` on `DegenerateH2 hσ`. -/
def evalOneL : DegenerateH2 hσ →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).comp repL

/-- Evaluation of `evalOneL` on `repL`. -/
@[simp, grind =]
theorem evalOneL_apply (u : DegenerateH2 hσ) :
    evalOneL u = repL u ⟨1, right_mem_Icc.2 zero_le_one⟩ := (rfl)

/-- Exact Hilbert inner product decomposition on `DegenerateH2 hσ`. -/
theorem inner_eq (u v : DegenerateH2 hσ) :
    ⟪u, v⟫_ℝ =
      (∫ x in Set.Ioo (0 : ℝ) 1, weightedSecondDerivL u x * weightedSecondDerivL v x) +
      (∫ x in Set.Ioo (0 : ℝ) 1, derivL u x * derivL v x) +
      ∫ x in Set.Ioo (0 : ℝ) 1, valueL u x * valueL v x := by
  rw [← inner_subtypeL, WithLp.prod_inner_apply, ← toW1pL_eq_fst, ← toW1pL_eq_fst,
    ← weightedSecondDerivL_eq_snd, ← weightedSecondDerivL_eq_snd]
  have hfst : ⟪toW1pL u, toW1pL v⟫_ℝ =
      (∫ x in Set.Ioo (0 : ℝ) 1, valueL u x * valueL v x) +
      ∫ x in Set.Ioo (0 : ℝ) 1, derivL u x * derivL v x := by
    change ⟪(toW1pL u : TauCeti.Sobolev1JetLp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2),
      (toW1pL v : TauCeti.Sobolev1JetLp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)⟫_ℝ = _
    rw [L2.inner_def]
    have hi_v : Integrable (fun x ↦ valueL u x * valueL v x)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have h := L2.integrable_inner (𝕜 := ℝ) (valueL u) (valueL v)
      refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_comm _ _
    have hi_d : Integrable (fun x ↦ derivL u x * derivL v x)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have h := L2.integrable_inner (𝕜 := ℝ) (derivL u) (derivL v)
      refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_comm _ _
    rw [← integral_add hi_v hi_d]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_apply_ae (toW1pL u),
      TauCeti.W1p.value_apply_ae (toW1pL v),
      TauCeti.W1p.gradient_apply_ae (toW1pL u),
      TauCeti.W1p.gradient_apply_ae (toW1pL v)] with x hvu hvv hgu hgv
    rw [WithLp.prod_inner_apply]
    have hv1 : ((toW1pL u : TauCeti.Sobolev1JetLp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) x).fst =
        valueL u x := by
      rw [valueL_apply_eq_w1p_value, hvu]
    have hv2 : ((toW1pL v : TauCeti.Sobolev1JetLp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) x).fst =
        valueL v x := by
      rw [valueL_apply_eq_w1p_value, hvv]
    have hg1 : ((toW1pL u : TauCeti.Sobolev1JetLp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) x).snd =
        derivL u x := by
      rw [derivL_apply_eq_w1p_gradient, hgu]
    have hg2 : ((toW1pL v : TauCeti.Sobolev1JetLp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) x).snd =
        derivL v x := by
      rw [derivL_apply_eq_w1p_gradient, hgv]
    change ⟪((toW1pL u : TauCeti.Sobolev1JetLp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) x).fst,
        ((toW1pL v : TauCeti.Sobolev1JetLp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) x).fst⟫_ℝ +
      ⟪((toW1pL u : TauCeti.Sobolev1JetLp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) x).snd,
        ((toW1pL v : TauCeti.Sobolev1JetLp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) x).snd⟫_ℝ = _
    rw [hv1, hv2, hg1, hg2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hsnd : ⟪weightedSecondDerivL u, weightedSecondDerivL v⟫_ℝ =
      ∫ x in Set.Ioo (0 : ℝ) 1, weightedSecondDerivL u x * weightedSecondDerivL v x := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  rw [hfst, hsnd]
  ring

/-- Exact squared Hilbert norm decomposition on `DegenerateH2 hσ`. -/
theorem norm_sq_eq (u : DegenerateH2 hσ) :
    ‖u‖ ^ 2 = ‖weightedSecondDerivL u‖ ^ 2 + ‖derivL u‖ ^ 2 + ‖valueL u‖ ^ 2 := by
  rw [← norm_subtypeL, WithLp.prod_norm_sq_eq_of_L2]
  change ‖toW1pL u‖ ^ 2 + ‖weightedSecondDerivL u‖ ^ 2 = _
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (toW1pL u),
    ← valueL_apply_eq_w1p_value, ← derivL_apply_eq_w1p_gradient]
  ring

/-- Norm bound `‖toW1pL u‖ ≤ ‖u‖`. -/
theorem norm_toW1pL_le (u : DegenerateH2 hσ) : ‖toW1pL u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [norm_sq_eq, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (toW1pL u),
    ← valueL_apply_eq_w1p_value, ← derivL_apply_eq_w1p_gradient]
  linarith [sq_nonneg ‖weightedSecondDerivL u‖]

/-- Norm bound `‖valueL u‖ ≤ ‖u‖`. -/
theorem norm_valueL_le (u : DegenerateH2 hσ) : ‖valueL u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq
    (by linarith [norm_sq_eq u, sq_nonneg ‖weightedSecondDerivL u‖, sq_nonneg ‖derivL u‖])
    (norm_nonneg u)

/-- Norm bound `‖derivL u‖ ≤ ‖u‖`. -/
theorem norm_derivL_le (u : DegenerateH2 hσ) : ‖derivL u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq
    (by linarith [norm_sq_eq u, sq_nonneg ‖weightedSecondDerivL u‖, sq_nonneg ‖valueL u‖])
    (norm_nonneg u)

/-- Norm bound `‖weightedSecondDerivL u‖ ≤ ‖u‖`. -/
theorem norm_weightedSecondDerivL_le (u : DegenerateH2 hσ) : ‖weightedSecondDerivL u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq
    (by linarith [norm_sq_eq u, sq_nonneg ‖derivL u‖, sq_nonneg ‖valueL u‖])
    (norm_nonneg u)

end DegenerateH2

end MeasureTheory
