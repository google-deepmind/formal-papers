module

public import PaperLib.Probability.Concentration.MultivariateEsseen
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Complex Multivariate Esseen Anti-Concentration Inequality on $\mathbb{C}^d$

This module defines complex affine-hyperplane non-degeneracy (`IsComplexNonDegenerate`) for
$\mathbb{C}^d$-valued random vectors, proves a real dimension-halving lower bound
$d \le \dim_{\mathbb{R}} \mathrm{span}_{\mathbb{R}} \mathrm{supp}(X_0 - X_1)$ via
linear restriction $\mathrm{Hom}_{\mathbb{C}}(\mathbb{C}^d, \mathbb{C}) \to
\mathrm{Hom}_{\mathbb{R}}(V, \mathbb{C})$, deduces the multivariate Esseen small-ball
anti-concentration bound $O(n^{-d/2})$ on $\mathbb{C}^d$ from the real multivariate Esseen
inequality (`ProbabilityTheory.esseen_multivariate_real_smallBall_le`), and establishes basic
examples showing that a real Rademacher variable satisfies `IsComplexNonDegenerate` while any
constant vector in $\mathbb{C}^d$ ($d \ge 1$) fails it.

## Main declarations

* `ProbabilityTheory.IsComplexNonDegenerate`, `ProbabilityTheory.isComplexNonDegenerate_def`,
  `ProbabilityTheory.isComplexNonDegenerate_iff`: non-degeneracy of a `Fin d → ℂ`-valued random
  vector off every proper complex affine hyperplane.
* `ProbabilityTheory.complexBoxSupport`, `ProbabilityTheory.complexBoxSupport_def`,
  `ProbabilityTheory.finrank_real_span_ge_of_not_subset_complex_hyperplane`,
  `ProbabilityTheory.rank_real_span_ge_of_isComplexNonDegenerate`: polydisc support and the
  dimension-halving lower bound `d ≤ Module.finrank ℝ (Submodule.span ℝ S)`.
* `ProbabilityTheory.esseen_multivariate_complex_smallBall_le`: if `(X n)_{n ≥ 0}` are i.i.d.
  random vectors in `Fin d → ℂ` satisfying `IsComplexNonDegenerate P (X 0)`, then for every
  `r ≥ 0` there exists `C > 0` such that
  `P.real {ω | ∀ j, ‖∑ m ∈ Finset.range n, X m ω j - x j‖ ≤ r} ≤ C / n ^ (d / 2)` for all `n ≥ 1`
  and `x : Fin d → ℂ`.
* `ProbabilityTheory.isComplexNonDegenerate_of_real_rademacher`,
  `ProbabilityTheory.not_isComplexNonDegenerate_of_const`: Rademacher and constant-vector examples
  for `IsComplexNonDegenerate`.

## References

* Marcus Michelen, Xuan-Truong Vu, *Almost sure behavior of the zeros of iterated derivatives of
  random polynomials*, arXiv:2307.06788 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace ProbabilityTheory

section ComplexMultivariateEsseen

/-- A `Fin d → ℂ`-valued random vector `X` on `(Ω, P)` is complex non-degenerate if it is not
supported on any proper complex affine hyperplane `{z | ∑ j, α j * z j = β}` (`α ≠ 0`). -/
@[expose] def IsComplexNonDegenerate {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → (Fin d → ℂ)) : Prop :=
  ∀ (α : Fin d → ℂ) (β : ℂ), α ≠ 0 → P.real {ω | ∑ j : Fin d, α j * X ω j = β} < 1

/-- Unfolding equation for `ProbabilityTheory.IsComplexNonDegenerate`. -/
theorem isComplexNonDegenerate_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → (Fin d → ℂ)) :
    IsComplexNonDegenerate P X =
      ∀ (α : Fin d → ℂ) (β : ℂ), α ≠ 0 → P.real {ω | ∑ j : Fin d, α j * X ω j = β} < 1 :=
  rfl

/-- Characterization of `ProbabilityTheory.IsComplexNonDegenerate` via nonzero `ℂ`-linear forms
`f : (Fin d → ℂ) →ₗ[ℂ] ℂ`. -/
theorem isComplexNonDegenerate_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → (Fin d → ℂ)) :
    IsComplexNonDegenerate P X ↔
      ∀ (f : (Fin d → ℂ) →ₗ[ℂ] ℂ) (β : ℂ), f ≠ 0 → P.real {ω | f (X ω) = β} < 1 := by
  constructor
  · intro h f β hf0
    let α : Fin d → ℂ := fun j ↦ f (Pi.single j 1)
    have hα0 : α ≠ 0 := by
      intro hα
      apply hf0
      refine LinearMap.ext fun z ↦ ?_
      have hz : z = ∑ j : Fin d, z j • Pi.single j (1 : ℂ) := by
        ext k; simp [Pi.single_apply]
      rw [hz, map_sum]
      have hα' : ∀ j, f (Pi.single j 1) = 0 := congr_fun hα
      simp [hα']
    have heq : {ω | f (X ω) = β} = {ω | ∑ j : Fin d, α j * X ω j = β} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      have hXω : X ω = ∑ j : Fin d, X ω j • Pi.single j (1 : ℂ) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hXω]
      rw [map_sum]
      simp [α, smul_eq_mul, mul_comm]
    rw [heq]
    exact h α β hα0
  · intro h α β hα0
    let f : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun z ↦ ∑ j : Fin d, α j * z j
        map_add' := fun a b ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring }
    have hf0 : f ≠ 0 := by
      intro hf
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα0
      have hpi : f (Pi.single j₀ 1) = 0 := by rw [hf]; simp
      have hpi_eq : f (Pi.single j₀ 1) = α j₀ := by simp [f, Pi.single_apply]
      exact hj₀ (hpi_eq.symm.trans hpi)
    exact h f β hf0

/-- Open-polydisc support set of a measure on `Fin d → ℂ`. -/
@[expose] def complexBoxSupport {d : ℕ} (μ : Measure (Fin d → ℂ)) : Set (Fin d → ℂ) :=
  {y | ∀ ε : ℝ, 0 < ε → 0 < μ.real {z | ∀ j : Fin d, ‖z j - y j‖ < ε}}

/-- Unfolding equation for `ProbabilityTheory.complexBoxSupport`. -/
theorem complexBoxSupport_def {d : ℕ} (μ : Measure (Fin d → ℂ)) :
    complexBoxSupport μ =
      {y | ∀ ε : ℝ, 0 < ε → 0 < μ.real {z | ∀ j : Fin d, ‖z j - y j‖ < ε}} :=
  rfl

/-- Dimension-halving real span bound: if `S : Set (Fin d → ℂ)` is not contained in any proper
complex linear hyperplane, then `d ≤ Module.finrank ℝ (Submodule.span ℝ S)`. -/
theorem finrank_real_span_ge_of_not_subset_complex_hyperplane {d : ℕ} {S : Set (Fin d → ℂ)}
    (hS : ∀ α : Fin d → ℂ, α ≠ 0 → ¬ ∀ y ∈ S, ∑ j : Fin d, α j * y j = 0) :
    d ≤ Module.finrank ℝ (Submodule.span ℝ S) := by
  by_contra! hlt
  let V : Submodule ℝ (Fin d → ℂ) := Submodule.span ℝ S
  let res : ((Fin d → ℂ) →ₗ[ℂ] ℂ) →ₗ[ℝ] (V →ₗ[ℝ] ℂ) :=
    { toFun := fun φ ↦ (φ.restrictScalars ℝ).comp V.subtype
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hfin_dom : Module.finrank ℝ ((Fin d → ℂ) →ₗ[ℂ] ℂ) = 2 * d := by
    have h1 := Module.finrank_mul_finrank ℝ ℂ ((Fin d → ℂ) →ₗ[ℂ] ℂ)
    rw [Complex.finrank_real_complex, Module.finrank_linearMap_self,
      Module.finrank_fin_fun] at h1
    exact h1.symm
  have hfin_cod : Module.finrank ℝ (V →ₗ[ℝ] ℂ) = Module.finrank ℝ V * 2 := by
    rw [Module.finrank_linearMap, Complex.finrank_real_complex]
  have hfin_lt : Module.finrank ℝ (V →ₗ[ℝ] ℂ) < Module.finrank ℝ ((Fin d → ℂ) →ₗ[ℂ] ℂ) := by
    dsimp only [V] at hfin_cod ⊢
    omega
  have hker_ne : LinearMap.ker res ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective res := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨φ, hφ_ker, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let α : Fin d → ℂ := fun j ↦ φ (Pi.single j 1)
  have hα0 : α ≠ 0 := by
    intro hα
    apply hφ0
    refine LinearMap.ext fun z ↦ ?_
    have hz : z = ∑ j : Fin d, z j • Pi.single j (1 : ℂ) := by
      ext k; simp [Pi.single_apply]
    rw [hz, map_sum]
    have hα' : ∀ j, φ (Pi.single j 1) = 0 := congr_fun hα
    simp [hα']
  refine hS α hα0 fun y hy ↦ ?_
  have hφy : φ y = 0 := by
    have : res φ ⟨y, Submodule.subset_span hy⟩ = 0 := by rw [LinearMap.mem_ker.mp hφ_ker]; rfl
    exact this
  have hy_eq : y = ∑ j : Fin d, y j • Pi.single j (1 : ℂ) := by
    ext k; simp [Pi.single_apply]
  rw [hy_eq, map_sum] at hφy
  simpa [α, smul_eq_mul, mul_comm] using hφy

private lemma measureReal_ne_zero_of_subset_complexBoxSupport {d : ℕ}
    {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ] {α : Fin d → ℂ}
    (hα : ∀ y ∈ complexBoxSupport μ, ∑ j : Fin d, α j * y j = 0) :
    μ.real {y : Fin d → ℂ | ∑ j : Fin d, α j * y j ≠ 0} = 0 := by
  let Q : Set ((Fin d → ℚ × ℚ) × ℕ) :=
    {p | μ.real {z : Fin d → ℂ |
      ∀ j, ‖z j - ⟨(p.1 j).1, (p.1 j).2⟩‖ < 1 / ((p.2 : ℝ) + 1)} = 0}
  have hsub : {y : Fin d → ℂ | ∑ j : Fin d, α j * y j ≠ 0} ⊆
      ⋃ p ∈ Q, {z : Fin d → ℂ |
        ∀ j, ‖z j - ⟨(p.1 j).1, (p.1 j).2⟩‖ < 1 / ((p.2 : ℝ) + 1)} := by
    intro y hy
    have hnot : y ∉ complexBoxSupport μ := fun hmem ↦ hy (hα y hmem)
    simp only [complexBoxSupport, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
    obtain ⟨ε, hε, hμ0⟩ := hnot
    have hμeq : μ.real {z : Fin d → ℂ | ∀ j, ‖z j - y j‖ < ε} = 0 :=
      le_antisymm hμ0 measureReal_nonneg
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    set R : ℝ := 1 / ((m : ℝ) + 1)
    have hR_pos : 0 < R := by positivity
    have h2R_lt : 2 * R < ε := by
      have hm1 : 2 / ε < (m : ℝ) + 1 := lt_trans hm (lt_add_one _)
      have h2lt : 2 < ((m : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hm1
      dsimp only [R]
      rw [mul_one_div, div_lt_iff₀ hm_pos]
      linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / R)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have h2δ_lt : 2 * δ < R := by
      have hk1 : 2 / R < (k : ℝ) + 1 := lt_trans hk (lt_add_one _)
      have h2lt : 2 < ((k : ℝ) + 1) * R := (div_lt_iff₀ hR_pos).mp hk1
      dsimp only [δ]
      rw [mul_one_div, div_lt_iff₀ hk_pos]
      linarith
    have hrat_re : ∀ j : Fin d, ∃ q1 : ℚ, |(y j).re - (q1 : ℝ)| < δ :=
      fun j ↦ exists_rat_near (y j).re hδ_pos
    have hrat_im : ∀ j : Fin d, ∃ q2 : ℚ, |(y j).im - (q2 : ℝ)| < δ :=
      fun j ↦ exists_rat_near (y j).im hδ_pos
    choose q1 hq1 using hrat_re
    choose q2 hq2 using hrat_im
    let q : Fin d → ℚ × ℚ := fun j ↦ (q1 j, q2 j)
    have hdist_q : ∀ j : Fin d, ‖(⟨(q j).1, (q j).2⟩ : ℂ) - y j‖ < 2 * δ := by
      intro j
      have hnorm_le := Complex.norm_le_abs_re_add_abs_im ((⟨(q j).1, (q j).2⟩ : ℂ) - y j)
      simp only [Complex.sub_re, Complex.sub_im, q] at hnorm_le
      have h1 : |(q1 j : ℝ) - (y j).re| < δ := by simpa [abs_sub_comm] using hq1 j
      have h2 : |(q2 j : ℝ) - (y j).im| < δ := by simpa [abs_sub_comm] using hq2 j
      linarith
    have hbox_sub : {z : Fin d → ℂ | ∀ j, ‖z j - ⟨(q j).1, (q j).2⟩‖ < R} ⊆
        {z : Fin d → ℂ | ∀ j, ‖z j - y j‖ < ε} := by
      intro z hz j
      have htri : ‖z j - y j‖ ≤
          ‖z j - ⟨(q j).1, (q j).2⟩‖ + ‖(⟨(q j).1, (q j).2⟩ : ℂ) - y j‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (z j - ⟨(q j).1, (q j).2⟩) ((⟨(q j).1, (q j).2⟩ : ℂ) - y j)
      linarith [hz j, hdist_q j]
    have hpQ : (q, m) ∈ Q := by
      simp only [Q, Set.mem_ofPred_eq]
      exact le_antisymm
        ((measureReal_mono hbox_sub (measure_ne_top μ _)).trans hμeq.le) measureReal_nonneg
    refine Set.mem_biUnion hpQ fun j ↦ ?_
    rw [norm_sub_rev]
    dsimp only [R] at h2δ_lt
    exact (hdist_q j).trans h2δ_lt
  have hnull : μ.real (⋃ p ∈ Q, {z : Fin d → ℂ |
      ∀ j, ‖z j - ⟨(p.1 j).1, (p.1 j).2⟩‖ < 1 / ((p.2 : ℝ) + 1)}) = 0 := by
    rw [measureReal_eq_zero_iff (measure_ne_top μ _)]
    refine (measure_biUnion_null_iff
      (Set.countable_coe_iff.mpr (Set.to_countable Q))).mpr fun p hp ↦ ?_
    rw [← measureReal_eq_zero_iff (measure_ne_top μ _)]
    exact hp
  exact le_antisymm
    ((measureReal_mono hsub (measure_ne_top μ _)).trans hnull.le) measureReal_nonneg

private lemma not_subset_complex_hyperplane_of_isComplexNonDegenerate {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ X₁ : Ω → (Fin d → ℂ)} (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hnondeg : IsComplexNonDegenerate P X₀) :
    ∀ α : Fin d → ℂ, α ≠ 0 →
      ¬ ∀ y ∈ complexBoxSupport ((P.prod P).map fun q : Ω × Ω ↦ X₀ q.1 - X₁ q.2),
        ∑ j : Fin d, α j * y j = 0 := by
  let Y : Ω × Ω → (Fin d → ℂ) := fun q ↦ X₀ q.1 - X₁ q.2
  have hY : Measurable Y := hX₀.comp measurable_fst |>.sub (hX₁.comp measurable_snd)
  let μY : Measure (Fin d → ℂ) := (P.prod P).map Y
  intro α hα0 hsupp
  have hμ_null : μY.real {y : Fin d → ℂ | ∑ j : Fin d, α j * y j ≠ 0} = 0 :=
    measureReal_ne_zero_of_subset_complexBoxSupport hsupp
  have hset_meas : MeasurableSet {y : Fin d → ℂ | ∑ j : Fin d, α j * y j ≠ 0} :=
    (isOpen_ne.preimage (by fun_prop : Continuous fun y : Fin d → ℂ ↦ ∑ j, α j * y j)).measurableSet
  have hP2_null : (P.prod P).real {q : Ω × Ω | ∑ j : Fin d, α j * Y q j ≠ 0} = 0 := by
    have hpre : Y ⁻¹' {y : Fin d → ℂ | ∑ j : Fin d, α j * y j ≠ 0} =
        {q : Ω × Ω | ∑ j : Fin d, α j * Y q j ≠ 0} := rfl
    rw [← hpre]
    simpa only [μY, measureReal_def, Measure.map_apply hY hset_meas] using hμ_null
  have hP2_zero : (P.prod P) {q : Ω × Ω | ∑ j : Fin d, α j * Y q j ≠ 0} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hP2_null
  have hmeas_q : MeasurableSet {q : Ω × Ω | ∑ j : Fin d, α j * Y q j ≠ 0} := hY hset_meas
  have hind_meas :
      Measurable ({q : Ω × Ω | ∑ j : Fin d, α j * Y q j ≠ 0}.indicator (1 : Ω × Ω → ℝ≥0∞)) :=
    measurable_const.indicator hmeas_q
  have hlint0 :
      ∫⁻ q, {q : Ω × Ω | ∑ j : Fin d, α j * Y q j ≠ 0}.indicator (1 : Ω × Ω → ℝ≥0∞) q
        ∂(P.prod P) = 0 := by
    rw [lintegral_indicator_one hmeas_q]
    exact hP2_zero
  rw [lintegral_prod_symm _ hind_meas.aemeasurable,
    lintegral_eq_zero_iff hind_meas.lintegral_prod_left'] at hlint0
  obtain ⟨ω₂, hω₂⟩ := hlint0.exists
  dsimp only at hω₂
  have hslice_meas :
      MeasurableSet {ω₁ : Ω | (ω₁, ω₂) ∈ {q : Ω × Ω | ∑ j : Fin d, α j * Y q j ≠ 0}} :=
    hmeas_q.preimage (measurable_id.prodMk measurable_const)
  have hslice_eq :
      (fun ω₁ : Ω ↦
        {q : Ω × Ω | ∑ j : Fin d, α j * Y q j ≠ 0}.indicator (1 : Ω × Ω → ℝ≥0∞) (ω₁, ω₂)) =
      {ω₁ : Ω | (ω₁, ω₂) ∈ {q : Ω × Ω | ∑ j : Fin d, α j * Y q j ≠ 0}}.indicator 1 := by
    ext ω₁; simp [Set.indicator]
  rw [hslice_eq, lintegral_indicator_one hslice_meas] at hω₂
  let β : ℂ := ∑ j : Fin d, α j * X₁ ω₂ j
  have hcomp_eq : {ω₁ : Ω | ∑ j : Fin d, α j * X₀ ω₁ j = β}ᶜ =
      {ω₁ : Ω | (ω₁, ω₂) ∈ {q : Ω × Ω | ∑ j : Fin d, α j * Y q j ≠ 0}} := by
    ext ω₁
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ne_eq, Y, Pi.sub_apply, β]
    have hdiff : ∑ j : Fin d, α j * (X₀ ω₁ j - X₁ ω₂ j) =
        (∑ j : Fin d, α j * X₀ ω₁ j) - ∑ j : Fin d, α j * X₁ ω₂ j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hdiff, sub_eq_zero]
  have hmeas_c : MeasurableSet {ω₁ : Ω | ∑ j : Fin d, α j * X₀ ω₁ j = β} :=
    (isClosed_singleton.measurableSet).preimage
      ((by fun_prop : Continuous fun y : Fin d → ℂ ↦ ∑ j, α j * y j).measurable.comp hX₀)
  have hP_compl : P.real {ω₁ : Ω | ∑ j : Fin d, α j * X₀ ω₁ j = β}ᶜ = 0 := by
    rw [hcomp_eq, measureReal_def, hω₂, Pi.zero_apply, ENNReal.toReal_zero]
  have hsum_one : P.real {ω₁ : Ω | ∑ j : Fin d, α j * X₀ ω₁ j = β} +
      P.real {ω₁ : Ω | ∑ j : Fin d, α j * X₀ ω₁ j = β}ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hmeas_c, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  have hP_one : P.real {ω₁ : Ω | ∑ j : Fin d, α j * X₀ ω₁ j = β} = 1 := by linarith
  exact (hnondeg α β hα0).ne hP_one

/-- If `X₀` is complex non-degenerate on `(Ω, P)` and `X₁` is measurable, then the real span of the
support of `X₀ - X₁` in `Fin d → ℂ` has real dimension at least `d`. -/
theorem rank_real_span_ge_of_isComplexNonDegenerate {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ X₁ : Ω → (Fin d → ℂ)}
    (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hnondeg : IsComplexNonDegenerate P X₀) :
    d ≤ Module.finrank ℝ
      (Submodule.span ℝ (complexBoxSupport ((P.prod P).map fun q : Ω × Ω ↦ X₀ q.1 - X₁ q.2))) :=
  finrank_real_span_ge_of_not_subset_complex_hyperplane
    (not_subset_complex_hyperplane_of_isComplexNonDegenerate hX₀ hX₁ hnondeg)

/-- **Multivariate Esseen anti-concentration inequality on $\mathbb{C}^d$**: if `(X n)_{n ≥ 0}` are
i.i.d. random vectors in `Fin d → ℂ` not supported on any proper complex affine hyperplane
(`IsComplexNonDegenerate P (X 0)`), then for every `r ≥ 0` there exists `C > 0` such that for all
`n ≥ 1` and all `x : Fin d → ℂ`,
`P.real {ω | ∀ j, ‖∑ m ∈ Finset.range n, X m ω j - x j‖ ≤ r} ≤ C / n ^ (d / 2)`. -/
theorem esseen_multivariate_complex_smallBall_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → (Fin d → ℂ)}
    (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hnondeg : IsComplexNonDegenerate P (X 0))
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : Fin d → ℂ,
      P.real {ω | ∀ j : Fin d, ‖∑ m ∈ Finset.range n, X m ω j - x j‖ ≤ r} ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2) := by
  let S : Set (Fin d → ℂ) :=
    complexBoxSupport ((P.prod P).map fun q : Ω × Ω ↦ X 0 q.1 - X 0 q.2)
  have hrank : d ≤ Module.finrank ℝ (Submodule.span ℝ S) :=
    rank_real_span_ge_of_isComplexNonDegenerate (hmeas 0) (hmeas 0) hnondeg
  obtain ⟨b, hbS, hb_span, hb_li⟩ := exists_linearIndependent ℝ S
  have hfin : Finite b := hb_li.finite
  have : Fintype b := Fintype.ofFinite b
  have hd_le_card : d ≤ Fintype.card b := by
    have hcard_eq : Fintype.card b = Module.finrank ℝ (Submodule.span ℝ b) := by
      rw [finrank_span_set_eq_card (R := ℝ) (M := Fin d → ℂ) hb_li, Set.toFinset_card]
    have hspan_le : Module.finrank ℝ (Submodule.span ℝ S) ≤
        Module.finrank ℝ (Submodule.span ℝ b) :=
      Submodule.finrank_mono hb_span.ge
    omega
  let emb : Fin d ↪ b :=
    Function.Embedding.trans (Fin.castLEEmb hd_le_card) (Fintype.equivFin b).symm.toEmbedding
  let w : Fin d → (Fin d → ℂ) := fun k ↦ (emb k).val
  have hw_li : LinearIndependent ℝ w :=
    hb_li.comp (fun k ↦ emb k) emb.injective
  have hw_supp : ∀ k : Fin d, w k ∈ S := fun k ↦ hbS (emb k).property
  let rdot : (Fin d → ℂ) → (Fin d → ℂ) → ℝ := fun a b ↦
    ∑ j : Fin d, ((a j).re * (b j).re + (a j).im * (b j).im)
  let π : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun z k ↦ rdot (w k) z
      map_add' := fun a b ↦ by
        ext k; simp only [rdot, Pi.add_apply, Complex.add_re, Complex.add_im]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      map_smul' := fun c a ↦ by
        ext k; simp only [rdot, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, RingHom.id_apply,
          smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hπ_meas : Measurable π := by
    change Measurable fun z : Fin d → ℂ ↦ fun k : Fin d ↦ rdot (w k) z
    fun_prop
  let Z : ℕ → Ω → (Fin d → ℝ) := fun m ω ↦ π (X m ω)
  have hZ_meas : ∀ m, Measurable (Z m) := fun m ↦ hπ_meas.comp (hmeas m)
  have hZ_indep : iIndepFun Z P := hindep.comp (fun _ ↦ π) (fun _ ↦ hπ_meas)
  have hZ_ident : ∀ m, IdentDistrib (Z m) (Z 0) P P := fun m ↦ (hident m).comp hπ_meas
  have hZ_nondeg : ∀ (u : Fin d → ℝ) (c : ℝ), u ≠ 0 → P.real {ω | ∑ k, u k * Z 0 ω k = c} < 1 := by
    intro u c hu0
    by_contra! hge
    have hP_one : P.real {ω | ∑ k, u k * Z 0 ω k = c} = 1 := le_antisymm measureReal_le_one hge
    have hmeas_c : MeasurableSet {ω | ∑ k, u k * Z 0 ω k = c} :=
      (isClosed_singleton.measurableSet).preimage
        ((by fun_prop : Continuous fun y : Fin d → ℝ ↦ ∑ k, u k * y k).measurable.comp
          (hZ_meas 0))
    have hP_compl : P {ω | ∑ k, u k * Z 0 ω k = c}ᶜ = 0 := by
      have hsum : P.real {ω | ∑ k, u k * Z 0 ω k = c} +
          P.real {ω | ∑ k, u k * Z 0 ω k = c}ᶜ = 1 := by
        rw [measureReal_add_measureReal_compl hmeas_c, measureReal_def, measure_univ,
          ENNReal.toReal_one]
      have hrc : P.real {ω | ∑ k, u k * Z 0 ω k = c}ᶜ = 0 := by linarith
      exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hrc
    let w₀ : Fin d → ℂ := ∑ k : Fin d, u k • w k
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      exact hu0 (funext (Fintype.linearIndependent_iff.mp hw_li u h0))
    have hlin_eq : ∀ z : Fin d → ℂ, ∑ k : Fin d, u k * π z k = rdot w₀ z := by
      intro z
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, rdot, w₀, Finset.sum_apply, Pi.smul_apply,
        Complex.real_smul, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hae1 : ∀ᵐ ω₁ ∂P, rdot w₀ (X 0 ω₁) = c := by
      rw [ae_iff]
      have : {ω₁ | ¬ rdot w₀ (X 0 ω₁) = c} = {ω₁ | ∑ k, u k * Z 0 ω₁ k = c}ᶜ := by
        ext ω₁; simp [Z, hlin_eq]
      rw [this]; exact hP_compl
    have hP2_ae : ∀ᵐ q : Ω × Ω ∂(P.prod P), rdot w₀ (X 0 q.1 - X 0 q.2) = 0 := by
      have hmeas_q : MeasurableSet {q : Ω × Ω | rdot w₀ (X 0 q.1 - X 0 q.2) = 0} :=
        (isClosed_singleton.measurableSet).preimage
          (by fun_prop : Measurable fun q : Ω × Ω ↦ rdot w₀ (X 0 q.1 - X 0 q.2))
      rw [Measure.ae_prod_iff_ae_ae hmeas_q]
      filter_upwards [hae1] with ω₁ hω₁
      filter_upwards [hae1] with ω₂ hω₂
      have hsub : rdot w₀ (X 0 ω₁ - X 0 ω₂) = rdot w₀ (X 0 ω₁) - rdot w₀ (X 0 ω₂) := by
        simp only [rdot, Pi.sub_apply, Complex.sub_re, Complex.sub_im, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub, hω₁, hω₂, sub_self]
    let μY : Measure (Fin d → ℂ) := (P.prod P).map (fun q : Ω × Ω ↦ X 0 q.1 - X 0 q.2)
    have hY_meas : Measurable (fun q : Ω × Ω ↦ X 0 q.1 - X 0 q.2) :=
      (hmeas 0).comp measurable_fst |>.sub ((hmeas 0).comp measurable_snd)
    have hμY_ae : ∀ᵐ y ∂μY, rdot w₀ y = 0 :=
      (ae_map_iff hY_meas.aemeasurable
        ((isClosed_singleton.measurableSet).preimage
          (by fun_prop : Continuous fun y : Fin d → ℂ ↦ rdot w₀ y).measurable)).mpr hP2_ae
    have hwk_orth : ∀ k : Fin d, rdot w₀ (w k) = 0 := by
      intro k
      by_contra hne
      let δ : ℝ := |rdot w₀ (w k)| / (2 * (∑ j : Fin d, ‖w₀ j‖) + 1)
      have hδ_pos : 0 < δ := by positivity
      have hbox_pos := hw_supp k δ hδ_pos
      have hdisj : Disjoint {y : Fin d → ℂ | rdot w₀ y = 0}
          {z : Fin d → ℂ | ∀ j : Fin d, ‖z j - w k j‖ < δ} := by
        rw [Set.disjoint_left]
        intro z hz0 hzbox
        have hdiff : |rdot w₀ z - rdot w₀ (w k)| ≤ (2 * ∑ j : Fin d, ‖w₀ j‖) * δ := by
          have heq : rdot w₀ z - rdot w₀ (w k) = rdot w₀ (z - w k) := by
            simp only [rdot, Pi.sub_apply, Complex.sub_re, Complex.sub_im, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [heq]
          calc
            |rdot w₀ (z - w k)| ≤ ∑ j : Fin d, |(w₀ j).re * (z j - w k j).re +
                (w₀ j).im * (z j - w k j).im| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin d, 2 * ‖w₀ j‖ * δ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hre_le : |(w₀ j).re| ≤ ‖w₀ j‖ := Complex.abs_re_le_norm _
              have him_le : |(w₀ j).im| ≤ ‖w₀ j‖ := Complex.abs_im_le_norm _
              have hre_z : |(z j - w k j).re| ≤ ‖z j - w k j‖ := Complex.abs_re_le_norm _
              have him_z : |(z j - w k j).im| ≤ ‖z j - w k j‖ := Complex.abs_im_le_norm _
              have habs_add := abs_add_le ((w₀ j).re * (z j - w k j).re)
                ((w₀ j).im * (z j - w k j).im)
              rw [abs_mul, abs_mul] at habs_add
              have h1 : |(w₀ j).re| * |(z j - w k j).re| ≤ ‖w₀ j‖ * δ :=
                mul_le_mul hre_le (hre_z.trans (hzbox j).le) (abs_nonneg _) (norm_nonneg _)
              have h2 : |(w₀ j).im| * |(z j - w k j).im| ≤ ‖w₀ j‖ * δ :=
                mul_le_mul him_le (him_z.trans (hzbox j).le) (abs_nonneg _) (norm_nonneg _)
              linarith
            _ = (2 * ∑ j : Fin d, ‖w₀ j‖) * δ := by
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hz0, zero_sub, abs_neg] at hdiff
        have hlt_abs : (2 * ∑ j : Fin d, ‖w₀ j‖) * δ < |rdot w₀ (w k)| := by
          dsimp only [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_pos.mpr hne]
        linarith
      have hnull_box : μY {z : Fin d → ℂ | ∀ j : Fin d, ‖z j - w k j‖ < δ} = 0 :=
        measure_mono_null (Set.subset_compl_iff_disjoint_left.mpr hdisj) (ae_iff.mp hμY_ae)
      rw [measureReal_def, hnull_box, ENNReal.toReal_zero] at hbox_pos
      exact lt_irrefl 0 hbox_pos
    have hself : rdot w₀ w₀ = 0 := by
      have : rdot w₀ w₀ = ∑ k : Fin d, u k * rdot w₀ (w k) := by
        simp only [rdot, w₀, Finset.sum_apply, Pi.smul_apply, Complex.real_smul,
          Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [mul_add, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this]
      simp [hwk_orth]
    apply hw₀_ne
    ext j
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ by
      nlinarith [sq_nonneg (w₀ i).re, sq_nonneg (w₀ i).im])).mp hself
    have hj0 := hall0 j (Finset.mem_univ j)
    apply Complex.ext <;> simp <;>
      nlinarith [sq_nonneg (w₀ j).re, sq_nonneg (w₀ j).im]
  let M : ℝ := 2 * (∑ k : Fin d, ∑ j : Fin d, ‖w k j‖) + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨C, hC_pos, hreal_esseen⟩ :=
    esseen_multivariate_real_smallBall_le hZ_meas hZ_indep hZ_ident hZ_nondeg
      (mul_nonneg hM_pos.le hr)
  refine ⟨C, hC_pos, fun n hn x ↦ ?_⟩
  have hsub : {ω | ∀ j : Fin d, ‖∑ m ∈ Finset.range n, X m ω j - x j‖ ≤ r} ⊆
      {ω | ∀ k : Fin d, |∑ m ∈ Finset.range n, Z m ω k - π x k| ≤ M * r} := by
    intro ω hω k
    have hlin : (∑ m ∈ Finset.range n, Z m ω k) - π x k =
        rdot (w k) (fun j ↦ ∑ m ∈ Finset.range n, X m ω j - x j) := by
      have : ∑ m ∈ Finset.range n, Z m ω k = π (fun j ↦ ∑ m ∈ Finset.range n, X m ω j) k := by
        simp only [Z, π, LinearMap.coe_mk, AddHom.coe_mk, rdot, Complex.re_sum, Complex.im_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_add_distrib]
      rw [this]
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, rdot, Complex.sub_re, Complex.sub_im,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin]
    calc
      |rdot (w k) (fun j ↦ ∑ m ∈ Finset.range n, X m ω j - x j)| ≤
          ∑ j : Fin d, |(w k j).re * (∑ m ∈ Finset.range n, X m ω j - x j).re +
            (w k j).im * (∑ m ∈ Finset.range n, X m ω j - x j).im| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, 2 * ‖w k j‖ * r := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hre_w : |(w k j).re| ≤ ‖w k j‖ := Complex.abs_re_le_norm _
        have him_w : |(w k j).im| ≤ ‖w k j‖ := Complex.abs_im_le_norm _
        have hre_d : |(∑ m ∈ Finset.range n, X m ω j - x j).re| ≤
            ‖∑ m ∈ Finset.range n, X m ω j - x j‖ := Complex.abs_re_le_norm _
        have him_d : |(∑ m ∈ Finset.range n, X m ω j - x j).im| ≤
            ‖∑ m ∈ Finset.range n, X m ω j - x j‖ := Complex.abs_im_le_norm _
        have habs_add := abs_add_le
          ((w k j).re * (∑ m ∈ Finset.range n, X m ω j - x j).re)
          ((w k j).im * (∑ m ∈ Finset.range n, X m ω j - x j).im)
        rw [abs_mul, abs_mul] at habs_add
        have h1 : |(w k j).re| * |(∑ m ∈ Finset.range n, X m ω j - x j).re| ≤ ‖w k j‖ * r :=
          mul_le_mul hre_w (hre_d.trans (hω j)) (abs_nonneg _) (norm_nonneg _)
        have h2 : |(w k j).im| * |(∑ m ∈ Finset.range n, X m ω j - x j).im| ≤ ‖w k j‖ * r :=
          mul_le_mul him_w (him_d.trans (hω j)) (abs_nonneg _) (norm_nonneg _)
        linarith
      _ ≤ M * r := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hr
        have h1 : ∑ j : Fin d, ‖w k j‖ ≤ ∑ m : Fin d, ∑ j : Fin d, ‖w m j‖ :=
          Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ k)
        linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (hreal_esseen n hn (π x))

end ComplexMultivariateEsseen

/-! ### Examples -/

section Examples

/-- A real symmetric `±1`-valued random variable embedded in `Fin 1 → ℂ` is complex non-degenerate
(`IsComplexNonDegenerate`). -/
theorem isComplexNonDegenerate_of_real_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hplus : P.real {ω | ξ ω = 1} = 1 / 2)
    (hminus : P.real {ω | ξ ω = -1} = 1 / 2) :
    IsComplexNonDegenerate P (fun ω (_ : Fin 1) ↦ (ξ ω : ℂ)) := by
  intro α β hα0
  have hα_ne : α 0 ≠ 0 := fun h0 ↦ hα0 (by ext j; fin_cases j; exact h0)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  by_cases hβ : α 0 * (1 : ℂ) = β
  · have hdisj : Disjoint {ω | α 0 * (ξ ω : ℂ) = β} {ω | ξ ω = -1} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      rw [h2, Complex.ofReal_neg, Complex.ofReal_one] at h1
      have : α 0 * 2 = 0 := by linear_combination hβ - h1
      exact hα_ne (mul_eq_zero.mp this |>.resolve_right two_ne_zero)
    have hm2 : MeasurableSet {ω | ξ ω = -1} := (isClosed_singleton.measurableSet).preimage hξ
    have hunion : P.real ({ω | α 0 * (ξ ω : ℂ) = β} ∪ {ω | ξ ω = -1}) ≤ 1 := measureReal_le_one
    rw [measureReal_union hdisj hm2 (measure_ne_top P _) (measure_ne_top P _), hminus] at hunion
    linarith
  · have hdisj : Disjoint {ω | α 0 * (ξ ω : ℂ) = β} {ω | ξ ω = 1} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      rw [h2, Complex.ofReal_one] at h1
      exact hβ h1
    have hm2 : MeasurableSet {ω | ξ ω = 1} := (isClosed_singleton.measurableSet).preimage hξ
    have hunion : P.real ({ω | α 0 * (ξ ω : ℂ) = β} ∪ {ω | ξ ω = 1}) ≤ 1 := measureReal_le_one
    rw [measureReal_union hdisj hm2 (measure_ne_top P _) (measure_ne_top P _), hplus] at hunion
    linarith

/-- For `1 ≤ d`, any constant `Fin d → ℂ`-valued random vector fails `IsComplexNonDegenerate`. -/
theorem not_isComplexNonDegenerate_of_const {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : Fin d → ℂ) :
    ¬ IsComplexNonDegenerate P (fun _ : Ω ↦ c) := by
  intro hnd
  let j₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  let α : Fin d → ℂ := Pi.single j₀ 1
  have hα0 : α ≠ 0 := by
    intro h0
    have : α j₀ = 0 := by rw [h0]; rfl
    simp [α] at this
  have hlt := hnd α (∑ j : Fin d, α j * c j) hα0
  simp only [Set.ofPred_true, measureReal_def, measure_univ, ENNReal.toReal_one] at hlt
  exact lt_irrefl 1 hlt

end Examples

end ProbabilityTheory
