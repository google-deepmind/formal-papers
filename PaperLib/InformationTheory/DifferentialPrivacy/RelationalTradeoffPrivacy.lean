/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Gaussian

/-!
# Relational $f$-Differential Privacy and $(\varepsilon, \delta)$-DP Trade-off Equivalence

This module extends `PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy`
with:
1. Relation-general $f$-differential privacy (`InformationTheory.IsAdjacentFDP`) and Gaussian
   differential privacy (`InformationTheory.IsAdjacentGDP`) for an arbitrary dataset domain `D`
   and adjacency relation `Adj : D → D → Prop`, together with their equivalences with
   `InformationTheory.IsFDP` and `InformationTheory.IsGDP` on `Fin n → Z`.
2. The explicit $(\varepsilon, \delta)$-DP trade-off curve `InformationTheory.approxDPTradeoff`,
   its `InformationTheory.IsTradeoffFunction` witness for $\varepsilon, \delta \ge 0$, and the
   Wasserman--Zhou / Dong--Roth--Su characterization of
   `InformationTheory.IsApproxIndistinguishable` and
   `InformationTheory.IsDifferentiallyPrivate`.
3. Pairwise primal--dual equivalence between symmetric $G_\mu$ trade-off bounds and
   $(\varepsilon, \delta_\mu(\varepsilon))$-indistinguishability via
   `InformationTheory.gdpDelta`.

All results are proved under standard Lean axioms.

## Main definitions

* `InformationTheory.IsAdjacentFDP`: relation-general $f$-differential privacy under an arbitrary
  adjacency relation `Adj : D → D → Prop`.
* `InformationTheory.IsAdjacentGDP`: relation-general $\mu$-Gaussian differential privacy.
* `InformationTheory.approxDPTradeoff`: explicit $(\varepsilon, \delta)$-DP trade-off curve
  $f_{\varepsilon, \delta}(\alpha) = \max(0, \max(1 - \delta - e^\varepsilon \alpha,
  (1 - \delta - \alpha) e^{-\varepsilon}))$.

## Main results

* `InformationTheory.isFDP_iff_isAdjacentFDP`, `InformationTheory.isGDP_iff_isAdjacentGDP`:
  equivalences with fixed-length product-dataset privacy under `AdjacentDatasets`.
* `InformationTheory.IsAdjacentFDP.mono`, `InformationTheory.IsAdjacentFDP.map`,
  `InformationTheory.IsAdjacentFDP.comp_kernel`, `InformationTheory.IsAdjacentGDP.mono`,
  `InformationTheory.IsAdjacentGDP.map`, `InformationTheory.isAdjacentGDP_gaussianScalar`:
  monotonicity, post-processing invariance, and scalar Gaussian mechanism guarantee.
* `InformationTheory.isTradeoffFunction_approxDPTradeoff`: $f_{\varepsilon, \delta}$ is a valid
  trade-off function for $\varepsilon, \delta \ge 0$.
* `InformationTheory.isApproxIndistinguishable_iff_approxDPTradeoff_le`,
  `InformationTheory.isDifferentiallyPrivate_iff_isFDP`: Wasserman--Zhou / Dong--Roth--Su
  characterizations of approximate indistinguishability and $(\varepsilon, \delta)$-DP.
* `InformationTheory.gaussianTradeoff_le_iff_forall_isApproxIndistinguishable`,
  `InformationTheory.isGaussianDP_iff_forall_approxDP`: primal--dual equivalences between
  $\mu$-GDP and the $(\varepsilon, \delta_\mu(\varepsilon))$-DP family.

## References

* J. Dong, A. Roth, and W. Su, *Gaussian Differential Privacy*, J. R. Stat. Soc. Ser. B (2022),
  doi:10.1111/rssb.12454, arXiv:1905.02383.
* L. Wasserman and S. Zhou, *A Statistical Framework for Differential Privacy*, J. Amer. Statist.
  Assoc. (2010), doi:10.1198/jasa.2009.tm08651, arXiv:0811.2501.
* B. Balle and Y.-X. Wang, *Improving the Gaussian Mechanism for Differential Privacy: Analytical
  Calibration and Optimal Denoising*, ICML 2018, arXiv:1805.06530.
* C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*, Found. Trends Theor.
  Comput. Sci. 9 (2014), 211–407, doi:10.1561/0400000042.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge Univ. Press,
  2025, doi:10.1017/9781108966351, ISBN 978-1-108-83290-8.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

open PaperLib.InformationTheory

namespace InformationTheory

/-! ### Relation-general $f$-differential privacy and Gaussian differential privacy -/

/-- Relation-general $f$-differential privacy (`IsAdjacentFDP`) under adjacency
`Adj : D → D → Prop`: for all $d \sim d'$ and $\alpha \in [0, 1]$,
$f(\alpha) \le T(M(d), M(d'))(\alpha)$. -/
def IsAdjacentFDP {D X : Type*} [MeasurableSpace X] (Adj : D → D → Prop) (M : D → Measure X)
    (f : ℝ → ℝ) : Prop :=
  ∀ ⦃d d' : D⦄, Adj d d' → ∀ α ∈ Set.Icc (0 : ℝ) 1, f α ≤ tradeoff (M d) (M d') α

/-- Definitional unfolding of `InformationTheory.IsAdjacentFDP`. -/
lemma isAdjacentFDP_def {D X : Type*} [MeasurableSpace X] (Adj : D → D → Prop) (M : D → Measure X)
    (f : ℝ → ℝ) : IsAdjacentFDP Adj M f = (∀ ⦃d d' : D⦄, Adj d d' → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      f α ≤ tradeoff (M d) (M d') α) := by rfl

/-- Equivalence characterization of `InformationTheory.IsAdjacentFDP`. -/
@[simp, grind =] lemma isAdjacentFDP_iff {D X : Type*} [MeasurableSpace X] {Adj : D → D → Prop}
    {M : D → Measure X} {f : ℝ → ℝ} : IsAdjacentFDP Adj M f ↔ ∀ ⦃d d' : D⦄, Adj d d' →
      ∀ α ∈ Set.Icc (0 : ℝ) 1, f α ≤ tradeoff (M d) (M d') α := by rfl

/-- On `Fin n → Z` under `AdjacentDatasets`, `IsFDP f M` agrees with
`IsAdjacentFDP AdjacentDatasets M f`. -/
lemma isFDP_iff_isAdjacentFDP {Z X : Type*} [MeasurableSpace X] {n : ℕ}
    (M : (Fin n → Z) → Measure X) (f : ℝ → ℝ) :
    IsFDP f M ↔ IsAdjacentFDP AdjacentDatasets M f := by
  rw [isFDP_iff, isAdjacentFDP_iff]

/-- Pointwise monotonicity of `IsAdjacentFDP` under smaller lower bounds on $[0, 1]$. -/
theorem IsAdjacentFDP.mono {D X : Type*} [MeasurableSpace X] {Adj : D → D → Prop}
    {M : D → Measure X} {f g : ℝ → ℝ} (hf : IsAdjacentFDP Adj M f)
    (hgf : ∀ α ∈ Set.Icc (0 : ℝ) 1, g α ≤ f α) :
    IsAdjacentFDP Adj M g := fun _ _ hAdj α hα ↦ (hgf α hα).trans (hf hAdj α hα)

/-- Post-processing invariance of `IsAdjacentFDP` under measurable maps. -/
theorem IsAdjacentFDP.map {D X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Adj : D → D → Prop} {M : D → Measure X} [∀ d, IsFiniteMeasure (M d)] {f : ℝ → ℝ}
    (hf : IsAdjacentFDP Adj M f) {g : X → Y} (hg : Measurable g) :
    IsAdjacentFDP Adj (fun d ↦ (M d).map g) f :=
  fun d d' hAdj α hα ↦ (hf hAdj α hα).trans (tradeoff_le_tradeoff_map (M d) (M d') hg α)

/-- Post-processing invariance of `IsAdjacentFDP` under Markov kernels. -/
theorem IsAdjacentFDP.comp_kernel {D X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Adj : D → D → Prop} {M : D → Measure X} [∀ d, IsFiniteMeasure (M d)] {f : ℝ → ℝ}
    (hf : IsAdjacentFDP Adj M f) (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsAdjacentFDP Adj (fun d ↦ κ ∘ₘ M d) f :=
  fun d d' hAdj α hα ↦ (hf hAdj α hα).trans (tradeoff_le_tradeoff_comp_kernel (M d) (M d') κ α)

/-- Relation-general $\mu$-Gaussian differential privacy (`IsAdjacentGDP`). -/
def IsAdjacentGDP {D X : Type*} [MeasurableSpace X] (Adj : D → D → Prop) (M : D → Measure X)
    (μ : ℝ) : Prop := IsAdjacentFDP Adj M (gaussianTradeoff μ)

/-- Definitional unfolding of `InformationTheory.IsAdjacentGDP`. -/
lemma isAdjacentGDP_def {D X : Type*} [MeasurableSpace X] (Adj : D → D → Prop) (M : D → Measure X)
    (μ : ℝ) : IsAdjacentGDP Adj M μ = IsAdjacentFDP Adj M (gaussianTradeoff μ) := by rfl

/-- Equivalence characterization of `InformationTheory.IsAdjacentGDP`. -/
@[simp, grind =] lemma isAdjacentGDP_iff {D X : Type*} [MeasurableSpace X] {Adj : D → D → Prop}
    {M : D → Measure X} {μ : ℝ} :
    IsAdjacentGDP Adj M μ ↔ IsAdjacentFDP Adj M (gaussianTradeoff μ) := by rfl

/-- On `Fin n → Z` under `AdjacentDatasets`, `IsGDP μ M` agrees with
`IsAdjacentGDP AdjacentDatasets M μ`. -/
lemma isGDP_iff_isAdjacentGDP {Z X : Type*} [MeasurableSpace X] {n : ℕ}
    (M : (Fin n → Z) → Measure X) (μ : ℝ) :
    IsGDP μ M ↔ IsAdjacentGDP AdjacentDatasets M μ := by
  rw [isGDP_def, isAdjacentGDP_def, isFDP_iff_isAdjacentFDP]

/-- Parameter monotonicity of `IsAdjacentGDP` for $\mu_1 \le \mu_2$. -/
theorem IsAdjacentGDP.mono {D X : Type*} [MeasurableSpace X] {Adj : D → D → Prop}
    {M : D → Measure X} {μ₁ μ₂ : ℝ} (hM : IsAdjacentGDP Adj M μ₁) (hμ : μ₁ ≤ μ₂) :
    IsAdjacentGDP Adj M μ₂ :=
  IsAdjacentFDP.mono hM fun α _ ↦ gaussianTradeoff_antitone_param α hμ

/-- Post-processing invariance of `IsAdjacentGDP` under measurable maps. -/
theorem IsAdjacentGDP.map {D X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Adj : D → D → Prop} {M : D → Measure X} [∀ d, IsFiniteMeasure (M d)] {μ : ℝ}
    (hM : IsAdjacentGDP Adj M μ) {g : X → Y} (hg : Measurable g) :
    IsAdjacentGDP Adj (fun d ↦ (M d).map g) μ := IsAdjacentFDP.map hM hg

/-- Relation-general scalar Gaussian mechanism: if $|q(d) - q(d')| \le \Delta$ for all
`Adj d d'` and $\sigma > 0$, then $d \mapsto \mathcal{N}(q(d), \sigma^2)$ satisfies
`IsAdjacentGDP Adj _ (Δ / σ)`. -/
theorem isAdjacentGDP_gaussianScalar {D : Type*} {Adj : D → D → Prop} {q : D → ℝ} {Δ σ : ℝ}
    (hσ : 0 < σ) (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δ) :
    IsAdjacentGDP Adj (fun d ↦ gaussianReal (q d) ⟨σ ^ 2, sq_nonneg σ⟩) (Δ / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ (sq_pos_of_pos hσ).ne' (congr_arg NNReal.toReal h)
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  rw [isAdjacentGDP_iff, isAdjacentFDP_iff]
  intro d d' hAdj α hα
  change gaussianTradeoff (Δ / σ) α ≤ tradeoff (gaussianReal (q d) v) (gaussianReal (q d') v) α
  rw [tradeoff_gaussianReal_same_var (q d) (q d') hv hα, hsqrt]
  refine gaussianTradeoff_antitone_param α ?_
  rw [abs_sub_comm]
  exact div_le_div_of_nonneg_right (hq hAdj) hσ.le

/-! ### Wasserman--Zhou / Dong--Roth--Su $(\varepsilon, \delta)$-DP trade-off equivalence -/

/-- Canonical $(\varepsilon, \delta)$-DP trade-off curve $f_{\varepsilon, \delta}(\alpha)$. -/
noncomputable def approxDPTradeoff (ε δ α : ℝ) : ℝ :=
  max 0 (max (1 - δ - Real.exp ε * α) ((1 - δ - α) * Real.exp (-ε)))

/-- Function-level unfolding of `InformationTheory.approxDPTradeoff`. -/
lemma approxDPTradeoff_def (ε δ : ℝ) : approxDPTradeoff ε δ =
    fun α ↦ max 0 (max (1 - δ - Real.exp ε * α) ((1 - δ - α) * Real.exp (-ε))) := by rfl

/-- Pointwise evaluation of `InformationTheory.approxDPTradeoff`. -/
@[simp, grind =] lemma approxDPTradeoff_apply (ε δ α : ℝ) : approxDPTradeoff ε δ α =
    max 0 (max (1 - δ - Real.exp ε * α) ((1 - δ - α) * Real.exp (-ε))) := by rfl

/-- For $\varepsilon \ge 0$ and $\delta \ge 0$, `approxDPTradeoff ε δ` is a trade-off function. -/
theorem isTradeoffFunction_approxDPTradeoff {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsTradeoffFunction (approxDPTradeoff ε δ) := by
  rw [isTradeoffFunction_iff]
  refine ⟨⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun x _ y _ hxy ↦ ?_, ?_,
    fun x hx ↦ ?_⟩
  · simp only [approxDPTradeoff_apply, smul_eq_mul]
    have hb1 (z : ℝ) :
        1 - δ - Real.exp ε * z ≤
          max 0 (max (1 - δ - Real.exp ε * z) ((1 - δ - z) * Real.exp (-ε))) :=
      le_max_of_le_right (le_max_left _ _)
    have hb2 (z : ℝ) :
        (1 - δ - z) * Real.exp (-ε) ≤
          max 0 (max (1 - δ - Real.exp ε * z) ((1 - δ - z) * Real.exp (-ε))) :=
      le_max_of_le_right (le_max_right _ _)
    refine max_le (add_nonneg (mul_nonneg ha (le_max_left 0 _)) (mul_nonneg hb (le_max_left 0 _)))
      (max_le ?_ ?_)
    · linarith [mul_le_mul_of_nonneg_left (hb1 x) ha, mul_le_mul_of_nonneg_left (hb1 y) hb,
        show a * (1 - δ - Real.exp ε * x) + b * (1 - δ - Real.exp ε * y) =
          1 - δ - Real.exp ε * (a * x + b * y) by linear_combination (1 - δ) * hab]
    · linarith [mul_le_mul_of_nonneg_left (hb2 x) ha, mul_le_mul_of_nonneg_left (hb2 y) hb,
        show a * ((1 - δ - x) * Real.exp (-ε)) + b * ((1 - δ - y) * Real.exp (-ε)) =
          (1 - δ - (a * x + b * y)) * Real.exp (-ε) by
            linear_combination (1 - δ) * Real.exp (-ε) * hab]
  · simp only [approxDPTradeoff_apply]
    exact max_le_max le_rfl (max_le_max
      (by linarith [mul_le_mul_of_nonneg_left hxy (Real.exp_nonneg ε)])
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg (-ε))))
  · rw [approxDPTradeoff_def]
    exact (by fun_prop : Continuous fun α : ℝ ↦
      max 0 (max (1 - δ - Real.exp ε * α) ((1 - δ - α) * Real.exp (-ε)))).continuousOn
  · simp only [approxDPTradeoff_apply, le_max_iff, max_le_iff]
    refine ⟨Or.inl le_rfl, by linarith [hx.2], ⟨by nlinarith [hx.1, Real.one_le_exp hε], ?_⟩⟩
    rcases le_or_gt (1 - δ - x) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_nonneg (-ε))).trans (by linarith [hx.2])
    · nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε)]

/-- **Wasserman--Zhou / Dong--Roth--Su Trade-off Equivalence**:
$P \approx_{\varepsilon, \delta} Q$ iff `approxDPTradeoff ε δ` lower-bounds both
`tradeoff P Q` and `tradeoff Q P` on $[0, 1]$. -/
theorem isApproxIndistinguishable_iff_approxDPTradeoff_le {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε δ : ℝ} :
    IsApproxIndistinguishable ε δ P Q ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        approxDPTradeoff ε δ α ≤ tradeoff P Q α ∧ approxDPTradeoff ε δ α ≤ tradeoff Q P α := by
  constructor
  · intro hPQ α hα
    have hp := (isApproxIndistinguishable_iff_tradeoff_ge P Q ε δ).mp hPQ α hα
    have hc1 := PaperLib.InformationTheory.IsApproxIndistinguishable.tradeoff_ge_conj hPQ hα
    have hc2 := PaperLib.InformationTheory.IsApproxIndistinguishable.tradeoff_ge_conj hPQ.symm hα
    have hn1 := tradeoff_nonneg P Q α
    have hn2 := tradeoff_nonneg Q P α
    rw [mul_comm (Real.exp (-ε))] at hc1 hc2
    simp only [approxDPTradeoff_apply]
    exact ⟨max_le hn1 (max_le hp.1 hc1), max_le hn2 (max_le hp.2 hc2)⟩
  · intro hle
    refine (isApproxIndistinguishable_iff_tradeoff_ge P Q ε δ).mpr fun α hα ↦ ?_
    exact ⟨(le_max_of_le_right (le_max_left _ _)).trans (hle α hα).1,
      (le_max_of_le_right (le_max_left _ _)).trans (hle α hα).2⟩

/-- Mechanism-level equivalence between $(\varepsilon, \delta)$-DP and $f_{\varepsilon, \delta}$-DP
on `Fin n → Z`. -/
theorem isDifferentiallyPrivate_iff_isFDP {Z X : Type*} [MeasurableSpace X] {n : ℕ}
    {M : (Fin n → Z) → Measure X} [∀ S, IsProbabilityMeasure (M S)] {ε δ : ℝ} :
    IsDifferentiallyPrivate M ε δ ↔ IsFDP (approxDPTradeoff ε δ) M := by
  rw [isDifferentiallyPrivate_iff, isFDP_iff]
  refine ⟨fun h S S' hAdj α hα ↦
      ((isApproxIndistinguishable_iff_approxDPTradeoff_le.mp (h S S' hAdj)) α hα).1,
    fun h S S' hAdj ↦ isApproxIndistinguishable_iff_approxDPTradeoff_le.mpr fun α hα ↦
      ⟨h hAdj α hα, h hAdj.symm α hα⟩⟩

/-- **Pairwise Dong--Roth--Su Primal--Dual Equivalence**: for probability measures $P, Q$ and
$\mu \ge 0$, symmetric $G_\mu$ lower bounds on $T(P, Q)$ and $T(Q, P)$ hold iff
$P \approx_{\varepsilon, \delta_\mu(\varepsilon)} Q$ for all $\varepsilon \ge 0$. -/
theorem gaussianTradeoff_le_iff_forall_isApproxIndistinguishable {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {μ : ℝ} (hμ : 0 ≤ μ) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
        gaussianTradeoff μ α ≤ tradeoff P Q α ∧ gaussianTradeoff μ α ≤ tradeoff Q P α) ↔
      ∀ ε : ℝ, 0 ≤ ε → IsApproxIndistinguishable ε (gdpDelta μ ε) P Q :=
  ge_gaussianTradeoff_iff_isApproxIndistinguishable P Q hμ

/-- Mechanism-level primal--dual equivalence between $\mu$-Gaussian DP and the
$(\varepsilon, \delta_\mu(\varepsilon))$-DP family on `Fin n → Z`. -/
theorem isGaussianDP_iff_forall_approxDP {Z X : Type*} [MeasurableSpace X] {n : ℕ}
    {M : (Fin n → Z) → Measure X} [∀ S, IsProbabilityMeasure (M S)] {μ : ℝ} (hμ : 0 ≤ μ) :
    IsGDP μ M ↔ ∀ ε : ℝ, 0 ≤ ε → IsDifferentiallyPrivate M ε (gdpDelta μ ε) :=
  isGDP_iff_isDifferentiallyPrivate hμ

end InformationTheory
