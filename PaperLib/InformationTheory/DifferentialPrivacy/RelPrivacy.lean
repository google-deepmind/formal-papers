/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism

import PaperLib.Statistics.HighDimensional.MetricFano

/-!
# Relation-Indexed Differential Privacy, Group Privacy, and Differentially Private Fano Bounds

Generalizes differential privacy to arbitrary binary adjacency relations `Adj : D → D → Prop`
(factoring `InformationTheory.IsRelDifferentiallyPrivate` onto `InformationTheory.IsRelApproxDP`),
develops $k$-step and distance-indexed group privacy along `AdjChain`, proves the
Acharya--Sun--Zhang $(\varepsilon, \delta)$-differentially private Fano multiple-testing and
combined classical/DP semimetric minimax lower bounds, and provides sharpness witnesses for
Laplace sensitivity and $k$-step group privacy. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `InformationTheory.IsRelDifferentiallyPrivate`: $(\varepsilon, \delta)$-differential privacy of
  a randomized mechanism $M : D \to \mathrm{Measure}\,Y$ with respect to an arbitrary binary
  relation `Adj : D → D → Prop`, defined as `InformationTheory.IsRelApproxDP Adj M ε δ`.

## Main results

* `InformationTheory.IsRelDifferentiallyPrivate.mono`, `.mono_rel`, `.map`, `.bind`, `.prod`,
  `InformationTheory.isRelDifferentiallyPrivate_const`,
  `InformationTheory.isRelDifferentiallyPrivate_const_of_nonneg`: monotonicity, relation
  antitonicity, constant mechanisms, post-processing, probability mixtures, and pure product
  composition.
* `InformationTheory.isDifferentiallyPrivate_iff_isRelDifferentiallyPrivate`: equivalence with
  tuple differential privacy under `AdjacentDatasets` on `Fin n → Z`.
* `InformationTheory.isRelDifferentiallyPrivate_laplaceScalar`,
  `InformationTheory.isRelDifferentiallyPrivate_laplacePi`,
  `InformationTheory.isRelDifferentiallyPrivate_laplaceEuclidean`: scalar, product, and Euclidean
  Laplace mechanism guarantees under relation-indexed $\ell_1$-sensitivity.
* `InformationTheory.IsRelDifferentiallyPrivate.isApproxIndistinguishable_of_adjChain`,
  `._of_adjChain_approx`, `._of_exists_adjChain`, `._of_dist_le`, `._of_natDist_le`,
  `._of_dist_le_zero`: pure and approximate $k$-step and distance-indexed group privacy.
* `InformationTheory.dp_fano_testing_lower_bound`,
  `InformationTheory.dp_fano_testing_lower_bound_of_relDP`,
  `InformationTheory.dp_fano_avgRisk_lower_bound`,
  `InformationTheory.dp_fano_maxRisk_lower_bound`,
  `InformationTheory.dp_fano_minimaxRisk_lower_bound`,
  `InformationTheory.dp_fano_minimaxRisk_erisk_lower_bound`: Acharya--Sun--Zhang
  $(\varepsilon, \delta)$-DP Fano testing and combined classical/DP semimetric minimax lower
  bounds.
* `InformationTheory.not_isRelDifferentiallyPrivate_laplaceScalar_half`,
  `InformationTheory.not_isApproxIndistinguishable_adjChain_sharp`,
  `InformationTheory.not_isApproxIndistinguishable_adjChain_delta_sharp`: sharpness
  counterexamples for Laplace sensitivity and $k$-step group privacy.

## References

* J. Acharya, Z. Sun, and H. Zhang, *Differentially Private Testing of Identity and Closeness of
  Discrete Distributions*, Advances in Neural Information Processing Systems (NeurIPS), 2017,
  `doi:10.48550/arxiv.1707.05128`, `arXiv:1707.05128`.
* C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*, Foundations and
  Trends in Theoretical Computer Science **9** (2014), no. 3–4, 211–407,
  `doi:10.1561/0400000042`, `Zbl 1302.68109`.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer Series in Statistics,
  Springer, New York, 2008, `doi:10.1007/b13794`.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, Cambridge, 2025, `doi:10.1017/9781108966351`, ISBN `978-1-108-83290-8`,
  `Zbl 1561.94001`.
* T. Tony Cai, Abhinav Chakraborty, Yichen Wang, *Optimal Differentially Private Ranking from
  Pairwise Comparisons*, arXiv:2507.09388 (2025) (source licensed under CC BY 4.0).

## Tags

differential privacy, group privacy, Fano inequality, minimax lower bound, Laplace mechanism,
coupling
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Relation-indexed differential privacy and Laplace mechanisms -/

section RelDifferentialPrivacy

section CoreAPI

variable {D Y : Type*} [MeasurableSpace Y]

/-- A mechanism $M : D \to \mathrm{Measure}\,Y$ is $(\varepsilon, \delta)$-differentially private
wrt $\mathrm{Adj}$ if $M(x) \approx_{\varepsilon, \delta} M(x')$ whenever $\mathrm{Adj}(x, x')$. -/
@[expose] def IsRelDifferentiallyPrivate (Adj : D → D → Prop) (M : D → Measure Y) (ε δ : ℝ) :
    Prop :=
  IsRelApproxDP Adj M ε δ

/-- Unfolding formula for `InformationTheory.IsRelDifferentiallyPrivate`. -/
lemma isRelDifferentiallyPrivate_def (Adj : D → D → Prop) (M : D → Measure Y) (ε δ : ℝ) :
    IsRelDifferentiallyPrivate Adj M ε δ =
      (∀ ⦃x x' : D⦄, Adj x x' → IsApproxIndistinguishable ε δ (M x) (M x')) := rfl

/-- Characterization of `InformationTheory.IsRelDifferentiallyPrivate`. -/
@[simp, grind =]
lemma isRelDifferentiallyPrivate_iff (Adj : D → D → Prop) (M : D → Measure Y) (ε δ : ℝ) :
    IsRelDifferentiallyPrivate Adj M ε δ ↔
      ∀ ⦃x x' : D⦄, Adj x x' → IsApproxIndistinguishable ε δ (M x) (M x') := Iff.rfl

/-- Monotonicity in $(\varepsilon, \delta)$ for relation-indexed differential privacy. -/
lemma IsRelDifferentiallyPrivate.mono {Adj : D → D → Prop} {M : D → Measure Y}
    {ε₁ ε₂ δ₁ δ₂ : ℝ} (h : IsRelDifferentiallyPrivate Adj M ε₁ δ₁)
    (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) : IsRelDifferentiallyPrivate Adj M ε₂ δ₂ :=
  IsRelApproxDP.mono h hε hδ

/-- Antitonicity in the adjacency relation: weakening $\mathrm{Adj}$ preserves privacy. -/
lemma IsRelDifferentiallyPrivate.mono_rel {Adj₁ Adj₂ : D → D → Prop} {M : D → Measure Y}
    {ε δ : ℝ} (h : IsRelDifferentiallyPrivate Adj₂ M ε δ)
    (hrel : ∀ ⦃x x' : D⦄, Adj₁ x x' → Adj₂ x x') : IsRelDifferentiallyPrivate Adj₁ M ε δ :=
  IsRelApproxDP.anti_rel h hrel

/-- Any constant finite-measure mechanism is $(0, 0)$-private wrt every $\mathrm{Adj}$. -/
lemma isRelDifferentiallyPrivate_const (Adj : D → D → Prop) (P : Measure Y) [IsFiniteMeasure P] :
    IsRelDifferentiallyPrivate Adj (fun _ ↦ P) 0 0 :=
  isRelApproxDP_const Adj P

/-- Any constant finite-measure mechanism is $(\varepsilon, \delta)$-private when
$\varepsilon, \delta \ge 0$. -/
lemma isRelDifferentiallyPrivate_const_of_nonneg (Adj : D → D → Prop) (P : Measure Y)
    [IsFiniteMeasure P] {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsRelDifferentiallyPrivate Adj (fun _ ↦ P) ε δ :=
  isRelApproxDP_const_of_nonneg Adj P hε hδ

/-- Measurable post-processing invariance for relation-indexed differential privacy. -/
theorem IsRelDifferentiallyPrivate.map {Y' : Type*} [MeasurableSpace Y'] {Adj : D → D → Prop}
    {M : D → Measure Y} {ε δ : ℝ} (h : IsRelDifferentiallyPrivate Adj M ε δ) {f : Y → Y'}
    (hf : Measurable f) : IsRelDifferentiallyPrivate Adj (fun x ↦ (M x).map f) ε δ :=
  IsRelApproxDP.map h hf

/-- Probability mixtures preserve $(\varepsilon, \delta)$-differential privacy when finite. -/
theorem IsRelDifferentiallyPrivate.bind {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsProbabilityMeasure ν] {Adj : D → D → Prop} {M : S → D → Measure Y} {ε δ : ℝ}
    (hm : ∀ x, AEMeasurable (fun s ↦ M s x) ν) (hfin : ∀ x, IsFiniteMeasure (ν.bind fun s ↦ M s x))
    (hDP : ∀ s, IsRelDifferentiallyPrivate Adj (M s) ε δ) :
    IsRelDifferentiallyPrivate Adj (fun x ↦ ν.bind fun s ↦ M s x) ε δ :=
  fun x x' hAdj ↦ IsApproxIndistinguishable.bind (hm x) (hm x') (hfin x) (hfin x')
    (ae_of_all ν fun s ↦ hDP s hAdj)

/-- Independent product composition of pure relation-indexed differentially private mechanisms. -/
theorem IsRelDifferentiallyPrivate.prod {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {Adj : D → D → Prop} {M₁ : D → Measure Y₁} {M₂ : D → Measure Y₂} {ε₁ ε₂ : ℝ}
    (h₁ : IsRelDifferentiallyPrivate Adj M₁ ε₁ 0) (h₂ : IsRelDifferentiallyPrivate Adj M₂ ε₂ 0) :
    IsRelDifferentiallyPrivate Adj (fun x ↦ (M₁ x).prod (M₂ x)) (ε₁ + ε₂) 0 :=
  fun _ _ hAdj ↦ (h₁ hAdj).prod (h₂ hAdj)

end CoreAPI

/-- Under `AdjacentDatasets` on `Fin n → Z`, `IsDifferentiallyPrivate` is equivalent to
`IsRelDifferentiallyPrivate AdjacentDatasets`. -/
theorem isDifferentiallyPrivate_iff_isRelDifferentiallyPrivate {Z Y : Type*} [MeasurableSpace Y]
    {n : ℕ} (A : (Fin n → Z) → Measure Y) (ε δ : ℝ) :
    IsDifferentiallyPrivate A ε δ ↔ IsRelDifferentiallyPrivate AdjacentDatasets A ε δ :=
  isDifferentiallyPrivate_iff_isRelApproxDP A ε δ

section LaplaceMechanisms

variable {D ι : Type*}

/-- Relation-indexed scalar Laplace mechanism: if $q : D \to \mathbb{R}$ satisfies
$|q(x) - q(x')| \le \Delta$ whenever $\mathrm{Adj}(x, x')$ with $\Delta > 0$ and $\varepsilon > 0$,
then $x \mapsto \mathrm{Laplace}(q(x), \Delta / \varepsilon)$ is $(\varepsilon, 0)$-differentially
private with respect to $\mathrm{Adj}$. -/
theorem isRelDifferentiallyPrivate_laplaceScalar {Adj : D → D → Prop} {q : D → ℝ} {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hq : ∀ x x' : D, Adj x x' → |q x - q x'| ≤ Δ) :
    IsRelDifferentiallyPrivate Adj
      (fun x ↦ TauCeti.Probability.laplaceMeasure (q x) (Δ / ε)) ε 0 := fun x x' hAdj ↦
  (isApproxIndistinguishable_laplaceMeasure (div_pos hΔ hε) (q x) (q x')).mono
    ((div_le_iff₀ (div_pos hΔ hε)).mpr
      ((hq x x' hAdj).trans_eq (by field_simp [hε.ne']))) le_rfl

/-- Relation-indexed vector Laplace mechanism on $\iota \to \mathbb{R}$ with $\ell_1$-sensitivity
at most $\Delta > 0$ and $\varepsilon > 0$. -/
theorem isRelDifferentiallyPrivate_laplacePi [Fintype ι] {Adj : D → D → Prop}
    {q : D → ι → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hq : ∀ x x' : D, Adj x x' → ∑ i : ι, |q x i - q x' i| ≤ Δ) :
    IsRelDifferentiallyPrivate Adj (fun x ↦ laplacePiMeasure (q x) (Δ / ε)) ε 0 :=
  fun x x' hAdj ↦ (isApproxIndistinguishable_laplacePiMeasure (div_pos hΔ hε) (q x) (q x')).mono
    ((div_le_iff₀ (div_pos hΔ hε)).mpr
      ((hq x x' hAdj).trans_eq (by field_simp [hε.ne']))) le_rfl

/-- Relation-indexed Euclidean Laplace mechanism on `EuclideanSpace ℝ ι` with
$\ell_1$-sensitivity at most $\Delta > 0$ and $\varepsilon > 0$. -/
theorem isRelDifferentiallyPrivate_laplaceEuclidean [Fintype ι] {Adj : D → D → Prop}
    {q : D → EuclideanSpace ℝ ι} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hq : ∀ x x' : D, Adj x x' → ∑ i : ι, |q x i - q x' i| ≤ Δ) :
    IsRelDifferentiallyPrivate Adj (fun x ↦ laplaceEuclideanMeasure (q x) (Δ / ε)) ε 0 :=
  (isRelDifferentiallyPrivate_laplacePi hΔ hε hq).map (WithLp.measurable_toLp 2 (ι → ℝ))

end LaplaceMechanisms

end RelDifferentialPrivacy

/-! ### Multi-step and distance-indexed group privacy -/

section RelGroupPrivacy

variable {D Y : Type*} [MeasurableSpace Y]

/-- Pure $k$-step group privacy along `AdjChain Adj k`: if $M$ is $(\varepsilon, 0)$-differentially
private with respect to $\mathrm{Adj}$ and $M(x)$ is finite, then `AdjChain Adj k x y` implies
$M(x) \approx_{k \varepsilon, 0} M(y)$. -/
theorem IsRelDifferentiallyPrivate.isApproxIndistinguishable_of_adjChain
    {Adj : D → D → Prop} {M : D → Measure Y} {ε : ℝ}
    (hM : IsRelDifferentiallyPrivate Adj M ε 0) {k : ℕ} {x y : D}
    [IsFiniteMeasure (M x)] (hChain : AdjChain Adj k x y) :
    IsApproxIndistinguishable (k * ε) 0 (M x) (M y) := by
  have hFin : IsFiniteMeasure (M x) := inferInstance
  revert hFin
  induction hChain with
  | zero u =>
    intro hFin; simpa only [Nat.cast_zero, zero_mul] using
      @isApproxIndistinguishable_zero_zero_refl _ _ (M u) hFin
  | @succ k u₀ uₖ u' _ hAdj ih =>
    intro hFin; push_cast; simpa [add_mul] using (ih hFin).trans_zero (hM hAdj)

/-- Approximate $k$-step group privacy along `AdjChain Adj k` for $\varepsilon, \delta \ge 0$:
`AdjChain Adj k x y` implies $M(x) \approx_{k \varepsilon,\, k e^{k \varepsilon} \delta} M(y)$. -/
theorem IsRelDifferentiallyPrivate.isApproxIndistinguishable_of_adjChain_approx
    {Adj : D → D → Prop} {M : D → Measure Y} {ε δ : ℝ}
    (hM : IsRelDifferentiallyPrivate Adj M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {k : ℕ} {x y : D} [IsFiniteMeasure (M x)] (hChain : AdjChain Adj k x y) :
    IsApproxIndistinguishable (k * ε) (k * Real.exp (k * ε) * δ) (M x) (M y) := by
  have hFin : IsFiniteMeasure (M x) := inferInstance
  revert hFin
  induction hChain with
  | zero u =>
    intro hFin; simpa only [Nat.cast_zero, zero_mul] using
      @isApproxIndistinguishable_zero_zero_refl _ _ (M u) hFin
  | @succ k u₀ uₖ u' _ hAdj ih =>
    intro hFin; replace ih := ih hFin; have hStep := hM hAdj
    rw [isApproxIndistinguishable_iff]
    refine ⟨ih.measure_univ_ne_top_left, hStep.measure_univ_ne_top_right, fun E hE ↦ ?_⟩
    have h1 := (ih.approxIndistinguishableReal hE).le_exp_add_mul_add
      (hStep.approxIndistinguishableReal hE)
    have h2 := (hStep.approxIndistinguishableReal hE).symm.le_exp_add_mul_add
      (ih.approxIndistinguishableReal hE).symm
    have hexp_le : Real.exp ((k : ℝ) * ε) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * ε) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    have hexp_one : 1 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * ε) := Real.one_le_exp (by positivity)
    have hexp_add : Real.exp ((k : ℝ) * ε) * Real.exp ε = Real.exp (((k + 1 : ℕ) : ℝ) * ε) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [show (k : ℝ) * ε + ε = ((k + 1 : ℕ) : ℝ) * ε by push_cast; ring] at h1
    rw [show ε + (k : ℝ) * ε = ((k + 1 : ℕ) : ℝ) * ε by push_cast; ring] at h2
    have hexp_ε_eq : Real.exp ε * ((k : ℝ) * Real.exp ((k : ℝ) * ε) * δ) =
        (k : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * ε) * δ := by
      linear_combination (k : ℝ) * δ * hexp_add
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one k
    rw [approxIndistinguishableReal_iff]
    refine ⟨le_trans h1 ?_, le_trans h2 ?_⟩
    · linear_combination ((k : ℝ) + 1) * δ * hexp_le -
        Real.exp (((k + 1 : ℕ) : ℝ) * ε) * δ * hk_cast
    · linear_combination hexp_ε_eq + δ * hexp_one -
        Real.exp (((k + 1 : ℕ) : ℝ) * ε) * δ * hk_cast

/-- Monotone chain-length lifting: `AdjChain Adj k x y` with $(k : \mathbb{R}) \le B$ gives
$M(x) \approx_{B \varepsilon,\, B e^{B \varepsilon} \delta} M(y)$ for
$\varepsilon, \delta \ge 0$. -/
theorem IsRelDifferentiallyPrivate.isApproxIndistinguishable_of_exists_adjChain
    {Adj : D → D → Prop} {M : D → Measure Y} {ε δ B : ℝ}
    (hM : IsRelDifferentiallyPrivate Adj M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {x y : D} [IsFiniteMeasure (M x)] (hChain : ∃ k : ℕ, (k : ℝ) ≤ B ∧ AdjChain Adj k x y) :
    IsApproxIndistinguishable (B * ε) (B * Real.exp (B * ε) * δ) (M x) (M y) := by
  obtain ⟨k, hkB, hChain⟩ := hChain
  have hkε : (k : ℝ) * ε ≤ B * ε := mul_le_mul_of_nonneg_right hkB hε
  have hk_exp : (k : ℝ) * Real.exp ((k : ℝ) * ε) * δ ≤ B * Real.exp (B * ε) * δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul hkB (Real.exp_le_exp.mpr hkε) (Real.exp_pos _).le
      ((Nat.cast_nonneg k).trans hkB)) hδ
  exact (hM.isApproxIndistinguishable_of_adjChain_approx hε hδ hChain).mono hkε hk_exp

/-- Distance-indexed group privacy: if $d(x, y) \le B$ implies a $\lfloor B \rfloor$-step chain
($B \ge 0$), then $M(x) \approx_{B \varepsilon,\, B e^{B \varepsilon} \delta} M(y)$. -/
theorem IsRelDifferentiallyPrivate.isApproxIndistinguishable_of_dist_le
    {Adj : D → D → Prop} {M : D → Measure Y} {d : D → D → ℝ} {ε δ B : ℝ}
    (hM : IsRelDifferentiallyPrivate Adj M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hchain : ∀ ⦃x y : D⦄, d x y ≤ B → AdjChain Adj (Nat.floor B) x y)
    {x y : D} [IsFiniteMeasure (M x)] (hxy : d x y ≤ B) :
    IsApproxIndistinguishable (B * ε) (B * Real.exp (B * ε) * δ) (M x) (M y) :=
  hM.isApproxIndistinguishable_of_exists_adjChain hε hδ ⟨Nat.floor B, Nat.floor_le hB, hchain hxy⟩

/-- Natural-valued distance group privacy along `AdjChain Adj (d x y) x y`. -/
theorem IsRelDifferentiallyPrivate.isApproxIndistinguishable_of_natDist_le
    {Adj : D → D → Prop} {M : D → Measure Y} {d : D → D → ℕ} {ε δ B : ℝ}
    (hM : IsRelDifferentiallyPrivate Adj M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hchain : ∀ ⦃x y : D⦄, AdjChain Adj (d x y) x y)
    {x y : D} [IsFiniteMeasure (M x)] (hxy : (d x y : ℝ) ≤ B) :
    IsApproxIndistinguishable (B * ε) (B * Real.exp (B * ε) * δ) (M x) (M y) :=
  hM.isApproxIndistinguishable_of_exists_adjChain hε hδ ⟨d x y, hxy, @hchain x y⟩

/-- Distance-indexed pure group privacy: if $d(x, y) \le B$ implies a $\lfloor B \rfloor$-step
chain ($B \ge 0$), then $M(x) \approx_{B \varepsilon, 0} M(y)$ for $\varepsilon \ge 0$. -/
theorem IsRelDifferentiallyPrivate.isApproxIndistinguishable_of_dist_le_zero
    {Adj : D → D → Prop} {M : D → Measure Y} {d : D → D → ℝ} {ε B : ℝ}
    (hM : IsRelDifferentiallyPrivate Adj M ε 0) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hchain : ∀ ⦃x y : D⦄, d x y ≤ B → AdjChain Adj (Nat.floor B) x y)
    {x y : D} [IsFiniteMeasure (M x)] (hxy : d x y ≤ B) :
    IsApproxIndistinguishable (B * ε) 0 (M x) (M y) := by
  simpa using hM.isApproxIndistinguishable_of_dist_le hε le_rfl hB hchain hxy

end RelGroupPrivacy

/-! ### Differentially private Fano inequalities -/

section DPFano

private lemma measureReal_comp_eq_integral {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (P : Measure X) (M : Kernel X Θ) [IsMarkovKernel M]
    {E : Set Θ} (hE : MeasurableSet E) :
    (M ∘ₘ P).real E = ∫ x, (M x).real E ∂P := by
  rw [Measure.real, Measure.bind_apply hE M.aemeasurable,
    ← integral_toReal (M.measurable_coe hE).aemeasurable
      (ae_of_all P fun x ↦ (measure_mono (Set.subset_univ E)).trans_lt (measure_lt_top _ _))]
  rfl

private lemma coupling_tail_measureReal_le_tenth {X : Type*} [MeasurableSpace X]
    {C : Measure (X × X)} [IsProbabilityMeasure C] {d : X → X → ℝ}
    (hd_nonneg : ∀ x y, 0 ≤ d x y) {D : ℝ} (hD : 0 ≤ D)
    (hd_int : Integrable (fun p ↦ d p.1 p.2) C) (hC_le : ∫ p, d p.1 p.2 ∂C ≤ D) :
    C.real {p : X × X | 10 * D < d p.1 p.2} ≤ 1 / 10 := by
  rcases hD.eq_or_lt with rfl | hD_pos
  · have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all C fun p ↦ hd_nonneg p.1 p.2)
      hd_int).mp (le_antisymm (by simpa using hC_le) (integral_nonneg fun p ↦ hd_nonneg p.1 p.2))
    have h0 : C {p : X × X | 0 < d p.1 p.2} = 0 :=
      measure_mono_null (fun _ (hp : 0 < d _ _) ↦ hp.ne') (ae_iff.mp hae)
    simp [Measure.real, h0]
  · have h10D : 0 < 10 * D := by linarith
    have hle_set : C.real {p : X × X | 10 * D < d p.1 p.2} ≤
        C.real {p : X × X | 10 * D ≤ d p.1 p.2} :=
      measureReal_mono fun _ (hp : 10 * D < d _ _) ↦ le_of_lt hp
    have hmul : (10 * D) * C.real {p : X × X | 10 * D < d p.1 p.2} ≤ D :=
      (mul_le_mul_of_nonneg_left hle_set h10D.le).trans
        ((mul_meas_ge_le_integral_of_nonneg (ae_of_all C fun p ↦ hd_nonneg p.1 p.2) hd_int
          (10 * D)).trans hC_le)
    rw [← le_div_iff₀' h10D] at hmul
    exact hmul.trans_eq (by field_simp [hD_pos.ne'])

private lemma integrable_kernel_measureReal_proj {X Θ : Type*} [MeasurableSpace X]
    [MeasurableSpace Θ] {C : Measure (X × X)} [IsProbabilityMeasure C] (M : Kernel X Θ)
    [IsMarkovKernel M] {E : Set Θ} (hE : MeasurableSet E) {g : X × X → X} (hg : Measurable g) :
    Integrable (fun p : X × X ↦ (M (g p)).real E) C :=
  Integrable.of_bound (((M.measurable_coe hE).comp hg).ennreal_toReal.aestronglyMeasurable) 1
    (ae_of_all C fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ)

private lemma pairwise_testing_transfer {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P₁ P₂ : Measure X}
    (M : Kernel X Θ) [IsMarkovKernel M] {E : Set Θ} (hE : MeasurableSet E)
    {d : X → X → ℝ} (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (hd_meas : Measurable fun p : X × X ↦ d p.1 p.2) {D ε δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (C : Measure (X × X)) [IsProbabilityMeasure C]
    (hC_fst : C.map Prod.fst = P₁) (hC_snd : C.map Prod.snd = P₂)
    (hd_int : Integrable (fun p ↦ d p.1 p.2) C) (hC_le : ∫ p, d p.1 p.2 ∂C ≤ D)
    (hpriv : ∀ x y : X, d x y ≤ 10 * D →
      IsApproxIndistinguishable (10 * ε * D) (10 * D * Real.exp (10 * ε * D) * δ) (M x) (M y)) :
    Real.exp (-(10 * ε * D)) * ((M ∘ₘ P₂).real E - 1 / 10) - 10 * D * δ ≤
      (M ∘ₘ P₁).real E := by
  -- Step 1: Express `(M ∘ₘ Pᵢ).real E` as coupling integrals and split on the good set `G`.
  let G : Set (X × X) := {p : X × X | d p.1 p.2 ≤ 10 * D}
  have hG : MeasurableSet G := measurableSet_le hd_meas measurable_const
  have hf₁ := integrable_kernel_measureReal_proj (C := C) M hE measurable_fst
  have hf₂ := integrable_kernel_measureReal_proj (C := C) M hE measurable_snd
  have hm : Measurable fun x : X ↦ (M x).real E := (M.measurable_coe hE).ennreal_toReal
  have hMP₁ : ∫ p : X × X, (M p.1).real E ∂C = (M ∘ₘ P₁).real E := by
    rw [measureReal_comp_eq_integral P₁ M hE, ← hC_fst,
      integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  have hMP₂ : ∫ p : X × X, (M p.2).real E ∂C = (M ∘ₘ P₂).real E := by
    rw [measureReal_comp_eq_integral P₂ M hE, ← hC_snd,
      integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  -- Step 2: Bound the integral over `G` by privacy and over `Gᶜ` by Markov's inequality.
  let c : ℝ := 10 * D * Real.exp (10 * ε * D) * δ
  have hG_bound : ∫ p in G, (M p.2).real E ∂C ≤ Real.exp (10 * ε * D) * (M ∘ₘ P₁).real E + c := by
    have hmono : ∫ p in G, (M p.2).real E ∂C ≤
        ∫ p in G, (Real.exp (10 * ε * D) * (M p.1).real E + c) ∂C :=
      setIntegral_mono_on hf₂.integrableOn
        ((hf₁.const_mul _).add (integrable_const c)).integrableOn hG
        fun p hp ↦ ((hpriv p.1 p.2 hp).approxIndistinguishableReal hE).2
    have hsplit : ∫ p in G, (Real.exp (10 * ε * D) * (M p.1).real E + c) ∂C =
        Real.exp (10 * ε * D) * (∫ p in G, (M p.1).real E ∂C) + c * C.real G := by
      rw [integral_add (hf₁.const_mul _).integrableOn (integrable_const c).integrableOn,
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (C.real G) c]
    have hle₁ : ∫ p in G, (M p.1).real E ∂C ≤ (M ∘ₘ P₁).real E :=
      hMP₁ ▸ setIntegral_le_integral hf₁ (ae_of_all C fun _ ↦ measureReal_nonneg)
    have hle₂ : c * C.real G ≤ c := by
      simpa using mul_le_mul_of_nonneg_left
        ((measureReal_mono (Set.subset_univ G)).trans_eq probReal_univ) (by positivity : 0 ≤ c)
    nlinarith [Real.exp_pos (10 * ε * D), hmono, hsplit, hle₁, hle₂]
  have hGc_bound : ∫ p in Gᶜ, (M p.2).real E ∂C ≤ 1 / 10 := by
    have hmono := setIntegral_mono_on hf₂.integrableOn (integrable_const (1 : ℝ)).integrableOn
      hG.compl fun _ _ ↦ (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
    rw [setIntegral_const, smul_eq_mul, mul_one] at hmono
    refine hmono.trans ?_
    rw [show Gᶜ = {p : X × X | 10 * D < d p.1 p.2} by ext p; simp [G, not_le]]
    exact coupling_tail_measureReal_le_tenth hd_nonneg hD hd_int hC_le
  -- Step 3: Combine both pieces and rescale by `exp (-(10 * ε * D))`.
  have hP₂_le : (M ∘ₘ P₂).real E ≤ Real.exp (10 * ε * D) * (M ∘ₘ P₁).real E + c + 1 / 10 := by
    rw [← hMP₂, ← integral_add_compl hG hf₂]
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hP₂_le (Real.exp_pos (-(10 * ε * D))).le
  have hinv : Real.exp (-(10 * ε * D)) * Real.exp (10 * ε * D) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hcalc : Real.exp (-(10 * ε * D)) * (Real.exp (10 * ε * D) * (M ∘ₘ P₁).real E + c + 1 / 10) =
      (M ∘ₘ P₁).real E + 10 * D * δ + Real.exp (-(10 * ε * D)) * (1 / 10) := by
    dsimp [c]
    linear_combination (M ∘ₘ P₁).real E * hinv + (10 * D * δ) * hinv
  linarith

private lemma zero_point_four_five_min_le_div {a : ℝ} (ha : 0 ≤ a) :
    0.45 * min 1 a ≤ 0.9 * a / (1 + a) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_total a 1 with ha1 | ha1
  · rw [min_eq_right ha1]; nlinarith
  · rw [min_eq_left ha1]; nlinarith

private lemma sum_div_card_le_biSup {ι : Type*} {I : Finset ι} (hI : I.Nonempty) {f : ι → ℝ} :
    (∑ i ∈ I, f i) / I.card ≤ ⨆ i ∈ I, f i := by
  have hbdd : BddAbove (Set.range fun i : ι ↦ ⨆ (_ : i ∈ I), f i) := by
    refine ((I.finite_toSet.image f).insert 0).bddAbove.mono ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ I
    · exact Or.inr ⟨i, hi, by simp [hi]⟩
    · simp [hi]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hI.card_pos)]
  calc
    ∑ i ∈ I, f i ≤ ∑ _i ∈ I, (⨆ j ∈ I, f j) := Finset.sum_le_sum fun i hi ↦ by
      have h1 : f i = ⨆ (_ : i ∈ I), f i := by simp [hi]
      exact h1 ▸ le_ciSup hbdd i
    _ = (⨆ j ∈ I, f j) * I.card := by simp [mul_comm]

private lemma isApproxIndistinguishable_ten_of_relDP {X Θ : Type*} [MeasurableSpace X]
    [MeasurableSpace Θ] {Adj : X → X → Prop} {M : Kernel X Θ} [IsMarkovKernel M] {d : X → X → ℝ}
    {D ε δ : ℝ} (hM : IsRelDifferentiallyPrivate Adj M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hchain : ∀ x y : X, d x y ≤ 10 * D → ∃ k : ℕ, (k : ℝ) ≤ 10 * D ∧ AdjChain Adj k x y) :
    ∀ x y : X, d x y ≤ 10 * D →
      IsApproxIndistinguishable (10 * ε * D) (10 * D * Real.exp (10 * ε * D) * δ) (M x) (M y) :=
  fun x y hxy ↦ by
    rw [show 10 * ε * D = 10 * D * ε by ring]
    exact hM.isApproxIndistinguishable_of_exists_adjChain hε hδ (hchain x y hxy)

/-- **Differentially private Fano multiple-testing lower bound** (Acharya–Sun–Zhang): for
$|I| \ge 2$ probability distributions $(P_i)_{i \in I}$ on $X$ admitting pairwise couplings of
expected $d$-cost at most $D$, pairwise disjoint measurable decision sets $(B_i)_{i \in I}$ on
$\Theta$, and a Markov kernel estimator $M : X \leadsto \Theta$ satisfying
$(10 \varepsilon D,\, 10 D e^{10 \varepsilon D} \delta)$-indistinguishability whenever
$d(x, y) \le 10 D$, the average error probability satisfies
$0.45 \min\!\bigl(1, (|I| - 1) / e^{10 \varepsilon D}\bigr) - 10 (|I| - 1) D \delta \le
\frac{1}{|I|} \sum_{i \in I} (1 - (M \circ_m P_i)(B_i))$. -/
theorem dp_fano_testing_lower_bound {ι X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {I : Finset ι} (hI : 2 ≤ I.card) {P : ι → Measure X}
    (hP : ∀ i ∈ I, IsProbabilityMeasure (P i)) {B : ι → Set Θ}
    (hB_meas : ∀ i ∈ I, MeasurableSet (B i)) (hB_disj : (I : Set ι).PairwiseDisjoint B)
    (M : Kernel X Θ) [IsMarkovKernel M] {d : X → X → ℝ} (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (hd_meas : Measurable fun p : X × X ↦ d p.1 p.2) {D ε δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hcoup : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∃ C : Measure (X × X), IsProbabilityMeasure C ∧
        C.map Prod.fst = P i ∧ C.map Prod.snd = P j ∧
        Integrable (fun p ↦ d p.1 p.2) C ∧ ∫ p, d p.1 p.2 ∂C ≤ D)
    (hpriv : ∀ x y : X, d x y ≤ 10 * D →
      IsApproxIndistinguishable (10 * ε * D) (10 * D * Real.exp (10 * ε * D) * δ) (M x) (M y)) :
    0.45 * min 1 (((I.card : ℝ) - 1) / Real.exp (10 * ε * D)) -
        10 * ((I.card : ℝ) - 1) * D * δ ≤
      (∑ i ∈ I, (1 - (M ∘ₘ P i).real (B i))) / I.card := by
  classical
  have hI_pos : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  have hI_sub : (0 : ℝ) ≤ (I.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ I.card := by exact_mod_cast hI
    linarith
  -- Step 1: Sum pairwise testing transfer across `j ∈ I.erase i` for each `i ∈ I`.
  have hrow : ∀ i ∈ I,
      Real.exp (-(10 * ε * D)) * ((∑ j ∈ I.erase i, (M ∘ₘ P j).real (B j)) -
        ((I.card : ℝ) - 1) * (1 / 10)) - ((I.card : ℝ) - 1) * (10 * D * δ) ≤
        1 - (M ∘ₘ P i).real (B i) := by
    intro i hi
    have _ := hP i hi
    have hsum_le : ∑ j ∈ I, (M ∘ₘ P i).real (B j) ≤ 1 :=
      (sum_measureReal_le_measureReal_univ hB_meas hB_disj).trans_eq probReal_univ
    have hdecomp := (Finset.add_sum_erase I (fun j ↦ (M ∘ₘ P i).real (B j)) hi).symm
    have hcard_erase : ((I.erase i).card : ℝ) = (I.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (by omega), Nat.cast_one]
    have hsum_pair : ∑ j ∈ I.erase i, (Real.exp (-(10 * ε * D)) *
        ((M ∘ₘ P j).real (B j) - 1 / 10) - 10 * D * δ) ≤
        ∑ j ∈ I.erase i, (M ∘ₘ P i).real (B j) := Finset.sum_le_sum fun j hj ↦ by
      have hjI : j ∈ I := Finset.mem_of_mem_erase hj
      obtain ⟨C, _, hC_fst, hC_snd, hd_int, hC_le⟩ :=
        hcoup i hi j hjI (Finset.ne_of_mem_erase hj).symm
      have _ := hP j hjI
      exact pairwise_testing_transfer M (hB_meas j hjI) hd_nonneg hd_meas hD hδ C hC_fst hC_snd
        hd_int hC_le hpriv
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      hcard_erase] at hsum_pair
    linarith
  -- Step 2: Average the row inequalities over `i ∈ I`.
  have htot := Finset.sum_le_sum hrow
  have hsum_erase_eq : ∑ i ∈ I, ∑ j ∈ I.erase i, (M ∘ₘ P j).real (B j) =
      ((I.card : ℝ) - 1) * ∑ j ∈ I, (M ∘ₘ P j).real (B j) := by
    rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_erase_eq_sub hi, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    ring
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    hsum_erase_eq] at htot
  let pBar : ℝ := (∑ i ∈ I, (M ∘ₘ P i).real (B i)) / I.card
  let pe : ℝ := (∑ i ∈ I, (1 - (M ∘ₘ P i).real (B i))) / I.card
  have hpe_eq : pe = 1 - pBar := by
    dsimp [pe, pBar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div,
      div_self hI_pos.ne']
  have hdiv : Real.exp (-(10 * ε * D)) * (((I.card : ℝ) - 1) * pBar -
      ((I.card : ℝ) - 1) * (1 / 10)) - ((I.card : ℝ) - 1) * (10 * D * δ) ≤ pe := by
    dsimp [pe, pBar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [show Real.exp (-(10 * ε * D)) * (((I.card : ℝ) - 1) *
        ((∑ i ∈ I, (M ∘ₘ P i).real (B i)) / I.card) - ((I.card : ℝ) - 1) * (1 / 10)) -
        ((I.card : ℝ) - 1) * (10 * D * δ) =
        (Real.exp (-(10 * ε * D)) * (((I.card : ℝ) - 1) * ∑ j ∈ I, (M ∘ₘ P j).real (B j) -
          ((I.card : ℝ) - 1) * ((I.card : ℝ) * (1 / 10))) -
          ((I.card : ℝ) - 1) * (10 * D * ((I.card : ℝ) * δ))) / I.card by
      field_simp [hI_pos.ne']]
    exact div_le_div_of_nonneg_right htot hI_pos.le
  -- Step 3: Solve the linear inequality for `pe` and apply `0.45 * min 1 a ≤ 0.9 a / (1 + a)`.
  let a : ℝ := ((I.card : ℝ) - 1) / Real.exp (10 * ε * D)
  have ha_nonneg : 0 ≤ a := div_nonneg hI_sub (Real.exp_pos _).le
  have hlin : a * (1 - pe - 1 / 10) - 10 * ((I.card : ℝ) - 1) * D * δ ≤ pe := by
    have h1 : a * (1 - pe - 1 / 10) = Real.exp (-(10 * ε * D)) * (((I.card : ℝ) - 1) * pBar -
        ((I.card : ℝ) - 1) * (1 / 10)) := by
      rw [show a = ((I.card : ℝ) - 1) * Real.exp (-(10 * ε * D)) by
        dsimp [a]; rw [Real.exp_neg, div_eq_mul_inv], hpe_eq]
      ring
    linarith
  have hdiv2 : 0.9 * a / (1 + a) - 10 * ((I.card : ℝ) - 1) * D * δ / (1 + a) ≤ pe := by
    rw [← sub_div]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  exact (sub_le_sub (zero_point_four_five_min_le_div ha_nonneg)
    (div_le_self (by positivity) (by linarith))).trans hdiv2

/-- Corollary of `dp_fano_testing_lower_bound` directly from relation-indexed differential privacy
`IsRelDifferentiallyPrivate Adj M ε δ` when $d(x, y) \le 10 D$ implies a $k$-step `AdjChain` with
$k \le 10 D$. -/
theorem dp_fano_testing_lower_bound_of_relDP {ι X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {I : Finset ι} (hI : 2 ≤ I.card) {P : ι → Measure X}
    (hP : ∀ i ∈ I, IsProbabilityMeasure (P i)) {B : ι → Set Θ}
    (hB_meas : ∀ i ∈ I, MeasurableSet (B i)) (hB_disj : (I : Set ι).PairwiseDisjoint B)
    (Adj : X → X → Prop) (M : Kernel X Θ) [IsMarkovKernel M] {d : X → X → ℝ}
    (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_meas : Measurable fun p : X × X ↦ d p.1 p.2)
    {D ε δ : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsRelDifferentiallyPrivate Adj M ε δ)
    (hchain : ∀ x y : X, d x y ≤ 10 * D → ∃ k : ℕ, (k : ℝ) ≤ 10 * D ∧ AdjChain Adj k x y)
    (hcoup : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∃ C : Measure (X × X), IsProbabilityMeasure C ∧
        C.map Prod.fst = P i ∧ C.map Prod.snd = P j ∧
        Integrable (fun p ↦ d p.1 p.2) C ∧ ∫ p, d p.1 p.2 ∂C ≤ D) :
    0.45 * min 1 (((I.card : ℝ) - 1) / Real.exp (10 * ε * D)) -
        10 * ((I.card : ℝ) - 1) * D * δ ≤
      (∑ i ∈ I, (1 - (M ∘ₘ P i).real (B i))) / I.card :=
  dp_fano_testing_lower_bound hI hP hB_meas hB_disj M hd_nonneg hd_meas hD hδ hcoup
    (isApproxIndistinguishable_ten_of_relDP hM hε hδ hchain)

section SemimetricFano

variable {ι X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {I : Finset ι}
  {P : ι → Measure X} {θ : ι → Θ} {ρ : Θ → Θ → ℝ} {α : ℝ} {d : X → X → ℝ} {D ε δ : ℝ}

private lemma dp_fano_semimetric_avg_miss_ge (hI : 2 ≤ I.card)
    (hP : ∀ i ∈ I, IsProbabilityMeasure (P i))
    (hρ_nonneg : ∀ u v, 0 ≤ ρ u v) (hρ_symm : ∀ u v, ρ u v = ρ v u)
    (hρ_tri : ∀ u v w, ρ u w ≤ ρ u v + ρ v w)
    (hρ_meas : ∀ i ∈ I, Measurable fun u ↦ ρ (θ i) u) (hα : 0 ≤ α)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → α ≤ ρ (θ i) (θ j))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ i ∈ I, klDiv (P i) Q ≠ ⊤)
    (M : Kernel X Θ) [IsMarkovKernel M]
    (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_meas : Measurable fun p : X × X ↦ d p.1 p.2)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hcoup : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∃ C : Measure (X × X), IsProbabilityMeasure C ∧
        C.map Prod.fst = P i ∧ C.map Prod.snd = P j ∧
        Integrable (fun p ↦ d p.1 p.2) C ∧ ∫ p, d p.1 p.2 ∂C ≤ D)
    (hpriv : ∀ x y : X, d x y ≤ 10 * D →
      IsApproxIndistinguishable (10 * ε * D) (10 * D * Real.exp (10 * ε * D) * δ) (M x) (M y)) :
    let B : ι → Set Θ := fun i ↦ {u : Θ | ENNReal.ofReal (ρ (θ i) u) < ENNReal.ofReal (α / 2)}
    (∀ i ∈ I, MeasurableSet (B i)) ∧ (∀ i, B i = {u : Θ | ρ (θ i) u < α / 2}) ∧
    max ((α / 2) * (1 - (((∑ i ∈ I, (klDiv (P i) Q).toReal) / I.card + Real.log 2) /
        Real.log I.card)))
      (0.225 * α * min 1 (((I.card : ℝ) - 1) / Real.exp (10 * ε * D)) -
        5 * α * ((I.card : ℝ) - 1) * D * δ) ≤
      (α / 2) * ((∑ i ∈ I, (1 - (M ∘ₘ P i).real (B i))) / I.card) := by
  let ρe : Θ → Θ → ℝ≥0∞ := fun u v ↦ ENNReal.ofReal (ρ u v)
  have hρe_symm : ∀ u v, ρe u v = ρe v u := fun u v ↦ by simp [ρe, hρ_symm u v]
  have hρe_tri : ∀ u v w, ρe u w ≤ ρe u v + ρe v w := fun u v w ↦ by
    dsimp [ρe]; rw [← ENNReal.ofReal_add (hρ_nonneg u v) (hρ_nonneg v w)]
    exact ENNReal.ofReal_le_ofReal (hρ_tri u v w)
  have hρe_meas : ∀ i ∈ I, Measurable fun u ↦ ρe (θ i) u :=
    fun i hi ↦ (hρ_meas i hi).ennreal_ofReal
  have hρe_sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ENNReal.ofReal α ≤ ρe (θ i) (θ j) :=
    fun i hi j hj hne ↦ ENNReal.ofReal_le_ofReal (hsep i hi j hj hne)
  let B : ι → Set Θ := fun i ↦ {u : Θ | ρe (θ i) u < ENNReal.ofReal (α / 2)}
  have hB_meas : ∀ i ∈ I, MeasurableSet (B i) :=
    fun i hi ↦ measurableSet_lt (hρe_meas i hi) measurable_const
  have hB_eq : ∀ i, B i = {u : Θ | ρ (θ i) u < α / 2} := fun i ↦ by
    ext u; dsimp [B, ρe]
    rcases (show 0 ≤ α / 2 by linarith).eq_or_lt with h0 | hpos
    · simp [← h0, not_lt.mpr (hρ_nonneg (θ i) u)]
    · simp [ENNReal.ofReal_lt_ofReal_iff hpos]
  have hclass := fano_finset_avg_ball_miss_ge hI hP hρe_symm hρe_tri hρe_meas hρe_sep Q hkl M
  have hdp := dp_fano_testing_lower_bound hI hP hB_meas
    (pairwiseDisjoint_openBall_of_symm_triangle hρe_symm hρe_tri hρe_sep) M hd_nonneg hd_meas hD
    hδ hcoup hpriv
  have hmiss_eq : 1 - (∑ i ∈ I, (M ∘ₘ P i).real (B i)) / I.card =
      (∑ i ∈ I, (1 - (M ∘ₘ P i).real (B i))) / I.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div,
      div_self (Nat.cast_ne_zero.mpr (by omega))]
  rw [hmiss_eq] at hclass
  refine ⟨hB_meas, hB_eq, max_le (mul_le_mul_of_nonneg_left hclass (by positivity)) ?_⟩
  linarith [mul_le_mul_of_nonneg_left hdp (by positivity : 0 ≤ α / 2)]

/-- **Average-risk combined classical and $(\varepsilon, \delta)$-DP Fano lower bound** under a
measurable symmetric semimetric $\rho$ satisfying the triangle inequality and $\alpha$-separation
($\alpha \ge 0$). -/
theorem dp_fano_avgRisk_lower_bound (hI : 2 ≤ I.card)
    (hP : ∀ i ∈ I, IsProbabilityMeasure (P i))
    (hρ_nonneg : ∀ u v, 0 ≤ ρ u v) (hρ_symm : ∀ u v, ρ u v = ρ v u)
    (hρ_tri : ∀ u v w, ρ u w ≤ ρ u v + ρ v w)
    (hρ_meas : ∀ i ∈ I, Measurable fun u ↦ ρ (θ i) u) (hα : 0 ≤ α)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → α ≤ ρ (θ i) (θ j))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ i ∈ I, klDiv (P i) Q ≠ ⊤)
    (M : Kernel X Θ) [IsMarkovKernel M]
    (hint : ∀ i ∈ I, Integrable (fun u ↦ ρ (θ i) u) (M ∘ₘ P i))
    (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_meas : Measurable fun p : X × X ↦ d p.1 p.2)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hcoup : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∃ C : Measure (X × X), IsProbabilityMeasure C ∧
        C.map Prod.fst = P i ∧ C.map Prod.snd = P j ∧
        Integrable (fun p ↦ d p.1 p.2) C ∧ ∫ p, d p.1 p.2 ∂C ≤ D)
    (hpriv : ∀ x y : X, d x y ≤ 10 * D →
      IsApproxIndistinguishable (10 * ε * D) (10 * D * Real.exp (10 * ε * D) * δ) (M x) (M y)) :
    max ((α / 2) * (1 - (((∑ i ∈ I, (klDiv (P i) Q).toReal) / I.card + Real.log 2) /
        Real.log I.card)))
      (0.225 * α * min 1 (((I.card : ℝ) - 1) / Real.exp (10 * ε * D)) -
        5 * α * ((I.card : ℝ) - 1) * D * δ) ≤
      (∑ i ∈ I, ∫ u, ρ (θ i) u ∂(M ∘ₘ P i)) / I.card := by
  let B : ι → Set Θ := fun i ↦ {u : Θ | ENNReal.ofReal (ρ (θ i) u) < ENNReal.ofReal (α / 2)}
  obtain ⟨hB_meas, hB_eq, hbound⟩ := dp_fano_semimetric_avg_miss_ge hI hP hρ_nonneg hρ_symm hρ_tri
    hρ_meas hα hsep Q hkl M hd_nonneg hd_meas hD hδ hcoup hpriv
  have hmiss_le : ∀ i ∈ I, (α / 2) * (1 - (M ∘ₘ P i).real (B i)) ≤
      ∫ u, ρ (θ i) u ∂(M ∘ₘ P i) := fun i hi ↦ by
    have _ := hP i hi
    rw [show 1 - (M ∘ₘ P i).real (B i) = (M ∘ₘ P i).real (B i)ᶜ by
      rw [measureReal_compl (hB_meas i hi), probReal_univ]]
    have hcompl_sub : (B i)ᶜ ⊆ {u : Θ | α / 2 ≤ ρ (θ i) u} := fun u hu ↦ by
      change u ∉ (fun j ↦ {v : Θ | ENNReal.ofReal (ρ (θ j) v) < ENNReal.ofReal (α / 2)}) i at hu
      rw [hB_eq i] at hu; exact not_lt.mp (by simpa using hu)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hcompl_sub) (by positivity)).trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun u ↦ hρ_nonneg (θ i) u)
        (hint i hi) (α / 2))
  refine hbound.trans ?_
  rw [mul_div_assoc', Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hmiss_le) (by positivity)

/-- **Worst-case risk combined classical and $(\varepsilon, \delta)$-DP Fano lower bound** for a
single Markov kernel estimator $M : X \leadsto \Theta$. -/
theorem dp_fano_maxRisk_lower_bound (hI : 2 ≤ I.card)
    (hP : ∀ i ∈ I, IsProbabilityMeasure (P i))
    (hρ_nonneg : ∀ u v, 0 ≤ ρ u v) (hρ_symm : ∀ u v, ρ u v = ρ v u)
    (hρ_tri : ∀ u v w, ρ u w ≤ ρ u v + ρ v w)
    (hρ_meas : ∀ i ∈ I, Measurable fun u ↦ ρ (θ i) u) (hα : 0 ≤ α)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → α ≤ ρ (θ i) (θ j))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ i ∈ I, klDiv (P i) Q ≠ ⊤)
    (M : Kernel X Θ) [IsMarkovKernel M]
    (hint : ∀ i ∈ I, Integrable (fun u ↦ ρ (θ i) u) (M ∘ₘ P i))
    (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_meas : Measurable fun p : X × X ↦ d p.1 p.2)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hcoup : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∃ C : Measure (X × X), IsProbabilityMeasure C ∧
        C.map Prod.fst = P i ∧ C.map Prod.snd = P j ∧
        Integrable (fun p ↦ d p.1 p.2) C ∧ ∫ p, d p.1 p.2 ∂C ≤ D)
    (hpriv : ∀ x y : X, d x y ≤ 10 * D →
      IsApproxIndistinguishable (10 * ε * D) (10 * D * Real.exp (10 * ε * D) * δ) (M x) (M y)) :
    max ((α / 2) * (1 - (((∑ i ∈ I, (klDiv (P i) Q).toReal) / I.card + Real.log 2) /
        Real.log I.card)))
      (0.225 * α * min 1 (((I.card : ℝ) - 1) / Real.exp (10 * ε * D)) -
        5 * α * ((I.card : ℝ) - 1) * D * δ) ≤
      ⨆ i ∈ I, ∫ u, ρ (θ i) u ∂(M ∘ₘ P i) :=
  (dp_fano_avgRisk_lower_bound hI hP hρ_nonneg hρ_symm hρ_tri hρ_meas hα hsep Q hkl M hint
    hd_nonneg hd_meas hD hδ hcoup hpriv).trans <|
    sum_div_card_le_biSup (Finset.card_pos.mp (by omega))

/-- **Semimetric minimax $(\varepsilon, \delta)$-DP Fano lower bound** (Acharya–Sun–Zhang): over all
$(\varepsilon, \delta)$-differentially private Markov kernel estimators $M : X \leadsto \Theta$ with
integrable semimetric risk, the minimax risk is bounded below by the maximum of the classical Fano
bound and the $(\varepsilon, \delta)$-DP Fano bound. -/
theorem dp_fano_minimaxRisk_lower_bound (hI : 2 ≤ I.card)
    (hP : ∀ i ∈ I, IsProbabilityMeasure (P i))
    (hρ_nonneg : ∀ u v, 0 ≤ ρ u v) (hρ_symm : ∀ u v, ρ u v = ρ v u)
    (hρ_tri : ∀ u v w, ρ u w ≤ ρ u v + ρ v w)
    (hρ_meas : ∀ i ∈ I, Measurable fun u ↦ ρ (θ i) u) (hα : 0 ≤ α)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → α ≤ ρ (θ i) (θ j))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ i ∈ I, klDiv (P i) Q ≠ ⊤)
    (Adj : X → X → Prop)
    (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_meas : Measurable fun p : X × X ↦ d p.1 p.2)
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hchain : ∀ x y : X, d x y ≤ 10 * D → ∃ k : ℕ, (k : ℝ) ≤ 10 * D ∧ AdjChain Adj k x y)
    (hcoup : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∃ C : Measure (X × X), IsProbabilityMeasure C ∧
        C.map Prod.fst = P i ∧ C.map Prod.snd = P j ∧
        Integrable (fun p ↦ d p.1 p.2) C ∧ ∫ p, d p.1 p.2 ∂C ≤ D) :
    max ((α / 2) * (1 - (((∑ i ∈ I, (klDiv (P i) Q).toReal) / I.card + Real.log 2) /
        Real.log I.card)))
      (0.225 * α * min 1 (((I.card : ℝ) - 1) / Real.exp (10 * ε * D)) -
        5 * α * ((I.card : ℝ) - 1) * D * δ) ≤
      sInf {R : ℝ | ∃ M : Kernel X Θ, IsMarkovKernel M ∧ IsRelDifferentiallyPrivate Adj M ε δ ∧
        (∀ i ∈ I, Integrable (fun u ↦ ρ (θ i) u) (M ∘ₘ P i)) ∧
        R = ⨆ i ∈ I, ∫ u, ρ (θ i) u ∂(M ∘ₘ P i)} := by
  obtain ⟨i₀, _⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  let M₀ : Kernel X Θ := Kernel.const X (Measure.dirac (θ i₀))
  have hM₀_int : ∀ i ∈ I, Integrable (fun u ↦ ρ (θ i) u) (M₀ ∘ₘ P i) := fun i hi ↦ by
    have _ := hP i hi
    have hcomp : M₀ ∘ₘ P i = Measure.dirac (θ i₀) := by simp [M₀]
    rw [hcomp]; exact integrable_dirac' (hρ_meas i hi).stronglyMeasurable eNorm_lt_top
  refine le_csInf ⟨_, M₀, inferInstance,
    fun x y _ ↦ by simpa [M₀] using isApproxIndistinguishable_refl (Measure.dirac (θ i₀)) hε hδ,
    hM₀_int, rfl⟩ ?_
  rintro _ ⟨M, hM_markov, hM_dp, hint, rfl⟩
  have _ : IsMarkovKernel M := hM_markov
  exact dp_fano_maxRisk_lower_bound hI hP hρ_nonneg hρ_symm hρ_tri hρ_meas hα hsep Q hkl M hint
    hd_nonneg hd_meas hD hδ hcoup (isApproxIndistinguishable_ten_of_relDP hM_dp hε hδ hchain)

/-- Extended-nonnegative minimax $(\varepsilon, \delta)$-DP Fano lower bound over all
$(\varepsilon, \delta)$-differentially private Markov kernels without requiring integrability of the
semimetric risk. -/
theorem dp_fano_minimaxRisk_erisk_lower_bound (hI : 2 ≤ I.card)
    (hP : ∀ i ∈ I, IsProbabilityMeasure (P i))
    (hρ_nonneg : ∀ u v, 0 ≤ ρ u v) (hρ_symm : ∀ u v, ρ u v = ρ v u)
    (hρ_tri : ∀ u v w, ρ u w ≤ ρ u v + ρ v w)
    (hρ_meas : ∀ i ∈ I, Measurable fun u ↦ ρ (θ i) u) (hα : 0 ≤ α)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → α ≤ ρ (θ i) (θ j))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ i ∈ I, klDiv (P i) Q ≠ ⊤)
    (Adj : X → X → Prop)
    (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_meas : Measurable fun p : X × X ↦ d p.1 p.2)
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hchain : ∀ x y : X, d x y ≤ 10 * D → ∃ k : ℕ, (k : ℝ) ≤ 10 * D ∧ AdjChain Adj k x y)
    (hcoup : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∃ C : Measure (X × X), IsProbabilityMeasure C ∧
        C.map Prod.fst = P i ∧ C.map Prod.snd = P j ∧
        Integrable (fun p ↦ d p.1 p.2) C ∧ ∫ p, d p.1 p.2 ∂C ≤ D) :
    ENNReal.ofReal (max ((α / 2) * (1 - (((∑ i ∈ I, (klDiv (P i) Q).toReal) / I.card +
          Real.log 2) / Real.log I.card)))
        (0.225 * α * min 1 (((I.card : ℝ) - 1) / Real.exp (10 * ε * D)) -
          5 * α * ((I.card : ℝ) - 1) * D * δ)) ≤
      ⨅ (M : Kernel X Θ) (_ : IsMarkovKernel M) (_ : IsRelDifferentiallyPrivate Adj M ε δ),
        ⨆ i ∈ I, ∫⁻ u, ENNReal.ofReal (ρ (θ i) u) ∂(M ∘ₘ P i) := by
  refine le_iInf fun M ↦ le_iInf fun hM_markov ↦ le_iInf fun hM_dp ↦ ?_
  have _ := hM_markov
  let B : ι → Set Θ := fun i ↦ {u : Θ | ENNReal.ofReal (ρ (θ i) u) < ENNReal.ofReal (α / 2)}
  obtain ⟨hB_meas, _, hreal_bound⟩ := dp_fano_semimetric_avg_miss_ge (ε := ε) hI hP hρ_nonneg
    hρ_symm hρ_tri hρ_meas hα hsep Q hkl M hd_nonneg hd_meas hD hδ hcoup
    (isApproxIndistinguishable_ten_of_relDP hM_dp hε hδ hchain)
  set S_risk := ⨆ i ∈ I, ∫⁻ u, ENNReal.ofReal (ρ (θ i) u) ∂(M ∘ₘ P i)
  have hterm : ∀ i ∈ I, ENNReal.ofReal ((α / 2) * (1 - (M ∘ₘ P i).real (B i))) ≤ S_risk := by
    intro i hi; have _ := hP i hi
    have hcompl_eq : ENNReal.ofReal ((α / 2) * (1 - (M ∘ₘ P i).real (B i))) =
        ENNReal.ofReal (α / 2) * (M ∘ₘ P i) (B i)ᶜ := by
      rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (by positivity),
        measureReal_compl (hB_meas i hi), probReal_univ]
    have hmarkov : ENNReal.ofReal (α / 2) * (M ∘ₘ P i) (B i)ᶜ ≤
        ∫⁻ u, ENNReal.ofReal (ρ (θ i) u) ∂(M ∘ₘ P i) := by
      rw [← setLIntegral_const (B i)ᶜ]
      exact (setLIntegral_mono' (hB_meas i hi).compl fun u hu ↦ not_lt.mp hu).trans
        (setLIntegral_le_lintegral _ _)
    exact hcompl_eq.trans_le
      (hmarkov.trans (le_biSup (fun j ↦ ∫⁻ u, ENNReal.ofReal (ρ (θ j) u) ∂(M ∘ₘ P j)) hi))
  have hnonneg : ∀ i ∈ I, 0 ≤ (α / 2) * (1 - (M ∘ₘ P i).real (B i)) := fun i hi ↦ by
    have _ := hP i hi
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
  have hI_pos : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  refine (ENNReal.ofReal_le_ofReal hreal_bound).trans <|
    (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top I.card)).1 ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    show (I.card : ℝ) * ((α / 2) * ((∑ i ∈ I, (1 - (M ∘ₘ P i).real (B i))) / I.card)) =
      ∑ i ∈ I, (α / 2) * (1 - (M ∘ₘ P i).real (B i)) by
      rw [← Finset.mul_sum]; field_simp [hI_pos.ne'],
    ENNReal.ofReal_sum_of_nonneg hnonneg]
  exact (Finset.sum_le_sum hterm).trans_eq (by simp)

end SemimetricFano

end DPFano

/-! ### Positive and sharpness witnesses -/

section Witnesses

private noncomputable def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := ⟨by
  simp [bernoulliBoolMeasure, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]⟩

private lemma bernoulliBoolMeasure_real_bool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBoolMeasure p).real {true} = p ∧
      (bernoulliBoolMeasure p).real {false} = 1 - p := by
  simp [bernoulliBoolMeasure, Measure.real, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

-- Positive non-vacuity witness on `Fin 3` and `Bool`: constructs three distinct Bernoulli
-- distributions on `Bool`, a non-constant `(log 2, 1/1000)`-private Markov kernel
-- `M : Bool ↝ Fin 3` under `(· ≠ ·)`, and certifies via `dp_fano_testing_lower_bound` and
-- `dp_fano_minimaxRisk_lower_bound` testing and minimax risk lower bounds of `0.448` and `0.224`.
private theorem exists_isRelDifferentiallyPrivate_and_dp_fano_witness :
    ∃ (P : Fin 3 → Measure Bool) (M : Kernel Bool (Fin 3)),
      (∀ i, IsProbabilityMeasure (P i)) ∧ IsMarkovKernel M ∧ M true ≠ M false ∧
      IsRelDifferentiallyPrivate (· ≠ ·) M (Real.log 2) (1 / 1000) ∧
      (0.448 : ℝ) ≤ (∑ i : Fin 3, (1 - (M ∘ₘ P i).real {i})) / 3 ∧
      (0.224 : ℝ) ≤ sInf {R : ℝ | ∃ M' : Kernel Bool (Fin 3), IsMarkovKernel M' ∧
        IsRelDifferentiallyPrivate (· ≠ ·) M' (Real.log 2) (1 / 1000) ∧
        (∀ i : Fin 3, Integrable (fun u : Fin 3 ↦ if i = u then (0 : ℝ) else 1) (M' ∘ₘ P i)) ∧
        R = ⨆ i ∈ (Finset.univ : Finset (Fin 3)),
          ∫ u : Fin 3, (if i = u then (0 : ℝ) else 1) ∂(M' ∘ₘ P i)} := by
  -- Step 1: Construct three Bernoulli laws `P` and a non-constant `(log 2, 1/1000)`-DP kernel `M`.
  let prob : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 / 100 | 1 => 1 / 40 | 2 => 1 / 20
  have hprob_mem : ∀ i : Fin 3, 0 ≤ prob i ∧ prob i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num
  let P : Fin 3 → Measure Bool := fun i ↦ bernoulliBoolMeasure (prob i)
  have hP : ∀ i : Fin 3, IsProbabilityMeasure (P i) :=
    fun i ↦ isProbabilityMeasure_bernoulliBoolMeasure (hprob_mem i).1 (hprob_mem i).2
  let μT : Measure (Fin 3) := ENNReal.ofReal (2 / 5) • Measure.dirac 0 +
    ENNReal.ofReal (2 / 5) • Measure.dirac 1 + ENNReal.ofReal (1 / 5) • Measure.dirac 2
  let μF : Measure (Fin 3) := ENNReal.ofReal (1 / 5) • Measure.dirac 0 +
    ENNReal.ofReal (2 / 5) • Measure.dirac 1 + ENNReal.ofReal (2 / 5) • Measure.dirac 2
  have hprob3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      IsProbabilityMeasure (ENNReal.ofReal a • Measure.dirac (0 : Fin 3) +
        ENNReal.ofReal b • Measure.dirac 1 + ENNReal.ofReal c • Measure.dirac 2) :=
    fun a b c ha hb hc hab ↦ ⟨by
      simp [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc, hab]⟩
  have hμT_prob : IsProbabilityMeasure μT :=
    hprob3 _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hμF_prob : IsProbabilityMeasure μF :=
    hprob3 _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let M : Kernel Bool (Fin 3) := ⟨fun b ↦ if b then μT else μF, .of_discrete⟩
  have hM_markov : IsMarkovKernel M := ⟨fun b ↦ by cases b <;> simpa [M]⟩
  have hM_ne : M true ≠ M false := fun heq ↦ by
    have hval := congrArg (fun ν : Measure (Fin 3) ↦ ν.real {0}) heq
    simp [M, μT, μF, Measure.real] at hval
    norm_num at hval
  have hM_dp : IsRelDifferentiallyPrivate (· ≠ ·) M (Real.log 2) (1 / 1000) := by
    classical
    refine (show IsRelDifferentiallyPrivate (· ≠ ·) M (Real.log 2) 0 from fun x y hne ↦ ?_).mono
      le_rfl (by norm_num)
    rw [isApproxIndistinguishable_iff_forall]
    intro E _
    have hsing : ∀ z : Fin 3, (M x).real {z} ≤ 2 * (M y).real {z} ∧
        (M y).real {z} ≤ 2 * (M x).real {z} := fun z ↦ by
      cases x <;> cases y <;> first | exact absurd rfl hne |
        (fin_cases z <;> simp [M, μT, μF, Measure.real] <;> norm_num)
    have hE_sum : ∀ ν : Measure (Fin 3), IsFiniteMeasure ν →
        ν.real E = ∑ z ∈ Finset.univ.filter (· ∈ E), ν.real {z} := fun ν _ ↦ by
      have hE_eq : E = ((Finset.univ.filter (· ∈ E) : Finset (Fin 3)) : Set (Fin 3)) := by
        ext z; simp
      conv_lhs => rw [hE_eq, measureReal_finset_eq_sum_singleton]
    rw [hE_sum _ inferInstance, hE_sum _ inferInstance, approxIndistinguishableReal_iff,
      Real.exp_log (by norm_num), add_zero, add_zero, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun z _ ↦ (hsing z).1, Finset.sum_le_sum fun z _ ↦ (hsing z).2⟩
  -- Step 2: Verify the discrete-metric adjacency chain and product coupling bound `D = 1 / 10`.
  let d : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  have hd_nonneg : ∀ x y, 0 ≤ d x y := fun x y ↦ by dsimp [d]; split_ifs <;> norm_num
  have hchain : ∀ x y : Bool, d x y ≤ 10 * (1 / 10 : ℝ) →
      ∃ k : ℕ, (k : ℝ) ≤ 10 * (1 / 10 : ℝ) ∧ AdjChain (· ≠ ·) k x y := fun x y _ ↦
    if hxy : x = y then ⟨0, by norm_num, hxy ▸ AdjChain.zero x⟩
    else ⟨1, by norm_num, AdjChain.one hxy⟩
  have hcoup : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      i ≠ j → ∃ C : Measure (Bool × Bool), IsProbabilityMeasure C ∧
        C.map Prod.fst = P i ∧ C.map Prod.snd = P j ∧
        Integrable (fun p ↦ d p.1 p.2) C ∧ ∫ p, d p.1 p.2 ∂C ≤ (1 / 10 : ℝ) := fun i _ j _ _ ↦ by
    have _ := hP i
    have _ := hP j
    refine ⟨(P i).prod (P j), inferInstance,
      by rw [← Measure.fst, Measure.fst_prod], by rw [← Measure.snd, Measure.snd_prod],
      Integrable.of_finite, ?_⟩
    have hprod_real : ∀ b₁ b₂ : Bool,
        ((P i).prod (P j)).real {(b₁, b₂)} = (P i).real {b₁} * (P j).real {b₂} := fun b₁ b₂ ↦ by
      rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]; rfl
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, d, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_zero,
      mul_one, zero_add, add_zero, hprod_real, P,
      (bernoulliBoolMeasure_real_bool (hprob_mem i).1 (hprob_mem i).2).1,
      (bernoulliBoolMeasure_real_bool (hprob_mem i).1 (hprob_mem i).2).2,
      (bernoulliBoolMeasure_real_bool (hprob_mem j).1 (hprob_mem j).2).1,
      (bernoulliBoolMeasure_real_bool (hprob_mem j).1 (hprob_mem j).2).2]
    fin_cases i <;> fin_cases j <;> norm_num [prob]
  -- Step 3: Apply the DP Fano testing and minimax lower bounds.
  have htest := dp_fano_testing_lower_bound_of_relDP (I := (Finset.univ : Finset (Fin 3)))
    (by simp) (fun i _ ↦ hP i) (fun i _ ↦ MeasurableSet.singleton i)
    (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij) (· ≠ ·) M hd_nonneg .of_discrete
    (D := 1 / 10) (ε := Real.log 2) (δ := 1 / 1000) (by norm_num)
    (Real.log_nonneg (by norm_num)) (by norm_num) hM_dp hchain hcoup
  have hexp_calc : Real.exp (10 * Real.log 2 * (1 / 10 : ℝ)) = 2 := by
    rw [show (10 : ℝ) * Real.log 2 * (1 / 10 : ℝ) = Real.log 2 by ring, Real.exp_log (by norm_num)]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, hexp_calc] at htest
  let ρ : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else 1
  have hkl : ∀ i ∈ (Finset.univ : Finset (Fin 3)), klDiv (P i) (P 0) ≠ ⊤ := fun i _ ↦ by
    refine klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_) Integrable.of_finite
    have hP0_pos : ∀ b : Bool, P 0 {b} ≠ 0 := fun b ↦ by
      cases b <;> simp [P, bernoulliBoolMeasure, prob]; norm_num
    simp [Set.eq_empty_of_forall_notMem fun b hb ↦
      hP0_pos b (le_antisymm (hs ▸ measure_mono (Set.singleton_subset_iff.mpr hb)) bot_le)]
  have _ := hP 0
  have hmin := dp_fano_minimaxRisk_lower_bound (I := (Finset.univ : Finset (Fin 3)))
    (θ := id) (ρ := ρ) (by simp) (fun i _ ↦ hP i)
    (fun u v ↦ by dsimp [ρ]; split_ifs <;> norm_num) (fun u v ↦ by dsimp [ρ]; simp [eq_comm])
    (fun u v w ↦ by fin_cases u <;> fin_cases v <;> fin_cases w <;> norm_num [ρ])
    (fun _ _ ↦ .of_discrete) zero_le_one (fun i _ j _ hij ↦ by simp [ρ, hij])
    (P 0) hkl (· ≠ ·) hd_nonneg .of_discrete (D := 1 / 10) (ε := Real.log 2) (δ := 1 / 1000)
    (by norm_num) (Real.log_nonneg (by norm_num)) (by norm_num) hchain hcoup
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, hexp_calc, id_eq] at hmin
  refine ⟨P, M, hP, hM_markov, hM_ne, hM_dp,
    (by norm_num : (0.448 : ℝ) ≤ 0.45 * min 1 (((3 : ℝ) - 1) / 2) -
      10 * ((3 : ℝ) - 1) * (1 / 10) * (1 / 1000)).trans htest, ?_⟩
  refine ((by norm_num : (0.224 : ℝ) ≤ 0.225 * 1 * min 1 (((3 : ℝ) - 1) / 2) -
    5 * 1 * ((3 : ℝ) - 1) * (1 / 10) * (1 / 1000)).trans
      ((le_max_right _ _).trans hmin)).trans_eq ?_
  congr 1; ext R; simp [ρ]

private lemma not_isApproxIndistinguishable_laplaceMeasure_of_lt {μ₁ μ₂ ε ε' : ℝ}
    (hε : 0 < ε) (hμ : μ₁ ≤ μ₂) (hlt : ε' < (μ₂ - μ₁) * ε) :
    ¬ IsApproxIndistinguishable ε' 0
      (TauCeti.Probability.laplaceMeasure μ₁ (1 / ε))
      (TauCeti.Probability.laplaceMeasure μ₂ (1 / ε)) := fun hInd ↦ by
  have hle := (hInd.approxIndistinguishableReal (measurableSet_Ioi (a := μ₂))).2
  have hb : 0 < 1 / ε := one_div_pos.mpr hε
  rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb le_rfl,
    TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb hμ] at hle
  simp only [sub_self, zero_div, neg_zero, Real.exp_zero, add_zero] at hle
  rw [show (-(μ₂ - μ₁)) / (1 / ε) = -((μ₂ - μ₁) * ε) by field_simp] at hle
  have hexp : 1 ≤ Real.exp (ε' - (μ₂ - μ₁) * ε) := by
    have hmul : Real.exp ε' * (Real.exp (-((μ₂ - μ₁) * ε)) / 2) =
        Real.exp (ε' - (μ₂ - μ₁) * ε) / 2 := by
      rw [mul_div_assoc', ← Real.exp_add]
      ring_nf
    linarith
  linarith [Real.log_nonneg hexp, Real.log_exp (ε' - (μ₂ - μ₁) * ε)]

/-- Sharpness witness for `isRelDifferentiallyPrivate_laplaceScalar`: on $\mathbb{R}$ with
$|x - x'| \le 1$, $x \mapsto \mathrm{Laplace}(x, 1 / \varepsilon)$ ($\varepsilon > 0$) is
$(\varepsilon, 0)$-private yet fails $(\varepsilon / 2, 0)$-privacy. -/
theorem not_isRelDifferentiallyPrivate_laplaceScalar_half {ε : ℝ} (hε : 0 < ε) :
    let Adj : ℝ → ℝ → Prop := fun x x' ↦ |x - x'| ≤ 1
    let M : ℝ → Measure ℝ := fun x ↦ TauCeti.Probability.laplaceMeasure x (1 / ε)
    IsRelDifferentiallyPrivate Adj M ε 0 ∧ ¬ IsRelDifferentiallyPrivate Adj M (ε / 2) 0 := by
  intro Adj M
  refine ⟨isRelDifferentiallyPrivate_laplaceScalar zero_lt_one hε fun _ _ h ↦ h, fun hDP ↦ ?_⟩
  exact not_isApproxIndistinguishable_laplaceMeasure_of_lt hε zero_le_one (by linarith)
    (hDP (by simp [Adj] : Adj 0 1))

/-- Sharpness witness for $k$-step pure group privacy: on $\mathbb{Z}$ with $|x - y| = 1$,
$x \mapsto \mathrm{Laplace}(x, 1 / \varepsilon)$ ($\varepsilon > 0$) is $(\varepsilon, 0)$-private,
connects $0$ to $k$ in $k$ steps, and fails $(\varepsilon', 0)$-indistinguishability for
$\varepsilon' < k \varepsilon$. -/
theorem not_isApproxIndistinguishable_adjChain_sharp (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let Adj : ℤ → ℤ → Prop := fun x y ↦ Int.natAbs (x - y) = 1
    let M : ℤ → Measure ℝ := fun x ↦ TauCeti.Probability.laplaceMeasure (x : ℝ) (1 / ε)
    IsRelDifferentiallyPrivate Adj M ε 0 ∧ AdjChain Adj k 0 (k : ℤ) ∧
      ∀ ε' < (k : ℝ) * ε, ¬ IsApproxIndistinguishable ε' 0 (M 0) (M (k : ℤ)) := by
  intro Adj M
  have hDP : IsRelDifferentiallyPrivate Adj M ε 0 :=
    isRelDifferentiallyPrivate_laplaceScalar zero_lt_one hε fun x y hadj ↦ by
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hadj, Nat.cast_one]
  have hChain : AdjChain Adj k 0 (k : ℤ) := by
    simpa using adjChain_of_chain (Adj := Adj) (x := fun i : ℕ ↦ (i : ℤ)) fun i _ ↦ by
      change Int.natAbs ((i : ℤ) - ((i + 1 : ℕ) : ℤ)) = 1
      rw [show (i : ℤ) - ((i + 1 : ℕ) : ℤ) = -1 by push_cast; ring]; decide
  refine ⟨hDP, hChain, fun ε' hlt hInd ↦ ?_⟩
  simpa [M] using not_isApproxIndistinguishable_laplaceMeasure_of_lt hε (Nat.cast_nonneg k)
    (by simpa using hlt) (by simpa [M] using hInd)

/-- Sharpness witness for $k$-step $\delta$-amplification at $\varepsilon = 0$: on `Fin (k + 1)`
with $|i - j| = 1$, for $0 \le \delta$ and $k \delta \le 1$, there exists a $(0, \delta)$-private
kernel $M : \mathrm{Fin}\,(k + 1) \to \mathrm{Measure}\,\mathrm{Bool}$ failing
$(0, \delta')$-indistinguishability between $0$ and $k$ for all $\delta' < k \delta$. -/
theorem not_isApproxIndistinguishable_adjChain_delta_sharp {k : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hkδ : (k : ℝ) * δ ≤ 1) :
    ∃ M : Fin (k + 1) → Measure Bool,
      let Adj : Fin (k + 1) → Fin (k + 1) → Prop := fun i j ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val
      (∀ i, IsProbabilityMeasure (M i)) ∧ IsRelDifferentiallyPrivate Adj M 0 δ ∧
      AdjChain Adj k ⟨0, Nat.zero_lt_succ k⟩ ⟨k, Nat.lt_succ_self k⟩ ∧
      ∀ δ' < (k : ℝ) * δ, ¬ IsApproxIndistinguishable 0 δ'
        (M ⟨0, Nat.zero_lt_succ k⟩) (M ⟨k, Nat.lt_succ_self k⟩) := by
  let M : Fin (k + 1) → Measure Bool := fun i ↦ bernoulliBoolMeasure ((i.val : ℝ) * δ)
  let Adj : Fin (k + 1) → Fin (k + 1) → Prop := fun i j ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val
  have hmem : ∀ i : Fin (k + 1), 0 ≤ (i.val : ℝ) * δ ∧ (i.val : ℝ) * δ ≤ 1 := fun i ↦
    ⟨mul_nonneg (Nat.cast_nonneg i.val) hδ,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) hδ).trans hkδ⟩
  have hM_prob : ∀ i, IsProbabilityMeasure (M i) :=
    fun i ↦ isProbabilityMeasure_bernoulliBoolMeasure (hmem i).1 (hmem i).2
  have hDP : IsRelDifferentiallyPrivate Adj M 0 δ := fun i j hadj ↦ by
    have _ := hM_prob i; have _ := hM_prob j
    have hdiff : |(i.val : ℝ) * δ - (j.val : ℝ) * δ| = δ := by
      rcases hadj with h | h
      · have hj : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast h.symm
        rw [hj, show (i.val : ℝ) * δ - ((i.val : ℝ) + 1) * δ =
            -δ by ring, abs_neg, abs_of_nonneg hδ]
      · have hi : (i.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast h.symm
        rw [hi, show ((j.val : ℝ) + 1) * δ - (j.val : ℝ) * δ = δ by ring, abs_of_nonneg hδ]
    rw [isApproxIndistinguishable_iff_forall]; intro E _
    rw [approxIndistinguishableReal_iff, Real.exp_zero, one_mul, one_mul]
    by_cases ht : true ∈ E <;> by_cases hf : false ∈ E
    · rw [show E = Set.univ by ext b; cases b <;> simp [ht, hf], probReal_univ, probReal_univ]
      exact ⟨by linarith, by linarith⟩
    · rw [show E = {true} by ext b; cases b <;> simp [ht, hf],
        (bernoulliBoolMeasure_real_bool (hmem i).1 (hmem i).2).1,
        (bernoulliBoolMeasure_real_bool (hmem j).1 (hmem j).2).1]
      exact ⟨by linarith [(abs_le.mp hdiff.le).2], by linarith [(abs_le.mp hdiff.le).1]⟩
    · rw [show E = {false} by ext b; cases b <;> simp [ht, hf],
        (bernoulliBoolMeasure_real_bool (hmem i).1 (hmem i).2).2,
        (bernoulliBoolMeasure_real_bool (hmem j).1 (hmem j).2).2]
      exact ⟨by linarith [(abs_le.mp hdiff.le).1], by linarith [(abs_le.mp hdiff.le).2]⟩
    · rw [show E = ∅ by ext b; cases b <;> simp [ht, hf]]; simp [hδ]
  have hChain : AdjChain Adj k ⟨0, Nat.zero_lt_succ k⟩ ⟨k, Nat.lt_succ_self k⟩ := by
    let x : ℕ → Fin (k + 1) :=
      fun i ↦ if h : i ≤ k then ⟨i, Nat.lt_succ_of_le h⟩ else ⟨0, by omega⟩
    rw [show ⟨0, Nat.zero_lt_succ k⟩ = x 0 by simp [x],
      show ⟨k, Nat.lt_succ_self k⟩ = x k by simp [x]]
    exact adjChain_of_chain fun i hi ↦ by simp [x, Nat.succ_le_of_lt hi, hi.le, Adj]
  refine ⟨M, hM_prob, hDP, hChain, fun δ' hlt hInd ↦ ?_⟩
  have h2 := (hInd.approxIndistinguishableReal (MeasurableSet.singleton true)).2
  rw [Real.exp_zero, one_mul, (bernoulliBoolMeasure_real_bool (hmem ⟨k, Nat.lt_succ_self k⟩).1
    (hmem ⟨k, Nat.lt_succ_self k⟩).2).1, (bernoulliBoolMeasure_real_bool
    (hmem ⟨0, Nat.zero_lt_succ k⟩).1 (hmem ⟨0, Nat.zero_lt_succ k⟩).2).1] at h2
  simp only [Nat.cast_zero, zero_mul, zero_add] at h2
  linarith

end Witnesses

end InformationTheory
