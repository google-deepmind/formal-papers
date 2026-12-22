/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import PaperLib.MeasureTheory.Function.Lp.Dual

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak-$*$ Convergence and Sequential Compactness in `L^∞(μ)`

This module develops sequential and filter-based weak-$*$ convergence in `L^∞(μ)` paired against
`L¹(μ)`, together with the sequential Banach–Alaoglu theorem on `σ`-finite measure spaces whose
predual `L¹(μ)` is separable. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

A family `F : ι → Lp 𝕜 ∞ μ` converges weak-$*$ along a filter `l` to `G : Lp 𝕜 ∞ μ`
(`MeasureTheory.Lp.WeakStarTendsto`) when `i ↦ ∫ x, F i x * h x ∂μ` converges to
`∫ x, G x * h x ∂μ` for every `h : Lp 𝕜 1 μ`. On `σ`-finite spaces,
`MeasureTheory.Lp.dualOneEquivSigmaFinite` identifies this with convergence in
`WeakDual 𝕜 (Lp 𝕜 1 μ)`, yielding uniqueness of limits, weak-$*$ lower semicontinuity of the
`L^∞` norm, and—via `WeakDual.isSeqCompact_closedBall` when `L¹(μ)` is separable—weak-$*$
sequential compactness of norm-bounded sequences in `L^∞(μ)`.

## Main definitions

* `MeasureTheory.Lp.WeakStarTendsto`: filter-based weak-$*$ convergence in `L^∞(μ)` paired
  against `L¹(μ)`.

## Main results

* `MeasureTheory.Lp.weakStarTendsto_def`, `MeasureTheory.Lp.weakStarTendsto_iff`,
  `MeasureTheory.Lp.weakStarTendsto_iff_integrable`,
  `MeasureTheory.Lp.weakStarTendsto_iff_weakDual`:
  characterizations of weak-$*$ convergence in `L^∞(μ)` against `L¹(μ)`, integrable functions, and
  `WeakDual 𝕜 (Lp 𝕜 1 μ)`.
* `MeasureTheory.Lp.WeakStarTendsto.unique`, `MeasureTheory.Lp.WeakStarTendsto.add`,
  `MeasureTheory.Lp.WeakStarTendsto.sub`, `MeasureTheory.Lp.WeakStarTendsto.neg`,
  `MeasureTheory.Lp.WeakStarTendsto.smul`, `MeasureTheory.Lp.WeakStarTendsto.tendsto_smul`,
  `MeasureTheory.Lp.WeakStarTendsto.comp`, `MeasureTheory.Lp.WeakStarTendsto.const`,
  `MeasureTheory.Lp.WeakStarTendsto.zero_of_tendsto_norm`,
  `MeasureTheory.Lp.WeakStarTendsto.of_tendsto_norm`,
  `MeasureTheory.Lp.norm_le_of_weakStarTendsto`,
  `MeasureTheory.Lp.weakStarTendsto_of_bdd_of_dense`:
  uniqueness, algebraic closure, norm lower semicontinuity, and the boundedness-plus-density
  criterion.
* `MeasureTheory.Lp.exists_subseq_weakStarTendsto`,
  `MeasureTheory.Lp.exists_subseq_weakStarTendsto_of_isSeparable`,
  `MeasureTheory.Lp.weakStarTendsto_of_forall_subseq_exists`,
  `MeasureTheory.Lp.weakStarTendsto_of_bdd_of_subseq_eq`:
  sequential Banach–Alaoglu compactness in `L^∞(μ)` and subsequence convergence criteria.
* `MeasureTheory.Lp.weakStarTendsto_indicatorConstLp_shift_volume`,
  `MeasureTheory.Lp.weakStarTendsto_nonzero_volume_witness`:
  sliding-indicator sharpness counterexample to norm convergence and non-zero weak-$*$ limit
  witness on `(ℝ, volume)`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010, doi:10.1007/978-0-387-70914-7.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991, ISBN 0-07-054236-8.
* N. Dunford and J. T. Schwartz, *Linear Operators, Part I: General Theory*,
  Wiley Classics Library, John Wiley & Sons, 1988, ISBN 0-471-60848-3.
* Guangfu Cao, Li He, Shuqing Zhang, *Compactness of Toeplitz Operators on the Bergman Space*,
  arXiv:2609.24614 (2026) (source licensed under CC BY 4.0).

## Tags

weak-star convergence, L-infinity, Banach-Alaoglu, sequential compactness
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {μ : Measure α}

section WeakStarConvergence

/-- Weak-* convergence in `L^∞(μ)`: a family `F : ι → Lp 𝕜 ∞ μ` converges weak-* along
a filter `l` to `G : Lp 𝕜 ∞ μ` when `∫ x, F i x * h x ∂μ → ∫ x, G x * h x ∂μ` for every
`h ∈ L¹(μ)`. -/
@[expose]
def WeakStarTendsto {ι : Type*} (F : ι → Lp 𝕜 ∞ μ) (l : Filter ι) (G : Lp 𝕜 ∞ μ) : Prop :=
  ∀ h : Lp 𝕜 1 μ, Tendsto (fun i ↦ ∫ x, F i x * h x ∂μ) l (𝓝 (∫ x, G x * h x ∂μ))

/-- Definitional unfolding of `MeasureTheory.Lp.WeakStarTendsto`. -/
theorem weakStarTendsto_def {ι : Type*} (F : ι → Lp 𝕜 ∞ μ) (l : Filter ι) (G : Lp 𝕜 ∞ μ) :
    WeakStarTendsto F l G =
      ∀ h : Lp 𝕜 1 μ, Tendsto (fun i ↦ ∫ x, F i x * h x ∂μ) l (𝓝 (∫ x, G x * h x ∂μ)) :=
  rfl

/-- Characterization of `MeasureTheory.Lp.WeakStarTendsto` by convergence of pairings against all
`h ∈ L¹(μ)`. -/
theorem weakStarTendsto_iff {ι : Type*} {F : ι → Lp 𝕜 ∞ μ} {l : Filter ι} {G : Lp 𝕜 ∞ μ} :
    WeakStarTendsto F l G ↔
      ∀ h : Lp 𝕜 1 μ, Tendsto (fun i ↦ ∫ x, F i x * h x ∂μ) l (𝓝 (∫ x, G x * h x ∂μ)) :=
  Iff.rfl

/-- Weak-$*$ convergence in $L^\infty(\mu)$ is equivalent to convergence of pairings against every
integrable function `h : α → 𝕜`. -/
theorem weakStarTendsto_iff_integrable {ι : Type*} {F : ι → Lp 𝕜 ∞ μ} {l : Filter ι}
    {G : Lp 𝕜 ∞ μ} :
    WeakStarTendsto F l G ↔
      ∀ h : α → 𝕜, Integrable h μ →
        Tendsto (fun i ↦ ∫ x, F i x * h x ∂μ) l (𝓝 (∫ x, G x * h x ∂μ)) := by
  refine ⟨fun hF h hh ↦ ?_, fun hF h ↦ hF h (memLp_one_iff_integrable.mp (Lp.memLp h))⟩
  let h₁ : Lp 𝕜 1 μ := (memLp_one_iff_integrable.mpr hh).toLp h
  have hint : ∀ u : Lp 𝕜 ∞ μ, ∫ x, u x * h x ∂μ = ∫ x, u x * h₁ x ∂μ := fun u ↦ by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_one_iff_integrable.mpr hh).coeFn_toLp] with x hx
    rw [hx]
  simpa only [hint] using hF h₁

/-- On a `σ`-finite measure space, weak-$*$ convergence in $L^\infty(\mu)$ is equivalent to
convergence in `WeakDual 𝕜 (Lp 𝕜 1 μ)` via `dualOneEquivSigmaFinite 𝕜 μ`. -/
theorem weakStarTendsto_iff_weakDual [SigmaFinite μ] {ι : Type*} {F : ι → Lp 𝕜 ∞ μ}
    {l : Filter ι} {G : Lp 𝕜 ∞ μ} :
    WeakStarTendsto F l G ↔
      Tendsto (fun i ↦ StrongDual.toWeakDual (dualOneEquivSigmaFinite 𝕜 μ (F i))) l
        (𝓝 (StrongDual.toWeakDual (dualOneEquivSigmaFinite 𝕜 μ G))) := by
  rw [WeakDual.tendsto_iff_forall_eval_tendsto, weakStarTendsto_iff]
  refine forall_congr' fun h ↦ ?_
  simp only [StrongDual.toWeakDual_apply, dualOneEquivSigmaFinite_apply]

/-- Weak-$*$ limits in $L^\infty(\mu)$ are unique along any nontrivial filter when `μ` is
`σ`-finite. -/
theorem WeakStarTendsto.unique [SigmaFinite μ] {ι : Type*} {F : ι → Lp 𝕜 ∞ μ} {l : Filter ι}
    [l.NeBot] {G₁ G₂ : Lp 𝕜 ∞ μ} (h₁ : WeakStarTendsto F l G₁) (h₂ : WeakStarTendsto F l G₂) :
    G₁ = G₂ := by
  have hw₁ := weakStarTendsto_iff_weakDual.mp h₁
  have hw₂ := weakStarTendsto_iff_weakDual.mp h₂
  exact (dualOneEquivSigmaFinite 𝕜 μ).injective
    (StrongDual.toWeakDual.injective (tendsto_nhds_unique hw₁ hw₂))

private lemma norm_integral_mul_le (u : Lp 𝕜 ∞ μ) (h : Lp 𝕜 1 μ) :
    ‖∫ x, u x * h x ∂μ‖ ≤ ‖u‖ * ‖h‖ := by
  calc ‖∫ x, u x * h x ∂μ‖
      = ‖∫ x, (u • h : Lp 𝕜 1 μ) x ∂μ‖ := by
        congr 1
        exact integral_congr_ae (Lp.coeFn_lpSMul u h).symm
    _ ≤ ∫ x, ‖(u • h : Lp 𝕜 1 μ) x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ‖u • h‖ := (L1.norm_eq_integral_norm _).symm
    _ ≤ ‖u‖ * ‖h‖ := Lp.norm_smul_le u h

private lemma lpPairing_mul_eq (u : Lp 𝕜 ∞ μ) (h : Lp 𝕜 1 μ) :
    (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ ∞ 1 u h = ∫ x, u x * h x ∂μ := by
  simp [ContinuousLinearMap.lpPairing_eq_integral]

/-- Weak-$*$ convergence in $L^\infty(\mu)$ is preserved under pointwise addition. -/
theorem WeakStarTendsto.add {ι : Type*} {F₁ F₂ : ι → Lp 𝕜 ∞ μ} {l : Filter ι} {G₁ G₂ : Lp 𝕜 ∞ μ}
    (h₁ : WeakStarTendsto F₁ l G₁) (h₂ : WeakStarTendsto F₂ l G₂) :
    WeakStarTendsto (fun i ↦ F₁ i + F₂ i) l (G₁ + G₂) := by
  intro h
  simpa only [← lpPairing_mul_eq, map_add, add_apply] using (h₁ h).add (h₂ h)

/-- Weak-$*$ convergence in $L^\infty(\mu)$ is preserved under pointwise subtraction. -/
theorem WeakStarTendsto.sub {ι : Type*} {F₁ F₂ : ι → Lp 𝕜 ∞ μ} {l : Filter ι} {G₁ G₂ : Lp 𝕜 ∞ μ}
    (h₁ : WeakStarTendsto F₁ l G₁) (h₂ : WeakStarTendsto F₂ l G₂) :
    WeakStarTendsto (fun i ↦ F₁ i - F₂ i) l (G₁ - G₂) := by
  intro h
  simpa only [← lpPairing_mul_eq, map_sub, sub_apply] using (h₁ h).sub (h₂ h)

/-- Weak-$*$ convergence in $L^\infty(\mu)$ is preserved under pointwise negation. -/
theorem WeakStarTendsto.neg {ι : Type*} {F : ι → Lp 𝕜 ∞ μ} {l : Filter ι} {G : Lp 𝕜 ∞ μ}
    (hF : WeakStarTendsto F l G) :
    WeakStarTendsto (fun i ↦ -F i) l (-G) := by
  intro h
  simpa only [← lpPairing_mul_eq, map_neg, neg_apply] using (hF h).neg

/-- Weak-$*$ convergence is preserved under multiplication by a convergent scalar family. -/
theorem WeakStarTendsto.tendsto_smul {ι : Type*} {c : ι → 𝕜} {c₀ : 𝕜} {F : ι → Lp 𝕜 ∞ μ}
    {l : Filter ι} {G : Lp 𝕜 ∞ μ} (hc : Tendsto c l (𝓝 c₀)) (hF : WeakStarTendsto F l G) :
    WeakStarTendsto (fun i ↦ c i • F i) l (c₀ • G) := by
  intro h
  simpa only [← lpPairing_mul_eq, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using
    hc.mul (hF h)

/-- Weak-$*$ convergence in $L^\infty(\mu)$ is preserved under constant scalar multiplication. -/
theorem WeakStarTendsto.smul {ι : Type*} {F : ι → Lp 𝕜 ∞ μ} {l : Filter ι} {G : Lp 𝕜 ∞ μ}
    (hF : WeakStarTendsto F l G) (c : 𝕜) :
    WeakStarTendsto (fun i ↦ c • F i) l (c • G) :=
  hF.tendsto_smul tendsto_const_nhds

/-- Weak-$*$ convergence passes along filter compositions. -/
theorem WeakStarTendsto.comp {ι κ : Type*} {F : ι → Lp 𝕜 ∞ μ} {l : Filter ι} {G : Lp 𝕜 ∞ μ}
    (hF : WeakStarTendsto F l G) {φ : κ → ι} {l' : Filter κ} (hφ : Tendsto φ l' l) :
    WeakStarTendsto (F ∘ φ) l' G :=
  fun h ↦ (hF h).comp hφ

/-- Every constant family in $L^\infty(\mu)$ converges weak-$*$ to itself. -/
theorem WeakStarTendsto.const {ι : Type*} (l : Filter ι) (G : Lp 𝕜 ∞ μ) :
    WeakStarTendsto (fun _ ↦ G) l G :=
  fun _ ↦ tendsto_const_nhds

/-- A family in $L^\infty(\mu)$ whose norms tend to `0` converges weak-$*$ to `0`. -/
theorem WeakStarTendsto.zero_of_tendsto_norm {ι : Type*} {F : ι → Lp 𝕜 ∞ μ} {l : Filter ι}
    (hF : Tendsto (fun i ↦ ‖F i‖) l (𝓝 0)) :
    WeakStarTendsto F l 0 := by
  intro h
  have hzero : ∫ x, (0 : Lp 𝕜 ∞ μ) x * h x ∂μ = 0 := by
    rw [← lpPairing_mul_eq, map_zero, zero_apply]
  rw [hzero]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_integral_mul_le (F i) h) ?_
  simpa using hF.mul_const ‖h‖

/-- Norm convergence in $L^\infty(\mu)$ implies weak-$*$ convergence. -/
theorem WeakStarTendsto.of_tendsto_norm {ι : Type*} {F : ι → Lp 𝕜 ∞ μ} {l : Filter ι}
    {G : Lp 𝕜 ∞ μ} (hF : Tendsto F l (𝓝 G)) :
    WeakStarTendsto F l G := by
  have hdiff : WeakStarTendsto (fun i ↦ F i - G) l 0 :=
    WeakStarTendsto.zero_of_tendsto_norm
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hF))
  simpa only [sub_add_cancel, zero_add] using hdiff.add (WeakStarTendsto.const l G)

/-- Weak-$*$ lower semicontinuity of the $L^\infty(\mu)$ norm on `σ`-finite measure spaces. -/
theorem norm_le_of_weakStarTendsto [SigmaFinite μ] {ι : Type*} {F : ι → Lp 𝕜 ∞ μ}
    {l : Filter ι} [l.NeBot] {G : Lp 𝕜 ∞ μ} {C : ℝ}
    (hF : WeakStarTendsto F l G) (hbdd : ∀ᶠ i in l, ‖F i‖ ≤ C) :
    ‖G‖ ≤ C := by
  have hlim := weakStarTendsto_iff_weakDual.mp hF
  have hmem : ∀ᶠ i in l, StrongDual.toWeakDual (dualOneEquivSigmaFinite 𝕜 μ (F i)) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (Lp 𝕜 1 μ)) C := by
    filter_upwards [hbdd] with i hi
    change WeakDual.toStrongDual (StrongDual.toWeakDual (dualOneEquivSigmaFinite 𝕜 μ (F i))) ∈
      Metric.closedBall 0 C
    rw [StrongDual.toStrongDual_toWeakDual, _root_.mem_closedBall_zero_iff,
      (dualOneEquivSigmaFinite 𝕜 μ).norm_map]
    exact hi
  have hG := (WeakDual.isClosed_closedBall (0 : StrongDual 𝕜 (Lp 𝕜 1 μ)) C).mem_of_tendsto
    hlim hmem
  change WeakDual.toStrongDual (StrongDual.toWeakDual (dualOneEquivSigmaFinite 𝕜 μ G)) ∈
    Metric.closedBall 0 C at hG
  rwa [StrongDual.toStrongDual_toWeakDual, _root_.mem_closedBall_zero_iff,
    (dualOneEquivSigmaFinite 𝕜 μ).norm_map] at hG

/-- Density criterion for weak-$*$ convergence in $L^\infty(\mu)$: an eventually norm-bounded
family that converges when paired against a dense subset `S ⊆ L¹(μ)` converges weak-$*$. -/
theorem weakStarTendsto_of_bdd_of_dense {ι : Type*} {F : ι → Lp 𝕜 ∞ μ} {l : Filter ι}
    {G : Lp 𝕜 ∞ μ} (hbdd : ∃ C : ℝ, ∀ᶠ i in l, ‖F i‖ ≤ C) {S : Set (Lp 𝕜 1 μ)}
    (hS : Dense S)
    (hconv : ∀ h ∈ S, Tendsto (fun i ↦ ∫ x, F i x * h x ∂μ) l (𝓝 (∫ x, G x * h x ∂μ))) :
    WeakStarTendsto F l G := by
  obtain ⟨C, hC⟩ := hbdd
  let M : ℝ := max C 0 + ‖G‖ + 1
  have hM : 0 < M := by positivity
  have hdiff_bdd : ∀ᶠ i in l, ‖F i - G‖ ≤ M := by
    filter_upwards [hC] with i hi
    calc ‖F i - G‖ ≤ ‖F i‖ + ‖G‖ := norm_sub_le _ _
      _ ≤ C + ‖G‖ := add_le_add_left hi ‖G‖
      _ ≤ M := by linarith [le_max_left C 0]
  intro h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hkS, hk_dist⟩ := Metric.mem_closure_iff.mp (hS h) (ε / (2 * M)) (by positivity)
  have hk_norm : ‖h - k‖ < ε / (2 * M) := by simpa only [_root_.dist_eq_norm] using hk_dist
  have hk_ev : ∀ᶠ i in l, dist (∫ x, F i x * k x ∂μ) (∫ x, G x * k x ∂μ) < ε / 2 :=
    (Metric.tendsto_nhds.mp (hconv k hkS)) (ε / 2) (half_pos hε)
  filter_upwards [hdiff_bdd, hk_ev] with i hiM hik
  let B := (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ ∞ 1
  have hB_diff : B (F i - G) k = B (F i) k - B G k := by
    rw [map_sub, sub_apply]
  have hsplit : (∫ x, F i x * h x ∂μ) - (∫ x, G x * h x ∂μ) =
      (∫ x, (F i - G) x * (h - k) x ∂μ) +
        ((∫ x, F i x * k x ∂μ) - (∫ x, G x * k x ∂μ)) := by
    simp only [← lpPairing_mul_eq]
    calc B (F i) h - B G h = B (F i - G) h := by rw [map_sub, sub_apply]
      _ = B (F i - G) (h - k) + B (F i - G) k := by
          rw [← map_add, sub_add_cancel]
      _ = B (F i - G) (h - k) + (B (F i) k - B G k) := by rw [hB_diff]
  have hterm1 : ‖∫ x, (F i - G) x * (h - k) x ∂μ‖ < ε / 2 := by
    calc ‖∫ x, (F i - G) x * (h - k) x ∂μ‖
        ≤ ‖F i - G‖ * ‖h - k‖ := norm_integral_mul_le (F i - G) (h - k)
      _ ≤ M * ‖h - k‖ := mul_le_mul_of_nonneg_right hiM (norm_nonneg _)
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hk_norm hM
      _ = ε / 2 := by field_simp
  have hterm2 : ‖(∫ x, F i x * k x ∂μ) - (∫ x, G x * k x ∂μ)‖ < ε / 2 := by
    simpa only [_root_.dist_eq_norm] using hik
  rw [_root_.dist_eq_norm, hsplit]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hterm1 hterm2).trans_eq (add_halves ε))

end WeakStarConvergence

section SequentialBanachAlaoglu

/-- **Sequential Banach–Alaoglu theorem in $L^\infty(\mu)$**: on a `σ`-finite measure space with
separable `L¹(μ)`, every norm-bounded sequence in `L^∞(μ)` admits a weak-$*$ convergent
subsequence whose limit satisfies the same norm bound. -/
theorem exists_subseq_weakStarTendsto [SigmaFinite μ]
    [TopologicalSpace.SeparableSpace (Lp 𝕜 1 μ)]
    {F : ℕ → Lp 𝕜 ∞ μ} {C : ℝ} (hF : ∀ n, ‖F n‖ ≤ C) :
    ∃ G : Lp 𝕜 ∞ μ, ‖G‖ ≤ C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ WeakStarTendsto (F ∘ φ) atTop G := by
  let x : ℕ → WeakDual 𝕜 (Lp 𝕜 1 μ) :=
    fun n ↦ StrongDual.toWeakDual (dualOneEquivSigmaFinite 𝕜 μ (F n))
  have hx : ∀ n, x n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual 𝕜 (Lp 𝕜 1 μ)) C := fun n ↦ by
    change WeakDual.toStrongDual (x n) ∈ Metric.closedBall 0 C
    rw [StrongDual.toStrongDual_toWeakDual, _root_.mem_closedBall_zero_iff,
      (dualOneEquivSigmaFinite 𝕜 μ).norm_map]
    exact hF n
  obtain ⟨y, hy, φ, hφ, hlim⟩ :=
    WeakDual.isSeqCompact_closedBall (𝕜 := 𝕜) (E := Lp 𝕜 1 μ) 0 C hx
  refine ⟨(dualOneEquivSigmaFinite 𝕜 μ).symm (WeakDual.toStrongDual y), ?_, φ, hφ, ?_⟩
  · rw [(dualOneEquivSigmaFinite 𝕜 μ).symm.norm_map]
    exact _root_.mem_closedBall_zero_iff.mp hy
  · refine weakStarTendsto_iff_weakDual.mpr ?_
    simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply,
      WeakDual.toWeakDual_toStrongDual] using hlim

/-- Sequential Banach–Alaoglu theorem in $L^\infty(\mu)$ for `σ`-finite separable measures. -/
theorem exists_subseq_weakStarTendsto_of_isSeparable [SigmaFinite μ] [IsSeparable μ]
    {F : ℕ → Lp 𝕜 ∞ μ} {C : ℝ} (hF : ∀ n, ‖F n‖ ≤ C) :
    ∃ G : Lp 𝕜 ∞ μ, ‖G‖ ≤ C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ WeakStarTendsto (F ∘ φ) atTop G := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have : TopologicalSpace.SeparableSpace (Lp 𝕜 1 μ) :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  exact exists_subseq_weakStarTendsto hF

/-- A sequence in $L^\infty(\mu)$ converges weak-$*$ to `G` if every strictly monotone subsequence
admits a further strictly monotone subsequence converging weak-$*$ to `G`. -/
theorem weakStarTendsto_of_forall_subseq_exists {F : ℕ → Lp 𝕜 ∞ μ} {G : Lp 𝕜 ∞ μ}
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ WeakStarTendsto (F ∘ φ ∘ ψ) atTop G) :
    WeakStarTendsto F atTop G := by
  intro h
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨θ, _, hnsθ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, -, hlim⟩ := hsub (ns ∘ θ) hnsθ
  exact ⟨θ ∘ ψ, hlim h⟩

/-- On a `σ`-finite measure space with separable `L¹(μ)`, a norm-bounded sequence in `L^∞(μ)`
converges weak-$*$ to `G` whenever every weak-$*$ convergent subsequence has limit `G`. -/
theorem weakStarTendsto_of_bdd_of_subseq_eq [SigmaFinite μ]
    [TopologicalSpace.SeparableSpace (Lp 𝕜 1 μ)]
    {F : ℕ → Lp 𝕜 ∞ μ} {C : ℝ} (hF : ∀ n, ‖F n‖ ≤ C) {G : Lp 𝕜 ∞ μ}
    (huniq : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ H : Lp 𝕜 ∞ μ, WeakStarTendsto (F ∘ φ) atTop H → H = G) :
    WeakStarTendsto F atTop G := by
  refine weakStarTendsto_of_forall_subseq_exists fun φ hφ ↦ ?_
  obtain ⟨H, -, ψ, hψ, hlim⟩ := exists_subseq_weakStarTendsto fun k ↦ hF (φ k)
  obtain rfl : H = G := huniq (φ ∘ ψ) (hφ.comp hψ) H hlim
  exact ⟨ψ, hψ, hlim⟩

end SequentialBanachAlaoglu

section Witnesses

private lemma norm_indicatorConstLp_Icc_real (a : ℝ) :
    ‖indicatorConstLp ∞ (measurableSet_Icc (a := a) (b := a + 1))
      (measure_Icc_lt_top (μ := volume)).ne (1 : ℝ)‖ = 1 := by
  have hμs : (volume : Measure ℝ) (Icc a (a + 1)) ≠ 0 := by
    rw [Real.volume_Icc]
    simp
  simpa using norm_indicatorConstLp_top hμs (c := (1 : ℝ))

private lemma weakStarTendsto_indicatorConstLp_shift :
    let μ : Measure ℝ := volume
    let u : ℕ → Lp ℝ ∞ μ := fun n ↦
      indicatorConstLp ∞ (measurableSet_Icc (a := (n : ℝ)) (b := (n : ℝ) + 1))
        (measure_Icc_lt_top (μ := μ)).ne (1 : ℝ)
    WeakStarTendsto u atTop 0 := by
  intro μ u h
  have h0 : ∫ x, (0 : Lp ℝ ∞ μ) x * h x ∂μ = 0 := by
    rw [← lpPairing_mul_eq, map_zero, zero_apply]
  rw [h0]
  have hint_h : Integrable (fun x ↦ ‖h x‖) μ :=
    (memLp_one_iff_integrable.mp (Lp.memLp h)).norm
  have hdom : Tendsto (fun n : ℕ ↦ ∫ x, (Ici (n : ℝ)).indicator (fun y ↦ ‖h y‖) x ∂μ)
      atTop (𝓝 0) := by
    rw [← integral_zero (α := ℝ) (G := ℝ) (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x‖)
      (fun n ↦ hint_h.aestronglyMeasurable.indicator measurableSet_Ici)
      hint_h
      (fun n ↦ Eventually.of_forall fun x ↦
        (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (norm_nonneg _)))
      (Eventually.of_forall fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnot : x ∉ Ici (n : ℝ) := by
      simp only [mem_Ici, not_le]
      exact hN.trans_le (Nat.cast_le.mpr hn)
    rw [indicator_of_notMem hnot]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  have hint : ∫ x, u n x * h x ∂μ = ∫ x in Icc (n : ℝ) ((n : ℝ) + 1), h x ∂μ := by
    rw [← integral_indicator (μ := μ) measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := ∞)
      (hs := measurableSet_Icc (a := (n : ℝ)) (b := (n : ℝ) + 1))
      (hμs := (measure_Icc_lt_top (μ := μ)).ne) (c := (1 : ℝ))] with x hx
    rw [hx]
    by_cases hxI : x ∈ Icc (n : ℝ) ((n : ℝ) + 1) <;> simp [hxI]
  rw [hint]
  calc ‖∫ x in Icc (n : ℝ) ((n : ℝ) + 1), h x ∂μ‖
      ≤ ∫ x in Icc (n : ℝ) ((n : ℝ) + 1), ‖h x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ici (n : ℝ), ‖h x‖ ∂μ :=
        setIntegral_mono_set hint_h.integrableOn (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ hx ↦ hx.1)
    _ = ∫ x, (Ici (n : ℝ)).indicator (fun y ↦ ‖h y‖) x ∂μ :=
        (integral_indicator (μ := μ) measurableSet_Ici).symm

/-- Sharpness witness on `(ℝ, volume)`: the sliding indicators `u n = 1_{[n, n+1]}` satisfy
`‖u n‖ = 1` for all `n`, converge weak-$*$ to `0` in `L^∞(volume)`, and fail to converge to `0`
in `L^∞`-norm. -/
theorem weakStarTendsto_indicatorConstLp_shift_volume :
    let μ : Measure ℝ := volume
    let u : ℕ → Lp ℝ ∞ μ := fun n ↦
      indicatorConstLp ∞ (measurableSet_Icc (a := (n : ℝ)) (b := (n : ℝ) + 1))
        (measure_Icc_lt_top (μ := μ)).ne (1 : ℝ)
    (∀ n, ‖u n‖ = 1) ∧ WeakStarTendsto u atTop 0 ∧ ¬ Tendsto u atTop (𝓝 0) := by
  intro μ u
  have hnorm : ∀ n, ‖u n‖ = 1 := fun n ↦ norm_indicatorConstLp_Icc_real (n : ℝ)
  refine ⟨hnorm, weakStarTendsto_indicatorConstLp_shift, fun hlim ↦ ?_⟩
  have h1 : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖(0 : Lp ℝ ∞ μ)‖) := hlim.norm
  simp_rw [hnorm, norm_zero] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- Non-zero weak-$*$ limit and sequential compactness witness on `(ℝ, volume)`: the sequence
`v n = 1_{[0, 1]} + 1_{[n, n+1]}` satisfies `‖v n‖ ≤ 2`, converges weak-$*$ to `1_{[0, 1]} ≠ 0`
without norm convergence, and every Banach–Alaoglu subsequence limit equals `1_{[0, 1]}`. -/
theorem weakStarTendsto_nonzero_volume_witness :
    let μ : Measure ℝ := volume
    let g : Lp ℝ ∞ μ :=
      indicatorConstLp ∞ (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
        (measure_Icc_lt_top (μ := μ)).ne (1 : ℝ)
    let u : ℕ → Lp ℝ ∞ μ := fun n ↦
      indicatorConstLp ∞ (measurableSet_Icc (a := (n : ℝ)) (b := (n : ℝ) + 1))
        (measure_Icc_lt_top (μ := μ)).ne (1 : ℝ)
    let v : ℕ → Lp ℝ ∞ μ := fun n ↦ g + u n
    g ≠ 0 ∧ ‖g‖ = 1 ∧ (∀ n, ‖v n‖ ≤ 2) ∧ WeakStarTendsto v atTop g ∧
      ¬ Tendsto v atTop (𝓝 g) ∧
      ∃ G : Lp ℝ ∞ μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ WeakStarTendsto (v ∘ φ) atTop G ∧ G = g := by
  intro μ g u v
  have hnorm_g : ‖g‖ = 1 := by
    simpa only [zero_add] using norm_indicatorConstLp_Icc_real (0 : ℝ)
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hnorm_g
  have hnorm_u : ∀ n, ‖u n‖ = 1 := fun n ↦ norm_indicatorConstLp_Icc_real (n : ℝ)
  have hv_bdd : ∀ n, ‖v n‖ ≤ 2 := fun n ↦
    (norm_add_le g (u n)).trans (by rw [hnorm_g, hnorm_u n]; norm_num)
  have hv_weak : WeakStarTendsto v atTop g := by
    simpa only [v, add_zero] using
      (WeakStarTendsto.const atTop g).add weakStarTendsto_indicatorConstLp_shift
  have hv_not_norm : ¬ Tendsto v atTop (𝓝 g) := fun hlim ↦ by
    have hsub : Tendsto (fun n ↦ v n - g) atTop (𝓝 (g - g)) := hlim.sub tendsto_const_nhds
    have hnorm1 : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖(0 : Lp ℝ ∞ μ)‖) := by
      simpa only [v, add_sub_cancel_left, sub_self] using hsub.norm
    simp_rw [hnorm_u, norm_zero] at hnorm1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm1)
  obtain ⟨G, -, φ, hφ, hsub_weak⟩ := exists_subseq_weakStarTendsto_of_isSeparable hv_bdd
  have hG : G = g := hsub_weak.unique (hv_weak.comp hφ.tendsto_atTop)
  exact ⟨hg0, hnorm_g, hv_bdd, hv_weak, hv_not_norm, G, φ, hφ, hsub_weak, hG⟩

end Witnesses

end MeasureTheory.Lp

end
