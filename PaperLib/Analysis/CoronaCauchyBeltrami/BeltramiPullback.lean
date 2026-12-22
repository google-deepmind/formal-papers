module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Pullback
public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal

import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiProof
import Mathlib.Analysis.Complex.Liouville

/-!
# Compact Beltrami Solutions and the Ahlfors–Bers–Bojarski Theorem

This module re-exports `PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal`
and `PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Pullback`, and develops compactly
supported `k`-Beltrami coefficients (`Complex.IsCompactBeltramiCoeff`), hydrodynamically normalized
solutions conformal at infinity (`Complex.IsCompactBeltramiSolution`), base cases in Lean with
standard axioms and
hypothesis-sharpness counterexamples, and the Ahlfors–Bers–Bojarski compact-support measurable
Riemann mapping theorem and its corollaries.

## Main declarations

- `Complex.IsCompactBeltramiCoeff`, `Complex.IsCompactBeltramiSolution`,
  `Complex.IsCompactBeltramiSolution.eq_refl_of_zero`,
  `Complex.existsUnique_isCompactBeltramiSolution_zero`,
  `Complex.existsUnique_isCompactBeltramiSolution_of_eq_zero`,
  `Complex.not_exists_pos_jacobian_beltrami_indicator_closedBall_one`,
  `Complex.exists_ne_quasiconformal_zero_beltrami`,
  `Complex.not_tendsto_sub_cocompact_affineBeltramiHomeomorph`,
  `Complex.ae_planarWirtingerDerivBar_comp_eq_mul_of_isCompactBeltramiSolution`: compactly
  supported `k`-Beltrami coefficients, hydrodynamically normalized global solutions conformal at
  `∞`, (under standard Lean axioms) `μ = 0` existence-uniqueness via Liouville's theorem, (Lean with
  standard axioms) hypothesis-sharpness
  counterexamples (`k = 1`, normalization at `∞`, and compact support), and holomorphic pullback of
  the Beltrami equation.
- `Complex.ahlforsBers_compactBeltrami`, `Complex.exists_isCompactBeltramiSolution`,
  `Complex.IsCompactBeltramiSolution.unique`,
  `Complex.existsUnique_isCompactBeltramiSolution_indicator_closedBall`,
  `Complex.exists_isCompactBeltramiSolution_ae_pullback`: Ahlfors–Bers–Bojarski compact-support
  measurable Riemann mapping theorem and its consequences.
-/

public section

namespace Complex

open Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

section CompactBeltrami

/-- A function `μ : ℂ → ℂ` is a *compactly supported `k`-Beltrami coefficient* (`0 ≤ k < 1`) if
`μ` is Lebesgue a.e. strongly measurable on `ℂ`, has compact topological support `tsupport μ`, and
satisfies `‖μ z‖ ≤ k` almost everywhere on `ℂ`. -/
@[expose] def IsCompactBeltramiCoeff (k : ℝ) (μ : ℂ → ℂ) : Prop :=
  IsBeltramiCoeff k ∧ AEStronglyMeasurable μ volume ∧ HasCompactSupport μ ∧
    ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k

/-- Definitional characterization of `Complex.IsCompactBeltramiCoeff`. -/
@[simp, grind =]
lemma isCompactBeltramiCoeff_iff {k : ℝ} {μ : ℂ → ℂ} :
    IsCompactBeltramiCoeff k μ ↔
      IsBeltramiCoeff k ∧ AEStronglyMeasurable μ volume ∧ HasCompactSupport μ ∧
        ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k := Iff.rfl

/-- Ellipticity-bound projection `IsBeltramiCoeff k` for `Complex.IsCompactBeltramiCoeff`. -/
lemma IsCompactBeltramiCoeff.isBeltramiCoeff {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) : IsBeltramiCoeff k := hμ.1

/-- Lebesgue a.e. strong measurability projection for `Complex.IsCompactBeltramiCoeff`. -/
lemma IsCompactBeltramiCoeff.aestronglyMeasurable {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) : AEStronglyMeasurable μ volume := hμ.2.1

/-- Compact topological support projection for `Complex.IsCompactBeltramiCoeff`. -/
lemma IsCompactBeltramiCoeff.hasCompactSupport {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) : HasCompactSupport μ := hμ.2.2.1

/-- Almost-everywhere modulus bound `‖μ z‖ ≤ k` projection for `Complex.IsCompactBeltramiCoeff`. -/
lemma IsCompactBeltramiCoeff.ae_norm_le {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k := hμ.2.2.2

/-- Every compactly supported `k`-Beltrami coefficient belongs to `L^∞(ℂ)`. -/
theorem IsCompactBeltramiCoeff.memLp_top {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) : MemLp μ ⊤ volume :=
  memLp_top_of_bound hμ.aestronglyMeasurable k hμ.ae_norm_le

/-- Positive witness: `μ = 0` is a compactly supported `0`-Beltrami coefficient. -/
theorem isCompactBeltramiCoeff_zero : IsCompactBeltramiCoeff 0 0 :=
  ⟨isBeltramiCoeff_zero, aestronglyMeasurable_zero, HasCompactSupport.zero,
    Eventually.of_forall fun _ ↦ by simp⟩

/-- Genuine nonzero witness: `(k : ℂ) • 1_{\overline B(z₀, R)}` is a compactly supported
`k`-Beltrami coefficient for every `0 ≤ k < 1`, `z₀ ∈ ℂ`, and `R ∈ ℝ`. -/
theorem isCompactBeltramiCoeff_indicator_closedBall {k : ℝ} (hk : IsBeltramiCoeff k)
    {z₀ : ℂ} {R : ℝ} :
    IsCompactBeltramiCoeff k ((Metric.closedBall z₀ R).indicator fun _ ↦ (k : ℂ)) := by
  refine ⟨hk, aestronglyMeasurable_const.indicator isClosed_closedBall.measurableSet, ?_,
    Eventually.of_forall fun z ↦ ?_⟩
  · refine IsCompact.of_isClosed_subset (isCompact_closedBall z₀ R) (isClosed_tsupport _) ?_
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    by_contra hnot
    exact hz (Set.indicator_of_notMem hnot _)
  · by_cases hz : z ∈ Metric.closedBall z₀ R <;>
      simp [hz, norm_real, Real.norm_of_nonneg hk.nonneg, hk.nonneg]

/-- Negative witness: a nonzero constant function on `ℂ` fails `IsCompactBeltramiCoeff` because
its topological support is `ℂ`, which is noncompact. -/
theorem not_isCompactBeltramiCoeff_const_of_ne_zero {k : ℝ} {c : ℂ} (hc : c ≠ 0) :
    ¬ IsCompactBeltramiCoeff k (fun _ : ℂ ↦ c) := by
  rintro ⟨_, _, hcomp, _⟩
  have hsupp : tsupport (fun _ : ℂ ↦ c) = Set.univ := by
    rw [tsupport, Function.support_const hc, closure_univ]
  rw [HasCompactSupport, hsupp] at hcomp
  exact not_compactSpace_iff.mpr (by infer_instance) ⟨hcomp⟩

/-- Negative threshold witness: no function satisfies `IsCompactBeltramiCoeff 1 μ`. -/
theorem not_isCompactBeltramiCoeff_one (μ : ℂ → ℂ) :
    ¬ IsCompactBeltramiCoeff 1 μ := fun h ↦ not_isBeltramiCoeff_one h.1

/-- A global planar homeomorphism `ρ : ℂ ≃ₜ ℂ` is a *compactly supported `k`-Beltrami solution
conformal at `∞`* for `μ : ℂ → ℂ` if `μ` is a compactly supported `k`-Beltrami coefficient, `ρ` is
an analytic `maximalDilatation k`-quasiconformal self-homeomorphism of `ℂ`,
`∂_{\bar z} ρ(z) = μ(z) * ∂_z ρ(z)` almost everywhere on `ℂ`, `ρ` is complex differentiable on
`(tsupport μ)ᶜ`, and `lim_{z → ∞} (ρ(z) - z) = 0` along `cocompact ℂ`. -/
@[expose] def IsCompactBeltramiSolution (k : ℝ) (μ : ℂ → ℂ) (ρ : ℂ ≃ₜ ℂ) : Prop :=
  IsCompactBeltramiCoeff k μ ∧
    IsQuasiconformalHomeomorphOn (maximalDilatation k) ρ Set.univ Set.univ ∧
    (∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar ρ z = μ z * planarWirtingerDeriv ρ z) ∧
    DifferentiableOn ℂ ρ (tsupport μ)ᶜ ∧
    Tendsto (fun z : ℂ ↦ ρ z - z) (cocompact ℂ) (𝓝 0)

/-- Definitional characterization of `Complex.IsCompactBeltramiSolution`. -/
@[simp, grind =]
lemma isCompactBeltramiSolution_iff {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ} :
    IsCompactBeltramiSolution k μ ρ ↔
      IsCompactBeltramiCoeff k μ ∧
        IsQuasiconformalHomeomorphOn (maximalDilatation k) ρ Set.univ Set.univ ∧
        (∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar ρ z = μ z * planarWirtingerDeriv ρ z) ∧
        DifferentiableOn ℂ ρ (tsupport μ)ᶜ ∧
        Tendsto (fun z : ℂ ↦ ρ z - z) (cocompact ℂ) (𝓝 0) := Iff.rfl

/-- Compactly supported `k`-Beltrami coefficient projection for
`Complex.IsCompactBeltramiSolution`. -/
lemma IsCompactBeltramiSolution.isCompactBeltramiCoeff {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) : IsCompactBeltramiCoeff k μ := hρ.1

/-- Global `maximalDilatation k`-quasiconformal homeomorphism projection for
`Complex.IsCompactBeltramiSolution`. -/
lemma IsCompactBeltramiSolution.isQuasiconformalHomeomorphOn {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    IsQuasiconformalHomeomorphOn (maximalDilatation k) ρ Set.univ Set.univ := hρ.2.1

/-- Global quasiconformal homeomorphism witness derived from
`Complex.IsCompactBeltramiSolution`. -/
lemma IsCompactBeltramiSolution.isQuasiconformalHomeomorph {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) : IsQuasiconformalHomeomorph ρ :=
  isQuasiconformalHomeomorph_iff.mpr ⟨maximalDilatation k, hρ.isQuasiconformalHomeomorphOn⟩

/-- Almost-everywhere Beltrami equation projection for `Complex.IsCompactBeltramiSolution`. -/
lemma IsCompactBeltramiSolution.ae_planarWirtingerDerivBar_eq {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    ∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar ρ z = μ z * planarWirtingerDeriv ρ z :=
  hρ.2.2.1

/-- Complex differentiability off `tsupport μ` projection for
`Complex.IsCompactBeltramiSolution`. -/
lemma IsCompactBeltramiSolution.differentiableOn_compl_tsupport {k : ℝ} {μ : ℂ → ℂ}
    {ρ : ℂ ≃ₜ ℂ} (hρ : IsCompactBeltramiSolution k μ ρ) :
    DifferentiableOn ℂ ρ (tsupport μ)ᶜ := hρ.2.2.2.1

/-- Hydrodynamic normalization `lim_{z → ∞} (ρ(z) - z) = 0` projection for
`Complex.IsCompactBeltramiSolution`. -/
lemma IsCompactBeltramiSolution.tendsto_sub_cocompact {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    Tendsto (fun z : ℂ ↦ ρ z - z) (cocompact ℂ) (𝓝 0) := hρ.2.2.2.2

/-- Positive witness: `Homeomorph.refl ℂ` is a compactly supported `0`-Beltrami solution conformal
at `∞` for `μ = 0`. -/
theorem isCompactBeltramiSolution_refl :
    IsCompactBeltramiSolution 0 0 (Homeomorph.refl ℂ) := by
  have hid : ((Homeomorph.refl ℂ : ℂ ≃ₜ ℂ) : ℂ → ℂ) = fun z : ℂ ↦ z := rfl
  refine ⟨isCompactBeltramiCoeff_zero, ?_, ?_, differentiable_id.differentiableOn,
    by simp [sub_self]⟩
  · rw [hid, maximalDilatation_zero]
    exact isQuasiconformalHomeomorphOn_id le_rfl Set.univ
  · exact Eventually.of_forall fun z ↦ by
      rw [hid, planarWirtingerDerivBar_id, Pi.zero_apply, zero_mul]

/-- Negative witness: the unit translation `Homeomorph.addRight (1 : ℂ)` (`z ↦ z + 1`) fails the
hydrodynamic normalization `lim_{z → ∞} (ρ(z) - z) = 0`. -/
theorem not_isCompactBeltramiSolution_shiftByOne (k : ℝ) (μ : ℂ → ℂ) :
    ¬ IsCompactBeltramiSolution k μ (Homeomorph.addRight (1 : ℂ)) := by
  rintro ⟨_, _, _, _, hlim⟩
  have h1 : Tendsto (fun _ : ℂ ↦ (1 : ℂ)) (cocompact ℂ) (𝓝 0) := by
    refine hlim.congr fun z ↦ ?_
    simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- Pullback Beltrami equation for holomorphic functions along a compact Beltrami solution: if `ρ`
satisfies `IsCompactBeltramiSolution k μ ρ`, `Ω ⊆ ℂ` is open, and `F : ℂ → ℂ` is complex
differentiable on `Ω`, then `g = F ∘ ρ` satisfies `∂_{\bar z} g(z) = μ(z) * ∂_z g(z)` for almost
every `z ∈ ρ⁻¹(Ω)`. -/
theorem ae_planarWirtingerDerivBar_comp_eq_mul_of_isCompactBeltramiSolution {k : ℝ} {μ : ℂ → ℂ}
    {ρ : ℂ ≃ₜ ℂ} (hρ : IsCompactBeltramiSolution k μ ρ) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω) :
    ∀ᵐ z : ℂ ∂volume.restrict (ρ ⁻¹' Ω),
      planarWirtingerDerivBar (F ∘ ρ) z = μ z * planarWirtingerDeriv (F ∘ ρ) z := by
  have hdiff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (ρ : ℂ → ℂ) z := by
    simpa only [Measure.restrict_univ] using hρ.isQuasiconformalHomeomorphOn.ae_differentiableAt
  have hpre_meas : MeasurableSet (ρ ⁻¹' Ω) := (hΩ.preimage ρ.continuous).measurableSet
  rw [ae_restrict_iff' hpre_meas]
  filter_upwards [hdiff, hρ.ae_planarWirtingerDerivBar_eq] with z hdz hbel hzΩ
  have hFz : DifferentiableAt ℂ F (ρ z) := hF.differentiableAt (hΩ.mem_nhds hzΩ)
  rw [planarWirtingerDerivBar_comp_of_differentiableAt_left hFz hdz,
    planarWirtingerDeriv_comp_of_differentiableAt_left hFz hdz, hbel]
  ring

/-- Under standard Lean axioms, uniqueness for the zero Beltrami coefficient: any compactly
supported `k`-Beltrami
solution `ρ : ℂ ≃ₜ ℂ` conformal at `∞` for `μ = 0` must equal `Homeomorph.refl ℂ`, by Liouville's
theorem applied to the entire vanishing-at-infinity difference `z ↦ ρ z - z`. -/
theorem IsCompactBeltramiSolution.eq_refl_of_zero {k : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k 0 ρ) : ρ = Homeomorph.refl ℂ := by
  have hρ_diff : Differentiable ℂ (ρ : ℂ → ℂ) :=
    differentiableOn_univ.mp (by simpa using hρ.differentiableOn_compl_tsupport)
  let g : ℂ → ℂ := fun z ↦ ρ z - z
  have hg_diff : Differentiable ℂ g := hρ_diff.sub differentiable_id
  have hg_lim : Tendsto g (cocompact ℂ) (𝓝 0) := hρ.tendsto_sub_cocompact
  have hg_bdd : Bornology.IsBounded (Set.range g) := by
    obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp (hg_lim (closedBall_mem_nhds 0 one_pos))
    refine ((hK_comp.image hg_diff.continuous).isBounded.union
      (isBounded_closedBall (x := (0 : ℂ)) (r := 1))).subset ?_
    rintro _ ⟨z, rfl⟩
    exact (em (z ∈ K)).imp (fun hz ↦ ⟨z, hz, rfl⟩) fun hz ↦ hK_sub hz
  have hg_const : ∀ z : ℂ, g z = g 0 := fun z ↦ hg_diff.apply_eq_apply_of_bounded hg_bdd z 0
  have hg0 : g 0 = 0 := tendsto_nhds_unique tendsto_const_nhds (hg_lim.congr hg_const)
  ext z
  exact sub_eq_zero.mp ((hg_const z).trans hg0)

/-- Base case (under standard Lean axioms) (`k = 0`, `μ = 0`) of the compact-support
Ahlfors–Bers–Bojarski theorem:
there exists a unique `0`-Beltrami solution conformal at `∞` for `μ = 0`, namely
`Homeomorph.refl ℂ`. -/
theorem existsUnique_isCompactBeltramiSolution_zero :
    ∃! ρ : ℂ ≃ₜ ℂ, IsCompactBeltramiSolution 0 0 ρ :=
  ⟨Homeomorph.refl ℂ, isCompactBeltramiSolution_refl, fun _ hρ ↦ hρ.eq_refl_of_zero⟩

/-- Base case (under standard Lean axioms) (`μ = 0` for any admissible `0 ≤ k < 1`) of the
compact-support
Ahlfors–Bers–Bojarski theorem: there exists a unique `k`-Beltrami solution conformal at `∞` for
`μ = 0`, namely `Homeomorph.refl ℂ`. -/
theorem existsUnique_isCompactBeltramiSolution_of_eq_zero {k : ℝ} (hk : IsBeltramiCoeff k) :
    ∃! ρ : ℂ ≃ₜ ℂ, IsCompactBeltramiSolution k 0 ρ :=
  ⟨Homeomorph.refl ℂ,
    ⟨⟨hk, aestronglyMeasurable_zero, HasCompactSupport.zero,
        Eventually.of_forall fun _ ↦ by simpa using hk.nonneg⟩,
      isQuasiconformalHomeomorphOn_id (one_le_maximalDilatation hk) Set.univ,
      Eventually.of_forall fun _ ↦ by simp, differentiable_id.differentiableOn,
      by simp [sub_self]⟩,
    fun _ hρ ↦ hρ.eq_refl_of_zero⟩

/-- Sharpness (under standard Lean axioms) of the strict ellipticity bound `k < 1`: the unit-disk
indicator
`μ = 1_{\overline B(0, 1)}` is Lebesgue a.e. strongly measurable, compactly supported, and
satisfies `‖μ z‖ ≤ 1` everywhere, yet no map `ρ : ℂ → ℂ` can simultaneously satisfy
`0 < complexJacobian ρ z` a.e. and `∂_{\bar z} ρ(z) = μ(z) * ∂_z ρ(z)` a.e. -/
theorem not_exists_pos_jacobian_beltrami_indicator_closedBall_one :
    let μ : ℂ → ℂ := (Metric.closedBall (0 : ℂ) 1).indicator (fun _ ↦ (1 : ℂ))
    (AEStronglyMeasurable μ volume ∧ HasCompactSupport μ ∧ ∀ z : ℂ, ‖μ z‖ ≤ 1) ∧
      ¬ ∃ ρ : ℂ → ℂ,
        (∀ᵐ z : ℂ ∂volume, 0 < complexJacobian ρ z) ∧
          (∀ᵐ z : ℂ ∂volume,
            planarWirtingerDerivBar ρ z = μ z * planarWirtingerDeriv ρ z) := by
  intro μ
  refine ⟨⟨aestronglyMeasurable_const.indicator isClosed_closedBall.measurableSet,
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1) (isClosed_tsupport _)
      (closure_minimal (fun z hz ↦ by_contra fun h ↦ hz (Set.indicator_of_notMem h _))
        isClosed_closedBall),
    fun z ↦ by by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1 <;> simp [μ, hz]⟩, ?_⟩
  rintro ⟨ρ, hJ, hbel⟩
  have hae : ∀ᵐ z : ℂ ∂volume, z ∉ Metric.closedBall (0 : ℂ) 1 := by
    filter_upwards [hJ, hbel] with z hzJ hzbel hzball
    rw [show μ z = 1 from Set.indicator_of_mem hzball _, one_mul] at hzbel
    rw [complexJacobian_apply, hzbel, sub_self] at hzJ
    exact lt_irrefl 0 hzJ
  have hnull : volume (Metric.closedBall (0 : ℂ) 1) = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae
  exact (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : ℂ) one_pos)
    (measure_mono Metric.ball_subset_closedBall)).ne' hnull

/-- Sharpness (under standard Lean axioms) of the hydrodynamic normalization `lim_{z → ∞} (ρ(z) - z)
= 0`: dropping
normalization at `∞` breaks uniqueness even for `μ = 0`, as witnessed by `Homeomorph.refl ℂ` and
`Homeomorph.addRight (1 : ℂ)`. -/
theorem exists_ne_quasiconformal_zero_beltrami :
    ∃ ρ₁ ρ₂ : ℂ ≃ₜ ℂ, ρ₁ ≠ ρ₂ ∧
      (IsQuasiconformalHomeomorphOn 1 ρ₁ Set.univ Set.univ ∧
        (∀ᵐ z : ℂ ∂volume,
          planarWirtingerDerivBar ρ₁ z = (0 : ℂ) * planarWirtingerDeriv ρ₁ z) ∧
        DifferentiableOn ℂ ρ₁ (tsupport (0 : ℂ → ℂ))ᶜ) ∧
      (IsQuasiconformalHomeomorphOn 1 ρ₂ Set.univ Set.univ ∧
        (∀ᵐ z : ℂ ∂volume,
          planarWirtingerDerivBar ρ₂ z = (0 : ℂ) * planarWirtingerDeriv ρ₂ z) ∧
        DifferentiableOn ℂ ρ₂ (tsupport (0 : ℂ → ℂ))ᶜ) := by
  let ρ₂ : ℂ ≃ₜ ℂ := Homeomorph.addRight (1 : ℂ)
  have hne : Homeomorph.refl ℂ ≠ ρ₂ := fun h ↦ by
    have h0 := congrArg (fun e : ℂ ≃ₜ ℂ ↦ e 0) h; simp [ρ₂] at h0
  have hρ₂_hd : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ w + 1) 1 z := fun z ↦ by
    simpa using (hasDerivAt_id z).add_const (1 : ℂ)
  have hρ₂_qc : IsQuasiconformalHomeomorphOn 1 ρ₂ Set.univ Set.univ := by
    change IsQuasiconformalHomeomorphOn 1 (fun z : ℂ ↦ z + 1) Set.univ Set.univ
    let e : (Set.univ : Set ℂ) ≃ₜ (Set.univ : Set ℂ) :=
      (Homeomorph.Set.univ ℂ).trans (ρ₂.trans (Homeomorph.Set.univ ℂ).symm)
    rw [isQuasiconformalHomeomorphOn_iff]
    refine ⟨le_rfl, ⟨e, fun z ↦ by simp [e, ρ₂]⟩,
      isACLOn_of_contDiffOn (contDiffOn_id.add contDiffOn_const), ?_,
      Eventually.of_forall fun _ ↦ differentiableAt_id.add (differentiableAt_const 1),
      Eventually.of_forall fun z ↦ by
        rw [complexJacobian_apply, planarWirtingerDeriv_of_hasDerivAt (hρ₂_hd z),
          planarWirtingerDerivBar_of_hasDerivAt (hρ₂_hd z)]; norm_num,
      Eventually.of_forall fun z ↦ by
        rw [planarWirtingerDerivBar_of_hasDerivAt (hρ₂_hd z), beltramiEccentricity_one,
          norm_zero, zero_mul]⟩
    have hconst : (fun z : ℂ ↦ ‖fderiv ℝ (fun w : ℂ ↦ w + 1) z‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext z; rw [fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.norm_id, one_pow]
    exact hconst ▸ locallyIntegrableOn_const 1
  refine ⟨Homeomorph.refl ℂ, ρ₂, hne,
    ⟨by simpa [maximalDilatation_zero] using
        isCompactBeltramiSolution_refl.isQuasiconformalHomeomorphOn,
      by simp, isCompactBeltramiSolution_refl.differentiableOn_compl_tsupport⟩,
    ⟨hρ₂_qc, Eventually.of_forall fun z ↦ by
        change planarWirtingerDerivBar (fun w : ℂ ↦ w + 1) z = _
        rw [planarWirtingerDerivBar_of_hasDerivAt (hρ₂_hd z), zero_mul],
      (differentiable_id.add (differentiable_const 1)).differentiableOn⟩⟩

/-- Sharpness (under standard Lean axioms) of compact support: for any nonzero constant Beltrami
coefficient `c` with
`‖c‖ < 1`, the canonical global affine Beltrami homeomorphism `affineBeltramiHomeomorph c hc` fails
the hydrodynamic normalization `lim_{z → ∞} (f_c(z) - z) = 0`. -/
theorem not_tendsto_sub_cocompact_affineBeltramiHomeomorph {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1) :
    ¬ Tendsto (fun z : ℂ ↦ affineBeltramiHomeomorph c hc z - z) (cocompact ℂ) (𝓝 0) := by
  intro hlim
  have h1c : 1 + c ≠ 0 := fun h ↦ by simp [eq_neg_of_add_eq_zero_right h] at hc
  let α : ℂ := (-2 * c) / (1 + c)
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr (div_ne_zero (mul_ne_zero (by norm_num) hc0) h1c)
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp (hlim (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨R, hKR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
  let t : ℝ := max R 0 + 1 + ‖α‖⁻¹
  have ht_pos : 0 < t := by positivity
  let z : ℂ := (t : ℂ) * I
  have hz_norm : ‖z‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, norm_I, mul_one]
  have hz_not_mem : z ∉ K := fun hzK ↦ by
    have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hzK
    linarith [hz_norm, le_max_left R 0, inv_pos.mpr hα_pos]
  have hlt : ‖affineBeltramiHomeomorph c hc z - z‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hK_sub hz_not_mem
  have hdiff : affineBeltramiHomeomorph c hc z - z = α * z := by
    rw [affineBeltramiHomeomorph_apply, affineBeltramiMap_apply, show conj z = -z by simp [z]]
    dsimp only [α]; field_simp [h1c]; ring
  have hge : 1 ≤ ‖affineBeltramiHomeomorph c hc z - z‖ := by
    rw [hdiff, norm_mul, hz_norm]
    calc (1 : ℝ) = ‖α‖ * ‖α‖⁻¹ := (mul_inv_cancel₀ hα_pos.ne').symm
      _ ≤ ‖α‖ * t := mul_le_mul_of_nonneg_left (by linarith [le_max_right R 0]) hα_pos.le
  linarith

/-- **Ahlfors–Bers–Bojarski measurable Riemann mapping theorem** with compactly supported Beltrami
coefficient (Morrey 1938; Bojarski 1957; Ahlfors–Bers 1960): for every compactly supported
`k`-Beltrami coefficient `μ : ℂ → ℂ` (`0 ≤ k < 1`), there exists a unique global homeomorphism
`ρ : ℂ ≃ₜ ℂ` that is an analytic `maximalDilatation k`-quasiconformal solution of
`∂_{\bar z} ρ = μ * ∂_z ρ` a.e. on `ℂ`, holomorphic off `tsupport μ`, and normalized by
`lim_{z → ∞} (ρ(z) - z) = 0`. -/
theorem ahlforsBers_compactBeltrami {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) :
    ∃! ρ : ℂ ≃ₜ ℂ, IsCompactBeltramiSolution k μ ρ := by
  obtain ⟨ρ, hρ, huniq⟩ :=
    existsUnique_compactBeltramiSolution_data hμ.1 hμ.2.1 hμ.2.2.1 hμ.2.2.2
  exact ⟨ρ, ⟨hμ, hρ⟩, fun ρ' hρ' ↦ huniq ρ' hρ'.2⟩

/-- Existence of a hydrodynamically normalized compactly supported `k`-Beltrami solution for every
compactly supported `k`-Beltrami coefficient `μ`. -/
theorem exists_isCompactBeltramiSolution {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) :
    ∃ ρ : ℂ ≃ₜ ℂ, IsCompactBeltramiSolution k μ ρ :=
  (ahlforsBers_compactBeltrami hμ).exists

/-- Uniqueness of hydrodynamically normalized compactly supported `k`-Beltrami solutions. -/
theorem IsCompactBeltramiSolution.unique {k : ℝ} {μ : ℂ → ℂ} {ρ₁ ρ₂ : ℂ ≃ₜ ℂ}
    (h₁ : IsCompactBeltramiSolution k μ ρ₁) (h₂ : IsCompactBeltramiSolution k μ ρ₂) :
    ρ₁ = ρ₂ :=
  (ahlforsBers_compactBeltrami h₁.isCompactBeltramiCoeff).unique h₁ h₂

/-- Existence and uniqueness of the hydrodynamically normalized `k`-Beltrami solution for the
disk-indicator Beltrami coefficient `k * 1_{\overline B(z₀, R)}` (`0 ≤ k < 1`). -/
theorem existsUnique_isCompactBeltramiSolution_indicator_closedBall {k : ℝ}
    (hk : IsBeltramiCoeff k) (z₀ : ℂ) (R : ℝ) :
    ∃! ρ : ℂ ≃ₜ ℂ,
      IsCompactBeltramiSolution k ((Metric.closedBall z₀ R).indicator fun _ ↦ (k : ℂ)) ρ :=
  ahlforsBers_compactBeltrami (isCompactBeltramiCoeff_indicator_closedBall hk)

/-- Existence of a compactly supported `k`-Beltrami solution `ρ` together with the pullback
Beltrami equation `∂_{\bar z}(F ∘ ρ) = μ * ∂_z(F ∘ ρ)` a.e. on `ρ⁻¹(Ω)` for any holomorphic map
`F` on an open set `Ω ⊆ ℂ`. -/
theorem exists_isCompactBeltramiSolution_ae_pullback {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω) :
    ∃ ρ : ℂ ≃ₜ ℂ, IsCompactBeltramiSolution k μ ρ ∧
      ∀ᵐ z : ℂ ∂volume.restrict (ρ ⁻¹' Ω),
        planarWirtingerDerivBar (F ∘ ρ) z = μ z * planarWirtingerDeriv (F ∘ ρ) z := by
  obtain ⟨ρ, hρ⟩ := exists_isCompactBeltramiSolution hμ
  exact ⟨ρ, hρ, ae_planarWirtingerDerivBar_comp_eq_mul_of_isCompactBeltramiSolution hρ hΩ hF⟩

end CompactBeltrami

end Complex
