/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import PaperLib.MeasureTheory.Function.BochnerUniformIntegrability
import PaperLib.MeasureTheory.Function.BochnerWeakConvergence
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Dunford's Relative Weak Compactness Theorem in Bochner $L^1$

This module establishes Dunford's relative weak compactness criterion in Bochner $L^1(\mu; E)$
for reflexive real Banach targets $E$ on a finite measure space $(\Omega, \Sigma, \mu)$ under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a positive
Dirac example and an $\ell^1(\mathbb{N})$ sharpness counterexample:

1. **Dunford's theorem**: when $E$ is a reflexive real Banach space and $\mu$ is finite, a subset
   $K \subseteq L^1(\mu; E)$ has compact closure in `WeakSpace ℝ (Lp E 1 μ)` if and only if
   $K$ is norm-bounded and uniformly integrable.
2. **Dirac example and $\ell^1(\mathbb{N})$ sharpness**: every norm-bounded subset of
   $L^1(\delta_{()}; \mathbb{R})$ has compact weak closure, whereas the standard unit basis
   sequence in $L^1(\delta_{()}; \ell^1(\mathbb{N}))$ is norm-bounded and uniformly integrable yet
   fails to have compact weak closure.

## Main results

* `MeasureTheory.Lp.isCompact_closure_toWeakSpace_of_uniformIntegrable_of_isReflexive`:
  sufficiency direction of Dunford's relative weak compactness theorem in Bochner $L^1$.
* `MeasureTheory.Lp.isCompact_closure_toWeakSpace_iff_of_isReflexive`: full characterization of
  relative weak compactness in Bochner $L^1(\mu; E)$ for reflexive targets $E$.
* `MeasureTheory.Lp.isCompact_closure_toWeakSpace_dirac_witness`: positive Dirac example over
  $\mathbb{R}$.
* `MeasureTheory.Lp.not_isCompact_closure_toWeakSpace_l1`: sharpness counterexample over
  $\ell^1(\mathbb{N})$ showing reflexivity cannot be omitted.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys, No. 15, American
  Mathematical Society, Providence, RI, 1977, Theorem IV.2.1, `doi:10.1090/surv/015`.
* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).

## Tags

Bochner space, Dunford theorem, weak compactness, uniform integrability, reflexive Banach space
-/

public noncomputable section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Lp

section Helpers

private lemma tendsto_dual_of_tendsto_toWeakSpace {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {u : ℕ → Z} {z : Z}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ Z (u n)) atTop (𝓝 (toWeakSpace ℝ Z z)))
    (Λ : StrongDual ℝ Z) :
    Tendsto (fun n ↦ Λ (u n)) atTop (𝓝 (Λ z)) :=
  ((WeakDual.continuous_eval (NormedSpace.inclusionInDoubleDualWeak ℝ Z).continuous Λ).tendsto
    (toWeakSpace ℝ Z z)).comp hu

private lemma unifIntegrable_dirac {α E ι : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] (a : α)
    {f : ι → α → E} :
    UnifIntegrable f 1 (Measure.dirac a) := by
  rw [MeasureTheory.unifIntegrable_iff']
  refine fun _ _ ↦ ⟨1 / 2, by norm_num, fun _ S hS hμS ↦ ?_⟩
  have haS : a ∉ S := fun ha ↦ by
    rw [Measure.dirac_apply' _ hS, Set.indicator_of_mem ha] at hμS
    norm_num at hμS
  have hS_null : Measure.dirac a S = 0 := by
    rw [Measure.dirac_apply' _ hS, Set.indicator_of_notMem haS]
  rw [Measure.restrict_eq_zero.mpr hS_null, eLpNorm_measure_zero]
  exact zero_le

end Helpers

/-! ### 1. Dunford's Relative Weak Compactness Theorem -/

section DunfordCompactness

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Dunford's relative weak compactness theorem** (sufficiency direction): on a finite measure
space `(Ω, Σ, μ)` with reflexive real Banach target `E`, every norm-bounded and uniformly
integrable subset `K : Set (Lp E 1 μ)` has compact closure in `WeakSpace ℝ (Lp E 1 μ)`. -/
theorem isCompact_closure_toWeakSpace_of_uniformIntegrable_of_isReflexive
    [IsFiniteMeasure μ]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {K : Set (Lp E 1 μ)} (hK_bdd : Bornology.IsBounded K)
    (hK_ui : UniformIntegrable (fun f : K ↦ (f.val : Ω → E)) 1 μ) :
    IsCompact (closure (toWeakSpace ℝ (Lp E 1 μ) '' K)) := by
  rw [TauCeti.isCompact_closure_toWeakSpace_iff]
  intro u hu
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : Lp E 1 μ)
  have hu_norm : ∀ n, ‖u n‖ ≤ max R 0 := fun n ↦ by
    have h1 := hR (hu n)
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left R 0)
  have hu_ui : UniformIntegrable (fun n ↦ (u n : Ω → E)) 1 μ := by
    obtain ⟨h1, hM⟩ := hK_ui
    rw [MeasureTheory.unifIntegrable_iff'] at h1
    refine ⟨MeasureTheory.unifIntegrable_iff'.mpr fun ε hε ↦ ?_,
      (iSup_le fun n ↦ le_iSup (fun f : K ↦ eLpNorm (f.val : Ω → E) 1 μ) ⟨u n, hu n⟩).trans_lt hM⟩
    obtain ⟨δ, hδ, h⟩ := h1 ε hε
    exact ⟨δ, hδ, fun n s hs hμs ↦ h ⟨u n, hu n⟩ s hs hμs⟩
  exact exists_tendsto_toWeakSpace_subseq_of_uniformIntegrable hE hu_norm hu_ui

/-- **Dunford's relative weak compactness theorem**: on a finite measure space `(Ω, Σ, μ)` with
reflexive real Banach target `E`, a subset `K : Set (Lp E 1 μ)` has compact closure in
`WeakSpace ℝ (Lp E 1 μ)` if and only if `K` is norm-bounded and uniformly integrable. -/
theorem isCompact_closure_toWeakSpace_iff_of_isReflexive
    [IsFiniteMeasure μ]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (K : Set (Lp E 1 μ)) :
    IsCompact (closure (toWeakSpace ℝ (Lp E 1 μ) '' K)) ↔
      Bornology.IsBounded K ∧ UniformIntegrable (fun f : K ↦ (f.val : Ω → E)) 1 μ :=
  ⟨isBounded_and_uniformIntegrable_of_isCompact_closure_toWeakSpace,
    fun ⟨hK_bdd, hK_ui⟩ ↦
      isCompact_closure_toWeakSpace_of_uniformIntegrable_of_isReflexive hE hK_bdd hK_ui⟩

end DunfordCompactness

/-! ### 2. Dirac Example and $\ell^1(\mathbb{N})$ Sharpness Counterexample -/

section DiracSharpness

/-- Positive example illustrating Dunford's theorem: on a singleton space with the Dirac
probability measure, every norm-bounded set in `Lp ℝ 1 (Measure.dirac ())` has compact weak
closure. -/
theorem isCompact_closure_toWeakSpace_dirac_witness {K : Set (Lp ℝ 1 (Measure.dirac ()))}
    (hK_bdd : Bornology.IsBounded K) :
    IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 (Measure.dirac ())) '' K)) := by
  have hℝ_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) := fun Φ ↦
    ⟨Φ (ContinuousLinearMap.id ℝ ℝ), by
      ext ψ
      have hψ : ψ = ψ 1 • ContinuousLinearMap.id ℝ ℝ := by
        ext
        simp [mul_comm]
      calc NormedSpace.inclusionInDoubleDual ℝ ℝ (Φ (ContinuousLinearMap.id ℝ ℝ)) ψ
        _ = ψ (Φ (ContinuousLinearMap.id ℝ ℝ)) := rfl
        _ = (ψ 1 • ContinuousLinearMap.id ℝ ℝ) (Φ (ContinuousLinearMap.id ℝ ℝ)) := by rw [← hψ]
        _ = ψ 1 * Φ (ContinuousLinearMap.id ℝ ℝ) := by simp
        _ = Φ (ψ 1 • ContinuousLinearMap.id ℝ ℝ) := by rw [map_smul, smul_eq_mul]
        _ = Φ ψ := by rw [← hψ]⟩
  refine isCompact_closure_toWeakSpace_of_uniformIntegrable_of_isReflexive hℝ_refl hK_bdd ⟨?_, ?_⟩
  · exact unifIntegrable_dirac ()
  · obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : Lp ℝ 1 (Measure.dirac ()))
    refine (iSup_le (a := ENNReal.ofReal (max R 0)) fun f ↦ ?_).trans_lt ENNReal.ofReal_lt_top
    have hf_le : ‖f.val‖ ≤ max R 0 := by
      have h1 := hR f.property
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (le_max_left R 0)
    calc eLpNorm (f.val : Unit → ℝ) 1 (Measure.dirac ()) = ENNReal.ofReal ‖f.val‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f.val)]
      _ ≤ ENNReal.ofReal (max R 0) := ENNReal.ofReal_le_ofReal hf_le

/-- Sharpness counterexample showing reflexivity cannot be omitted in Dunford's theorem: on a
singleton space with `Measure.dirac ()`, the standard basis sequence in
`Lp (lp (fun _ : ℕ ↦ ℝ) 1) 1 (Measure.dirac ())` is norm-bounded and uniformly integrable, yet
its weak closure is not weakly compact. -/
theorem not_isCompact_closure_toWeakSpace_l1 :
    let μ : Measure Unit := Measure.dirac ()
    let f : ℕ → Lp (lp (fun _ : ℕ ↦ ℝ) 1) 1 μ := fun n ↦
      indicatorConstLp 1 MeasurableSet.univ (measure_ne_top μ _) (lp.single 1 n (1 : ℝ))
    Bornology.IsBounded (Set.range f) ∧
    UniformIntegrable (fun i : Set.range f ↦ (i.val : Unit → lp (fun _ : ℕ ↦ ℝ) 1)) 1 μ ∧
    ¬ IsCompact (closure (toWeakSpace ℝ (Lp (lp (fun _ : ℕ ↦ ℝ) 1) 1 μ) '' Set.range f)) := by
  intro μ f
  let l1 := lp (fun _ : ℕ ↦ ℝ) 1
  have hf_norm : ∀ n, ‖f n‖ = 1 := fun n ↦ by
    dsimp [f]
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one,
      div_self one_ne_zero, Real.rpow_one, Measure.real,
      Measure.dirac_apply' _ MeasurableSet.univ]
    simp [lp.norm_single]
  have hf_bdd : Bornology.IsBounded (Set.range f) :=
    (Metric.isBounded_closedBall (x := (0 : Lp l1 1 μ)) (r := 1)).subset (by
      rintro _ ⟨n, rfl⟩; simp [Metric.mem_closedBall, hf_norm n])
  have hf_ui : UniformIntegrable (fun i : Set.range f ↦ (i.val : Unit → l1)) 1 μ := by
    refine ⟨unifIntegrable_dirac (), (iSup_le fun i ↦ ?_).trans_lt
      ENNReal.one_lt_top⟩
    rcases i.property with ⟨n, hn⟩
    calc eLpNorm (i.val : Unit → l1) 1 μ = ENNReal.ofReal ‖i.val‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top i.val)]
      _ = ENNReal.ofReal ‖f n‖ := by rw [← hn]
      _ = ENNReal.ofReal 1 := by rw [hf_norm n]
      _ ≤ 1 := by simp
  refine ⟨hf_bdd, hf_ui, fun h_comp ↦ ?_⟩
  obtain ⟨g, σ, hσ_mono, hσ_tendsto⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure h_comp
      (fun n ↦ (⟨n, rfl⟩ : f n ∈ Set.range f))
  let pair : lp (fun _ : ℕ ↦ ℝ) ⊤ → StrongDual ℝ (Lp l1 1 μ) := fun a ↦
    LinearMap.mkContinuous
      { toFun := fun h ↦ (lp.dualEquiv ℝ ℕ ⊤ 1 ENNReal.one_ne_top a) (h ())
        map_add' := fun h₁ h₂ ↦ by
          have h_ae : (h₁ + h₂ : Lp l1 1 μ) () = h₁ () + h₂ () := by
            have h := Lp.coeFn_add h₁ h₂
            rw [Filter.EventuallyEq, ae_dirac_eq ()] at h
            exact h
          rw [h_ae, map_add]
        map_smul' := fun c h ↦ by
          have h_ae : (c • h : Lp l1 1 μ) () = c • h () := by
            have h := Lp.coeFn_smul c h
            rw [Filter.EventuallyEq, ae_dirac_eq ()] at h
            exact h
          rw [h_ae, map_smul, RingHom.id_apply] }
      ‖lp.dualEquiv ℝ ℕ ⊤ 1 ENNReal.one_ne_top a‖ fun h ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have h_norm : ‖h ()‖ = ‖h‖ := by
          rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable h),
            lintegral_dirac, toReal_eNorm]
        rw [← h_norm]
        exact (lp.dualEquiv ℝ ℕ ⊤ 1 ENNReal.one_ne_top a).le_opNorm (h ())
  have hpair_apply : ∀ (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (h : Lp l1 1 μ),
      pair a h = (lp.dualEquiv ℝ ℕ ⊤ 1 ENNReal.one_ne_top a) (h ()) := fun a h ↦ by
    rw [LinearMap.mkContinuous_apply]; rfl
  have hf_at_unit : ∀ n, (f n : Unit → l1) () = lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ) :=
    fun n ↦ by
      have hae : (f n : Unit → l1) =ᵐ[μ] Set.univ.indicator (fun _ ↦ lp.single 1 n (1 : ℝ)) :=
        indicatorConstLp_coeFn
      rw [Filter.EventuallyEq, ae_dirac_eq ()] at hae
      simpa using hae
  have hg_zero : g () = 0 := by
    ext k; simp only [FunLike.coe_zero, Pi.zero_apply]
    let e_k : lp (fun _ : ℕ ↦ ℝ) ⊤ := lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ k (1 : ℝ)
    have hlim_k : Tendsto (fun n ↦ pair e_k (f (σ n))) atTop (𝓝 (pair e_k g)) :=
      tendsto_dual_of_tendsto_toWeakSpace hσ_tendsto (pair e_k)
    have hev_zero : ∀ᶠ n in atTop, pair e_k (f (σ n)) = 0 := by
      refine eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
      rw [hpair_apply, hf_at_unit, lp.dualEquiv_apply_single]
      have hle : n ≤ σ n := hσ_mono.id_le n
      have hne : k ≠ σ n := by omega
      simp [e_k, lp.single_apply, hne]
    have hzero : pair e_k g = 0 :=
      tendsto_nhds_unique hlim_k (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
    rw [hpair_apply, lp.dualEquiv_apply] at hzero
    dsimp [e_k] at hzero
    rw [tsum_eq_single k] at hzero
    · simpa using hzero
    · intro b hb; simp [hb]
  let ones : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    ⟨fun _ ↦ (1 : ℝ), memℓp_infty (by simp)⟩
  have hlim_ones : Tendsto (fun n ↦ pair ones (f (σ n))) atTop (𝓝 (pair ones g)) :=
    tendsto_dual_of_tendsto_toWeakSpace hσ_tendsto (pair ones)
  have hconst_one : ∀ n, pair ones (f (σ n)) = 1 := fun n ↦ by
    rw [hpair_apply, hf_at_unit, lp.dualEquiv_apply_single]
    simp [ones]
  have h1_eq_0 : (1 : ℝ) = 0 := by
    have h1 : (1 : ℝ) = pair ones g :=
      tendsto_nhds_unique (tendsto_const_nhds.congr (fun n ↦ (hconst_one n).symm)) hlim_ones
    rw [hpair_apply, hg_zero, map_zero] at h1
    exact h1
  norm_num at h1_eq_0

end DiracSharpness

end MeasureTheory.Lp

end
