/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.UnitCircleSplitting

import PaperLib.Dynamics.Hyperbolic.CenterStableGraphExt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Local Center-Stable Manifolds and Unconditional Saddle Avoidance

This module proves the local center-stable Hadamard graph transform theorem for maps on
finite-dimensional real normed spaces decomposed via `Dynamics.UnitCircleSplitting`, establishes
additive Haar nullity of continuous graphs over nontrivial factors, and deduces the unconditional
discrete-time saddle-avoidance theorem (Lee, Panageas, Piliouras, Simchowitz, Jordan, and Recht,
2019): for every `C¹` map `F : E → E` with everywhere invertible Fréchet derivative on a
finite-dimensional real normed Borel space `E`, the set of initial states whose forward orbits
converge to fixed points with at least one complex eigenvalue of modulus strictly greater than `1`
has Haar (and Lebesgue) measure zero. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Dynamics.exists_centerStableGraph_of_unitCircleSplitting`: local `1`-Lipschitz center-stable
  graph `τ_b : BoundedContinuousFunction S.Ecs S.Eu` (`τ_b 0 = 0`) capturing every forward orbit
  remaining in a small closed ball around `p`.
* `MeasureTheory.addHaar_graph_eq_zero_of_continuous`: additive Haar nullity of the graph
  `{z : Es × Eu | z.2 = τ z.1}` of a continuous map into a nontrivial factor `Eu`.
* `Dynamics.addHaar_tendsto_unstableFixedPoints_eq_zero`,
  `Dynamics.volume_tendsto_unstableFixedPoints_eq_zero`,
  `Dynamics.addHaar_tendsto_realUnstableFixedPoints_eq_zero`,
  `Dynamics.volume_tendsto_realUnstableFixedPoints_eq_zero`,
  `MeasureTheory.measure_tendsto_unstableFixedPoints_eq_zero_of_absolutelyContinuous`:
  unconditional discrete-time saddle-avoidance measure-zero theorems for complex-eigenvalue and
  real-eigenvector strictly unstable fixed points, plus the absolutely continuous measure corollary.
* `Dynamics.exists_nontrivial_addHaar_tendsto_unstableFixedPoints`,
  `Dynamics.not_addHaar_tendsto_fixedPoints_id`: concrete non-vacuity and unit-circle sharpness
  theorems on `ℝ × ℝ` and `ℝ`.

## References

* J. D. Lee, I. Panageas, G. Piliouras, M. Simchowitz, M. I. Jordan, and B. Recht,
  *First-order methods almost always avoid strict saddle points*, Math. Program. **176** (2019),
  311–337, `doi:10.1007/s10107-019-01374-3`.
* M. Shub, *Global Stability of Dynamical Systems*, Springer-Verlag, New York, 1987,
  `doi:10.1007/978-1-4757-1947-5`, `ISBN 978-0-387-96395-2`.
* M. W. Hirsch, C. C. Pugh, and M. Shub, *Invariant Manifolds*, Lecture Notes in Mathematics
  **583**, Springer-Verlag, Berlin, 1977, `doi:10.1007/bfb0092042`, `ISBN 978-3-540-08148-7`.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill Book Company, New York, 1987,
  `ISBN 0-07-100276-6`.
* Roussel Desmond Nzoyem, David A. W. Barton, Tom Deakin, *Neural Context Flows for
  Meta-Learning of Dynamical Systems*, arXiv:2405.02154 (2025) (source licensed under CC BY
  4.0).

## Tags

center-stable manifold, Hadamard graph transform, saddle avoidance, Haar measure, diffeomorphism
-/

public section

open Filter Function MeasureTheory Metric Polynomial Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Local Center-Stable Hadamard Graph Transform -/

namespace Dynamics

universe u v

private lemma approximates_zero_on_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {N : E → F}
    (hN : HasStrictFDerivAt N (0 : E →L[ℝ] F) 0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ LipschitzOnWith η N (closedBall 0 r) := by
  obtain ⟨s, hs_nhds, hs_app⟩ := hN.approximates_deriv_on_nhds (Or.inr hη)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  refine ⟨r₁ / 2, half_pos hr₁, ?_⟩
  have hsub : closedBall (0 : E) (r₁ / 2) ⊆ s :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hr₁_sub
  simpa using (hs_app.mono_set hsub).lipschitzOnWith

private lemma hasStrictFDerivAt_conj_sub_linear {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {p : E} {A : E →L[ℝ] E} {ρ β : ℝ}
    (S : UnitCircleSplitting A ρ β) (hFD : HasStrictFDerivAt F A p) :
    HasStrictFDerivAt
      (fun z : S.Ecs × S.Eu ↦
        S.equiv.symm (F (p + S.equiv z) - p) - S.Acs.prodMap (S.Au : S.Eu →L[ℝ] S.Eu) z)
      (0 : (S.Ecs × S.Eu) →L[ℝ] (S.Ecs × S.Eu)) 0 := by
  let L : (S.Ecs × S.Eu) →L[ℝ] (S.Ecs × S.Eu) := S.Acs.prodMap (S.Au : S.Eu →L[ℝ] S.Eu)
  have htrans : HasStrictFDerivAt (fun z : S.Ecs × S.Eu ↦ p + S.equiv z)
      (S.equiv : (S.Ecs × S.Eu) →L[ℝ] E) 0 := by
    simpa using (S.equiv : (S.Ecs × S.Eu) →L[ℝ] E).hasStrictFDerivAt.const_add p
  have hF_comp : HasStrictFDerivAt (fun z : S.Ecs × S.Eu ↦ F (p + S.equiv z))
      (A.comp (S.equiv : (S.Ecs × S.Eu) →L[ℝ] E)) 0 := by
    have hp0 : p + S.equiv (0 : S.Ecs × S.Eu) = p := by simp only [map_zero, add_zero]
    exact (hp0 ▸ hFD).comp 0 htrans
  have hconj := (S.equiv.symm : E →L[ℝ] (S.Ecs × S.Eu)).hasStrictFDerivAt.comp 0
    (hF_comp.sub_const p)
  have hL_eq : (S.equiv.symm : E →L[ℝ] (S.Ecs × S.Eu)).comp
      (A.comp (S.equiv : (S.Ecs × S.Eu) →L[ℝ] E)) = L := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    simp [L, S.equiv_symm_apply_map]
  have hsub := (hL_eq ▸ hconj).sub L.hasStrictFDerivAt
  rwa [sub_self] at hsub

/-- **Local center-stable Hadamard graph transform theorem**: given a unit-circle spectral splitting
`S : UnitCircleSplitting A ρ β` at a fixed point `F p = p` with strict Fréchet derivative `A`, there
exist a radius `r > 0` and a bounded `1`-Lipschitz center-stable graph
`τ_b : BoundedContinuousFunction S.Ecs S.Eu` with `τ_b 0 = 0` such that every forward `F`-orbit
`u : ℕ → E` whose splitting coordinates `S.equiv.symm (u n - p)` remain in `Metric.closedBall 0 r`
lies entirely on the graph of `τ_b`. -/
theorem exists_centerStableGraph_of_unitCircleSplitting
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {p : E} {A : E →L[ℝ] E} {ρ β : ℝ}
    (S : UnitCircleSplitting A ρ β) (hFp : F p = p) (hFD : HasStrictFDerivAt F A p) :
    ∃ (r : ℝ) (τ_b : BoundedContinuousFunction S.Ecs S.Eu),
      0 < r ∧
      τ_b 0 = 0 ∧
      LipschitzWith 1 ⇑τ_b ∧
      ∀ u : ℕ → E,
        (∀ n : ℕ, F (u n) = u (n + 1)) →
        (∀ n : ℕ, S.equiv.symm (u n - p) ∈ closedBall (0 : S.Ecs × S.Eu) r) →
        ∀ n : ℕ, (S.equiv.symm (u n - p)).2 = τ_b (S.equiv.symm (u n - p)).1 := by
  have h1_lt_ρ : 1 < ρ := S.one_lt_rho
  have hρ_lt_β : ρ < β := S.rho_lt_beta
  have h1_lt_β : 1 < β := S.one_lt_beta
  have hβ_pos : 0 < β := zero_lt_one.trans h1_lt_β
  let ε_real : ℝ := (β - ρ) / 4
  have hε_pos : 0 < ε_real := by dsimp [ε_real]; linarith
  let η₀ : ℝ≥0 := Real.toNNReal (ε_real / 2)
  have hη₀_pos : 0 < η₀ := Real.toNNReal_pos.mpr (half_pos hε_pos)
  let ε₀ : ℝ≥0 := 2 * η₀
  have hε₀_eq : (ε₀ : ℝ) = ε_real := by
    change 2 * (Real.toNNReal (ε_real / 2) : ℝ) = ε_real
    rw [Real.coe_toNNReal _ (half_pos hε_pos).le]
    ring
  let L : (S.Ecs × S.Eu) →L[ℝ] (S.Ecs × S.Eu) := S.Acs.prodMap (S.Au : S.Eu →L[ℝ] S.Eu)
  let Fc : S.Ecs × S.Eu → S.Ecs × S.Eu := fun z ↦ S.equiv.symm (F (p + S.equiv z) - p)
  let N : S.Ecs × S.Eu → S.Ecs × S.Eu := fun z ↦ Fc z - L z
  have hN0 : N 0 = 0 := by
    simp only [N, Fc, L, map_zero, add_zero, hFp, sub_self]
  obtain ⟨r, hr, hN_lip_ball⟩ :=
    approximates_zero_on_closedBall (hasStrictFDerivAt_conj_sub_linear S hFD) hη₀_pos
  let Ncut : (S.Ecs × S.Eu) →ᵇ (S.Ecs × S.Eu) :=
    radialCutoffBcf N r hr.le hN0 hN_lip_ball
  have hNcut0 : Ncut (0, 0) = (0, 0) :=
    radialCutoffBcf_zero N r hr.le hN0 hN_lip_ball
  have hNcut_lip : LipschitzWith ε₀ ⇑Ncut :=
    lipschitzWith_radialCutoffBcf N r hr.le hN0 hN_lip_ball
  have hεβ : (1 + ((1 : ℝ≥0) : ℝ)) * (ε₀ : ℝ) < β := by
    rw [hε₀_eq, NNReal.coe_one]
    dsimp [ε_real]; linarith
  have hcone : ((1 : ℝ≥0) : ℝ) * ρ + (1 + ((1 : ℝ≥0) : ℝ)) * (ε₀ : ℝ) ≤
      ((1 : ℝ≥0) : ℝ) * β := by
    rw [hε₀_eq, NNReal.coe_one]
    dsimp [ε_real]; linarith
  have hμ : 1 < β - (1 + ((1 : ℝ≥0) : ℝ)) * (ε₀ : ℝ) := by
    rw [hε₀_eq, NNReal.coe_one]
    dsimp [ε_real]; linarith
  have _ : CompleteSpace S.Eu := FiniteDimensional.completeSpace ℝ S.Eu
  let τ_b : S.Ecs →ᵇ S.Eu :=
    centerStableHadamardFixedPt S.Acs S.Au Ncut S.norm_Acs_le S.norm_Au_symm_le
      hNcut_lip le_rfl hβ_pos hεβ hcone hμ
  have hτ0 : τ_b 0 = 0 :=
    centerStableHadamardFixedPt_zero_of_map_zero S.Acs S.Au Ncut S.norm_Acs_le S.norm_Au_symm_le
      hNcut_lip le_rfl hβ_pos hεβ hcone hμ hNcut0
  have hτ_lip : LipschitzWith 1 ⇑τ_b :=
    centerStableHadamardFixedPt_mem S.Acs S.Au Ncut S.norm_Acs_le S.norm_Au_symm_le
      hNcut_lip le_rfl hβ_pos hεβ hcone hμ
  refine ⟨r, τ_b, hr, hτ0, hτ_lip, fun u hu_step hu_ball n ↦ ?_⟩
  let z : ℕ → S.Ecs × S.Eu := fun k ↦ S.equiv.symm (u k - p)
  have hz_bdd : ∀ k : ℕ, ‖(z k).2‖ ≤ r := fun k ↦
    (norm_snd_le (z k)).trans (mem_closedBall_zero_iff.mp (hu_ball k))
  have hz_orbit : ∀ k : ℕ, blockPerturbedMap S.Acs S.Au ⇑Ncut (z k) = z (k + 1) := fun k ↦ by
    have hcut : Ncut (z k) = N (z k) :=
      radialCutoffBcf_eq_self N r hr.le hN0 hN_lip_ball (mem_closedBall_zero_iff.mp (hu_ball k))
    have hFc_eq : Fc (z k) = z (k + 1) := by
      dsimp only [Fc, z]
      rw [S.equiv.apply_symm_apply, add_sub_cancel, hu_step k]
    rw [blockPerturbedMap_apply, hcut]
    ext <;> simp [N, L, hFc_eq]
  have hmem := mem_stableLipGraph_fixedPt_of_bdd_orbit S.Acs S.Au Ncut S.norm_Acs_le
    S.norm_Au_symm_le hNcut_lip le_rfl hβ_pos hεβ hcone hμ hz_bdd hz_orbit n
  exact mem_stableLipGraph_iff.mp hmem

end Dynamics

/-! ### 2. Haar Measure Zero for Continuous Graphs and Local Diffeomorphism Preimages -/

namespace MeasureTheory

/-- **Additive Haar measure zero for continuous graphs over nontrivial codomain**: if `Es` and `Eu`
are finite-dimensional real normed Borel spaces with `Nontrivial Eu`, `τ : Es → Eu` is continuous,
and `μ` is any additive Haar measure on `Es × Eu`, then `μ {z : Es × Eu | z.2 = τ z.1} = 0`. -/
theorem addHaar_graph_eq_zero_of_continuous
    {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    [MeasurableSpace Es] [BorelSpace Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [FiniteDimensional ℝ Eu] [Nontrivial Eu]
    [MeasurableSpace Eu] [BorelSpace Eu]
    (μ : Measure (Es × Eu)) [μ.IsAddHaarMeasure] {τ : Es → Eu} (hτ : Continuous τ) :
    μ {z : Es × Eu | z.2 = τ z.1} = 0 := by
  let b_s := Module.finBasis ℝ Es
  let b_u := Module.finBasis ℝ Eu
  have hclosed : IsClosed {z : Es × Eu | z.2 = τ z.1} :=
    isClosed_eq continuous_snd (hτ.comp continuous_fst)
  refine (Measure.addHaar_eq_zero_iff_ae_prodMk_preimage_image_eq_zero μ b_s.addHaar b_u.addHaar
    (ContinuousLinearEquiv.refl ℝ (Es × Eu)) hclosed.measurableSet.nullMeasurableSet).mpr ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have hslice : Prod.mk x ⁻¹' ((ContinuousLinearEquiv.refl ℝ (Es × Eu)) ''
      {z : Es × Eu | z.2 = τ z.1}) = {τ x} := by
    ext y
    simp
  rw [hslice]
  exact measure_singleton (τ x)

end MeasureTheory

/-! ### 3. Unconditional Saddle-Avoidance Measure-Zero Theorems -/

namespace Dynamics

universe u'

private lemma addHaar_preimage_eq_zero_of_contDiff_isInvertible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E} (hF : ContDiff ℝ 1 F)
    (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) {S : Set E} (hS : μ S = 0) :
    μ (F ⁻¹' S) = 0 := by
  have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hbij : ∀ x : E, Bijective (fderiv ℝ F x) := fun x ↦
    ContinuousLinearMap.isUnit_iff_bijective.mp (hUnit x)
  let A : E → E ≃L[ℝ] E := fun x ↦
    ContinuousLinearEquiv.ofBijective (fderiv ℝ F x)
      (LinearMap.ker_eq_bot.mpr (hbij x).injective)
      (LinearMap.range_eq_top.mpr (hbij x).surjective)
  have hstrict : ∀ x : E, HasStrictFDerivAt F (A x : E →L[ℝ] E) x := fun x ↦ by
    have hA_coe : (A x : E →L[ℝ] E) = fderiv ℝ F x := rfl
    rw [hA_coe]
    exact hF.hasStrictFDerivAt one_ne_zero
  let φ : E → OpenPartialHomeomorph E E := fun x ↦ (hstrict x).toOpenPartialHomeomorph F
  obtain ⟨T, hT_cnt, hT_union⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x ↦ (φ x).source) (fun x ↦ (φ x).open_source)
  have huniv : (⋃ x : E, (φ x).source) = univ :=
    eq_univ_iff_forall.mpr fun x ↦
      mem_iUnion.mpr ⟨x, (hstrict x).mem_toOpenPartialHomeomorph_source⟩
  have hcover : F ⁻¹' S ⊆ ⋃ x ∈ T, F ⁻¹' S ∩ (φ x).source := by
    intro y hy
    have hyU : y ∈ ⋃ x ∈ T, (φ x).source := by rw [hT_union, huniv]; exact mem_univ y
    obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.mp hyU
    exact mem_iUnion₂.mpr ⟨x, hxT, hy, hyx⟩
  have hpiece : ∀ x : E, μ (F ⁻¹' S ∩ (φ x).source) = 0 := fun x ↦ by
    have hdiff_symm : DifferentiableOn ℝ (φ x).symm (φ x).target := fun y hy ↦ by
      let z := (φ x).symm y
      have hz_src : z ∈ (φ x).source := (φ x).map_target hy
      have hFz : F z = y := by
        have h1 := (φ x).right_inv hy
        rwa [(hstrict x).toOpenPartialHomeomorph_coe] at h1
      have hleft_nhds : ∀ᶠ w in 𝓝 z, (φ x).symm (F w) = w := by
        filter_upwards [(φ x).open_source.mem_nhds hz_src] with w hw
        have h1 := (φ x).left_inv hw
        rwa [(hstrict x).toOpenPartialHomeomorph_coe] at h1
      have hstrict_inv : HasStrictFDerivAt (φ x).symm ((A z).symm : E →L[ℝ] E) (F z) :=
        (hstrict z).to_local_left_inverse hleft_nhds
      rw [hFz] at hstrict_inv
      exact hstrict_inv.differentiableAt.differentiableWithinAt
    have hsub_img : F ⁻¹' S ∩ (φ x).source ⊆ (φ x).symm '' (S ∩ (φ x).target) := by
      rintro z ⟨hzS, hz_src⟩
      have hFz_tgt : F z ∈ (φ x).target := by
        have h1 := (φ x).map_source hz_src
        rwa [(hstrict x).toOpenPartialHomeomorph_coe] at h1
      refine ⟨F z, ⟨hzS, hFz_tgt⟩, ?_⟩
      have h1 := (φ x).left_inv hz_src
      rwa [(hstrict x).toOpenPartialHomeomorph_coe] at h1
    have hS_inter0 : μ (S ∩ (φ x).target) = 0 := measure_mono_null inter_subset_left hS
    have himg0 : μ ((φ x).symm '' (S ∩ (φ x).target)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
        (hdiff_symm.mono inter_subset_right) hS_inter0
    exact measure_mono_null hsub_img himg0
  exact measure_mono_null hcover ((measure_biUnion_null_iff hT_cnt).mpr fun x _ ↦ hpiece x)

private lemma addHaar_iterate_preimage_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E} (hF : ContDiff ℝ 1 F)
    (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) :
    ∀ (N : ℕ) {S : Set E}, μ S = 0 → μ (F^[N] ⁻¹' S) = 0
  | 0, _, hS => hS
  | N + 1, S, hS => by
      have heq : F^[N + 1] ⁻¹' S = F ⁻¹' (F^[N] ⁻¹' S) := by
        rw [Function.iterate_succ, preimage_comp]
      rw [heq]
      exact addHaar_preimage_eq_zero_of_contDiff_isInvertible μ hF hUnit
        (addHaar_iterate_preimage_eq_zero μ hF hUnit N hS)

private lemma addHaar_local_centerStable_eq_zero
    {E : Type u'} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E} (hF : ContDiff ℝ 1 F)
    (p : E) (hp : F p = p)
    (hζ : ∃ ζ : ℂ, aeval ζ (minpoly ℝ (fderiv ℝ F p)) = 0 ∧ 1 < ‖ζ‖) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      μ {y : E | ∀ k : ℕ, F^[k] y ∈ U} = 0 := by
  -- Step 1: Construct the local Lipschitz center-stable graph over `S.Ecs` with nontrivial `S.Eu`.
  obtain ⟨ρ, β, S, hnt_imp⟩ := exists_unitCircleSplitting (fderiv ℝ F p)
  have _ : Nontrivial S.Eu := hnt_imp hζ
  have hFD : HasStrictFDerivAt F (fderiv ℝ F p) p := hF.hasStrictFDerivAt one_ne_zero
  obtain ⟨r, τ_b, hr, _, _, horbit⟩ :=
    exists_centerStableGraph_of_unitCircleSplitting S hp hFD
  -- Step 2: Show the continuous graph `z.2 = τ_b z.1` is Haar-null in `S.Ecs × S.Eu`.
  let mEcs : MeasurableSpace S.Ecs := borel S.Ecs
  have hBEcs : @BorelSpace S.Ecs _ mEcs := ⟨rfl⟩
  let mEu : MeasurableSpace S.Eu := borel S.Eu
  have hBEu : @BorelSpace S.Eu _ mEu := ⟨rfl⟩
  have hBProd : BorelSpace (S.Ecs × S.Eu) := Prod.borelSpace
  let b_prod := (Module.finBasis ℝ S.Ecs).prod (Module.finBasis ℝ S.Eu)
  have hgraph_null : b_prod.addHaar {z : S.Ecs × S.Eu | z.2 = τ_b z.1} = 0 :=
    MeasureTheory.addHaar_graph_eq_zero_of_continuous b_prod.addHaar τ_b.continuous
  -- Step 3: Push forward nullity under the affine chart `z ↦ p + S.equiv z` covering `U`.
  let ψ : E → S.Ecs × S.Eu := fun y ↦ S.equiv.symm (y - p)
  have hψ_cont : Continuous ψ := S.equiv.symm.continuous.comp (continuous_id.sub continuous_const)
  let U : Set E := ψ ⁻¹' ball 0 r
  have hU_open : IsOpen U := isOpen_ball.preimage hψ_cont
  have hp_mem : p ∈ U := by
    change S.equiv.symm (p - p) ∈ ball 0 r
    simpa only [sub_self, map_zero, mem_ball, dist_self] using hr
  have hsub : {y : E | ∀ k : ℕ, F^[k] y ∈ U} ⊆
      (fun z : S.Ecs × S.Eu ↦ p + S.equiv z) '' {z : S.Ecs × S.Eu | z.2 = τ_b z.1} := by
    intro y hy
    have hball : ∀ n : ℕ, S.equiv.symm (F^[n] y - p) ∈ closedBall (0 : S.Ecs × S.Eu) r := fun n ↦
      ball_subset_closedBall (hy n)
    have hstep : ∀ n : ℕ, F (F^[n] y) = F^[n + 1] y := fun n ↦
      (Function.iterate_succ_apply' F n y).symm
    have h0 := horbit (fun n ↦ F^[n] y) hstep hball 0
    simp only [Function.iterate_zero_apply] at h0
    refine ⟨S.equiv.symm (y - p), h0, ?_⟩
    dsimp only
    rw [S.equiv.apply_symm_apply, add_sub_cancel]
  have htrans_img : (fun z : S.Ecs × S.Eu ↦ p + S.equiv z) ''
        {z : S.Ecs × S.Eu | z.2 = τ_b z.1} =
      (p + ·) '' (⇑S.equiv '' {z : S.Ecs × S.Eu | z.2 = τ_b z.1}) := by
    ext y
    simp only [mem_image, exists_exists_and_eq_and]
  have hlin_null : μ (⇑S.equiv '' {z : S.Ecs × S.Eu | z.2 = τ_b z.1}) = 0 := by
    have hdim : Module.finrank ℝ (S.Ecs × S.Eu) ≤ Module.finrank ℝ E :=
      (S.equiv.toLinearEquiv.finrank_eq).le
    have hlip : LipschitzOnWith ‖(S.equiv : (S.Ecs × S.Eu) →L[ℝ] E)‖₊
        (⇑S.equiv) {z : S.Ecs × S.Eu | z.2 = τ_b z.1} :=
      S.equiv.toContinuousLinearMap.lipschitzWith.lipschitzOnWith
    exact hlip.addHaar_image_eq_zero b_prod.addHaar μ hdim hgraph_null
  have himg_null :
      μ ((fun z : S.Ecs × S.Eu ↦ p + S.equiv z) '' {z : S.Ecs × S.Eu | z.2 = τ_b z.1}) = 0 := by
    rw [htrans_img, image_add_left, measure_preimage_add]
    exact hlin_null
  exact ⟨U, hU_open, hp_mem, measure_mono_null hsub himg_null⟩

/-- **Unconditional discrete-time saddle-avoidance theorem (additive Haar version)**: on any
finite-dimensional real normed Borel space `E` equipped with an additive Haar measure `μ`, if
`F : E → E` is `ContDiff ℝ 1 F` and `fderiv ℝ F x` is invertible at every `x : E`, then the set of
initial points `x₀ : E` whose forward orbits `n ↦ F^[n] x₀` converge to some strictly unstable
fixed point `p` (`F p = p` and `minpoly ℝ (fderiv ℝ F p)` has a complex root `ζ` with `1 < ‖ζ‖`)
has `μ`-measure zero. -/
theorem addHaar_tendsto_unstableFixedPoints_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E} (hF : ContDiff ℝ 1 F)
    (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) :
    let Crit := {p : E | F p = p ∧ ∃ ζ : ℂ, aeval ζ (minpoly ℝ (fderiv ℝ F p)) = 0 ∧ 1 < ‖ζ‖}
    μ {x₀ : E | ∃ p ∈ Crit, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} = 0 := by
  intro Crit
  classical
  -- Step 1: Cover `Crit` by countably many local center-stable neighborhoods `U_of q` (`q ∈ T`).
  let U_of : Crit → Set E := fun q ↦
    (addHaar_local_centerStable_eq_zero μ hF q.val q.property.1 q.property.2).choose
  have hU_spec : ∀ q : Crit, IsOpen (U_of q) ∧ q.val ∈ U_of q ∧
      μ {y : E | ∀ k : ℕ, F^[k] y ∈ U_of q} = 0 := fun q ↦
    (addHaar_local_centerStable_eq_zero μ hF q.val q.property.1 q.property.2).choose_spec
  obtain ⟨T, hT_cnt, hT_union⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U_of (fun q ↦ (hU_spec q).1)
  -- Step 2: Cover the convergent basin by `⋃ q ∈ T, ⋃ N : ℕ, F^[N] ⁻¹' W q`.
  let W : Crit → Set E := fun q ↦ {y : E | ∀ k : ℕ, F^[k] y ∈ U_of q}
  have hsub : {x₀ : E | ∃ p ∈ Crit, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} ⊆
      ⋃ q ∈ T, ⋃ N : ℕ, F^[N] ⁻¹' W q := by
    rintro x₀ ⟨p, hpCrit, hconv⟩
    have hp_mem_all : p ∈ ⋃ q : Crit, U_of q :=
      mem_iUnion.mpr ⟨⟨p, hpCrit⟩, (hU_spec ⟨p, hpCrit⟩).2.1⟩
    rw [← hT_union] at hp_mem_all
    obtain ⟨q, hqT, hp_in_Uq⟩ := mem_iUnion₂.mp hp_mem_all
    have hev : ∀ᶠ n : ℕ in atTop, F^[n] x₀ ∈ U_of q :=
      hconv.eventually ((hU_spec q).1.mem_nhds hp_in_Uq)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine mem_iUnion₂.mpr ⟨q, hqT, mem_iUnion.mpr ⟨N, fun k ↦ ?_⟩⟩
    rw [← Function.iterate_add_apply]
    exact hN (k + N) (Nat.le_add_left N k)
  -- Step 3: Pull back `μ (W q) = 0` along `F^[N]` and apply countable subadditivity.
  refine measure_mono_null hsub ((measure_biUnion_null_iff hT_cnt).mpr fun q _ ↦ ?_)
  refine measure_iUnion_null fun N ↦ ?_
  exact addHaar_iterate_preimage_eq_zero μ hF hUnit N (hU_spec q).2.2

/-- **Unconditional discrete-time saddle-avoidance theorem (canonical `volume` version)**: when
`volume` on `E` is an additive Haar measure, the set of initial states converging under `F` to any
fixed point whose linearization has a complex eigenvalue of modulus `> 1` has `volume` zero. -/
theorem volume_tendsto_unstableFixedPoints_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {F : E → E} (hF : ContDiff ℝ 1 F) (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) :
    let Crit := {p : E | F p = p ∧ ∃ ζ : ℂ, aeval ζ (minpoly ℝ (fderiv ℝ F p)) = 0 ∧ 1 < ‖ζ‖}
    volume {x₀ : E | ∃ p ∈ Crit, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} = 0 :=
  addHaar_tendsto_unstableFixedPoints_eq_zero volume hF hUnit

private lemma exists_complex_unstable_root_of_real_eigenvector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) {v : E} (hv : v ≠ 0) {μ : ℝ} (hAv : A v = μ • v) (hμ : 1 < |μ|) :
    ∃ ζ : ℂ, aeval ζ (minpoly ℝ A) = 0 ∧ 1 < ‖ζ‖ := by
  refine ⟨(μ : ℂ), ?_, by simpa only [Complex.norm_real, Real.norm_eq_abs] using hμ⟩
  have hpow : ∀ n : ℕ, (A ^ n) v = μ ^ n • v := fun n ↦ by
    induction n with
    | zero => simp only [pow_zero, one_apply_eq_self, one_smul]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hAv, smul_smul, mul_comm, ← pow_succ']
  have haeval : aeval A (minpoly ℝ A) v = (aeval μ (minpoly ℝ A)) • v := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, hpow, smul_smul, ← Finset.sum_smul]
    rfl
  rw [minpoly.aeval ℝ A, zero_apply] at haeval
  have hμ0 : aeval μ (minpoly ℝ A) = 0 := (smul_eq_zero.mp haeval.symm).resolve_right hv
  rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, hμ0, map_zero]

/-- **Real-eigenvector saddle-avoidance corollary (additive Haar version)**: the set of initial
points whose forward `F`-orbits converge to fixed points `p` possessing a nonzero real eigenvector
`fderiv ℝ F p v = lam • v` with `1 < |lam|` has `μ`-measure zero. -/
theorem addHaar_tendsto_realUnstableFixedPoints_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E} (hF : ContDiff ℝ 1 F)
    (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) :
    let CritReal := {p : E | F p = p ∧
      ∃ (v : E) (lam : ℝ), v ≠ 0 ∧ fderiv ℝ F p v = lam • v ∧ 1 < |lam|}
    μ {x₀ : E | ∃ p ∈ CritReal, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} = 0 := by
  intro CritReal
  refine measure_mono_null ?_ (addHaar_tendsto_unstableFixedPoints_eq_zero μ hF hUnit)
  rintro x₀ ⟨p, ⟨hp, v, lam, hv, hAv, hlam⟩, hconv⟩
  exact ⟨p, ⟨hp, exists_complex_unstable_root_of_real_eigenvector (fderiv ℝ F p) hv hAv hlam⟩,
    hconv⟩

/-- **Real-eigenvector saddle-avoidance corollary (canonical `volume` version)**. -/
theorem volume_tendsto_realUnstableFixedPoints_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {F : E → E} (hF : ContDiff ℝ 1 F) (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) :
    let CritReal := {p : E | F p = p ∧
      ∃ (v : E) (lam : ℝ), v ≠ 0 ∧ fderiv ℝ F p v = lam • v ∧ 1 < |lam|}
    volume {x₀ : E | ∃ p ∈ CritReal, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} = 0 :=
  addHaar_tendsto_realUnstableFixedPoints_eq_zero volume hF hUnit

end Dynamics

namespace MeasureTheory

/-- **Absolutely continuous saddle-avoidance corollary**: if a measure `ν` on `E` is absolutely
continuous with respect to an additive Haar measure `μ` (`ν ≪ μ`, in particular `ν ≪ volume` when
`volume` is an additive Haar measure), then the basin of convergence to strictly unstable fixed
points of any locally invertible `C¹` map `F : E → E` has `ν`-measure zero. -/
theorem measure_tendsto_unstableFixedPoints_eq_zero_of_absolutelyContinuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν μ : Measure E} [μ.IsAddHaarMeasure] (hν : ν ≪ μ)
    {F : E → E} (hF : ContDiff ℝ 1 F) (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) :
    let Crit := {p : E | F p = p ∧ ∃ ζ : ℂ, aeval ζ (minpoly ℝ (fderiv ℝ F p)) = 0 ∧ 1 < ‖ζ‖}
    ν {x₀ : E | ∃ p ∈ Crit, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} = 0 :=
  hν (Dynamics.addHaar_tendsto_unstableFixedPoints_eq_zero μ hF hUnit)

end MeasureTheory

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace Dynamics

/-- **Positive saddle-avoidance witness on `ℝ × ℝ`**: the linear hyperbolic saddle map
`F (x, y) = (x / 2, 2 * y)` is `C¹` with everywhere invertible derivative, has `(0, 0)` as a
strictly unstable fixed point (eigenvalue `2`), sends the nonzero point `(1, 0)` to `(0, 0)` as
`n → ∞`, and yet its unstable-fixed-point basin has Lebesgue `volume` equal to `0`. -/
theorem exists_nontrivial_addHaar_tendsto_unstableFixedPoints :
    let F : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 / 2, 2 * z.2)
    let Crit := {p : ℝ × ℝ | F p = p ∧
      ∃ ζ : ℂ, aeval ζ (minpoly ℝ (fderiv ℝ F p)) = 0 ∧ 1 < ‖ζ‖}
    ContDiff ℝ 1 F ∧
    (∀ z : ℝ × ℝ, IsUnit (fderiv ℝ F z)) ∧
    (0 : ℝ × ℝ) ∈ Crit ∧
    Tendsto (fun n : ℕ ↦ F^[n] (1, 0)) atTop (𝓝 (0 : ℝ × ℝ)) ∧
    volume {x₀ : ℝ × ℝ | ∃ p ∈ Crit, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} = 0 := by
  dsimp only
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun z ↦ (z.1 / 2, 2 * z.2)
      invFun := fun z ↦ (2 * z.1, z.2 / 2)
      left_inv := fun ⟨x, y⟩ ↦ by ext <;> dsimp <;> ring
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> dsimp <;> ring
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun c ⟨x, y⟩ ↦ by ext <;> dsimp <;> ring
      continuous_toFun := (continuous_fst.div_const 2).prodMk (continuous_const.mul continuous_snd)
      continuous_invFun :=
        (continuous_const.mul continuous_fst).prodMk (continuous_snd.div_const 2) }
  have hFL : (fun z : ℝ × ℝ ↦ (z.1 / 2, 2 * z.2)) = ⇑L := rfl
  have hContDiff : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ (z.1 / 2, 2 * z.2)) := by
    rw [hFL]; exact L.contDiff
  have hfderiv : ∀ z : ℝ × ℝ,
      fderiv ℝ (fun w : ℝ × ℝ ↦ (w.1 / 2, 2 * w.2)) z = (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := fun z ↦ by
    rw [hFL]; exact L.toContinuousLinearMap.fderiv
  have hUnit : ∀ z : ℝ × ℝ, IsUnit (fderiv ℝ (fun w : ℝ × ℝ ↦ (w.1 / 2, 2 * w.2)) z) := fun z ↦ by
    rw [hfderiv z, ContinuousLinearMap.isUnit_iff_bijective]
    exact L.bijective
  have h0_crit : (0 : ℝ × ℝ) ∈ {p : ℝ × ℝ | (p.1 / 2, 2 * p.2) = p ∧
      ∃ ζ : ℂ, aeval ζ (minpoly ℝ (fderiv ℝ (fun w : ℝ × ℝ ↦ (w.1 / 2, 2 * w.2)) p)) = 0 ∧
        1 < ‖ζ‖} := by
    refine ⟨by ext <;> norm_num, ?_⟩
    rw [hfderiv 0]
    refine exists_complex_unstable_root_of_real_eigenvector (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (v := (0, 1)) (by simp only [ne_eq, Prod.mk_eq_zero, one_ne_zero, and_false,
        not_false_eq_true])
      (μ := 2) ?_ (by norm_num)
    ext <;> simp [L]
  have hiter : ∀ n : ℕ, (fun z : ℝ × ℝ ↦ (z.1 / 2, 2 * z.2))^[n] (1, 0) = ((1 / 2 : ℝ) ^ n, 0) := by
    intro n
    induction n with
    | zero => simp only [Function.iterate_zero_apply, pow_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      ext <;> simp [pow_succ, div_eq_mul_inv]
  have hconv : Tendsto (fun n : ℕ ↦ (fun z : ℝ × ℝ ↦ (z.1 / 2, 2 * z.2))^[n] (1, 0))
      atTop (𝓝 (0 : ℝ × ℝ)) := by
    simp_rw [hiter]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).prodMk_nhds
      tendsto_const_nhds
  have _ : ((volume : Measure (ℝ × ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hvol0 := volume_tendsto_unstableFixedPoints_eq_zero hContDiff hUnit
  exact ⟨hContDiff, hUnit, h0_crit, hconv, hvol0⟩

/-- **Sharpness of the strict instability hypothesis (`1 < ‖ζ‖`)**: for the identity diffeomorphism
`id : ℝ → ℝ` (whose eigenvalue `1` lies on the unit circle), every point `x : ℝ` converges to a
fixed point, so the basin of all fixed points has infinite Lebesgue measure `⊤ ≠ 0`. -/
theorem not_addHaar_tendsto_fixedPoints_id :
    volume {x₀ : ℝ | ∃ p : ℝ, id p = p ∧ Tendsto (fun n : ℕ ↦ (id : ℝ → ℝ)^[n] x₀) atTop (𝓝 p)} =
      ⊤ ∧
    volume {x₀ : ℝ | ∃ p : ℝ, id p = p ∧ Tendsto (fun n : ℕ ↦ (id : ℝ → ℝ)^[n] x₀) atTop (𝓝 p)} ≠
      0 := by
  have heq : {x₀ : ℝ | ∃ p : ℝ, id p = p ∧
      Tendsto (fun n : ℕ ↦ (id : ℝ → ℝ)^[n] x₀) atTop (𝓝 p)} = univ := by
    ext x₀
    simp only [mem_univ, iff_true, id_eq, Function.iterate_id]
    exact ⟨x₀, trivial, tendsto_const_nhds⟩
  rw [heq, Real.volume_univ]
  exact ⟨rfl, ENNReal.top_ne_zero⟩

end Dynamics

