/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HeatKernel.LocalElliptic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.PDE.Regularity.Interior.Basic
import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
import TauCeti.Analysis.PDE.Regularity.Interior.Estimate
import TauCeti.Analysis.PDE.Regularity.Interior.Families
import TauCeti.Analysis.PDE.Regularity.Interior.HigherOrderEstimate
import TauCeti.Analysis.PDE.Regularity.Interior.Localization
import TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
import TauCeti.Analysis.PDE.Regularity.Interior.ThirdOrder

/-!
# Smooth Monotone Limit Theorems on Euclidean Balls and Riemannian Manifolds

Provides a `C^∞` Arzelà–Ascoli convergence theorem on Euclidean balls under uniform derivative
bounds (with a direct corollary for monotone exhaustion limits via `iSup`) and its two Riemannian
manifold consequences: passing `C^∞` regularity, the Laplace–Beltrami operator `laplaceBeltrami`,
and the time derivative `∂_t` to pointwise limits of smooth spatial functions and space-time
kernels controlled in local Euclidean charts.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.RiemannianGeometry.contDiffOn_infty_and_tendstoUniformlyOn_iteratedFDeriv_of_monotone`:
  `C^∞` regularity and uniform convergence of all iterated Fréchet derivatives on compact subballs
  for a pointwise convergent sequence of smooth functions with uniform derivative bounds on a ball.
- `PaperLib.RiemannianGeometry.contDiffOn_infty_and_tendstoUniformlyOn_iteratedFDeriv_of_ciSup`:
  monotone `⨆ k, f k z` corollary of the Euclidean `C^∞` convergence theorem.
- `PaperLib.RiemannianGeometry.contMDiff_and_tendsto_laplaceBeltrami_of_chart_bounds`:
  global `C^∞` regularity and pointwise convergence of `laplaceBeltrami` on a smooth boundaryless
  Riemannian manifold under local chart derivative bounds.
- `PaperLib.RiemannianGeometry.contMDiffOn_and_tendsto_heat_eq_of_chart_bounds`:
  joint space-time `C^∞` regularity on `(M × M) × (0, ∞)` and pointwise convergence of both the
  time derivative `∂_t` and the spatial `laplaceBeltrami` operator under local chart bounds.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open BoundedContinuousFunction Bundle FiberBundle Filter Matrix Metric Module Riemannian.Tensor Set
  TauCeti TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Manifold Topology

namespace PaperLib.RiemannianGeometry

/-! ### Section 1: Finite-dimensionality and Arzelà–Ascoli subsequence helpers -/

section SubsequenceHelpers

private lemma tendsto_finset_sum' {α ι : Type*} {s : Finset ι} {f : ι → α → ℝ} {a : ι → ℝ}
    {l : Filter α} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma finiteDimensional_continuousMultilinearMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (j : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ F) ℝ) := by
  induction j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ F ℝ).symm.toLinearEquiv.finiteDimensional
  | succ j ih =>
    let _ : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ F) ℝ) := ih
    let _ : FiniteDimensional ℝ
        (F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ F) ℝ) :=
      Module.Finite.equiv (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F)
        (F' := ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ F) ℝ))
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ F) ℝ).symm
      |>.toLinearEquiv.finiteDimensional

private lemma tendsto_of_subseq_unique_in_compact
    {X : Type*} [MetricSpace X] {u : ℕ → X} {S : Set X} (hS : IsCompact S)
    (huS : ∀ k, u k ∈ S) {x₀ : X}
    (huniq : ∀ (φ : ℕ → ℕ) (x : X), StrictMono φ → Tendsto (u ∘ φ) atTop (𝓝 x) → x = x₀) :
    Tendsto u atTop (𝓝 x₀) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hbuild : ∀ m : ℕ, ∃ k ≥ m, ε ≤ dist (u k) x₀ := fun m ↦ hfreq m
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hbuild 0))
    (fun _ prev ↦ Classical.choose (hbuild (prev + 1)))
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have hge : φ m + 1 ≤ Classical.choose (hbuild (φ m + 1)) :=
      (Classical.choose_spec (hbuild (φ m + 1))).1
    exact Nat.lt_of_succ_le hge
  have hφ_dist : ∀ m, ε ≤ dist (u (φ m)) x₀ := by
    intro m
    cases m with
    | zero => exact (Classical.choose_spec (hbuild 0)).2
    | succ m => exact (Classical.choose_spec (hbuild (φ m + 1))).2
  obtain ⟨x, -, ψ, hψ_mono, hψ_tend⟩ := hS.tendsto_subseq (fun m ↦ huS (φ m))
  have hx_eq : x = x₀ := huniq (φ ∘ ψ) x (hφ_mono.comp hψ_mono) hψ_tend
  rw [hx_eq, Metric.tendsto_atTop] at hψ_tend
  obtain ⟨N, hN⟩ := hψ_tend ε hε
  exact not_lt_of_ge (hφ_dist (ψ N)) (hN N le_rfl)

private lemma equicontinuous_of_uniform_lipschitz
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ι : Type*} (u : ι → X → Y) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i x y, dist (u i x) (u i y) ≤ L * dist x y) :
    Equicontinuous u := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy i ↦ ?_⟩
  have h1 : L * dist x y ≤ (L + 1) * dist x y := by
    gcongr; linarith
  have h2 : (L + 1) * dist x y < ε := by
    rw [dist_comm]
    rwa [lt_div_iff₀' (by linarith)] at hy
  exact lt_of_le_of_lt ((hlip i x y).trans h1) h2

private lemma tendstoUniformlyOn_of_pointwise_of_lipschitz
    {F W : Type*} [NormedAddCommGroup F] [NormedAddCommGroup W]
    {K : Set F} (hK : IsCompact K) {u : ℕ → F → W} {v : F → W}
    (htend : ∀ z ∈ K, Tendsto (fun k ↦ u k z) atTop (𝓝 (v z)))
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ k, ∀ x ∈ K, ∀ y ∈ K, ‖u k y - u k x‖ ≤ L * ‖y - x‖) :
    TendstoUniformlyOn u v atTop K := by
  have hvlip : ∀ x ∈ K, ∀ y ∈ K, ‖v y - v x‖ ≤ L * ‖y - x‖ := by
    intro x hx y hy
    have hlim : Tendsto (fun k ↦ ‖u k y - u k x‖) atTop (𝓝 ‖v y - v x‖) :=
      ((htend y hy).sub (htend x hx)).norm
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hlip k x hx y hy)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M : ℝ := L + 1
  have hM : 0 < M := by dsimp [M]; linarith
  let δ : ℝ := ε / (3 * M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨t, htK, htfin, htcov⟩ := hK.elim_finite_subcover_image
    (c := fun z ↦ Metric.ball z δ) (fun z _ ↦ isOpen_ball)
    (fun z hz ↦ Set.mem_biUnion hz (Metric.mem_ball_self hδ))
  let tf : Finset F := htfin.toFinset
  have htfK : ∀ z ∈ tf, z ∈ K := fun z hz ↦ htK (htfin.mem_toFinset.mp hz)
  have hN_each : ∀ z ∈ tf, ∃ N : ℕ, ∀ k ≥ N, ‖u k z - v z‖ < ε / 3 := by
    intro z hz
    have htz := Metric.tendsto_atTop.mp (htend z (htfK z hz)) (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := htz
    exact ⟨N, fun k hk ↦ by simpa only [dist_eq_norm] using hN k hk⟩
  choose N_fn hN_fn using hN_each
  let N : ℕ := tf.attach.sup (fun z ↦ N_fn z.val z.property)
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk x hx ↦ ?_⟩
  obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (htcov hx)
  have hztf : z ∈ tf := htfin.mem_toFinset.mpr hzt
  have hzK : z ∈ K := htK hzt
  have hxz_norm : ‖x - z‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hxz
  have hkN : N_fn z hztf ≤ k := le_trans (Finset.le_sup (f :=
      fun w : {y // y ∈ tf} ↦ N_fn w.val w.property)
    (Finset.mem_attach tf ⟨z, hztf⟩)) hk
  have h1 : ‖v x - v z‖ ≤ L * ‖x - z‖ := hvlip z hzK x hx
  have h2 : ‖u k z - v z‖ < ε / 3 := hN_fn z hztf k hkN
  have h3 : ‖u k x - u k z‖ ≤ L * ‖x - z‖ := hlip k z hzK x hx
  have hLδ : L * ‖x - z‖ < ε / 3 := by
    have hlt : M * ‖x - z‖ < ε / 3 := by
      have : ‖x - z‖ < (ε / 3) / M := by
        simpa only [δ, div_div, mul_comm] using hxz_norm
      rwa [lt_div_iff₀' hM] at this
    have hle : L * ‖x - z‖ ≤ M * ‖x - z‖ := by
      dsimp [M]; gcongr; linarith
    exact lt_of_le_of_lt hle hlt
  rw [dist_eq_norm]
  calc ‖v x - u k x‖
      = ‖(v x - v z) + (v z - u k z) + (u k z - u k x)‖ := by congr 1; abel
    _ ≤ ‖(v x - v z) + (v z - u k z)‖ + ‖u k z - u k x‖ := norm_add_le _ _
    _ ≤ ‖v x - v z‖ + ‖v z - u k z‖ + ‖u k z - u k x‖ := by gcongr; exact norm_add_le _ _
    _ = ‖v x - v z‖ + ‖u k z - v z‖ + ‖u k x - u k z‖ := by
        rw [norm_sub_rev (v z) (u k z), norm_sub_rev (u k z) (u k x)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end SubsequenceHelpers

/-! ### Section 2: Euclidean `C^∞` uniform convergence under uniform derivative bounds -/

section EuclideanSmoothLimit

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private lemma contDiffAt_iteratedFDeriv_of_contDiffOn_infty
    {u : F → ℝ} {s : Set F} (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s)
    (j : ℕ) {z : F} (hz : z ∈ s) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ j u) z ∧ ContinuousAt (iteratedFDeriv ℝ j u) z := by
  have hu_at : ContDiffAt ℝ ∞ u z := hu.contDiffAt (hs.mem_nhds hz)
  have hcd : ContDiffAt ℝ (1 : ℕ∞ω) (iteratedFDeriv ℝ j u) z :=
    hu_at.iteratedFDeriv_right (m := (1 : ℕ∞ω)) (i := j) (by simp)
  exact ⟨hcd.differentiableAt one_ne_zero, hcd.continuousAt⟩

private lemma euclid_smooth_limit_step
    {z₀ : F} {r : ℝ} (hr : 0 < r) {f : ℕ → F → ℝ} {g : F → ℝ}
    (hcont : ∀ k, ContDiffOn ℝ ∞ (f k) (Metric.ball z₀ r))
    (hbound : ∀ j : ℕ, ∃ B : ℝ, ∀ k : ℕ, ∀ z ∈ Metric.ball z₀ r,
      ‖iteratedFDeriv ℝ j (f k) z‖ ≤ B)
    (j : ℕ)
    (ih_unif : ∀ r' : ℝ, 0 < r' → r' < r →
      TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ j (f k) z)
        (iteratedFDeriv ℝ j g) atTop (Metric.closedBall z₀ r')) :
    DifferentiableOn ℝ (iteratedFDeriv ℝ j g) (Metric.ball z₀ r) ∧
      ContinuousOn (iteratedFDeriv ℝ (j + 1) g) (Metric.ball z₀ r) ∧
      ∀ r' : ℝ, 0 < r' → r' < r →
        TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ (j + 1) (f k) z)
          (iteratedFDeriv ℝ (j + 1) g) atTop (Metric.closedBall z₀ r') := by
  classical
  let W := ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ F) ℝ
  let _ : FiniteDimensional ℝ W := finiteDimensional_continuousMultilinearMap (F := F) (j + 1)
  let _ : ProperSpace W := FiniteDimensional.proper ℝ W
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ F) ℝ
  obtain ⟨B₁, hB₁⟩ := hbound (j + 1)
  obtain ⟨B₂, hB₂⟩ := hbound (j + 2)
  let M₁ : ℝ := max B₁ 0
  let M₂ : ℝ := max B₂ 0
  have hM₁ : ∀ k, ∀ z ∈ Metric.ball z₀ r, ‖iteratedFDeriv ℝ (j + 1) (f k) z‖ ≤ M₁ :=
    fun k z hz ↦ (hB₁ k z hz).trans (le_max_left _ _)
  have hM₂ : ∀ k, ∀ z ∈ Metric.ball z₀ r, ‖iteratedFDeriv ℝ (j + 2) (f k) z‖ ≤ M₂ :=
    fun k z hz ↦ (hB₂ k z hz).trans (le_max_left _ _)
  -- Helper on any intermediate radius r'' ∈ (0, r)
  have hball_step : ∀ r'' : ℝ, 0 < r'' → r'' < r →
      (∀ z ∈ Metric.ball z₀ r'', DifferentiableAt ℝ (iteratedFDeriv ℝ j g) z) ∧
      ContinuousOn (iteratedFDeriv ℝ (j + 1) g) (Metric.ball z₀ r'') ∧
      ∀ r' : ℝ, 0 < r' → r' < r'' →
        TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ (j + 1) (f k) z)
          (iteratedFDeriv ℝ (j + 1) g) atTop (Metric.closedBall z₀ r') := by
    intro r'' hr''_pos hr''_lt
    let K : Set F := Metric.closedBall z₀ r''
    have hK_sub : K ⊆ Metric.ball z₀ r := Metric.closedBall_subset_ball hr''_lt
    have hK_comp : IsCompact K := isCompact_closedBall z₀ r''
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
    have hK_conv : Convex ℝ K := convex_closedBall z₀ r''
    have hF_lip : ∀ k, ∀ x ∈ K, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ (j + 1) (f k) y - iteratedFDeriv ℝ (j + 1) (f k) x‖ ≤
          M₂ * ‖y - x‖ := by
      intro k x hx y hy
      refine hK_conv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z hz ↦ ?_) (fun z hz ↦ ?_) hx hy
      · exact (contDiffAt_iteratedFDeriv_of_contDiffOn_infty isOpen_ball (hcont k) (j + 1)
          (hK_sub hz)).1
      · rw [norm_fderiv_iteratedFDeriv]
        exact hM₂ k z (hK_sub hz)
    let u : ℕ → (K →ᵇ W) := fun k ↦
      BoundedContinuousFunction.mkOfCompact
        ⟨fun x : K ↦ iteratedFDeriv ℝ (j + 1) (f k) x.val,
          (continuousOn_iff_continuous_domRestrict.mp fun z hz ↦
            (contDiffAt_iteratedFDeriv_of_contDiffOn_infty isOpen_ball (hcont k) (j + 1)
              (hK_sub hz)).2.continuousWithinAt)⟩
    have hu_in_ball : ∀ k (x : K), u k x ∈ Metric.closedBall (0 : W) M₁ := by
      intro k x
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hM₁ k x.val (hK_sub x.property)
    have hu_eqcont : Equicontinuous (fun (g : Set.range u) ↦ (g.val : K → W)) := by
      refine equicontinuous_of_uniform_lipschitz _ (le_max_right B₂ 0) ?_
      rintro ⟨_, k, rfl⟩ x y
      change dist (iteratedFDeriv ℝ (j + 1) (f k) x.val) (iteratedFDeriv ℝ (j + 1) (f k) y.val) ≤
        M₂ * dist x.val y.val
      rw [dist_eq_norm, dist_eq_norm]
      exact hF_lip k y.val y.property x.val x.property
    have hS_comp : IsCompact (closure (Set.range u)) :=
      BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : W) M₁)
        (isCompact_closedBall 0 M₁) (Set.range u)
        (by rintro _ x ⟨k, rfl⟩; exact hu_in_ball k x) hu_eqcont
    -- Any convergent subsequence identifies its limit on ball z₀ r''
    have hsubseq_id : ∀ (φ : ℕ → ℕ) (H : K →ᵇ W), StrictMono φ →
        Tendsto (u ∘ φ) atTop (𝓝 H) →
        ∀ z (hz : z ∈ Metric.ball z₀ r''),
          HasFDerivAt (iteratedFDeriv ℝ j g) (e (H ⟨z, Metric.ball_subset_closedBall hz⟩)) z ∧
          iteratedFDeriv ℝ (j + 1) g z = H ⟨z, Metric.ball_subset_closedBall hz⟩ := by
      intro φ H hφ hH
      let Hext : F → W := fun z ↦ if hz : z ∈ K then H ⟨z, hz⟩ else 0
      have hH_unifW : TendstoUniformlyOn (fun m z ↦ iteratedFDeriv ℝ (j + 1) (f (φ m)) z)
          Hext atTop (Metric.ball z₀ r'') := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hH ε hε
        refine Filter.eventually_atTop.mpr ⟨N, fun m hm z hz ↦ ?_⟩
        have hzK : z ∈ K := Metric.ball_subset_closedBall hz
        have hdist : dist (H ⟨z, hzK⟩) (u (φ m) ⟨z, hzK⟩) < ε := by
          rw [dist_comm]
          exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (⟨z, hzK⟩ : K)) (hN m hm)
        have hHext_eq : Hext z = H ⟨z, hzK⟩ := by dsimp [Hext]; split_ifs; rfl
        rw [hHext_eq]
        exact hdist
      have hH_unif : TendstoUniformlyOn (fun m z ↦ e (iteratedFDeriv ℝ (j + 1) (f (φ m)) z))
          (fun z ↦ e (Hext z)) atTop (Metric.ball z₀ r'') :=
        e.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn hH_unifW
      have hderiv_seq : ∀ m, ∀ z ∈ Metric.ball z₀ r'',
          HasFDerivAt (iteratedFDeriv ℝ j (f (φ m)))
            (e (iteratedFDeriv ℝ (j + 1) (f (φ m)) z)) z := by
        intro m z hz
        have hdiff := (contDiffAt_iteratedFDeriv_of_contDiffOn_infty isOpen_ball (hcont (φ m)) j
          (hK_sub (Metric.ball_subset_closedBall hz))).1
        have hfeq : fderiv ℝ (iteratedFDeriv ℝ j (f (φ m))) z =
            e (iteratedFDeriv ℝ (j + 1) (f (φ m)) z) := by
          simpa only [e, Function.comp_apply] using congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ)
            (f := f (φ m)) (n := j)) z
        rw [← hfeq]
        exact hdiff.hasFDerivAt
      have hpt_j : ∀ z ∈ Metric.ball z₀ r'',
          Tendsto (fun m ↦ iteratedFDeriv ℝ j (f (φ m)) z) atTop
            (𝓝 (iteratedFDeriv ℝ j g z)) := by
        intro z hz
        have h := (ih_unif r'' hr''_pos hr''_lt).tendsto_at (Metric.ball_subset_closedBall hz)
        exact h.comp hφ.tendsto_atTop
      intro z hz
      have hhas : HasFDerivAt (iteratedFDeriv ℝ j g) (e (Hext z)) z :=
        hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hH_unif hderiv_seq hpt_j hz
      have hzK : z ∈ K := Metric.ball_subset_closedBall hz
      have hHext : Hext z = H ⟨z, hzK⟩ := by dsimp [Hext]; split_ifs; rfl
      rw [hHext] at hhas
      refine ⟨hhas, ?_⟩
      have hfeq : fderiv ℝ (iteratedFDeriv ℝ j g) z = e (H ⟨z, hzK⟩) := hhas.fderiv
      have hcomp := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := g) (n := j)) z
      simp only [Function.comp_apply] at hcomp
      rw [hcomp, hfeq]
      exact e.symm_apply_apply _
    -- Extract one convergent subsequence
    obtain ⟨H₀, -, φ₀, hφ₀_mono, hφ₀_tend⟩ :=
      hS_comp.tendsto_subseq (fun k ↦ subset_closure ⟨k, rfl⟩)
    have hH₀_id := hsubseq_id φ₀ H₀ hφ₀_mono hφ₀_tend
    -- Uniqueness of subsequential limit on K = closure (ball z₀ r'')
    have huniq : ∀ (φ : ℕ → ℕ) (H : K →ᵇ W), StrictMono φ →
        Tendsto (u ∘ φ) atTop (𝓝 H) → H = H₀ := by
      intro φ H hφ hH
      have hH_id := hsubseq_id φ H hφ hH
      refine BoundedContinuousFunction.ext fun ⟨z, hz⟩ ↦ ?_
      let Usub : Set K := ((↑) : K → F) ⁻¹' Metric.ball z₀ r''
      have hdense : Dense Usub := by
        intro ⟨w, hw⟩
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hwcl : w ∈ closure (Metric.ball z₀ r'') := by
          rwa [closure_ball z₀ hr''_pos.ne']
        obtain ⟨y, hyb, hyw⟩ := Metric.mem_closure_iff.mp hwcl ε hε
        exact ⟨⟨y, Metric.ball_subset_closedBall hyb⟩, hyb, by simpa [Subtype.dist_eq] using hyw⟩
      have heq_on : Set.EqOn (fun x : K ↦ H x) (fun x : K ↦ H₀ x) Usub := by
        rintro ⟨w, hw⟩ hwb
        have h1 := (hH_id w hwb).2
        have h2 := (hH₀_id w hwb).2
        exact h1.symm.trans h2
      exact congrFun (H.continuous.ext_on hdense H₀.continuous heq_on) ⟨z, hz⟩
    -- Full sequence converges to H₀ in K →ᵇ W
    have hu_tend : Tendsto u atTop (𝓝 H₀) :=
      tendsto_of_subseq_unique_in_compact (u := u) (S := closure (Set.range u)) hS_comp
        (fun k ↦ subset_closure (Set.mem_range_self k)) huniq
    refine ⟨fun z hz ↦ (hH₀_id z hz).1.differentiableAt, ?_, ?_⟩
    · -- ContinuousOn on ball z₀ r''
      intro z hz
      have heq : Set.EqOn (iteratedFDeriv ℝ (j + 1) g)
          (fun w ↦ if hw : w ∈ K then H₀ ⟨w, hw⟩ else 0) (Metric.ball z₀ r'') := by
        intro w hw
        have hwK : w ∈ K := Metric.ball_subset_closedBall hw
        dsimp only
        split_ifs
        exact (hH₀_id w hw).2
      have hcont_H₀ : ContinuousOn (fun w ↦ if hw : w ∈ K then H₀ ⟨w, hw⟩ else 0)
          (Metric.ball z₀ r'') := by
        have h1 : ContinuousOn (fun w : F ↦ if hw : w ∈ K then H₀ ⟨w, hw⟩ else 0) K := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hdom : K.domRestrict (fun w : F ↦ if hw : w ∈ K then H₀ ⟨w, hw⟩ else 0) = H₀ := by
            funext ⟨w, hw⟩
            simp only [Set.domRestrict_apply]
            split_ifs
            rfl
          rw [hdom]
          exact H₀.continuous
        exact h1.mono Metric.ball_subset_closedBall
      exact (hcont_H₀ z hz).congr heq (heq hz)
    · -- Uniform convergence on closedBall z₀ r' for r' < r''
      intro r' _ hr'_lt
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tend ε hε
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk z hz ↦ ?_⟩
      have hzb : z ∈ Metric.ball z₀ r'' := Metric.closedBall_subset_ball hr'_lt hz
      have hzK : z ∈ K := Metric.ball_subset_closedBall hzb
      rw [(hH₀_id z hzb).2, dist_comm]
      change dist (u k ⟨z, hzK⟩) (H₀ ⟨z, hzK⟩) < ε
      exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (⟨z, hzK⟩ : K)) (hN k hk)
  -- Assemble over all of ball z₀ r by choosing r'' = (r' + r) / 2
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hdist : dist z z₀ < r := Metric.mem_ball.mp hz
    let r'' : ℝ := (dist z z₀ + r) / 2
    have hr''_pos : 0 < r'' := by dsimp [r'']; linarith [dist_nonneg (x := z) (y := z₀)]
    have hr''_lt : r'' < r := by dsimp [r'']; linarith
    have hz'' : z ∈ Metric.ball z₀ r'' := by
      rw [Metric.mem_ball]; dsimp [r'']; linarith
    exact ((hball_step r'' hr''_pos hr''_lt).1 z hz'').differentiableWithinAt
  · intro z hz
    have hdist : dist z z₀ < r := Metric.mem_ball.mp hz
    let r'' : ℝ := (dist z z₀ + r) / 2
    have hr''_pos : 0 < r'' := by dsimp [r'']; linarith [dist_nonneg (x := z) (y := z₀)]
    have hr''_lt : r'' < r := by dsimp [r'']; linarith
    have hz'' : z ∈ Metric.ball z₀ r'' := by
      rw [Metric.mem_ball]; dsimp [r'']; linarith
    have hcont_at := ((hball_step r'' hr''_pos hr''_lt).2.1 z hz'').continuousAt
      (isOpen_ball.mem_nhds hz'')
    exact hcont_at.continuousWithinAt
  · intro r' hr'_pos hr'_lt
    let r'' : ℝ := (r' + r) / 2
    have hr''_pos : 0 < r'' := by dsimp [r'']; linarith
    have hr''_lt : r'' < r := by dsimp [r'']; linarith
    have hr'_lt'' : r' < r'' := by dsimp [r'']; linarith
    exact (hball_step r'' hr''_pos hr''_lt).2.2 r' hr'_pos hr'_lt''

/-- **Euclidean `C^∞` Arzelà–Ascoli convergence theorem on open balls.**
If a sequence `f k : F → ℝ` of `C^∞` functions on an open ball `Metric.ball z₀ r` in a
finite-dimensional real normed space converges pointwise on `Metric.ball z₀ r` to `g` and
satisfies uniform bounds on `‖iteratedFDeriv ℝ j (f k) z‖` for every order `j`, then `g` is
`C^∞` on `Metric.ball z₀ r` and `iteratedFDeriv ℝ j (f k)` converges uniformly to
`iteratedFDeriv ℝ j g` on every strictly smaller closed ball `Metric.closedBall z₀ r'`
(`0 < r' < r`). -/
theorem contDiffOn_infty_and_tendstoUniformlyOn_iteratedFDeriv_of_monotone
    {z₀ : F} {r : ℝ} (hr : 0 < r) {f : ℕ → F → ℝ} {g : F → ℝ}
    (hcont : ∀ k, ContDiffOn ℝ ∞ (f k) (Metric.ball z₀ r))
    (htend : ∀ z ∈ Metric.ball z₀ r, Tendsto (fun k ↦ f k z) atTop (𝓝 (g z)))
    (hbound : ∀ j : ℕ, ∃ B : ℝ, ∀ k : ℕ, ∀ z ∈ Metric.ball z₀ r,
      ‖iteratedFDeriv ℝ j (f k) z‖ ≤ B) :
    ContDiffOn ℝ ∞ g (Metric.ball z₀ r) ∧
      ∀ j : ℕ, ∀ r' : ℝ, 0 < r' → r' < r →
        TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ j (f k) z)
          (iteratedFDeriv ℝ j g) atTop (Metric.closedBall z₀ r') := by
  -- Base case j = 0: uniform convergence of f k → g on closed subballs
  have hbase_unif : ∀ r' : ℝ, 0 < r' → r' < r →
      TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ 0 (f k) z)
        (iteratedFDeriv ℝ 0 g) atTop (Metric.closedBall z₀ r') := by
    intro r' _ hr'_lt
    obtain ⟨B₁, hB₁⟩ := hbound 1
    let M₁ : ℝ := max B₁ 0
    have hK_sub : Metric.closedBall z₀ r' ⊆ Metric.ball z₀ r := Metric.closedBall_subset_ball hr'_lt
    have hlip : ∀ k, ∀ x ∈ Metric.closedBall z₀ r', ∀ y ∈ Metric.closedBall z₀ r',
        ‖f k y - f k x‖ ≤ M₁ * ‖y - x‖ := by
      intro k x hx y hy
      refine (convex_closedBall z₀ r').norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z hz ↦ ?_) (fun z hz ↦ ?_) hx hy
      · exact ((hcont k).contDiffAt (isOpen_ball.mem_nhds (hK_sub hz))).differentiableAt (by simp)
      · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact (hB₁ k z (hK_sub hz)).trans (le_max_left _ _)
    have hfg_unif : TendstoUniformlyOn f g atTop (Metric.closedBall z₀ r') :=
      tendstoUniformlyOn_of_pointwise_of_lipschitz (isCompact_closedBall z₀ r')
        (fun z hz ↦ htend z (hK_sub hz)) (le_max_right B₁ 0) hlip
    rw [Metric.tendstoUniformlyOn_iff] at hfg_unif ⊢
    intro ε hε
    filter_upwards [hfg_unif ε hε] with k hk z hz
    have h0 : ∀ u : F → ℝ, iteratedFDeriv ℝ 0 u z =
        (continuousMultilinearCurryFin0 ℝ F ℝ).symm (u z) := fun u ↦
      congrFun (iteratedFDeriv_zero_eq_comp (𝕜 := ℝ) (f := u)) z
    rw [h0 g, h0 (f k), LinearIsometryEquiv.dist_map]
    exact hk z hz
  have hbase_cont : ContinuousOn (iteratedFDeriv ℝ 0 g) (Metric.ball z₀ r) := by
    intro z hz
    have hdist : dist z z₀ < r := Metric.mem_ball.mp hz
    let r' : ℝ := (dist z z₀ + r) / 2
    have hr'_pos : 0 < r' := by dsimp [r']; linarith [dist_nonneg (x := z) (y := z₀)]
    have hr'_lt : r' < r := by dsimp [r']; linarith
    have hz' : z ∈ Metric.ball z₀ r' := by rw [Metric.mem_ball]; dsimp [r']; linarith
    have hcont_K : ContinuousOn (iteratedFDeriv ℝ 0 g) (Metric.closedBall z₀ r') :=
      (hbase_unif r' hr'_pos hr'_lt).continuousOn <|
        Filter.Frequently.of_forall fun k w hw ↦
          (contDiffAt_iteratedFDeriv_of_contDiffOn_infty isOpen_ball (hcont k) 0
            (Metric.closedBall_subset_ball hr'_lt hw)).2.continuousWithinAt
    exact (hcont_K z (Metric.ball_subset_closedBall hz')).continuousAt
      (isOpen_ball.mem_nhds hz' |> Filter.mem_of_superset <| Metric.ball_subset_closedBall)
      |>.continuousWithinAt
  -- Induction over all j : ℕ
  have hall : ∀ j : ℕ,
      ContinuousOn (iteratedFDeriv ℝ j g) (Metric.ball z₀ r) ∧
      ∀ r' : ℝ, 0 < r' → r' < r →
        TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ j (f k) z)
          (iteratedFDeriv ℝ j g) atTop (Metric.closedBall z₀ r') := by
    intro j
    induction j with
    | zero => exact ⟨hbase_cont, hbase_unif⟩
    | succ j ih =>
      have hstep := euclid_smooth_limit_step hr hcont hbound j ih.2
      exact ⟨hstep.2.1, hstep.2.2⟩
  have hdiff_all : ∀ j : ℕ, DifferentiableOn ℝ (iteratedFDeriv ℝ j g) (Metric.ball z₀ r) :=
    fun j ↦ (euclid_smooth_limit_step hr hcont hbound j (hall j).2).1
  refine ⟨?_, fun j ↦ (hall j).2⟩
  rw [contDiffOn_infty]
  intro m
  refine contDiffOn_of_continuousOn_differentiableOn (n := (m : ℕ∞)) ?_ ?_
  · intro j _
    exact ((hall j).1).congr (iteratedFDerivWithin_of_isOpen j isOpen_ball)
  · intro j _
    exact (hdiff_all j).congr (iteratedFDerivWithin_of_isOpen j isOpen_ball)

/-- **Monotone `iSup` corollary of the Euclidean `C^∞` convergence theorem.**
If `f k` is smooth on `Metric.ball z₀ r`, pointwise monotone in `k`, and has uniform bounds on
`‖iteratedFDeriv ℝ j (f k) z‖` for every order `j`, then `g z = ⨆ k, f k z` is `C^∞` on
`Metric.ball z₀ r` and `iteratedFDeriv ℝ j (f k) → iteratedFDeriv ℝ j g` uniformly on every
strictly smaller closed ball `Metric.closedBall z₀ r'` (`0 < r' < r`). -/
theorem contDiffOn_infty_and_tendstoUniformlyOn_iteratedFDeriv_of_ciSup
    {z₀ : F} {r : ℝ} (hr : 0 < r) {f : ℕ → F → ℝ}
    (hcont : ∀ k, ContDiffOn ℝ ∞ (f k) (Metric.ball z₀ r))
    (hmono : ∀ z ∈ Metric.ball z₀ r, Monotone (fun k ↦ f k z))
    (hbound : ∀ j : ℕ, ∃ B : ℝ, ∀ k : ℕ, ∀ z ∈ Metric.ball z₀ r,
      ‖iteratedFDeriv ℝ j (f k) z‖ ≤ B) :
    ContDiffOn ℝ ∞ (fun z ↦ ⨆ k, f k z) (Metric.ball z₀ r) ∧
      ∀ j : ℕ, ∀ r' : ℝ, 0 < r' → r' < r →
        TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ j (f k) z)
          (iteratedFDeriv ℝ j (fun z ↦ ⨆ k, f k z)) atTop (Metric.closedBall z₀ r') := by
  obtain ⟨B₀, hB₀⟩ := hbound 0
  refine contDiffOn_infty_and_tendstoUniformlyOn_iteratedFDeriv_of_monotone hr hcont ?_ hbound
  intro z hz
  refine tendsto_atTop_ciSup (hmono z hz) ⟨B₀, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h0 := hB₀ k z hz
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
  exact (le_abs_self _).trans h0

end EuclideanSmoothLimit

/-! ### Section 3: Coordinate divergence operator limit and spatial manifold theorem -/

section SpatialManifoldLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma matrixBilinearForm_basisFun_gradient_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι → ℝ) (i : ι) (w : EuclideanSpace ℝ ι) :
    matrixBilinearForm a (EuclideanSpace.basisFun ι ℝ i) (∇ u w) =
      ∑ j, a i j * fderiv ℝ u w (EuclideanSpace.single j 1) := by
  have hcoord : ∀ j, (∇ u w) j = fderiv ℝ u w (EuclideanSpace.single j 1) := fun j ↦ by
    rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, EuclideanSpace.basisFun_apply]
  rw [matrixBilinearForm_apply, EuclideanSpace.basisFun_apply]
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_eq_single i]
  · change (EuclideanSpace.single i (1 : ℝ)) i * _ = _
    simp only [PiLp.single_apply, ite_true, one_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoord j]
  · intro k _ hki
    have h0 : (EuclideanSpace.single i (1 : ℝ)) k = 0 := by simp [hki]
    change (EuclideanSpace.single i (1 : ℝ)) k * _ = 0
    rw [h0, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma divMatrixGradient_eq_double_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    {ξ₀ : EuclideanSpace ℝ ι}
    (ha : ∀ i j, DifferentiableAt ℝ (fun w ↦ a w i j) ξ₀)
    (hu : ContDiffAt ℝ 2 u ξ₀) :
    divMatrixGradient a u ξ₀ =
      ∑ i, ∑ j,
        (fderiv ℝ (fun w ↦ a w i j) ξ₀ (EuclideanSpace.single i 1) *
            iteratedFDeriv ℝ 1 u ξ₀ ![EuclideanSpace.single j 1] +
          a ξ₀ i j *
            iteratedFDeriv ℝ 2 u ξ₀ ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) := by
  rw [divMatrixGradient_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun w ↦ matrixBilinearForm (a w) (EuclideanSpace.basisFun ι ℝ i) (∇ u w)) =
      fun w ↦ ∑ j, a w i j * fderiv ℝ u w (EuclideanSpace.single j 1) :=
    funext fun w ↦ matrixBilinearForm_basisFun_gradient_eq (a w) u i w
  rw [hfun, EuclideanSpace.basisFun_apply]
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) ξ₀ :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hterm_diff : ∀ j, DifferentiableAt ℝ
      (fun w ↦ a w i j * fderiv ℝ u w (EuclideanSpace.single j 1)) ξ₀ :=
    fun j ↦ (ha i j).mul (hdu.clm_apply (differentiableAt_const _))
  have hsum_diff : DifferentiableAt ℝ
      (fun w ↦ ∑ j, a w i j * fderiv ℝ u w (EuclideanSpace.single j 1)) ξ₀ :=
    DifferentiableAt.fun_sum fun j _ ↦ hterm_diff j
  rw [hsum_diff.lineDeriv_eq_fderiv, fderiv_fun_sum fun j _ ↦ hterm_diff j,
    sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul := (ha i j).hasFDerivAt.fun_mul
    (hdu.clm_apply (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))).hasFDerivAt
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have h1 : fderiv ℝ u ξ₀ (EuclideanSpace.single j 1) =
      iteratedFDeriv ℝ 1 u ξ₀ ![EuclideanSpace.single j 1] := by
    rw [iteratedFDeriv_one_apply]; rfl
  have h2 : fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1)) ξ₀
      (EuclideanSpace.single i 1) =
      iteratedFDeriv ℝ 2 u ξ₀ ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    have hclm : HasFDerivAt
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ u)
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (fderiv ℝ (fderiv ℝ u) ξ₀)) ξ₀ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp ξ₀
        hdu.hasFDerivAt
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ u)
      ξ₀ (EuclideanSpace.single i 1) = _
    rw [hclm.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      iteratedFDeriv_two_apply]
    rfl
  rw [h1, h2]
  ring

private lemma tendsto_divMatrixGradient_of_tendsto_iteratedFDeriv {ι : Type*} [Fintype ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {u_seq : ℕ → EuclideanSpace ℝ ι → ℝ} {u_lim : EuclideanSpace ℝ ι → ℝ}
    {ξ₀ : EuclideanSpace ℝ ι}
    (ha : ∀ i j, DifferentiableAt ℝ (fun w ↦ a w i j) ξ₀)
    (hu_seq : ∀ k, ContDiffAt ℝ 2 (u_seq k) ξ₀)
    (hu_lim : ContDiffAt ℝ 2 u_lim ξ₀)
    (h1 : Tendsto (fun k ↦ iteratedFDeriv ℝ 1 (u_seq k) ξ₀) atTop
      (𝓝 (iteratedFDeriv ℝ 1 u_lim ξ₀)))
    (h2 : Tendsto (fun k ↦ iteratedFDeriv ℝ 2 (u_seq k) ξ₀) atTop
      (𝓝 (iteratedFDeriv ℝ 2 u_lim ξ₀))) :
    Tendsto (fun k ↦ divMatrixGradient a (u_seq k) ξ₀) atTop
      (𝓝 (divMatrixGradient a u_lim ξ₀)) := by
  classical
  simp_rw [divMatrixGradient_eq_double_sum ha (hu_seq _),
    divMatrixGradient_eq_double_sum ha hu_lim]
  refine tendsto_finset_sum' fun i _ ↦ tendsto_finset_sum' fun j _ ↦ ?_
  have ht1 : Tendsto (fun k ↦ iteratedFDeriv ℝ 1 (u_seq k) ξ₀ ![EuclideanSpace.single j 1]) atTop
      (𝓝 (iteratedFDeriv ℝ 1 u_lim ξ₀ ![EuclideanSpace.single j 1])) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ
      ![EuclideanSpace.single j 1]).continuous.tendsto _).comp h1
  have ht2 : Tendsto (fun k ↦ iteratedFDeriv ℝ 2 (u_seq k) ξ₀
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) atTop
      (𝓝 (iteratedFDeriv ℝ 2 u_lim ξ₀
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ ι) ℝ
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]).continuous.tendsto _).comp h2
  exact (ht1.const_mul _).add (ht2.const_mul _)

/-- **Manifold spatial `C^∞` and Laplace–Beltrami limit theorem under local chart bounds.**
If a sequence `f k : M → ℝ` on a smooth boundaryless Riemannian manifold converges pointwise to `g`
and, around every point `p : M`, eventually belongs to `C^∞` on a coordinate ball with uniform
bounds on all Euclidean chart derivatives `iteratedFDeriv ℝ j (f k ∘ hkCoordFromEuc I hdim p)`,
then `g` is globally `C^∞` and `laplaceBeltrami I (f k) x → laplaceBeltrami I g x` at every
point `x : M`. -/
theorem contMDiff_and_tendsto_laplaceBeltrami_of_chart_bounds {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {f : ℕ → M → ℝ} {g : M → ℝ}
    (htend : ∀ x : M, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)))
    (hlocal : ∀ p : M, ∃ r > 0,
      Metric.closedBall (hkCoordToEuc I hdim p p) r ⊆ hkCoordTarget I hdim p ∧
      ∃ k₀ : ℕ,
        (∀ k ≥ k₀, ContMDiffOn I 𝓘(ℝ) ∞ (f k)
          (hkCoordFromEuc I hdim p '' Metric.ball (hkCoordToEuc I hdim p p) r)) ∧
        ∀ j : ℕ, ∃ B : ℝ, ∀ k ≥ k₀,
          ∀ ξ ∈ Metric.closedBall (hkCoordToEuc I hdim p p) (r / 2),
            ‖iteratedFDeriv ℝ j (f k ∘ hkCoordFromEuc I hdim p) ξ‖ ≤ B) :
    ContMDiff I 𝓘(ℝ) ∞ g ∧
      ∀ x : M, Tendsto (fun k ↦ laplaceBeltrami I (f k) x) atTop (𝓝 (laplaceBeltrami I g x)) := by
  have hpoint : ∀ p : M, ContMDiffAt I 𝓘(ℝ) ∞ g p ∧
      Tendsto (fun k ↦ laplaceBeltrami I (f k) p) atTop (𝓝 (laplaceBeltrami I g p)) := by
    intro p
    obtain ⟨r, hr, hball_sub, k₀, hfk_smooth, hbound⟩ := hlocal p
    let ξ₀ := hkCoordToEuc I hdim p p
    let ρ : ℝ := r / 2
    have hρ : 0 < ρ := half_pos hr
    have hρ_le : ρ ≤ r := by dsimp [ρ]; linarith
    have hball_ρ_sub : Metric.ball ξ₀ ρ ⊆ hkCoordTarget I hdim p :=
      (Metric.ball_subset_ball hρ_le).trans (Metric.ball_subset_closedBall.trans hball_sub)
    let u_seq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun k ↦ f (k + k₀) ∘ hkCoordFromEuc I hdim p
    let u_lim : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := g ∘ hkCoordFromEuc I hdim p
    have hu_cont : ∀ k, ContDiffOn ℝ ∞ (u_seq k) (Metric.ball ξ₀ ρ) := by
      intro k
      refine contMDiffOn_iff_contDiffOn.mp ?_
      have hfrom : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞
          (hkCoordFromEuc I hdim p) (Metric.ball ξ₀ ρ) :=
        (contMDiffOn_hkCoordFromEuc hdim p).mono hball_ρ_sub
      exact (hfk_smooth (k + k₀) (Nat.le_add_left k₀ k)).comp hfrom
        (fun ξ hξ ↦ ⟨ξ, Metric.ball_subset_ball hρ_le hξ, rfl⟩)
    have hu_tend : ∀ ξ ∈ Metric.ball ξ₀ ρ, Tendsto (fun k ↦ u_seq k ξ) atTop (𝓝 (u_lim ξ)) :=
      fun ξ _ ↦ (htend (hkCoordFromEuc I hdim p ξ)).comp (tendsto_add_atTop_nat k₀)
    have hu_bound : ∀ j : ℕ, ∃ B : ℝ, ∀ k, ∀ ξ ∈ Metric.ball ξ₀ ρ,
        ‖iteratedFDeriv ℝ j (u_seq k) ξ‖ ≤ B := by
      intro j
      obtain ⟨B, hB⟩ := hbound j
      exact ⟨B, fun k ξ hξ ↦ hB (k +
        k₀) (Nat.le_add_left k₀ k) ξ (Metric.ball_subset_closedBall hξ)⟩
    obtain ⟨hu_lim_cd, hu_unif⟩ :=
      contDiffOn_infty_and_tendstoUniformlyOn_iteratedFDeriv_of_monotone hρ hu_cont hu_tend hu_bound
    have hp_src : p ∈ (chartAt H p).source := mem_chart_source H p
    have hUρ_open : IsOpen (hkCoordFromEuc I hdim p '' Metric.ball ξ₀ ρ) :=
      isOpen_hkCoordFromEuc_image hdim p isOpen_ball hball_ρ_sub
    have hp_Uρ : p ∈ hkCoordFromEuc I hdim p '' Metric.ball ξ₀ ρ :=
      ⟨ξ₀, Metric.mem_ball_self hρ, hkCoordFromEuc_hkCoordToEuc hdim hp_src⟩
    have hg_at : ContMDiffAt I 𝓘(ℝ) ∞ g p := by
      have hcomp : ContMDiffAt I 𝓘(ℝ) ∞ (u_lim ∘ hkCoordToEuc I hdim p) p := by
        have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) ∞ u_lim ξ₀ :=
          (contMDiffOn_iff_contDiffOn.mpr hu_lim_cd).contMDiffAt
            (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
        have h2 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (hkCoordToEuc I hdim p) p :=
          (contMDiffOn_hkCoordToEuc hdim p).contMDiffAt ((chartAt H p).open_source.mem_nhds hp_src)
        exact h1.comp p h2
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(chartAt H p).open_source.mem_nhds hp_src] with x hx
      simp only [u_lim, Function.comp_apply, hkCoordFromEuc_hkCoordToEuc hdim hx]
    refine ⟨hg_at, ?_⟩
    -- Pointwise convergence of laplaceBeltrami at p
    have hdiv_tend : Tendsto
        (fun k ↦ divMatrixGradient (hkChartDivMatrix I hdim p) (u_seq k) ξ₀) atTop
        (𝓝 (divMatrixGradient (hkChartDivMatrix I hdim p) u_lim ξ₀)) := by
      have hξ₀_tgt : ξ₀ ∈ hkCoordTarget I hdim p := hkCoordToEuc_mem_hkCoordTarget hdim hp_src
      have ha_diff : ∀ i j, DifferentiableAt ℝ (fun w ↦ hkChartDivMatrix I hdim p w i j) ξ₀ :=
        fun i j ↦ ((contDiffOn_hkChartDivMatrix_entry hdim p i j).contDiffAt
          ((isOpen_hkCoordTarget hdim p).mem_nhds hξ₀_tgt)).differentiableAt (by simp)
      have hu_seq_c2 : ∀ k, ContDiffAt ℝ 2 (u_seq k) ξ₀ := fun k ↦
        ((hu_cont k).of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
      have hu_lim_c2 : ContDiffAt ℝ 2 u_lim ξ₀ :=
        (hu_lim_cd.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
      have h1 := (hu_unif 1 (ρ / 2) (half_pos hρ) (half_lt_self hρ)).tendsto_at
        (Metric.mem_closedBall_self (le_of_lt (half_pos hρ)))
      have h2 := (hu_unif 2 (ρ / 2) (half_pos hρ) (half_lt_self hρ)).tendsto_at
        (Metric.mem_closedBall_self (le_of_lt (half_pos hρ)))
      exact tendsto_divMatrixGradient_of_tendsto_iteratedFDeriv ha_diff hu_seq_c2 hu_lim_c2 h1 h2
    have hρ_pos : 0 < chartVolumeDensity (I := I) p p := by
      have hpos := hkChartDensityCoord_pos (I := I) hdim p
        (hkCoordToEuc_mem_hkCoordTarget hdim hp_src)
      simpa only [hkChartDensityCoord_apply, hkCoordFromEuc_hkCoordToEuc hdim hp_src] using hpos
    have hlap_shift : Tendsto (fun k ↦ laplaceBeltrami I (f (k + k₀)) p) atTop
        (𝓝 (laplaceBeltrami I g p)) := by
      have hUr_open : IsOpen (hkCoordFromEuc I hdim p '' Metric.ball ξ₀ r) :=
        isOpen_hkCoordFromEuc_image hdim p isOpen_ball
          (Metric.ball_subset_closedBall.trans hball_sub)
      have hp_Ur : p ∈ hkCoordFromEuc I hdim p '' Metric.ball ξ₀ r :=
        ⟨ξ₀, Metric.mem_ball_self hr, hkCoordFromEuc_hkCoordToEuc hdim hp_src⟩
      have hmul_seq : ∀ k, chartVolumeDensity (I := I) p p * laplaceBeltrami I (f (k + k₀)) p =
          divMatrixGradient (hkChartDivMatrix I hdim p) (u_seq k) ξ₀ := fun k ↦
        hkChartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim p hp_src
          (((hfk_smooth (k + k₀) (Nat.le_add_left k₀ k)).of_le (by simp)).contMDiffAt
            (hUr_open.mem_nhds hp_Ur))
      have hmul_lim : chartVolumeDensity (I := I) p p * laplaceBeltrami I g p =
          divMatrixGradient (hkChartDivMatrix I hdim p) u_lim ξ₀ :=
        hkChartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim p hp_src
          (hg_at.of_le (by simp))
      have hdiv_tend' : Tendsto
          (fun k ↦ (chartVolumeDensity (I := I) p p)⁻¹ *
            divMatrixGradient (hkChartDivMatrix I hdim p) (u_seq k) ξ₀) atTop
          (𝓝 ((chartVolumeDensity (I := I) p p)⁻¹ *
            divMatrixGradient (hkChartDivMatrix I hdim p) u_lim ξ₀)) :=
        hdiv_tend.const_mul _
      simpa only [← hmul_seq, ← hmul_lim, inv_mul_cancel_left₀ hρ_pos.ne'] using hdiv_tend'
    exact (tendsto_add_atTop_iff_nat k₀).mp hlap_shift
  exact ⟨fun p ↦ (hpoint p).1, fun p ↦ (hpoint p).2⟩

end SpatialManifoldLimit

/-! ### Section 4: Space-time heat-kernel `C^∞` and heat-equation limit theorem -/

section SpaceTimeManifoldLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma slice_time_deriv_eq_iteratedFDeriv_one {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {u : W × ℝ → ℝ} {w₀ : W} {t₀ : ℝ}
    (hu : DifferentiableAt ℝ u (w₀, t₀)) :
    deriv (fun s ↦ u (w₀, s)) t₀ = iteratedFDeriv ℝ 1 u (w₀, t₀) ![((0 : W), (1 : ℝ))] := by
  have hι : HasDerivAt (fun s : ℝ ↦ (w₀, s)) ((0 : W), (1 : ℝ)) t₀ :=
    (hasDerivAt_const t₀ w₀).prodMk (hasDerivAt_id t₀)
  have hcomp : HasDerivAt (fun s : ℝ ↦ u (w₀, s)) (fderiv ℝ u (w₀, t₀) ((0 : W), (1 : ℝ))) t₀ :=
    hu.hasFDerivAt.comp_hasDerivAt t₀ hι
  rw [hcomp.deriv, iteratedFDeriv_one_apply]
  rfl

private lemma slice_spatial_iteratedFDeriv_one {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {u : (V₁ × V₂) × ℝ → ℝ} {ξ₀ : V₁} {η₀ : V₂} {t₀ : ℝ}
    (hu : DifferentiableAt ℝ u ((ξ₀, η₀), t₀)) (v : V₁) :
    iteratedFDeriv ℝ 1 (fun ξ ↦ u ((ξ, η₀), t₀)) ξ₀ ![v] =
      iteratedFDeriv ℝ 1 u ((ξ₀, η₀), t₀) ![((v, (0 : V₂)), (0 : ℝ))] := by
  let L : V₁ →L[ℝ] (V₁ × V₂) × ℝ :=
    ((ContinuousLinearMap.id ℝ V₁).prod 0).prod 0
  have hι : HasFDerivAt (fun ξ : V₁ ↦ ((ξ, η₀), t₀)) L ξ₀ :=
    ((hasFDerivAt_id ξ₀).prodMk (hasFDerivAt_const η₀ ξ₀)).prodMk (hasFDerivAt_const t₀ ξ₀)
  have hcomp := hu.hasFDerivAt.comp ξ₀ hι
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
  change fderiv ℝ (u ∘ fun ξ : V₁ ↦ ((ξ, η₀), t₀)) ξ₀ v = _
  rw [hcomp.fderiv]
  rfl

private lemma slice_spatial_iteratedFDeriv_two {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {u : (V₁ × V₂) × ℝ → ℝ} {ξ₀ : V₁} {η₀ : V₂} {t₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u ((ξ₀, η₀), t₀)) (w v : V₁) :
    iteratedFDeriv ℝ 2 (fun ξ ↦ u ((ξ, η₀), t₀)) ξ₀ ![w, v] =
      iteratedFDeriv ℝ 2 u ((ξ₀, η₀), t₀)
        ![((w, (0 : V₂)), (0 : ℝ)), ((v, (0 : V₂)), (0 : ℝ))] := by
  let L : V₁ →L[ℝ] (V₁ × V₂) × ℝ :=
    ((ContinuousLinearMap.id ℝ V₁).prod 0).prod 0
  let ι : V₁ → (V₁ × V₂) × ℝ := fun ξ ↦ ((ξ, η₀), t₀)
  have hι_cd : ContDiff ℝ 2 ι :=
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
  have hι_fd : ∀ ξ, HasFDerivAt ι L ξ := fun ξ ↦
    ((hasFDerivAt_id ξ).prodMk (hasFDerivAt_const η₀ ξ)).prodMk (hasFDerivAt_const t₀ ξ)
  have hu_ev : ∀ᶠ q in 𝓝 (ι ξ₀), DifferentiableAt ℝ u q :=
    (hu.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt two_ne_zero
  have hfeq_ev : (fun ξ ↦ fderiv ℝ (u ∘ ι) ξ) =ᶠ[𝓝 ξ₀]
      fun ξ ↦ (fderiv ℝ u (ι ξ)).comp L := by
    filter_upwards [hι_cd.continuous.continuousAt.preimage_mem_nhds hu_ev] with ξ hξ
    exact (hξ.hasFDerivAt.comp ξ (hι_fd ξ)).fderiv
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) (ι ξ₀) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp_fd : HasFDerivAt (fun ξ ↦ (fderiv ℝ u (ι ξ)).comp L)
      ((ContinuousLinearMap.compL ℝ V₁ ((V₁ × V₂) × ℝ) ℝ).flip L |>.comp
        ((fderiv ℝ (fderiv ℝ u) (ι ξ₀)).comp L)) ξ₀ := by
    have h1 := hdu.hasFDerivAt.comp ξ₀ (hι_fd ξ₀)
    exact ((ContinuousLinearMap.compL ℝ V₁ ((V₁ × V₂) × ℝ) ℝ).flip L).hasFDerivAt.comp ξ₀ h1
  have hfd2 : fderiv ℝ (fderiv ℝ (u ∘ ι)) ξ₀ =
      ((ContinuousLinearMap.compL ℝ V₁ ((V₁ × V₂) × ℝ) ℝ).flip L).comp
        ((fderiv ℝ (fderiv ℝ u) (ι ξ₀)).comp L) := by
    rw [hfeq_ev.fderiv_eq, hcomp_fd.fderiv]
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (u ∘ ι)) ξ₀ w v = _
  rw [hfd2]
  rfl

/-- **Manifold space-time `C^∞` and heat-equation limit theorem under local chart bounds.**
If a sequence `p_seq k : M → M → ℝ → ℝ` on `(M × M) × (0, ∞)` converges pointwise to `p_lim`
and, around every `(x₀, y₀, t₀)` with `0 < t₀`, eventually belongs to `C^∞` on a product
coordinate neighborhood with uniform bounds on all Euclidean chart derivatives
`iteratedFDeriv ℝ j`, then `p_lim` is jointly `C^∞` on `(M × M) × (0, ∞)` and both `∂_t` and the
spatial `laplaceBeltrami` converge pointwise on `(M × M) × (0, ∞)`. -/
theorem contMDiffOn_and_tendsto_heat_eq_of_chart_bounds {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1)
    {p_seq : ℕ → M → M → ℝ → ℝ} {p_lim : M → M → ℝ → ℝ}
    (htend : ∀ x y t, 0 < t → Tendsto (fun k ↦ p_seq k x y t) atTop (𝓝 (p_lim x y t)))
    (hlocal : ∀ x₀ y₀ : M, ∀ t₀ : ℝ, 0 < t₀ →
      ∃ r > 0, ∃ δ > 0, δ < t₀ ∧
        Metric.closedBall (hkCoordToEuc I hdim x₀ x₀) r ⊆ hkCoordTarget I hdim x₀ ∧
        Metric.closedBall (hkCoordToEuc I hdim y₀ y₀) r ⊆ hkCoordTarget I hdim y₀ ∧
        ∃ k₀ : ℕ,
          (∀ k ≥ k₀, ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
            (fun q : (M × M) × ℝ ↦ p_seq k q.1.1 q.1.2 q.2)
            (((hkCoordFromEuc I hdim x₀ '' Metric.ball (hkCoordToEuc I hdim x₀ x₀) r) ×ˢ
              (hkCoordFromEuc I hdim y₀ '' Metric.ball (hkCoordToEuc I hdim y₀ y₀) r)) ×ˢ
              Set.Ioo (t₀ - δ) (t₀ + δ))) ∧
          ∀ j : ℕ, ∃ B : ℝ, ∀ k ≥ k₀,
            ∀ z ∈ Metric.closedBall
              ((hkCoordToEuc I hdim x₀ x₀, hkCoordToEuc I hdim y₀ y₀), t₀)
              (min (r / 2) (δ / 2)),
              ‖iteratedFDeriv ℝ j
                (fun q : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦
                  p_seq k (hkCoordFromEuc I hdim x₀ q.1.1) (hkCoordFromEuc I hdim y₀ q.1.2) q.2)
                z‖ ≤ B) :
    ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun q : (M × M) × ℝ ↦ p_lim q.1.1 q.1.2 q.2)
        ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioi (0 : ℝ)) ∧
      (∀ x y t, 0 < t →
        Tendsto (fun k ↦ deriv (fun s ↦ p_seq k x y s) t) atTop
          (𝓝 (deriv (fun s ↦ p_lim x y s) t))) ∧
      (∀ x y t, 0 < t →
        Tendsto (fun k ↦ laplaceBeltrami I (fun z ↦ p_seq k z y t) x) atTop
          (𝓝 (laplaceBeltrami I (fun z ↦ p_lim z y t) x))) := by
  let Euc := EuclideanSpace ℝ (Fin (n + 1))
  have hpoint : ∀ x₀ y₀ : M, ∀ t₀ : ℝ, 0 < t₀ →
      ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun q : (M × M) × ℝ ↦ p_lim q.1.1 q.1.2 q.2) ((x₀, y₀), t₀) ∧
      Tendsto (fun k ↦ deriv (fun s ↦ p_seq k x₀ y₀ s) t₀) atTop
        (𝓝 (deriv (fun s ↦ p_lim x₀ y₀ s) t₀)) ∧
      Tendsto (fun k ↦ laplaceBeltrami I (fun z ↦ p_seq k z y₀ t₀) x₀) atTop
        (𝓝 (laplaceBeltrami I (fun z ↦ p_lim z y₀ t₀) x₀)) := by
    intro x₀ y₀ t₀ ht₀
    obtain ⟨r, hr, δ, hδ, hδ_lt, hbx, hby, k₀, hsmooth, hbound⟩ := hlocal x₀ y₀ t₀ ht₀
    let ξ₀ : Euc := hkCoordToEuc I hdim x₀ x₀
    let η₀ : Euc := hkCoordToEuc I hdim y₀ y₀
    let z₀ : (Euc × Euc) × ℝ := ((ξ₀, η₀), t₀)
    let ρ : ℝ := min (r / 2) (δ / 2)
    have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hδ)
    have hρ_r : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hρ_δ : ρ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hq_mem : ∀ q ∈ Metric.ball z₀ ρ,
        q.1.1 ∈ Metric.ball ξ₀ r ∧ q.1.2 ∈ Metric.ball η₀ r ∧ q.2 ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := by
      intro q hq
      have hq' : dist q z₀ < ρ := Metric.mem_ball.mp hq
      have h1 : dist q.1 (ξ₀, η₀) < ρ := lt_of_le_of_lt (le_max_left _ _) hq'
      have h11 : dist q.1.1 ξ₀ < r := (lt_of_le_of_lt (le_max_left _ _) h1).trans hρ_r
      have h12 : dist q.1.2 η₀ < r := (lt_of_le_of_lt (le_max_right _ _) h1).trans hρ_r
      have h2 : dist q.2 t₀ < δ := (lt_of_le_of_lt (le_max_right _ _) hq').trans hρ_δ
      rw [Real.dist_eq, abs_lt] at h2
      exact ⟨Metric.mem_ball.mpr h11, Metric.mem_ball.mpr h12, by linarith, by linarith⟩
    let u_seq : ℕ → (Euc × Euc) × ℝ → ℝ := fun k q ↦
      p_seq (k + k₀) (hkCoordFromEuc I hdim x₀ q.1.1) (hkCoordFromEuc I hdim y₀ q.1.2) q.2
    let u_lim : (Euc × Euc) × ℝ → ℝ := fun q ↦
      p_lim (hkCoordFromEuc I hdim x₀ q.1.1) (hkCoordFromEuc I hdim y₀ q.1.2) q.2
    let Ψ : (Euc × Euc) × ℝ → (M × M) × ℝ := fun q ↦
      ((hkCoordFromEuc I hdim x₀ q.1.1, hkCoordFromEuc I hdim y₀ q.1.2), q.2)
    have hΨ_smooth : ContMDiffOn 𝓘(ℝ, (Euc × Euc) × ℝ) ((I.prod I).prod 𝓘(ℝ)) ∞ Ψ
        (Metric.ball z₀ ρ) := by
      have hf1 : ContMDiffOn 𝓘(ℝ, (Euc × Euc) × ℝ) I ∞
          (fun q : (Euc × Euc) × ℝ ↦ hkCoordFromEuc I hdim x₀ q.1.1) (Metric.ball z₀ ρ) :=
        (contMDiffOn_hkCoordFromEuc hdim x₀).comp
          ((contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn)
          (fun q hq ↦ hbx (Metric.ball_subset_closedBall (hq_mem q hq).1))
      have hf2 : ContMDiffOn 𝓘(ℝ, (Euc × Euc) × ℝ) I ∞
          (fun q : (Euc × Euc) × ℝ ↦ hkCoordFromEuc I hdim y₀ q.1.2) (Metric.ball z₀ ρ) :=
        (contMDiffOn_hkCoordFromEuc hdim y₀).comp
          ((contDiff_snd.comp contDiff_fst).contMDiff.contMDiffOn)
          (fun q hq ↦ hby (Metric.ball_subset_closedBall (hq_mem q hq).2.1))
      have hf3 : ContMDiffOn 𝓘(ℝ, (Euc × Euc) × ℝ) 𝓘(ℝ) ∞
          (fun q : (Euc × Euc) × ℝ ↦ q.2) (Metric.ball z₀ ρ) :=
        contDiff_snd.contMDiff.contMDiffOn
      exact (hf1.prodMk hf2).prodMk hf3
    have hu_cont : ∀ k, ContDiffOn ℝ ∞ (u_seq k) (Metric.ball z₀ ρ) := by
      intro k
      refine contMDiffOn_iff_contDiffOn.mp ?_
      exact (hsmooth (k + k₀) (Nat.le_add_left k₀ k)).comp hΨ_smooth fun q hq ↦ by
        obtain ⟨h1, h2, h3⟩ := hq_mem q hq
        exact ⟨⟨⟨q.1.1, h1, rfl⟩, ⟨q.1.2, h2, rfl⟩⟩, h3⟩
    have hu_tend : ∀ q ∈ Metric.ball z₀ ρ, Tendsto (fun k ↦ u_seq k q) atTop (𝓝 (u_lim q)) := by
      intro q hq
      have hq2 : 0 < q.2 := by linarith [(hq_mem q hq).2.2.1]
      exact (htend _ _ q.2 hq2).comp (tendsto_add_atTop_nat k₀)
    have hu_bound : ∀ j : ℕ, ∃ B : ℝ, ∀ k, ∀ q ∈ Metric.ball z₀ ρ,
        ‖iteratedFDeriv ℝ j (u_seq k) q‖ ≤ B := by
      intro j
      obtain ⟨B, hB⟩ := hbound j
      exact ⟨B, fun k q hq ↦ hB (k +
        k₀) (Nat.le_add_left k₀ k) q (Metric.ball_subset_closedBall hq)⟩
    obtain ⟨hu_lim_cd, hu_unif⟩ :=
      contDiffOn_infty_and_tendstoUniformlyOn_iteratedFDeriv_of_monotone hρ hu_cont hu_tend hu_bound
    have hx₀_src : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hy₀_src : y₀ ∈ (chartAt H y₀).source := mem_chart_source H y₀
    -- 1. Joint space-time C^∞ regularity at ((x₀, y₀), t₀)
    have hp_lim_at : ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun q : (M × M) × ℝ ↦ p_lim q.1.1 q.1.2 q.2) ((x₀, y₀), t₀) := by
      let Φ : (M × M) × ℝ → (Euc × Euc) × ℝ := fun q ↦
        ((hkCoordToEuc I hdim x₀ q.1.1, hkCoordToEuc I hdim y₀ q.1.2), q.2)
      have hΦ_at : ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ, (Euc × Euc) × ℝ) ∞ Φ ((x₀, y₀), t₀) := by
        have h1 : ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ, Euc) ∞
            (fun q : (M × M) × ℝ ↦ hkCoordToEuc I hdim x₀ q.1.1) ((x₀, y₀), t₀) :=
          ((contMDiffOn_hkCoordToEuc hdim x₀).contMDiffAt
            ((chartAt H x₀).open_source.mem_nhds hx₀_src)).comp ((x₀, y₀), t₀)
            (contMDiffAt_fst.comp ((x₀, y₀), t₀) contMDiffAt_fst)
        have h2 : ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ, Euc) ∞
            (fun q : (M × M) × ℝ ↦ hkCoordToEuc I hdim y₀ q.1.2) ((x₀, y₀), t₀) :=
          ((contMDiffOn_hkCoordToEuc hdim y₀).contMDiffAt
            ((chartAt H y₀).open_source.mem_nhds hy₀_src)).comp ((x₀, y₀), t₀)
            (contMDiffAt_snd.comp ((x₀, y₀), t₀) contMDiffAt_fst)
        have h3 : ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
            (fun q : (M × M) × ℝ ↦ q.2) ((x₀, y₀), t₀) := contMDiffAt_snd
        exact (contMDiffAt_prod_module_iff (f := Φ)).mpr
          ⟨(contMDiffAt_prod_module_iff (f := Prod.fst ∘ Φ)).mpr ⟨h1, h2⟩, h3⟩
      have hu_at : ContMDiffAt 𝓘(ℝ, (Euc × Euc) × ℝ) 𝓘(ℝ) ∞ u_lim z₀ :=
        (contMDiffOn_iff_contDiffOn.mpr hu_lim_cd).contMDiffAt
          (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
      have hcomp : ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (u_lim ∘ Φ) ((x₀, y₀), t₀) :=
        hu_at.comp ((x₀, y₀), t₀) hΦ_at
      refine hcomp.congr_of_eventuallyEq ?_
      have hnhds : (((chartAt H x₀).source ×ˢ (chartAt H y₀).source) ×ˢ Set.univ) ∈
          𝓝 ((x₀, y₀), t₀) :=
        (((chartAt H x₀).open_source.prod (chartAt H y₀).open_source).prod isOpen_univ).mem_nhds
          ⟨⟨hx₀_src, hy₀_src⟩, trivial⟩
      filter_upwards [hnhds] with q hq
      simp only [u_lim, Φ, Function.comp_apply, hkCoordFromEuc_hkCoordToEuc hdim hq.1.1,
        hkCoordFromEuc_hkCoordToEuc hdim hq.1.2]
    have h1_z₀ := (hu_unif 1 (ρ / 2) (half_pos hρ) (half_lt_self hρ)).tendsto_at
      (Metric.mem_closedBall_self (le_of_lt (half_pos hρ)))
    have h2_z₀ := (hu_unif 2 (ρ / 2) (half_pos hρ) (half_lt_self hρ)).tendsto_at
      (Metric.mem_closedBall_self (le_of_lt (half_pos hρ)))
    have hu_seq_c2 : ∀ k, ContDiffAt ℝ 2 (u_seq k) z₀ := fun k ↦
      ((hu_cont k).of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
    have hu_lim_c2 : ContDiffAt ℝ 2 u_lim z₀ :=
      (hu_lim_cd.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
    -- 2. Convergence of time derivative ∂_t at (x₀, y₀, t₀)
    have hdt_tend : Tendsto (fun k ↦ deriv (fun s ↦ p_seq k x₀ y₀ s) t₀) atTop
        (𝓝 (deriv (fun s ↦ p_lim x₀ y₀ s) t₀)) := by
      have hdt_shift : Tendsto (fun k ↦ deriv (fun s ↦ p_seq (k + k₀) x₀ y₀ s) t₀) atTop
          (𝓝 (deriv (fun s ↦ p_lim x₀ y₀ s) t₀)) := by
        have hseq_eq : ∀ k, deriv (fun s ↦ p_seq (k + k₀) x₀ y₀ s) t₀ =
            iteratedFDeriv ℝ 1 (u_seq k) z₀ ![((0 : Euc × Euc), (1 : ℝ))] := by
          intro k
          have hfun : (fun s ↦ p_seq (k + k₀) x₀ y₀ s) = fun s ↦ u_seq k ((ξ₀, η₀), s) := by
            ext s
            simp only [u_seq, ξ₀, η₀, hkCoordFromEuc_hkCoordToEuc hdim hx₀_src,
              hkCoordFromEuc_hkCoordToEuc hdim hy₀_src]
          rw [hfun]
          exact slice_time_deriv_eq_iteratedFDeriv_one
            ((hu_seq_c2 k).differentiableAt two_ne_zero)
        have hlim_eq : deriv (fun s ↦ p_lim x₀ y₀ s) t₀ =
            iteratedFDeriv ℝ 1 u_lim z₀ ![((0 : Euc × Euc), (1 : ℝ))] := by
          have hfun : (fun s ↦ p_lim x₀ y₀ s) = fun s ↦ u_lim ((ξ₀, η₀), s) := by
            ext s
            simp only [u_lim, ξ₀, η₀, hkCoordFromEuc_hkCoordToEuc hdim hx₀_src,
              hkCoordFromEuc_hkCoordToEuc hdim hy₀_src]
          rw [hfun]
          exact slice_time_deriv_eq_iteratedFDeriv_one (hu_lim_c2.differentiableAt two_ne_zero)
        simp_rw [hseq_eq, hlim_eq]
        exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ (Euc × Euc) × ℝ) ℝ
          ![((0 : Euc × Euc), (1 : ℝ))]).continuous.tendsto _).comp h1_z₀
      exact (tendsto_add_atTop_iff_nat k₀).mp hdt_shift
    -- 3. Convergence of spatial laplaceBeltrami at (x₀, y₀, t₀)
    have hlap_tend : Tendsto (fun k ↦ laplaceBeltrami I (fun z ↦ p_seq k z y₀ t₀) x₀) atTop
        (𝓝 (laplaceBeltrami I (fun z ↦ p_lim z y₀ t₀) x₀)) := by
      let v_seq : ℕ → Euc → ℝ := fun k ξ ↦ u_seq k ((ξ, η₀), t₀)
      let v_lim : Euc → ℝ := fun ξ ↦ u_lim ((ξ, η₀), t₀)
      have hv_seq_eq : ∀ k, v_seq k =
        (fun z ↦ p_seq (k + k₀) z y₀ t₀) ∘ hkCoordFromEuc I hdim x₀ := by
        intro k; ext ξ
        simp only [v_seq, u_seq, Function.comp_apply, η₀, hkCoordFromEuc_hkCoordToEuc hdim hy₀_src]
      have hv_lim_eq : v_lim = (fun z ↦ p_lim z y₀ t₀) ∘ hkCoordFromEuc I hdim x₀ := by
        ext ξ
        simp only [v_lim, u_lim, Function.comp_apply, η₀, hkCoordFromEuc_hkCoordToEuc hdim hy₀_src]
      have hι_cd : ContDiff ℝ 2 (fun ξ : Euc ↦ ((ξ, η₀), t₀)) :=
        (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
      have hv_seq_c2 : ∀ k, ContDiffAt ℝ 2 (v_seq k) ξ₀ := fun k ↦ by
        change ContDiffAt ℝ 2 (u_seq k ∘ fun ξ : Euc ↦ ((ξ, η₀), t₀)) ξ₀
        exact (hu_seq_c2 k).comp ξ₀ hι_cd.contDiffAt
      have hv_lim_c2 : ContDiffAt ℝ 2 v_lim ξ₀ := by
        change ContDiffAt ℝ 2 (u_lim ∘ fun ξ : Euc ↦ ((ξ, η₀), t₀)) ξ₀
        exact hu_lim_c2.comp ξ₀ hι_cd.contDiffAt
      have hξ₀_tgt : ξ₀ ∈ hkCoordTarget I hdim x₀ := hkCoordToEuc_mem_hkCoordTarget hdim hx₀_src
      have ha_diff : ∀ i j, DifferentiableAt ℝ (fun w ↦ hkChartDivMatrix I hdim x₀ w i j) ξ₀ :=
        fun i j ↦ ((contDiffOn_hkChartDivMatrix_entry hdim x₀ i j).contDiffAt
          ((isOpen_hkCoordTarget hdim x₀).mem_nhds hξ₀_tgt)).differentiableAt (by simp)
      have hdiv_tend : Tendsto
          (fun k ↦ divMatrixGradient (hkChartDivMatrix I hdim x₀) (v_seq k) ξ₀) atTop
          (𝓝 (divMatrixGradient (hkChartDivMatrix I hdim x₀) v_lim ξ₀)) := by
        simp_rw [divMatrixGradient_eq_double_sum ha_diff (hv_seq_c2 _),
          divMatrixGradient_eq_double_sum ha_diff hv_lim_c2]
        refine tendsto_finset_sum' fun i _ ↦ tendsto_finset_sum' fun j _ ↦ ?_
        have h1_eq_seq : ∀ k, iteratedFDeriv ℝ 1 (v_seq k) ξ₀ ![EuclideanSpace.single j 1] =
            iteratedFDeriv ℝ 1 (u_seq k) z₀ ![((EuclideanSpace.single j 1, (0 : Euc)), (0 : ℝ))] :=
          fun k ↦ slice_spatial_iteratedFDeriv_one ((hu_seq_c2 k).differentiableAt two_ne_zero) _
        have h1_eq_lim : iteratedFDeriv ℝ 1 v_lim ξ₀ ![EuclideanSpace.single j 1] =
            iteratedFDeriv ℝ 1 u_lim z₀ ![((EuclideanSpace.single j 1, (0 : Euc)), (0 : ℝ))] :=
          slice_spatial_iteratedFDeriv_one (hu_lim_c2.differentiableAt two_ne_zero) _
        have h2_eq_seq : ∀ k, iteratedFDeriv ℝ 2 (v_seq k) ξ₀
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
            iteratedFDeriv ℝ 2 (u_seq k) z₀
              ![((EuclideanSpace.single i 1, (0 : Euc)), (0 : ℝ)),
                ((EuclideanSpace.single j 1, (0 : Euc)), (0 : ℝ))] :=
          fun k ↦ slice_spatial_iteratedFDeriv_two (hu_seq_c2 k) _ _
        have h2_eq_lim : iteratedFDeriv ℝ 2 v_lim ξ₀
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
            iteratedFDeriv ℝ 2 u_lim z₀
              ![((EuclideanSpace.single i 1, (0 : Euc)), (0 : ℝ)),
                ((EuclideanSpace.single j 1, (0 : Euc)), (0 : ℝ))] :=
          slice_spatial_iteratedFDeriv_two hu_lim_c2 _ _
        simp_rw [h1_eq_seq, h1_eq_lim, h2_eq_seq, h2_eq_lim]
        have ht1 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ (Euc × Euc) × ℝ) ℝ
          ![((EuclideanSpace.single j 1, (0 : Euc)), (0 : ℝ))]).continuous.tendsto _).comp h1_z₀
        have ht2 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ (Euc × Euc) × ℝ) ℝ
          ![((EuclideanSpace.single i 1, (0 : Euc)), (0 : ℝ)),
            ((EuclideanSpace.single j 1, (0 : Euc)), (0 : ℝ))]).continuous.tendsto _).comp h2_z₀
        exact (ht1.const_mul _).add (ht2.const_mul _)
      have hρ_pos : 0 < chartVolumeDensity (I := I) x₀ x₀ := by
        have hpos := hkChartDensityCoord_pos hdim x₀ hξ₀_tgt
        simpa only [hkChartDensityCoord_apply, ξ₀,
          hkCoordFromEuc_hkCoordToEuc hdim hx₀_src] using hpos
      have hUx_open : IsOpen (hkCoordFromEuc I hdim x₀ '' Metric.ball ξ₀ r) :=
        isOpen_hkCoordFromEuc_image hdim x₀ isOpen_ball (Metric.ball_subset_closedBall.trans hbx)
      have hUy_open : IsOpen (hkCoordFromEuc I hdim y₀ '' Metric.ball η₀ r) :=
        isOpen_hkCoordFromEuc_image hdim y₀ isOpen_ball (Metric.ball_subset_closedBall.trans hby)
      have hU_mem : ((x₀, y₀), t₀) ∈
          ((hkCoordFromEuc I hdim x₀ '' Metric.ball ξ₀ r) ×ˢ
            (hkCoordFromEuc I hdim y₀ '' Metric.ball η₀ r)) ×ˢ Set.Ioo (t₀ - δ) (t₀ + δ) :=
        ⟨⟨⟨ξ₀, Metric.mem_ball_self hr, hkCoordFromEuc_hkCoordToEuc hdim hx₀_src⟩,
          ⟨η₀, Metric.mem_ball_self hr, hkCoordFromEuc_hkCoordToEuc hdim hy₀_src⟩⟩,
          ⟨by linarith, by linarith⟩⟩
      have hU_open : IsOpen
          (((hkCoordFromEuc I hdim x₀ '' Metric.ball ξ₀ r) ×ˢ
            (hkCoordFromEuc I hdim y₀ '' Metric.ball η₀ r)) ×ˢ Set.Ioo (t₀ - δ) (t₀ + δ)) :=
        (hUx_open.prod hUy_open).prod isOpen_Ioo
      have hslice_m : ContMDiffAt I ((I.prod I).prod 𝓘(ℝ)) ∞
          (fun z : M ↦ ((z, y₀), t₀)) x₀ :=
        (contMDiffAt_id.prodMk contMDiffAt_const).prodMk contMDiffAt_const
      have h2_le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
      have hmul_seq : ∀ k,
          chartVolumeDensity (I :=
            I) x₀ x₀ * laplaceBeltrami I (fun z ↦ p_seq (k + k₀) z y₀ t₀) x₀ =
            divMatrixGradient (hkChartDivMatrix I hdim x₀) (v_seq k) ξ₀ := by
        intro k
        rw [hv_seq_eq k]
        refine hkChartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim x₀ hx₀_src ?_
        have hcomp : ContMDiffAt I 𝓘(ℝ) ∞ (fun z ↦ p_seq (k + k₀) z y₀ t₀) x₀ :=
          ((hsmooth (k + k₀) (Nat.le_add_left k₀ k)).contMDiffAt
            (hU_open.mem_nhds hU_mem)).comp x₀ hslice_m
        exact hcomp.of_le h2_le
      have hmul_lim :
          chartVolumeDensity (I := I) x₀ x₀ * laplaceBeltrami I (fun z ↦ p_lim z y₀ t₀) x₀ =
            divMatrixGradient (hkChartDivMatrix I hdim x₀) v_lim ξ₀ := by
        rw [hv_lim_eq]
        refine hkChartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim x₀ hx₀_src ?_
        have hcomp : ContMDiffAt I 𝓘(ℝ) ∞ (fun z ↦ p_lim z y₀ t₀) x₀ :=
          hp_lim_at.comp x₀ hslice_m
        exact hcomp.of_le h2_le
      have hlap_shift : Tendsto (fun k ↦ laplaceBeltrami I (fun z ↦ p_seq (k + k₀) z y₀ t₀) x₀)
          atTop (𝓝 (laplaceBeltrami I (fun z ↦ p_lim z y₀ t₀) x₀)) := by
        have hdiv_tend' := hdiv_tend.const_mul (chartVolumeDensity (I := I) x₀ x₀)⁻¹
        simpa only [← hmul_seq, ← hmul_lim, inv_mul_cancel_left₀ hρ_pos.ne'] using hdiv_tend'
      exact (tendsto_add_atTop_iff_nat k₀).mp hlap_shift
    exact ⟨hp_lim_at, hdt_tend, hlap_tend⟩
  refine ⟨?_, fun x y t ht ↦ (hpoint x y t ht).2.1, fun x y t ht ↦ (hpoint x y t ht).2.2⟩
  rintro ⟨⟨x₀, y₀⟩, t₀⟩ ⟨⟨-, -⟩, ht₀⟩
  exact (hpoint x₀ y₀ t₀ ht₀).1.contMDiffWithinAt

end SpaceTimeManifoldLimit

end PaperLib.RiemannianGeometry
