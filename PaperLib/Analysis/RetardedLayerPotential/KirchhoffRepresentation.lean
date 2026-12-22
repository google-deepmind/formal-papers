module

public import PaperLib.Analysis.RetardedLayerPotential.Defs
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.RetardedLayerPotential.Basic
import PaperLib.Analysis.RetardedLayerPotential.ExteriorHelmholtzRellich
import PaperLib.Analysis.RetardedLayerPotential.ExteriorSommerfeldFlux
import PaperLib.Analysis.PDE.HelmholtzUniqueContinuation
import PaperLib.Analysis.RetardedLayerPotential.LayerPotentialContinuity

/-!
# Kirchhoff Retarded Single-Layer Representation and Time-Frequency Bridge in `ℝ³`

Canonical missing-pillar megatheorem (`TauCeti.bambergerHaDuongSayas_retardedSingleLayer`),
standard Lean axioms theorems for Rellich–Sommerfeld exterior Helmholtz uniqueness and single-layer
potential representation (`TauCeti.coltonKress_exteriorHelmholtz_singleLayer`), and the
unconditional Fubini–Fourier time-frequency bridge for three-dimensional causal retarded and
outgoing Helmholtz single-layer potentials on exterior domains in `ℝ³`.

## Main declarations

* `TauCeti.bambergerHaDuongSayas_retardedSingleLayer`: canonical megatheorem for causal retarded
  single-layer Kirchhoff representation, causal boundary integral density uniqueness on bounded
  Lipschitz domains with connected exterior, and smooth (`C^∞`) causal solvability with uniform
  space-time Lipschitz boundary density bounds on semi-infinite time horizons `(-∞, T]`.
* `TauCeti.eq_retardedSingleLayerPotential_of_isCausalExteriorWaveSolution`,
  `TauCeti.eq_retardedSingleLayerPotential_of_mem_compl_closure`,
  `TauCeti.retardedSingleLayerBIE_unique_of_causal`,
  `TauCeti.exists_causalExteriorWaveSolution_and_lipschitz_density_of_smooth`: ergonomic
  `@[megatheorem_corollary]` projections and smooth-domain specialization of the causal retarded
  single-layer theory.
* `TauCeti.coltonKress_exteriorHelmholtz_singleLayer`: theorem (under standard Lean axioms) for
  Rellich–Sommerfeld exterior Dirichlet uniqueness and single-layer potential representation of
  outgoing exterior Helmholtz solutions at nonzero real frequencies `ξ ≠ 0`.
* `TauCeti.eq_zero_of_exteriorHelmholtz_sommerfeld`,
  `TauCeti.eq_helmholtzSingleLayerPotential_of_sommerfeld`: unconditional (standard Lean axioms)
  specializations of exterior Helmholtz uniqueness and single-layer representation.
* `TauCeti.fourier_retardedSingleLayerPotential_eq_helmholtzSingleLayerPotential`,
  `TauCeti.fourier_retardedSingleLayerPotential_eq_of_continuousOn`: unmarked standard Lean axioms
  Fubini identities intertwining temporal `e^{-i ξ t}` Fourier transformation of the retarded
  single-layer potential with `TauCeti.helmholtzSingleLayerPotential` away from `frontier D`.
* `TauCeti.fourier_eq_helmholtzSingleLayerPotential_of_isCausalExteriorWaveSolution`:
  `@[megatheorem_corollary]` Fourier–Kirchhoff-to-Helmholtz single-layer representation for causal
  exterior wave solutions on `(closure D)ᶜ`.

*:
  * (Bamberger–Ha Duong, 1986, *Math. Methods Appl. Sci.*
    8, pp. 405–433, Theorems 1–2; Sayas, 2016, *Retarded Potentials and Time Domain Boundary
    Integral Equations*, Springer, Propositions 1.4.2, 1.5.1, 2.5.1 and Theorem 3.3.1; Chazarain
    and Piriou, 1982, *Introduction to the Theory of Linear Partial Differential Equations*,
    Chapter 5): `TauCeti.bambergerHaDuongSayas_retardedSingleLayer`,
    `TauCeti.eq_retardedSingleLayerPotential_of_isCausalExteriorWaveSolution`,
    `TauCeti.eq_retardedSingleLayerPotential_of_mem_compl_closure`,
    `TauCeti.retardedSingleLayerBIE_unique_of_causal`,
    `TauCeti.exists_causalExteriorWaveSolution_and_lipschitz_density_of_smooth`.
  * (Colton and Kress, 2013, *Inverse Acoustic and
    Electromagnetic Scattering Theory*, 3rd ed., Springer, Theorems 2.5, 3.7, and 3.12; McLean,
    2000, *Strongly Elliptic Systems and Boundary Integral Equations*, Cambridge University Press,
    Chapters 7 and 9): `TauCeti.coltonKress_exteriorHelmholtz_singleLayer`,
    `TauCeti.eq_zero_of_exteriorHelmholtz_sommerfeld`,
    `TauCeti.eq_helmholtzSingleLayerPotential_of_sommerfeld`.
  *
    `TauCeti.fourier_retardedSingleLayerPotential_eq_helmholtzSingleLayerPotential`,
    `TauCeti.fourier_retardedSingleLayerPotential_eq_of_continuousOn`,
    `TauCeti.fourier_eq_helmholtzSingleLayerPotential_of_isCausalExteriorWaveSolution`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Bamberger–Ha Duong and Sayas causal retarded single-layer representation and solvability -/

/-- **Bamberger–Ha Duong and Sayas Causal Retarded Single-Layer Representation and Solvability**:
on a nonempty bounded Lipschitz domain `D ⊂ ℝ³` with connected exterior `(closure D)ᶜ` and wave
speed `c > 0`:
1. Every causal classical exterior Dirichlet wave solution `u` for `(D, c, uInc)` coincides on
   `(interior D)ᶜ × ℝ` with the Kirchhoff retarded single-layer potential `𝒮_D g` of any continuous
   causal boundary density `g` solving `𝒮_D g = -uInc` on `frontier D × ℝ`;
2. Any two continuous causal boundary densities on `frontier D` solving `𝒮_D g_j = -uInc` coincide
   pointwise on `ℝ × frontier D`;
3. When `D` is smooth of class `C^∞` and `uInc` is `C^∞` on an open neighborhood `W` of
   `frontier D × ℝ` vanishing on `frontier D` for `t ≤ t₀`, there exist a causal classical exterior
   Dirichlet wave solution `u` and a continuous boundary density `g` vanishing for `t ≤ t₀`,
   solving `𝒮_D g = -uInc` with `u = 𝒮_D g` on `(interior D)ᶜ × ℝ`, and satisfying uniform temporal
   and spatial Lipschitz bounds on `(-∞, T] × frontier D` for every horizon `T ∈ ℝ`. -/
megatheorem bambergerHaDuongSayas_retardedSingleLayer
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (hD_ext : IsConnected (closure D)ᶜ)
    {c : ℝ} (hc : 0 < c) :
    (∀ (uInc u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
        (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCausalExteriorWaveSolution D c uInc u →
      ContinuousOn (Function.uncurry g) (univ ×ˢ frontier D) →
      (∃ t₁ : ℝ, ∀ t ≤ t₁, ∀ y ∈ frontier D, g t y = 0) →
      SolvesRetardedSingleLayerBIE D c g uInc →
      ∀ x ∈ (interior D)ᶜ, ∀ t : ℝ, u x t = retardedSingleLayerPotential D c g x t) ∧
    (∀ (uInc : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
        (g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      ContinuousOn (Function.uncurry g₁) (univ ×ˢ frontier D) →
      ContinuousOn (Function.uncurry g₂) (univ ×ˢ frontier D) →
      (∃ t₁ : ℝ, ∀ t ≤ t₁, ∀ y ∈ frontier D, g₁ t y = 0) →
      (∃ t₂ : ℝ, ∀ t ≤ t₂, ∀ y ∈ frontier D, g₂ t y = 0) →
      SolvesRetardedSingleLayerBIE D c g₁ uInc →
      SolvesRetardedSingleLayerBIE D c g₂ uInc →
      ∀ t : ℝ, ∀ y ∈ frontier D, g₁ t y = g₂ t y) ∧
    (∀ (W : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
        (uInc : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t₀ : ℝ),
      D.IsContDiffDomain ∞ (EuclideanSpace ℝ (Fin 2)) →
      IsOpen W → frontier D ×ˢ univ ⊆ W →
      ContDiffOn ℝ ∞ (Function.uncurry uInc) W →
      (∀ x ∈ frontier D, ∀ t ≤ t₀, uInc x t = 0) →
      ∃ (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
          (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
        IsCausalExteriorWaveSolution D c uInc u ∧
        ContinuousOn (Function.uncurry g) (univ ×ˢ frontier D) ∧
        (∀ t ≤ t₀, ∀ y ∈ frontier D, g t y = 0) ∧
        (∀ x ∈ (interior D)ᶜ, ∀ t ≤ t₀, u x t = 0) ∧
        SolvesRetardedSingleLayerBIE D c g uInc ∧
        (∀ x ∈ (interior D)ᶜ, ∀ t : ℝ, u x t = retardedSingleLayerPotential D c g x t) ∧
        (∀ T : ℝ, ∃ Kt Ky : ℝ, 0 ≤ Kt ∧ 0 ≤ Ky ∧
          (∀ t₁ ≤ T, ∀ t₂ ≤ T, ∀ y ∈ frontier D, |g t₁ y - g t₂ y| ≤ Kt * |t₁ - t₂|) ∧
          (∀ t ≤ T, ∀ y₁ ∈ frontier D, ∀ y₂ ∈ frontier D,
            |g t y₁ - g t y₂| ≤ Ky * ‖y₁ - y₂‖)))

/-- Kirchhoff retarded single-layer representation on `(interior D)ᶜ` for any causal classical
exterior Dirichlet wave solution `u` and continuous causal boundary integral density `g` on a
nonempty bounded Lipschitz domain `D ⊂ ℝ³` with connected exterior. -/
@[megatheorem_corollary]
theorem eq_retardedSingleLayerPotential_of_isCausalExteriorWaveSolution
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (hD_ext : IsConnected (closure D)ᶜ)
    {c : ℝ} (hc : 0 < c)
    {uInc u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsCausalExteriorWaveSolution D c uInc u)
    (hg_cont : ContinuousOn (Function.uncurry g) (univ ×ˢ frontier D))
    (hg_causal : ∃ t₁ : ℝ, ∀ t ≤ t₁, ∀ y ∈ frontier D, g t y = 0)
    (hg_bie : SolvesRetardedSingleLayerBIE D c g uInc)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (interior D)ᶜ) (t : ℝ) :
    u x t = retardedSingleLayerPotential D c g x t :=
  (bambergerHaDuongSayas_retardedSingleLayer hD_ne hD_bdd hD_lip hD_ext hc).1
    uInc u g hu hg_cont hg_causal hg_bie x hx t

/-- Kirchhoff retarded single-layer representation specialized to strict exterior points
`x ∈ (closure D)ᶜ`. -/
@[megatheorem_corollary]
theorem eq_retardedSingleLayerPotential_of_mem_compl_closure
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (hD_ext : IsConnected (closure D)ᶜ)
    {c : ℝ} (hc : 0 < c)
    {uInc u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsCausalExteriorWaveSolution D c uInc u)
    (hg_cont : ContinuousOn (Function.uncurry g) (univ ×ˢ frontier D))
    (hg_causal : ∃ t₁ : ℝ, ∀ t ≤ t₁, ∀ y ∈ frontier D, g t y = 0)
    (hg_bie : SolvesRetardedSingleLayerBIE D c g uInc)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (closure D)ᶜ) (t : ℝ) :
    u x t = retardedSingleLayerPotential D c g x t :=
  eq_retardedSingleLayerPotential_of_isCausalExteriorWaveSolution
    hD_ne hD_bdd hD_lip hD_ext hc hu hg_cont hg_causal hg_bie
    (compl_subset_compl.mpr interior_subset_closure hx) t

/-- Pointwise uniqueness on `ℝ × frontier D` of continuous causal boundary densities solving the
retarded single-layer boundary integral equation on a nonempty bounded Lipschitz domain `D ⊂ ℝ³`
with connected exterior. -/
@[megatheorem_corollary]
theorem retardedSingleLayerBIE_unique_of_causal
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (hD_ext : IsConnected (closure D)ᶜ)
    {c : ℝ} (hc : 0 < c)
    {uInc : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg₁_cont : ContinuousOn (Function.uncurry g₁) (univ ×ˢ frontier D))
    (hg₂_cont : ContinuousOn (Function.uncurry g₂) (univ ×ˢ frontier D))
    (hg₁_causal : ∃ t₁ : ℝ, ∀ t ≤ t₁, ∀ y ∈ frontier D, g₁ t y = 0)
    (hg₂_causal : ∃ t₂ : ℝ, ∀ t ≤ t₂, ∀ y ∈ frontier D, g₂ t y = 0)
    (hg₁_bie : SolvesRetardedSingleLayerBIE D c g₁ uInc)
    (hg₂_bie : SolvesRetardedSingleLayerBIE D c g₂ uInc)
    (t : ℝ) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ frontier D) :
    g₁ t y = g₂ t y :=
  (bambergerHaDuongSayas_retardedSingleLayer hD_ne hD_bdd hD_lip hD_ext hc).2.1
    uInc g₁ g₂ hg₁_cont hg₂_cont hg₁_causal hg₂_causal hg₁_bie hg₂_bie t y hy

/-- On any nonempty bounded smooth (`C^∞`) domain `D ⊂ ℝ³` with connected exterior and `c > 0`
(deriving `Set.IsLipschitzDomain` automatically from `hD_smooth`), every `C^∞` incident field on an
open neighborhood `W` of `frontier D × ℝ` vanishing on `frontier D` for `t ≤ t₀` admits a causal
classical exterior Dirichlet wave solution `u` and a continuous causal retarded single-layer
density `g` with uniform space-time Lipschitz bounds on `(-∞, T] × frontier D` for each `T ∈ ℝ`. -/
@[megatheorem_corollary]
theorem exists_causalExteriorWaveSolution_and_lipschitz_density_of_smooth
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D)
    (hD_smooth : D.IsContDiffDomain ∞ (EuclideanSpace ℝ (Fin 2)))
    (hD_ext : IsConnected (closure D)ᶜ)
    {c : ℝ} (hc : 0 < c)
    {W : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {uInc : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {t₀ : ℝ}
    (hW_open : IsOpen W) (hW_sub : frontier D ×ˢ univ ⊆ W)
    (huInc_smooth : ContDiffOn ℝ ∞ (Function.uncurry uInc) W)
    (huInc_causal : ∀ x ∈ frontier D, ∀ t ≤ t₀, uInc x t = 0) :
    ∃ (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
        (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsCausalExteriorWaveSolution D c uInc u ∧
      ContinuousOn (Function.uncurry g) (univ ×ˢ frontier D) ∧
      (∀ t ≤ t₀, ∀ y ∈ frontier D, g t y = 0) ∧
      (∀ x ∈ (interior D)ᶜ, ∀ t ≤ t₀, u x t = 0) ∧
      SolvesRetardedSingleLayerBIE D c g uInc ∧
      (∀ x ∈ (interior D)ᶜ, ∀ t : ℝ, u x t = retardedSingleLayerPotential D c g x t) ∧
      (∀ T : ℝ, ∃ Kt Ky : ℝ, 0 ≤ Kt ∧ 0 ≤ Ky ∧
        (∀ t₁ ≤ T, ∀ t₂ ≤ T, ∀ y ∈ frontier D, |g t₁ y - g t₂ y| ≤ Kt * |t₁ - t₂|) ∧
        (∀ t ≤ T, ∀ y₁ ∈ frontier D, ∀ y₂ ∈ frontier D,
          |g t y₁ - g t y₂| ≤ Ky * ‖y₁ - y₂‖)) :=
  (bambergerHaDuongSayas_retardedSingleLayer hD_ne hD_bdd
    (hD_smooth.isLipschitzDomain (WithTop.coe_le_coe.mpr le_top)) hD_ext hc).2.2
    W uInc t₀ hD_smooth hW_open hW_sub huInc_smooth huInc_causal

/-! ### Colton–Kress exterior Helmholtz uniqueness and single-layer representation -/

/-- **Colton–Kress Exterior Helmholtz Uniqueness and Single-Layer Representation**: on a nonempty
bounded Lipschitz domain `D ⊂ ℝ³` with connected exterior `(closure D)ᶜ`, wave speed `c > 0`, and
nonzero real angular frequency `ξ ≠ 0`:
1. (*Rellich–Sommerfeld exterior Dirichlet uniqueness*) Every `w : ℝ³ → ℂ` continuous on
   `(interior D)ᶜ`, of class `C²` on `(closure D)ᶜ`, solving `Δ w + (ξ / c)² w = 0` on
   `(closure D)ᶜ`, vanishing on `frontier D`, and satisfying `SatisfiesOutgoingSommerfeld c ξ w`
   vanishes identically on `(interior D)ᶜ`;
2. (*Single-layer representation*) Every outgoing exterior Helmholtz solution `v : ℝ³ → ℂ`
   continuous on `(interior D)ᶜ` and of class `C²` on `(closure D)ᶜ` whose boundary trace on
   `frontier D` agrees with `helmholtzSingleLayerPotential D c ξ φ` for a continuous density `φ` on
   `frontier D` coincides with `helmholtzSingleLayerPotential D c ξ φ` throughout
   `(interior D)ᶜ`. -/
theorem coltonKress_exteriorHelmholtz_singleLayer
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (hD_ext : IsConnected (closure D)ᶜ)
    {c ξ : ℝ} (hc : 0 < c) (hξ : ξ ≠ 0) :
    (∀ w : EuclideanSpace ℝ (Fin 3) → ℂ,
      ContinuousOn w (interior D)ᶜ →
      ContDiffOn ℝ 2 w (closure D)ᶜ →
      (∀ x ∈ (closure D)ᶜ, Δ w x + (((ξ / c : ℝ) : ℂ) ^ 2) * w x = 0) →
      (∀ x ∈ frontier D, w x = 0) →
      SatisfiesOutgoingSommerfeld c ξ w →
      ∀ x ∈ (interior D)ᶜ, w x = 0) ∧
    (∀ (v φ : EuclideanSpace ℝ (Fin 3) → ℂ),
      ContinuousOn v (interior D)ᶜ →
      ContDiffOn ℝ 2 v (closure D)ᶜ →
      (∀ x ∈ (closure D)ᶜ, Δ v x + (((ξ / c : ℝ) : ℂ) ^ 2) * v x = 0) →
      SatisfiesOutgoingSommerfeld c ξ v →
      ContinuousOn φ (frontier D) →
      (∀ x ∈ frontier D, helmholtzSingleLayerPotential D c ξ φ x = v x) →
      ∀ x ∈ (interior D)ᶜ, v x = helmholtzSingleLayerPotential D c ξ φ x) := by
  have huniq : ∀ w : EuclideanSpace ℝ (Fin 3) → ℂ,
      ContinuousOn w (interior D)ᶜ →
      ContDiffOn ℝ 2 w (closure D)ᶜ →
      (∀ x ∈ (closure D)ᶜ, Δ w x + (((ξ / c : ℝ) : ℂ) ^ 2) * w x = 0) →
      (∀ x ∈ frontier D, w x = 0) →
      SatisfiesOutgoingSommerfeld c ξ w →
      ∀ x ∈ (interior D)ᶜ, w x = 0 := by
    intro w hw_cont hw_diff hw_pde hw_bdry hw_rad x hx
    obtain ⟨R, hR⟩ := hD_bdd.isCompact_closure.isBounded.subset_ball 0
    let R₀ : ℝ := max R 0
    have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
    have hR₀ : closure D ⊆ Metric.ball 0 R₀ :=
      hR.trans (Metric.ball_subset_ball (le_max_left R 0))
    have hsub_compl : {y : EuclideanSpace ℝ (Fin 3) | R₀ < ‖y‖} ⊆ (closure D)ᶜ :=
      fun y hy hmem ↦ by linarith [mem_ball_zero_iff.mp (hR₀ hmem), show R₀ < ‖y‖ from hy]
    have hdecay :=
      RetardedLayerPotential.tendsto_sq_mul_integral_sphere_norm_sq_of_exteriorHelmholtz_sommerfeld
        hD_lip.isOpen hD_bdd hc hξ hw_cont hw_diff hw_pde hw_bdry hw_rad
    have hw_far := RetardedLayerPotential.eq_zero_of_ball_compl_helmholtz_of_tendsto_sphere_l2
      hR₀_nn (div_ne_zero hξ hc.ne') (hw_diff.mono hsub_compl)
      (fun y hy ↦ hw_pde y (hsub_compl hy)) hdecay
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [e0]
      nlinarith [norm_nonneg e0]
    let x₀ : EuclideanSpace ℝ (Fin 3) := (R₀ + 1) • e0
    have hx₀_gt : R₀ < ‖x₀‖ := by
      rw [show x₀ = (R₀ + 1) • e0 from rfl, norm_smul, he0, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hw_ev : w =ᶠ[𝓝 x₀] 0 :=
      eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx₀_gt)
        fun y hy ↦ hw_far y hy
    have hw_compl :=
      PaperLib.PDE.eqOn_zero_of_helmholtz_complex_of_eq_zero_eventually
        isClosed_closure.isOpen_compl hD_ext.isPreconnected (ξ / c) hw_diff hw_pde
        (hsub_compl hx₀_gt) hw_ev
    by_cases hx_cl : x ∈ closure D
    · exact hw_bdry x ⟨hx_cl, hx⟩
    · exact hw_compl x hx_cl
  refine ⟨huniq, fun v φ hv_cont hv_diff hv_pde hv_rad hφ_cont hφ_bdry x hx ↦
    RetardedLayerPotential.eq_helmholtzSingleLayerPotential_of_uniqueness
      hD_ne hD_bdd hD_lip hc huniq hv_cont hv_diff hv_pde hv_rad hφ_cont hφ_bdry hx⟩

/-- Rellich–Sommerfeld exterior Dirichlet uniqueness at nonzero frequency `ξ ≠ 0`: an outgoing
classical exterior Helmholtz solution on `(closure D)ᶜ` continuous up to `frontier D` with zero
Dirichlet boundary values vanishes on `(interior D)ᶜ`. -/
theorem eq_zero_of_exteriorHelmholtz_sommerfeld
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (hD_ext : IsConnected (closure D)ᶜ)
    {c ξ : ℝ} (hc : 0 < c) (hξ : ξ ≠ 0)
    {w : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hw_cont : ContinuousOn w (interior D)ᶜ)
    (hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ)
    (hw_pde : ∀ x ∈ (closure D)ᶜ, Δ w x + (((ξ / c : ℝ) : ℂ) ^ 2) * w x = 0)
    (hw_bdry : ∀ x ∈ frontier D, w x = 0)
    (hw_rad : SatisfiesOutgoingSommerfeld c ξ w)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (interior D)ᶜ) :
    w x = 0 :=
  (coltonKress_exteriorHelmholtz_singleLayer hD_ne hD_bdd hD_lip hD_ext hc hξ).1
    w hw_cont hw_diff hw_pde hw_bdry hw_rad x hx

/-- Exterior Helmholtz single-layer potential representation at nonzero frequency `ξ ≠ 0`: any
outgoing classical exterior Helmholtz solution `v` matching `helmholtzSingleLayerPotential D c ξ φ`
on `frontier D` for a continuous boundary density `φ` equals that single-layer potential throughout
`(interior D)ᶜ`. -/
theorem eq_helmholtzSingleLayerPotential_of_sommerfeld
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (hD_ext : IsConnected (closure D)ᶜ)
    {c ξ : ℝ} (hc : 0 < c) (hξ : ξ ≠ 0)
    {v φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hv_cont : ContinuousOn v (interior D)ᶜ)
    (hv_diff : ContDiffOn ℝ 2 v (closure D)ᶜ)
    (hv_pde : ∀ x ∈ (closure D)ᶜ, Δ v x + (((ξ / c : ℝ) : ℂ) ^ 2) * v x = 0)
    (hv_rad : SatisfiesOutgoingSommerfeld c ξ v)
    (hφ_cont : ContinuousOn φ (frontier D))
    (hφ_bdry : ∀ x ∈ frontier D, helmholtzSingleLayerPotential D c ξ φ x = v x)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (interior D)ᶜ) :
    v x = helmholtzSingleLayerPotential D c ξ φ x :=
  (coltonKress_exteriorHelmholtz_singleLayer hD_ne hD_bdd hD_lip hD_ext hc hξ).2
    v φ hv_cont hv_diff hv_pde hv_rad hφ_cont hφ_bdry x hx

/-! ### Fubini–Fourier bridge and causal time-frequency representation (under standard Lean axioms)
-/

private def homeomorph_retardedShear (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 3) ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun p := (p.1 - c⁻¹ * ‖x - p.2‖, p.2)
  invFun p := (p.1 + c⁻¹ * ‖x - p.2‖, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma measurePreserving_retardedShear
    {ν : Measure (EuclideanSpace ℝ (Fin 3))} [SFinite ν]
    (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving (homeomorph_retardedShear c x) (volume.prod ν) (volume.prod ν) := by
  have hskew : MeasurePreserving
      (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (q.1, q.2 - c⁻¹ * ‖x - q.1‖))
      (ν.prod volume) (ν.prod volume) :=
    (MeasurePreserving.id ν).skew_product (by fun_prop)
      (Eventually.of_forall fun y ↦ map_sub_right_eq_self volume (c⁻¹ * ‖x - y‖))
  exact (Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap

private lemma retardedIntegrand_fourier_eq
    (c ξ : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ((g (t - c⁻¹ * ‖x - y‖) y / (4 * Real.pi * ‖x - y‖) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) =
      outgoingHelmholtzKernel c x y ξ *
        ((g (t - c⁻¹ * ‖x - y‖) y : ℂ) *
          Complex.exp (-Complex.I * (ξ : ℂ) * ((t - c⁻¹ * ‖x - y‖ : ℝ) : ℂ))) := by
  have hexp : -Complex.I * (ξ : ℂ) * (t : ℂ) =
      (-Complex.I * ((ξ / c : ℝ) : ℂ) * (‖x - y‖ : ℂ)) +
        (-Complex.I * (ξ : ℂ) * ((t - c⁻¹ * ‖x - y‖ : ℝ) : ℂ)) := by
    rw [div_eq_mul_inv]
    push_cast
    ring
  rw [outgoingHelmholtzKernel_def, Complex.ofReal_div, hexp, Complex.exp_add]
  ring

/-- Unconditional Fubini–Fourier identity away from `frontier D`: when `(frontier D).Nonempty`,
`μHE[2].restrict (frontier D)` is `SFinite`, `x ∉ frontier D`, and `Function.uncurry g` is
integrable with respect to `volume.prod (μHE[2].restrict (frontier D))`, the angular Fourier
transform in `t` of `retardedSingleLayerPotential D c g x t` equals
`helmholtzSingleLayerPotential D c ξ` applied to the pointwise temporal Fourier transform of `g`. -/
theorem fourier_retardedSingleLayerPotential_eq_helmholtzSingleLayerPotential
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    [SFinite (μHE[2].restrict (frontier D))]
    (hne : (frontier D).Nonempty)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ frontier D)
    (c ξ : ℝ) {g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : Integrable (Function.uncurry g) (volume.prod (μHE[2].restrict (frontier D)))) :
    (∫ t : ℝ, (retardedSingleLayerPotential D c g x t : ℂ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) =
      helmholtzSingleLayerPotential D c ξ
        (fun y ↦ ∫ t : ℝ, (g t y : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) x := by
  let ν : Measure (EuclideanSpace ℝ (Fin 3)) := μHE[2].restrict (frontier D)
  let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun t y ↦
    ((g (t - c⁻¹ * ‖x - y‖) y / (4 * Real.pi * ‖x - y‖) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))
  have hshift_mp : MeasurePreserving
      (homeomorph_retardedShear c x) (volume.prod ν) (volume.prod ν) :=
    measurePreserving_retardedShear c x
  have hg_shift : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ g (p.1 - c⁻¹ * ‖x - p.2‖) p.2) (volume.prod ν) := by
    have hcomp :
        (Function.uncurry g ∘ homeomorph_retardedShear c x) =
          fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ g (p.1 - c⁻¹ * ‖x - p.2‖) p.2 := rfl
    exact hcomp ▸
      (hshift_mp.integrable_comp_emb (homeomorph_retardedShear c x).measurableEmbedding).mpr hg
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod ν) := by
    have h1 : AEStronglyMeasurable
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (g (p.1 - c⁻¹ * ‖x - p.2‖) p.2 : ℂ))
        (volume.prod ν) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hg_shift.aestronglyMeasurable
    have h2 : Measurable
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          (((4 * Real.pi * ‖x - p.2‖ : ℝ) : ℂ))⁻¹ *
            Complex.exp (-Complex.I * (ξ : ℂ) * (p.1 : ℂ))) := by
      measurability
    refine (h1.mul h2.aestronglyMeasurable).congr (Eventually.of_forall fun p ↦ ?_)
    simp [Function.uncurry, F, div_eq_mul_inv, mul_assoc]
  have hF_int : Integrable (Function.uncurry F) (volume.prod ν) := by
    refine Integrable.mono'
      (hg_shift.norm.const_mul (4 * Real.pi * infDist x (frontier D))⁻¹) hF_meas ?_
    filter_upwards
      [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem isClosed_frontier.measurableSet)]
      with p hp
    have hexp_norm : ‖Complex.exp (-Complex.I * (ξ : ℂ) * (p.1 : ℂ))‖ = 1 := by
      rw [show -Complex.I * (ξ : ℂ) * (p.1 : ℂ) = ((-(ξ * p.1) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [Function.uncurry, F, norm_mul, hexp_norm, mul_one, Complex.norm_real, div_eq_inv_mul]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (4 * Real.pi * ‖x - p.2‖)⁻¹)]
    exact mul_le_mul_of_nonneg_right (newtonianKernel_le_of_notMem_frontier hne hx hp)
      (norm_nonneg _)
  have hL : ∀ t : ℝ,
      (retardedSingleLayerPotential D c g x t : ℂ) *
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) =
        ∫ y, F t y ∂ν := by
    intro t
    rw [retardedSingleLayerPotential_def, ← integral_complex_ofReal, ← integral_mul_const]
  simp_rw [hL]
  rw [integral_integral_swap hF_int, helmholtzSingleLayerPotential_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp_rw [F, retardedIntegrand_fourier_eq, integral_const_mul]
  congr 1
  exact integral_sub_right_eq_self
    (fun τ : ℝ ↦ (g τ y : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ))) (c⁻¹ * ‖x - y‖)

/-- Convenience Fubini–Fourier identity away from `frontier D` for continuous boundary densities
`g` on `ℝ × frontier D` satisfying `∫ y in frontier D, (∫ t, ‖g t y‖) ∂μHE[2] < ∞` and
`t ↦ g t y ∈ L¹(ℝ)` for all `y ∈ frontier D`. -/
theorem fourier_retardedSingleLayerPotential_eq_of_continuousOn
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    [SFinite (μHE[2].restrict (frontier D))]
    (hne : (frontier D).Nonempty)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ frontier D)
    (c ξ : ℝ) {g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (univ ×ˢ frontier D))
    (hg_int_y : IntegrableOn (fun y ↦ ∫ t : ℝ, ‖g t y‖) (frontier D) μHE[2])
    (hg_int_t : ∀ y ∈ frontier D, Integrable (fun t ↦ g t y) volume) :
    (∫ t : ℝ, (retardedSingleLayerPotential D c g x t : ℂ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) =
      helmholtzSingleLayerPotential D c ξ
        (fun y ↦ ∫ t : ℝ, (g t y : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) x := by
  let ν : Measure (EuclideanSpace ℝ (Fin 3)) := μHE[2].restrict (frontier D)
  have hprod_eq :
      ((volume : Measure ℝ).prod ν).restrict (univ ×ˢ frontier D) =
        (volume : Measure ℝ).prod ν := by
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict_of_subset Subset.rfl]
  have hmeas : AEStronglyMeasurable (Function.uncurry g) ((volume : Measure ℝ).prod ν) := by
    rw [← hprod_eq]
    exact hg_cont.aestronglyMeasurable (MeasurableSet.univ.prod isClosed_frontier.measurableSet)
  have hg_prod : Integrable (Function.uncurry g) ((volume : Measure ℝ).prod ν) :=
    (integrable_prod_iff' hmeas).mpr
      ⟨(ae_restrict_mem isClosed_frontier.measurableSet).mono hg_int_t, hg_int_y⟩
  exact fourier_retardedSingleLayerPotential_eq_helmholtzSingleLayerPotential hne hx c ξ hg_prod

/-- **Fourier–Kirchhoff-to-Helmholtz Single-Layer Identity**: on a nonempty bounded Lipschitz domain
`D ⊂ ℝ³` with connected exterior `(closure D)ᶜ` and `c > 0`, if `u` is a causal classical exterior
Dirichlet wave solution for `(D, c, uInc)` and `g` is a continuous causal boundary density solving
`𝒮_D g = -uInc` with `∫ y in frontier D, (∫ t, ‖g t y‖) ∂μHE[2] < ∞` and `t ↦ g t y ∈ L¹(ℝ)` on
`frontier D`, then for every `x ∈ (closure D)ᶜ` and every real frequency `ξ ∈ ℝ`, the temporal
Fourier transform of `u x` equals `helmholtzSingleLayerPotential D c ξ` applied to the temporal
Fourier transform of `g`. -/
@[megatheorem_corollary]
theorem fourier_eq_helmholtzSingleLayerPotential_of_isCausalExteriorWaveSolution
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (hD_ext : IsConnected (closure D)ᶜ)
    {c : ℝ} (hc : 0 < c)
    {uInc u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsCausalExteriorWaveSolution D c uInc u)
    (hg_cont : ContinuousOn (Function.uncurry g) (univ ×ˢ frontier D))
    (hg_causal : ∃ t₁ : ℝ, ∀ t ≤ t₁, ∀ y ∈ frontier D, g t y = 0)
    (hg_bie : SolvesRetardedSingleLayerBIE D c g uInc)
    (hg_int_y : IntegrableOn (fun y ↦ ∫ t : ℝ, ‖g t y‖) (frontier D) μHE[2])
    (hg_int_t : ∀ y ∈ frontier D, Integrable (fun t ↦ g t y) volume)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (closure D)ᶜ) (ξ : ℝ) :
    (∫ t : ℝ, (u x t : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) =
      helmholtzSingleLayerPotential D c ξ
        (fun y ↦ ∫ t : ℝ, (g t y : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) x := by
  have harea := euclideanHausdorffMeasure_frontier_pos_and_lt_top hD_ne hD_bdd hD_lip
  have hfin :
      IsFiniteMeasure ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier D)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact harea.2⟩
  have hne : (frontier D).Nonempty := ne_empty_iff_nonempty.mp fun hemp ↦ by
    have hpos := harea.1
    simp [hemp] at hpos
  have hx_not_frontier : x ∉ frontier D := fun hmem ↦ hx (frontier_subset_closure hmem)
  have hu_eq : ∀ t : ℝ, u x t = retardedSingleLayerPotential D c g x t :=
    eq_retardedSingleLayerPotential_of_mem_compl_closure
      hD_ne hD_bdd hD_lip hD_ext hc hu hg_cont hg_causal hg_bie hx
  simp_rw [hu_eq]
  exact fourier_retardedSingleLayerPotential_eq_of_continuousOn
    hne hx_not_frontier c ξ hg_cont hg_int_y hg_int_t

end TauCeti

end
