/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Topology.Continuum

/-!
# Landing Sets, Radial Segments, and Generalized Stolz Angles on the Unit Disc

Topology of curve landing sets into the Riemann sphere `OnePoint ℂ`, together with radial
segments, Stolz angles on the unit disc and upper half-plane, Möbius involutions and rotated
Cayley charts, and generalized radial arcs and Stolz angles relative to arbitrary basepoints
`p ∈ Metric.closedBall (0 : ℂ) 1`.

## Main declarations

- **Landing sets and accessibility**: `Complex.curveLandingSet`, `Complex.CurveLandsAt`,
  `Complex.IsAccessibleBoundaryPt`, `Complex.mem_curveLandingSet_iff_exists_seq`,
  `Complex.isClosed_curveLandingSet`, `Complex.isCompact_curveLandingSet`,
  `Complex.nonempty_curveLandingSet`, `Complex.isConnected_curveLandingSet`,
  `Complex.curveLandingSet_eq_singleton_iff_tendsto`,
  `Complex.curveLandsAt_iff_curveLandingSet_eq_singleton`.
- **Radial segments, Stolz angles, and Möbius/Cayley charts**:
  `Complex.radialSegment`, `Complex.diskStolzAngle`, `Complex.uhpRadialSegment`,
  `Complex.uhpStolzAngle`, `Complex.diskInvolMobius`, `Complex.cayleyAt`, `Complex.cayleyAtInv`,
  `Complex.genRadialSegment`, `Complex.genStolzAngle`.
- **Path-connectedness and intersection properties**:
  `Complex.isOpen_uhpStolzAngle`, `Complex.isOpen_diskStolzAngle`,
  `Complex.isPathConnected_uhpStolzAngle`, `Complex.isPathConnected_diskStolzAngle`,
  `Complex.isPathConnected_genStolzAngle`, `Complex.nhdsWithin_diskStolzAngle_eq_raw`,
  `Complex.exists_mem_genRadialSegment_inter_genStolzAngle`.

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ComplexConjugate OnePoint Real

namespace Complex

/-! ### Section 1: Landing Sets and Accessible Boundary Points on `OnePoint ℂ` -/

section LandingSets

private def onePointComplexEquivSphere :
    OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])

private theorem onePointComplex_metrizable : TopologicalSpace.MetrizableSpace (OnePoint ℂ) :=
  onePointComplexEquivSphere.isEmbedding.metrizableSpace

private theorem onePointComplex_firstCountable : FirstCountableTopology (OnePoint ℂ) :=
  let _ : TopologicalSpace.MetrizableSpace (OnePoint ℂ) := onePointComplex_metrizable
  inferInstance

/-- The landing set (cluster set as `t → 1⁻`) of a curve `γ : ℝ → OnePoint ℂ` along `𝓝[<] 1`. -/
def curveLandingSet (γ : ℝ → OnePoint ℂ) : Set (OnePoint ℂ) :=
  {v : OnePoint ℂ | MapClusterPt v (𝓝[<] (1 : ℝ)) γ}

theorem curveLandingSet_def (γ : ℝ → OnePoint ℂ) :
    curveLandingSet γ = {v : OnePoint ℂ | MapClusterPt v (𝓝[<] (1 : ℝ)) γ} := rfl

@[simp, grind =]
theorem mem_curveLandingSet_iff {γ : ℝ → OnePoint ℂ} {v : OnePoint ℂ} :
    v ∈ curveLandingSet γ ↔ MapClusterPt v (𝓝[<] (1 : ℝ)) γ := Iff.rfl

/-- `CurveLandsAt γ v` holds when `γ t → v` as `t → 1⁻`. -/
def CurveLandsAt (γ : ℝ → OnePoint ℂ) (v : OnePoint ℂ) : Prop :=
  Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 v)

theorem curveLandsAt_def (γ : ℝ → OnePoint ℂ) (v : OnePoint ℂ) :
    CurveLandsAt γ v ↔ Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 v) := Iff.rfl

@[simp, grind =]
theorem curveLandsAt_iff {γ : ℝ → OnePoint ℂ} {v : OnePoint ℂ} :
    CurveLandsAt γ v ↔ Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 v) := Iff.rfl

/-- `IsAccessibleBoundaryPt U v` asserts that `v ∈ frontier U` is the landing point of a
continuous curve `[0, 1) → U`. -/
def IsAccessibleBoundaryPt (U : Set (OnePoint ℂ)) (v : OnePoint ℂ) : Prop :=
  v ∈ frontier U ∧
    ∃ γ : ℝ → OnePoint ℂ, ContinuousOn γ (Ico 0 1) ∧ MapsTo γ (Ico 0 1) U ∧ CurveLandsAt γ v

theorem isAccessibleBoundaryPt_def (U : Set (OnePoint ℂ)) (v : OnePoint ℂ) :
    IsAccessibleBoundaryPt U v ↔ v ∈ frontier U ∧ ∃ γ : ℝ → OnePoint ℂ,
      ContinuousOn γ (Ico 0 1) ∧ MapsTo γ (Ico 0 1) U ∧ CurveLandsAt γ v := Iff.rfl

@[simp, grind =]
theorem isAccessibleBoundaryPt_iff {U : Set (OnePoint ℂ)} {v : OnePoint ℂ} :
    IsAccessibleBoundaryPt U v ↔ v ∈ frontier U ∧ ∃ γ : ℝ → OnePoint ℂ,
      ContinuousOn γ (Ico 0 1) ∧ MapsTo γ (Ico 0 1) U ∧ CurveLandsAt γ v := Iff.rfl

/-- Sequential characterization of `Complex.curveLandingSet`: `v ∈ curveLandingSet γ` iff there
exists a sequence `t_n ∈ [0, 1)` converging to `1` such that `γ (t_n) → v`. -/
theorem mem_curveLandingSet_iff_exists_seq {γ : ℝ → OnePoint ℂ} {v : OnePoint ℂ} :
    v ∈ curveLandingSet γ ↔
      ∃ t : ℕ → ℝ, (∀ n, t n ∈ Ico (0 : ℝ) 1) ∧ Tendsto t atTop (𝓝 1) ∧
        Tendsto (γ ∘ t) atTop (𝓝 v) := by
  have _ : FirstCountableTopology (OnePoint ℂ) := onePointComplex_firstCountable
  constructor
  · intro hv
    obtain ⟨t, hγt, ht1⟩ := hv.exists_seq_tendsto
    have hmem : ∀ᶠ n in atTop, t n ∈ Ico (0 : ℝ) 1 := ht1.eventually (Ico_mem_nhdsLT zero_lt_one)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
    exact ⟨fun n ↦ t (n + N), fun n ↦ hN (n + N) (Nat.le_add_left N n),
      (tendsto_nhdsWithin_iff.mp ht1).1.comp (tendsto_add_atTop_nat N),
      hγt.comp (tendsto_add_atTop_nat N)⟩
  · rintro ⟨t, ht_mem, ht_1, hγ⟩
    rw [mem_curveLandingSet_iff, mapClusterPt_iff_frequently]
    intro s hs
    rw [frequently_iff]
    intro U hU
    obtain ⟨a, ha1, haU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
    have hev : ∀ᶠ n in atTop, t n ∈ Ioo a 1 ∧ γ (t n) ∈ s :=
      ((ht_1.eventually (Ioi_mem_nhds ha1)).and (.of_forall fun n ↦ (ht_mem n).2)).and
        (hγ.eventually hs)
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    exact ⟨t n, haU hn1, hn2⟩

/-- The landing set of any curve in `OnePoint ℂ` is closed. -/
theorem isClosed_curveLandingSet (γ : ℝ → OnePoint ℂ) : IsClosed (curveLandingSet γ) :=
  isClosed_setOfPred_clusterPt (f := map γ (𝓝[<] (1 : ℝ)))

/-- The landing set of any curve in `OnePoint ℂ` is compact. -/
theorem isCompact_curveLandingSet (γ : ℝ → OnePoint ℂ) : IsCompact (curveLandingSet γ) :=
  (isClosed_curveLandingSet γ).isCompact

/-- Every curve `γ : ℝ → OnePoint ℂ` has a nonempty landing set. -/
theorem nonempty_curveLandingSet (γ : ℝ → OnePoint ℂ) : (curveLandingSet γ).Nonempty := by
  obtain ⟨v, _, hv⟩ :=
    isCompact_univ.exists_clusterPt (f := map γ (𝓝[<] (1 : ℝ))) (by simp)
  exact ⟨v, hv⟩

/-- The landing set of a curve continuous on `[0, 1)` is connected. -/
theorem isConnected_curveLandingSet {γ : ℝ → OnePoint ℂ} (hγ : ContinuousOn γ (Ico 0 1)) :
    IsConnected (curveLandingSet γ) := by
  refine ⟨nonempty_curveLandingSet γ, ?_⟩
  let K : ℕ → Set (OnePoint ℂ) := fun n ↦
    closure (γ '' Ico (1 - 1 / ((n : ℝ) + 1)) 1)
  have hK_anti : Antitone K := fun m n hmn ↦ closure_mono (image_mono (Ico_subset_Ico_left (by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact sub_le_sub_left (one_div_le_one_div_of_le hm hle) 1)))
  have hK_comp : ∀ n, IsCompact (K n) := fun _ ↦ isClosed_closure.isCompact
  have hK_pre : ∀ n, IsPreconnected (K n) := fun n ↦ by
    have hsub : Ico (1 - 1 / ((n : ℝ) + 1)) (1 : ℝ) ⊆ Ico 0 1 := Ico_subset_Ico_left (by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn (by positivity)
      linarith)
    exact (isPreconnected_Ico.image _ (hγ.mono hsub)).closure
  have hL_eq : curveLandingSet γ = ⋂ n : ℕ, K n := by
    ext v
    simp only [mem_curveLandingSet_iff, mem_iInter, K]
    constructor
    · intro hv n
      rw [mem_closure_iff_nhds]
      intro U hU
      have hIco : Ico (1 - 1 / ((n : ℝ) + 1)) (1 : ℝ) ∈ 𝓝[<] (1 : ℝ) :=
        Ico_mem_nhdsLT (sub_lt_self 1 (by positivity))
      obtain ⟨t, htU, htI⟩ :=
        ((mapClusterPt_iff_frequently.mp hv U hU).and_eventually hIco).exists
      exact ⟨γ t, htU, mem_image_of_mem γ htI⟩
    · intro hv
      rw [mapClusterPt_iff_frequently]
      intro U hU
      rw [frequently_iff]
      intro V hV
      obtain ⟨a, ha1, haV⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hV
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ha1)
      have hv_cl := mem_closure_iff_nhds.mp (hv n) U hU
      obtain ⟨_, hyU, t, htI, rfl⟩ := hv_cl
      exact ⟨t, haV ⟨by linarith [htI.1, hn], htI.2⟩, hyU⟩
  rw [hL_eq]
  exact TauCeti.isPreconnected_iInter_of_directed hK_anti.directed_ge hK_comp hK_pre

/-- A curve in `OnePoint ℂ` tends to `v` as `t → 1⁻` iff its landing set equals `{v}`. -/
theorem curveLandingSet_eq_singleton_iff_tendsto {γ : ℝ → OnePoint ℂ} {v : OnePoint ℂ} :
    curveLandingSet γ = {v} ↔ Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 v) := by
  constructor
  · intro h
    refine tendsto_nhds_of_unique_mapClusterPt fun w hw ↦ ?_
    have hmem : w ∈ curveLandingSet γ := hw
    rwa [h, mem_singleton_iff] at hmem
  · intro ht
    ext w
    simp only [mem_curveLandingSet_iff, mem_singleton_iff]
    exact ⟨fun hw ↦ eq_of_nhds_neBot (ClusterPt.mono hw ht), fun hw ↦ hw ▸ ht.mapClusterPt⟩

/-- A curve lands at `v` iff its landing set equals `{v}`. -/
theorem curveLandsAt_iff_curveLandingSet_eq_singleton {γ : ℝ → OnePoint ℂ} {v : OnePoint ℂ} :
    CurveLandsAt γ v ↔ curveLandingSet γ = {v} :=
  curveLandingSet_eq_singleton_iff_tendsto.symm

end LandingSets

/-! ### Section 2: Radial Segments, Stolz Angles, Möbius/Cayley Charts, and Generalized Regions -/

section GeneralizedStolz

/-- The radial segment of length `ρ` ending at `ξ`: `{z | ∃ r ∈ Ioo (1 - ρ) 1, z = r * ξ}`. -/
def radialSegment (ρ : ℝ) (ξ : ℂ) : Set ℂ :=
  {z : ℂ | ∃ r ∈ Ioo (1 - ρ) 1, z = (r : ℂ) * ξ}

theorem radialSegment_def (ρ : ℝ) (ξ : ℂ) :
    radialSegment ρ ξ = {z : ℂ | ∃ r ∈ Ioo (1 - ρ) 1, z = (r : ℂ) * ξ} := rfl

@[simp, grind =]
theorem mem_radialSegment_iff {ρ : ℝ} {ξ z : ℂ} :
    z ∈ radialSegment ρ ξ ↔ ∃ r ∈ Ioo (1 - ρ) 1, z = (r : ℂ) * ξ := Iff.rfl

/-- The Stolz angle of half-aperture `α` and depth `ρ` at boundary point `ξ`, intersected with
the horocycle `‖z - ξ / 2‖ < 1 / 2` so that it is path-connected for all `α ∈ (0, π/2)` and
`ρ > 0` while preserving the exact approach filter at `ξ`. -/
def diskStolzAngle (α ρ : ℝ) (ξ : ℂ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | |arg (1 - z / ξ)| < α ∧ 1 - ρ < ‖z‖ ∧ ‖z - ξ / 2‖ < 1 / 2}

theorem diskStolzAngle_def (α ρ : ℝ) (ξ : ℂ) :
    diskStolzAngle α ρ ξ =
      {z ∈ ball (0 : ℂ) 1 | |arg (1 - z / ξ)| < α ∧ 1 - ρ < ‖z‖ ∧ ‖z - ξ / 2‖ < 1 / 2} := rfl

@[simp, grind =]
theorem mem_diskStolzAngle_iff {α ρ : ℝ} {ξ z : ℂ} :
    z ∈ diskStolzAngle α ρ ξ ↔
      z ∈ ball (0 : ℂ) 1 ∧ |arg (1 - z / ξ)| < α ∧ 1 - ρ < ‖z‖ ∧ ‖z - ξ / 2‖ < 1 / 2 := Iff.rfl

/-- Upper half-plane radial segment of height `ρ` ending at `x ∈ ℝ`. -/
def uhpRadialSegment (ρ : ℝ) (x : ℝ) : Set ℂ :=
  {w : ℂ | 0 < w.im ∧ w.im < ρ ∧ w.re = x}

theorem uhpRadialSegment_def (ρ : ℝ) (x : ℝ) :
    uhpRadialSegment ρ x = {w : ℂ | 0 < w.im ∧ w.im < ρ ∧ w.re = x} := rfl

@[simp, grind =]
theorem mem_uhpRadialSegment_iff {ρ x : ℝ} {w : ℂ} :
    w ∈ uhpRadialSegment ρ x ↔ 0 < w.im ∧ w.im < ρ ∧ w.re = x := Iff.rfl

/-- Upper half-plane Stolz angle of half-aperture `α` and height `ρ` at `x ∈ ℝ`. -/
def uhpStolzAngle (α ρ : ℝ) (x : ℝ) : Set ℂ :=
  {w : ℂ | 0 < w.im ∧ w.im < ρ ∧ |w.re - x| / w.im < Real.tan α}

theorem uhpStolzAngle_def (α ρ : ℝ) (x : ℝ) :
    uhpStolzAngle α ρ x = {w : ℂ | 0 < w.im ∧ w.im < ρ ∧ |w.re - x| / w.im < Real.tan α} := rfl

@[simp, grind =]
theorem mem_uhpStolzAngle_iff {α ρ x : ℝ} {w : ℂ} :
    w ∈ uhpStolzAngle α ρ x ↔ 0 < w.im ∧ w.im < ρ ∧ |w.re - x| / w.im < Real.tan α := Iff.rfl

/-- Involutive disc Möbius map `z ↦ (p - z) / (1 - conj p * z)`. -/
def diskInvolMobius (p z : ℂ) : ℂ :=
  (p - z) / (1 - starRingEnd ℂ p * z)

theorem diskInvolMobius_def (p z : ℂ) :
    diskInvolMobius p z = (p - z) / (1 - starRingEnd ℂ p * z) := rfl

@[simp]
theorem diskInvolMobius_zero (z : ℂ) : diskInvolMobius 0 z = -z := by
  simp [diskInvolMobius]

@[simp]
theorem diskInvolMobius_apply_zero (p : ℂ) : diskInvolMobius p 0 = p := by
  simp [diskInvolMobius]

@[simp]
theorem diskInvolMobius_self (p : ℂ) : diskInvolMobius p p = 0 := by
  simp [diskInvolMobius]

/-- Rotated Cayley map `z ↦ I * ((p + z) / (p - z))` mapping `ball 0 1` onto the upper half-plane
and sending `p ∈ sphere 0 1` to `∞` (and `-p` to `0`). -/
def cayleyAt (p z : ℂ) : ℂ :=
  I * ((p + z) / (p - z))

theorem cayleyAt_def (p z : ℂ) : cayleyAt p z = I * ((p + z) / (p - z)) := rfl

/-- Inverse of `Complex.cayleyAt p`: `w ↦ p * ((w - I) / (w + I))`. -/
def cayleyAtInv (p w : ℂ) : ℂ :=
  p * ((w - I) / (w + I))

theorem cayleyAtInv_def (p w : ℂ) : cayleyAtInv p w = p * ((w - I) / (w + I)) := rfl

/-- Generalized radial segment at `ξ ∈ sphere 0 1` relative to basepoint `p ∈ closedBall 0 1`.
For `p ∈ ball 0 1`, it is the preimage under `diskInvolMobius p` of
`radialSegment ρ (diskInvolMobius p ξ)` intersected with `ball 0 1`. For `p ∈ sphere 0 1`, it is
the preimage under `cayleyAt p` of `uhpRadialSegment ρ ((cayleyAt p ξ).re)`. -/
def genRadialSegment (ρ : ℝ) (ξ p : ℂ) : Set ℂ :=
  if ‖p‖ < 1 then
    ball (0 : ℂ) 1 ∩ diskInvolMobius p ⁻¹' radialSegment ρ (diskInvolMobius p ξ)
  else
    ball (0 : ℂ) 1 ∩ cayleyAt p ⁻¹' uhpRadialSegment ρ ((cayleyAt p ξ).re)

/-- Generalized Stolz angle at `ξ ∈ sphere 0 1` relative to basepoint `p ∈ closedBall 0 1`. -/
def genStolzAngle (α ρ : ℝ) (ξ p : ℂ) : Set ℂ :=
  if ‖p‖ < 1 then
    ball (0 : ℂ) 1 ∩ diskInvolMobius p ⁻¹' diskStolzAngle α ρ (diskInvolMobius p ξ)
  else
    ball (0 : ℂ) 1 ∩ cayleyAt p ⁻¹' uhpStolzAngle α ρ ((cayleyAt p ξ).re)

theorem genRadialSegment_def (ρ : ℝ) (ξ p : ℂ) :
    genRadialSegment ρ ξ p =
      if ‖p‖ < 1 then
        ball (0 : ℂ) 1 ∩ diskInvolMobius p ⁻¹' radialSegment ρ (diskInvolMobius p ξ)
      else
        ball (0 : ℂ) 1 ∩ cayleyAt p ⁻¹' uhpRadialSegment ρ ((cayleyAt p ξ).re) := rfl

theorem genStolzAngle_def (α ρ : ℝ) (ξ p : ℂ) :
    genStolzAngle α ρ ξ p =
      if ‖p‖ < 1 then
        ball (0 : ℂ) 1 ∩ diskInvolMobius p ⁻¹' diskStolzAngle α ρ (diskInvolMobius p ξ)
      else
        ball (0 : ℂ) 1 ∩ cayleyAt p ⁻¹' uhpStolzAngle α ρ ((cayleyAt p ξ).re) := rfl

@[simp]
theorem genRadialSegment_subset_ball (ρ : ℝ) (ξ p : ℂ) :
    genRadialSegment ρ ξ p ⊆ ball (0 : ℂ) 1 := by
  rw [genRadialSegment_def]; split_ifs <;> exact inter_subset_left

@[simp]
theorem genStolzAngle_subset_ball (α ρ : ℝ) (ξ p : ℂ) :
    genStolzAngle α ρ ξ p ⊆ ball (0 : ℂ) 1 := by
  rw [genStolzAngle_def]; split_ifs <;> exact inter_subset_left

/-! #### Möbius involution and Cayley chart API -/

/-- `diskInvolMobius p` maps the open unit disc into itself when `‖p‖ < 1`. -/
theorem norm_diskInvolMobius_lt_one {p z : ℂ} (hp : ‖p‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskInvolMobius p z‖ < 1 := by
  have hpz : ‖(z - p) / (1 - starRingEnd ℂ p * z)‖ < 1 := by
    rw [← TauCeti.pseudoHyperbolicExpr_def]
    exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz hp
  simpa [diskInvolMobius, norm_div, norm_sub_rev] using hpz

/-- `diskInvolMobius p` maps the unit circle into itself when `‖p‖ < 1`. -/
theorem norm_diskInvolMobius_eq_one {p ξ : ℂ} (hp : ‖p‖ < 1) (hξ : ‖ξ‖ = 1) :
    ‖diskInvolMobius p ξ‖ = 1 := by
  have hden := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hξ.le hp
  rw [diskInvolMobius, norm_div, div_eq_one_iff_eq hden.ne', ← sq_eq_sq₀ (norm_nonneg _) hden.le]
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub ξ p
  have h1 : 1 - ‖ξ‖ ^ 2 = 0 := by rw [hξ]; norm_num
  rw [h1, zero_mul] at hid
  rw [show ‖p - ξ‖ = ‖ξ - p‖ from norm_sub_rev p ξ]; linarith

/-- `diskInvolMobius p` is an involution on `closedBall 0 1` when `‖p‖ < 1`. -/
theorem diskInvolMobius_invol {p z : ℂ} (hp : ‖p‖ < 1) (hz : ‖z‖ ≤ 1) :
    diskInvolMobius p (diskInvolMobius p z) = z := by
  have hden : 1 - starRingEnd ℂ p * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz hp
  have hp2 : p * starRingEnd ℂ p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
  have hne : (1 : ℂ) - ((‖p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ne_eq, Complex.ofReal_eq_zero]
    nlinarith [norm_nonneg p]
  have hsub : 1 - starRingEnd ℂ p * diskInvolMobius p z =
      (1 - ((‖p‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ p * z) := by
    rw [diskInvolMobius]
    calc 1 - starRingEnd ℂ p * ((p - z) / (1 - starRingEnd ℂ p * z))
        = (1 - starRingEnd ℂ p * z) / (1 - starRingEnd ℂ p * z) -
            (starRingEnd ℂ p * (p - z)) / (1 - starRingEnd ℂ p * z) := by
          rw [div_self hden, mul_div_assoc]
      _ = ((1 - starRingEnd ℂ p * z) - starRingEnd ℂ p * (p - z)) /
            (1 - starRingEnd ℂ p * z) := div_sub_div_same _ _ _
      _ = (1 - ((‖p‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ p * z) := by
          congr 1; linear_combination hp2.symm
  have hnum : p - diskInvolMobius p z =
      (1 - ((‖p‖ ^ 2 : ℝ) : ℂ)) * z / (1 - starRingEnd ℂ p * z) := by
    rw [diskInvolMobius, sub_div' hden]
    congr 1
    linear_combination -z * hp2
  rw [diskInvolMobius, hnum, hsub]
  rw [div_div_div_cancel_right₀ hden, mul_div_cancel_left₀ _ hne]

/-- `diskInvolMobius p` maps `ball 0 1` bijectively onto `ball 0 1`. -/
theorem bijOn_diskInvolMobius_ball {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1) :
    BijOn (diskInvolMobius p) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hp1 : ‖p‖ < 1 := mem_ball_zero_iff.mp hp
  refine ⟨fun z hz ↦ mem_ball_zero_iff.mpr (norm_diskInvolMobius_lt_one hp1
      (mem_ball_zero_iff.mp hz)),
    fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ⟨diskInvolMobius p w,
      mem_ball_zero_iff.mpr (norm_diskInvolMobius_lt_one hp1 (mem_ball_zero_iff.mp hw)),
      diskInvolMobius_invol hp1 (mem_ball_zero_iff.mp hw).le⟩⟩
  calc z₁ = diskInvolMobius p (diskInvolMobius p z₁) :=
      (diskInvolMobius_invol hp1 (mem_ball_zero_iff.mp hz₁).le).symm
    _ = diskInvolMobius p (diskInvolMobius p z₂) := by rw [heq]
    _ = z₂ := diskInvolMobius_invol hp1 (mem_ball_zero_iff.mp hz₂).le

/-- `diskInvolMobius p` maps `sphere 0 1` bijectively onto `sphere 0 1`. -/
theorem bijOn_diskInvolMobius_sphere {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1) :
    BijOn (diskInvolMobius p) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
  have hp1 : ‖p‖ < 1 := mem_ball_zero_iff.mp hp
  refine ⟨fun z hz ↦ mem_sphere_zero_iff_norm.mpr (norm_diskInvolMobius_eq_one hp1
      (mem_sphere_zero_iff_norm.mp hz)),
    fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ⟨diskInvolMobius p w,
      mem_sphere_zero_iff_norm.mpr (norm_diskInvolMobius_eq_one hp1
        (mem_sphere_zero_iff_norm.mp hw)),
      diskInvolMobius_invol hp1 (mem_sphere_zero_iff_norm.mp hw).le⟩⟩
  calc z₁ = diskInvolMobius p (diskInvolMobius p z₁) :=
      (diskInvolMobius_invol hp1 (mem_sphere_zero_iff_norm.mp hz₁).le).symm
    _ = diskInvolMobius p (diskInvolMobius p z₂) := by rw [heq]
    _ = z₂ := diskInvolMobius_invol hp1 (mem_sphere_zero_iff_norm.mp hz₂).le

/-- Continuity of `diskInvolMobius p` on the closed unit disc `closedBall 0 1`. -/
theorem continuousOn_diskInvolMobius {p : ℂ} (hp : ‖p‖ < 1) :
    ContinuousOn (diskInvolMobius p) (closedBall (0 : ℂ) 1) := by
  refine ContinuousOn.div (continuousOn_const.sub continuousOn_id)
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun z hz ↦ ?_
  exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.mp hz) hp

/-- Complex differentiability of `diskInvolMobius p` on `ball 0 1`. -/
theorem differentiableOn_diskInvolMobius {p : ℂ} (hp : ‖p‖ < 1) :
    DifferentiableOn ℂ (diskInvolMobius p) (ball (0 : ℂ) 1) := by
  refine DifferentiableOn.div ((differentiableOn_const p).sub differentiableOn_id)
    ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
    fun z hz ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hz).le hp

/-- Formula for the imaginary part of `cayleyAt p z` when `‖p‖ = 1` and `z ≠ p`. -/
theorem cayleyAt_im {p z : ℂ} (hp : ‖p‖ = 1) (hz : z ≠ p) :
    (cayleyAt p z).im = (1 - ‖z‖ ^ 2) / ‖p - z‖ ^ 2 * 1 := by
  have hpz : p - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [cayleyAt, mul_comm I _, Complex.mul_I_im, div_re, Complex.normSq_eq_norm_sq,
    ← add_div, add_re, sub_re, add_im, sub_im]
  have h1 : (p.re + z.re) * (p.re - z.re) + (p.im + z.im) * (p.im - z.im) =
      ‖p‖ ^ 2 - ‖z‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h1, hp, one_pow, mul_one]

/-- `cayleyAt p z` lies in the upper half-plane iff `z ∈ ball 0 1`. -/
theorem cayleyAt_im_pos_iff {p z : ℂ} (hp : ‖p‖ = 1) (hz : z ≠ p) :
    0 < (cayleyAt p z).im ↔ z ∈ ball (0 : ℂ) 1 := by
  have hpos : 0 < ‖p - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))
  rw [cayleyAt_im hp hz, mul_one, div_pos_iff_of_pos_right hpos, sub_pos,
    sq_lt_one_iff_abs_lt_one, abs_norm, mem_ball_zero_iff]

/-- `cayleyAt p` maps `sphere 0 1 \ {p}` to `ℝ` (imaginary part `0`). -/
theorem cayleyAt_im_eq_zero {p ξ : ℂ} (hp : ‖p‖ = 1) (hξ : ‖ξ‖ = 1) (hξp : ξ ≠ p) :
    (cayleyAt p ξ).im = 0 := by
  rw [cayleyAt_im hp hξp, hξ, one_pow, sub_self, zero_div, zero_mul]

/-- Left inverse identity `cayleyAtInv p (cayleyAt p z) = z`. -/
theorem cayleyAtInv_cayleyAt {p z : ℂ} (hz : z ≠ p) (hp0 : p ≠ 0) :
    cayleyAtInv p (cayleyAt p z) = z := by
  have hpz : p - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hnum : cayleyAt p z - I = 2 * I * z / (p - z) := by
    rw [cayleyAt]; field_simp [hpz]; ring
  have hden : cayleyAt p z + I = 2 * I * p / (p - z) := by
    rw [cayleyAt]; field_simp [hpz]; ring
  rw [cayleyAtInv, hnum, hden]
  field_simp [hpz, hp0, I_ne_zero]

/-- Right inverse identity `cayleyAt p (cayleyAtInv p w) = w`. -/
theorem cayleyAt_cayleyAtInv {p w : ℂ} (hw : w + I ≠ 0) (hp0 : p ≠ 0) :
    cayleyAt p (cayleyAtInv p w) = w := by
  have hnum : p + cayleyAtInv p w = 2 * p * w / (w + I) := by
    rw [cayleyAtInv]; field_simp [hw]; ring
  have hden : p - cayleyAtInv p w = 2 * I * p / (w + I) := by
    rw [cayleyAtInv]; field_simp [hw]; ring
  rw [cayleyAt, hnum, hden]
  field_simp [hw, hp0, I_ne_zero]

/-- `cayleyAtInv p` maps the upper half-plane into `ball 0 1`. -/
theorem cayleyAtInv_mem_ball {p w : ℂ} (hp : ‖p‖ = 1) (hw : 0 < w.im) :
    cayleyAtInv p w ∈ ball (0 : ℂ) 1 := by
  have hwI : w + I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hsq : ‖w + I‖ ^ 2 = ‖w - I‖ ^ 2 + 4 * w.im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im,
      I_re, I_im]; ring
  rw [mem_ball_zero_iff, cayleyAtInv, norm_mul, hp, one_mul, norm_div,
    div_lt_one (norm_pos_iff.mpr hwI), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hsq]
  linarith

/-- `cayleyAt p` maps `ball 0 1` bijectively onto the upper half-plane. -/
theorem bijOn_cayleyAt_ball {p : ℂ} (hp : ‖p‖ = 1) :
    BijOn (cayleyAt p) (ball (0 : ℂ) 1) {w : ℂ | 0 < w.im} := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (hp ▸ one_ne_zero)
  refine ⟨fun z hz ↦ (cayleyAt_im_pos_iff hp fun h ↦ ?_).mpr hz,
      fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ⟨cayleyAtInv p w, cayleyAtInv_mem_ball hp hw,
        cayleyAt_cayleyAtInv (fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith [mem_ofPred_eq.mp hw]) hp0⟩⟩
  · subst h; rw [mem_ball_zero_iff, hp] at hz; exact lt_irrefl 1 hz
  · have hz1p : z₁ ≠ p := fun h ↦ by subst h; rw [mem_ball_zero_iff, hp] at hz₁; linarith
    have hz2p : z₂ ≠ p := fun h ↦ by subst h; rw [mem_ball_zero_iff, hp] at hz₂; linarith
    calc z₁ = cayleyAtInv p (cayleyAt p z₁) := (cayleyAtInv_cayleyAt hz1p hp0).symm
      _ = cayleyAtInv p (cayleyAt p z₂) := by rw [heq]
      _ = z₂ := cayleyAtInv_cayleyAt hz2p hp0

/-- Continuity of `cayleyAt p` away from the pole `p`. -/
theorem continuousOn_cayleyAt (p : ℂ) :
    ContinuousOn (cayleyAt p) (closedBall (0 : ℂ) 1 \ {p}) := by
  refine ContinuousOn.mul continuousOn_const
    ((continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
      fun _ hz ↦ sub_ne_zero.mpr (Ne.symm hz.2))

/-- Complex differentiability of `cayleyAt p` on `ball 0 1` when `‖p‖ = 1`. -/
theorem differentiableOn_cayleyAt {p : ℂ} (hp : ‖p‖ = 1) :
    DifferentiableOn ℂ (cayleyAt p) (ball (0 : ℂ) 1) := by
  refine DifferentiableOn.const_mul
    (((differentiableOn_const p).add differentiableOn_id).div
      ((differentiableOn_const p).sub differentiableOn_id) fun z hz h ↦ ?_) I
  have h' : p = z := sub_eq_zero.mp h
  rw [mem_ball_zero_iff, ← h', hp] at hz
  exact lt_irrefl 1 hz

/-- Continuity of `cayleyAtInv p` on the closed upper half-plane `{w | 0 ≤ w.im}`. -/
theorem continuousOn_cayleyAtInv (p : ℂ) :
    ContinuousOn (cayleyAtInv p) {w : ℂ | 0 ≤ w.im} := by
  refine ContinuousOn.mul continuousOn_const
    ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.add continuousOn_const)
      fun _ hw h ↦ by have := congrArg Complex.im h; simp at this; linarith [mem_ofPred_eq.mp hw])

/-- Complex differentiability of `cayleyAtInv p` on the open upper half-plane. -/
theorem differentiableOn_cayleyAtInv (p : ℂ) :
    DifferentiableOn ℂ (cayleyAtInv p) {w : ℂ | 0 < w.im} := by
  refine DifferentiableOn.const_mul
    ((differentiableOn_id.sub (differentiableOn_const I)).div
      (differentiableOn_id.add (differentiableOn_const I)) fun _ hw h ↦ by
        have := congrArg Complex.im h; simp at this; linarith [mem_ofPred_eq.mp hw]) p

/-! #### Zero-basepoint identities, openness, path-connectedness, and intersections -/

/-- `genRadialSegment ρ ξ 0` reduces to `radialSegment ρ ξ` for `ρ ≤ 1` and `‖ξ‖ = 1`. -/
@[simp]
theorem genRadialSegment_zero {ρ : ℝ} (hρ : ρ ≤ 1) (ξ : ℂ) (hξ : ‖ξ‖ = 1) :
    genRadialSegment ρ ξ 0 = radialSegment ρ ξ := by
  simp only [genRadialSegment_def, norm_zero, zero_lt_one, ↓reduceIte]
  ext z
  simp only [mem_inter_iff, mem_ball_zero_iff, mem_preimage, diskInvolMobius_zero,
    mem_radialSegment_iff]
  constructor
  · rintro ⟨_, r, hr, hrz⟩
    refine ⟨r, hr, ?_⟩
    have := congrArg Neg.neg hrz
    simpa [neg_mul] using this
  · rintro ⟨r, hr, rfl⟩
    have hr0 : 0 ≤ r := by linarith [hr.1]
    refine ⟨?_, r, hr, by ring⟩
    rw [norm_mul, Complex.norm_of_nonneg hr0, hξ, mul_one]; exact hr.2

/-- `genStolzAngle α ρ ξ 0` reduces to `diskStolzAngle α ρ ξ`. -/
@[simp]
theorem genStolzAngle_zero (α ρ : ℝ) (ξ : ℂ) :
    genStolzAngle α ρ ξ 0 = diskStolzAngle α ρ ξ := by
  simp only [genStolzAngle_def, norm_zero, zero_lt_one, ↓reduceIte]
  ext z
  simp only [mem_inter_iff, mem_ball_zero_iff, mem_preimage, diskInvolMobius_zero,
    mem_diskStolzAngle_iff]
  have hhor_eq : ‖-z - (-ξ) / 2‖ = ‖z - ξ / 2‖ := by
    rw [show -z - (-ξ) / 2 = -(z - ξ / 2) by ring, norm_neg]
  constructor
  · rintro ⟨hz, -, harg, hnorm, hhor⟩
    exact ⟨hz, by simpa [div_neg, neg_div, sub_neg_eq_add] using harg,
      by simpa using hnorm, by rwa [hhor_eq] at hhor⟩
  · rintro ⟨hz, harg, hnorm, hhor⟩
    exact ⟨hz, by simpa [norm_neg] using hz,
      by simpa [div_neg, neg_div, sub_neg_eq_add] using harg,
      by simpa [norm_neg] using hnorm, by rwa [hhor_eq]⟩

/-- Inclusion `radialSegment ρ ξ ⊆ diskStolzAngle α ρ ξ` for `0 < α` and `ρ ≤ 1`. -/
theorem radialSegment_subset_diskStolzAngle {α ρ : ℝ} (hα : 0 < α) (hρ : ρ ≤ 1)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    radialSegment ρ ξ ⊆ diskStolzAngle α ρ ξ := by
  rintro z ⟨r, ⟨hr0, hr1⟩, rfl⟩
  have hr_nn : 0 ≤ r := by linarith
  have hnorm : ‖(r : ℂ) * ξ‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr_nn, hξ, mul_one]
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)
  have hsub : 1 - ((r : ℂ) * ξ) / ξ = ((1 - r : ℝ) : ℂ) := by
    rw [mul_div_cancel_right₀ _ hξ0]; push_cast; ring
  have hhor : ‖(r : ℂ) * ξ - ξ / 2‖ < 1 / 2 := by
    rw [show (r : ℂ) * ξ - ξ / 2 = ((r - 1 / 2 : ℝ) : ℂ) * ξ by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, hξ, mul_one, abs_lt]
    constructor <;> linarith
  refine ⟨by rw [mem_ball_zero_iff, hnorm]; exact hr1, ?_, ?_, hhor⟩
  · rw [hsub, arg_ofReal_of_nonneg (sub_nonneg.mpr hr1.le), abs_zero]; exact hα
  · rwa [hnorm]

/-- Inclusion `uhpRadialSegment ρ x ⊆ uhpStolzAngle α ρ x` for `α ∈ Ioo 0 (π / 2)`. -/
theorem uhpRadialSegment_subset_uhpStolzAngle {α ρ x : ℝ} (hα : α ∈ Ioo 0 (π / 2)) :
    uhpRadialSegment ρ x ⊆ uhpStolzAngle α ρ x := by
  rintro w ⟨hw0, hwρ, hwx⟩
  refine ⟨hw0, hwρ, ?_⟩
  rw [hwx, sub_self, abs_zero, zero_div]
  exact Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2

/-- Openness of `uhpStolzAngle α ρ x`. -/
theorem isOpen_uhpStolzAngle (α ρ x : ℝ) : IsOpen (uhpStolzAngle α ρ x) := by
  have h1 : IsOpen {w : ℂ | 0 < w.im ∧ w.im < ρ} :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have h2 : IsOpen {w : ℂ | 0 < w.im ∧ |w.re - x| < Real.tan α * w.im} :=
    (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt (continuous_re.sub continuous_const).abs (continuous_const.mul continuous_im))
  convert h1.inter h2 using 1
  ext w
  simp only [mem_uhpStolzAngle_iff, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hw0, hwρ, hlt⟩
    exact ⟨⟨hw0, hwρ⟩, hw0, (div_lt_iff₀ hw0).mp hlt⟩
  · rintro ⟨⟨hw0, hwρ⟩, _, hlt⟩
    exact ⟨hw0, hwρ, (div_lt_iff₀ hw0).mpr hlt⟩

theorem isOpen_diskStolzAngle {α ρ : ℝ} {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    IsOpen (diskStolzAngle α ρ ξ) := by
  have hS : IsOpen (ball (0 : ℂ) 1 ∩ {z : ℂ | 1 - ρ < ‖z‖} ∩
      {z : ℂ | ‖z - ξ / 2‖ < 1 / 2}) :=
    (isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hcont : ContinuousOn (fun z : ℂ ↦ |arg (1 - z / ξ)|) (ball (0 : ℂ) 1) := by
    intro z hz
    have hslit : 1 - z / ξ ∈ slitPlane := by
      left
      rw [sub_re, one_re]
      have hle : (z / ξ).re ≤ ‖z / ξ‖ := Complex.re_le_norm _
      have hz1 : ‖z / ξ‖ < 1 := by
        rw [norm_div, hξ, div_one]; exact mem_ball_zero_iff.mp hz
      linarith
    have hsub : ContinuousAt (fun w : ℂ ↦ 1 - w / ξ) z := by fun_prop
    exact (ContinuousAt.comp (g := fun u : ℂ ↦ |arg u|) (f := fun w : ℂ ↦ 1 - w / ξ)
      (continuousAt_arg hslit).abs hsub).continuousWithinAt
  have harg : IsOpen {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ |arg (1 - z / ξ)| < α} :=
    hcont.isOpen_inter_preimage isOpen_ball isOpen_Iio
  convert hS.inter harg using 1
  ext z
  simp only [mem_diskStolzAngle_iff, mem_inter_iff, mem_ofPred_eq]
  tauto

theorem isOpen_genStolzAngle {α ρ : ℝ} {ξ p : ℂ} (hp : p ∈ closedBall (0 : ℂ) 1)
    (hξ : ξ ∈ sphere (0 : ℂ) 1) :
    IsOpen (genStolzAngle α ρ ξ p) := by
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  rw [genStolzAngle_def]
  split_ifs with hp1
  · have hM := isOpen_diskStolzAngle (α := α) (ρ := ρ)
      (norm_diskInvolMobius_eq_one hp1 hξ1)
    exact (continuousOn_diskInvolMobius hp1 |>.mono ball_subset_closedBall).isOpen_inter_preimage
      isOpen_ball hM
  · have hp_sph : ‖p‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hp) (not_lt.mp hp1)
    have hM := isOpen_uhpStolzAngle α ρ ((cayleyAt p ξ).re)
    have hcont : ContinuousOn (cayleyAt p) (ball (0 : ℂ) 1) :=
      (continuousOn_cayleyAt p).mono fun z hz ↦ ⟨ball_subset_closedBall hz, fun h ↦ by
        rw [mem_singleton_iff] at h; subst h
        rw [mem_ball_zero_iff, hp_sph] at hz; exact lt_irrefl 1 hz⟩
    exact hcont.isOpen_inter_preimage isOpen_ball hM

theorem isPathConnected_uhpStolzAngle {α ρ x : ℝ} (hα : α ∈ Ioo 0 (π / 2)) (hρ : 0 < ρ) :
    IsPathConnected (uhpStolzAngle α ρ x) := by
  have hconv : Convex ℝ (uhpStolzAngle α ρ x) := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    have him : 0 < (a • w₁ + b • w₂).im := by
      simp only [smul_im, add_im, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; subst hab; simp [hw₂.1]
      · nlinarith [hw₁.1, hw₂.1, hb]
    have him_lt : (a • w₁ + b • w₂).im < ρ := by
      simp only [smul_im, add_im, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; subst hab; simpa using hw₂.2.1
      · nlinarith [mul_lt_mul_of_pos_left hw₁.2.1 ha',
          mul_le_mul_of_nonneg_left hw₂.2.1.le hb]
    have h1 : |w₁.re - x| < Real.tan α * w₁.im := (div_lt_iff₀ hw₁.1).mp hw₁.2.2
    have h2 : |w₂.re - x| < Real.tan α * w₂.im := (div_lt_iff₀ hw₂.1).mp hw₂.2.2
    have hre : |(a • w₁ + b • w₂).re - x| < Real.tan α * (a • w₁ + b • w₂).im := by
      have hsplit : (a • w₁ + b • w₂).re - x = a * (w₁.re - x) + b * (w₂.re - x) := by
        simp only [add_re, smul_re, smul_eq_mul]
        calc a * w₁.re + b * w₂.re - x = a * w₁.re + b * w₂.re - (a + b) * x := by
              rw [hab, one_mul]
          _ = a * (w₁.re - x) + b * (w₂.re - x) := by ring
      calc |(a • w₁ + b • w₂).re - x|
          = |a * (w₁.re - x) + b * (w₂.re - x)| := by rw [hsplit]
        _ ≤ |a * (w₁.re - x)| + |b * (w₂.re - x)| := abs_add_le _ _
        _ = a * |w₁.re - x| + b * |w₂.re - x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * (Real.tan α * w₁.im) + b * (Real.tan α * w₂.im) := by
            rcases ha.eq_or_lt with rfl | ha'
            · rw [zero_add] at hab; subst hab; simpa using h2
            · nlinarith [mul_lt_mul_of_pos_left h1 ha', mul_le_mul_of_nonneg_left h2.le hb]
        _ = Real.tan α * (a • w₁ + b • w₂).im := by
            simp only [add_im, smul_im, smul_eq_mul]; ring
    exact ⟨him, him_lt, (div_lt_iff₀ him).mpr hre⟩
  refine hconv.isPathConnected ⟨(x : ℂ) + ((ρ / 2 : ℝ) : ℂ) * I, ?_⟩
  simp only [mem_uhpStolzAngle_iff, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one,
    mul_zero, add_zero, zero_add, add_re, mul_re, sub_self, abs_zero, zero_div]
  exact ⟨half_pos hρ, half_lt_self hρ, Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2⟩

private lemma horocycle_iff_re_gt_norm_sq {z : ℂ} :
    ‖z - 1 / 2‖ < 1 / 2 ↔ ‖z‖ ^ 2 < z.re := by
  have h1 : ‖z - 1 / 2‖ ^ 2 = ‖z‖ ^ 2 - z.re + 1 / 4 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im,
      show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num]
    ring
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), h1]
  constructor <;> intro h <;> linarith

private lemma mem_diskStolzAngle_one_iff {α ρ : ℝ} (hα : α ∈ Ioo 0 (π / 2)) {z : ℂ} :
    z ∈ diskStolzAngle α ρ 1 ↔
      1 - ρ < ‖z‖ ∧ ‖z‖ ^ 2 < z.re ∧ |z.im| < Real.tan α * (1 - z.re) := by
  simp only [mem_diskStolzAngle_iff, div_one, mem_ball_zero_iff]
  constructor
  · rintro ⟨hz1, harg, hnorm, hhor⟩
    have hzre : z.re < 1 := (re_le_norm z).trans_lt hz1
    have hre_pos : 0 < (1 - z).re := by simp [hzre]
    have hhor' : ‖z‖ ^ 2 < z.re := horocycle_iff_re_gt_norm_sq.mp (by simpa using hhor)
    have harg_iff : |arg (1 - z)| < α ↔ |(1 - z).im| / (1 - z).re < Real.tan α := by
      have habs : |arg (1 - z)| < π / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
      have h1z : 1 - z ≠ 0 := fun h ↦ by rw [h, zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
      have htan_eq : Real.tan (arg (1 - z)) = (1 - z).im / (1 - z).re := by
        rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg h1z]
        field_simp [norm_ne_zero_iff.mpr h1z]
      have htan_abs : Real.tan |arg (1 - z)| = |Real.tan (arg (1 - z))| := by
        rcases lt_or_ge (arg (1 - z)) 0 with h | h
        · have hneg : 0 ≤ Real.tan (-arg (1 - z)) :=
            Real.tan_nonneg_of_nonneg_of_le_pi_div_two (neg_nonneg.mpr h.le)
              (by linarith [(abs_lt.mp habs).1])
          rw [abs_of_neg h, ← neg_neg (Real.tan (arg (1 - z))), abs_neg, ← Real.tan_neg,
            abs_of_nonneg hneg]
        · rw [abs_of_nonneg h, abs_of_nonneg
            (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h (abs_lt.mp habs).2.le)]
      rw [← Real.strictMonoOn_tan.lt_iff_lt
        ⟨by linarith [abs_nonneg (arg (1 - z)), Real.pi_pos], habs⟩
        ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩, htan_abs, htan_eq, abs_div,
        abs_of_pos hre_pos]
    have htan := harg_iff.mp harg
    simp only [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg] at htan
    exact ⟨hnorm, hhor', (div_lt_iff₀ hre_pos).mp htan⟩
  · rintro ⟨hnorm, hhor, him⟩
    have hre_pos : 0 < z.re := (sq_nonneg ‖z‖).trans_lt hhor
    have hlt1 : ‖z‖ < 1 := by
      have hre_le : z.re ≤ ‖z‖ := re_le_norm z
      nlinarith
    have hzre : z.re < 1 := (re_le_norm z).trans_lt hlt1
    have h1re : 0 < (1 - z).re := by simp [hzre]
    have htan : |(1 - z).im| / (1 - z).re < Real.tan α := by
      simp only [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg]
      exact (div_lt_iff₀ h1re).mpr him
    have harg : |arg (1 - z)| < α := by
      have habs : |arg (1 - z)| < π / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1re)
      have h1z : 1 - z ≠ 0 := fun h ↦ by rw [h, zero_re] at h1re; exact lt_irrefl 0 h1re
      have htan_eq : Real.tan (arg (1 - z)) = (1 - z).im / (1 - z).re := by
        rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg h1z]
        field_simp [norm_ne_zero_iff.mpr h1z]
      have htan_abs : Real.tan |arg (1 - z)| = |Real.tan (arg (1 - z))| := by
        rcases lt_or_ge (arg (1 - z)) 0 with h | h
        · have hneg : 0 ≤ Real.tan (-arg (1 - z)) :=
            Real.tan_nonneg_of_nonneg_of_le_pi_div_two (neg_nonneg.mpr h.le)
              (by linarith [(abs_lt.mp habs).1])
          rw [abs_of_neg h, ← neg_neg (Real.tan (arg (1 - z))), abs_neg, ← Real.tan_neg,
            abs_of_nonneg hneg]
        · rw [abs_of_nonneg h, abs_of_nonneg
            (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h (abs_lt.mp habs).2.le)]
      rw [← Real.strictMonoOn_tan.lt_iff_lt
        ⟨by linarith [abs_nonneg (arg (1 - z)), Real.pi_pos], habs⟩
        ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩, htan_abs, htan_eq, abs_div,
        abs_of_pos h1re]
      exact htan
    exact ⟨hlt1, harg, hnorm, by simpa using horocycle_iff_re_gt_norm_sq.mpr hhor⟩

private lemma real_mem_diskStolzAngle_one {α ρ r : ℝ} (hα : α ∈ Ioo 0 (π / 2))
    (hr0 : max 0 (1 - ρ) < r) (hr1 : r < 1) :
    (r : ℂ) ∈ diskStolzAngle α ρ 1 := by
  have hr_pos : 0 < r := (le_max_left 0 _).trans_lt hr0
  have h1r : 1 - ρ < r := (le_max_right 0 _).trans_lt hr0
  rw [mem_diskStolzAngle_one_iff hα]
  simp only [Complex.norm_of_nonneg hr_pos.le, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
  exact ⟨h1r, by nlinarith, mul_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2) (by linarith)⟩

private lemma isPathConnected_diskStolzAngle_one {α ρ : ℝ} (hα : α ∈ Ioo 0 (π / 2))
    (hρ : 0 < ρ) :
    IsPathConnected (diskStolzAngle α ρ (1 : ℂ)) := by
  have htan : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2
  let r₀ : ℝ := 1 - min ρ 1 / 2
  have hr₀_mem : (r₀ : ℂ) ∈ diskStolzAngle α ρ 1 := by
    refine real_mem_diskStolzAngle_one hα ?_ (sub_lt_self 1 (by positivity))
    dsimp [r₀]
    exact max_lt (by have := min_le_right ρ 1; linarith)
      (by have := min_le_left ρ 1; linarith)
  refine ⟨(r₀ : ℂ), hr₀_mem, fun z hz ↦ ?_⟩
  rw [mem_diskStolzAngle_one_iff hα] at hz
  rcases hz with ⟨hnorm, hhor, him⟩
  have hre_pos : 0 < z.re := (sq_nonneg ‖z‖).trans_lt hhor
  have hnorm_lt : ‖z‖ < 1 := by have := re_le_norm z; nlinarith
  let u : ℂ := 1 - z
  have hu_re : 0 < u.re := by simp [u]; linarith [re_le_norm z]
  have hu_hor : ‖u‖ ^ 2 < u.re := by
    have hsq : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, sub_im, one_im]; ring
    change ‖1 - z‖ ^ 2 < (1 - z).re
    rw [hsq]; simp only [sub_re, one_re]; linarith
  have hu_im : |u.im| < Real.tan α * u.re := by simpa [u] using him
  have hz_t_mem : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 - (t : ℂ) * u) ∈ diskStolzAngle α ρ 1 := by
    intro t ht0 ht1
    rw [mem_diskStolzAngle_one_iff hα]
    have hhor_t : ‖1 - (t : ℂ) * u‖ ^ 2 < (1 - (t : ℂ) * u).re := by
      have hsq : ‖1 - (t : ℂ) * u‖ ^ 2 = 1 - 2 * t * u.re + t ^ 2 * ‖u‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, sub_im, one_im,
          mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hsq]
      simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      nlinarith [mul_pos ht0 (sub_pos.mpr hu_hor), mul_le_mul_of_nonneg_left ht1 ht0.le,
        sq_nonneg t]
    have hnorm_ge : ‖z‖ ≤ ‖1 - (t : ℂ) * u‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have hsq : ‖1 - (t : ℂ) * u‖ ^ 2 = 1 - 2 * t * u.re + t ^ 2 * ‖u‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, sub_im, one_im,
          mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; ring
      have hsq1 : ‖z‖ ^ 2 = 1 - 2 * u.re + ‖u‖ ^ 2 := by
        have hz_eq : z = 1 - u := by simp [u]
        rw [hz_eq]
        simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, sub_im, one_im]; ring
      rw [hsq, hsq1]
      have hle : (1 + t) * ‖u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hpos : 0 ≤ (1 - t) * (2 * u.re - (1 + t) * ‖u‖ ^ 2) :=
        mul_nonneg (sub_nonneg.mpr ht1) (by linarith)
      linarith
    have him_t : |(1 - (t : ℂ) * u).im| < Real.tan α * (1 - (1 - (t : ℂ) * u).re) := by
      simp only [sub_re, one_re, sub_im, one_im, mul_re, mul_im, ofReal_re, ofReal_im,
        zero_mul, sub_zero, add_zero, zero_sub, abs_neg, abs_mul, abs_of_pos ht0,
        sub_sub_cancel]
      nlinarith [mul_lt_mul_of_pos_left hu_im ht0]
    exact ⟨hnorm.trans_le hnorm_ge, hhor_t, him_t⟩
  let t₁ : ℝ := min 1 ((1 - r₀) / (2 * u.re))
  have ht₁_pos : 0 < t₁ := lt_min one_pos (div_pos (sub_pos.mpr (sub_lt_self 1 (by positivity)))
    (by positivity))
  have ht₁_le : t₁ ≤ 1 := min_le_left _ _
  have ht₁_re : r₀ < 1 - t₁ * u.re := by
    have hle : t₁ * u.re ≤ (1 - r₀) / 2 := by
      calc t₁ * u.re ≤ ((1 - r₀) / (2 * u.re)) * u.re :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hu_re.le
        _ = (1 - r₀) / 2 := by field_simp [hu_re.ne']
    linarith [sub_pos.mpr (show r₀ < 1 from sub_lt_self 1 (by positivity))]
  let w₁ : ℂ := 1 - (t₁ : ℂ) * u
  let x₁ : ℝ := w₁.re
  have hx₁_eq : x₁ = 1 - t₁ * u.re := by simp [x₁, w₁]
  have hx₁_gt : r₀ < x₁ := hx₁_eq ▸ ht₁_re
  have hx₁_lt : x₁ < 1 := by
    have : 0 < t₁ * u.re := mul_pos ht₁_pos hu_re
    linarith [hx₁_eq]
  have h1ρ_lt_r₀ : 1 - ρ < r₀ := by
    dsimp [r₀]; have := min_le_left ρ 1; have := min_le_right ρ 1; linarith
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; have := min_le_right ρ 1; linarith
  have hj1 : JoinedIn (diskStolzAngle α ρ 1) z w₁ := by
    refine ⟨⟨⟨fun s ↦ 1 - (((1 - (s : ℝ)) + (s : ℝ) * t₁ : ℝ) : ℂ) * u, by fun_prop⟩,
      by simp [u], by simp [w₁]⟩, fun s ↦ ?_⟩
    have hs0 : (0 : ℝ) ≤ s := s.property.1
    have hs1 : (s : ℝ) ≤ 1 := s.property.2
    exact hz_t_mem ((1 - (s : ℝ)) + (s : ℝ) * t₁) (by nlinarith) (by nlinarith)
  have hw₁_mem : w₁ ∈ diskStolzAngle α ρ 1 := hz_t_mem t₁ ht₁_pos ht₁_le
  have hw₁_prop := (mem_diskStolzAngle_one_iff hα).mp hw₁_mem
  have hj2 : JoinedIn (diskStolzAngle α ρ 1) w₁ (x₁ : ℂ) := by
    refine ⟨⟨⟨fun s ↦ (x₁ : ℂ) + (((1 - (s : ℝ)) * w₁.im : ℝ) : ℂ) * I, by fun_prop⟩,
      by simp [x₁, Complex.re_add_im w₁], by simp⟩, fun s ↦ ?_⟩
    rw [mem_diskStolzAngle_one_iff hα]
    have hs0 : (0 : ℝ) ≤ s := s.property.1
    have hs1 : (s : ℝ) ≤ 1 := s.property.2
    set y : ℝ := (1 - (s : ℝ)) * w₁.im
    change 1 - ρ < ‖(x₁ : ℂ) + (y : ℂ) * I‖ ∧ ‖(x₁ : ℂ) + (y : ℂ) * I‖ ^ 2 <
        ((x₁ : ℂ) + (y : ℂ) * I).re ∧
      |((x₁ : ℂ) + (y : ℂ) * I).im| < Real.tan α * (1 - ((x₁ : ℂ) + (y : ℂ) * I).re)
    have hnorm_sq : ‖(x₁ : ℂ) + (y : ℂ) * I‖ ^ 2 = x₁ ^ 2 + y ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, sub_zero, add_zero, add_im, mul_im, mul_one]; ring
    have hx₁_le_norm : x₁ ≤ ‖(x₁ : ℂ) + (y : ℂ) * I‖ := by
      have : x₁ ^ 2 ≤ ‖(x₁ : ℂ) + (y : ℂ) * I‖ ^ 2 := by rw [hnorm_sq]; linarith [sq_nonneg y]
      nlinarith [norm_nonneg ((x₁ : ℂ) + (y : ℂ) * I), hr₀_pos, hx₁_gt]
    have hy_abs : |y| ≤ |w₁.im| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have hhor_s : ‖(x₁ : ℂ) + (y : ℂ) * I‖ ^ 2 < ((x₁ : ℂ) + (y : ℂ) * I).re := by
      rw [hnorm_sq]
      have hw₁_sq : ‖w₁‖ ^ 2 = x₁ ^ 2 + w₁.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [x₁]; ring
      have hy_sq : y ^ 2 ≤ w₁.im ^ 2 := sq_le_sq.mpr hy_abs
      have hw₁_hor : ‖w₁‖ ^ 2 < x₁ := hw₁_prop.2.1
      have hre_x : ((x₁ : ℂ) + (y : ℂ) * I).re = x₁ := by simp
      rw [hre_x]; linarith
    refine ⟨by linarith, hhor_s, ?_⟩
    have him_eq : ((x₁ : ℂ) + (y : ℂ) * I).im = y := by simp
    have hre_eq : ((x₁ : ℂ) + (y : ℂ) * I).re = x₁ := by simp
    rw [him_eq, hre_eq]
    exact hy_abs.trans_lt (by simpa [x₁] using hw₁_prop.2.2)
  have hj3 : JoinedIn (diskStolzAngle α ρ 1) (x₁ : ℂ) (r₀ : ℂ) := by
    refine ⟨⟨⟨fun s ↦ (((1 - (s : ℝ)) * x₁ + (s : ℝ) * r₀ : ℝ) : ℂ), by fun_prop⟩,
      by simp, by simp⟩, fun s ↦ ?_⟩
    have hs0 : (0 : ℝ) ≤ s := s.property.1
    have hs1 : (s : ℝ) ≤ 1 := s.property.2
    refine real_mem_diskStolzAngle_one hα ?_ ?_
    · rw [max_lt_iff]
      exact ⟨by nlinarith, by nlinarith⟩
    · nlinarith
  exact (hj1.trans hj2 |>.trans hj3).symm

/-- Path-connectedness of `Complex.diskStolzAngle α ρ ξ` for `α ∈ Ioo 0 (π / 2)`, `ρ > 0`,
and `‖ξ‖ = 1`. -/
theorem isPathConnected_diskStolzAngle {α ρ : ℝ} (hα : α ∈ Ioo 0 (π / 2)) (hρ : 0 < ρ)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    IsPathConnected (diskStolzAngle α ρ ξ) := by
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)
  have himg : (fun z : ℂ ↦ ξ * z) '' diskStolzAngle α ρ 1 = diskStolzAngle α ρ ξ := by
    ext w
    simp only [mem_image, mem_diskStolzAngle_iff, mem_ball_zero_iff]
    constructor
    · rintro ⟨z, ⟨hz1, harg, hnorm, hhor⟩, rfl⟩
      refine ⟨by simpa [norm_mul, hξ] using hz1,
        by simpa [mul_div_cancel_left₀ _ hξ0] using harg,
        by simpa [norm_mul, hξ] using hnorm, ?_⟩
      simpa [show ξ * z - ξ / 2 = ξ * (z - 1 / 2) by ring, norm_mul, hξ] using hhor
    · rintro ⟨hw1, harg, hnorm, hhor⟩
      refine ⟨w / ξ, ⟨by simpa [norm_div, hξ] using hw1,
        by simpa [div_one] using harg, by simpa [norm_div, hξ] using hnorm, ?_⟩,
        mul_div_cancel₀ w hξ0⟩
      rwa [show w / ξ - 1 / 2 = (w - ξ / 2) / ξ by field_simp [hξ0], norm_div, hξ, div_one]
  rw [← himg]
  exact (isPathConnected_diskStolzAngle_one hα hρ).image (continuous_const.mul continuous_id)

/-- Path-connectedness of `Complex.genStolzAngle α ρ ξ p` for `α ∈ Ioo 0 (π / 2)`, `ρ > 0`,
`p ∈ closedBall 0 1`, `ξ ∈ sphere 0 1`, and `ξ ≠ p`. -/
theorem isPathConnected_genStolzAngle {α ρ : ℝ} (hα : α ∈ Ioo 0 (π / 2)) (hρ : 0 < ρ)
    {ξ p : ℂ} (hp : p ∈ closedBall (0 : ℂ) 1) (hξ : ξ ∈ sphere (0 : ℂ) 1) :
    IsPathConnected (genStolzAngle α ρ ξ p) := by
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  rw [genStolzAngle_def]
  split_ifs with hp1
  · have hbij := bijOn_diskInvolMobius_ball (mem_ball_zero_iff.mpr hp1)
    have hsub : diskStolzAngle α ρ (diskInvolMobius p ξ) ⊆ ball (0 : ℂ) 1 := fun _ h ↦ h.1
    have himg : diskInvolMobius p '' diskStolzAngle α ρ (diskInvolMobius p ξ) =
        ball (0 : ℂ) 1 ∩ diskInvolMobius p ⁻¹' diskStolzAngle α ρ (diskInvolMobius p ξ) := by
      ext z
      simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hbij.mapsTo hw.1, by rwa [diskInvolMobius_invol hp1 (mem_ball_zero_iff.mp hw.1).le]⟩
      · rintro ⟨hz, hw⟩
        exact ⟨diskInvolMobius p z, hw, diskInvolMobius_invol hp1 (mem_ball_zero_iff.mp hz).le⟩
    rw [← himg]
    exact (isPathConnected_diskStolzAngle hα hρ (norm_diskInvolMobius_eq_one hp1 hξ1)).image'
      ((continuousOn_diskInvolMobius hp1).mono (hsub.trans ball_subset_closedBall))
  · have hp_sph : ‖p‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hp) (not_lt.mp hp1)
    have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (hp_sph ▸ one_ne_zero)
    have himg : cayleyAtInv p '' uhpStolzAngle α ρ ((cayleyAt p ξ).re) =
        ball (0 : ℂ) 1 ∩ cayleyAt p ⁻¹' uhpStolzAngle α ρ ((cayleyAt p ξ).re) := by
      ext z
      simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw_im : w + I ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith [hw.1]
        exact ⟨cayleyAtInv_mem_ball hp_sph hw.1, by rwa [cayleyAt_cayleyAtInv hw_im hp0]⟩
      · rintro ⟨hz, hw⟩
        have hzp : z ≠ p := fun h ↦ by subst h; rw [mem_ball_zero_iff, hp_sph] at hz; linarith
        exact ⟨cayleyAt p z, hw, cayleyAtInv_cayleyAt hzp hp0⟩
    rw [← himg]
    exact (isPathConnected_uhpStolzAngle hα hρ).image'
      ((continuousOn_cayleyAtInv p).mono (fun _ hw ↦ le_of_lt hw.1))

/-- Near `ξ`, intersecting with the horocycle `‖z - ξ / 2‖ < 1 / 2` does not change the
approach filter of a Stolz angle. -/
theorem nhdsWithin_diskStolzAngle_eq_raw {α ρ : ℝ} (hα : α ∈ Ioo 0 (π / 2)) {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) :
    𝓝[diskStolzAngle α ρ ξ] ξ =
      𝓝[{z ∈ ball (0 : ℂ) 1 | |arg (1 - z / ξ)| < α ∧ 1 - ρ < ‖z‖}] ξ := by
  refine le_antisymm (nhdsWithin_mono _ fun _ hz ↦ ⟨hz.1, hz.2.1, hz.2.2.1⟩) ?_
  rw [nhdsWithin_le_iff]
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, hα.2], hα.2⟩
  have hmem : ball ξ (Real.cos α) ∈ 𝓝 ξ := ball_mem_nhds ξ hcos
  filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with z hz_ball hz_raw
  refine ⟨hz_raw.1, hz_raw.2.1, hz_raw.2.2, ?_⟩
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)
  set w : ℂ := z / ξ
  have hw1 : ‖w‖ < 1 := by rw [norm_div, hξ, div_one]; exact mem_ball_zero_iff.mp hz_raw.1
  have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hw1; exact lt_irrefl 1 hw1
  have hw_dist : ‖1 - w‖ < Real.cos α := by
    rw [mem_ball, dist_eq_norm] at hz_ball
    rw [show 1 - w = (ξ - z) / ξ by dsimp [w]; rw [one_sub_div hξ0], norm_div, hξ, div_one,
      norm_sub_rev]
    exact hz_ball
  have habs_lt : |arg (1 - w)| < π / 2 := hz_raw.2.1.trans hα.2
  have hcos_lt : Real.cos α < Real.cos (arg (1 - w)) := by
    rw [← Real.cos_abs (arg (1 - w))]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, habs_lt.le.trans (by linarith [Real.pi_pos])⟩
      ⟨hα.1.le, hα.2.le.trans (by linarith [Real.pi_pos])⟩ hz_raw.2.1
  have hre : ‖1 - w‖ ^ 2 < (1 - w).re := by
    have h1w_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr h1w_ne
    have hre_eq : (1 - w).re = ‖1 - w‖ * Real.cos (arg (1 - w)) :=
      (Complex.norm_mul_cos_arg (1 - w)).symm
    rw [hre_eq]
    nlinarith [mul_lt_mul_of_pos_left (hw_dist.trans hcos_lt) h1w_pos]
  have hw_hor : ‖w - 1 / 2‖ < 1 / 2 := by
    rw [horocycle_iff_re_gt_norm_sq]
    have hsq : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, sub_im, one_im]; ring
    simp only [sub_re, one_re] at hre
    linarith
  simpa [w, show z - ξ / 2 = ξ * (z / ξ - 1 / 2) by field_simp [hξ0], norm_mul, hξ] using hw_hor

/-- Monotonicity of `Complex.diskStolzAngle` in both aperture `α` and depth `ρ`. -/
theorem diskStolzAngle_mono {α₁ α₂ ρ₁ ρ₂ : ℝ} (hα : α₁ ≤ α₂) (hρ : ρ₁ ≤ ρ₂) (ξ : ℂ) :
    diskStolzAngle α₁ ρ₁ ξ ⊆ diskStolzAngle α₂ ρ₂ ξ := fun _ hz ↦
  ⟨hz.1, hz.2.1.trans_le hα, lt_of_le_of_lt (sub_le_sub_left hρ 1) hz.2.2.1, hz.2.2.2⟩

/-- Monotonicity of `Complex.uhpStolzAngle` in both aperture `α` and height `ρ`
(for `α₁, α₂ ∈ Ioo (-π / 2) (π / 2)`). -/
theorem uhpStolzAngle_mono {α₁ α₂ ρ₁ ρ₂ x : ℝ} (hα₁ : -(π / 2) < α₁) (hα₂ : α₂ < π / 2)
    (hα : α₁ ≤ α₂) (hρ : ρ₁ ≤ ρ₂) :
    uhpStolzAngle α₁ ρ₁ x ⊆ uhpStolzAngle α₂ ρ₂ x := fun _ hw ↦
  ⟨hw.1, lt_of_lt_of_le hw.2.1 hρ,
    hw.2.2.trans_le (Real.strictMonoOn_tan.monotoneOn ⟨hα₁, hα.trans_lt hα₂⟩
      ⟨hα₁.trans_le hα, hα₂⟩ hα)⟩

/-- Monotonicity of `Complex.genStolzAngle` in aperture `α ∈ Ioo (-π / 2) (π / 2)` and
depth `ρ`. -/
theorem genStolzAngle_mono {α₁ α₂ ρ₁ ρ₂ : ℝ} (hα₁ : -(π / 2) < α₁) (hα₂ : α₂ < π / 2)
    (hα : α₁ ≤ α₂) (hρ : ρ₁ ≤ ρ₂) (ξ p : ℂ) :
    genStolzAngle α₁ ρ₁ ξ p ⊆ genStolzAngle α₂ ρ₂ ξ p := by
  rw [genStolzAngle_def, genStolzAngle_def]
  split_ifs
  · exact inter_subset_inter_right _ (preimage_mono (diskStolzAngle_mono hα hρ _))
  · exact inter_subset_inter_right _ (preimage_mono (uhpStolzAngle_mono hα₁ hα₂ hα hρ))

/-- Radial segment of trimmed length `min ρ 1` embeds into `diskStolzAngle α ρ ξ`. -/
theorem radialSegment_subset_diskStolzAngle_of_pos {α ρ : ℝ} (hα : 0 < α)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    radialSegment (min ρ 1) ξ ⊆ diskStolzAngle α ρ ξ := by
  rintro z ⟨r, ⟨hr0, hr1⟩, rfl⟩
  have hr_pos : 0 < r := by have := min_le_right ρ 1; linarith
  have h1ρ : 1 - ρ < r := by have := min_le_left ρ 1; linarith
  have hnorm : ‖(r : ℂ) * ξ‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr_pos.le, hξ, mul_one]
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)
  have hsub : 1 - ((r : ℂ) * ξ) / ξ = ((1 - r : ℝ) : ℂ) := by
    rw [mul_div_cancel_right₀ _ hξ0]; push_cast; ring
  have hhor : ‖(r : ℂ) * ξ - ξ / 2‖ < 1 / 2 := by
    rw [show (r : ℂ) * ξ - ξ / 2 = ((r - 1 / 2 : ℝ) : ℂ) * ξ by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, hξ, mul_one, abs_lt]
    constructor <;> linarith
  refine ⟨by rw [mem_ball_zero_iff, hnorm]; exact hr1, ?_, by rwa [hnorm], hhor⟩
  rw [hsub, arg_ofReal_of_nonneg (sub_nonneg.mpr hr1.le), abs_zero]; exact hα

/-- Generalized radial segment embeds into generalized Stolz angle for `ρ ≤ 1`. -/
theorem genRadialSegment_subset_genStolzAngle {α ρ : ℝ} (hα : α ∈ Ioo 0 (π / 2))
    (hρ : ρ ≤ 1) {ξ p : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1) :
    genRadialSegment ρ ξ p ⊆ genStolzAngle α ρ ξ p := by
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  rw [genRadialSegment_def, genStolzAngle_def]
  split_ifs with hp1
  · intro z ⟨hz, hz_rad⟩
    exact ⟨hz, radialSegment_subset_diskStolzAngle hα.1 hρ
      (norm_diskInvolMobius_eq_one hp1 hξ1) hz_rad⟩
  · intro z ⟨hz, hz_rad⟩
    exact ⟨hz, uhpRadialSegment_subset_uhpStolzAngle hα hz_rad⟩

/-- **Key intersection lemma**: for any basepoint `p ∈ closedBall 0 1`, `ξ₀ ∈ sphere 0 1` with
`ξ₀ ≠ p`, `α ∈ Ioo 0 (π / 2)`, and `ρ > 0`, every nearby boundary point `ξ ∈ sphere 0 1`
(with `ξ ≠ p`) has its generalized radial segment `genRadialSegment ρ ξ p` meeting the
generalized Stolz angle `genStolzAngle α ρ ξ₀ p`. -/
theorem exists_mem_genRadialSegment_inter_genStolzAngle
    {p ξ₀ : ℂ} (hp : p ∈ closedBall (0 : ℂ) 1) (hξ₀ : ξ₀ ∈ sphere (0 : ℂ) 1) (hξ₀p : ξ₀ ≠ p)
    {α ρ : ℝ} (hα : α ∈ Ioo 0 (π / 2)) (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ ξ ∈ sphere (0 : ℂ) 1, dist ξ ξ₀ < δ → ξ ≠ p →
      (genRadialSegment ρ ξ p ∩ genStolzAngle α ρ ξ₀ p).Nonempty := by
  have hξ₀1 : ‖ξ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hξ₀
  have hopen := isOpen_genStolzAngle (α := α) (ρ := ρ) hp hξ₀
  by_cases hp1 : ‖p‖ < 1
  · let r₀ : ℝ := 1 - min ρ 1 / 2
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; have := min_le_right ρ 1; linarith
    have hr₀_min : r₀ ∈ Ioo (1 - min ρ 1) 1 := by
      dsimp [r₀]
      have hmin : 0 < min ρ 1 := lt_min hρ one_pos
      exact ⟨by linarith, by linarith⟩
    have hr₀_mem : r₀ ∈ Ioo (1 - ρ) 1 :=
      ⟨by have := min_le_left ρ 1; linarith [hr₀_min.1], hr₀_min.2⟩
    let φ : ℂ → ℂ := fun ξ ↦ diskInvolMobius p ((r₀ : ℂ) * diskInvolMobius p ξ)
    have hφ_mem : ∀ ξ ∈ sphere (0 : ℂ) 1, φ ξ ∈ genRadialSegment ρ ξ p := fun ξ hξ ↦ by
      have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
      have hm_norm : ‖(r₀ : ℂ) * diskInvolMobius p ξ‖ < 1 := by
        rw [norm_mul, Complex.norm_of_nonneg hr₀_pos.le, norm_diskInvolMobius_eq_one hp1 hξ1,
          mul_one]
        exact hr₀_mem.2
      simp only [genRadialSegment_def, hp1, ↓reduceIte]
      refine ⟨mem_ball_zero_iff.mpr (norm_diskInvolMobius_lt_one hp1 hm_norm), ?_⟩
      rw [mem_preimage, diskInvolMobius_invol hp1 hm_norm.le]
      exact ⟨r₀, hr₀_mem, rfl⟩
    have hφ_0 : φ ξ₀ ∈ genStolzAngle α ρ ξ₀ p := by
      have hm_norm : ‖(r₀ : ℂ) * diskInvolMobius p ξ₀‖ < 1 := by
        rw [norm_mul, Complex.norm_of_nonneg hr₀_pos.le, norm_diskInvolMobius_eq_one hp1 hξ₀1,
          mul_one]
        exact hr₀_mem.2
      simp only [genStolzAngle_def, hp1, ↓reduceIte]
      refine ⟨mem_ball_zero_iff.mpr (norm_diskInvolMobius_lt_one hp1 hm_norm), ?_⟩
      rw [mem_preimage, diskInvolMobius_invol hp1 hm_norm.le]
      exact radialSegment_subset_diskStolzAngle_of_pos hα.1 (norm_diskInvolMobius_eq_one hp1 hξ₀1)
        ⟨r₀, hr₀_min, rfl⟩
    have hφ_cont : ContinuousAt φ ξ₀ := by
      have hden1 : 1 - starRingEnd ℂ p * ξ₀ ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hξ₀1.le hp1
      have h1 : ContinuousAt (diskInvolMobius p) ξ₀ :=
        ((continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden1)
      have hden2 : 1 - starRingEnd ℂ p * ((r₀ : ℂ) * diskInvolMobius p ξ₀) ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (by
          rw [norm_mul, Complex.norm_of_nonneg hr₀_pos.le, norm_diskInvolMobius_eq_one hp1 hξ₀1,
            mul_one]; exact hr₀_mem.2.le) hp1
      have h2 : ContinuousAt (diskInvolMobius p) ((r₀ : ℂ) * diskInvolMobius p ξ₀) :=
        ((continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden2)
      have hmul : ContinuousAt (fun ξ ↦ (r₀ : ℂ) * diskInvolMobius p ξ) ξ₀ :=
        continuousAt_const.mul h1
      exact ContinuousAt.comp (g := diskInvolMobius p) h2 hmul
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hφ_cont.preimage_mem_nhds
      (hopen.mem_nhds hφ_0))
    exact ⟨δ, hδ, fun ξ hξ hdist _ ↦ ⟨φ ξ, hφ_mem ξ hξ, hδ_sub (by simpa using hdist)⟩⟩
  · have hp_sph : ‖p‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hp) (not_lt.mp hp1)
    have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (hp_sph ▸ one_ne_zero)
    let η₀ : ℝ := min ρ 1 / 2
    have hη₀_pos : 0 < η₀ := by positivity
    have hη₀_lt : η₀ < ρ := by dsimp [η₀]; have := min_le_left ρ 1; linarith
    let ψ : ℂ → ℂ := fun ξ ↦ cayleyAtInv p (((cayleyAt p ξ).re : ℂ) + (η₀ : ℂ) * I)
    have hψ_im : ∀ ξ, (((cayleyAt p ξ).re : ℂ) + (η₀ : ℂ) * I).im = η₀ := fun ξ ↦ by simp
    have hψ_re : ∀ ξ, (((cayleyAt p ξ).re : ℂ) + (η₀ : ℂ) * I).re = (cayleyAt p ξ).re :=
      fun ξ ↦ by simp
    have hψ_mem : ∀ ξ ∈ sphere (0 : ℂ) 1, ξ ≠ p → ψ ξ ∈ genRadialSegment ρ ξ p :=
      fun ξ hξ hξp ↦ by
        simp only [genRadialSegment_def, hp1, ↓reduceIte]
        have hmem_ball : ψ ξ ∈ ball (0 : ℂ) 1 :=
          cayleyAtInv_mem_ball hp_sph (by rw [hψ_im]; exact hη₀_pos)
        have hwI : ((cayleyAt p ξ).re : ℂ) + (η₀ : ℂ) * I + I ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith
        refine ⟨hmem_ball, ?_⟩
        rw [mem_preimage, cayleyAt_cayleyAtInv hwI hp0]
        exact ⟨by simpa using hη₀_pos, by simpa using hη₀_lt, hψ_re ξ⟩
    have hψ_0 : ψ ξ₀ ∈ genStolzAngle α ρ ξ₀ p := by
      simp only [genStolzAngle_def, hp1, ↓reduceIte]
      have hwI : ((cayleyAt p ξ₀).re : ℂ) + (η₀ : ℂ) * I + I ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
      refine ⟨cayleyAtInv_mem_ball hp_sph (by rw [hψ_im]; exact hη₀_pos), ?_⟩
      rw [mem_preimage, cayleyAt_cayleyAtInv hwI hp0]
      exact uhpRadialSegment_subset_uhpStolzAngle hα
        ⟨by simpa using hη₀_pos, by simpa using hη₀_lt, hψ_re ξ₀⟩
    have hψ_cont : ContinuousAt ψ ξ₀ := by
      have hc1 : ContinuousAt (cayleyAt p) ξ₀ :=
        continuousAt_const.mul ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hξ₀p.symm))
      have hwI : ((cayleyAt p ξ₀).re : ℂ) + (η₀ : ℂ) * I + I ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
      have hc2 : ContinuousAt (cayleyAtInv p) (((cayleyAt p ξ₀).re : ℂ) + (η₀ : ℂ) * I) :=
        continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
          (continuousAt_id.add continuousAt_const) hwI)
      have hc_mid : ContinuousAt (fun ξ ↦ ((cayleyAt p ξ).re : ℂ) + (η₀ : ℂ) * I) ξ₀ :=
        (continuous_ofReal.continuousAt.comp (continuous_re.continuousAt.comp hc1)).add
          continuousAt_const
      exact ContinuousAt.comp (g := cayleyAtInv p) hc2 hc_mid
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hψ_cont.preimage_mem_nhds
      (hopen.mem_nhds hψ_0))
    exact ⟨δ, hδ, fun ξ hξ hdist hξp ↦ ⟨ψ ξ, hψ_mem ξ hξ hξp, hδ_sub (by simpa using hdist)⟩⟩

/-! #### Non-vacuity witnesses -/

/-- Positive witness: `r = 1/2` lies in `diskStolzAngle (π / 4) 1 1` and `genStolzAngle`. -/
example : (1 / 2 : ℂ) ∈ genStolzAngle (π / 4) 1 1 0 := by
  rw [genStolzAngle_zero]
  exact radialSegment_subset_diskStolzAngle (by positivity) le_rfl norm_one
    ⟨1 / 2, by constructor <;> norm_num, by norm_num⟩

/-- Negative witness: `0 ∉ radialSegment (1 / 2) 1`. -/
example : (0 : ℂ) ∉ radialSegment (1 / 2) 1 := by
  rintro ⟨r, hr, h0⟩
  have h1 : (r : ℂ) = 0 := by simpa using h0.symm
  have hr0 : r = 0 := Complex.ofReal_eq_zero.mp h1
  linarith [hr.1]

/-- Positive witness: constant curve `t ↦ ((0 : ℂ) : OnePoint ℂ)` lands at `0`. -/
example : CurveLandsAt (fun _ : ℝ ↦ ((0 : ℂ) : OnePoint ℂ)) ((0 : ℂ) : OnePoint ℂ) :=
  tendsto_const_nhds

end GeneralizedStolz

end Complex

