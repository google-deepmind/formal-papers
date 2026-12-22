/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import PaperLib.Topology.Connected.Unicoherent
public import PaperLib.Topology.JordanCurve.Enclosure
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Topology.Covering.LocalPower

import PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.Orientation
import PaperLib.Topology.Surface.EulerGenus
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Frontier

/-!
# Planar Jordan-Boundary Domains, Branched Coverings, and Planar Unicoherence

This module develops three foundational results on planar and spherical Jordan-boundary domains
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite-Jordan-boundary domains (`Topology.IsFiniteJordanDomain`)**: open connected domains
   `D ⊆ OnePoint ℂ` whose complement, up to a self-homeomorphism of `OnePoint ℂ` sending a point
   of `D` to `∞`, is the union of `m` pairwise disjoint filled hulls of planar Jordan curves.
   By the Schoenflies theorem (`TauCeti.IsJordanCurve.exists_homeomorph_image_sphere`) and radial
   annulus stretching, every such domain is homeomorphic to the complement of `m` distinct points
   of `OnePoint ℂ`, hence has finite CW type and Euler characteristic `2 - m`.
2. **Riemann--Hurwitz formula for Jordan-boundary domains
   (`Topology.riemannHurwitz_jordanDomain`)**: for a continuous proper surjective map
   `f : D₁ → D₂` of degree `d ≥ 1` between finite-Jordan-boundary domains of connectivities `d₁`
   and `d₂` that is locally a complex power map `w ↦ w ^ e` at every point with finite branch
   locus and total branch multiplicity `L = ∑ (e(z) - 1)`,
   `(2 : ℤ) - (d₁ : ℤ) = (d : ℤ) * (2 - (d₂ : ℤ)) - (L : ℤ)`.
3. **Planar unicoherence and Šura-Bura frontier component injection**: `OnePoint ℂ` is unicoherent
   (`Topology.isUnicoherentSpace_onePoint_complex`), every compact connected planar set `K ⊆ ℂ`
   with connected complement has connected frontier
   (`Topology.isConnected_frontier_of_compact_connected_compl`), and if a compact planar set
   `K ⊆ ℂ` with connected complement has uncountably many connected components, then its frontier
   `frontier K` also has uncountably many connected components
   (`Topology.uncountable_connectedComponents_frontier_of_compact_connected_compl`).

## Main definitions

* `Topology.IsFiniteJordanDomain`: finite-Jordan-boundary domains of connectivity `m` on the
  Riemann sphere `OnePoint ℂ`.
* `Topology.localDegreeAt`: local branching multiplicity of a continuous map `f : X → Y` satisfying
  `TauCeti.IsLocalPowerAt f x e` (totalized to `0` otherwise).

## Main results

* `Topology.isFiniteJordanDomain_univ`, `Topology.isFiniteJordanDomain_compl_image_filledHull`,
  `Topology.IsFiniteJordanDomain.exists_homeomorph_compl_finite`,
  `Topology.IsFiniteJordanDomain.isOpen`, `Topology.IsFiniteJordanDomain.isConnected`,
  `Topology.IsFiniteJordanDomain.nonempty`, `Topology.IsFiniteJordanDomain.finiteCWType`,
  `Topology.IsFiniteJordanDomain.eulerChar`: punctured-sphere model, finite CW type, and Euler
  characteristic `2 - m` for finite-Jordan-boundary domains.
* `Topology.localDegreeAt_eq_of_isLocalPowerAt`, `Topology.isLocalPowerAt_localDegreeAt`,
  `Topology.localDegreeAt_pos`, `Topology.riemannHurwitz_jordanDomain`: local degree calculus and
  the Riemann--Hurwitz formula for proper locally power-like maps between Jordan-boundary domains.
* `Topology.isUnicoherentSpace_onePoint_complex`,
  `Topology.isConnected_frontier_of_compact_connected_compl`,
  `Topology.isConnected_compl_and_frontier_subset_of_component`,
  `Topology.uncountable_connectedComponents_frontier_of_compact_connected_compl`: unicoherence of
  `OnePoint ℂ`, frontier connectedness for full plane continua, component complement connectedness,
  and the Šura-Bura frontier component injection.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics **81**, Springer,
  New York, 1981, `doi:10.1007/978-1-4612-5961-9`.
* G. T. Whyburn, *Topological Analysis*, rev. ed., Princeton Mathematical Series **24**, Princeton
  University Press, Princeton, NJ, 1964, `doi:10.1515/9781400879335`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, Cambridge, 2001/2002.
* Mark Broderius, Alastair Fletcher, *An analogue of Green's Functions for Quasiregular Maps*,
  arXiv:2408.11256 (2024) (source licensed under CC BY 4.0).

## Tags

Jordan curve, Jordan domain, Schoenflies theorem, Riemann sphere, Euler characteristic,
Riemann--Hurwitz formula, unicoherent space, frontier, Šura-Bura theorem
-/

public section

namespace Topology

open Filter Function Metric OnePoint Set TauCeti TopologicalSpace

/-! ### Finite-Jordan-boundary domains on the Riemann sphere -/

section FiniteJordanDomains

/-- A subset `D ⊆ OnePoint ℂ` is a **finite-Jordan-boundary domain of connectivity `m`**
(`Topology.IsFiniteJordanDomain D m`) if either `m = 0` and `D = Set.univ`, or there exists a
self-homeomorphism `φ : OnePoint ℂ ≃ₜ OnePoint ℂ` with `∞ ∈ φ '' D` and `m` pairwise disjoint
planar Jordan curves `C : Fin m → Set ℂ` with pairwise disjoint filled hulls
`TauCeti.filledHull (C i)` such that `(φ '' D)ᶜ = OnePoint.some '' (⋃ i, TauCeti.filledHull (C i))`.
-/
@[expose]
def IsFiniteJordanDomain (D : Set (OnePoint ℂ)) (m : ℕ) : Prop :=
  (m = 0 ∧ D = univ) ∨
    ∃ (φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (C : Fin m → Set ℂ),
      (∞ : OnePoint ℂ) ∈ φ '' D ∧
      (∀ i, IsJordanCurve (C i)) ∧
      Pairwise (Disjoint on C) ∧
      Pairwise (Disjoint on fun i ↦ filledHull (C i)) ∧
      (φ '' D)ᶜ = OnePoint.some '' (⋃ i, filledHull (C i))

/-- Explicit unfolding of `Topology.IsFiniteJordanDomain`. -/
theorem isFiniteJordanDomain_def (D : Set (OnePoint ℂ)) (m : ℕ) :
    IsFiniteJordanDomain D m =
      ((m = 0 ∧ D = univ) ∨
        ∃ (φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (C : Fin m → Set ℂ),
          (∞ : OnePoint ℂ) ∈ φ '' D ∧
          (∀ i, IsJordanCurve (C i)) ∧
          Pairwise (Disjoint on C) ∧
          Pairwise (Disjoint on fun i ↦ filledHull (C i)) ∧
          (φ '' D)ᶜ = OnePoint.some '' (⋃ i, filledHull (C i))) :=
  propext ⟨id, id⟩

/-- Characterization of `Topology.IsFiniteJordanDomain`. -/
@[simp, grind =]
theorem isFiniteJordanDomain_iff {D : Set (OnePoint ℂ)} {m : ℕ} :
    IsFiniteJordanDomain D m ↔
      (m = 0 ∧ D = univ) ∨
        ∃ (φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (C : Fin m → Set ℂ),
          (∞ : OnePoint ℂ) ∈ φ '' D ∧
          (∀ i, IsJordanCurve (C i)) ∧
          Pairwise (Disjoint on C) ∧
          Pairwise (Disjoint on fun i ↦ filledHull (C i)) ∧
          (φ '' D)ᶜ = OnePoint.some '' (⋃ i, filledHull (C i)) := Iff.rfl

/-- The full Riemann sphere `Set.univ` is a finite-Jordan-boundary domain of connectivity `0`. -/
theorem isFiniteJordanDomain_univ : IsFiniteJordanDomain (univ : Set (OnePoint ℂ)) 0 :=
  Or.inl ⟨rfl, rfl⟩

/-- The complement in `OnePoint ℂ` of the filled hull of a planar Jordan curve `C ⊆ ℂ` is a
finite-Jordan-boundary domain of connectivity `1`. -/
theorem isFiniteJordanDomain_compl_image_filledHull {C : Set ℂ} (hC : IsJordanCurve C) :
    IsFiniteJordanDomain (OnePoint.some '' filledHull C)ᶜ 1 := by
  refine Or.inr ⟨Homeomorph.refl (OnePoint ℂ), fun _ : Fin 1 ↦ C, by simp, fun _ ↦ hC,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, by simp [iUnion_const]⟩

private noncomputable def radialScale (c : ℝ) (z : ℂ) : ℂ := ((c / ‖z‖ : ℝ) : ℂ) * z

private lemma continuousOn_radialScale {g : ℂ → ℝ} (hg : Continuous g) :
    ContinuousOn (fun z : ℂ ↦ radialScale (g z) z) ({(0 : ℂ)} : Set ℂ)ᶜ :=
  (Complex.continuous_ofReal.comp_continuousOn
    (hg.continuousOn.div continuous_norm.continuousOn
      fun _ hz ↦ norm_ne_zero_iff.mpr hz)).mul continuous_id.continuousOn

private lemma norm_radialScale {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : z ≠ 0) :
    ‖radialScale c z‖ = c := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [radialScale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hc hz0.le), div_mul_cancel₀ _ hz0.ne']

private lemma radialScale_self {z : ℂ} (hz : z ≠ 0) : radialScale ‖z‖ z = z := by
  rw [radialScale, div_self (norm_ne_zero_iff.mpr hz), Complex.ofReal_one, one_mul]

private lemma radialScale_comp {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) {z : ℂ} (hz : z ≠ 0) :
    radialScale c₂ (radialScale c₁ z) = radialScale c₂ z := by
  conv_lhs => rw [radialScale]
  rw [norm_radialScale hc₁.le hz, radialScale, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2; field_simp [hc₁.ne', norm_ne_zero_iff.mpr hz]

private noncomputable def radialShrink (r : ℝ) (z : ℂ) : ℂ :=
  radialScale (min ‖z‖ (r * (‖z‖ - 1) / (r - 1))) z

private noncomputable def radialExpand (r : ℝ) (w : ℂ) : ℂ :=
  radialScale (max ‖w‖ (1 + (r - 1) * ‖w‖ / r)) w

private lemma radialShrink_eq_self {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : r ≤ ‖z‖) :
    radialShrink r z = z := by
  rw [radialShrink, min_eq_left ((le_div_iff₀ (by linarith)).mpr (by nlinarith)),
    radialScale_self (norm_ne_zero_iff.mp (by linarith))]

private lemma radialExpand_eq_self {r : ℝ} (hr : 1 < r) {w : ℂ} (hw : r ≤ ‖w‖) :
    radialExpand r w = w := by
  have hm : max ‖w‖ (1 + (r - 1) * ‖w‖ / r) = ‖w‖ := by
    refine max_eq_left (le_of_mul_le_mul_right ?_ (by linarith : 0 < r))
    have h : (1 + (r - 1) * ‖w‖ / r) * r = r + (r - 1) * ‖w‖ := by
      field_simp [(by linarith : r ≠ 0)]
    linarith [show r + (r - 1) * ‖w‖ ≤ ‖w‖ * r by nlinarith]
  rw [radialExpand, hm, radialScale_self (norm_ne_zero_iff.mp (by linarith))]

private lemma radialShrink_spec {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) 1) :
    radialShrink r z ≠ 0 ∧ radialExpand r (radialShrink r z) = z ∧
      (‖z‖ ≤ r → ‖radialShrink r z‖ ≤ r) := by
  rw [mem_closedBall_zero_iff, not_le] at hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  by_cases hlt : ‖z‖ < r
  · set ρ := r * (‖z‖ - 1) / (r - 1)
    have hρ_pos : 0 < ρ := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hρ_lt : ρ < r := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    have hm1 : min ‖z‖ ρ = ρ := min_eq_right ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
    have hnorm : ‖radialShrink r z‖ = ρ := by
      rw [radialShrink, hm1]; exact norm_radialScale hρ_pos.le hz0
    have hm2 : max ρ (1 + (r - 1) * ρ / r) = ‖z‖ := by
      have hval : 1 + (r - 1) * ρ / r = ‖z‖ := by
        dsimp [ρ]; field_simp [(by linarith : r ≠ 0), (by linarith : r - 1 ≠ 0)]; ring
      rw [hval, max_eq_right (min_eq_right_iff.mp hm1)]
    refine ⟨norm_ne_zero_iff.mp (hnorm ▸ hρ_pos.ne'), ?_, fun _ ↦ hnorm ▸ hρ_lt.le⟩
    rw [radialExpand, hnorm, hm2, radialShrink, hm1, radialScale_comp hρ_pos hz0,
      radialScale_self hz0]
  · rw [radialShrink_eq_self hr (not_lt.mp hlt), radialExpand_eq_self hr (not_lt.mp hlt)]
    exact ⟨hz0, rfl, id⟩

private lemma radialExpand_spec {r : ℝ} (hr : 1 < r) {w : ℂ} (hw : w ≠ 0) :
    radialExpand r w ∉ closedBall (0 : ℂ) 1 ∧ radialShrink r (radialExpand r w) = w ∧
      (‖w‖ ≤ r → ‖radialExpand r w‖ ≤ r) := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw; have hr0 : 0 < r := by linarith
  by_cases hlt : ‖w‖ < r
  · set σ := 1 + (r - 1) * ‖w‖ / r
    have hσ_gt : 1 < σ := by
      have hpos : 0 < (r - 1) * ‖w‖ / r := div_pos (mul_pos (by linarith) hw0) hr0
      dsimp [σ]; linarith
    have hσ_lt : σ < r := by
      refine lt_of_mul_lt_mul_right ?_ hr0.le
      have h : σ * r = r + (r - 1) * ‖w‖ := by dsimp [σ]; field_simp [hr0.ne']
      linarith [show r + (r - 1) * ‖w‖ < r * r by nlinarith]
    have hm1 : max ‖w‖ σ = σ := by
      refine max_eq_right (le_of_mul_le_mul_right ?_ hr0)
      have h : σ * r = r + (r - 1) * ‖w‖ := by dsimp [σ]; field_simp [hr0.ne']
      linarith [show ‖w‖ * r ≤ r + (r - 1) * ‖w‖ by nlinarith]
    have hnorm : ‖radialExpand r w‖ = σ := by
      rw [radialExpand, hm1]; exact norm_radialScale (by linarith) hw
    have hm2 : min σ (r * (σ - 1) / (r - 1)) = ‖w‖ := by
      have hval : r * (σ - 1) / (r - 1) = ‖w‖ := by
        dsimp [σ]; field_simp [hr0.ne', (by linarith : r - 1 ≠ 0)]; ring
      rw [hval, min_eq_right (max_eq_right_iff.mp hm1)]
    refine ⟨by rw [mem_closedBall_zero_iff, not_le, hnorm]; exact hσ_gt, ?_,
      fun _ ↦ hnorm ▸ hσ_lt.le⟩
    rw [radialShrink, hnorm, hm2, radialExpand, hm1, radialScale_comp (by linarith) hw,
      radialScale_self hw]
  · rw [radialExpand_eq_self hr (not_lt.mp hlt), radialShrink_eq_self hr (not_lt.mp hlt),
      mem_closedBall_zero_iff, not_le]
    exact ⟨by linarith, rfl, id⟩

private lemma ball_one_add_subset_thickening_closedBall {δ : ℝ} (hδ : 0 < δ) :
    ball (0 : ℂ) (1 + δ) ⊆ thickening δ (closedBall (0 : ℂ) 1) := by
  intro z hz; rw [mem_ball_zero_iff] at hz
  by_cases hz1 : ‖z‖ ≤ 1
  · exact self_subset_thickening hδ _ (mem_closedBall_zero_iff.mpr hz1)
  · push Not at hz1; have hzn0 : 0 < ‖z‖ := by linarith
    refine mem_thickening_iff.mpr ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn0),
        inv_mul_cancel₀ hzn0.ne']
    · have hsub : z - ((‖z‖⁻¹ : ℝ) : ℂ) * z = (((1 - ‖z‖⁻¹ : ℝ)) : ℂ) * z := by
        simp only [Complex.ofReal_sub, Complex.ofReal_one]; ring
      rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hz1)), sub_mul, one_mul,
        inv_mul_cancel₀ hzn0.ne']
      linarith

private lemma replace_compact_disk_homeomorph {e : ℂ ≃ₜ ℂ} {r : ℝ} (hr : 1 < r)
    {F : Set (OnePoint ℂ)} (hF_cl : IsClosed F)
    (hF_disj : Disjoint F (OnePoint.some '' (e '' closedBall 0 r))) :
    Nonempty (↥((F ∪ OnePoint.some '' (e '' closedBall 0 1))ᶜ) ≃ₜ
      ↥((F ∪ {(e 0 : OnePoint ℂ)})ᶜ)) := by
  let B_cl : Set (OnePoint ℂ) := OnePoint.some '' (e '' closedBall 0 r)
  have hBcl_cl : IsClosed B_cl :=
    (((isCompact_closedBall (x := (0 : ℂ)) (r := r)).image e.continuous).image
      OnePoint.continuous_coe).isClosed
  let f_c : ℂ → ℂ := fun z ↦ e (radialShrink r (e.symm z))
  let g_c : ℂ → ℂ := fun w ↦ e (radialExpand r (e.symm w))
  have hf_id : ∀ z : ℂ, (z : OnePoint ℂ) ∉ B_cl → f_c z = z := fun z hz ↦ by
    have hzr : r ≤ ‖e.symm z‖ := by
      by_contra hlt; push Not at hlt
      exact hz ⟨z, ⟨e.symm z, mem_closedBall_zero_iff.mpr hlt.le, e.apply_symm_apply z⟩, rfl⟩
    simp [f_c, radialShrink_eq_self hr hzr]
  have hg_id : ∀ w : ℂ, (w : OnePoint ℂ) ∉ B_cl → g_c w = w := fun w hw ↦ by
    have hwr : r ≤ ‖e.symm w‖ := by
      by_contra hlt; push Not at hlt
      exact hw ⟨w, ⟨e.symm w, mem_closedBall_zero_iff.mpr hlt.le, e.apply_symm_apply w⟩, rfl⟩
    simp [g_c, radialExpand_eq_self hr hwr]
  have hmapsF : MapsTo (OnePoint.map f_c)
      (F ∪ OnePoint.some '' (e '' closedBall 0 1))ᶜ (F ∪ {(e 0 : OnePoint ℂ)})ᶜ := by
    intro x hx; rw [mem_compl_iff, mem_union] at hx ⊢; push Not at hx ⊢
    induction x using OnePoint.rec with
    | infty => exact ⟨hx.1, (OnePoint.coe_ne_infty _).symm⟩
    | coe z =>
      have hzr : e.symm z ∉ closedBall 0 1 := fun h ↦
        hx.2 ⟨z, ⟨e.symm z, h, e.apply_symm_apply z⟩, rfl⟩
      obtain ⟨hne0, _, hle⟩ := radialShrink_spec hr hzr
      refine ⟨?_, fun h0 ↦ hne0 (e.injective (coe_injective h0))⟩
      by_cases hzB : (z : OnePoint ℂ) ∈ B_cl
      · obtain ⟨_, ⟨u, hu, rfl⟩, hzu⟩ := hzB; obtain rfl := coe_injective hzu
        exact fun hF ↦ disjoint_left.mp hF_disj hF ⟨f_c (e u), ⟨radialShrink r (e.symm (e u)),
          mem_closedBall_zero_iff.mpr (hle (by simpa using mem_closedBall_zero_iff.mp hu)),
          rfl⟩, rfl⟩
      · simpa [OnePoint.map_some, hf_id z hzB] using hx.1
  have hmapsG : MapsTo (OnePoint.map g_c)
      (F ∪ {(e 0 : OnePoint ℂ)})ᶜ (F ∪ OnePoint.some '' (e '' closedBall 0 1))ᶜ := by
    intro y hy; rw [mem_compl_iff, mem_union] at hy ⊢; push Not at hy ⊢
    induction y using OnePoint.rec with
    | infty => exact ⟨hy.1, fun ⟨z, _, h⟩ ↦ OnePoint.coe_ne_infty z h⟩
    | coe w =>
      have hw0 : e.symm w ≠ 0 := fun h ↦ hy.2 (congrArg _ (e.symm.injective (by simp [h])))
      obtain ⟨hnotB1, _, hle⟩ := radialExpand_spec hr hw0
      refine ⟨?_, fun ⟨_, ⟨u, hu, rfl⟩, hzw⟩ ↦
        hnotB1 ((e.injective (coe_injective hzw)).symm ▸ hu)⟩
      by_cases hwB : (w : OnePoint ℂ) ∈ B_cl
      · obtain ⟨_, ⟨u, hu, rfl⟩, hwu⟩ := hwB; obtain rfl := coe_injective hwu
        exact fun hF ↦ disjoint_left.mp hF_disj hF ⟨g_c (e u), ⟨radialExpand r (e.symm (e u)),
          mem_closedBall_zero_iff.mpr (hle (by simpa using mem_closedBall_zero_iff.mp hu)),
          rfl⟩, rfl⟩
      · simpa [OnePoint.map_some, hg_id w hwB] using hy.1
  have hcont_aux : ∀ (h : ℂ → ℂ), ContinuousOn h ({e 0} : Set ℂ)ᶜ →
      (∀ z : ℂ, (z : OnePoint ℂ) ∉ B_cl → h z = z) →
      ∀ (S : Set (OnePoint ℂ)), IsClosed S → {(e 0 : OnePoint ℂ)} ⊆ S →
      ContinuousOn (OnePoint.map h) Sᶜ := by
    intro h hh_cont hh_id S hS_cl hS
    have h1 : ContinuousOn (OnePoint.map h) (Sᶜ ∩ range (OnePoint.some : ℂ → OnePoint ℂ)) := by
      rw [(hS_cl.isOpen_compl.inter isOpen_range_coe).continuousOn_iff]
      rintro _ ⟨hxS, z, rfl⟩
      have hz0 : z ∈ ({e 0} : Set ℂ)ᶜ :=
        fun h0 ↦ hxS (hS (by simpa using congrArg OnePoint.some h0))
      rw [ContinuousAt, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq z]
      exact OnePoint.continuous_coe.continuousAt.comp
        (hh_cont.continuousAt (isOpen_ne.mem_nhds hz0))
    have h2 : ContinuousOn (OnePoint.map h) (Sᶜ ∩ B_clᶜ) :=
      continuousOn_id.congr fun x ⟨_, hxB⟩ ↦ by
        induction x using OnePoint.rec with
        | infty => simp
        | coe z => simp [OnePoint.map_some, hh_id z hxB]
    have huniv : (Sᶜ ∩ range (OnePoint.some : ℂ → OnePoint ℂ)) ∪ (Sᶜ ∩ B_clᶜ) = Sᶜ := by
      rw [← inter_union_distrib_left]
      exact inter_eq_left.mpr fun x _ ↦ OnePoint.rec (Or.inr fun ⟨z, _, h⟩ ↦
        OnePoint.coe_ne_infty z h) (fun z ↦ Or.inl (mem_range_self z)) x
    rw [← huniv]
    exact h1.union_of_isOpen h2 (hS_cl.isOpen_compl.inter isOpen_range_coe)
      (hS_cl.isOpen_compl.inter hBcl_cl.isOpen_compl)
  have hmap0 : MapsTo e.symm ({e 0} : Set ℂ)ᶜ ({(0 : ℂ)} : Set ℂ)ᶜ :=
    fun z hz h0 ↦ hz (by simpa using congrArg e h0)
  have hfc_cont : ContinuousOn f_c ({e 0} : Set ℂ)ᶜ :=
    e.continuous.comp_continuousOn ((continuousOn_radialScale (continuous_norm.min
      ((continuous_const.mul (continuous_norm.sub continuous_const)).div_const _))).comp
      e.symm.continuous.continuousOn hmap0)
  have hgc_cont : ContinuousOn g_c ({e 0} : Set ℂ)ᶜ :=
    e.continuous.comp_continuousOn ((continuousOn_radialScale (continuous_norm.max
      (continuous_const.add ((continuous_const.mul continuous_norm).div_const _)))).comp
      e.symm.continuous.continuousOn hmap0)
  have hS1_cl : IsClosed (F ∪ OnePoint.some '' (e '' closedBall 0 1)) :=
    hF_cl.union (((isCompact_closedBall (x := (0 : ℂ)) (r := 1)).image e.continuous).image
      OnePoint.continuous_coe).isClosed
  refine ⟨{
    toFun := fun x ↦ ⟨OnePoint.map f_c x.val, hmapsF x.property⟩
    invFun := fun y ↦ ⟨OnePoint.map g_c y.val, hmapsG y.property⟩
    left_inv := by
      rintro ⟨x, hx⟩; ext
      induction x using OnePoint.rec with
      | infty => simp
      | coe z =>
        have hzr : e.symm z ∉ closedBall 0 1 := fun h ↦
          hx (Or.inr ⟨z, ⟨e.symm z, h, e.apply_symm_apply z⟩, rfl⟩)
        simp [OnePoint.map_some, f_c, g_c, (radialShrink_spec hr hzr).2.1]
    right_inv := by
      rintro ⟨y, hy⟩; ext
      induction y using OnePoint.rec with
      | infty => simp
      | coe w =>
        have hw0 : e.symm w ≠ 0 := fun h ↦
          hy (Or.inr (congrArg _ (e.symm.injective (by simp [h]))))
        simp [OnePoint.map_some, f_c, g_c, (radialExpand_spec hr hw0).2.1]
    continuous_toFun := (hcont_aux f_c hfc_cont hf_id _ hS1_cl (singleton_subset_iff.mpr
      (Or.inr ⟨e 0, ⟨0, mem_closedBall_self zero_le_one, rfl⟩, rfl⟩))).domRestrict.subtype_mk _
    continuous_invFun := (hcont_aux g_c hgc_cont hg_id _ (hF_cl.union isClosed_singleton)
      subset_union_right).domRestrict.subtype_mk _
  }⟩

/-- Every finite-Jordan-boundary domain `D ⊆ OnePoint ℂ` of connectivity `m` is homeomorphic to
`OnePoint ℂ \ S` for a finite subset `S ⊆ OnePoint ℂ` of cardinality `m`. -/
theorem IsFiniteJordanDomain.exists_homeomorph_compl_finite
    {D : Set (OnePoint ℂ)} {m : ℕ} (hD : IsFiniteJordanDomain D m) :
    ∃ S : Set (OnePoint ℂ), S.Finite ∧ S.ncard = m ∧ Nonempty (↥D ≃ₜ ↥Sᶜ) := by
  classical
  rcases hD with ⟨rfl, rfl⟩ | ⟨φ, C, _, hC, _, hdisjH, hcompl⟩
  · refine ⟨∅, finite_empty, ncard_empty _, ⟨Homeomorph.setCongr compl_empty.symm⟩⟩
  · -- Step 1: Apply Schoenflies to each Jordan curve and find pairwise disjoint ε-thickenings.
    choose e _ _ heC using fun i ↦ (hC i).exists_homeomorph_image_sphere
    let K : Fin m → Set ℂ := fun i ↦ filledHull (C i)
    have hK_comp : ∀ i, IsCompact (K i) := fun i ↦ (hC i).isCompact_filledHull
    let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    choose δ hδ_pos hδ_disj using fun p (hp : p ∈ pairs) ↦
      (hdisjH (Finset.mem_filter.mp hp).2).exists_thickenings (hK_comp p.1) (hK_comp p.2).isClosed
    let ε : ℝ := if hemp : pairs.Nonempty then
      pairs.inf' hemp fun p ↦ if hp : p ∈ pairs then δ p hp else 1 else 1
    have hε : 0 < ε := by
      dsimp [ε]; split_ifs with hemp
      · rw [Finset.lt_inf'_iff]; intro p hp; simpa [hp] using hδ_pos p hp
      · exact zero_lt_one
    have hthick : Pairwise (Disjoint on fun i ↦ thickening ε (K i)) := by
      intro i j hij
      have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hle : ε ≤ δ (i, j) hp := by
        dsimp [ε]; split_ifs with hemp
        · refine (Finset.inf'_le (f := fun p ↦ if hp : p ∈ pairs then δ p hp else 1) hp).trans_eq ?_
          simp [hp]
        · exact absurd ⟨(i, j), hp⟩ hemp
      exact (hδ_disj (i, j) hp).mono (thickening_mono hle _) (thickening_mono hle _)
    -- Step 2: Enclose each disk inside a larger topological disk `B_cl i` remaining pairwise disj.
    have hex_r : ∀ i : Fin m, ∃ r > (1 : ℝ), e i '' closedBall 0 r ⊆ thickening ε (K i) := by
      intro i
      have hsub : closedBall (0 : ℂ) 1 ⊆ (e i).symm '' thickening ε (K i) := by
        have hsym : (e i).symm '' (e i '' closedBall 0 1) = closedBall 0 1 := by ext z; simp
        rw [← hsym, heC i]; exact image_mono (self_subset_thickening hε _)
      obtain ⟨η, hη, hη_sub⟩ :=
        (isCompact_closedBall (x := (0 : ℂ)) (r := 1)).exists_thickening_subset_open
          ((e i).symm.isOpenMap _ isOpen_thickening) hsub
      refine ⟨1 + η / 2, by linarith, ?_⟩
      have h1 := image_mono (f := e i) (((closedBall_subset_ball (by linarith) :
        closedBall (0 : ℂ) (1 + η / 2) ⊆ ball 0 (1 + η)).trans
        (ball_one_add_subset_thickening_closedBall hη)).trans hη_sub)
      exact h1.trans (by intro z; simp)
    choose r hr hB_sub using hex_r
    let B_cl : Fin m → Set (OnePoint ℂ) := fun i ↦ OnePoint.some '' (e i '' closedBall 0 (r i))
    have hB_disj : Pairwise (Disjoint on B_cl) := fun i j hij ↦
      Set.disjoint_image_of_injective coe_injective ((hthick hij).mono (hB_sub i) (hB_sub j))
    -- Step 3: Inductively collapse each filled disk `K i` to `e i 0` inside `OnePoint ℂ`.
    let F_set : Finset (Fin m) → Set (OnePoint ℂ) := fun s ↦
      (⋃ i ∈ s, {(e i 0 : OnePoint ℂ)}) ∪ (⋃ i ∉ s, OnePoint.some '' K i)
    have hind : ∀ s : Finset (Fin m), Nonempty (↥((F_set ∅)ᶜ) ≃ₜ ↥((F_set s)ᶜ)) := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨Homeomorph.refl _⟩
      | @insert a s ha ih =>
        obtain ⟨hprev⟩ := ih
        let F_rest : Set (OnePoint ℂ) :=
          (⋃ i ∈ s, {(e i 0 : OnePoint ℂ)}) ∪ (⋃ i ∉ insert a s, OnePoint.some '' K i)
        have hF_cl : IsClosed F_rest :=
          (isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦
            isClosed_singleton).union (isClosed_iUnion_of_finite fun i ↦
              isClosed_iUnion_of_finite fun _ ↦
                ((hK_comp i).image OnePoint.continuous_coe).isClosed)
        have hF_disj : Disjoint F_rest (B_cl a) :=
          disjoint_union_left.mpr ⟨disjoint_iUnion₂_left.mpr fun i hi ↦
            disjoint_singleton_left.mpr (disjoint_left.mp (hB_disj fun (h : i = a) ↦ ha (h ▸ hi))
              ⟨e i 0, ⟨0, mem_closedBall_self (by linarith [hr i]), rfl⟩, rfl⟩),
            disjoint_iUnion₂_left.mpr fun i hi ↦
              (hB_disj fun (h : i = a) ↦ hi (Finset.mem_insert.mpr (Or.inl h))).mono_left
                (by dsimp [K, B_cl]; rw [← heC i]; exact image_mono (image_mono
                  (closedBall_subset_closedBall (hr i).le)))⟩
        have heq_s : F_set s = F_rest ∪ OnePoint.some '' (e a '' closedBall 0 1) := by
          rw [heC a]; ext x; simp only [F_set, F_rest, Finset.mem_insert, not_or, mem_union,
            mem_iUnion, mem_singleton_iff]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inl h1)) fun ⟨i, hi, hxi⟩ ↦
            if hia : i = a then Or.inr (hia ▸ hxi) else Or.inl (Or.inr ⟨i, ⟨hia, hi⟩, hxi⟩),
            fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl fun ⟨i, hi, hxi⟩ ↦ Or.inr ⟨i, hi.2, hxi⟩)
              fun h0 ↦ Or.inr ⟨a, ha, h0⟩⟩
        have heq_ins : F_set (insert a s) = F_rest ∪ {(e a 0 : OnePoint ℂ)} := by
          ext x; simp only [F_set, F_rest, Finset.mem_insert, mem_union, mem_iUnion,
            mem_singleton_iff]
          exact ⟨fun h ↦ h.elim (fun ⟨i, hi, hxi⟩ ↦ hi.elim (fun hia ↦ Or.inr (hia ▸ hxi))
            fun his ↦ Or.inl (Or.inl ⟨i, his, hxi⟩)) (Or.inl ∘ Or.inr),
            fun h ↦ h.elim (fun h1 ↦ h1.elim (fun ⟨i, his, hxi⟩ ↦ Or.inl ⟨i, Or.inr his, hxi⟩)
              Or.inr) fun h0 ↦ Or.inl ⟨a, Or.inl rfl, h0⟩⟩
        obtain ⟨hstep⟩ := replace_compact_disk_homeomorph (hr a) hF_cl hF_disj
        exact ⟨hprev.trans ((Homeomorph.setCongr (congrArg Compl.compl heq_s)).trans
          (hstep.trans (Homeomorph.setCongr (congrArg Compl.compl heq_ins.symm))))⟩
    -- Step 4: Compose `φ` with the full-set collapse to `S = range (fun i ↦ e i 0)`.
    obtain ⟨h_all⟩ := hind Finset.univ
    let S : Set (OnePoint ℂ) := range fun i : Fin m ↦ (e i 0 : OnePoint ℂ)
    have hp_inj : Injective fun i : Fin m ↦ (e i 0 : OnePoint ℂ) := fun i j hij ↦ by
      dsimp only at hij; by_contra hne
      have hj : (e j 0 : OnePoint ℂ) ∈ B_cl j :=
        ⟨e j 0, ⟨0, mem_closedBall_self (by linarith [hr j]), rfl⟩, rfl⟩
      rw [← hij] at hj
      exact disjoint_left.mp (hB_disj hne)
        ⟨e i 0, ⟨0, mem_closedBall_self (by linarith [hr i]), rfl⟩, rfl⟩ hj
    have hF0 : F_set ∅ = (φ '' D)ᶜ := by
      rw [hcompl]; ext x; simp only [F_set, K, Finset.notMem_empty, not_false_eq_true, iUnion_true,
        iUnion_false, iUnion_empty, empty_union, mem_iUnion, mem_image]
      exact ⟨fun ⟨i, y, hy, h⟩ ↦ ⟨y, ⟨i, hy⟩, h⟩, fun ⟨y, ⟨i, hy⟩, h⟩ ↦ ⟨i, y, hy, h⟩⟩
    have hFm : F_set Finset.univ = S := by ext x; simp [F_set, S, eq_comm]
    refine ⟨S, finite_range _, (ncard_range_of_injective hp_inj).trans (Nat.card_fin m),
      ⟨(φ.image D).trans ((Homeomorph.setCongr (by rw [hF0, compl_compl])).trans
        (h_all.trans (Homeomorph.setCongr (congrArg Compl.compl hFm))))⟩⟩

/-- Every finite-Jordan-boundary domain `D ⊆ OnePoint ℂ` is open in `OnePoint ℂ`. -/
theorem IsFiniteJordanDomain.isOpen {D : Set (OnePoint ℂ)} {m : ℕ}
    (hD : IsFiniteJordanDomain D m) : IsOpen D := by
  rcases hD with ⟨_, rfl⟩ | ⟨φ, C, _, hC, _, _, hcompl⟩
  · exact isOpen_univ
  · have hopen_img : IsOpen (φ '' D) := by
      rw [← isClosed_compl_iff, hcompl]
      exact ((isCompact_iUnion fun i ↦ (hC i).isCompact_filledHull).image
        OnePoint.continuous_coe).isClosed
    rw [← φ.preimage_image D]; exact hopen_img.preimage φ.continuous

/-- Every finite-Jordan-boundary domain `D ⊆ OnePoint ℂ` is connected. -/
theorem IsFiniteJordanDomain.isConnected {D : Set (OnePoint ℂ)} {m : ℕ}
    (hD : IsFiniteJordanDomain D m) : IsConnected D := by
  obtain ⟨S, hS_fin, _, ⟨e⟩⟩ := hD.exists_homeomorph_compl_finite
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have hpre : IsPreconnected Sᶜ :=
    isPreconnected_compl_of_isDiscrete_of_one_lt_rank (X := OnePoint ℂ) (E := ℂ)
      hrank hS_fin.isClosed hS_fin.isDiscrete
  have _ : ConnectedSpace ↥Sᶜ := isConnected_iff_connectedSpace.mp
    ⟨(Set.compl_eq_univ_sdiff S).symm ▸ (Set.infinite_univ.sdiff hS_fin).nonempty, hpre⟩
  have _ : ConnectedSpace ↥D := e.symm.surjective.connectedSpace e.symm.continuous
  exact isConnected_iff_connectedSpace.mpr inferInstance

/-- Every finite-Jordan-boundary domain `D ⊆ OnePoint ℂ` is nonempty. -/
theorem IsFiniteJordanDomain.nonempty {D : Set (OnePoint ℂ)} {m : ℕ}
    (hD : IsFiniteJordanDomain D m) : D.Nonempty := hD.isConnected.nonempty

/-- Every finite-Jordan-boundary domain `D ⊆ OnePoint ℂ` has finite CW type. -/
theorem IsFiniteJordanDomain.finiteCWType {D : Set (OnePoint ℂ)} {m : ℕ}
    (hD : IsFiniteJordanDomain D m) : FiniteCWType ↥D := by
  obtain ⟨S, hS_fin, _, ⟨e⟩⟩ := hD.exists_homeomorph_compl_finite
  have _ : FiniteCWType ↥Sᶜ :=
    PaperLib.Analysis.Complex.RiemannSurface.finiteCWType_compl_of_finite hS_fin
  exact e.finiteCWType

/-- The Euler characteristic of a finite-Jordan-boundary domain `D ⊆ OnePoint ℂ` of connectivity
`m` equals `2 - m`. -/
theorem IsFiniteJordanDomain.eulerChar {D : Set (OnePoint ℂ)} {m : ℕ}
    (hD : IsFiniteJordanDomain D m) [FiniteCWType ↥D] :
    TauCeti.eulerChar ↥D = 2 - (m : ℤ) := by
  obtain ⟨S, hS_fin, hS_card, ⟨e⟩⟩ := hD.exists_homeomorph_compl_finite
  have _ : FiniteCWType ↥Sᶜ :=
    PaperLib.Analysis.Complex.RiemannSurface.finiteCWType_compl_of_finite hS_fin
  have _ : FiniteCWType (OnePoint ℂ) :=
    PaperLib.Analysis.Complex.RiemannSurface.finiteCWType (OnePoint ℂ)
  have hS2 : TauCeti.eulerChar (OnePoint ℂ) = 2 := by
    have heq : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
      rw [Complex.finrank_real_complex]; rfl
    rw [(onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) heq).eulerChar_eq,
      eulerChar_sphere (n := 2) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))]
    norm_num
  rw [e.eulerChar_eq,
    eulerChar_compl_of_finite_of_finrank_eq_two Complex.finrank_real_complex hS_fin,
    hS2, hS_card]

end FiniteJordanDomains

/-! ### Local degree and Riemann--Hurwitz formula for Jordan-boundary domains -/

section RiemannHurwitzJordanDomain

/-- The **local degree** of a map `f : X → Y` at `x : X`: the unique natural number `e` such that
`TauCeti.IsLocalPowerAt f x e` whenever such an exponent exists, and `0` otherwise. -/
@[expose] noncomputable def localDegreeAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x : X) : ℕ := by
  classical
  exact if h : ∃ e : ℕ, IsLocalPowerAt f x e then h.choose else 0

/-- Explicit unfolding of `Topology.localDegreeAt`. -/
theorem localDegreeAt_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x : X) :
    localDegreeAt f x =
      (by classical exact if h : ∃ e : ℕ, IsLocalPowerAt f x e then h.choose else 0) := rfl

/-- When `TauCeti.IsLocalPowerAt f x e` holds, `Topology.localDegreeAt f x = e`. -/
theorem localDegreeAt_eq_of_isLocalPowerAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} {e : ℕ} (h : IsLocalPowerAt f x e) :
    localDegreeAt f x = e := by
  classical
  have hex : ∃ e' : ℕ, IsLocalPowerAt f x e' := ⟨e, h⟩
  dsimp only [localDegreeAt]; split_ifs
  exact ‹∃ e : ℕ, IsLocalPowerAt f x e›.choose_spec.unique h

/-- If `f` is locally a power map at `x`, then `TauCeti.IsLocalPowerAt f x (localDegreeAt f x)`. -/
theorem isLocalPowerAt_localDegreeAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} (h : ∃ e : ℕ, IsLocalPowerAt f x e) :
    IsLocalPowerAt f x (localDegreeAt f x) := by
  obtain ⟨e, he⟩ := h; rwa [localDegreeAt_eq_of_isLocalPowerAt he]

/-- If `f` is locally a power map at `x`, then `1 ≤ localDegreeAt f x`. -/
theorem localDegreeAt_pos {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} (h : ∃ e : ℕ, IsLocalPowerAt f x e) :
    1 ≤ localDegreeAt f x :=
  Nat.pos_of_ne_zero (isLocalPowerAt_localDegreeAt h).ne_zero

private lemma isLocalHomeomorphOn_of_forall_isLocalPowerAt_one {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {s : Set X} (h : ∀ x ∈ s, IsLocalPowerAt f x 1) :
    IsLocalHomeomorphOn f s := by
  intro x hx
  obtain ⟨φ, ψ, hxφ, hmaps, _, _, hpow⟩ := isLocalPowerAt_iff.mp (h x hx)
  have hmodel : ∀ z ∈ φ.source, ψ (f z) = φ z := fun z hz ↦ by
    have h1 := hpow (φ z) (φ.map_source hz)
    rwa [φ.left_inv hz, pow_one] at h1
  refine ⟨{
    toFun := f
    invFun := fun y ↦ φ.symm (ψ y)
    source := φ.source
    target := ψ.source ∩ ψ ⁻¹' φ.target
    map_source' := fun z hz ↦ ⟨hmaps hz, by
      change ψ (f z) ∈ φ.target; rw [hmodel z hz]; exact φ.map_source hz⟩
    map_target' := fun y hy ↦ φ.map_target hy.2
    left_inv' := fun z hz ↦ by rw [hmodel z hz, φ.left_inv hz]
    right_inv' := fun y hy ↦ by
      have hsrc : φ.symm (ψ y) ∈ φ.source := φ.map_target hy.2
      apply ψ.injOn (hmaps hsrc) hy.1
      rw [hmodel _ hsrc, φ.right_inv hy.2]
    open_source := φ.open_source
    open_target := ψ.isOpen_inter_preimage φ.open_target
    continuousOn_toFun := fun z hz ↦ by
      have hc := (ψ.continuousAt_symm (ψ.map_source (hmaps hz))).comp_of_eq
        (φ.continuousAt hz) (hmodel z hz).symm
      have heq : f =ᶠ[𝓝 z] fun z' ↦ ψ.symm (φ z') := by
        filter_upwards [φ.open_source.mem_nhds hz] with z' hz'
        exact (ψ.left_inv (hmaps hz')).symm.trans (congrArg ψ.symm (hmodel z' hz'))
      exact (hc.congr_of_eventuallyEq heq).continuousWithinAt
    continuousOn_invFun := φ.symm.continuousOn.comp
      (ψ.continuousOn.mono inter_subset_left) fun _ hy ↦ hy.2
  }, hxφ, rfl⟩

private lemma finiteCWType_compl_of_isFiniteJordanDomain {D : Set (OnePoint ℂ)} {m : ℕ}
    (hD : IsFiniteJordanDomain D m) {B : Set ↥D} (hB : B.Finite) :
    FiniteCWType ↥Bᶜ := by
  obtain ⟨S, hS_fin, _, ⟨e⟩⟩ := hD.exists_homeomorph_compl_finite
  let S' : Set (OnePoint ℂ) := S ∪ (Subtype.val '' (e '' B))
  have hS'_fin : S'.Finite := hS_fin.union ((hB.image e).image _)
  have hto : ∀ z : ↥Bᶜ, (e z.val).val ∈ S'ᶜ := fun z ↦ by
    rintro (hzS | ⟨_, ⟨w, hwB, rfl⟩, hzw⟩)
    · exact (e z.val).property hzS
    · exact z.property (e.injective (Subtype.ext hzw.symm) ▸ hwB)
  have hinv : ∀ w : ↥S'ᶜ, e.symm ⟨w.val, fun h ↦ w.property (Or.inl h)⟩ ∈ Bᶜ := fun w hwB ↦
    w.property (Or.inr ⟨⟨w.val, fun h ↦ w.property (Or.inl h)⟩,
      ⟨e.symm ⟨w.val, fun h ↦ w.property (Or.inl h)⟩, hwB, e.apply_symm_apply _⟩, rfl⟩)
  let eB : ↥Bᶜ ≃ₜ ↥S'ᶜ :=
    { toFun := fun z ↦ ⟨(e z.val).val, hto z⟩
      invFun := fun w ↦ ⟨e.symm ⟨w.val, fun h ↦ w.property (Or.inl h)⟩, hinv w⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (e.symm_apply_apply z)
      right_inv := by
        rintro ⟨w, hw⟩; apply Subtype.ext; dsimp only
        exact congrArg Subtype.val (e.apply_symm_apply ⟨w, fun h ↦ hw (Or.inl h)⟩)
      continuous_toFun :=
        (continuous_subtypeVal.comp (e.continuous.comp continuous_subtypeVal)).subtype_mk hto
      continuous_invFun :=
        (e.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk hinv }
  have instS' : FiniteCWType ↥S'ᶜ :=
    PaperLib.Analysis.Complex.RiemannSurface.finiteCWType_compl_of_finite hS'_fin
  exact @Homeomorph.finiteCWType _ _ _ _ instS' eB

/-- **Riemann--Hurwitz formula for finite-Jordan-boundary domains.** If `D₁, D₂ ⊆ OnePoint ℂ`
are finite-Jordan-boundary domains of connectivities `d₁` and `d₂`, and `f : D₁ → D₂` is a
continuous proper surjective map of degree `d ≥ 1` that is locally `w ↦ w ^ e` at every point with
finite branch locus `B₀ = {z | 1 < localDegreeAt f z}` and total branch multiplicity
`L = ∑ z ∈ B₀, (localDegreeAt f z - 1)`, then
`(2 : ℤ) - (d₁ : ℤ) = (d : ℤ) * (2 - (d₂ : ℤ)) - (L : ℤ)`. -/
theorem riemannHurwitz_jordanDomain
    {D₁ D₂ : Set (OnePoint ℂ)} {d₁ d₂ d : ℕ}
    (hD₁ : IsFiniteJordanDomain D₁ d₁) (hD₂ : IsFiniteJordanDomain D₂ d₂)
    (_hd : 1 ≤ d) {f : ↥D₁ → ↥D₂}
    (_hf_cont : Continuous f) (hf_prop : IsProperMap f) (_hf_surj : Function.Surjective f)
    (hpow : ∀ z : ↥D₁, ∃ e : ℕ, IsLocalPowerAt f z e)
    (hfin : ∀ w : ↥D₂, (f ⁻¹' {w}).Finite)
    (hdeg : ∀ w : ↥D₂, ∑ z ∈ (hfin w).toFinset, localDegreeAt f z = d)
    (hbranch : {z : ↥D₁ | 1 < localDegreeAt f z}.Finite) :
    (2 : ℤ) - (d₁ : ℤ) =
      (d : ℤ) * (2 - (d₂ : ℤ)) -
        ((∑ z ∈ hbranch.toFinset, (localDegreeAt f z - 1) : ℕ) : ℤ) := by
  let branchSet : Set ↥D₁ := {z : ↥D₁ | 1 < localDegreeAt f z}
  let B : Set ↥D₂ := f '' branchSet
  have hB : B.Finite := hbranch.image f
  have hfB : (f ⁻¹' B).Finite := by
    rw [show f ⁻¹' B = ⋃ w ∈ B, f ⁻¹' {w} by
      ext z; simp only [B, mem_preimage, mem_iUnion, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨f z, ⟨y, hy, hyz⟩, rfl⟩,
        fun ⟨w, ⟨y, hy, hyw⟩, hzw⟩ ↦ ⟨y, hy, hyw.trans hzw.symm⟩⟩]
    exact hB.biUnion fun w _ ↦ hfin w
  have _ : FiniteCWType ↥D₁ := hD₁.finiteCWType
  have _ : FiniteCWType ↥D₂ := hD₂.finiteCWType
  have _ : FiniteCWType ↥Bᶜ := finiteCWType_compl_of_isFiniteJordanDomain hD₂ hB
  have _ : ChartedSpace ℂ ↥D₁ := Opens.instChartedSpace ⟨D₁, hD₁.isOpen⟩
  have _ : ChartedSpace ℂ ↥D₂ := Opens.instChartedSpace ⟨D₂, hD₂.isOpen⟩
  have _ : LocallyCompactSpace ↥D₂ := hD₂.isOpen.locallyCompactSpace
  have hunbranched : ∀ z : ↥D₁, f z ∉ B → localDegreeAt f z = 1 := fun z hzB ↦ by
    have hle : localDegreeAt f z ≤ 1 := by
      by_contra hgt; push Not at hgt; exact hzB ⟨z, hgt, rfl⟩
    have hge : 1 ≤ localDegreeAt f z := localDegreeAt_pos (hpow z); omega
  have hloc : IsLocalHomeomorphOn f (f ⁻¹' Bᶜ) :=
    isLocalHomeomorphOn_of_forall_isLocalPowerAt_one fun z hz ↦
      hunbranched z hz ▸ isLocalPowerAt_localDegreeAt (hpow z)
  have hcov : IsCoveringMap (fun z : ↥(f ⁻¹' B)ᶜ ↦ (⟨f z.val, z.property⟩ : ↥Bᶜ)) :=
    (IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage
      hB.isClosed.isOpen_compl hloc fun K _ hK ↦
        hf_prop.isCompact_preimage hK).isCoveringMap_restrictPreimage
  let f_res : ↥(f ⁻¹' B)ᶜ → ↥Bᶜ := fun z ↦ ⟨f z.val, z.property⟩
  have hfib_bij : ∀ w : ↥Bᶜ, (f_res ⁻¹' {w}) ≃ (f ⁻¹' {w.val}) := fun w ↦
    { toFun := fun z ↦ ⟨z.val.val, congrArg Subtype.val z.property⟩
      invFun := fun z ↦ ⟨⟨z.val, fun hzB ↦ w.property (z.property ▸ hzB)⟩, Subtype.ext z.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hd_res : ∀ w : ↥Bᶜ, Nat.card ↥(f_res ⁻¹' {w}) = d := by
    intro w
    rw [Nat.card_congr (hfib_bij w), Nat.card_coe_set_eq, ncard_eq_toFinset_card _ (hfin w.val)]
    have hsum1 : ∑ z ∈ (hfin w.val).toFinset, localDegreeAt f z =
        ∑ _z ∈ (hfin w.val).toFinset, 1 := Finset.sum_congr rfl fun z hz ↦
      hunbranched z (((hfin w.val).mem_toFinset.mp hz) ▸ w.property)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum1; rw [← hsum1, hdeg w.val]
  have hχ := eulerChar_riemannHurwitz_of_isCoveringMap_compl
    (EX := ℂ) (EY := ℂ) Complex.finrank_real_complex Complex.finrank_real_complex
    hB hfB hcov (fun w ↦ @Finite.of_equiv _ _ (hfin w.val).to_subtype (hfib_bij w).symm) hd_res
    (fun w _ ↦ by rw [finsum_mem_eq_finite_toFinset_sum _ (hfin w), hdeg w])
    (fun z _ ↦ localDegreeAt_pos (hpow z))
  rw [hD₁.eulerChar, hD₂.eulerChar, finsum_mem_eq_finite_toFinset_sum _ hfB] at hχ
  have hram : (∑ z ∈ hfB.toFinset, (localDegreeAt f z - 1)) =
      ∑ z ∈ hbranch.toFinset, (localDegreeAt f z - 1) := by
    refine (Finset.sum_subset (fun z hz ↦ hfB.mem_toFinset.mpr
      ⟨z, hbranch.mem_toFinset.mp hz, rfl⟩) fun z _ hzn ↦ ?_).symm
    rw [hbranch.mem_toFinset] at hzn; change ¬ (1 < localDegreeAt f z) at hzn; omega
  rwa [hram] at hχ

end RiemannHurwitzJordanDomain

/-! ### Planar unicoherence and Šura-Bura frontier component injection -/

section PlanarUnicoherenceAndSuraBura

private lemma isUnicoherentSpace_of_simplyConnectedSpace {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    IsUnicoherentSpace X := by
  classical
  refine ⟨inferInstance, fun A B hA_cl hB_cl hA_conn hB_conn hcov ↦ ?_⟩
  -- Step 1: Show `A ∩ B` is nonempty by connectedness of `X`.
  have hAB_ne : (A ∩ B).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ A B hA_cl hB_cl
      (hcov.symm ▸ Subset.rfl) (by rw [univ_inter, hemp]) with hsubA | hsubB
    · obtain ⟨b, hb⟩ := hB_conn.nonempty
      exact eq_empty_iff_forall_notMem.mp hemp b ⟨hsubA (mem_univ b), hb⟩
    · obtain ⟨a, ha⟩ := hA_conn.nonempty
      exact eq_empty_iff_forall_notMem.mp hemp a ⟨ha, hsubB (mem_univ a)⟩
  refine ⟨hAB_ne, ?_⟩
  -- Step 2: Suppose `A ∩ B` splits into `U₀, V₀` and construct a map `f : X → Circle`.
  by_contra hnot; rw [isPreconnected_iff_subset_of_disjoint_closed] at hnot; push Not at hnot
  rcases hnot with ⟨U₀, V₀, hU₀, hV₀, hsub_uv, hdisj_uv, hnotU, hnotV⟩
  have hUV_disj : Disjoint (A ∩ B ∩ U₀) (A ∩ B ∩ V₀) := disjoint_left.mpr fun x hxU hxV ↦
    (eq_empty_iff_forall_notMem.mp hdisj_uv x ⟨hxU.1, hxU.2, hxV.2⟩).elim
  obtain ⟨u, huAB, huV₀⟩ := not_subset.mp hnotV
  obtain ⟨v, hvAB, hvU₀⟩ := not_subset.mp hnotU
  obtain ⟨g, hgU, hgV, -⟩ := exists_continuous_zero_one_of_isClosed
    ((hA_cl.inter hB_cl).inter hU₀) ((hA_cl.inter hB_cl).inter hV₀) hUV_disj
  let f : X → Circle :=
    A.piecewise (fun x ↦ Circle.exp (Real.pi * g x)) (fun x ↦ Circle.exp (-Real.pi * g x))
  have hglue : ∀ x ∈ A ∩ B, Circle.exp (Real.pi * g x) = Circle.exp (-Real.pi * g x) := by
    intro x hx; rcases hsub_uv hx with hxU₀ | hxV₀
    · simp [hgU ⟨hx, hxU₀⟩]
    · simp only [hgV ⟨hx, hxV₀⟩, Pi.one_apply, mul_one, Circle.exp_eq_exp]; exact ⟨1, by ring⟩
  have hf_cont : Continuous f :=
    (Circle.exp.continuous.comp (continuous_const.mul g.continuous)).piecewise
      (fun x hx ↦ hglue x ⟨hA_cl.frontier_subset hx, hB_cl.closure_eq ▸ closure_mono (s := Aᶜ)
        (fun y (hy : y ∈ Aᶜ) ↦ (eq_univ_iff_forall.mp hcov y).resolve_left hy)
        (frontier_compl A ▸ hx).1⟩)
      (Circle.exp.continuous.comp (continuous_const.mul g.continuous))
  -- Step 3: Lift `f` along `Circle.exp` using simple connectedness and force constancy on `A`, `B`.
  obtain ⟨x₀, hx₀A⟩ := hA_conn.nonempty
  obtain ⟨θ, ⟨_, hθcomp⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hf_cont⟩ x₀
      (Real.pi * g x₀) (by simp [f, piecewise_eq_of_mem _ _ _ hx₀A])
  have hexp_one_disc : IsDiscrete (Circle.exp ⁻¹' {(1 : Circle)}) := by
    rw [isDiscrete_iff_nhdsNE]; intro t ht; rw [inf_principal_eq_bot]
    refine mem_nhdsWithin.mpr ⟨Ioo (t - Real.pi) (t + Real.pi), isOpen_Ioo,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, fun s ⟨hs, hsne⟩ hs1 ↦ ?_⟩
    rw [mem_preimage, mem_singleton_iff] at ht hs1
    have hdiff : Circle.exp (s - t) = 1 := by rw [Circle.exp_sub, hs1, ht, div_one]
    rw [← Circle.exp_zero, Circle.exp_eq_exp] at hdiff; obtain ⟨n, hn⟩ := hdiff
    have hn0 : n = 0 := by
      by_contra hne0
      have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne0
      have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      have h2pi : 2 * Real.pi ≤ |(n : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos h2pi_pos]; nlinarith
      have hst : |s - t| = |(n : ℝ) * (2 * Real.pi)| := by rw [hn, zero_add]
      rw [← hst] at h2pi
      rcases le_abs.mp h2pi with h1 | h2 <;> linarith [hs.1, hs.2, Real.pi_pos]
    subst hn0; simp only [zero_add, Int.cast_zero, zero_mul] at hn; exact hsne (sub_eq_zero.mp hn)
  have hconst : ∀ {S : Set X} {σ : ℝ}, IsConnected S →
      (∀ x ∈ S, Circle.exp (θ x - σ * g x) = 1) →
      ((fun x ↦ θ x - σ * g x) '' S).Subsingleton := fun hS h1 ↦
    hexp_one_disc.isTotallyDisconnected _ (by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx)
      (hS.isPreconnected.image _
        (θ.continuous.sub (continuous_const.mul g.continuous)).continuousOn)
  have hh₁_sub := hconst (σ := Real.pi) hA_conn fun x hxA ↦ by
    rw [Circle.exp_sub]; change (Circle.exp ∘ θ) x / Circle.exp (Real.pi * g x) = 1
    rw [hθcomp]; simp [f, piecewise_eq_of_mem _ _ _ hxA]
  have hh₂_sub := hconst (σ := -Real.pi) hB_conn fun x hxB ↦ by
    rw [Circle.exp_sub]; change (Circle.exp ∘ θ) x / Circle.exp (-Real.pi * g x) = 1
    rw [hθcomp]; dsimp [f]
    by_cases hxA : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hxA, hglue x ⟨hxA, hxB⟩]; simp
    · rw [piecewise_eq_of_notMem _ _ _ hxA]; simp
  have heq₁ := hh₁_sub ⟨u, huAB.1, rfl⟩ ⟨v, hvAB.1, rfl⟩
  have heq₂ := hh₂_sub ⟨u, huAB.2, rfl⟩ ⟨v, hvAB.2, rfl⟩
  dsimp only at heq₁ heq₂
  rw [hgU ⟨huAB, (hsub_uv huAB).resolve_right huV₀⟩,
    hgV ⟨hvAB, (hsub_uv hvAB).resolve_left hvU₀⟩] at heq₁ heq₂
  simp only [Pi.zero_apply, Pi.one_apply] at heq₁ heq₂; linarith [Real.pi_pos]

/-- The Riemann sphere `OnePoint ℂ` is a unicoherent topological space. -/
theorem isUnicoherentSpace_onePoint_complex : IsUnicoherentSpace (OnePoint ℂ) := by
  have heq : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
    rw [Complex.finrank_real_complex]; rfl
  let e : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) heq
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (by decide)
  have _ : LocallyPathConnectedSpace (OnePoint ℂ) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (OnePoint ℂ)
  have _ : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    e.locallyPathConnectedSpace
  rw [e.isUnicoherentSpace_iff]; exact isUnicoherentSpace_of_simplyConnectedSpace

/-- **Connectedness of the frontier of a full plane continuum.** If `K ⊆ ℂ` is compact and
connected and its complement `Kᶜ` is connected, then `frontier K` is connected. -/
theorem isConnected_frontier_of_compact_connected_compl {K : Set ℂ}
    (hK_comp : IsCompact K) (hK_conn : IsConnected K) (hKc_conn : IsConnected Kᶜ) :
    IsConnected (frontier K) := by
  let ι : ℂ → OnePoint ℂ := OnePoint.some
  let A : Set (OnePoint ℂ) := ι '' K
  let B : Set (OnePoint ℂ) := closure (ι '' Kᶜ)
  have hA_cl : IsClosed A := (hK_comp.image OnePoint.continuous_coe).isClosed
  have hcov : A ∪ B = univ := by
    have hr : closure (range ι) = univ := OnePoint.denseRange_coe.closure_eq
    rw [show range ι = ι '' K ∪ ι '' Kᶜ by rw [← image_union, union_compl_self, image_univ],
      closure_union, hA_cl.closure_eq] at hr
    exact hr
  have hinter_conn : IsConnected (A ∩ B) :=
    isUnicoherentSpace_onePoint_complex.isConnected_inter hA_cl isClosed_closure
      (hK_conn.image ι OnePoint.continuous_coe.continuousOn)
      (hKc_conn.image ι OnePoint.continuous_coe.continuousOn).closure hcov
  have hinter_eq : A ∩ B = ι '' frontier K := by
    have hcl_eq : ι ⁻¹' B = closure Kᶜ :=
      (OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image Kᶜ).symm
    ext x; induction x using OnePoint.rec with
    | infty => simp [A, ι]
    | coe z =>
      simp only [A, ι, mem_inter_iff, coe_injective.mem_set_image]
      have hzB : (z : OnePoint ℂ) ∈ B ↔ z ∈ closure Kᶜ := by rw [← mem_preimage, hcl_eq]
      rw [hzB, frontier, hK_comp.isClosed.closure_eq, closure_compl, Set.mem_sdiff, mem_compl_iff]
  rw [hinter_eq] at hinter_conn
  exact ⟨image_nonempty.mp hinter_conn.nonempty,
    (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).mp hinter_conn.isPreconnected⟩

private lemma isOpen_of_isClosed_compl_sub {C W V : Set ℂ} (hC : IsClosed C) (hW : W ⊆ Cᶜ)
    (hdisj : Disjoint W V) (hunion : W ∪ V = Cᶜ)
    (hV_cl : IsClosed (Subtype.val ⁻¹' V : Set ↥Cᶜ)) : IsOpen W := by
  obtain ⟨F, hF_cl, hFV⟩ := isClosed_induced_iff.mp hV_cl
  have hW_eq : W = Cᶜ ∩ Fᶜ := by
    ext z; constructor
    · intro hzW
      exact ⟨hW hzW, fun hzF ↦ disjoint_left.mp hdisj hzW (by
        have hmem : (⟨z, hW hzW⟩ : ↥Cᶜ) ∈ (Subtype.val ⁻¹' F : Set ↥Cᶜ) := hzF
        rw [hFV] at hmem; exact hmem)⟩
    · rintro ⟨hzC, hznF⟩; rcases (hunion.symm ▸ hzC : z ∈ W ∪ V) with hzW | hzV
      · exact hzW
      · have hmem : (⟨z, hzC⟩ : ↥Cᶜ) ∈ (Subtype.val ⁻¹' V : Set ↥Cᶜ) := hzV
        rw [← hFV] at hmem; exact absurd hmem hznF
  rw [hW_eq]; exact hC.isOpen_compl.inter hF_cl.isOpen_compl

/-- Every connected component `C` of a compact set `K ⊆ ℂ` with connected complement `Kᶜ` is
compact and connected, has connected complement `Cᶜ`, and satisfies `frontier C ⊆ frontier K`. -/
theorem isConnected_compl_and_frontier_subset_of_component {K : Set ℂ}
    (hK_comp : IsCompact K) (hKc_conn : IsConnected Kᶜ) (c : ConnectedComponents ↥K) :
    let C : Set ℂ := Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})
    IsCompact C ∧ IsConnected C ∧ IsConnected Cᶜ ∧ frontier C ⊆ frontier K := by
  intro C
  have _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe c
  have hfib_eq : (ConnectedComponents.mk ⁻¹' {c} : Set ↥K) = connectedComponent x₀ := by
    rw [← hx₀]; ext x; simp [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
  have hC_comp : IsCompact C :=
    (hfib_eq ▸ isClosed_connectedComponent).isCompact.image continuous_subtypeVal
  have hC_conn : IsConnected C :=
    (hfib_eq ▸ isConnected_connectedComponent).image Subtype.val continuous_subtypeVal.continuousOn
  have hC_sub_K : C ⊆ K := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hC_mem_iff : ∀ z (hz : z ∈ K), z ∈ C ↔ ConnectedComponents.mk (⟨z, hz⟩ : ↥K) = c :=
    fun z hz ↦ ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun h ↦ ⟨⟨z, hz⟩, h, rfl⟩⟩
  -- Step 1: Prove `Cᶜ` is connected by finding a clopen set `W_K ⊆ K` separating `C` in `ℂ`.
  have hCc_conn : IsConnected Cᶜ := by
    refine ⟨hKc_conn.nonempty.mono (compl_subset_compl.mpr hC_sub_K), ?_⟩
    by_contra hnot; rw [isPreconnected_iff_subset_of_disjoint_closed] at hnot; push Not at hnot
    rcases hnot with ⟨U₀, V₀, hU₀, hV₀, hsub_uv, hdisj_uv, hnotU, hnotV⟩
    let U : Set ℂ := Cᶜ ∩ U₀; let V : Set ℂ := Cᶜ ∩ V₀
    have hUV_union : U ∪ V = Cᶜ := by
      ext z; simp only [U, V, mem_union, mem_inter_iff]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hz ↦ (hsub_uv hz).elim (fun h ↦ Or.inl ⟨hz, h⟩) fun h ↦ Or.inr ⟨hz, h⟩⟩
    have hUV_disj : Disjoint U V := disjoint_left.mpr fun z hzU hzV ↦
      (eq_empty_iff_forall_notMem.mp hdisj_uv z ⟨hzU.1, hzU.2, hzV.2⟩).elim
    have hU_ne : U.Nonempty := by
      obtain ⟨z, hzC, hzV₀⟩ := not_subset.mp hnotV; exact ⟨z, hzC, (hsub_uv hzC).resolve_right hzV₀⟩
    have hV_ne : V.Nonempty := by
      obtain ⟨z, hzC, hzU₀⟩ := not_subset.mp hnotU; exact ⟨z, hzC, (hsub_uv hzC).resolve_left hzU₀⟩
    have hU_open : IsOpen U := isOpen_of_isClosed_compl_sub hC_comp.isClosed inter_subset_left
      hUV_disj hUV_union (isClosed_induced_iff.mpr ⟨V₀, hV₀, by ext x; simp [V]⟩)
    have hV_open : IsOpen V := isOpen_of_isClosed_compl_sub hC_comp.isClosed inter_subset_left
      hUV_disj.symm (union_comm U V ▸ hUV_union)
      (isClosed_induced_iff.mpr ⟨U₀, hU₀, by ext x; simp [U]⟩)
    suffices h_contra : ∀ (W₁ W₂ : Set ℂ), IsOpen W₁ → IsOpen W₂ → Disjoint W₁ W₂ →
        W₁ ∪ W₂ = Cᶜ → W₁.Nonempty → Kᶜ ⊆ W₂ → False by
      rcases hKc_conn.isPreconnected.subset_or_subset hU_open hV_open hUV_disj
        (hUV_union.symm ▸ compl_subset_compl.mpr hC_sub_K) with hKcU | hKcV
      · exact h_contra V U hV_open hU_open hUV_disj.symm (union_comm U V ▸ hUV_union) hV_ne hKcU
      · exact h_contra U V hU_open hV_open hUV_disj hUV_union hU_ne hKcV
    intro W₁ W₂ hW₁ hW₂ hW_disj hW_union hW₁_ne hKcW₂
    have hW₁_sub_K : W₁ ⊆ K := fun z hzW₁ ↦ by_contra fun hzKc ↦
      disjoint_left.mp hW_disj hzW₁ (hKcW₂ hzKc)
    have hfr_W₁ : frontier W₁ ⊆ C := fun z hz ↦ by_contra fun hzC ↦ by
      rcases (hW_union.symm ▸ hzC : z ∈ W₁ ∪ W₂) with hzW₁ | hzW₂
      · exact hz.2 (hW₁.interior_eq.symm ▸ hzW₁)
      · exact disjoint_left.mp (hW_disj.closure_left hW₂) hz.1 hzW₂
    obtain ⟨u₀, hu₀W₁⟩ := hW₁_ne; let uK : ↥K := ⟨u₀, hW₁_sub_K hu₀W₁⟩
    have hcomp₀_sub_W₁ : Subtype.val '' connectedComponent uK ⊆ W₁ := by
      have hdisj_fr : Disjoint (Subtype.val '' connectedComponent uK) (frontier W₁) := by
        refine disjoint_left.mpr fun z ⟨x, hx, hxz⟩ hzfr ↦ ?_
        rw [← hxz] at hzfr
        have hxc : ConnectedComponents.mk x = c := (hC_mem_iff x.val x.property).mp (hfr_W₁ hzfr)
        have huK_eq : ConnectedComponents.mk uK = ConnectedComponents.mk x :=
          ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hx)
        have hu₀C : u₀ ∈ C := (hC_mem_iff u₀ (hW₁_sub_K hu₀W₁)).mpr (huK_eq.trans hxc)
        exact (hW_union ▸ Or.inl hu₀W₁ : u₀ ∈ Cᶜ) hu₀C
      rcases (isPreconnected_connectedComponent.image Subtype.val
        continuous_subtypeVal.continuousOn).subset_interior_or_subset_compl_closure hdisj_fr with
        h_in | h_out
      · exact h_in.trans interior_subset
      · exact absurd (subset_closure hu₀W₁) (h_out ⟨uK, mem_connectedComponent, rfl⟩)
    have hdisj_inter : Disjoint (Subtype.val ⁻¹' W₁ : Set ↥K)ᶜ
        (⋂ (Z : {Z : Set ↥K // IsClopen Z ∧ uK ∈ Z}), Z.val) := by
      rw [← connectedComponent_eq_iInter_isClopen uK, disjoint_left]
      exact fun x hxn hx ↦ hxn (hcomp₀_sub_W₁ ⟨x, hx, rfl⟩)
    obtain ⟨F, hF⟩ :=
      (hW₁.preimage continuous_subtypeVal).isClosed_compl.isCompact.elim_finite_subfamily_closed
        (fun Z : {Z : Set ↥K // IsClopen Z ∧
            uK ∈ Z} ↦ Z.val) (fun Z ↦ Z.property.1.isClosed) hdisj_inter
    let W_K : Set ↥K := ⋂ Z ∈ F, Z.val
    have hWK_clopen : IsClopen W_K := isClopen_biInter_finset fun Z _ ↦ Z.property.1
    have hWK_sub_W₁ : Subtype.val '' W_K ⊆ W₁ := by
      rintro _ ⟨x, hxW, rfl⟩; by_contra hxW₁; exact disjoint_left.mp hF hxW₁ hxW
    have hWp_open : IsOpen (Subtype.val '' W_K : Set ℂ) := by
      obtain ⟨O, hO_open, hOW⟩ := isOpen_induced_iff.mp hWK_clopen.isOpen
      have hWp_eq : (Subtype.val '' W_K : Set ℂ) = O ∩ W₁ := by
        ext z
        exact ⟨by rintro ⟨x, hxW, rfl⟩; exact ⟨show x ∈ Subtype.val ⁻¹' O from hOW ▸ hxW,
          hWK_sub_W₁ ⟨x, hxW, rfl⟩⟩, fun ⟨hzO, hzW₁⟩ ↦ ⟨⟨z, hW₁_sub_K hzW₁⟩, hOW ▸ hzO, rfl⟩⟩
      rw [hWp_eq]; exact hO_open.inter hW₁
    have hWp_univ : (Subtype.val '' W_K : Set ℂ) = univ :=
      IsClopen.eq_univ ⟨(hWK_clopen.isClosed.isCompact.image continuous_subtypeVal).isClosed,
        hWp_open⟩ ⟨u₀, uK, mem_iInter₂.mpr fun Z _ ↦ Z.property.2, rfl⟩
    obtain ⟨c₀, hc₀C⟩ := hC_conn.nonempty
    exact (hW_union ▸ Or.inl (hWK_sub_W₁ (hWp_univ ▸ mem_univ c₀)) : c₀ ∈ Cᶜ) hc₀C
  -- Step 2: Show `frontier C ⊆ frontier K` via connected components inside `interior K`.
  have hfr_sub : frontier C ⊆ frontier K := by
    intro z hz
    have hzC : z ∈ C := hC_comp.isClosed.frontier_subset hz
    have hzK : z ∈ K := hC_sub_K hzC
    refine ⟨subset_closure hzK, fun hz_intK ↦ hz.2 ?_⟩
    let V_z : Set ℂ := connectedComponentIn (interior K) z
    have hVz_sub_K : V_z ⊆ K := (connectedComponentIn_subset _ _).trans interior_subset
    have hVz_sub_C : V_z ⊆ C := by
      intro w hw; have hwK : w ∈ K := hVz_sub_K hw; rw [hC_mem_iff w hwK]
      have hcoe_eq : ConnectedComponents.mk (⟨w, hwK⟩ : ↥K) =
          ConnectedComponents.mk (⟨z, hzK⟩ : ↥K) := by
        rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hwK hzK]
        exact (connectedComponentIn_eq
          (isPreconnected_connectedComponentIn.subset_connectedComponentIn
            (mem_connectedComponentIn hz_intK) hVz_sub_K hw)).symm
      exact hcoe_eq.trans ((hC_mem_iff z hzK).mp hzC)
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (isOpen_interior.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn hz_intK)) hVz_sub_C)
  exact ⟨hC_comp, hC_conn, hCc_conn, hfr_sub⟩

/-- **Šura-Bura frontier component theorem.** If `K ⊆ ℂ` is compact with connected complement `Kᶜ`,
and `K` has uncountably many connected components, then `frontier K` also has uncountably many
connected components. -/
theorem uncountable_connectedComponents_frontier_of_compact_connected_compl {K : Set ℂ}
    (hK_comp : IsCompact K) (hKc_conn : IsConnected Kᶜ)
    (hunc : Uncountable (ConnectedComponents ↥K)) :
    Uncountable (ConnectedComponents ↥(frontier K)) := by
  let C : ConnectedComponents ↥K → Set ℂ :=
    fun c ↦ Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})
  have hspec : ∀ c : ConnectedComponents ↥K,
      IsCompact (C c) ∧ IsConnected (C c) ∧ IsConnected (C c)ᶜ ∧ frontier (C c) ⊆ frontier K :=
    fun c ↦ isConnected_compl_and_frontier_subset_of_component hK_comp hKc_conn c
  choose z hz_fr using fun c ↦
    (isConnected_frontier_of_compact_connected_compl
      (hspec c).1 (hspec c).2.1 (hspec c).2.2.1).nonempty
  let ψ : ConnectedComponents ↥K → ConnectedComponents ↥(frontier K) := fun c ↦
    ConnectedComponents.mk ⟨z c, (hspec c).2.2.2 (hz_fr c)⟩
  refine Function.Injective.uncountable (f := ψ) fun c₁ c₂ heq ↦ ?_
  let F : Set ↥(frontier K) := ConnectedComponents.mk ⁻¹' {ψ c₁}
  have hF_conn : IsConnected F := by
    rw [show F = connectedComponent ⟨z c₁, (hspec c₁).2.2.2 (hz_fr c₁)⟩ by
      ext x; simp [F, ψ, ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]]
    exact isConnected_connectedComponent
  have hF_sub_K : Subtype.val '' F ⊆ K := by
    rintro _ ⟨x, _, rfl⟩; exact hK_comp.isClosed.frontier_subset x.property
  obtain ⟨x₁, hx₁, hxz₁⟩ : z c₁ ∈ C c₁ := (hspec c₁).1.isClosed.frontier_subset (hz_fr c₁)
  obtain ⟨y₂, hy₂, hyz₂⟩ : z c₂ ∈ C c₂ := (hspec c₂).1.isClosed.frontier_subset (hz_fr c₂)
  have hz₂_F : z c₂ ∈ Subtype.val '' F :=
    ⟨⟨z c₂, (hspec c₂).2.2.2 (hz_fr c₂)⟩, heq.symm, rfl⟩
  have hcc : connectedComponentIn K (z c₂) = connectedComponentIn K (z c₁) :=
    (connectedComponentIn_eq ((hF_conn.isPreconnected.image Subtype.val
      continuous_subtypeVal.continuousOn).subset_connectedComponentIn
      ⟨⟨z c₁, (hspec c₁).2.2.2 (hz_fr c₁)⟩, rfl, rfl⟩ hF_sub_K hz₂_F)).symm
  have hz₁K : z c₁ ∈ K := hxz₁ ▸ x₁.property
  have hz₂K : z c₂ ∈ K := hF_sub_K hz₂_F
  have hcoe : ConnectedComponents.mk (⟨z c₂, hz₂K⟩ : ↥K) =
      ConnectedComponents.mk (⟨z c₁, hz₁K⟩ : ↥K) := by
    rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz₂K hz₁K]
    exact hcc
  calc c₁ = ConnectedComponents.mk x₁ := hx₁.symm
    _ = ConnectedComponents.mk (⟨z c₁, hz₁K⟩ : ↥K) := congrArg _ (Subtype.ext hxz₁)
    _ = ConnectedComponents.mk (⟨z c₂, hz₂K⟩ : ↥K) := hcoe.symm
    _ = ConnectedComponents.mk y₂ := congrArg _ (Subtype.ext hyz₂.symm)
    _ = c₂ := hy₂

end PlanarUnicoherenceAndSuraBura

end Topology
