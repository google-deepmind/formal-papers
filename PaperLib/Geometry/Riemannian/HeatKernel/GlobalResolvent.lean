/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HeatKernel.DomainSemigroup

import PaperLib.Geometry.Riemannian.HeatKernel.DomainComparison
import PaperLib.Geometry.Riemannian.HeatKernel.LocalEllipticEstimate
import PaperLib.Geometry.Riemannian.HeatKernel.SmoothMonotoneLimit
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Global Resolvent Limit and Weak Omori–Yau Equivalence

For a smooth boundaryless Riemannian manifold `(M, g)` of positive dimension and an increasing
exhaustion `Ω : ℕ → Opens M` by precompact open subsets covering `M`, this module constructs the
canonical smooth representative `smoothDirichletResolventOne` of `(L_Ω + λ)⁻¹ 1`, passes to the
monotone exhaustion limit `exhaustionResolventOne = ⨆ k, w_{Ω_k}` via interior elliptic derivative
bounds, proves that the limit is globally `C^∞` and solves `-Δ w + λ w = 1`, and establishes the
equivalence between the weak Omori–Yau maximum principle and the full-resolvent identity
`λ w ≡ 1`.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.RiemannianGeometry.smoothDirichletResolventOne`: canonical smooth representative of
  `(L_Ω + λ)⁻¹ 1` on a precompact open subset `Ω`, extended by zero outside `Ω`, with its
  smoothness, a.e. identification, pointwise PDE, global bounds, domain monotonicity, and
  uniqueness API.
- `PaperLib.RiemannianGeometry.exhaustionResolventOne`: monotone exhaustion limit of
  `smoothDirichletResolventOne` along a precompact open exhaustion `Ω : ℕ → Opens M`, with
  pointwise convergence, global bounds, global `C^∞` regularity, and pointwise PDE
  `contMDiff_and_pde_exhaustionResolventOne`.
- `PaperLib.RiemannianGeometry.exhaustionResolventOne_eq_inv_of_weakOmoriYau` and
  `PaperLib.RiemannianGeometry.weakOmoriYau_of_exhaustionResolventOne_eq_inv`: equivalence between
  the weak Omori–Yau maximum principle and the identity `λ w ≡ 1` for the exhaustion resolvent
  limit.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace PaperLib.RiemannianGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-! ### Private local helpers -/

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Closed formula for iterates `(-Δ)^i u` of a smooth solution of `-Δ u + λ u = 1` on an open
set `U`. -/
private lemma iterated_neg_laplaceBeltrami_of_pde {U : Set M} (hU : IsOpen U) {lam : ℝ}
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) ∞ u U)
    (hpde : ∀ x ∈ U, -laplaceBeltrami I u x + lam * u x = 1) :
    ∀ i : ℕ, 1 ≤ i → ∀ x ∈ U,
      ((fun f ↦ -laplaceBeltrami I f)^[i] u) x = (-lam) ^ (i - 1) * (1 - lam * u x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  clear hi
  suffices h : ∀ k : ℕ, ∀ x ∈ U,
      ((fun f ↦ -laplaceBeltrami I f)^[k + 1] u) x = (-lam) ^ k * (1 - lam * u x) by
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using h k
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [zero_add, Function.iterate_one, Pi.neg_apply, pow_zero, one_mul]
    linarith [hpde x hx]
  | succ k ih =>
    intro x hx
    have hsm_k : ContMDiffOn I 𝓘(ℝ) ∞ ((fun f ↦ -laplaceBeltrami I f)^[k + 1] u) U :=
      contMDiffOn_iterated_neg_laplaceBeltrami hU hu (k + 1)
    have h2_k : ContMDiffAt I 𝓘(ℝ) 2 ((fun f ↦ -laplaceBeltrami I f)^[k + 1] u) x :=
      (hsm_k.contMDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
    have h2_u : ContMDiffAt I 𝓘(ℝ) 2 u x :=
      (hu.contMDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
    let c : ℝ := (-lam) ^ k
    have hev : (fun f ↦ -laplaceBeltrami I f)^[k + 1] u =ᶠ[𝓝 x]
        ((fun _ : M ↦ c) + (-(c * lam)) • u) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [ih y hy]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
      ring
    have h2_smul : ContMDiffAt I 𝓘(ℝ) 2 ((-(c * lam)) • u) x :=
      contMDiffAt_const.mul h2_u
    have hlap : laplaceBeltrami I ((fun f ↦ -laplaceBeltrami I f)^[k + 1] u) x =
        -(c * lam) * laplaceBeltrami I u x := by
      rw [laplaceBeltrami_congr_of_eventuallyEq I h2_k hev,
        laplaceBeltrami_add_of_contMDiffAt I contMDiffAt_const h2_smul,
        laplaceBeltrami_const, zero_add, laplaceBeltrami_smul_of_contMDiffAt I _ h2_u]
    rw [Function.iterate_succ_apply', Pi.neg_apply, hlap]
    have hpu : -laplaceBeltrami I u x = 1 - lam * u x := by linarith [hpde x hx]
    calc -(-(c * lam) * laplaceBeltrami I u x)
        = (c * (-lam)) * (-laplaceBeltrami I u x) := by ring
      _ = (-lam) ^ (k + 1) * (1 - lam * u x) := by
          rw [hpu]; simp only [c, pow_succ]

/-! ### Section 1: Smooth Domain Resolvent of `1` -/

/-- Canonical smooth representative of `(L_Ω + λ)⁻¹ 1` on a precompact open domain `Ω : Opens M`,
extended by zero outside `Ω`. -/
def smoothDirichletResolventOne (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M))) {lam : ℝ} (hlam : 0 < lam) : M → ℝ :=
  fun x ↦
    @ite ℝ (x ∈ (Ω : Set M)) (Classical.propDecidable _)
      (Classical.choose (exists_smooth_dirichletResolvent_one I hdim Ω hΩ hlam) x)
      0

/-- `smoothDirichletResolventOne` vanishes outside `Ω`. -/
theorem smoothDirichletResolventOne_eq_zero_of_notMem (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M))) {lam : ℝ} (hlam : 0 < lam)
    {x : M} (hx : x ∉ (Ω : Set M)) :
    smoothDirichletResolventOne I hdim Ω hΩ hlam x = 0 := by
  simp only [smoothDirichletResolventOne, hx, ↓reduceIte]

/-- `smoothDirichletResolventOne` is `C^∞` on `Ω`. -/
theorem contMDiffOn_smoothDirichletResolventOne (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M))) {lam : ℝ} (hlam : 0 < lam) :
    ContMDiffOn I 𝓘(ℝ) ∞ (smoothDirichletResolventOne I hdim Ω hΩ hlam) (Ω : Set M) := by
  have hspec := Classical.choose_spec (exists_smooth_dirichletResolvent_one I hdim Ω hΩ hlam)
  refine hspec.1.congr fun x hx ↦ ?_
  simp only [smoothDirichletResolventOne, hx, ↓reduceIte]

/-- `smoothDirichletResolventOne` agrees almost everywhere on `Ω` with the `L²(Ω)` Dirichlet
resolvent `(L_Ω + λ)⁻¹ 1`. -/
theorem smoothDirichletResolventOne_ae_eq (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M))) {lam : ℝ} (hlam : 0 < lam) :
    (dirichletResolventL2 I Ω hlam (oneLpOpens I Ω hΩ) : M → ℝ)
      =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      smoothDirichletResolventOne I hdim Ω hΩ hlam := by
  have hspec := Classical.choose_spec (exists_smooth_dirichletResolvent_one I hdim Ω hΩ hlam)
  filter_upwards [hspec.2.1, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hmem
  simp only [hx, smoothDirichletResolventOne, hmem, ↓reduceIte]

/-- Pointwise PDE `-Δ w + λ w = 1` for `smoothDirichletResolventOne` on `Ω`. -/
theorem smoothDirichletResolventOne_pde (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M))) {lam : ℝ} (hlam : 0 < lam) :
    ∀ x ∈ (Ω : Set M),
      -laplaceBeltrami I (smoothDirichletResolventOne I hdim Ω hΩ hlam) x +
        lam * smoothDirichletResolventOne I hdim Ω hΩ hlam x = 1 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hspec := Classical.choose_spec (exists_smooth_dirichletResolvent_one I hdim Ω hΩ hlam)
  intro x hx
  have hw2 : ContMDiffAt I 𝓘(ℝ) 2
      (smoothDirichletResolventOne I hdim Ω hΩ hlam) x :=
    ((contMDiffOn_smoothDirichletResolventOne I hdim Ω hΩ hlam).contMDiffAt
      (Ω.isOpen.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
  have hev : smoothDirichletResolventOne I hdim Ω hΩ hlam =ᶠ[𝓝 x]
      Classical.choose (exists_smooth_dirichletResolvent_one I hdim Ω hΩ hlam) := by
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
    simp only [smoothDirichletResolventOne, hy, ↓reduceIte]
  rw [laplaceBeltrami_congr_of_eventuallyEq I hw2 hev]
  simp only [smoothDirichletResolventOne, hx, ↓reduceIte]
  exact hspec.2.2.1 x hx

/-- Global pointwise bounds `0 ≤ w_Ω(x)` and `λ w_Ω(x) ≤ 1` for `smoothDirichletResolventOne`. -/
theorem smoothDirichletResolventOne_bounds (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M))) {lam : ℝ} (hlam : 0 < lam) :
    ∀ x : M,
      0 ≤ smoothDirichletResolventOne I hdim Ω hΩ hlam x ∧
        lam * smoothDirichletResolventOne I hdim Ω hΩ hlam x ≤ 1 := by
  have hspec := Classical.choose_spec (exists_smooth_dirichletResolvent_one I hdim Ω hΩ hlam)
  intro x
  by_cases hx : x ∈ (Ω : Set M)
  · simp only [smoothDirichletResolventOne, hx, ↓reduceIte]
    exact hspec.2.2.2 x hx
  · simp only [smoothDirichletResolventOne, hx, ↓reduceIte, mul_zero]
    exact ⟨le_rfl, zero_le_one⟩

/-- Global domain monotonicity of `smoothDirichletResolventOne` for `Ω₁ ≤ Ω₂`. -/
theorem smoothDirichletResolventOne_mono_opens (hdim : 1 ≤ Module.finrank ℝ E)
    {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (hΩ₁ : IsCompact (closure (Ω₁ : Set M))) (hΩ₂ : IsCompact (closure (Ω₂ : Set M)))
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ x : M,
      smoothDirichletResolventOne I hdim Ω₁ hΩ₁ hlam x ≤
        smoothDirichletResolventOne I hdim Ω₂ hΩ₂ hlam x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  intro x
  by_cases hx : x ∈ (Ω₁ : Set M)
  · exact smooth_dirichletResolvent_one_mono_opens I h hΩ₁ hΩ₂ hlam
      (contMDiffOn_smoothDirichletResolventOne I hdim Ω₁ hΩ₁ hlam).continuousOn
      (contMDiffOn_smoothDirichletResolventOne I hdim Ω₂ hΩ₂ hlam).continuousOn
      (smoothDirichletResolventOne_ae_eq I hdim Ω₁ hΩ₁ hlam)
      (smoothDirichletResolventOne_ae_eq I hdim Ω₂ hΩ₂ hlam) x hx
  · rw [smoothDirichletResolventOne_eq_zero_of_notMem I hdim Ω₁ hΩ₁ hlam hx]
    exact (smoothDirichletResolventOne_bounds I hdim Ω₂ hΩ₂ hlam x).1

/-- Uniqueness of the continuous representative of `(L_Ω + λ)⁻¹ 1` on `Ω`. -/
theorem smoothDirichletResolventOne_eq_of_ae_eq (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M))) {lam : ℝ} (hlam : 0 < lam)
    {w : M → ℝ} (hw_cont : ContinuousOn w (Ω : Set M))
    (hw_ae : (dirichletResolventL2 I Ω hlam (oneLpOpens I Ω hΩ) : M → ℝ)
      =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] w) :
    ∀ x ∈ (Ω : Set M), w x = smoothDirichletResolventOne I hdim Ω hΩ hlam x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hsm_cont : ContinuousOn (smoothDirichletResolventOne I hdim Ω hΩ hlam) (Ω : Set M) :=
    (contMDiffOn_smoothDirichletResolventOne I hdim Ω hΩ hlam).continuousOn
  have hae : w =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      smoothDirichletResolventOne I hdim Ω hΩ hlam :=
    hw_ae.symm.trans (smoothDirichletResolventOne_ae_eq I hdim Ω hΩ hlam)
  exact Measure.eqOn_of_ae_eq hae hw_cont hsm_cont
    (by rw [Ω.isOpen.interior_eq]; exact subset_closure)

/-! ### Section 2: Exhaustion Resolvent Limit -/

/-- Monotone exhaustion limit `w(x) = ⨆ k, w_{Ω_k}(x)` of the smooth Dirichlet resolvents
`(L_{Ω_k} + λ)⁻¹ 1` along a precompact open exhaustion `Ω : ℕ → Opens M`. -/
def exhaustionResolventOne (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    {lam : ℝ} (hlam : 0 < lam) (x : M) : ℝ :=
  ⨆ k : ℕ, smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam x

/-- Pointwise evaluation formula for `exhaustionResolventOne`. -/
theorem exhaustionResolventOne_apply (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    {lam : ℝ} (hlam : 0 < lam) (x : M) :
    exhaustionResolventOne I hdim Ω hΩ_comp hlam x =
      ⨆ k : ℕ, smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam x := by
  rw [exhaustionResolventOne]

/-- Pointwise convergence of the domain resolvents to `exhaustionResolventOne`. -/
theorem tendsto_smoothDirichletResolventOne (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) {lam : ℝ} (hlam : 0 < lam) :
    ∀ x : M, Tendsto (fun k ↦ smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam x)
      atTop (𝓝 (exhaustionResolventOne I hdim Ω hΩ_comp hlam x)) := by
  intro x
  rw [exhaustionResolventOne_apply]
  refine tendsto_atTop_ciSup ?_ ?_
  · intro i j hij
    exact smoothDirichletResolventOne_mono_opens I hdim (hΩ_mono hij)
      (hΩ_comp i) (hΩ_comp j) hlam x
  · refine ⟨1 / lam, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hbd := (smoothDirichletResolventOne_bounds I hdim (Ω k) (hΩ_comp k) hlam x).2
    exact (le_div_iff₀' hlam).mpr hbd

/-- Global pointwise bounds `0 ≤ w(x)` and `λ w(x) ≤ 1` for `exhaustionResolventOne`. -/
theorem exhaustionResolventOne_bounds (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) {lam : ℝ} (hlam : 0 < lam) :
    ∀ x : M,
      0 ≤ exhaustionResolventOne I hdim Ω hΩ_comp hlam x ∧
        lam * exhaustionResolventOne I hdim Ω hΩ_comp hlam x ≤ 1 := by
  intro x
  have htend := tendsto_smoothDirichletResolventOne I hdim Ω hΩ_comp hΩ_mono hlam x
  refine ⟨?_, ?_⟩
  · exact ge_of_tendsto' htend fun k ↦
      (smoothDirichletResolventOne_bounds I hdim (Ω k) (hΩ_comp k) hlam x).1
  · exact le_of_tendsto' (htend.const_mul lam) fun k ↦
      (smoothDirichletResolventOne_bounds I hdim (Ω k) (hΩ_comp k) hlam x).2

/-- Global `C^∞` regularity and pointwise elliptic PDE `-Δ w + λ w = 1` for the exhaustion
resolvent limit `exhaustionResolventOne`. -/
theorem contMDiff_and_pde_exhaustionResolventOne (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    {lam : ℝ} (hlam : 0 < lam) :
    ContMDiff I 𝓘(ℝ) ∞ (exhaustionResolventOne I hdim Ω hΩ_comp hlam) ∧
      ∀ x : M,
        -laplaceBeltrami I (exhaustionResolventOne I hdim Ω hΩ_comp hlam) x +
          lam * exhaustionResolventOne I hdim Ω hΩ_comp hlam x = 1 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨n, hdim'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  let f : ℕ → M → ℝ := fun k ↦ smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam
  let g : M → ℝ := exhaustionResolventOne I hdim Ω hΩ_comp hlam
  have htend : ∀ x : M, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)) :=
    tendsto_smoothDirichletResolventOne I hdim Ω hΩ_comp hΩ_mono hlam
  have hlocal : ∀ p : M, ∃ r > 0,
      Metric.closedBall (hkCoordToEuc I hdim' p p) r ⊆ hkCoordTarget I hdim' p ∧
      ∃ k₀ : ℕ,
        (∀ k ≥ k₀, ContMDiffOn I 𝓘(ℝ) ∞ (f k)
          (hkCoordFromEuc I hdim' p '' Metric.ball (hkCoordToEuc I hdim' p p) r)) ∧
        ∀ j : ℕ, ∃ B : ℝ, ∀ k ≥ k₀,
          ∀ ξ ∈ Metric.closedBall (hkCoordToEuc I hdim' p p) (r / 2),
            ‖iteratedFDeriv ℝ j (f k ∘ hkCoordFromEuc I hdim' p) ξ‖ ≤ B := by
    intro p
    let ξ₀ := hkCoordToEuc I hdim' p p
    have hξ₀_mem : ξ₀ ∈ hkCoordTarget I hdim' p :=
      hkCoordToEuc_mem_hkCoordTarget hdim' (mem_chart_source H p)
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_hkCoordTarget (I := I) hdim' p) ξ₀ hξ₀_mem
    let r : ℝ := r₀ / 2
    have hr_pos : 0 < r := half_pos hr₀_pos
    have hcl_sub : Metric.closedBall ξ₀ r ⊆ hkCoordTarget I hdim' p :=
      (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hr₀_sub
    have hK_comp : IsCompact (hkCoordFromEuc I hdim' p '' Metric.closedBall ξ₀ r) :=
      (isCompact_closedBall ξ₀ r).image_of_continuousOn
        ((contMDiffOn_hkCoordFromEuc (I := I) hdim' p).continuousOn.mono hcl_sub)
    obtain ⟨k₀, hk₀⟩ := hK_comp.elim_directed_cover (fun k ↦ (Ω k : Set M))
      (fun k ↦ (Ω k).isOpen) (by rw [hΩ_cover]; exact subset_univ _)
      (Monotone.directed_le fun i j hij ↦ hΩ_mono hij)
    have hcl_in_Ω : ∀ k ≥ k₀,
        hkCoordFromEuc I hdim' p '' Metric.closedBall ξ₀ r ⊆ (Ω k : Set M) :=
      fun k hk ↦ hk₀.trans (hΩ_mono hk)
    let S : Set M := hkCoordFromEuc I hdim' p '' Metric.ball ξ₀ r
    have hS_sub_cl : S ⊆ hkCoordFromEuc I hdim' p '' Metric.closedBall ξ₀ r :=
      image_mono Metric.ball_subset_closedBall
    have hS_fin : riemannianVolume I M S < ⊤ :=
      (measure_mono hS_sub_cl).trans_lt hK_comp.measure_lt_top
    have hS_open : IsOpen S :=
      isOpen_hkCoordFromEuc_image hdim' p isOpen_ball (Metric.ball_subset_closedBall.trans hcl_sub)
    refine ⟨r, hr_pos, hcl_sub, k₀, ?_, ?_⟩
    · intro k hk
      exact (contMDiffOn_smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam).mono
        (hS_sub_cl.trans (hcl_in_Ω k hk))
    · intro j
      obtain ⟨m, C, hC_nn, hC⟩ :=
        exists_chart_iteratedFDeriv_bound_of_iteratedLaplace (I := I) hdim' p
          (r₁ := r / 2) (r₂ := r) (half_pos hr_pos) (half_lt_self hr_pos) hcl_sub j
      let M_bd : ℕ → ℝ := fun i ↦ if i = 0 then 1 / lam else lam ^ (i - 1)
      let B : ℝ := C * ∑ i ∈ Finset.range (m + 1),
        Real.sqrt ((M_bd i) ^ 2 * (riemannianVolume I M S).toReal)
      refine ⟨B, fun k hk ξ hξ ↦ ?_⟩
      have hfk_sm : ContMDiffOn I 𝓘(ℝ) ∞ (f k) (Ω k : Set M) :=
        contMDiffOn_smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam
      have hfk_pde : ∀ x ∈ (Ω k : Set M), -laplaceBeltrami I (f k) x + lam * f k x = 1 :=
        smoothDirichletResolventOne_pde I hdim (Ω k) (hΩ_comp k) hlam
      have hfk_bd : ∀ x : M, 0 ≤ f k x ∧ lam * f k x ≤ 1 :=
        smoothDirichletResolventOne_bounds I hdim (Ω k) (hΩ_comp k) hlam
      have hest := hC (Ω k).isOpen (hcl_in_Ω k hk) hfk_sm ξ hξ
      refine hest.trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hC_nn
      refine Real.sqrt_le_sqrt ?_
      have hpw : ∀ x ∈ S, (((fun u ↦ -laplaceBeltrami I u)^[i] (f k)) x) ^ 2 ≤ (M_bd i) ^ 2 := by
        intro x hxS
        have hxΩ : x ∈ (Ω k : Set M) := (hS_sub_cl.trans (hcl_in_Ω k hk)) hxS
        by_cases hi : i = 0
        · subst hi
          simp only [Function.iterate_zero, id_eq, M_bd, ↓reduceIte]
          have h0 : 0 ≤ f k x := (hfk_bd x).1
          have h1 : f k x ≤ 1 / lam := (le_div_iff₀' hlam).mpr (hfk_bd x).2
          nlinarith
        · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
          have heq := iterated_neg_laplaceBeltrami_of_pde I (Ω k).isOpen hfk_sm hfk_pde i hi1 x hxΩ
          rw [heq]
          simp only [M_bd, hi, ↓reduceIte]
          have h01 : 0 ≤ 1 - lam * f k x ∧ 1 - lam * f k x ≤ 1 := by
            constructor <;> nlinarith [(hfk_bd x).1, (hfk_bd x).2]
          have hsq1 : (1 - lam * f k x) ^ 2 ≤ 1 := by nlinarith [h01.1, h01.2]
          have hpow : ((-lam) ^ (i - 1)) ^ 2 = (lam ^ (i - 1)) ^ 2 := by
            rw [← pow_mul, ← pow_mul, mul_comm (i - 1) 2, pow_mul, pow_mul, neg_sq]
          rw [mul_pow, hpow]
          nlinarith [sq_nonneg (lam ^ (i - 1))]
      have hcont_i : ContinuousOn (fun x ↦ (((fun u ↦ -laplaceBeltrami I u)^[i] (f k)) x) ^ 2) S :=
        (((contMDiffOn_iterated_neg_laplaceBeltrami (Ω k).isOpen hfk_sm i).mono
          (hS_sub_cl.trans (hcl_in_Ω k hk))).continuousOn).pow 2
      have h_int_const : IntegrableOn (fun _ : M ↦ (M_bd i) ^ 2) S (riemannianVolume I M) :=
        integrableOn_const hS_fin.ne
      have h_int_lhs : IntegrableOn
          (fun x ↦ (((fun u ↦ -laplaceBeltrami I u)^[i] (f k)) x) ^ 2) S (riemannianVolume I M)
            := by
        refine Integrable.mono' h_int_const
          (hcont_i.aestronglyMeasurable hS_open.measurableSet) ?_
        filter_upwards [ae_restrict_mem hS_open.measurableSet] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpw x hx
      calc ∫ x in S, (((fun u ↦ -laplaceBeltrami I u)^[i] (f k)) x) ^ 2 ∂riemannianVolume I M
          ≤ ∫ _ in S, (M_bd i) ^ 2 ∂riemannianVolume I M := by
            refine setIntegral_mono_on h_int_lhs h_int_const hS_open.measurableSet hpw
        _ = (M_bd i) ^ 2 * (riemannianVolume I M S).toReal := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  obtain ⟨hg_sm, hlap_tend⟩ :=
    contMDiff_and_tendsto_laplaceBeltrami_of_chart_bounds (I := I) hdim' htend hlocal
  refine ⟨hg_sm, fun x ↦ ?_⟩
  have hx_mem : x ∈ ⋃ k, (Ω k : Set M) := by rw [hΩ_cover]; trivial
  obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hx_mem
  have hev : ∀ᶠ k in atTop, -laplaceBeltrami I (f k) x + lam * f k x = 1 := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    exact smoothDirichletResolventOne_pde I hdim (Ω k) (hΩ_comp k) hlam x (hΩ_mono hk hk₀)
  have hlim : Tendsto (fun k ↦ -laplaceBeltrami I (f k) x + lam * f k x) atTop
      (𝓝 (-laplaceBeltrami I g x + lam * g x)) :=
    (hlap_tend x).neg.add ((htend x).const_mul lam)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-! ### Section 3: Equivalence with the Weak Omori–Yau Maximum Principle -/

/-- If `(M, g)` satisfies the weak Omori–Yau maximum principle for `C²` functions bounded above,
then the exhaustion resolvent limit satisfies `λ w ≡ 1` for every `λ > 0`. -/
theorem exhaustionResolventOne_eq_inv_of_weakOmoriYau (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    (hOY : ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u → BddAbove (Set.range u) →
      ∀ ε > 0, ∃ x : M, sSup (Set.range u) - ε < u x ∧ laplaceBeltrami I u x < ε)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ x : M, lam * exhaustionResolventOne I hdim Ω hΩ_comp hlam x = 1 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨hw_sm, hw_pde⟩ :=
    contMDiff_and_pde_exhaustionResolventOne I hdim Ω hΩ_comp hΩ_mono hΩ_cover hlam
  have hw_bd := exhaustionResolventOne_bounds I hdim Ω hΩ_comp hΩ_mono hlam
  let w : M → ℝ := exhaustionResolventOne I hdim Ω hΩ_comp hlam
  let v : M → ℝ := fun y ↦ 1 - lam * w y
  have hv_c2 : ContMDiff I 𝓘(ℝ) 2 v :=
    contMDiff_const.sub (contMDiff_const.mul (hw_sm.of_le (WithTop.coe_le_coe.2 le_top)))
  have hv_nonneg : ∀ y : M, 0 ≤ v y := fun y ↦ sub_nonneg.mpr (hw_bd y).2
  have hv_le_one : ∀ y : M, v y ≤ 1 := fun y ↦ by
    dsimp only [v]; nlinarith [(hw_bd y).1]
  have hv_bdd : BddAbove (Set.range v) := ⟨1, by rintro _ ⟨y, rfl⟩; exact hv_le_one y⟩
  have hv_lap : ∀ y : M, laplaceBeltrami I v y = lam * v y := fun y ↦ by
    have hv_eq : v = (fun _ : M ↦ (1 : ℝ)) - lam • w := by
      ext z; simp [v]
    have hlam_w : ContMDiff I 𝓘(ℝ) 2 (lam • w) :=
      contMDiff_const.mul (hw_sm.of_le (WithTop.coe_le_coe.2 le_top))
    rw [hv_eq, laplaceBeltrami_sub I contMDiff_const hlam_w,
      laplaceBeltrami_const, zero_sub,
      laplaceBeltrami_smul I lam (hw_sm.of_le (WithTop.coe_le_coe.2 le_top))]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hpy := hw_pde y
    dsimp only [w] at *
    nlinarith
  intro x
  set S : ℝ := sSup (Set.range v)
  have hS_le : S ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let ε : ℝ := min (S / 2) (lam * S / 2)
    have hε : 0 < ε := lt_min (half_pos hpos) (half_pos (mul_pos hlam hpos))
    obtain ⟨y, hy_val, hy_lap⟩ := hOY v hv_c2 hv_bdd ε hε
    have hvy_gt : S / 2 < v y := by
      have hε_le : ε ≤ S / 2 := min_le_left _ _
      linarith
    have hlap_gt : ε < laplaceBeltrami I v y := by
      rw [hv_lap y]
      have hε_le : ε ≤ lam * S / 2 := min_le_right _ _
      nlinarith
    linarith
  have hvx_le : v x ≤ 0 := (le_csSup hv_bdd ⟨x, rfl⟩).trans hS_le
  have hvx_eq : v x = 0 := le_antisymm hvx_le (hv_nonneg x)
  dsimp only [v, w] at hvx_eq
  linarith

/-- Conversely, if for some `λ > 0` the exhaustion resolvent limit satisfies `λ w ≡ 1`, then
`(M, g)` satisfies the weak Omori–Yau maximum principle for `C²` functions bounded above. -/
theorem weakOmoriYau_of_exhaustionResolventOne_eq_inv [Nonempty M]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    {lam : ℝ} (hlam : 0 < lam)
    (hfull : ∀ x : M, lam * exhaustionResolventOne I hdim Ω hΩ_comp hlam x = 1) :
    ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u → BddAbove (Set.range u) →
      ∀ ε > 0, ∃ x : M, sSup (Set.range u) - ε < u x ∧ laplaceBeltrami I u x < ε := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro u hu hbdd ε hε
  by_contra hno
  push Not at hno
  set S : ℝ := sSup (Set.range u)
  let A : ℝ := min (ε / 2) (ε / lam)
  have hA_pos : 0 < A := lt_min (half_pos hε) (div_pos hε hlam)
  have hA_lt_ε : A < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hlamA_le : lam * A ≤ ε := by
    have hle : A ≤ ε / lam := min_le_right _ _
    exact (le_div_iff₀' hlam).mp hle
  let γ : ℝ := S - A
  have hγ_lt : γ < S := by dsimp [γ]; linarith
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀_gt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty u) hγ_lt
  let v : M → ℝ := fun x ↦ u x - γ
  have hv_c2 : ContMDiff I 𝓘(ℝ) 2 v := hu.sub contMDiff_const
  have hv_le : ∀ x : M, v x ≤ A := fun x ↦ by
    have hx_le : u x ≤ S := le_csSup hbdd ⟨x, rfl⟩
    dsimp [v, γ]
    linarith
  have hv_lap : ∀ x : M, laplaceBeltrami I v x = laplaceBeltrami I u x := fun x ↦ by
    change laplaceBeltrami I (u - fun _ : M ↦ γ) x = laplaceBeltrami I u x
    rw [laplaceBeltrami_sub I hu contMDiff_const, laplaceBeltrami_const, sub_zero]
  have hv_sub : ∀ x : M, 0 < v x → lam * v x ≤ laplaceBeltrami I v x := by
    intro x hxpos
    have hux_gt : S - ε < u x := by dsimp [v, γ] at hxpos; linarith
    have hlap_ge : ε ≤ laplaceBeltrami I u x := hno x hux_gt
    rw [hv_lap x]
    have h1 : lam * v x ≤ lam * A := mul_le_mul_of_nonneg_left (hv_le x) hlam.le
    linarith
  have hx₀_cover : x₀ ∈ ⋃ k, (Ω k : Set M) := by rw [hΩ_cover]; trivial
  obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hx₀_cover
  have hle_k : ∀ k ≥ k₀, v x₀ ≤
      A * (1 - lam * smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam x₀) := by
    intro k hk
    have hae_comp := ae_le_mul_one_sub_dirichletResolventL2_one I (Ω k) (hΩ_comp k)
      hA_pos hlam hv_c2 hv_le hv_sub
    have hae_sm := smoothDirichletResolventOne_ae_eq I hdim (Ω k) (hΩ_comp k) hlam
    have hae : v ≤ᵐ[(riemannianVolume I M).restrict (Ω k : Set M)]
        fun x ↦ A * (1 - lam * smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam x) := by
      filter_upwards [hae_comp, hae_sm] with x hx1 hx2
      simpa only [hx2] using hx1
    have hcont_rhs : ContinuousOn
        (fun x ↦ A * (1 - lam * smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam x))
        (Ω k : Set M) :=
      continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul
        (contMDiffOn_smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam).continuousOn))
    exact hv_c2.continuous.continuousOn.le_of_ae_le (Ω k).isOpen hcont_rhs hae x₀ (hΩ_mono hk hk₀)
  have hlim_rhs : Tendsto
      (fun k ↦ A * (1 - lam * smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam x₀))
      atTop (𝓝 (0 : ℝ)) := by
    have ht := tendsto_smoothDirichletResolventOne I hdim Ω hΩ_comp hΩ_mono hlam x₀
    have h1 : Tendsto
        (fun k ↦ A * (1 - lam * smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam x₀))
        atTop (𝓝 (A * (1 - lam * exhaustionResolventOne I hdim Ω hΩ_comp hlam x₀))) :=
      (tendsto_const_nhds.sub (ht.const_mul lam)).const_mul A
    simpa only [hfull x₀, sub_self, mul_zero] using h1
  have hv_x₀_le : v x₀ ≤ 0 :=
    ge_of_tendsto hlim_rhs (eventually_ge_atTop k₀ |>.mono fun k hk ↦ hle_k k hk)
  dsimp [v] at hv_x₀_le
  linarith

end PaperLib.RiemannianGeometry
