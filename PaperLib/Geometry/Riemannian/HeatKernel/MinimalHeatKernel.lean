/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HeatKernel.DomainKernelProperties

import PaperLib.Geometry.Riemannian.HeatKernel.ParabolicPositivity
import PaperLib.Geometry.Riemannian.HeatKernel.SmoothMonotoneLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Minimal Heat Kernel on Riemannian Manifolds

Constructs the global minimal heat kernel `exhaustionHeatKernel` as the monotone exhaustion limit
`p(x, y, t) = ⨆ k, p_{Ω_k}(x, y, t)` of the Dirichlet heat kernels `domainHeatKernel` along a
precompact open exhaustion `Ω : ℕ → Opens M` of a smooth boundaryless Riemannian manifold `(M, g)`
of positive dimension `1 ≤ finrank ℝ E`.

## Main definitions

- `PaperLib.RiemannianGeometry.exhaustionHeatKernel`: the exhaustion limit heat kernel
  `⨆ k, domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t`.

## Main results

- `PaperLib.RiemannianGeometry.tendsto_domainHeatKernel_exhaustion`: pointwise monotone convergence
  `p_{Ω_k}(x, y, t) → p(x, y, t)` for all `t > 0`.
- `PaperLib.RiemannianGeometry.exhaustionHeatKernel_nonneg`,
  `PaperLib.RiemannianGeometry.exhaustionHeatKernel_symm`: nonnegativity and spatial symmetry.
- `PaperLib.RiemannianGeometry.contMDiffOn_and_heat_eq_exhaustionHeatKernel`: joint `C^∞`
  smoothness on `(M × M) × (0, ∞)` and the pointwise heat equation `∂_t p = Δ_x p`.
- `PaperLib.RiemannianGeometry.exhaustionHeatKernel_pos`: strict positivity `0 < p(x, y, t)` on
  connected manifolds.
- `PaperLib.RiemannianGeometry.lintegral_exhaustionHeatKernel_le_one`,
  `PaperLib.RiemannianGeometry.integrable_exhaustionHeatKernel`,
  `PaperLib.RiemannianGeometry.integral_exhaustionHeatKernel_le_one`,
  `PaperLib.RiemannianGeometry.integral_exhaustionHeatKernel_antitone`: sub-Markovianity,
  integrability, and time antitonicity of the total spatial mass.
- `PaperLib.RiemannianGeometry.tendsto_integral_exhaustionHeatKernel_mul`: Dirac initial condition
  on smooth compactly supported test functions.
- `PaperLib.RiemannianGeometry.exhaustionHeatKernel_le_of_fundamental_solution`: global minimality
  among all smooth positive symmetric fundamental solutions of the heat equation.
- `PaperLib.RiemannianGeometry.integral_exp_mul_integral_exhaustionHeatKernel`: Laplace transform
  identity against `exhaustionResolventOne`.
- `PaperLib.RiemannianGeometry.lintegral_exhaustionHeatKernel_eq_one_iff_resolvent_eq_inv`:
  stochastic completeness (unit total heat-kernel mass) is equivalent to
  `exhaustionResolventOne (λ = 1) ≡ 1`.
- `PaperLib.RiemannianGeometry.exists_minimal_heat_kernel_and_mass_iff_weakOmoriYau`: existence of
  the minimal heat kernel and equivalence between unit total mass and the weak Omori–Yau maximum
  principle.

All results are proved under standard Lean axioms.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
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

/-! ### Section 1: Private Exhaustion and Chart Helpers -/

section PrivateHelpers

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Every compact subset of `M` is contained in a single stage `Ω k₀` of a monotone open cover. -/
private lemma exists_subset_stage_of_isCompact {Ω : ℕ → Opens M}
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    {K : Set M} (hK : IsCompact K) :
    ∃ k₀ : ℕ, K ⊆ (Ω k₀ : Set M) := by
  have hsub : K ⊆ ⋃ k : ℕ, (Ω k : Set M) := by rw [hΩ_cover]; exact subset_univ K
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun k ↦ (Ω k : Set M)) (fun k ↦ (Ω k).isOpen) hsub
  refine ⟨t.sup id, fun x hx ↦ ?_⟩
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (ht hx)
  exact hΩ_mono (Finset.le_sup (f := id) hk) hxk

omit [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Given any two points `x₀, y₀ ∈ M`, there is a common radius `r > 0` whose closed chart balls
around `x₀` and `y₀` both lie inside their respective chart targets. -/
private lemma exists_chart_closedBall_pair {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (x₀ y₀ : M) :
    ∃ r > 0,
      Metric.closedBall (hkCoordToEuc I hdim x₀ x₀) r ⊆ hkCoordTarget I hdim x₀ ∧
      Metric.closedBall (hkCoordToEuc I hdim y₀ y₀) r ⊆ hkCoordTarget I hdim y₀ := by
  have hx₀ : hkCoordToEuc I hdim x₀ x₀ ∈ hkCoordTarget I hdim x₀ :=
    hkCoordToEuc_mem_hkCoordTarget hdim (mem_chart_source H x₀)
  have hy₀ : hkCoordToEuc I hdim y₀ y₀ ∈ hkCoordTarget I hdim y₀ :=
    hkCoordToEuc_mem_hkCoordTarget hdim (mem_chart_source H y₀)
  obtain ⟨r₁, hr₁, hsub₁⟩ :=
    Metric.isOpen_iff.mp (isOpen_hkCoordTarget (I := I) hdim x₀) _ hx₀
  obtain ⟨r₂, hr₂, hsub₂⟩ :=
    Metric.isOpen_iff.mp (isOpen_hkCoordTarget (I := I) hdim y₀) _ hy₀
  let r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
  refine ⟨r, hr, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (by
      have : min r₁ r₂ ≤ r₁ := min_le_left _ _
      dsimp only [r]; linarith)).trans hsub₁
  · exact (Metric.closedBall_subset_ball (by
      have : min r₁ r₂ ≤ r₂ := min_le_right _ _
      dsimp only [r]; linarith)).trans hsub₂

/-- Uniform pointwise upper bound on `k ↦ domainHeatKernel ... (Ω k) ... x y t` for `t > 0`. -/
private lemma bddAbove_domainHeatKernel_exhaustion (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    (x y : M) {t : ℝ} (ht : 0 < t) :
    BddAbove (Set.range fun k ↦
      domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t) := by
  obtain ⟨n, hdim'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  obtain ⟨r, hr, hbx, hby⟩ := exists_chart_closedBall_pair I hdim' x y
  let ξ₀ := hkCoordToEuc I hdim' x x
  let η₀ := hkCoordToEuc I hdim' y y
  have hKx : IsCompact (hkCoordFromEuc I hdim' x '' Metric.closedBall ξ₀ r) :=
    (isCompact_closedBall ξ₀ r).image_of_continuousOn
      ((contMDiffOn_hkCoordFromEuc (I := I) hdim' x).continuousOn.mono hbx)
  have hKy : IsCompact (hkCoordFromEuc I hdim' y '' Metric.closedBall η₀ r) :=
    (isCompact_closedBall η₀ r).image_of_continuousOn
      ((contMDiffOn_hkCoordFromEuc (I := I) hdim' y).continuousOn.mono hby)
  obtain ⟨k₀, hk₀⟩ := exists_subset_stage_of_isCompact hΩ_mono hΩ_cover (hKx.union hKy)
  obtain ⟨B, hB⟩ := exists_chart_iteratedFDeriv_bound_domainHeatKernel I hdim' x y hr
    (half_pos ht) (half_lt_self ht) hbx hby 0
  have hbound_ge : ∀ k ≥ k₀,
      domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t ≤ B := fun k hk ↦ by
    have hsub : hkCoordFromEuc I hdim' x '' Metric.closedBall ξ₀ r ∪
        hkCoordFromEuc I hdim' y '' Metric.closedBall η₀ r ⊆ (Ω k : Set M) :=
      hk₀.trans (hΩ_mono hk)
    have hnorm := hB (Ω k) (hΩ_ne k) (hΩ_comp k) (subset_union_left.trans hsub)
      (subset_union_right.trans hsub) ((ξ₀, η₀), t)
      (Metric.mem_closedBall_self (le_min (half_pos hr).le (half_pos (half_pos ht)).le))
    rw [norm_iteratedFDeriv_zero,
      hkCoordFromEuc_hkCoordToEuc hdim' (mem_chart_source H x),
      hkCoordFromEuc_hkCoordToEuc hdim' (mem_chart_source H y),
      Real.norm_eq_abs] at hnorm
    exact (le_abs_self _).trans hnorm
  refine ⟨B, ?_⟩
  rintro _ ⟨k, rfl⟩
  rcases le_total k₀ k with hk | hk
  · exact hbound_ge k hk
  · exact (domainHeatKernel_mono_opens I hdim (hΩ_mono hk) (hΩ_ne k) (hΩ_ne k₀)
      (hΩ_comp k) (hΩ_comp k₀) x y t).trans (hbound_ge k₀ le_rfl)

/-- An antitone function on `(0, ∞)` bounded above by `1` is `AEStronglyMeasurable` on `(0, ∞)`. -/
private lemma aestronglyMeasurable_of_antitoneOn_Ioi {g : ℝ → ℝ}
    (hanti : ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → g t ≤ g s)
    (hle : ∀ t : ℝ, 0 < t → g t ≤ 1) :
    AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) := by
  let g' : ℝ → ℝ := fun t ↦ if 0 < t then g t else 1
  have hg'_anti : Antitone g' := by
    intro s t hst
    dsimp only [g']
    split_ifs with ht hs hs
    · exact hanti hs hst
    · exact hle t ht
    · exfalso; exact ht (hs.trans_le hst)
    · exact le_rfl
  refine hg'_anti.measurable.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  simp only [g', ht, ↓reduceIte]

end PrivateHelpers

/-! ### Section 2: Exhaustion Heat Kernel Definition, Convergence, and Basic Properties -/

/-- The exhaustion limit heat kernel `p(x, y, t) = ⨆ k, p_{Ω_k}(x, y, t)` along a precompact
open exhaustion `Ω : ℕ → Opens M` of `(M, g)`. -/
def exhaustionHeatKernel (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M))) (x y : M) (t : ℝ) : ℝ :=
  ⨆ k : ℕ, domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t

/-- Pointwise evaluation formula for `exhaustionHeatKernel`. -/
theorem exhaustionHeatKernel_apply (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M))) (x y : M) (t : ℝ) :
    exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t =
      ⨆ k : ℕ, domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t := by
  rw [exhaustionHeatKernel]

/-- Pointwise monotone convergence of the Dirichlet heat kernels `p_{Ω_k}(x, y, t)` to
`exhaustionHeatKernel` for every `t > 0`. -/
theorem tendsto_domainHeatKernel_exhaustion (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    (x y : M) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k ↦ domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t) atTop
      (𝓝 (exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t)) := by
  rw [exhaustionHeatKernel_apply]
  refine tendsto_atTop_ciSup (fun i j hij ↦ ?_)
    (bddAbove_domainHeatKernel_exhaustion I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y ht)
  exact domainHeatKernel_mono_opens I hdim (hΩ_mono hij) (hΩ_ne i) (hΩ_ne j)
    (hΩ_comp i) (hΩ_comp j) x y t

/-- Each stage Dirichlet heat kernel lies below `exhaustionHeatKernel`. -/
private lemma domainHeatKernel_le_exhaustionHeatKernel (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    (k : ℕ) (x y : M) {t : ℝ} (ht : 0 < t) :
    domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t ≤
      exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t := by
  rw [exhaustionHeatKernel_apply]
  exact le_ciSup
    (bddAbove_domainHeatKernel_exhaustion I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y ht) k

/-- Pointwise nonnegativity of `exhaustionHeatKernel`. -/
theorem exhaustionHeatKernel_nonneg (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    (x y : M) (t : ℝ) :
    0 ≤ exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t := by
  by_cases ht : 0 < t
  · exact (domainHeatKernel_nonneg I hdim (Ω 0) (hΩ_ne 0) (hΩ_comp 0) x y t).trans
      (domainHeatKernel_le_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover 0 x y ht)
  · have hzero : ∀ k, domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t = 0 := fun k ↦
      domainHeatKernel_eq_zero_of_not_mem I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) fun h ↦ ht h.2.2
    simp only [exhaustionHeatKernel_apply, hzero, ciSup_const, le_refl]

/-- Spatial symmetry `p(x, y, t) = p(y, x, t)` of `exhaustionHeatKernel`. -/
theorem exhaustionHeatKernel_symm (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M))) (x y : M) (t : ℝ) :
    exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t =
      exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp y x t := by
  simp only [exhaustionHeatKernel_apply, domainHeatKernel_symm]

/-! ### Section 3: Smoothness, Heat Equation, and Strict Positivity -/

/-- Joint space-time `C^∞` smoothness on `(M × M) × (0, ∞)` and pointwise heat equation
`∂_t p(x, y, t) = Δ_x p(x, y, t)` for `exhaustionHeatKernel`. -/
theorem contMDiffOn_and_heat_eq_exhaustionHeatKernel (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ) :
    ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun q : (M × M) × ℝ ↦ exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp q.1.1 q.1.2 q.2)
        ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioi (0 : ℝ)) ∧
      ∀ x y t, 0 < t →
        deriv (fun s ↦ exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y s) t =
          laplaceBeltrami I (fun z ↦ exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp z y t) x := by
  obtain ⟨n, hdim'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  let p_seq : ℕ → M → M → ℝ → ℝ := fun k ↦
    domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k)
  let p_lim : M → M → ℝ → ℝ := exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp
  have htend : ∀ x y t, 0 < t → Tendsto (fun k ↦ p_seq k x y t) atTop (𝓝 (p_lim x y t)) :=
    fun x y t ht ↦
      tendsto_domainHeatKernel_exhaustion I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y ht
  have hlocal : ∀ x₀ y₀ : M, ∀ t₀ : ℝ, 0 < t₀ →
      ∃ r > 0, ∃ δ > 0, δ < t₀ ∧
        Metric.closedBall (hkCoordToEuc I hdim' x₀ x₀) r ⊆ hkCoordTarget I hdim' x₀ ∧
        Metric.closedBall (hkCoordToEuc I hdim' y₀ y₀) r ⊆ hkCoordTarget I hdim' y₀ ∧
        ∃ k₀ : ℕ,
          (∀ k ≥ k₀, ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
            (fun q : (M × M) × ℝ ↦ p_seq k q.1.1 q.1.2 q.2)
            (((hkCoordFromEuc I hdim' x₀ '' Metric.ball (hkCoordToEuc I hdim' x₀ x₀) r) ×ˢ
              (hkCoordFromEuc I hdim' y₀ '' Metric.ball (hkCoordToEuc I hdim' y₀ y₀) r)) ×ˢ
              Set.Ioo (t₀ - δ) (t₀ + δ))) ∧
          ∀ j : ℕ, ∃ B : ℝ, ∀ k ≥ k₀,
            ∀ z ∈ Metric.closedBall
              ((hkCoordToEuc I hdim' x₀ x₀, hkCoordToEuc I hdim' y₀ y₀), t₀)
              (min (r / 2) (δ / 2)),
              ‖iteratedFDeriv ℝ j
                (fun q : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦
                  p_seq k (hkCoordFromEuc I hdim' x₀ q.1.1) (hkCoordFromEuc I hdim' y₀ q.1.2) q.2)
                z‖ ≤ B := by
    intro x₀ y₀ t₀ ht₀
    obtain ⟨r, hr, hbx, hby⟩ := exists_chart_closedBall_pair I hdim' x₀ y₀
    let ξ₀ := hkCoordToEuc I hdim' x₀ x₀
    let η₀ := hkCoordToEuc I hdim' y₀ y₀
    have hKx : IsCompact (hkCoordFromEuc I hdim' x₀ '' Metric.closedBall ξ₀ r) :=
      (isCompact_closedBall ξ₀ r).image_of_continuousOn
        ((contMDiffOn_hkCoordFromEuc (I := I) hdim' x₀).continuousOn.mono hbx)
    have hKy : IsCompact (hkCoordFromEuc I hdim' y₀ '' Metric.closedBall η₀ r) :=
      (isCompact_closedBall η₀ r).image_of_continuousOn
        ((contMDiffOn_hkCoordFromEuc (I := I) hdim' y₀).continuousOn.mono hby)
    obtain ⟨k₀, hk₀⟩ := exists_subset_stage_of_isCompact hΩ_mono hΩ_cover (hKx.union hKy)
    refine ⟨r, hr, t₀ / 2, half_pos ht₀, half_lt_self ht₀, hbx, hby, k₀, ?_, ?_⟩
    · intro k hk
      have hsub : hkCoordFromEuc I hdim' x₀ '' Metric.closedBall ξ₀ r ∪
          hkCoordFromEuc I hdim' y₀ '' Metric.closedBall η₀ r ⊆ (Ω k : Set M) :=
        hk₀.trans (hΩ_mono hk)
      have hdom :
          ((hkCoordFromEuc I hdim' x₀ '' Metric.ball ξ₀ r) ×ˢ
            (hkCoordFromEuc I hdim' y₀ '' Metric.ball η₀ r)) ×ˢ Set.Ioo (t₀ - t₀ / 2) (t₀ + t₀ / 2)
          ⊆ (((Ω k : Set M) ×ˢ (Ω k : Set M)) ×ˢ Set.Ioi (0 : ℝ)) := by
        rintro ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩, ht⟩
        refine ⟨⟨(subset_union_left.trans hsub) (image_mono Metric.ball_subset_closedBall hx),
          (subset_union_right.trans hsub) (image_mono Metric.ball_subset_closedBall hy)⟩, ?_⟩
        exact Set.mem_Ioi.mpr (by linarith [ht.1])
      exact (contMDiffOn_domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k)).mono hdom
    · intro j
      obtain ⟨B, hB⟩ := exists_chart_iteratedFDeriv_bound_domainHeatKernel I hdim' x₀ y₀ hr
        (half_pos ht₀) (half_lt_self ht₀) hbx hby j
      refine ⟨B, fun k hk z hz ↦ ?_⟩
      have hsub : hkCoordFromEuc I hdim' x₀ '' Metric.closedBall ξ₀ r ∪
          hkCoordFromEuc I hdim' y₀ '' Metric.closedBall η₀ r ⊆ (Ω k : Set M) :=
        hk₀.trans (hΩ_mono hk)
      exact hB (Ω k) (hΩ_ne k) (hΩ_comp k)
        (subset_union_left.trans hsub) (subset_union_right.trans hsub) z hz
  obtain ⟨hp_sm, hdt_tend, hlap_tend⟩ :=
    contMDiffOn_and_tendsto_heat_eq_of_chart_bounds (I := I) hdim' htend hlocal
  refine ⟨hp_sm, fun x y t ht ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := exists_subset_stage_of_isCompact hΩ_mono hΩ_cover
    ((isCompact_singleton (x := x)).union (isCompact_singleton (x := y)))
  have hev : ∀ᶠ k in atTop,
      deriv (fun s ↦ p_seq k x y s) t = laplaceBeltrami I (fun z ↦ p_seq k z y t) x := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hsub := hk₀.trans (hΩ_mono hk)
    exact deriv_domainHeatKernel_eq_laplaceBeltrami I hdim (Ω k) (hΩ_ne k) (hΩ_comp k)
      (hsub (Or.inl rfl)) (hsub (Or.inr rfl)) ht
  exact tendsto_nhds_unique (hdt_tend x y t ht)
    ((hlap_tend x y t ht).congr' (hev.mono fun _ h ↦ h.symm))

/-- Strict positivity of `exhaustionHeatKernel` on a connected smooth boundaryless Riemannian
manifold. -/
theorem exhaustionHeatKernel_pos [ConnectedSpace M] (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ) :
    ∀ x y t, 0 < t → 0 < exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t := by
  obtain ⟨hp_sm, hp_heat⟩ :=
    contMDiffOn_and_heat_eq_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover
  intro x y t ht
  let u : M → ℝ → ℝ := fun z s ↦ exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp z y s
  have hu_sm : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ u q.1 q.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    hp_sm.comp ((contMDiffOn_fst.prodMk contMDiffOn_const).prodMk contMDiffOn_snd)
      fun q hq ↦ ⟨⟨mem_univ q.1, mem_univ y⟩, hq.2⟩
  have hu_nn : ∀ z s, 0 < s → 0 ≤ u z s := fun z s _ ↦
    exhaustionHeatKernel_nonneg I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover z y s
  have hu_heat : ∀ z s, 0 < s →
      deriv (fun r ↦ u z r) s = laplaceBeltrami I (fun w ↦ u w s) z :=
    fun z s hs ↦ hp_heat z y s hs
  have hpos : ∀ s : ℝ, 0 < s → ∃ x₀ : M, 0 < u x₀ s := fun s hs ↦ by
    have hy_mem : y ∈ ⋃ k, (Ω k : Set M) := by rw [hΩ_cover]; trivial
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy_mem
    refine ⟨y, lt_of_lt_of_le
      (domainHeatKernel_diag_pos I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) hk hs)
      (domainHeatKernel_le_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover k y y hs)⟩
  exact pos_of_heat_eq_of_forall_pos_exists hdim hu_sm hu_nn hu_heat hpos x t ht

/-! ### Section 4: Sub-Markovianity, Integrability, and Mass Antitonicity -/

/-- Monotone convergence identity for the Lebesgue integral of `exhaustionHeatKernel`. -/
private lemma lintegral_exhaustionHeatKernel_eq_iSup (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    (x : M) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y, ENNReal.ofReal (exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t)
        ∂riemannianVolume I M =
      ⨆ k : ℕ, ENNReal.ofReal
        (∫ y, domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t ∂riemannianVolume I M) := by
  have hofReal_eq : ∀ y : M,
      ENNReal.ofReal (exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t) =
        ⨆ k : ℕ, ENNReal.ofReal (domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t) := by
    intro y
    refine le_antisymm ?_ (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal
      (domainHeatKernel_le_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover k x y ht))
    have htend := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp
      (tendsto_domainHeatKernel_exhaustion I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y ht)
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦
      le_iSup (fun j ↦ ENNReal.ofReal
        (domainHeatKernel I hdim (Ω j) (hΩ_ne j) (hΩ_comp j) x y t)) k)
  simp_rw [hofReal_eq]
  rw [lintegral_iSup']
  · congr 1; ext k
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrable_domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x t)
      (Filter.Eventually.of_forall fun y ↦
        domainHeatKernel_nonneg I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t)).symm
  · intro k
    exact (integrable_domainHeatKernel I hdim (Ω k) (hΩ_ne k)
      (hΩ_comp k) x t).aemeasurable.ennreal_ofReal
  · refine Filter.Eventually.of_forall fun y i j hij ↦ ENNReal.ofReal_le_ofReal ?_
    exact domainHeatKernel_mono_opens I hdim (hΩ_mono hij) (hΩ_ne i) (hΩ_ne j)
      (hΩ_comp i) (hΩ_comp j) x y t

/-- Sub-Markovian Lebesgue mass bound `∫⁻ y, ofReal (p(x, y, t)) dV(y) ≤ 1`. -/
theorem lintegral_exhaustionHeatKernel_le_one (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    (x : M) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y, ENNReal.ofReal (exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t)
        ∂riemannianVolume I M ≤ 1 := by
  rw [lintegral_exhaustionHeatKernel_eq_iSup I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x ht]
  refine iSup_le fun k ↦ ?_
  calc ENNReal.ofReal
        (∫ y, domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t ∂riemannianVolume I M)
      ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal
        (integral_domainHeatKernel_le_one I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x t)
    _ = 1 := ENNReal.ofReal_one

/-- Global integrability of `y ↦ exhaustionHeatKernel ... x y t` for every `x ∈ M` and `t > 0`. -/
theorem integrable_exhaustionHeatKernel (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    (x : M) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t)
      (riemannianVolume I M) := by
  have hp_sm := (contMDiffOn_and_heat_eq_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp
    hΩ_mono hΩ_cover).1
  have hcont : Continuous (fun y ↦ exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t) :=
    (hp_sm.comp_contMDiff ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)
      fun y ↦ ⟨⟨mem_univ x, mem_univ y⟩, Set.mem_Ioi.mpr ht⟩).continuous
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y ↦
    exhaustionHeatKernel_nonneg I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y t)]
  exact (lintegral_exhaustionHeatKernel_le_one I hdim Ω hΩ_ne hΩ_comp
    hΩ_mono hΩ_cover x ht).trans_lt ENNReal.one_lt_top

/-- Sub-Markovian Bochner mass bound `∫ y, p(x, y, t) dV(y) ≤ 1`. -/
theorem integral_exhaustionHeatKernel_le_one (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    (x : M) {t : ℝ} (ht : 0 < t) :
    ∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t ∂riemannianVolume I M ≤ 1 := by
  have hle := lintegral_exhaustionHeatKernel_le_one I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x ht
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x ht)
    (Filter.Eventually.of_forall fun y ↦
      exhaustionHeatKernel_nonneg I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y t),
    ← ENNReal.ofReal_one] at hle
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle

/-- Monotone convergence of total spatial masses along the exhaustion. -/
private lemma tendsto_integral_domainHeatKernel_exhaustion (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    (x : M) {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun k ↦ ∫ y, domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t ∂riemannianVolume I M)
      atTop
      (𝓝 (∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t ∂riemannianVolume I M)) := by
  have hmono : Monotone (fun k ↦ ENNReal.ofReal
      (∫ y, domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t ∂riemannianVolume I M)) := by
    intro i j hij
    refine ENNReal.ofReal_le_ofReal (integral_mono
      (integrable_domainHeatKernel I hdim (Ω i) (hΩ_ne i) (hΩ_comp i) x t)
      (integrable_domainHeatKernel I hdim (Ω j) (hΩ_ne j) (hΩ_comp j) x t)
      fun y ↦ domainHeatKernel_mono_opens I hdim (hΩ_mono hij) (hΩ_ne i) (hΩ_ne j)
        (hΩ_comp i) (hΩ_comp j) x y t)
  have htend_enn : Tendsto
      (fun k ↦ ENNReal.ofReal
        (∫ y, domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t ∂riemannianVolume I M))
      atTop
      (𝓝 (ENNReal.ofReal
        (∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t ∂riemannianVolume I M))) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x ht)
      (Filter.Eventually.of_forall fun y ↦
        exhaustionHeatKernel_nonneg I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y t),
      lintegral_exhaustionHeatKernel_eq_iSup I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x ht]
    exact tendsto_atTop_iSup hmono
  have htend_real := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp htend_enn
  have hnn_lim : 0 ≤ ∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t ∂riemannianVolume I M :=
    integral_nonneg fun y ↦
      exhaustionHeatKernel_nonneg I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y t
  have hnn_k : ∀ k,
      0 ≤ ∫ y, domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t ∂riemannianVolume I M :=
    fun k ↦ integral_nonneg fun y ↦
      domainHeatKernel_nonneg I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t
  simpa only [Function.comp_def, ENNReal.toReal_ofReal hnn_lim,
    fun k ↦ ENNReal.toReal_ofReal (hnn_k k)] using htend_real

/-- Time antitonicity of the total spatial mass: for `0 < s ≤ t`,
`∫ y, p(x, y, t) dV(y) ≤ ∫ y, p(x, y, s) dV(y)`. -/
theorem integral_exhaustionHeatKernel_antitone (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    (x : M) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t ∂riemannianVolume I M ≤
      ∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y s ∂riemannianVolume I M := by
  exact le_of_tendsto_of_tendsto
    (tendsto_integral_domainHeatKernel_exhaustion I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x
      (hs.trans_le hst))
    (tendsto_integral_domainHeatKernel_exhaustion I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x hs)
    (Filter.Eventually.of_forall fun k ↦
      integral_domainHeatKernel_antitone I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x hs hst)

/-! ### Section 5: Dirac Initial Condition and Global Minimality -/

/-- **Dirac initial condition on `(M, g)`**: for every `x ∈ M` and every `φ ∈ C_c^∞(M)`,
`∫ y, p(x, y, t) φ(y) dV(y) → φ(x)` as `t → 0⁺`. -/
theorem tendsto_integral_exhaustionHeatKernel_mul (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    (x : M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    Tendsto
      (fun t : ℝ ↦
        ∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t * φ y ∂riemannianVolume I M)
      (𝓝[>] 0) (𝓝 (φ x)) := by
  let μ := riemannianVolume I M
  let p := exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp
  obtain ⟨k, hk⟩ :=
    exists_subset_stage_of_isCompact hΩ_mono hΩ_cover (hφc.union (isCompact_singleton (x := x)))
  have hx : x ∈ (Ω k : Set M) := hk (Or.inr rfl)
  have htsupp : tsupport φ ⊆ (Ω k : Set M) := subset_union_left.trans hk
  let φ_Ω : DomainSmoothCompact I (Ω k) := DomainSmoothCompact.mk ⟨φ, hφ⟩ hφc htsupp
  have hφ_Ω : ∀ y, φ_Ω y = φ y := fun y ↦
    congrFun (DomainSmoothCompact.coe_mk ⟨φ, hφ⟩ hφc htsupp) y
  obtain ⟨χ, hχ01, hχx⟩ := exists_domainSmoothCompact_bump_at I (Ω k) hx
  obtain ⟨B₀, hB₀⟩ := hφc.exists_bound_of_continuousOn hφ.continuous.continuousOn
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hφ_bd : ∀ y : M, |φ y| ≤ B := fun y ↦ by
    by_cases hy : y ∈ tsupport φ
    · exact (Real.norm_eq_abs (φ y) ▸ hB₀ y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
      exact hB_nn
  let pk := domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k)
  have hφ_tend : Tendsto (fun t : ℝ ↦ ∫ y in (Ω k : Set M), pk x y t * φ_Ω y ∂μ) (𝓝[>] 0)
      (𝓝 (φ x)) := by
    simpa only [hφ_Ω x] using
      tendsto_integral_domainHeatKernel_mul I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) hx φ_Ω
  have hχ_tend : Tendsto (fun t : ℝ ↦ ∫ y in (Ω k : Set M), pk x y t * χ y ∂μ) (𝓝[>] 0)
      (𝓝 (1 : ℝ)) := by
    simpa only [hχx] using
      tendsto_integral_domainHeatKernel_mul I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) hx χ
  have hbound_tend : Tendsto (fun t : ℝ ↦
      B * (1 - ∫ y in (Ω k : Set M), pk x y t * χ y ∂μ) +
        ‖∫ y in (Ω k : Set M), pk x y t * φ_Ω y ∂μ - φ x‖) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ B * (1 - ∫ y in (Ω k : Set M), pk x y t * χ y ∂μ))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_self, mul_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hχ_tend).const_mul B
    have h2 : Tendsto (fun t : ℝ ↦ ‖∫ y in (Ω k : Set M), pk x y t * φ_Ω y ∂μ - φ x‖)
        (𝓝[>] 0) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hφ_tend
    simpa only [add_zero] using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_tend
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hp_int : Integrable (fun y ↦ p x y t) μ :=
    integrable_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x ht
  have hpk_int : Integrable (fun y ↦ pk x y t) μ :=
    integrable_domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x t
  have hp_mul_int : Integrable (fun y ↦ p x y t * φ y) μ := by
    refine (hp_int.const_mul B).mono'
      (hp_int.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (exhaustionHeatKernel_nonneg I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y t),
      mul_comm B]
    exact mul_le_mul_of_nonneg_left (hφ_bd y)
      (exhaustionHeatKernel_nonneg I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y t)
  have hpk_mul_int : Integrable (fun y ↦ pk x y t * φ y) μ := by
    refine (hpk_int.const_mul B).mono'
      (hpk_int.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (domainHeatKernel_nonneg I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t),
      mul_comm B]
    exact mul_le_mul_of_nonneg_left (hφ_bd y)
      (domainHeatKernel_nonneg I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t)
  have hpk_φ_eq : ∫ y in (Ω k : Set M), pk x y t * φ_Ω y ∂μ = ∫ y, pk x y t * φ y ∂μ := by
    simp_rw [hφ_Ω]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      dsimp only [pk]
      rw [domainHeatKernel_eq_zero_of_not_mem I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) fun h ↦ hy h.2.1,
        zero_mul]
  have hpk_χ_le : ∫ y in (Ω k : Set M), pk x y t * χ y ∂μ ≤ ∫ y, pk x y t ∂μ := by
    have hχ_eq : ∫ y in (Ω k : Set M), pk x y t * χ y ∂μ = ∫ y, pk x y t * χ y ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [χ.eq_zero_of_notMem hy, mul_zero]
    rw [hχ_eq]
    have hχ_int : Integrable (fun y ↦ pk x y t * χ y) μ := by
      refine hpk_int.mono'
        (hpk_int.aestronglyMeasurable.mul χ.contMDiff.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (domainHeatKernel_nonneg I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t),
        abs_of_nonneg (hχ01 y).1]
      exact mul_le_of_le_one_right
        (domainHeatKernel_nonneg I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t) (hχ01 y).2
    exact integral_mono hχ_int hpk_int fun y ↦
      mul_le_of_le_one_right (domainHeatKernel_nonneg I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t)
        (hχ01 y).2
  have hdiff_le : ‖∫ y, p x y t * φ y ∂μ - ∫ y in (Ω k : Set M), pk x y t * φ_Ω y ∂μ‖ ≤
      B * (1 - ∫ y in (Ω k : Set M), pk x y t * χ y ∂μ) := by
    rw [hpk_φ_eq, ← integral_sub hp_mul_int hpk_mul_int]
    have hsub_eq : (fun y ↦ p x y t * φ y - pk x y t * φ y) =
        fun y ↦ (p x y t - pk x y t) * φ y := funext fun y ↦ (sub_mul _ _ _).symm
    rw [hsub_eq]
    have hdiff_nn : ∀ y, 0 ≤ p x y t - pk x y t := fun y ↦ sub_nonneg.mpr
      (domainHeatKernel_le_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover k x y ht)
    calc ‖∫ y, (p x y t - pk x y t) * φ y ∂μ‖
        ≤ ∫ y, ‖(p x y t - pk x y t) * φ y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, B * (p x y t - pk x y t) ∂μ := by
          refine integral_mono ?_ ((hp_int.sub hpk_int).const_mul B) fun y ↦ ?_
          · exact ((hp_mul_int.sub hpk_mul_int).congr
              (Filter.Eventually.of_forall fun y ↦ (sub_mul _ _ _).symm)).norm
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hdiff_nn y), mul_comm B]
            exact mul_le_mul_of_nonneg_left (hφ_bd y) (hdiff_nn y)
      _ = B * (∫ y, p x y t ∂μ - ∫ y, pk x y t ∂μ) := by
          rw [integral_const_mul, integral_sub hp_int hpk_int]
      _ ≤ B * (1 - ∫ y in (Ω k : Set M), pk x y t * χ y ∂μ) := by
          refine mul_le_mul_of_nonneg_left ?_ hB_nn
          have hp_le := integral_exhaustionHeatKernel_le_one I hdim Ω hΩ_ne hΩ_comp
            hΩ_mono hΩ_cover x ht
          linarith
  calc ‖∫ y, p x y t * φ y ∂μ - φ x‖
      = ‖(∫ y, p x y t * φ y ∂μ - ∫ y in (Ω k : Set M), pk x y t * φ_Ω y ∂μ) +
          (∫ y in (Ω k : Set M), pk x y t * φ_Ω y ∂μ - φ x)‖ := by congr 1; ring
    _ ≤ ‖∫ y, p x y t * φ y ∂μ - ∫ y in (Ω k : Set M), pk x y t * φ_Ω y ∂μ‖ +
          ‖∫ y in (Ω k : Set M), pk x y t * φ_Ω y ∂μ - φ x‖ := norm_add_le _ _
    _ ≤ B * (1 - ∫ y in (Ω k : Set M), pk x y t * χ y ∂μ) +
          ‖∫ y in (Ω k : Set M), pk x y t * φ_Ω y ∂μ - φ x‖ := by linarith

/-- **Global minimality of `exhaustionHeatKernel`**: `exhaustionHeatKernel` is pointwise bounded
above by every smooth, strictly positive, symmetric fundamental solution `q` of the heat equation
on `(M, g)`. -/
theorem exhaustionHeatKernel_le_of_fundamental_solution (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    {q : M → M → ℝ → ℝ}
    (hq_smooth : ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun r : (M × M) × ℝ ↦ q r.1.1 r.1.2 r.2)
      ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioi (0 : ℝ)))
    (hq_pos : ∀ x y t, 0 < t → 0 < q x y t)
    (hq_symm : ∀ x y t, 0 < t → q x y t = q y x t)
    (hq_heat : ∀ x y t, 0 < t →
      deriv (fun s ↦ q x y s) t = laplaceBeltrami I (fun z ↦ q z y t) x)
    (hq_dirac : ∀ x : M, ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ ∫ y, q x y t * φ y ∂riemannianVolume I M) (𝓝[>] 0) (𝓝 (φ x)))
    (x y : M) {t : ℝ} (ht : 0 < t) :
    exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t ≤ q x y t := by
  rw [exhaustionHeatKernel_apply]
  exact ciSup_le fun k ↦ domainHeatKernel_le_of_fundamental_solution I hdim (Ω k) (hΩ_ne k)
    (hΩ_comp k) hq_smooth hq_pos hq_symm hq_heat hq_dirac x y ht

/-! ### Section 6: Laplace Transform, Stochastic Completeness, and Weak Omori–Yau Equivalence -/

/-- **Laplace transform identity**: for every `λ > 0` and `x ∈ M`,
`∫_0^∞ e^{-λ t} (∫_M p(x, y, t) dV(y)) dt = exhaustionResolventOne ... x`. -/
theorem integral_exp_mul_integral_exhaustionHeatKernel (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ)
    {lam : ℝ} (hlam : 0 < lam) (x : M) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
        (∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t ∂riemannianVolume I M) =
      exhaustionResolventOne I hdim Ω hΩ_comp hlam x := by
  let μ := riemannianVolume I M
  let F : ℕ → ℝ → ℝ := fun k t ↦
    Real.exp (-lam * t) * ∫ y, domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t ∂μ
  let f : ℝ → ℝ := fun t ↦
    Real.exp (-lam * t) * ∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t ∂μ
  have hexp_meas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-lam * t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Ioi (0 : ℝ))) := fun k ↦
    hexp_meas.mul <| aestronglyMeasurable_of_antitoneOn_Ioi
      (fun _ _ hs hst ↦ integral_domainHeatKernel_antitone I hdim (Ω k) (hΩ_ne k)
        (hΩ_comp k) x hs hst)
      (fun t _ ↦ integral_domainHeatKernel_le_one I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x t)
  have hbound_int : Integrable (fun t : ℝ ↦ Real.exp (-lam * t)) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0
  have hF_bd : ∀ k, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖F k t‖ ≤ Real.exp (-lam * t) := fun k ↦
    Filter.Eventually.of_forall fun t ↦ by
      dsimp only [F]
      have hnn : 0 ≤ ∫ y, domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t ∂μ :=
        integral_nonneg fun y ↦
          domainHeatKernel_nonneg I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x y t
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hnn]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (integral_domainHeatKernel_le_one I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) x t)
  have hF_lim : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Tendsto (fun k ↦ F k t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact (tendsto_integral_domainHeatKernel_exhaustion I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x
      ht).const_mul (Real.exp (-lam * t))
  have hlhs_tend := tendsto_integral_of_dominated_convergence (fun t ↦ Real.exp (-lam * t))
    hF_meas hbound_int hF_bd hF_lim
  have hrhs_tend : Tendsto (fun k ↦ ∫ t in Ioi (0 : ℝ), F k t) atTop
      (𝓝 (exhaustionResolventOne I hdim Ω hΩ_comp hlam x)) := by
    have heq : ∀ k, ∫ t in Ioi (0 : ℝ), F k t =
        smoothDirichletResolventOne I hdim (Ω k) (hΩ_comp k) hlam x := fun k ↦
      integral_exp_mul_integral_domainHeatKernel I hdim (Ω k) (hΩ_ne k) (hΩ_comp k) hlam x
    simp_rw [heq]
    exact tendsto_smoothDirichletResolventOne I hdim Ω hΩ_comp hΩ_mono hlam x
  exact tendsto_nhds_unique hlhs_tend hrhs_tend

/-- Unit total heat-kernel mass `∫⁻ y, ofReal (p(x, y, t)) dV(y) = 1` for all `x ∈ M` and `t > 0`
holds if and only if `exhaustionResolventOne` at `λ = 1` is identically `1`. -/
theorem lintegral_exhaustionHeatKernel_eq_one_iff_resolvent_eq_inv (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : ℕ → Opens M) (hΩ_ne : ∀ k, (Ω k : Set M).Nonempty)
    (hΩ_comp : ∀ k, IsCompact (closure (Ω k : Set M)))
    (hΩ_mono : Monotone Ω) (hΩ_cover : (⋃ k, (Ω k : Set M)) = Set.univ) :
    (∀ x : M, ∀ t : ℝ, 0 < t →
        ∫⁻ y, ENNReal.ofReal (exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t)
          ∂riemannianVolume I M = 1) ↔
      (∀ x : M, exhaustionResolventOne I hdim Ω hΩ_comp one_pos x = 1) := by
  let μ := riemannianVolume I M
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-1 * t)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hexp_val : ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) = 1 := by
    rw [integral_exp_mul_Ioi (by norm_num) 0]
    norm_num
  constructor
  · intro hmass x
    rw [← integral_exp_mul_integral_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover
      one_pos x]
    have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) *
          (∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t ∂μ) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hint_eq : ∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t ∂μ = 1 := by
        have h1 := ofReal_integral_eq_lintegral_ofReal
          (integrable_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x ht)
          (Filter.Eventually.of_forall fun y ↦
            exhaustionHeatKernel_nonneg I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y t)
        rw [hmass x t ht] at h1
        have hnn : 0 ≤ ∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t
            ∂riemannianVolume I M :=
          integral_nonneg fun y ↦
            exhaustionHeatKernel_nonneg I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y t
        dsimp only [μ]
        simpa only [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] using congrArg ENNReal.toReal h1
      rw [hint_eq, mul_one]
    rw [hcongr, hexp_val]
  · intro hres x t₀ ht₀
    let m : ℝ → ℝ := fun t ↦ ∫ y, exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp x y t ∂μ
    have hm_nn : ∀ t, 0 < t → 0 ≤ m t := fun t _ ↦
      integral_nonneg fun y ↦
        exhaustionHeatKernel_nonneg I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y t
    have hm_le : ∀ t, 0 < t → m t ≤ 1 := fun t ht ↦
      integral_exhaustionHeatKernel_le_one I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x ht
    have hm_meas : AEStronglyMeasurable m (volume.restrict (Ioi (0 : ℝ))) :=
      aestronglyMeasurable_of_antitoneOn_Ioi
        (fun _ _ hs hst ↦
          integral_exhaustionHeatKernel_antitone I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x hs hst)
        hm_le
    have hprod_int : Integrable (fun t : ℝ ↦ Real.exp (-1 * t) * m t)
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine hexp_int.mono'
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hm_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hm_nn t ht)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hm_le t ht)
    have hdiff_int : Integrable (fun t : ℝ ↦ Real.exp (-1 * t) * (1 - m t))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have heq : (fun t : ℝ ↦ Real.exp (-1 * t) * (1 - m t)) =
          fun t ↦ Real.exp (-1 * t) - Real.exp (-1 * t) * m t := funext fun t ↦ by ring
      rw [heq]
      exact hexp_int.sub hprod_int
    have hdiff_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ Real.exp (-1 * t) * (1 - m t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hm_le t ht))
    have hdiff_zero : ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * (1 - m t) = 0 := by
      have heq : (fun t : ℝ ↦ Real.exp (-1 * t) * (1 - m t)) =
          fun t ↦ Real.exp (-1 * t) - Real.exp (-1 * t) * m t := funext fun t ↦ by ring
      rw [heq, integral_sub hexp_int hprod_int, hexp_val,
        integral_exp_mul_integral_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover
          one_pos x, hres x, sub_self]
    have hae_zero : (fun t : ℝ ↦ Real.exp (-1 * t) * (1 - m t))
        =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
    have hae_one : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), m t = 1 := by
      filter_upwards [hae_zero] with t ht
      have hsub0 : 1 - m t = 0 :=
        (mul_eq_zero.mp ht).resolve_left (Real.exp_pos _).ne'
      linarith
    have hexists : ∃ t₁ ∈ Ioo t₀ (t₀ + 1), m t₁ = 1 := by
      by_contra hno
      push Not at hno
      have hS_sub : Ioo t₀ (t₀ + 1) ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_trans ht₀ ht.1
      have hS_null : volume.restrict (Ioi (0 : ℝ)) (Ioo t₀ (t₀ + 1)) = 0 :=
        measure_mono_null (fun t ht ↦ hno t ht)
          (by simpa only [MeasureTheory.ae_iff] using hae_one)
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hS_sub,
        Real.volume_Ioo] at hS_null
      have h1 : ENNReal.ofReal (t₀ + 1 - t₀) = 1 := by norm_num
      rw [h1] at hS_null
      exact one_ne_zero hS_null
    obtain ⟨t₁, ht₁, hm₁⟩ := hexists
    have hm₀_eq : m t₀ = 1 := le_antisymm (hm_le t₀ ht₀) <|
      hm₁ ▸ integral_exhaustionHeatKernel_antitone I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x
        ht₀ ht₁.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x ht₀)
      (Filter.Eventually.of_forall fun y ↦
        exhaustionHeatKernel_nonneg I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover x y t₀)]
    change ENNReal.ofReal (m t₀) = 1
    rw [hm₀_eq, ENNReal.ofReal_one]

/-- **Minimal heat kernel and stochastic completeness–weak Omori–Yau equivalence**:
Every connected smooth boundaryless Riemannian manifold `(M, g)` of dimension at least `1`
admits a minimal smooth strictly positive symmetric fundamental solution `p` of the heat equation
`∂_t p = Δ_x p`, and `p` has unit total spatial mass for all `(x, t) ∈ M × (0, ∞)` if and only if
`(M, g)` satisfies the weak Omori–Yau maximum principle for `C²` functions bounded above. -/
theorem exists_minimal_heat_kernel_and_mass_iff_weakOmoriYau [ConnectedSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ p : M → M → ℝ → ℝ,
      (ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun q : (M × M) × ℝ ↦ p q.1.1 q.1.2 q.2)
          ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioi (0 : ℝ)) ∧
        (∀ x y t, 0 < t → 0 < p x y t) ∧
        (∀ x y t, 0 < t → p x y t = p y x t) ∧
        (∀ x y t, 0 < t →
          deriv (fun s ↦ p x y s) t = laplaceBeltrami I (fun z ↦ p z y t) x) ∧
        (∀ x : M, ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
          Tendsto (fun t : ℝ ↦ ∫ y, p x y t * φ y ∂riemannianVolume I M)
            (𝓝[>] 0) (𝓝 (φ x)))) ∧
      (∀ q : M → M → ℝ → ℝ,
        (ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
            (fun r : (M × M) × ℝ ↦ q r.1.1 r.1.2 r.2)
            ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioi (0 : ℝ)) ∧
          (∀ x y t, 0 < t → 0 < q x y t) ∧
          (∀ x y t, 0 < t → q x y t = q y x t) ∧
          (∀ x y t, 0 < t →
            deriv (fun s ↦ q x y s) t = laplaceBeltrami I (fun z ↦ q z y t) x) ∧
          (∀ x : M, ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
            Tendsto (fun t : ℝ ↦ ∫ y, q x y t * φ y ∂riemannianVolume I M)
              (𝓝[>] 0) (𝓝 (φ x)))) →
        ∀ x y t, 0 < t → p x y t ≤ q x y t) ∧
      ((∀ x : M, ∀ t : ℝ, 0 < t →
          ∫⁻ y, ENNReal.ofReal (p x y t) ∂riemannianVolume I M = 1) ↔
        (∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u → BddAbove (Set.range u) →
          ∀ ε : ℝ, 0 < ε →
            ∃ x : M, sSup (Set.range u) - ε < u x ∧ laplaceBeltrami I u x < ε)) := by
  obtain ⟨Ω, hΩ_ne, hΩ_comp, hΩ_step, hΩ_cover⟩ := exists_precompact_open_exhaustion I (M := M)
  have hΩ_mono : Monotone Ω := monotone_nat_of_le_succ fun k ↦ subset_closure.trans (hΩ_step k)
  obtain ⟨hp_sm, hp_heat⟩ :=
    contMDiffOn_and_heat_eq_exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover
  refine ⟨exhaustionHeatKernel I hdim Ω hΩ_ne hΩ_comp, ?_, ?_, ?_⟩
  · refine ⟨hp_sm,
      exhaustionHeatKernel_pos I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover,
      fun x y t _ ↦ exhaustionHeatKernel_symm I hdim Ω hΩ_ne hΩ_comp x y t,
      hp_heat,
      fun x φ hφ hφc ↦
        tendsto_integral_exhaustionHeatKernel_mul I hdim Ω hΩ_ne hΩ_comp hΩ_mono hΩ_cover
          x hφ hφc⟩
  · intro q ⟨hq_sm, hq_pos, hq_symm, hq_heat, hq_dirac⟩ x y t ht
    exact exhaustionHeatKernel_le_of_fundamental_solution I hdim Ω hΩ_ne hΩ_comp
      hq_sm hq_pos hq_symm hq_heat hq_dirac x y ht
  · rw [lintegral_exhaustionHeatKernel_eq_one_iff_resolvent_eq_inv I hdim Ω hΩ_ne hΩ_comp
      hΩ_mono hΩ_cover]
    constructor
    · intro hres
      exact weakOmoriYau_of_exhaustionResolventOne_eq_inv I hdim Ω hΩ_comp hΩ_mono hΩ_cover
        one_pos (fun x ↦ by simpa only [one_mul] using hres x)
    · intro hOY x
      simpa only [one_mul] using
        exhaustionResolventOne_eq_inv_of_weakOmoriYau I hdim Ω hΩ_comp hΩ_mono hΩ_cover
          hOY one_pos x

end PaperLib.RiemannianGeometry

end
