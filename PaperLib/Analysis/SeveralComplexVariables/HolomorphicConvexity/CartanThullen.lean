module

public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicConvexity.Basic
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor

import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Figure
import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.IsolatedSingularity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Cartan--Thullen Theorem, Plane Domains, and Higher-Dimensional Counterexamples

This module establishes the Cartan--Thullen boundary-distance and simultaneous polydisc
Taylor-convergence criteria for holomorphic convexity in complex normed spaces and $\mathbb{C}^n$,
proves that every open subset of $\mathbb{C}$ or $\mathbb{C}^1$ is holomorphically convex, and
constructs Hartogs-type counterexamples in complex dimension $n \ge 2$ (punctured polydiscs and
L-shaped complete Reinhardt domains).

## Main declarations

* `Complex.isHolomorphicallyConvex_iff_closure_holomorphicHull_subset`,
  `Complex.isHolomorphicallyConvex_iff_exists_pos_le_infDist`: closure and boundary-distance
  characterizations of holomorphic convexity in proper complex normed spaces.
* `Complex.isHolomorphicallyConvex_of_isOpen_complex`,
  `Complex.isHolomorphicallyConvex_of_isOpen_fin_one`: every open subset of $\mathbb{C}$ or
  $\mathbb{C}^1$ is holomorphically convex.
* `Complex.exists_prod_pow_mul_norm_holomorphicTaylorCoeff_le_of_mem_holomorphicHull`,
  `Complex.bddAbove_prod_pow_mul_norm_holomorphicTaylorCoeff_of_mem_holomorphicHull`,
  `Complex.summable_norm_holomorphicTaylorCoeff_of_mem_holomorphicHull`,
  `Complex.analyticOnNhd_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull`,
  `Complex.differentiableOn_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull`,
  `Complex.eventuallyEq_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull`,
  `Complex.cartan_thullen_simultaneous_taylor`: Cartan--Thullen simultaneous Cauchy--Taylor bounds
  and polydisc convergence across $\widehat{K}_{\mathcal{O}(\Omega)}$.
* `Complex.punctured_polydisc_holomorphicHull`,
  `Complex.not_isCompact_holomorphicHull_punctured_polydisc`,
  `Complex.not_isHolomorphicallyConvex_punctured_polydisc`,
  `Complex.exists_isOpen_not_isHolomorphicallyConvex`,
  `Complex.not_isHolomorphicallyConvex_lShapedReinhardt`: non-holomorphic convexity of punctured
  polydiscs ($n \ge 2$) and Hartogs's L-shaped complete Reinhardt domains $U_{r, R}$ in
  $\mathbb{C}^2$.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Complex

/-! ### Plane Domains and Cartan--Thullen Criteria -/

section CartanThullen

/-- In a proper complex normed space `V` (in particular `ℂ` or `Fin n → ℂ`), an open set `Ω ⊆ V`
is holomorphically convex if and only if `closure (holomorphicHull Ω K) ⊆ Ω` for every compact
subset `K ⊆ Ω`. -/
theorem isHolomorphicallyConvex_iff_closure_holomorphicHull_subset
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [ProperSpace V]
    {Ω : Set V} (hΩ : IsOpen Ω) :
    IsHolomorphicallyConvex Ω ↔
      ∀ ⦃K : Set V⦄, K ⊆ Ω → IsCompact K → closure (holomorphicHull Ω K) ⊆ Ω := by
  constructor
  · intro hconv K hKΩ hKc
    rw [(isHolomorphicallyConvex_iff.mp hconv hKΩ hKc).isClosed.closure_eq]
    exact holomorphicHull_subset Ω K
  · intro hcl
    refine isHolomorphicallyConvex_iff.mpr fun K hKΩ hKc ↦ ?_
    exact Metric.isCompact_of_isClosed_isBounded
      (isClosed_holomorphicHull_of_closure_subset hΩ (hcl hKΩ hKc))
      (isBounded_holomorphicHull Ω hKc.isBounded)

/-- Boundary-distance characterization of holomorphic convexity in a proper complex normed space
`V` (in particular `Fin n → ℂ` with the `ℓ^∞` distance `Metric.infDist z Ωᶜ`): a proper open subset
`Ω ≠ univ` is holomorphically convex if and only if for every nonempty compact subset `K ⊆ Ω` there
exists `δ > 0` such that `δ ≤ Metric.infDist z Ωᶜ` for all `z ∈ holomorphicHull Ω K`. -/
theorem isHolomorphicallyConvex_iff_exists_pos_le_infDist
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [ProperSpace V]
    {Ω : Set V} (hΩ : IsOpen Ω) (hne : Ω ≠ univ) :
    IsHolomorphicallyConvex Ω ↔
      ∀ ⦃K : Set V⦄, K ⊆ Ω → IsCompact K → K.Nonempty →
        ∃ δ > 0, ∀ z ∈ holomorphicHull Ω K, δ ≤ infDist z Ωᶜ := by
  have hcompl_ne : Ωᶜ.Nonempty := nonempty_compl.mpr hne
  constructor
  · intro hconv K hKΩ hKc hKne
    obtain ⟨z₀, hz₀, hz₀_min⟩ := (isHolomorphicallyConvex_iff.mp hconv hKΩ hKc).exists_isMinOn
      (hKne.mono (subset_holomorphicHull hKΩ)) (continuous_infDist_pt Ωᶜ).continuousOn
    have hpos : 0 < infDist z₀ Ωᶜ :=
      (hΩ.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp fun hz₀c ↦
        hz₀c (holomorphicHull_subset Ω K hz₀)
    exact ⟨infDist z₀ Ωᶜ, hpos, fun z hz ↦ hz₀_min hz⟩
  · intro hdist
    rw [isHolomorphicallyConvex_iff_closure_holomorphicHull_subset hΩ]
    intro K hKΩ hKc
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · rw [holomorphicHull_empty, closure_empty]
      exact empty_subset Ω
    · obtain ⟨δ, hδ_pos, hδ⟩ := hdist hKΩ hKc hKne
      intro z hz
      have hne_cl : (𝓝[holomorphicHull Ω K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
      have hle : δ ≤ infDist z Ωᶜ :=
        ge_of_tendsto ((continuous_infDist_pt Ωᶜ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall hδ)
      by_contra hzΩ
      linarith [infDist_zero_of_mem (mem_compl hzΩ)]

/-- **Every open subset of `ℂ` is holomorphically convex**, proved by testing rational poles
`z ↦ (z - p)⁻¹` for boundary/complement points `p ∈ ℂ \ Ω`. -/
theorem isHolomorphicallyConvex_of_isOpen_complex {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsHolomorphicallyConvex Ω := by
  rw [isHolomorphicallyConvex_iff_closure_holomorphicHull_subset hΩ]
  intro K hKΩ hKc
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [holomorphicHull_empty, closure_empty]
    exact empty_subset Ω
  · intro p hp
    by_contra hpΩ
    obtain ⟨w₀, hw₀K, hw₀_min⟩ :=
      hKc.exists_isMinOn hKne (continuous_id.sub continuous_const).norm.continuousOn
    set δ : ℝ := ‖w₀ - p‖
    have hδ_pos : 0 < δ := norm_sub_pos_iff.mpr fun heq ↦ hpΩ (heq ▸ hKΩ hw₀K)
    let f : ℂ → ℂ := fun z ↦ (z - p)⁻¹
    have hf : DifferentiableOn ℂ f Ω :=
      DifferentiableOn.fun_inv (differentiable_id.sub_const p).differentiableOn
        fun z hz hsub ↦ hpΩ (sub_eq_zero.mp hsub ▸ hz)
    have hbK : ∀ w ∈ K, ‖f w‖ ≤ δ⁻¹ := fun w hw ↦ by
      dsimp [f]; rw [norm_inv]; exact inv_anti₀ hδ_pos (hw₀_min hw)
    have hsep : ∀ z ∈ holomorphicHull Ω K, δ ≤ ‖z - p‖ := fun z hz ↦ by
      have hfz : ‖(z - p)⁻¹‖ ≤ δ⁻¹ := (mem_holomorphicHull_iff.mp hz).2 f hf δ⁻¹ hbK
      rw [norm_inv] at hfz
      have hzp_pos : 0 < ‖z - p‖ :=
        norm_sub_pos_iff.mpr fun heq ↦ hpΩ (heq ▸ holomorphicHull_subset Ω K hz)
      exact (inv_le_inv₀ hzp_pos hδ_pos).mp hfz
    obtain ⟨z, hzH, hzp_lt⟩ := Metric.mem_closure_iff.mp hp δ hδ_pos
    rw [dist_comm, dist_eq_norm] at hzp_lt
    exact (hsep z hzH).not_gt hzp_lt

/-- **Every open subset of `Fin 1 → ℂ` (`ℂ¹`) is holomorphically convex.** -/
theorem isHolomorphicallyConvex_of_isOpen_fin_one {Ω : Set (Fin 1 → ℂ)} (hΩ : IsOpen Ω) :
    IsHolomorphicallyConvex Ω := by
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  rw [← isHolomorphicallyConvex_image_continuousLinearEquiv e]
  exact isHolomorphicallyConvex_of_isOpen_complex (e.toHomeomorph.isOpenMap Ω hΩ)

/-- **Cartan--Thullen simultaneous Cauchy--Taylor coefficient bound.** If `Ω ⊆ Fin n → ℂ` is open,
`K ⊆ Ω` is compact, `R : Fin n → ℝ` has `0 < R j` and `∏ j, closedBall (w j) (R j) ⊆ Ω` for every
`w ∈ K`, `z ∈ holomorphicHull Ω K`, and `f : (Fin n → ℂ) → ℂ` is complex differentiable on `Ω`,
then there exists `M ≥ 0` such that `(∏ j, R j ^ α j) * ‖holomorphicTaylorCoeff f z α‖ ≤ M` for
every multi-index `α : Fin n → ℕ`. -/
theorem exists_prod_pow_mul_norm_holomorphicTaylorCoeff_le_of_mem_holomorphicHull
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    ∃ M ≥ 0, ∀ α : Fin n → ℕ, (∏ j, R j ^ α j) * ‖holomorphicTaylorCoeff f z α‖ ≤ M := by
  let D₀ : Set (Fin n → ℂ) := univ.pi fun j ↦ closedBall (0 : ℂ) (R j)
  have hD₀_cpct : IsCompact D₀ := isCompact_univ_pi fun j ↦ isCompact_closedBall 0 (R j)
  let L : Set (Fin n → ℂ) := (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ p.1 + p.2) '' (K ×ˢ D₀)
  have hL_cpct : IsCompact L := (hKc.prod hD₀_cpct).image (continuous_fst.add continuous_snd)
  have hL_sub : L ⊆ Ω := by
    rintro _ ⟨⟨w, y⟩, ⟨hw, hy⟩, rfl⟩
    refine hΔ w hw fun j _ ↦ ?_
    change w j + y j ∈ closedBall (w j) (R j)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa only [mem_closedBall, dist_zero_right] using hy j trivial
  obtain ⟨M₀, hM₀⟩ := hL_cpct.exists_bound_of_continuousOn (hf.continuousOn.mono hL_sub)
  let M : ℝ := max M₀ 0
  refine ⟨M, le_max_right M₀ 0, fun α ↦ ?_⟩
  have hdiff_c : DifferentiableOn ℂ (fun ζ ↦ holomorphicTaylorCoeff f ζ α) Ω :=
    differentiableOn_holomorphicTaylorCoeff hΩ hf α
  have hbK : ∀ w ∈ K, ‖holomorphicTaylorCoeff f w α‖ ≤ M * ∏ j, (R j)⁻¹ ^ α j := fun w hw ↦ by
    refine norm_holomorphicTaylorCoeff_le hΩ hf hR (hΔ w hw) (fun ζ hζ ↦ ?_) α
    refine (hM₀ ζ ⟨(w, ζ - w), ⟨hw, fun j _ ↦ ?_⟩, add_sub_cancel w ζ⟩).trans (le_max_left M₀ 0)
    change ζ j - w j ∈ closedBall (0 : ℂ) (R j)
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact sphere_subset_closedBall (hζ j trivial)
  have hcz : ‖holomorphicTaylorCoeff f z α‖ ≤ M * ∏ j, (R j)⁻¹ ^ α j :=
    (mem_holomorphicHull_iff.mp hz).2 _ hdiff_c _ hbK
  calc
    (∏ j, R j ^ α j) * ‖holomorphicTaylorCoeff f z α‖
        ≤ (∏ j, R j ^ α j) * (M * ∏ j, (R j)⁻¹ ^ α j) :=
          mul_le_mul_of_nonneg_left hcz (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hR j).le _)
    _ = M * ∏ j, (R j * (R j)⁻¹) ^ α j := by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]; simp only [mul_pow]
    _ = M := by
          rw [Finset.prod_eq_one fun j _ ↦ by rw [mul_inv_cancel₀ (hR j).ne', one_pow], mul_one]

/-- `BddAbove` form of the Cartan--Thullen simultaneous Cauchy--Taylor coefficient bound
$\sup_{\alpha \in \mathbb{N}^n} R^\alpha |c_\alpha(f, z)| < \infty$. -/
theorem bddAbove_prod_pow_mul_norm_holomorphicTaylorCoeff_of_mem_holomorphicHull
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    BddAbove (range fun α : Fin n → ℕ ↦ (∏ j, R j ^ α j) * ‖holomorphicTaylorCoeff f z α‖) := by
  obtain ⟨M, _, hM⟩ :=
    exists_prod_pow_mul_norm_holomorphicTaylorCoeff_le_of_mem_holomorphicHull hΩ hKc hR hΔ hz hf
  exact ⟨M, forall_mem_range.mpr hM⟩

private lemma exists_smul_bound_holomorphicTaylorCoeff
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    ∃ M : ℝ, ∀ α : Fin n → ℕ,
      ‖(∏ j, (R j : ℂ) ^ α j) • holomorphicTaylorCoeff f z α‖ ≤ M := by
  obtain ⟨M, _, hM⟩ :=
    exists_prod_pow_mul_norm_holomorphicTaylorCoeff_le_of_mem_holomorphicHull hΩ hKc hR hΔ hz hf
  refine ⟨M, fun α ↦ ?_⟩
  simpa only [norm_smul, norm_prod, norm_pow, norm_real, Real.norm_of_nonneg (hR _).le] using hM α

/-- **Cartan--Thullen simultaneous absolute Taylor summability** throughout the open polydisc
`∏ j, ball (z j) (R j)` around any point `z ∈ holomorphicHull Ω K`. -/
theorem summable_norm_holomorphicTaylorCoeff_of_mem_holomorphicHull
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {u : Fin n → ℂ} (hu : u ∈ univ.pi fun j ↦ ball (z j) (R j)) :
    Summable fun α : Fin n → ℕ ↦ ‖(∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α‖ := by
  obtain ⟨M, hsmul_le⟩ := exists_smul_bound_holomorphicTaylorCoeff hΩ hKc hR hΔ hz hf
  refine summable_norm_monomial_of_norm_smul_le hsmul_le fun j ↦ ?_
  rw [norm_real, Real.norm_of_nonneg (hR j).le]
  simpa only [mem_ball, dist_eq_norm] using hu j trivial

/-- **Cartan--Thullen simultaneous Taylor analyticity** on `∏ j, ball (z j) (R j)` around any
`z ∈ holomorphicHull Ω K`. -/
theorem analyticOnNhd_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    AnalyticOnNhd ℂ
      (fun u : Fin n → ℂ ↦ ∑' α : Fin n → ℕ,
        (∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α)
      (univ.pi fun j ↦ ball (z j) (R j)) := by
  obtain ⟨M, hsmul_le⟩ := exists_smul_bound_holomorphicTaylorCoeff hΩ hKc hR hΔ hz hf
  have han₀ := analyticOnNhd_monomial_tsum_of_norm_smul_le hsmul_le
  intro u hu
  have hshift : u - z ∈ univ.pi fun j ↦ ball (0 : ℂ) ‖(R j : ℂ)‖ := fun j _ ↦ by
    rw [Pi.sub_apply, mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (hR j).le]
    simpa only [mem_ball, dist_eq_norm] using hu j trivial
  have hsub_an : AnalyticAt ℂ (fun y : Fin n → ℂ ↦ y - z) u :=
    analyticAt_id.fun_sub analyticAt_const
  simpa only [Function.comp_def, Pi.sub_apply] using
    AnalyticAt.comp_of_eq (han₀ (u - z) hshift) hsub_an rfl

/-- **Cartan--Thullen simultaneous Taylor complex differentiability** on `∏ j, ball (z j) (R j)`. -/
theorem differentiableOn_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ
      (fun u : Fin n → ℂ ↦ ∑' α : Fin n → ℕ,
        (∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α)
      (univ.pi fun j ↦ ball (z j) (R j)) :=
  (analyticOnNhd_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull
    hΩ hKc hR hΔ hz hf).differentiableOn

/-- **Local germ agreement** of the Taylor series at `z ∈ holomorphicHull Ω K` with `f`. -/
theorem eventuallyEq_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    (fun u : Fin n → ℂ ↦ ∑' α : Fin n → ℕ,
      (∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α) =ᶠ[𝓝 z] f := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ z (holomorphicHull_subset Ω K hz)
  let ρ : Fin n → ℝ := fun _ ↦ ε / 2
  have hρ (j : Fin n) : 0 < ρ j := half_pos hε
  have hsub_ρ : (univ.pi fun j ↦ closedBall (z j) (ρ j)) ⊆ Ω := fun u hu ↦
    hball ((ball_pi z hε).symm ▸ fun j _ ↦
      (mem_closedBall.mp (hu j trivial)).trans_lt (half_lt_self hε))
  have hopen_ρ : IsOpen (univ.pi fun j ↦ ball (z j) (ρ j)) :=
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  filter_upwards [hopen_ρ.mem_nhds fun j _ ↦ mem_ball_self (hρ j)] with u hu
  exact (hasSum_holomorphicTaylorCoeff hΩ hf hρ hsub_ρ hu).tsum_eq

/-- **Cartan--Thullen simultaneous Taylor convergence theorem** (combined statement): if
`Ω ⊆ Fin n → ℂ` is open, `K` is compact, `∏ j, closedBall (w j) (R j) ⊆ Ω` (`R j > 0`) for every
`w ∈ K`, `z ∈ holomorphicHull Ω K`, and `f : (Fin n → ℂ) → ℂ` is complex differentiable on `Ω`,
then `K ⊆ Ω`, the Cauchy--Taylor coefficients satisfy `(∏ j, R j ^ α j) * ‖c_α(f, z)‖ ≤ M`, and
the Taylor series at `z` converges absolutely and defines a complex differentiable (and
complex-analytic) function on `∏ j, ball (z j) (R j)` agreeing with `f` near `z`. -/
theorem cartan_thullen_simultaneous_taylor
    {n : ℕ} {Ω K : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) (R j)) ⊆ Ω)
    {z : Fin n → ℂ} (hz : z ∈ holomorphicHull Ω K)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    K ⊆ Ω ∧
    (∃ M ≥ 0, ∀ α : Fin n → ℕ, (∏ j, R j ^ α j) * ‖holomorphicTaylorCoeff f z α‖ ≤ M) ∧
    (∀ u ∈ univ.pi (fun j ↦ ball (z j) (R j)),
      Summable fun α : Fin n → ℕ ↦ ‖(∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α‖) ∧
    AnalyticOnNhd ℂ
      (fun u : Fin n → ℂ ↦ ∑' α : Fin n → ℕ,
        (∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α)
      (univ.pi fun j ↦ ball (z j) (R j)) ∧
    DifferentiableOn ℂ
      (fun u : Fin n → ℂ ↦ ∑' α : Fin n → ℕ,
        (∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α)
      (univ.pi fun j ↦ ball (z j) (R j)) ∧
    ((fun u : Fin n → ℂ ↦ ∑' α : Fin n → ℕ,
        (∏ j, (u j - z j) ^ α j) • holomorphicTaylorCoeff f z α) =ᶠ[𝓝 z] f) :=
  ⟨fun w hw ↦ hΔ w hw fun j _ ↦ mem_closedBall_self (hR j).le,
    exists_prod_pow_mul_norm_holomorphicTaylorCoeff_le_of_mem_holomorphicHull hΩ hKc hR hΔ hz hf,
    fun _ hu ↦ summable_norm_holomorphicTaylorCoeff_of_mem_holomorphicHull hΩ hKc hR hΔ hz hf hu,
    analyticOnNhd_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull hΩ hKc hR hΔ hz hf,
    differentiableOn_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull hΩ hKc hR hΔ hz hf,
    eventuallyEq_tsum_holomorphicTaylorCoeff_of_mem_holomorphicHull hΩ hz hf⟩

end CartanThullen

/-! ### Non-Holomorphic Convexity of Punctured Polydiscs and L-Shaped Reinhardt Domains -/

section Counterexamples

/-- **Punctured polydisc holomorphic hull enlargement (`2 ≤ n`).** For `c : Fin n → ℂ` and
`0 < R`, let `Ω := (∏ j, ball (c j) R) \ {c}` and `K := ∏ j, sphere (c j) (R / 2)`. Then `K ⊆ Ω`
is compact, `(∏ j, closedBall (c j) (R / 2)) \ {c} ⊆ holomorphicHull Ω K`, and
`c ∈ closure (holomorphicHull Ω K) \ Ω`. -/
theorem punctured_polydisc_holomorphicHull {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℂ) {R : ℝ}
    (hR : 0 < R) :
    (univ.pi fun j ↦ sphere (c j) (R / 2)) ⊆ (univ.pi fun j ↦ ball (c j) R) \ {c} ∧
      IsCompact (univ.pi fun j ↦ sphere (c j) (R / 2)) ∧
      ((univ.pi fun j ↦ closedBall (c j) (R / 2)) \ {c}) ⊆
        holomorphicHull ((univ.pi fun j ↦ ball (c j) R) \ {c})
          (univ.pi fun j ↦ sphere (c j) (R / 2)) ∧
      c ∈ closure (holomorphicHull ((univ.pi fun j ↦ ball (c j) R) \ {c})
          (univ.pi fun j ↦ sphere (c j) (R / 2))) \
        ((univ.pi fun j ↦ ball (c j) R) \ {c}) := by
  set Ω : Set (Fin n → ℂ) := (univ.pi fun j ↦ ball (c j) R) \ {c}
  set K : Set (Fin n → ℂ) := univ.pi fun j ↦ sphere (c j) (R / 2)
  have hR2 : 0 < R / 2 := half_pos hR
  have hR2_lt : R / 2 < R := half_lt_self hR
  have hKΩ : K ⊆ Ω := fun z hz ↦ by
    refine ⟨fun j _ ↦ ?_, fun hzc ↦ ?_⟩
    · rw [mem_ball, mem_sphere.mp (hz j trivial)]; exact hR2_lt
    · subst hzc
      have h0 := mem_sphere_iff_norm.mp (hz ⟨0, by omega⟩ trivial)
      rw [sub_self, norm_zero] at h0
      linarith
  have hKc : IsCompact K := isCompact_univ_pi fun j ↦ isCompact_sphere (c j) (R / 2)
  have hsub_hull : ((univ.pi fun j ↦ closedBall (c j) (R / 2)) \ {c}) ⊆ holomorphicHull Ω K := by
    intro w ⟨hw_cl, hwc⟩
    refine mem_holomorphicHull_iff.mpr
      ⟨⟨fun j _ ↦ closedBall_subset_ball hR2_lt (hw_cl j trivial), hwc⟩, fun f hf M hM ↦ ?_⟩
    have hExt : DifferentiableOn ℂ (extendAcrossSingleton c f) (univ.pi fun j ↦ ball (c j) R) :=
      differentiableOn_extendAcrossSingleton hn (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball)
        (fun _ _ ↦ mem_ball_self hR) hf
    have hM_ext : ∀ ζ ∈ K, ‖extendAcrossSingleton c f ζ‖ ≤ M := fun ζ hζ ↦ by
      rw [extendAcrossSingleton_apply_of_ne (hKΩ hζ).2]; exact hM ζ hζ
    have hw_ext := norm_le_of_forall_mem_pi_sphere_of_differentiableOn (fun _ ↦ hR2) hExt
      (pi_mono fun _ _ ↦ closedBall_subset_ball hR2_lt) hM_ext hw_cl
    rwa [extendAcrossSingleton_apply_of_ne hwc] at hw_ext
  have hc_cl : c ∈ closure (holomorphicHull Ω K) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (R / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min hR2 (half_pos hε)
    let w : Fin n → ℂ := Function.update c ⟨0, by omega⟩ (c ⟨0, by omega⟩ + (δ : ℂ))
    have hw_ne : w ≠ c := fun heq ↦ by
      have h0 := congr_fun heq ⟨0, by omega⟩
      simp only [w, Function.update_self, add_eq_left, Complex.ofReal_eq_zero] at h0
      linarith
    have hw_cl : w ∈ univ.pi fun j ↦ closedBall (c j) (R / 2) := fun j _ ↦ by
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj
        simp only [w, Function.update_self, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
          norm_real, Real.norm_of_nonneg hδ_pos.le]
        exact min_le_left _ _
      · simp only [w, Function.update_of_ne hj]; exact mem_closedBall_self hR2.le
    refine ⟨w, hsub_hull ⟨hw_cl, hw_ne⟩, ?_⟩
    rw [dist_comm, ← mem_ball, ball_pi c hε]
    intro j _
    by_cases hj : j = ⟨0, by omega⟩
    · subst hj
      simp only [w, Function.update_self, mem_ball, dist_eq_norm, add_sub_cancel_left,
        norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hε)
    · simp only [w, Function.update_of_ne hj]; exact mem_ball_self hε
  exact ⟨hKΩ, hKc, hsub_hull, hc_cl, fun hcΩ ↦ hcΩ.2 rfl⟩

/-- For `2 ≤ n`, `c : Fin n → ℂ`, and `0 < R`, the holomorphic hull of the torus
`∏ j, sphere (c j) (R / 2)` in the punctured polydisc `(∏ j, ball (c j) R) \ {c}` is not compact. -/
theorem not_isCompact_holomorphicHull_punctured_polydisc {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℂ)
    {R : ℝ} (hR : 0 < R) :
    ¬ IsCompact (holomorphicHull ((univ.pi fun j ↦ ball (c j) R) \ {c})
      (univ.pi fun j ↦ sphere (c j) (R / 2))) := by
  obtain ⟨_, _, _, hc_cl, hc_notΩ⟩ := punctured_polydisc_holomorphicHull hn c hR
  exact fun hcpct ↦ hc_notΩ (holomorphicHull_subset _ _ (hcpct.isClosed.closure_eq ▸ hc_cl))

/-- **Non-holomorphic convexity of punctured polydiscs (`2 ≤ n`).** For `c : Fin n → ℂ` and
`0 < R`, the punctured polydisc `(∏ j, ball (c j) R) \ {c}` is not holomorphically convex. -/
theorem not_isHolomorphicallyConvex_punctured_polydisc {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℂ)
    {R : ℝ} (hR : 0 < R) :
    ¬ IsHolomorphicallyConvex ((univ.pi fun j ↦ ball (c j) R) \ {c}) := by
  obtain ⟨hKΩ, hKc, _, _⟩ := punctured_polydisc_holomorphicHull hn c hR
  exact fun hconv ↦
    not_isCompact_holomorphicHull_punctured_polydisc hn c hR
      (isHolomorphicallyConvex_iff.mp hconv hKΩ hKc)

/-- Negative non-vacuity witness on `Fin n → ℂ` in complex dimension `2 ≤ n`: there exists a
nonempty open subset `Ω ⊆ Fin n → ℂ` that is **not** holomorphically convex. -/
theorem exists_isOpen_not_isHolomorphicallyConvex {n : ℕ} (hn : 2 ≤ n) :
    ∃ Ω : Set (Fin n → ℂ), IsOpen Ω ∧ Ω.Nonempty ∧ ¬ IsHolomorphicallyConvex Ω := by
  let Ω : Set (Fin n → ℂ) := (univ.pi fun _ : Fin n ↦ ball (0 : ℂ) 1) \ {0}
  have hopen : IsOpen Ω :=
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball).sdiff isClosed_singleton
  obtain ⟨hKΩ, _, _, _⟩ := punctured_polydisc_holomorphicHull hn 0 zero_lt_one
  exact ⟨Ω, hopen, ⟨fun _ ↦ (2⁻¹ : ℂ), hKΩ fun _ _ ↦ by simp⟩,
    not_isHolomorphicallyConvex_punctured_polydisc hn 0 zero_lt_one⟩

private lemma le_of_pow_le_mul_const {x M C : ℝ} (hM : 0 ≤ M)
    (h : ∀ k : ℕ, 1 ≤ k → x ^ k ≤ M ^ k * C) : x ≤ M := by
  by_cases hM0 : M = 0
  · subst hM0; simpa using h 1 le_rfl
  · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hM_pos).mpr hlt)).eventually_gt_atTop C)
    have hgt : C < (x / M) ^ max k 1 := hk (max k 1) (le_max_left _ _)
    rw [div_pow, lt_div_iff₀ (pow_pos hM_pos _), mul_comm] at hgt
    exact (h (max k 1) (le_max_right _ _)).not_gt hgt

private lemma lShaped_dual_radii {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (r' R' ρ : ℝ),
      0 < r' ∧ r' < r ∧ 0 < R' ∧ R' < R ∧ r < ρ ∧ ρ < Real.sqrt (r' * R') := by
  have hR : 0 < R := hr.trans hrR
  have hrR_pos : 0 < r * R := mul_pos hr hR
  have hsqrt_pos : 0 < Real.sqrt (r * R) := Real.sqrt_pos.mpr hrR_pos
  have hr_lt_sqrt : r < Real.sqrt (r * R) := by
    simpa only [Real.sqrt_sq hr.le] using Real.sqrt_lt_sqrt (sq_nonneg r) (by nlinarith)
  let ρ : ℝ := (r + Real.sqrt (r * R)) / 2
  have hρ_gt_r : r < ρ := by dsimp [ρ]; linarith
  have hρ_lt_sqrt : ρ < Real.sqrt (r * R) := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := hr.trans hρ_gt_r
  let t : ℝ := ρ / Real.sqrt (r * R)
  have ht_pos : 0 < t := div_pos hρ_pos hsqrt_pos
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hst_lt_one : Real.sqrt t < 1 := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_lt_sqrt ht_pos.le ((div_lt_one hsqrt_pos).mpr hρ_lt_sqrt)
  let r' : ℝ := Real.sqrt t * r
  let R' : ℝ := Real.sqrt t * R
  have hprod_eq : r' * R' = ρ * Real.sqrt (r * R) := by
    dsimp [r', R', t]
    calc
      Real.sqrt (ρ / Real.sqrt (r * R)) * r * (Real.sqrt (ρ / Real.sqrt (r * R)) * R)
          = Real.sqrt (ρ / Real.sqrt (r * R)) ^ 2 * (r * R) := by ring
      _ = (ρ / Real.sqrt (r * R)) * (Real.sqrt (r * R) ^ 2) := by
          rw [Real.sq_sqrt ht_pos.le, Real.sq_sqrt hrR_pos.le]
      _ = ρ * Real.sqrt (r * R) := by field_simp [hsqrt_pos.ne']
  have hρ_lt_ρ₀ : ρ < Real.sqrt (r' * R') := by
    simpa only [Real.sqrt_sq hρ_pos.le] using
      Real.sqrt_lt_sqrt (sq_nonneg ρ) (by rw [hprod_eq]; nlinarith)
  exact ⟨r', R', ρ, mul_pos hst_pos hr, mul_lt_of_lt_one_left hr hst_lt_one,
    mul_pos hst_pos hR, mul_lt_of_lt_one_left hR hst_lt_one, hρ_gt_r, hρ_lt_ρ₀⟩

/-- **Non-holomorphic convexity of Hartogs's L-shaped complete Reinhardt domain (`0 < r < R`).**
Proved via forced monomial extension of all positive integer powers `f^k` to
`logReinhardtHull (lShapedReinhardt r R)`, Cauchy estimates on a pair of dual tori, and $k$-th root
extraction as $k \to \infty$. -/
theorem not_isHolomorphicallyConvex_lShapedReinhardt {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ¬ IsHolomorphicallyConvex (lShapedReinhardt r R) := by
  set U := lShapedReinhardt r R
  obtain ⟨r', R', ρ, hr'_pos, hr'_lt_r, hR'_pos, hR'_lt_R, hρ_gt_r, hρ_lt_ρ₀⟩ :=
    lShaped_dual_radii hr hrR
  have hρ_pos : 0 < ρ := hr.trans hρ_gt_r
  let ρ₀ : ℝ := Real.sqrt (r' * R')
  have hρ₀_pos : 0 < ρ₀ := hρ_pos.trans hρ_lt_ρ₀
  let T₁ : Set (Fin 2 → ℂ) := univ.pi fun j ↦ sphere (0 : ℂ) (![R', r'] j)
  let T₂ : Set (Fin 2 → ℂ) := univ.pi fun j ↦ sphere (0 : ℂ) (![r', R'] j)
  let K : Set (Fin 2 → ℂ) := T₁ ∪ T₂
  have hD₁_sub_U : (univ.pi fun j ↦ closedBall (0 : ℂ) (![R', r'] j)) ⊆ U := fun z hz ↦
    mem_lShapedReinhardt_iff.mpr (Or.inl
      ⟨(mem_closedBall_zero_iff.mp (hz 0 trivial)).trans_lt hR'_lt_R,
       (mem_closedBall_zero_iff.mp (hz 1 trivial)).trans_lt hr'_lt_r⟩)
  have hD₂_sub_U : (univ.pi fun j ↦ closedBall (0 : ℂ) (![r', R'] j)) ⊆ U := fun z hz ↦
    mem_lShapedReinhardt_iff.mpr (Or.inr
      ⟨(mem_closedBall_zero_iff.mp (hz 0 trivial)).trans_lt hr'_lt_r,
       (mem_closedBall_zero_iff.mp (hz 1 trivial)).trans_lt hR'_lt_R⟩)
  have hKΩ : K ⊆ U := union_subset
    ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hD₁_sub_U)
    ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hD₂_sub_U)
  have hKc : IsCompact K :=
    (isCompact_univ_pi fun j ↦ isCompact_sphere 0 (![R', r'] j)).union
      (isCompact_univ_pi fun j ↦ isCompact_sphere 0 (![r', R'] j))
  have hK_ne : K.Nonempty :=
    ⟨fun j ↦ (![R', r'] j : ℂ), Or.inl fun j _ ↦ by
      fin_cases j <;> simp [Real.norm_of_nonneg hR'_pos.le, Real.norm_of_nonneg hr'_pos.le]⟩
  have hdiag_mem : ∀ s : ℝ, 0 ≤ s → s < r → (fun _ : Fin 2 ↦ (s : ℂ)) ∈ holomorphicHull U K := by
    intro s hs₀ hsr
    let zs : Fin 2 → ℂ := fun _ ↦ (s : ℂ)
    have hzs_U : zs ∈ U := by
      rw [mem_lShapedReinhardt_iff]; left
      simp only [zs, norm_real, Real.norm_of_nonneg hs₀]
      exact ⟨hsr.trans hrR, hsr⟩
    refine mem_holomorphicHull_iff.mpr ⟨hzs_U, fun f hf M hM ↦ ?_⟩
    obtain ⟨w₀, hw₀K⟩ := hK_ne
    have hM_nonneg : 0 ≤ M := (norm_nonneg (f w₀)).trans (hM w₀ hw₀K)
    have hHull_open : IsOpen (logReinhardtHull U) := isOpen_logReinhardtHull U
    have hHull_comp : IsCompleteReinhardt (logReinhardtHull U) :=
      isCompleteReinhardt_logReinhardtHull U
    have hU_sub_Hull : U ⊆ logReinhardtHull U :=
      subset_logReinhardtHull (isOpen_lShapedReinhardt r R)
        (isCompleteReinhardt_lShapedReinhardt r R).isReinhardt
    obtain ⟨F, hFd, hFf, -⟩ :=
      existsUnique_differentiableOn_logReinhardtHull_lShapedReinhardt hr hrR hf
    let C : ℝ := (1 - ρ / ρ₀)⁻¹ ^ 2
    have hpow_bound : ∀ k : ℕ, 1 ≤ k → ‖F zs‖ ^ k ≤ M ^ k * C := by
      intro k _
      let G : (Fin 2 → ℂ) → ℂ := fun z ↦ F z ^ k
      have hGd : DifferentiableOn ℂ G (logReinhardtHull U) := DifferentiableOn.fun_pow hFd k
      have hcauchy₁ (α : Fin 2 → ℕ) :
          ‖holomorphicTaylorCoeff G 0 α‖ ≤ M ^ k * (R'⁻¹ ^ α 0 * r'⁻¹ ^ α 1) := by
        have hraw := norm_holomorphicTaylorCoeff_le (c := 0) hHull_open hGd
          (fun j ↦ by fin_cases j <;> simp [hR'_pos, hr'_pos])
          (hD₁_sub_U.trans hU_sub_Hull)
          (fun ζ hζ ↦ by
            dsimp [G]; rw [hFf (hKΩ (Or.inl hζ)), norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hM ζ (Or.inl hζ)) k) α
        rwa [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hraw
      have hcauchy₂ (α : Fin 2 → ℕ) :
          ‖holomorphicTaylorCoeff G 0 α‖ ≤ M ^ k * (r'⁻¹ ^ α 0 * R'⁻¹ ^ α 1) := by
        have hraw := norm_holomorphicTaylorCoeff_le (c := 0) hHull_open hGd
          (fun j ↦ by fin_cases j <;> simp [hr'_pos, hR'_pos])
          (hD₂_sub_U.trans hU_sub_Hull)
          (fun ζ hζ ↦ by
            dsimp [G]; rw [hFf (hKΩ (Or.inr hζ)), norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hM ζ (Or.inr hζ)) k) α
        rwa [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hraw
      let w₀_pt : Fin 2 → ℂ := fun _ ↦ (ρ₀ : ℂ)
      have hw₀_norm (j : Fin 2) : ‖w₀_pt j‖ = ρ₀ := by
        dsimp [w₀_pt]; rw [norm_real, Real.norm_of_nonneg hρ₀_pos.le]
      have hterm_le (α : Fin 2 → ℕ) :
          ‖(∏ j : Fin 2, w₀_pt j ^ α j) • holomorphicTaylorCoeff G 0 α‖ ≤ M ^ k := by
        have hsq_coeff :
            (ρ₀ ^ (α 0 + α 1) * ‖holomorphicTaylorCoeff G 0 α‖) ^ 2 ≤ (M ^ k) ^ 2 := by
          have hmul := mul_le_mul (hcauchy₁ α) (hcauchy₂ α) (norm_nonneg _)
            (mul_nonneg (pow_nonneg hM_nonneg k) (by positivity))
          have hρ₀_sq : ρ₀ ^ 2 = r' * R' := Real.sq_sqrt (mul_pos hr'_pos hR'_pos).le
          calc
            (ρ₀ ^ (α 0 + α 1) * ‖holomorphicTaylorCoeff G 0 α‖) ^ 2
                = (ρ₀ ^ 2) ^ (α 0 + α 1) * ‖holomorphicTaylorCoeff G 0 α‖ ^ 2 := by ring
            _ ≤ (r' * R') ^ (α 0 + α 1) *
                ((M ^ k * (R'⁻¹ ^ α 0 * r'⁻¹ ^ α 1)) * (M ^ k * (r'⁻¹ ^ α 0 * R'⁻¹ ^ α 1))) := by
                  rw [hρ₀_sq, sq (‖holomorphicTaylorCoeff G 0 α‖)]
                  exact mul_le_mul_of_nonneg_left hmul (by positivity)
            _ = (M ^ k) ^ 2 * ((R' * R'⁻¹) ^ (α 0 + α 1) * (r' * r'⁻¹) ^ (α 0 + α 1)) := by
                  simp only [pow_add]; ring
            _ = (M ^ k) ^ 2 := by
                  rw [mul_inv_cancel₀ hR'_pos.ne', mul_inv_cancel₀ hr'_pos.ne']; ring
        have hnn : 0 ≤ ρ₀ ^ (α 0 + α 1) * ‖holomorphicTaylorCoeff G 0 α‖ := by positivity
        rw [norm_smul, norm_prod]
        simp only [norm_pow, hw₀_norm, Fin.prod_univ_two, ← pow_add]
        nlinarith [pow_nonneg hM_nonneg k]
      have hG_sum := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
        hHull_open hHull_comp hGd (hU_sub_Hull hzs_U)
      have hs_le_ρ (j : Fin 2) : ‖zs j‖ ≤ ρ := by
        simp only [zs, norm_real, Real.norm_of_nonneg hs₀]; exact (hsr.trans hρ_gt_r).le
      have hρ_lt_w₀ (j : Fin 2) : ρ < ‖w₀_pt j‖ := by rw [hw₀_norm j]; exact hρ_lt_ρ₀
      have hsum_zs := summable_norm_monomial_of_norm_smul_le hterm_le
        fun j ↦ (hs_le_ρ j).trans_lt (hρ_lt_w₀ j)
      have hsum_ρ := summable_prod_pow_mul_norm_of_norm_smul_le hterm_le
        (fun _ ↦ hρ_pos.le) hρ_lt_w₀
      calc
        ‖F zs‖ ^ k = ‖G zs‖ := by simp [G]
        _ = ‖∑' α : Fin 2 → ℕ, (∏ j, zs j ^ α j) • holomorphicTaylorCoeff G 0 α‖ := by
              rw [hG_sum.tsum_eq]
        _ ≤ ∑' α : Fin 2 → ℕ, ‖(∏ j, zs j ^ α j) • holomorphicTaylorCoeff G 0 α‖ :=
              norm_tsum_le_tsum_norm hsum_zs
        _ ≤ ∑' α : Fin 2 → ℕ, (∏ j : Fin 2, ρ ^ α j) * ‖holomorphicTaylorCoeff G 0 α‖ := by
              refine hsum_zs.tsum_le_tsum (fun α ↦ ?_) hsum_ρ
              simp only [norm_smul, norm_prod, norm_pow]
              exact mul_le_mul_of_nonneg_right
                (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun j _ ↦
                  pow_le_pow_left₀ (norm_nonneg _) (hs_le_ρ j) _)
                (norm_nonneg _)
        _ ≤ M ^ k * ∏ j : Fin 2, (1 - ρ / ‖w₀_pt j‖)⁻¹ :=
              tsum_prod_pow_mul_norm_le_of_norm_smul_le hterm_le (fun _ ↦ hρ_pos.le) hρ_lt_w₀
        _ = M ^ k * C := by simp [C, hw₀_norm, sq]
    simpa only [hFf hzs_U] using le_of_pow_le_mul_const hM_nonneg hpow_bound
  intro hconv
  have hcpct := isHolomorphicallyConvex_iff.mp hconv hKΩ hKc
  let zr : Fin 2 → ℂ := fun _ ↦ (r : ℂ)
  have hzr_cl : zr ∈ closure (holomorphicHull U K) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let s : ℝ := max 0 (r - ε / 2)
    have hsr : s < r := max_lt hr (by linarith)
    refine ⟨fun _ ↦ (s : ℂ), hdiag_mem s (le_max_left _ _) hsr, ?_⟩
    rw [dist_comm, ← mem_ball, ball_pi zr hε]
    intro _ _
    rw [mem_ball, dist_eq_norm]
    have hsub : (s : ℂ) - (r : ℂ) = ((s - r : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hsr), neg_sub]
    have hle : r - s ≤ ε / 2 := by dsimp [s]; linarith [le_max_right 0 (r - ε / 2)]
    linarith
  have hzr_notU : zr ∉ U := by
    rw [mem_lShapedReinhardt_iff]
    simp [zr, Real.norm_of_nonneg hr.le]
  exact hzr_notU (holomorphicHull_subset U K (hcpct.isClosed.closure_eq ▸ hzr_cl))

end Counterexamples

end Complex
