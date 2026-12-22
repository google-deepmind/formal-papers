module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Compact State Thickenings and Uniform `C^1` Coefficient Bounds for Diagonal Hyperbolic PDEs

Compact `ℓ^∞` state thickenings inside open state domains and uniform local `C^1` regularity,
spatial chain rules, and spatial/convex-state mean-value Lipschitz estimates for `n × n` diagonal
quasilinear hyperbolic systems
`∂_t u_i(t, x) + λ_i(t, x, u(t, x)) ∂_x u_i(t, x) = g_i(t, x, u(t, x))` (`i : Fin n`), proved
under standard Lean axioms.

## Main declarations

- `DiagonalHyperbolic.thickenedCompact`, `DiagonalHyperbolic.isCompact_thickenedCompact`,
  `DiagonalHyperbolic.exists_thickenedCompact_subset`: compact `ℓ^∞` state thickenings inside open
  state domains.
- `DiagonalHyperbolic.HasUniformDiagC1Bounds`,
  `DiagonalHyperbolic.HasUniformDiagC1Bounds.mono_slab`,
  `DiagonalHyperbolic.HasUniformDiagC1Bounds.mono_compact`,
  `DiagonalHyperbolic.HasUniformDiagC1Bounds.hasDerivAt_lam_comp`,
  `DiagonalHyperbolic.HasUniformDiagC1Bounds.hasDerivAt_g_comp`,
  `DiagonalHyperbolic.HasUniformDiagC1Bounds.abs_lam_sub_le_space`,
  `DiagonalHyperbolic.HasUniformDiagC1Bounds.abs_g_sub_le_space`,
  `DiagonalHyperbolic.HasUniformDiagC1Bounds.abs_lam_sub_le_state`,
  `DiagonalHyperbolic.HasUniformDiagC1Bounds.abs_g_sub_le_state`: uniform local `C^1` coefficient
  bounds, spatial chain rules, and spatial/convex-state mean-value Lipschitz estimates.

## References

* Yuusuke Sugiyama, *Global existence and Blow-up for the 1D damped compressible Euler equations
  with time and space dependent perturbation*, arXiv:2212.11072 (2022) (source licensed under
  CC0 1.0).
-/

public section
noncomputable section
namespace DiagonalHyperbolic

open Filter Function Metric Real Set Topology
open scoped ContDiff Topology

/-! ### 1. Compact State Thickenings -/

/-- Closed `ℓ^∞` state thickening `{w | ∃ z ∈ K₀, ‖w - z‖ ≤ ρ}` of `K₀ ⊆ Fin n → ℝ`. -/
def thickenedCompact {n : ℕ} (K₀ : Set (Fin n → ℝ)) (ρ : ℝ) : Set (Fin n → ℝ) :=
  {w | ∃ z ∈ K₀, ‖w - z‖ ≤ ρ}

/-- Defining equation for `thickenedCompact`. -/
theorem thickenedCompact_def {n : ℕ} (K₀ : Set (Fin n → ℝ)) (ρ : ℝ) :
    thickenedCompact K₀ ρ = {w | ∃ z ∈ K₀, ‖w - z‖ ≤ ρ} := by rfl

@[simp, grind =] theorem mem_thickenedCompact {n : ℕ} {K₀ : Set (Fin n → ℝ)} {ρ : ℝ}
    {w : Fin n → ℝ} : w ∈ thickenedCompact K₀ ρ ↔ ∃ z ∈ K₀, ‖w - z‖ ≤ ρ := by rfl

/-- When `0 ≤ ρ`, `K₀` is contained in `thickenedCompact K₀ ρ`. -/
theorem subset_thickenedCompact {n : ℕ} {K₀ : Set (Fin n → ℝ)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    K₀ ⊆ thickenedCompact K₀ ρ := fun z hz ↦ ⟨z, hz, by simpa using hρ⟩

/-- Every closed ball of radius `ρ` centered in `K₀` lies in `thickenedCompact K₀ ρ`. -/
theorem closedBall_subset_thickenedCompact {n : ℕ} {K₀ : Set (Fin n → ℝ)} {ρ : ℝ}
    {z : Fin n → ℝ} (hz : z ∈ K₀) : Metric.closedBall z ρ ⊆ thickenedCompact K₀ ρ := fun w hw ↦
  ⟨z, hz, by rwa [mem_closedBall, dist_eq_norm] at hw⟩

/-- Monotonicity of `thickenedCompact` in the radius `ρ`. -/
theorem thickenedCompact_mono_radius {n : ℕ} {K₀ : Set (Fin n → ℝ)} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    thickenedCompact K₀ ρ₁ ⊆ thickenedCompact K₀ ρ₂ := fun _ ⟨z, hz, hw⟩ ↦ ⟨z, hz, hw.trans hρ⟩

/-- Compactness of `thickenedCompact K₀ ρ` whenever `K₀` is compact. -/
theorem isCompact_thickenedCompact {n : ℕ} {K₀ : Set (Fin n → ℝ)} (hK₀ : IsCompact K₀) (ρ : ℝ) :
    IsCompact (thickenedCompact K₀ ρ) := by
  rcases lt_or_ge ρ 0 with hlt | hge
  · convert isCompact_empty; ext w
    simp only [mem_thickenedCompact, mem_empty_iff_false, iff_false]
    rintro ⟨z, _, hw⟩; linarith [norm_nonneg (w - z)]
  · have hEq : thickenedCompact K₀ ρ =
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 + p.2) '' (K₀ ×ˢ Metric.closedBall 0 ρ) := by
      ext w; simp only [mem_thickenedCompact, mem_image, mem_prod, mem_closedBall_zero_iff,
        Prod.exists]
      exact ⟨fun ⟨z, hz, hw⟩ ↦ ⟨z, w - z, ⟨hz, hw⟩, add_sub_cancel _ _⟩,
        fun ⟨z, v, ⟨hz, hv⟩, hw⟩ ↦ ⟨z, hz, by simpa [← hw] using hv⟩⟩
    rw [hEq]; exact (hK₀.prod (isCompact_closedBall 0 ρ)).image continuous_add

/-- Inside an open state set `U`, any compact `K₀ ⊆ U` admits a positive thickening in `U`. -/
theorem exists_thickenedCompact_subset {n : ℕ} {U K₀ : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hK₀ : IsCompact K₀) (hsub : K₀ ⊆ U) : ∃ ρ > 0, thickenedCompact K₀ ρ ⊆ U := by
  obtain ⟨δ, hδ, hthick⟩ := hK₀.exists_thickening_subset_open hU hsub
  refine ⟨δ / 2, half_pos hδ, fun w ⟨z, hz, hw⟩ ↦ hthick ?_⟩
  rw [mem_thickening_iff]; exact ⟨z, hz, by rw [dist_eq_norm]; linarith⟩

/-! ### 2. Uniform Local `C^1` Coefficient Bounds and Mean-Value Estimates -/

/-- Uniform local `C^1` regularity and quantitative bounds for `(lam, g)` on
`[t₀, Tmax] × ℝ × K` inside a state domain `U ⊆ Fin n → ℝ`. -/
def HasUniformDiagC1Bounds {n : ℕ} (U K : Set (Fin n → ℝ)) (t₀ Tmax : ℝ)
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ) : Prop :=
  (t₀ ≤ Tmax ∧ 0 ≤ Mlam ∧ 0 ≤ Llam_x ∧ 0 ≤ Llam_w ∧ 0 ≤ Mg ∧ 0 ≤ Lg_x ∧ 0 ≤ Lg_w) ∧
    ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam p.1 p.2.1 p.2.2) (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
    ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ g p.1 p.2.1 p.2.2) (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
    (∀ t ∈ Icc t₀ Tmax, ∀ i : Fin n,
      ContDiffOn ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦ lam t p.1 p.2 i) (univ ×ˢ U) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦ g t p.1 p.2 i) (univ ×ˢ U)) ∧
    (∀ i : Fin n,
      ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ deriv (fun y ↦ lam p.1 y p.2.2 i) p.2.1)
        (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
      ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ fderiv ℝ (fun z ↦ lam p.1 p.2.1 z i) p.2.2)
        (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
      ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ deriv (fun y ↦ g p.1 y p.2.2 i) p.2.1)
        (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
      ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ fderiv ℝ (fun z ↦ g p.1 p.2.1 z i) p.2.2)
        (Icc t₀ Tmax ×ˢ univ ×ˢ U)) ∧
    ∀ t ∈ Icc t₀ Tmax, ∀ x : ℝ, ∀ w ∈ K, ∀ i : Fin n,
      |lam t x w i| ≤ Mlam ∧ |deriv (fun y ↦ lam t y w i) x| ≤ Llam_x ∧
      ‖fderiv ℝ (fun z ↦ lam t x z i) w‖ ≤ Llam_w ∧ |g t x w i| ≤ Mg ∧
      |deriv (fun y ↦ g t y w i) x| ≤ Lg_x ∧ ‖fderiv ℝ (fun z ↦ g t x z i) w‖ ≤ Lg_w

/-- Defining equation for `HasUniformDiagC1Bounds`. -/
theorem hasUniformDiagC1Bounds_def {n : ℕ} (U K : Set (Fin n → ℝ)) (t₀ Tmax : ℝ)
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ) :
    HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w =
      ((t₀ ≤ Tmax ∧ 0 ≤ Mlam ∧ 0 ≤ Llam_x ∧ 0 ≤ Llam_w ∧ 0 ≤ Mg ∧ 0 ≤ Lg_x ∧ 0 ≤ Lg_w) ∧
        ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam p.1 p.2.1 p.2.2)
          (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
        ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ g p.1 p.2.1 p.2.2) (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
        (∀ t ∈ Icc t₀ Tmax, ∀ i : Fin n,
          ContDiffOn ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦ lam t p.1 p.2 i) (univ ×ˢ U) ∧
          ContDiffOn ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦ g t p.1 p.2 i) (univ ×ˢ U)) ∧
        (∀ i : Fin n,
          ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ deriv (fun y ↦ lam p.1 y p.2.2 i) p.2.1)
            (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
          ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ fderiv ℝ (fun z ↦ lam p.1 p.2.1 z i) p.2.2)
            (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
          ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ deriv (fun y ↦ g p.1 y p.2.2 i) p.2.1)
            (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
          ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ fderiv ℝ (fun z ↦ g p.1 p.2.1 z i) p.2.2)
            (Icc t₀ Tmax ×ˢ univ ×ˢ U)) ∧
        ∀ t ∈ Icc t₀ Tmax, ∀ x : ℝ, ∀ w ∈ K, ∀ i : Fin n,
          |lam t x w i| ≤ Mlam ∧ |deriv (fun y ↦ lam t y w i) x| ≤ Llam_x ∧
          ‖fderiv ℝ (fun z ↦ lam t x z i) w‖ ≤ Llam_w ∧ |g t x w i| ≤ Mg ∧
          |deriv (fun y ↦ g t y w i) x| ≤ Lg_x ∧ ‖fderiv ℝ (fun z ↦ g t x z i) w‖ ≤ Lg_w) := by rfl

@[simp, grind =] theorem hasUniformDiagC1Bounds_iff {n : ℕ} {U K : Set (Fin n → ℝ)}
    {t₀ Tmax : ℝ} {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ} :
    HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w ↔
      (t₀ ≤ Tmax ∧ 0 ≤ Mlam ∧ 0 ≤ Llam_x ∧ 0 ≤ Llam_w ∧ 0 ≤ Mg ∧ 0 ≤ Lg_x ∧ 0 ≤ Lg_w) ∧
        ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam p.1 p.2.1 p.2.2)
          (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
        ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ g p.1 p.2.1 p.2.2) (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
        (∀ t ∈ Icc t₀ Tmax, ∀ i : Fin n,
          ContDiffOn ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦ lam t p.1 p.2 i) (univ ×ˢ U) ∧
          ContDiffOn ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦ g t p.1 p.2 i) (univ ×ˢ U)) ∧
        (∀ i : Fin n,
          ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ deriv (fun y ↦ lam p.1 y p.2.2 i) p.2.1)
            (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
          ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ fderiv ℝ (fun z ↦ lam p.1 p.2.1 z i) p.2.2)
            (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
          ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ deriv (fun y ↦ g p.1 y p.2.2 i) p.2.1)
            (Icc t₀ Tmax ×ˢ univ ×ˢ U) ∧
          ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ fderiv ℝ (fun z ↦ g p.1 p.2.1 z i) p.2.2)
            (Icc t₀ Tmax ×ˢ univ ×ˢ U)) ∧
        ∀ t ∈ Icc t₀ Tmax, ∀ x : ℝ, ∀ w ∈ K, ∀ i : Fin n,
          |lam t x w i| ≤ Mlam ∧ |deriv (fun y ↦ lam t y w i) x| ≤ Llam_x ∧
          ‖fderiv ℝ (fun z ↦ lam t x z i) w‖ ≤ Llam_w ∧ |g t x w i| ≤ Mg ∧
          |deriv (fun y ↦ g t y w i) x| ≤ Lg_x ∧ ‖fderiv ℝ (fun z ↦ g t x z i) w‖ ≤ Lg_w := by rfl

section CoeffBoundsAPI
variable {n : ℕ} {U K K' : Set (Fin n → ℝ)} {t₀ Tmax s₀ s₁ : ℝ}
  {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ}

/-- Restriction of `HasUniformDiagC1Bounds` to a sub-slab `[s₀, s₁] ⊆ [t₀, Tmax]`. -/
theorem HasUniformDiagC1Bounds.mono_slab
    (hb : HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    (hs : s₀ ≤ s₁) (hsub : Icc s₀ s₁ ⊆ Icc t₀ Tmax) :
    HasUniformDiagC1Bounds U K s₀ s₁ lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w :=
  have hprod : Icc s₀ s₁ ×ˢ (univ : Set ℝ) ×ˢ U ⊆ Icc t₀ Tmax ×ˢ (univ : Set ℝ) ×ˢ U :=
    prod_mono_left hsub
  ⟨⟨hs, hb.1.2⟩, hb.2.1.mono hprod, hb.2.2.1.mono hprod, fun t ht i ↦ hb.2.2.2.1 t (hsub ht) i,
    fun i ↦ ⟨(hb.2.2.2.2.1 i).1.mono hprod, (hb.2.2.2.2.1 i).2.1.mono hprod,
      (hb.2.2.2.2.1 i).2.2.1.mono hprod, (hb.2.2.2.2.1 i).2.2.2.mono hprod⟩,
    fun t ht x w hw i ↦ hb.2.2.2.2.2 t (hsub ht) x w hw i⟩

/-- Restriction of `HasUniformDiagC1Bounds` to a smaller state set `K' ⊆ K`. -/
theorem HasUniformDiagC1Bounds.mono_compact
    (hb : HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w) (hK' : K' ⊆ K) :
    HasUniformDiagC1Bounds U K' t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w :=
  ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    fun t ht x w hw i ↦ hb.2.2.2.2.2 t ht x w (hK' hw) i⟩

private lemma hasFDerivAt_on_open_state {F : ℝ × (Fin n → ℝ) → ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F (univ ×ˢ U)) (x : ℝ) {w : Fin n → ℝ} (hw : w ∈ U) :
    HasFDerivAt F (fderiv ℝ F (x, w)) (x, w) :=
  ((hF.differentiableOn one_ne_zero (x, w) ⟨mem_univ x, hw⟩).differentiableAt
    ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ x, hw⟩)).hasFDerivAt

private lemma hasDerivAt_space_of_contDiffOn {F : ℝ → (Fin n → ℝ) → ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (univ ×ˢ U)) (x : ℝ)
    {w : Fin n → ℝ} (hw : w ∈ U) : HasDerivAt (fun y ↦ F y w) (deriv (fun y ↦ F y w) x) x := by
  have hd := (hasFDerivAt_on_open_state hU hF x hw).comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x w))
  exact hd.differentiableAt.hasDerivAt

private lemma hasFDerivAt_state_of_contDiffOn {F : ℝ → (Fin n → ℝ) → ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (univ ×ˢ U)) (x : ℝ)
    {w : Fin n → ℝ} (hw : w ∈ U) :
    HasFDerivAt (fun z ↦ F x z) (fderiv ℝ (fun z ↦ F x z) w) w := by
  have hd := (hasFDerivAt_on_open_state hU hF x hw).comp w
    ((hasFDerivAt_const x w).prodMk (hasFDerivAt_id w))
  exact hd.differentiableAt.hasFDerivAt

private lemma hasDerivAt_comp_state {F : ℝ → (Fin n → ℝ) → ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (univ ×ˢ U))
    {v : ℝ → (Fin n → ℝ)} {w' : Fin n → ℝ} {x : ℝ} (hv : v x ∈ U) (hp : HasDerivAt v w' x) :
    HasDerivAt (fun y ↦ F y (v y))
      (deriv (fun y ↦ F y (v x)) x + fderiv ℝ (fun z ↦ F x z) (v x) w') x := by
  let G : ℝ × (Fin n → ℝ) → ℝ := fun q ↦ F q.1 q.2
  have hdf := hasFDerivAt_on_open_state hU hF x hv
  have h1 := hdf.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (v x)))
  change HasDerivAt (fun y ↦ F y (v x)) (fderiv ℝ G (x, v x) (1, 0)) x at h1
  have h2 := hdf.comp (v x) ((hasFDerivAt_const x (v x)).prodMk (hasFDerivAt_id (v x)))
  change HasFDerivAt (fun z ↦ F x z) _ (v x) at h2
  have hchain := hdf.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk hp)
  change HasDerivAt (fun y ↦ F y (v y)) (fderiv ℝ G (x, v x) (1, w')) x at hchain
  convert hchain using 1
  rw [h1.deriv, h2.fderiv, ContinuousLinearMap.comp_apply,
    show ((1 : ℝ), w') = (1, 0) + (0, w') by simp, map_add]; rfl

/-- Spatial chain rule for `(y ↦ lam t y (v y) i)` along a differentiable state profile `v`. -/
theorem HasUniformDiagC1Bounds.hasDerivAt_lam_comp
    (hb : HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ Icc t₀ Tmax) {v : ℝ → (Fin n → ℝ)} {w' : Fin n → ℝ}
    {x : ℝ} (hv : v x ∈ U) (hp : HasDerivAt v w' x) (i : Fin n) :
    HasDerivAt (fun y ↦ lam t y (v y) i)
      (deriv (fun y ↦ lam t y (v x) i) x + fderiv ℝ (fun z ↦ lam t x z i) (v x) w') x :=
  hasDerivAt_comp_state (F := fun y z ↦ lam t y z i) hU (hb.2.2.2.1 t ht i).1 hv hp

/-- Spatial chain rule for `(y ↦ g t y (v y) i)` along a differentiable state profile `v`. -/
theorem HasUniformDiagC1Bounds.hasDerivAt_g_comp
    (hb : HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ Icc t₀ Tmax) {v : ℝ → (Fin n → ℝ)} {w' : Fin n → ℝ}
    {x : ℝ} (hv : v x ∈ U) (hp : HasDerivAt v w' x) (i : Fin n) :
    HasDerivAt (fun y ↦ g t y (v y) i)
      (deriv (fun y ↦ g t y (v x) i) x + fderiv ℝ (fun z ↦ g t x z i) (v x) w') x :=
  hasDerivAt_comp_state (F := fun y z ↦ g t y z i) hU (hb.2.2.2.1 t ht i).2 hv hp

/-- Spatial mean-value Lipschitz estimate for `lam` at any state `w ∈ K ⊆ U` (`IsOpen U`). -/
theorem HasUniformDiagC1Bounds.abs_lam_sub_le_space
    (hb : HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    (hU : IsOpen U) (hKU : K ⊆ U) {t : ℝ} (ht : t ∈ Icc t₀ Tmax) (x₁ x₂ : ℝ)
    {w : Fin n → ℝ} (hw : w ∈ K) (i : Fin n) :
    |lam t x₁ w i - lam t x₂ w i| ≤ Llam_x * |x₁ - x₂| := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (hasDerivAt_space_of_contDiffOn (F := fun y z ↦ lam t y z i) hU
      (hb.2.2.2.1 t ht i).1 y (hKU hw)).hasDerivWithinAt)
    (fun y _ ↦ by simpa only [Real.norm_eq_abs] using (hb.2.2.2.2.2 t ht y w hw i).2.1)
    (mem_univ x₂) (mem_univ x₁)

/-- Spatial mean-value Lipschitz estimate for `g` at any state `w ∈ K ⊆ U` (`IsOpen U`). -/
theorem HasUniformDiagC1Bounds.abs_g_sub_le_space
    (hb : HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    (hU : IsOpen U) (hKU : K ⊆ U) {t : ℝ} (ht : t ∈ Icc t₀ Tmax) (x₁ x₂ : ℝ)
    {w : Fin n → ℝ} (hw : w ∈ K) (i : Fin n) : |g t x₁ w i - g t x₂ w i| ≤ Lg_x * |x₁ - x₂| := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (hasDerivAt_space_of_contDiffOn (F := fun y z ↦ g t y z i) hU
      (hb.2.2.2.1 t ht i).2 y (hKU hw)).hasDerivWithinAt)
    (fun y _ ↦ by simpa only [Real.norm_eq_abs] using (hb.2.2.2.2.2 t ht y w hw i).2.2.2.2.1)
    (mem_univ x₂) (mem_univ x₁)

/-- Convex-set state mean-value Lipschitz estimate for `lam` on any convex `C ⊆ K` (`K ⊆ U`,
`IsOpen U`), avoiding any convexity assumption on `K` itself. -/
theorem HasUniformDiagC1Bounds.abs_lam_sub_le_state
    (hb : HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    (hU : IsOpen U) (hKU : K ⊆ U) {C : Set (Fin n → ℝ)} (hC_conv : Convex ℝ C) (hCK : C ⊆ K)
    {t : ℝ} (ht : t ∈ Icc t₀ Tmax) (x : ℝ) {w₁ w₂ : Fin n → ℝ} (hw₁ : w₁ ∈ C) (hw₂ : w₂ ∈ C)
    (i : Fin n) : |lam t x w₁ i - lam t x w₂ i| ≤ Llam_w * ‖w₁ - w₂‖ := by
  rw [← Real.norm_eq_abs]
  exact hC_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hasFDerivAt_state_of_contDiffOn (F := fun y z ↦ lam t y z i) hU
      (hb.2.2.2.1 t ht i).1 x (hKU (hCK hz))).hasFDerivWithinAt)
    (fun z hz ↦ (hb.2.2.2.2.2 t ht x z (hCK hz) i).2.2.1) hw₂ hw₁

/-- Convex-set state mean-value Lipschitz estimate for `g` on any convex `C ⊆ K` (`K ⊆ U`,
`IsOpen U`), avoiding any convexity assumption on `K` itself. -/
theorem HasUniformDiagC1Bounds.abs_g_sub_le_state
    (hb : HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    (hU : IsOpen U) (hKU : K ⊆ U) {C : Set (Fin n → ℝ)} (hC_conv : Convex ℝ C) (hCK : C ⊆ K)
    {t : ℝ} (ht : t ∈ Icc t₀ Tmax) (x : ℝ) {w₁ w₂ : Fin n → ℝ} (hw₁ : w₁ ∈ C) (hw₂ : w₂ ∈ C)
    (i : Fin n) : |g t x w₁ i - g t x w₂ i| ≤ Lg_w * ‖w₁ - w₂‖ := by
  rw [← Real.norm_eq_abs]
  exact hC_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hasFDerivAt_state_of_contDiffOn (F := fun y z ↦ g t y z i) hU
      (hb.2.2.2.1 t ht i).2 x (hKU (hCK hz))).hasFDerivWithinAt)
    (fun z hz ↦ (hb.2.2.2.2.2 t ht x z (hCK hz) i).2.2.2.2.2) hw₂ hw₁
end CoeffBoundsAPI

end DiagonalHyperbolic
