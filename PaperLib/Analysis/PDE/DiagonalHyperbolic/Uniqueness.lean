module

public import PaperLib.Analysis.PDE.DiagonalHyperbolic.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Domain-of-Dependence, Trapped-Family, and Global Slab Uniqueness for Diagonal Hyperbolic PDEs

Uniqueness theory under standard Lean axioms for classical solutions of `n × n` diagonal
quasilinear hyperbolic systems
`∂_t u_i(t, x) + λ_i(t, x, u(t, x)) ∂_x u_i(t, x) = g_i(t, x, u(t, x))` (`i : Fin n`),
via characteristic Duhamel transport and iterated Volterra factorial bounds.

## Main declarations

- `DiagonalHyperbolic.trapezoidCone`, `DiagonalHyperbolic.isClosed_trapezoidCone`,
  `DiagonalHyperbolic.isCompact_trapezoidCone`, `DiagonalHyperbolic.abs_diagCharFlow_sub_le`,
  `DiagonalHyperbolic.diagCharFlow_mem_trapezoidCone`: trapezoidal backward domain-of-dependence
  cones, compactness, and finite-speed characteristic trapping.
- `DiagonalHyperbolic.eq_on_backwardTrapped`: uniqueness on general backward-characteristic
  trapped spatial families `t ↦ Ω t` via measurable-supremum-free Volterra factorial estimates.
- `DiagonalHyperbolic.eq_on_trapezoidCone`, `DiagonalHyperbolic.eq_on_spaceTimeSlab`,
  `DiagonalHyperbolic.eq_on_spaceTimeSlab_of_compactLip`,
  `DiagonalHyperbolic.exists_compactLip_of_fderiv_continuousOn`,
  `DiagonalHyperbolic.eq_on_spaceTimeSlab_of_fderiv_continuousOn`: local trapezoidal cone
  uniqueness and unconditional global slab uniqueness without global boundedness or compact
  enclosure assumptions on the comparison solution.
- `DiagonalHyperbolic.isClassicalDiagSolOn_const`, `DiagonalHyperbolic.exteriorConeField`,
  `DiagonalHyperbolic.isClassicalDiagSolOn_exteriorConeField`,
  `DiagonalHyperbolic.exteriorConeField_eq_zero_on_trapezoidCone`,
  `DiagonalHyperbolic.exists_exteriorConeField_ne_zero_in_trapezoidCone`,
  `DiagonalHyperbolic.exists_dampedTransportWitness_ne_zero_in_trapezoidCone`: smooth transport
  fields establishing non-vacuity and exact sharpness of the trapezoidal base radius.

## References

* Yuusuke Sugiyama, *Global existence and Blow-up for the 1D damped compressible Euler equations
  with time and space dependent perturbation*, arXiv:2212.11072 (2022) (source licensed under
  CC0 1.0).
-/

public section
noncomputable section
namespace DiagonalHyperbolic

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff Interval NNReal

/-! ### 1. Trapezoidal Domain-of-Dependence Cones and Characteristic Trapping -/

section TrapezoidCone

/-- Trapezoidal backward domain-of-dependence cone
`{(t, x) ∈ spaceTimeSlab t₀ t₁ | |x| ≤ R + M * (t₁ - t)}` on `[t₀, t₁]`. -/
def trapezoidCone (t₀ t₁ M R : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ spaceTimeSlab t₀ t₁ | |p.2| ≤ R + M * (t₁ - p.1)}

/-- Defining equation for `trapezoidCone`. -/
theorem trapezoidCone_def (t₀ t₁ M R : ℝ) :
    trapezoidCone t₀ t₁ M R = {p ∈ spaceTimeSlab t₀ t₁ | |p.2| ≤ R + M * (t₁ - p.1)} := by rfl

@[simp, grind =] theorem mem_trapezoidCone {t₀ t₁ M R : ℝ} {p : ℝ × ℝ} :
    p ∈ trapezoidCone t₀ t₁ M R ↔ t₀ ≤ p.1 ∧ p.1 ≤ t₁ ∧ |p.2| ≤ R + M * (t₁ - p.1) := by
  simp [trapezoidCone, and_assoc]

/-- Every point of `trapezoidCone t₀ t₁ M R` lies in `spaceTimeSlab t₀ t₁`. -/
theorem trapezoidCone_subset_spaceTimeSlab (t₀ t₁ M R : ℝ) :
    trapezoidCone t₀ t₁ M R ⊆ spaceTimeSlab t₀ t₁ := sep_subset _ _

/-- Monotonicity of `trapezoidCone` in the propagation speed `M` and top radius `R`. -/
theorem trapezoidCone_mono {t₀ t₁ M₁ M₂ R₁ R₂ : ℝ} (hM : M₁ ≤ M₂) (hR : R₁ ≤ R₂) :
    trapezoidCone t₀ t₁ M₁ R₁ ⊆ trapezoidCone t₀ t₁ M₂ R₂ := fun p hp ↦ by
  obtain ⟨ht₀, ht₁, hx⟩ := mem_trapezoidCone.mp hp
  exact mem_trapezoidCone.mpr ⟨ht₀, ht₁, hx.trans (add_le_add hR
    (mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr ht₁)))⟩

/-- Inclusion of `trapezoidCone t₀ t₁ M R` (`0 ≤ M`) into the compact rectangle
`Icc t₀ t₁ ×ˢ Icc (-(R + M * (t₁ - t₀))) (R + M * (t₁ - t₀))`. -/
theorem trapezoidCone_subset_prod_Icc {t₀ t₁ M R : ℝ} (hM : 0 ≤ M) :
    trapezoidCone t₀ t₁ M R ⊆
      Icc t₀ t₁ ×ˢ Icc (-(R + M * (t₁ - t₀))) (R + M * (t₁ - t₀)) := fun p hp ↦ by
  obtain ⟨ht₀, ht₁, hx⟩ := mem_trapezoidCone.mp hp
  exact ⟨⟨ht₀, ht₁⟩, abs_le.mp (hx.trans (by nlinarith))⟩

/-- `trapezoidCone t₀ t₁ M R` is closed in `ℝ × ℝ`. -/
theorem isClosed_trapezoidCone (t₀ t₁ M R : ℝ) : IsClosed (trapezoidCone t₀ t₁ M R) := by
  rw [trapezoidCone_def, spaceTimeSlab_def]
  exact (isClosed_Icc.prod isClosed_univ).inter
    (isClosed_le continuous_snd.abs
      (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_fst))))

/-- `trapezoidCone t₀ t₁ M R` is compact in `ℝ × ℝ`. -/
theorem isCompact_trapezoidCone (t₀ t₁ M R : ℝ) : IsCompact (trapezoidCone t₀ t₁ M R) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_trapezoidCone t₀ t₁ M R)
    ((trapezoidCone_mono (le_abs_self M) le_rfl).trans
      (trapezoidCone_subset_prod_Icc (abs_nonneg M)))

/-- Finite-speed-of-propagation bound for `diagCharFlow`: if `|λ_i(s, y, u(s, y))| ≤ M` on
`spaceTimeSlab t₀ t₁`, then `|diagCharFlow lam u i t₀ t₁ t x τ - x| ≤ M * |τ - t|` for all
`t, τ ∈ Icc t₀ t₁` and `x : ℝ`. -/
theorem abs_diagCharFlow_sub_le {n : ℕ} {lam : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {u : ℝ → ℝ → (Fin n → ℝ)} {i : Fin n} {t₀ t₁ K M t τ : ℝ} (ht : t ∈ Icc t₀ t₁)
    (hτ : τ ∈ Icc t₀ t₁)
    (hcont : ContinuousOn (uncurry fun σ y ↦ lam σ y (u σ y) i) (spaceTimeSlab t₀ t₁))
    (hlip : ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      |lam s y₁ (u s y₁) i - lam s y₂ (u s y₂) i| ≤ K * |y₁ - y₂|)
    (hbound : ∀ s ∈ Icc t₀ t₁, ∀ y : ℝ, |lam s y (u s y) i| ≤ M) (x : ℝ) :
    |diagCharFlow lam u i t₀ t₁ t x τ - x| ≤ M * |τ - t| := by
  have hcont' : ContinuousOn (uncurry fun σ y ↦ lam σ y (u σ y) i) (Icc t₀ t₁ ×ˢ univ) := by
    rwa [← spaceTimeSlab_def]
  have hlip' : ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      ‖lam s y₁ (u s y₁) i - lam s y₂ (u s y₂) i‖ ≤ K * ‖y₁ - y₂‖ :=
    fun s hs y₁ y₂ ↦ by simpa only [Real.norm_eq_abs] using hlip s hs y₁ y₂
  let Φ : ℝ → ℝ := ODE.nonautFlow (fun σ y ↦ lam σ y (u σ y) i) t₀ t₁ t x
  have hsub : diagCharFlow lam u i t₀ t₁ t x τ - x =
      ∫ s in t..τ, lam s (Φ s) (u s (Φ s)) i := by
    rw [diagCharFlow_def, ODE.nonautFlow_eq_integral ht hcont' hlip' x hτ, add_sub_cancel_left]
  rw [hsub, ← Real.norm_eq_abs]
  rcases le_total t τ with hle | hle
  · have hint : ‖∫ s in t..τ, lam s (Φ s) (u s (Φ s)) i‖ ≤ ∫ _ in t..τ, M :=
      intervalIntegral.norm_integral_le_of_norm_le hle
        (Eventually.of_forall fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hbound s ⟨ht.1.trans hs.1.le, hs.2.trans hτ.2⟩ (Φ s))
        intervalIntegrable_const
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (τ - t) M,
      abs_of_nonneg (sub_nonneg.mpr hle)] using hint
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hint : ‖∫ s in τ..t, lam s (Φ s) (u s (Φ s)) i‖ ≤ ∫ _ in τ..t, M :=
      intervalIntegral.norm_integral_le_of_norm_le hle
        (Eventually.of_forall fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hbound s ⟨hτ.1.trans hs.1.le, hs.2.trans ht.2⟩ (Φ s))
        intervalIntegrable_const
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - τ) M,
      abs_sub_comm τ t, abs_of_nonneg (sub_nonneg.mpr hle)] using hint

/-- Backward-characteristic invariance of `trapezoidCone`: if `(t, x) ∈ trapezoidCone t₀ t₁ M R`
and `σ ∈ Icc t₀ t`, then `(σ, diagCharFlow lam u i t₀ t₁ t x σ) ∈ trapezoidCone t₀ t₁ M R`. -/
theorem diagCharFlow_mem_trapezoidCone {n : ℕ} {lam : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {u : ℝ → ℝ → (Fin n → ℝ)} {i : Fin n} {t₀ t₁ K M R t x σ : ℝ}
    (hp : (t, x) ∈ trapezoidCone t₀ t₁ M R) (hσ : σ ∈ Icc t₀ t)
    (hcont : ContinuousOn (uncurry fun s y ↦ lam s y (u s y) i) (spaceTimeSlab t₀ t₁))
    (hlip : ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      |lam s y₁ (u s y₁) i - lam s y₂ (u s y₂) i| ≤ K * |y₁ - y₂|)
    (hbound : ∀ s ∈ Icc t₀ t₁, ∀ y : ℝ, |lam s y (u s y) i| ≤ M) :
    (σ, diagCharFlow lam u i t₀ t₁ t x σ) ∈ trapezoidCone t₀ t₁ M R := by
  obtain ⟨ht₀, ht₁, hx⟩ : t₀ ≤ t ∧ t ≤ t₁ ∧ |x| ≤ R + M * (t₁ - t) := mem_trapezoidCone.mp hp
  have hdisp := abs_diagCharFlow_sub_le ⟨ht₀, ht₁⟩ ⟨hσ.1, hσ.2.trans ht₁⟩ hcont hlip hbound x
  rw [abs_sub_comm σ t, abs_of_nonneg (sub_nonneg.mpr hσ.2)] at hdisp
  refine mem_trapezoidCone.mpr ⟨hσ.1, hσ.2.trans ht₁, ?_⟩
  have htri : |diagCharFlow lam u i t₀ t₁ t x σ| ≤
      |diagCharFlow lam u i t₀ t₁ t x σ - x| + |x| := by
    simpa only [sub_add_cancel] using abs_add_le (diagCharFlow lam u i t₀ t₁ t x σ - x) x
  linarith

end TrapezoidCone

/-! ### 2. Backward-Characteristic Trapped Family Uniqueness -/

section SlabHelpers

private lemma uniqueDiffOn_spaceTimeSlab {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    UniqueDiffOn ℝ (spaceTimeSlab t₀ t₁) := by
  rw [spaceTimeSlab_def]; exact (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ

private lemma contDiffOn_coord {n : ℕ} {u : ℝ → ℝ → (Fin n → ℝ)} {t₀ t₁ : ℝ}
    (hu : ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁)) (i : Fin n) :
    ContDiffOn ℝ 1 (uncurry fun t x ↦ u t x i) (spaceTimeSlab t₀ t₁) :=
  ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp_contDiffOn hu).congr fun _ _ ↦ rfl

private lemma continuousOn_deriv_space_of_contDiffOn {F : ℝ → ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht₀₁ : t₀ < t₁) (hF : ContDiffOn ℝ 1 (uncurry F) (spaceTimeSlab t₀ t₁)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F p.1 y) p.2) (spaceTimeSlab t₀ t₁) := by
  refine ((hF.continuousOn_fderivWithin (uniqueDiffOn_spaceTimeSlab ht₀₁) le_rfl).clm_apply
    (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hdf := (hF.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hp1 : t₀ ≤ p.1 ∧ p.1 ≤ t₁ := mem_spaceTimeSlab.mp hp
  have hmap : MapsTo (fun y ↦ (p.1, y)) univ (spaceTimeSlab t₀ t₁) :=
    fun y _ ↦ mem_spaceTimeSlab.mpr hp1
  have hslice := hdf.comp_hasDerivWithinAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).hasDerivWithinAt hmap
  change HasDerivWithinAt (fun y ↦ F p.1 y) _ univ p.2 at hslice
  exact (hasDerivWithinAt_univ.mp hslice).deriv

private lemma continuousOn_comp_sol {n : ℕ} {U : Set (Fin n → ℝ)} {t₀ t₁ : ℝ}
    {u : ℝ → ℝ → (Fin n → ℝ)} (hc1 : ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁))
    (hmem : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ U)
    {F : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {i : Fin n}
    (hF : ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ F p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U)) :
    ContinuousOn (uncurry fun t x ↦ F t x (u t x) i) (spaceTimeSlab t₀ t₁) :=
  (hF.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk hc1.continuousOn))
    fun p hp ↦ ⟨mem_spaceTimeSlab.mp hp, mem_univ p.2,
      hmem p.1 (mem_spaceTimeSlab.mp hp) p.2⟩).congr fun _ _ ↦ rfl

private lemma integral_factorial_step (B L t₀ t : ℝ) (m : ℕ) :
    ∫ σ in t₀..t, L * (B * (L * (σ - t₀)) ^ m / (m.factorial : ℝ)) =
      B * (L * (t - t₀)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  let prim : ℝ → ℝ := fun r ↦ B * (L * (r - t₀)) ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hderiv : ∀ σ : ℝ,
      HasDerivAt prim (L * (B * (L * (σ - t₀)) ^ m / (m.factorial : ℝ))) σ := fun σ ↦ by
    have hlin : HasDerivAt (fun r ↦ L * (r - t₀)) L σ := by
      simpa using ((hasDerivAt_id σ).sub_const t₀).const_mul L
    have hpow := (hlin.pow (m + 1)).const_mul B |>.div_const ((m + 1).factorial : ℝ)
    change HasDerivAt prim _ σ at hpow
    refine hpow.congr_deriv ?_
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Nat.factorial_succ, Nat.cast_mul]
    simp only [Nat.add_sub_cancel]
    field_simp
  have hint : IntervalIntegrable
      (fun σ ↦ L * (B * (L * (σ - t₀)) ^ m / (m.factorial : ℝ))) volume t₀ t :=
    (by fun_prop : Continuous _).intervalIntegrable t₀ t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hderiv σ) hint]
  simp [prim, zero_pow (Nat.succ_ne_zero m)]

end SlabHelpers

section UniquenessTheorems

variable {n : ℕ} {U : Set (Fin n → ℝ)} {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {u₀ u₀₁ u₀₂ : ℝ → (Fin n → ℝ)} {t₀ t₁ K₁ Mlam Llam Lg Mx R : ℝ}
  {u₁ u₂ : ℝ → ℝ → (Fin n → ℝ)}

/-- **Backward-characteristic trapped family uniqueness**: if `Ω : ℝ → Set ℝ` is invariant under
backward characteristics of `(t, x) ↦ λ_i(t, x, u₁(t, x))` on `[t₀, t₁]`, `u₁ - u₂` is uniformly
bounded on `{(t, x) | t ∈ [t₀, t₁], x ∈ Ω t}`, `λ` and `g` satisfy pointwise Lipschitz bounds
between `u₁` and `u₂` on `Ω`, `∂_x u₂` is bounded on `Ω`, and `u₀₁ = u₀₂` on `Ω t₀`, then
`u₁ t x = u₂ t x` for all `t ∈ [t₀, t₁]` and `x ∈ Ω t`. -/
theorem eq_on_backwardTrapped (hu₁ : IsClassicalDiagSolOn U lam g u₀₁ t₀ t₁ u₁)
    (hu₂ : IsClassicalDiagSolOn U lam g u₀₂ t₀ t₁ u₂)
    (hlam_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hg_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ g p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hlam_lip₁ : ∀ i, ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      |lam s y₁ (u₁ s y₁) i - lam s y₂ (u₁ s y₂) i| ≤ K₁ * |y₁ - y₂|)
    {Ω : ℝ → Set ℝ}
    (h_bdd : ∃ B ≥ 0, ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Ω t, ‖u₁ t x - u₂ t x‖ ≤ B)
    (h_trap : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Ω t, ∀ σ ∈ Icc t₀ t, ∀ i : Fin n,
      diagCharFlow lam u₁ i t₀ t₁ t x σ ∈ Ω σ)
    (h_lip_lam : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Ω t, ∀ i : Fin n,
      |lam t x (u₁ t x) i - lam t x (u₂ t x) i| ≤ Llam * ‖u₁ t x - u₂ t x‖)
    (h_lip_g : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Ω t, ∀ i : Fin n,
      |g t x (u₁ t x) i - g t x (u₂ t x) i| ≤ Lg * ‖u₁ t x - u₂ t x‖)
    (h_dx₂ : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Ω t, ∀ i : Fin n, |deriv (fun y ↦ u₂ t y i) x| ≤ Mx)
    (h_init : ∀ x ∈ Ω t₀, u₀₁ x = u₀₂ x) :
    ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Ω t, u₁ t x = u₂ t x := by
  rcases eq_or_lt_of_le hu₁.le with rfl | ht₀₁
  · intro t ht x hx
    obtain rfl : t = t₀ := le_antisymm ht.2 ht.1
    rw [hu₁.init x, hu₂.init x, h_init x hx]
  let w : ℝ → ℝ → (Fin n → ℝ) := fun t x ↦ u₁ t x - u₂ t x
  let lamW : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun t x _ ↦ lam t x (u₁ t x)
  let gW : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun t x _ i ↦
    (g t x (u₁ t x) i - g t x (u₂ t x) i) -
      (lam t x (u₁ t x) i - lam t x (u₂ t x) i) * deriv (fun y ↦ u₂ t y i) x
  have hw_sol : IsClassicalDiagSolOn univ lamW gW (u₀₁ - u₀₂) t₀ t₁ w := by
    rw [isClassicalDiagSolOn_iff]
    refine ⟨ht₀₁.le, hu₁.contDiffOn.sub hu₂.contDiffOn, fun _ _ _ ↦ mem_univ _,
      fun x ↦ by simp [w, hu₁.init x, hu₂.init x], fun t ht x i ↦ ?_⟩
    obtain ⟨qt₁, qx₁, hqt₁, hqx₁, hpde₁⟩ := (isClassicalDiagSolOn_iff.mp hu₁).2.2.2.2 t ht x i
    obtain ⟨qt₂, qx₂, hqt₂, hqx₂, hpde₂⟩ := (isClassicalDiagSolOn_iff.mp hu₂).2.2.2.2 t ht x i
    refine ⟨qt₁ - qt₂, qx₁ - qx₂, hqt₁.sub hqt₂, hqx₁.sub hqx₂, ?_⟩
    dsimp only [lamW, gW]
    rw [hqx₂.deriv]
    linarith
  have hproj_maps : MapsTo (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ (p.1, p.2.1))
      (Icc t₀ t₁ ×ˢ univ ×ˢ (univ : Set (Fin n → ℝ))) (spaceTimeSlab t₀ t₁) :=
    fun p hp ↦ mem_spaceTimeSlab.mpr hp.1
  have hproj_cont : ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ (p.1, p.2.1))
      (Icc t₀ t₁ ×ˢ univ ×ˢ (univ : Set (Fin n → ℝ))) :=
    continuousOn_fst.prodMk (continuous_fst.comp continuous_snd).continuousOn
  have hlamW_cont (i : Fin n) :
      ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lamW p.1 p.2.1 p.2.2 i)
        (Icc t₀ t₁ ×ˢ univ ×ˢ (univ : Set (Fin n → ℝ))) :=
    ((continuousOn_comp_sol hu₁.contDiffOn (fun t ht x ↦ hu₁.mem_domain ht x)
      (hlam_cont i)).comp hproj_cont hproj_maps).congr fun _ _ ↦ rfl
  have hgW_cont (i : Fin n) :
      ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ gW p.1 p.2.1 p.2.2 i)
        (Icc t₀ t₁ ×ˢ univ ×ˢ (univ : Set (Fin n → ℝ))) := by
    have hg₁ := continuousOn_comp_sol hu₁.contDiffOn (fun t ht x ↦ hu₁.mem_domain ht x) (hg_cont i)
    have hg₂ := continuousOn_comp_sol hu₂.contDiffOn (fun t ht x ↦ hu₂.mem_domain ht x) (hg_cont i)
    have hl₁ := continuousOn_comp_sol hu₁.contDiffOn
      (fun t ht x ↦ hu₁.mem_domain ht x) (hlam_cont i)
    have hl₂ := continuousOn_comp_sol hu₂.contDiffOn
      (fun t ht x ↦ hu₂.mem_domain ht x) (hlam_cont i)
    have hdx := continuousOn_deriv_space_of_contDiffOn ht₀₁ (contDiffOn_coord hu₂.contDiffOn i)
    exact (((hg₁.sub hg₂).sub ((hl₁.sub hl₂).mul hdx)).comp hproj_cont hproj_maps).congr
      fun _ _ ↦ rfl
  have hflow_eq (i : Fin n) (t x σ : ℝ) :
      diagCharFlow lamW w i t₀ t₁ t x σ = diagCharFlow lam u₁ i t₀ t₁ t x σ :=
    (diagCharFlow_def lamW w i t₀ t₁ t x σ).trans (diagCharFlow_def lam u₁ i t₀ t₁ t x σ).symm
  have hw_duhamel (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : ℝ) (hx : x ∈ Ω t) (i : Fin n) :
      w t x i = ∫ σ in t₀..t,
        gW σ (diagCharFlow lam u₁ i t₀ t₁ t x σ) 0 i := by
    have hdu := hw_sol.eq_u₀_add_charIntegral i (hlamW_cont i) (hgW_cont i) (hlam_lip₁ i) ht x
    have hinit0 : (u₀₁ - u₀₂) (diagCharFlow lam u₁ i t₀ t₁ t x t₀) i = 0 := by
      simp [h_init _ (h_trap t ht x hx t₀ ⟨le_rfl, ht.1⟩ i)]
    simp only [hflow_eq] at hdu
    rw [hdu, hinit0, zero_add]
  set Llam' : ℝ := max 0 Llam
  set Lg' : ℝ := max 0 Lg
  set Mx' : ℝ := max 0 Mx
  set L : ℝ := Lg' + Llam' * Mx'
  have hL0 : 0 ≤ L := by positivity
  have hgW_bound (s : ℝ) (hs : s ∈ Icc t₀ t₁) (y : ℝ) (hy : y ∈ Ω s) (i : Fin n) :
      ‖gW s y 0 i‖ ≤ L * ‖w s y‖ := by
    rw [Real.norm_eq_abs]
    have h1 : |g s y (u₁ s y) i - g s y (u₂ s y) i| ≤ Lg' * ‖w s y‖ :=
      (h_lip_g s hs y hy i).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 Lg) (norm_nonneg _))
    have h2 : |lam s y (u₁ s y) i - lam s y (u₂ s y) i| ≤ Llam' * ‖w s y‖ :=
      (h_lip_lam s hs y hy i).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 Llam) (norm_nonneg _))
    have h3 : |deriv (fun z ↦ u₂ s z i) y| ≤ Mx' := (h_dx₂ s hs y hy i).trans (le_max_right 0 Mx)
    calc |gW s y 0 i|
      _ ≤ |g s y (u₁ s y) i - g s y (u₂ s y) i| +
            |lam s y (u₁ s y) i - lam s y (u₂ s y) i| * |deriv (fun z ↦ u₂ s z i) y| := by
          dsimp only [gW]; rw [← abs_mul]; exact abs_sub _ _
      _ ≤ Lg' * ‖w s y‖ + (Llam' * ‖w s y‖) * Mx' :=
          add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) (by positivity))
      _ = L * ‖w s y‖ := by ring
  obtain ⟨B, hB0, hB⟩ := h_bdd
  have h_iter : ∀ m : ℕ, ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Ω t,
      ‖w t x‖ ≤ B * (L * (t - t₀)) ^ m / (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro t ht x hx
      simpa using hB t ht x hx
    | succ m ih =>
      intro t ht x hx
      have h_nonneg : 0 ≤ B * (L * (t - t₀)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        have ht0 : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
        positivity
      refine (pi_norm_le_iff_of_nonneg h_nonneg).mpr fun i ↦ ?_
      rw [hw_duhamel t ht x hx i, ← integral_factorial_step B L t₀ t m]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun σ hσ ↦ ?_)
        ((by fun_prop : Continuous _).intervalIntegrable t₀ t)
      have hσ_slab : σ ∈ Icc t₀ t₁ := ⟨hσ.1.le, hσ.2.trans ht.2⟩
      have hΦ_mem : diagCharFlow lam u₁ i t₀ t₁ t x σ ∈ Ω σ :=
        h_trap t ht x hx σ ⟨hσ.1.le, hσ.2⟩ i
      exact (hgW_bound σ hσ_slab _ hΦ_mem i).trans
        (mul_le_mul_of_nonneg_left (ih σ hσ_slab _ hΦ_mem) hL0)
  intro t ht x hx
  have h_lim : Tendsto (fun m : ℕ ↦ B * (L * (t - t₀)) ^ m / (m.factorial : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop (L * (t - t₀))).const_mul B
  have hw0 : ‖w t x‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds h_lim fun m ↦ h_iter m t ht x hx
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hw0)

/-! ### 3. Trapezoidal Domain-of-Dependence and Global Slab Uniqueness -/

/-- **Trapezoidal domain-of-dependence uniqueness**: if `|λ_i(t, x, u₁(t, x))| ≤ Mlam` on
`spaceTimeSlab t₀ t₁`, `λ` and `g` satisfy Lipschitz bounds between `u₁` and `u₂` on
`trapezoidCone t₀ t₁ Mlam R`, and `u₀₁ x = u₀₂ x` for `|x| ≤ R + Mlam * (t₁ - t₀)`, then
`u₁ t x = u₂ t x` for all `(t, x) ∈ trapezoidCone t₀ t₁ Mlam R` (without global boundedness
assumptions on `u₁`, `u₂`, or `∂_x u₂`). -/
theorem eq_on_trapezoidCone (hu₁ : IsClassicalDiagSolOn U lam g u₀₁ t₀ t₁ u₁)
    (hu₂ : IsClassicalDiagSolOn U lam g u₀₂ t₀ t₁ u₂)
    (hlam_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hg_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ g p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hlam_bound : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ∀ i : Fin n, |lam t x (u₁ t x) i| ≤ Mlam)
    (hlam_lip₁ : ∀ i, ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      |lam s y₁ (u₁ s y₁) i - lam s y₂ (u₁ s y₂) i| ≤ K₁ * |y₁ - y₂|)
    (h_lip_lam : ∀ p ∈ trapezoidCone t₀ t₁ Mlam R, ∀ i : Fin n,
      |lam p.1 p.2 (u₁ p.1 p.2) i - lam p.1 p.2 (u₂ p.1 p.2) i| ≤ Llam * ‖u₁ p.1 p.2 - u₂ p.1 p.2‖)
    (h_lip_g : ∀ p ∈ trapezoidCone t₀ t₁ Mlam R, ∀ i : Fin n,
      |g p.1 p.2 (u₁ p.1 p.2) i - g p.1 p.2 (u₂ p.1 p.2) i| ≤ Lg * ‖u₁ p.1 p.2 - u₂ p.1 p.2‖)
    (h_init : ∀ x : ℝ, |x| ≤ R + Mlam * (t₁ - t₀) → u₀₁ x = u₀₂ x) :
    ∀ p ∈ trapezoidCone t₀ t₁ Mlam R, u₁ p.1 p.2 = u₂ p.1 p.2 := by
  rcases eq_or_lt_of_le hu₁.le with rfl | ht₀₁
  · intro p hp
    obtain ⟨ht₀, ht₁, hx⟩ := mem_trapezoidCone.mp hp
    obtain rfl : p.1 = t₀ := le_antisymm ht₁ ht₀
    rw [hu₁.init p.2, hu₂.init p.2, h_init p.2 hx]
  let D : Set (ℝ × ℝ) := trapezoidCone t₀ t₁ Mlam R
  have hD_comp : IsCompact D := isCompact_trapezoidCone t₀ t₁ Mlam R
  have hD_sub : D ⊆ spaceTimeSlab t₀ t₁ := trapezoidCone_subset_spaceTimeSlab t₀ t₁ Mlam R
  have hdiff_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖u₁ p.1 p.2 - u₂ p.1 p.2‖) D :=
    (continuous_norm.comp_continuousOn (hu₁.contDiffOn.continuousOn.sub
      hu₂.contDiffOn.continuousOn)).mono hD_sub
  obtain ⟨B₀, hB₀⟩ := hD_comp.bddAbove_image hdiff_cont
  let dx₂ : ℝ × ℝ → (Fin n → ℝ) := fun p i ↦ deriv (fun y ↦ u₂ p.1 y i) p.2
  have hdx₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖dx₂ p‖) D :=
    (continuous_norm.comp_continuousOn (continuousOn_pi.mpr fun i ↦
      continuousOn_deriv_space_of_contDiffOn ht₀₁ (contDiffOn_coord hu₂.contDiffOn i))).mono hD_sub
  obtain ⟨Mx₀, hMx₀⟩ := hD_comp.bddAbove_image hdx₂_cont
  let Ω : ℝ → Set ℝ := fun t ↦ {x : ℝ | |x| ≤ R + Mlam * (t₁ - t)}
  have hmem_D {s y : ℝ} (hs : s ∈ Icc t₀ t₁) (hy : y ∈ Ω s) : (s, y) ∈ D :=
    mem_trapezoidCone.mpr ⟨hs.1, hs.2, hy⟩
  have heq := eq_on_backwardTrapped hu₁ hu₂ hlam_cont hg_cont hlam_lip₁ (Ω := Ω)
    ⟨max 0 B₀, le_max_left 0 B₀, fun s hs y hy ↦
      (hB₀ (mem_image_of_mem _ (hmem_D hs hy))).trans (le_max_right 0 B₀)⟩
    (fun s hs y hy σ hσ i ↦ by
      have hlam_c := continuousOn_comp_sol hu₁.contDiffOn
        (fun t ht x ↦ hu₁.mem_domain ht x) (hlam_cont i)
      exact (mem_trapezoidCone.mp (diagCharFlow_mem_trapezoidCone (hmem_D hs hy) hσ hlam_c
        (hlam_lip₁ i) (hlam_bound · · · i))).2.2)
    (fun s hs y hy i ↦ h_lip_lam (s, y) (hmem_D hs hy) i)
    (fun s hs y hy i ↦ h_lip_g (s, y) (hmem_D hs hy) i)
    (fun s hs y hy i ↦ (Real.norm_eq_abs _ ▸ norm_le_pi_norm (dx₂ (s, y)) i).trans
      (hMx₀ (mem_image_of_mem _ (hmem_D hs hy))))
    (fun x hx ↦ h_init x hx)
  intro p hp
  obtain ⟨ht₀, ht₁, hx⟩ := mem_trapezoidCone.mp hp
  exact heq p.1 ⟨ht₀, ht₁⟩ p.2 hx

/-- **Global slab uniqueness under slab-wide state Lipschitz bounds**: two classical diagonal
solutions on `[t₀, t₁]` sharing initial data `u₀` coincide everywhere on `spaceTimeSlab t₀ t₁`,
without global boundedness assumptions on `u₁`, `u₂`, or `∂_x u₂`. -/
theorem eq_on_spaceTimeSlab (hu₁ : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u₁)
    (hu₂ : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u₂)
    (hlam_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hg_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ g p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hlam_bound : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ∀ i : Fin n, |lam t x (u₁ t x) i| ≤ Mlam)
    (hlam_lip₁ : ∀ i, ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      |lam s y₁ (u₁ s y₁) i - lam s y₂ (u₁ s y₂) i| ≤ K₁ * |y₁ - y₂|)
    (h_lip_lam : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ∀ i : Fin n,
      |lam t x (u₁ t x) i - lam t x (u₂ t x) i| ≤ Llam * ‖u₁ t x - u₂ t x‖)
    (h_lip_g : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ∀ i : Fin n,
      |g t x (u₁ t x) i - g t x (u₂ t x) i| ≤ Lg * ‖u₁ t x - u₂ t x‖) :
    ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u₁ t x = u₂ t x := fun t ht x ↦ by
  let Mlam' : ℝ := max 0 Mlam
  have hmem : (t, x) ∈ trapezoidCone t₀ t₁ Mlam' |x| := by
    refine mem_trapezoidCone.mpr ⟨ht.1, ht.2, ?_⟩
    exact le_add_of_nonneg_right (mul_nonneg (le_max_left 0 Mlam) (sub_nonneg.mpr ht.2))
  exact eq_on_trapezoidCone hu₁ hu₂ hlam_cont hg_cont
    (fun s hs y i ↦ (hlam_bound s hs y i).trans (le_max_right 0 Mlam)) hlam_lip₁
    (fun p hp i ↦ h_lip_lam p.1 ⟨(mem_trapezoidCone.mp hp).1, (mem_trapezoidCone.mp hp).2.1⟩ p.2 i)
    (fun p hp i ↦ h_lip_g p.1 ⟨(mem_trapezoidCone.mp hp).1, (mem_trapezoidCone.mp hp).2.1⟩ p.2 i)
    (fun _ _ ↦ rfl) (t, x) hmem

/-- **Unconditional global slab uniqueness under local compact Lipschitz bounds**: if `u₁` has
bounded and spatially Lipschitz characteristic speeds on `spaceTimeSlab t₀ t₁`, and `λ, g` are
Lipschitz in state on every compact product `D ×ˢ K ⊆ spaceTimeSlab t₀ t₁ ×ˢ U`, then any classical
solution `u₂` sharing initial data `u₀` coincides with `u₁` on `[t₀, t₁] × ℝ` (without requiring
global boundedness or compact state enclosure on `u₂`). -/
theorem eq_on_spaceTimeSlab_of_compactLip (hu₁ : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u₁)
    (hu₂ : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u₂)
    (hlam_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hg_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ g p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hlam_bound : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ∀ i : Fin n, |lam t x (u₁ t x) i| ≤ Mlam)
    (hlam_lip₁ : ∀ i, ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      |lam s y₁ (u₁ s y₁) i - lam s y₂ (u₁ s y₂) i| ≤ K₁ * |y₁ - y₂|)
    (h_loc_lip : ∀ D : Set (ℝ × ℝ), IsCompact D → D ⊆ spaceTimeSlab t₀ t₁ →
      ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ U → ∃ Llam Lg : ℝ,
        ∀ p ∈ D, ∀ w₁ ∈ K, ∀ w₂ ∈ K, ∀ i : Fin n,
          |lam p.1 p.2 w₁ i - lam p.1 p.2 w₂ i| ≤ Llam * ‖w₁ - w₂‖ ∧
          |g p.1 p.2 w₁ i - g p.1 p.2 w₂ i| ≤ Lg * ‖w₁ - w₂‖) :
    ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u₁ t x = u₂ t x := fun t ht x ↦ by
  let Mlam' : ℝ := max 0 Mlam
  let D : Set (ℝ × ℝ) := trapezoidCone t₀ t₁ Mlam' |x|
  have hD_comp : IsCompact D := isCompact_trapezoidCone t₀ t₁ Mlam' |x|
  have hD_sub : D ⊆ spaceTimeSlab t₀ t₁ := trapezoidCone_subset_spaceTimeSlab t₀ t₁ Mlam' |x|
  let K : Set (Fin n → ℝ) := uncurry u₁ '' D ∪ uncurry u₂ '' D
  have hK_comp : IsCompact K :=
    (hD_comp.image_of_continuousOn (hu₁.contDiffOn.continuousOn.mono hD_sub)).union
      (hD_comp.image_of_continuousOn (hu₂.contDiffOn.continuousOn.mono hD_sub))
  have hK_sub : K ⊆ U := by
    rintro w (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact hu₁.mem_domain (mem_spaceTimeSlab.mp (hD_sub hp)) p.2
    · exact hu₂.mem_domain (mem_spaceTimeSlab.mp (hD_sub hp)) p.2
  obtain ⟨Llam, Lg, hlip⟩ := h_loc_lip D hD_comp hD_sub K hK_comp hK_sub
  have hmem : (t, x) ∈ D := mem_trapezoidCone.mpr ⟨ht.1, ht.2,
    le_add_of_nonneg_right (mul_nonneg (le_max_left 0 Mlam) (sub_nonneg.mpr ht.2))⟩
  exact eq_on_trapezoidCone hu₁ hu₂ hlam_cont hg_cont
    (fun s hs y i ↦ (hlam_bound s hs y i).trans (le_max_right 0 Mlam)) hlam_lip₁
    (fun p hp i ↦ (hlip p hp (u₁ p.1 p.2) (Or.inl (mem_image_of_mem (uncurry u₁) hp))
      (u₂ p.1 p.2) (Or.inr (mem_image_of_mem (uncurry u₂) hp)) i).1)
    (fun p hp i ↦ (hlip p hp (u₁ p.1 p.2) (Or.inl (mem_image_of_mem (uncurry u₁) hp))
      (u₂ p.1 p.2) (Or.inr (mem_image_of_mem (uncurry u₂) hp)) i).2)
    (fun _ _ ↦ rfl) (t, x) hmem

/-- Segment mean-value bound on a real normed vector space `E`. -/
private lemma abs_sub_le_of_hasFDerivAt_le_on_segment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {x y : E} {L : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt f (f' (y + s • (x - y))) (y + s • (x - y)))
    (hL : ∀ s ∈ Ico (0 : ℝ) 1, ‖f' (y + s • (x - y))‖ ≤ L) :
    |f x - f y| ≤ L * ‖x - y‖ := by
  let γ : ℝ → E := fun s ↦ y + s • (x - y)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (x - y) s := fun s ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (x - y)).const_add y
  have hcomp_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ f (γ τ)) ((f' (γ s)) (x - y)) (Icc 0 1) s :=
    fun s hs ↦ ((hf s hs).comp_hasDerivAt s (hγ_deriv s)).hasDerivWithinAt
  have hcomp_bound : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖(f' (γ s)) (x - y)‖ ≤ L * ‖x - y‖ := fun s hs ↦
    ((f' (γ s)).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (hL s hs) (norm_nonneg _))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hcomp_deriv hcomp_bound
    1 ⟨zero_le_one, le_rfl⟩
  have hγ1 : γ 1 = x := by simp [γ]
  have hγ0 : γ 0 = y := by simp [γ]
  simpa only [hγ1, hγ0, sub_zero, mul_one, Real.norm_eq_abs] using hmvt

/-- Any scalar function `F(t, x, w)` continuous with continuous state Fréchet derivative on
`Icc t₀ t₁ ×ˢ univ ×ˢ U` (`IsOpen U`, with no convexity assumption on `U`) is Lipschitz in `w` on
every compact product `D ×ˢ K` with `D ⊆ spaceTimeSlab t₀ t₁` and `K ⊆ U`. -/
theorem exists_compactLip_of_fderiv_continuousOn (hU : IsOpen U)
    {F : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ F p.1 p.2.1 p.2.2)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hF_diff : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, DifferentiableOn ℝ (F t x) U)
    (hF_fderiv : ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ fderiv ℝ (F p.1 p.2.1) p.2.2)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hD_sub : D ⊆ spaceTimeSlab t₀ t₁)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hK_sub : K ⊆ U) :
    ∃ L ≥ 0, ∀ p ∈ D, ∀ w₁ ∈ K, ∀ w₂ ∈ K, |F p.1 p.2 w₁ - F p.1 p.2 w₂| ≤ L * ‖w₁ - w₂‖ := by
  obtain ⟨δ, hδ0, hthick_sub⟩ := hK.exists_thickening_subset_open hU hK_sub
  set r : ℝ := δ / 2
  have hr0 : 0 < r := half_pos hδ0
  let K' : Set (Fin n → ℝ) := cthickening r K
  have hK'_comp : IsCompact K' := hK.cthickening
  have hK'_sub : K' ⊆ U :=
    (cthickening_subset_thickening' hδ0 (half_lt_self hδ0) K).trans hthick_sub
  let emb : (ℝ × ℝ) × (Fin n → ℝ) → ℝ × ℝ × (Fin n → ℝ) := fun q ↦ (q.1.1, q.1.2, q.2)
  have hemb_cont : Continuous emb :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hemb_maps : MapsTo emb (D ×ˢ K') (Icc t₀ t₁ ×ˢ univ ×ˢ U) :=
    fun q hq ↦ ⟨mem_spaceTimeSlab.mp (hD_sub hq.1), mem_univ q.1.2, hK'_sub hq.2⟩
  have hDK' : IsCompact (D ×ˢ K') := hD.prod hK'_comp
  let fnVal : (ℝ × ℝ) × (Fin n → ℝ) → ℝ := fun q ↦ |F q.1.1 q.1.2 q.2|
  let fnNorm : (ℝ × ℝ) × (Fin n → ℝ) → ℝ := fun q ↦ ‖fderiv ℝ (F q.1.1 q.1.2) q.2‖
  have hfnVal_cont : ContinuousOn fnVal (D ×ˢ K') :=
    (continuous_abs.comp_continuousOn (hF_cont.comp hemb_cont.continuousOn hemb_maps)).congr
      fun _ _ ↦ rfl
  have hfnNorm_cont : ContinuousOn fnNorm (D ×ˢ K') :=
    (continuous_norm.comp_continuousOn (hF_fderiv.comp hemb_cont.continuousOn hemb_maps)).congr
      fun _ _ ↦ rfl
  obtain ⟨Mf₀, hMf₀⟩ := hDK'.bddAbove_image hfnVal_cont
  obtain ⟨Lf₀, hLf₀⟩ := hDK'.bddAbove_image hfnNorm_cont
  set Mf : ℝ := max 0 Mf₀
  set Lf : ℝ := max 0 Lf₀
  refine ⟨max Lf (2 * Mf / r), by positivity, fun p hp w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  by_cases hle : ‖w₁ - w₂‖ ≤ r
  · have hseg_sub : ∀ s ∈ Icc (0 : ℝ) 1, w₂ + s • (w₁ - w₂) ∈ K' := fun s hs ↦ by
      refine closedBall_subset_cthickening hw₂ r ?_
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hle
    have hpt := mem_spaceTimeSlab.mp (hD_sub hp)
    have hnorm_seg : ∀ s ∈ Ico (0 : ℝ) 1,
        ‖fderiv ℝ (F p.1 p.2) (w₂ + s • (w₁ - w₂))‖ ≤ Lf := fun s hs ↦ by
      have himg : fnNorm (p, w₂ + s • (w₁ - w₂)) ∈ fnNorm '' (D ×ˢ K') :=
        mem_image_of_mem fnNorm ⟨hp, hseg_sub s (Ico_subset_Icc_self hs)⟩
      exact (hLf₀ himg).trans (le_max_right 0 Lf₀)
    have hmvt := abs_sub_le_of_hasFDerivAt_le_on_segment
      (f := F p.1 p.2) (f' := fderiv ℝ (F p.1 p.2)) (x := w₁) (y := w₂) (L := Lf)
      (fun s hs ↦ ((hF_diff p.1 hpt p.2 _ (hK'_sub (hseg_sub s hs))).differentiableAt
        (hU.mem_nhds (hK'_sub (hseg_sub s hs)))).hasFDerivAt)
      hnorm_seg
    exact hmvt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hgt : r < ‖w₁ - w₂‖ := not_le.mp hle
    have h₁ : |F p.1 p.2 w₁| ≤ Mf := by
      have himg : fnVal (p, w₁) ∈ fnVal '' (D ×ˢ K') :=
        mem_image_of_mem fnVal ⟨hp, self_subset_cthickening _ hw₁⟩
      exact (hMf₀ himg).trans (le_max_right 0 Mf₀)
    have h₂ : |F p.1 p.2 w₂| ≤ Mf := by
      have himg : fnVal (p, w₂) ∈ fnVal '' (D ×ˢ K') :=
        mem_image_of_mem fnVal ⟨hp, self_subset_cthickening _ hw₂⟩
      exact (hMf₀ himg).trans (le_max_right 0 Mf₀)
    calc |F p.1 p.2 w₁ - F p.1 p.2 w₂|
      _ ≤ |F p.1 p.2 w₁| + |F p.1 p.2 w₂| := abs_sub _ _
      _ ≤ 2 * Mf := by linarith
      _ = (2 * Mf / r) * r := by field_simp [hr0.ne']
      _ ≤ (2 * Mf / r) * ‖w₁ - w₂‖ :=
          mul_le_mul_of_nonneg_left hgt.le (by positivity)
      _ ≤ max Lf (2 * Mf / r) * ‖w₁ - w₂‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- **Unconditional global slab uniqueness on open state domains with `C^1`-in-state coefficients**:
for any open `U ⊆ (Fin n → ℝ)` (not necessarily convex), if `λ, g` have continuous state Fréchet
derivatives on `Icc t₀ t₁ ×ˢ univ ×ˢ U` and `u₁` has bounded spatially Lipschitz characteristic
speeds, then any classical solution `u₂` sharing initial data `u₀` coincides with `u₁` on
`[t₀, t₁] × ℝ`. -/
theorem eq_on_spaceTimeSlab_of_fderiv_continuousOn (hU : IsOpen U)
    (hu₁ : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u₁)
    (hu₂ : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u₂)
    (hlam_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hg_cont : ∀ i, ContinuousOn (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ g p.1 p.2.1 p.2.2 i)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hlam_diff : ∀ i, ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, DifferentiableOn ℝ (fun w ↦ lam t x w i) U)
    (hg_diff : ∀ i, ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, DifferentiableOn ℝ (fun w ↦ g t x w i) U)
    (hlam_fderiv : ∀ i, ContinuousOn
      (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ fderiv ℝ (fun w ↦ lam p.1 p.2.1 w i) p.2.2)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hg_fderiv : ∀ i, ContinuousOn
      (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ fderiv ℝ (fun w ↦ g p.1 p.2.1 w i) p.2.2)
      (Icc t₀ t₁ ×ˢ univ ×ˢ U))
    (hlam_bound : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ∀ i : Fin n, |lam t x (u₁ t x) i| ≤ Mlam)
    (hlam_lip₁ : ∀ i, ∀ s ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      |lam s y₁ (u₁ s y₁) i - lam s y₂ (u₁ s y₂) i| ≤ K₁ * |y₁ - y₂|) :
    ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u₁ t x = u₂ t x := by
  refine eq_on_spaceTimeSlab_of_compactLip hu₁ hu₂ hlam_cont hg_cont hlam_bound hlam_lip₁
    fun D hD hD_sub K hK hK_sub ↦ ?_
  have h1 (i : Fin n) := exists_compactLip_of_fderiv_continuousOn hU (hlam_cont i) (hlam_diff i)
    (hlam_fderiv i) hD hD_sub hK hK_sub
  have h2 (i : Fin n) := exists_compactLip_of_fderiv_continuousOn hU (hg_cont i) (hg_diff i)
    (hg_fderiv i) hD hD_sub hK hK_sub
  choose Llam _ hLlam using h1
  choose Lg _ hLg using h2
  refine ⟨∑ i : Fin n, |Llam i|, ∑ i : Fin n, |Lg i|, fun p hp w₁ hw₁ w₂ hw₂ i ↦ ⟨?_, ?_⟩⟩
  · exact (hLlam i p hp w₁ hw₁ w₂ hw₂).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self (Llam i)).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (Llam j))
        (Finset.mem_univ i))) (norm_nonneg _))
  · exact (hLg i p hp w₁ hw₁ w₂ hw₂).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self (Lg i)).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (Lg j))
        (Finset.mem_univ i))) (norm_nonneg _))

end UniquenessTheorems

/-! ### 4. Smooth Transport Witnesses and Sharpness of the Trapezoidal Base Radius -/

section SharpnessWitnesses

/-- A constant state `c ∈ U` at which the source `g(t, x, c)` vanishes on `[t₀, t₁] × ℝ` defines a
classical diagonal solution on `[t₀, t₁]`. -/
theorem isClassicalDiagSolOn_const {n : ℕ} {U : Set (Fin n → ℝ)}
    {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {t₀ t₁ : ℝ} {c : Fin n → ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hc : c ∈ U) (hg : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, g t x c = 0) :
    IsClassicalDiagSolOn U lam g (fun _ ↦ c) t₀ t₁ (fun _ _ ↦ c) := by
  rw [isClassicalDiagSolOn_iff]
  refine ⟨ht₀₁, contDiffOn_const, fun _ _ _ ↦ hc, fun _ ↦ rfl, fun t ht x i ↦
    ⟨0, 0, hasDerivWithinAt_const t (Icc t₀ t₁) (c i), hasDerivAt_const x (c i), ?_⟩⟩
  simp [congrFun (hg t ht x) i]

private lemma hasDerivAt_max_zero_sq (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max 0 s ^ 2) (2 * max 0 r) r := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · have hev : (fun s : ℝ ↦ max 0 s ^ 2) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp [max_eq_left hs.le]
    simpa [max_eq_left hlt.le] using (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt (fun s : ℝ ↦ max 0 s ^ 2) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun s hs ↦ by simp [max_eq_left hs]) (by simp)
    have hright : HasDerivWithinAt (fun s : ℝ ↦ max 0 s ^ 2) 0 (Ici 0) 0 := by
      have hp : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) 0 (Ici 0) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt
      exact hp.congr (fun s hs ↦ by simp [max_eq_right hs]) (by simp)
    simpa [Iic_union_Ici] using hleft.union hright
  · have hev : (fun s : ℝ ↦ max 0 s ^ 2) =ᶠ[𝓝 r] fun s ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp [max_eq_right hs.le]
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    simpa [max_eq_right hgt.le] using hp.congr_of_eventuallyEq hev

private lemma contDiff_max_zero_sq : ContDiff ℝ 1 (fun s : ℝ ↦ max 0 s ^ 2) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hasDerivAt_max_zero_sq r).differentiableAt, ?_⟩
  rw [show deriv (fun s : ℝ ↦ max 0 s ^ 2) = fun r ↦ 2 * max 0 r from
    funext fun r ↦ (hasDerivAt_max_zero_sq r).deriv]
  fun_prop

/-- Smooth `C^1` scalar (`n = 1`) transport wave supported outside `[-B, B]` at `t = t₀`:
`u(t, x) = max(0, x - c₀(t - t₀) - B)^2 + max(0, -(x - c₀(t - t₀)) - B)^2`. -/
def exteriorConeField (c₀ B t₀ t x : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ max 0 (x - c₀ * (t - t₀) - B) ^ 2 + max 0 (-(x - c₀ * (t - t₀)) - B) ^ 2

/-- Defining equation for `exteriorConeField`. -/
theorem exteriorConeField_def (c₀ B t₀ t x : ℝ) :
    exteriorConeField c₀ B t₀ t x =
      fun _ ↦ max 0 (x - c₀ * (t - t₀) - B) ^ 2 + max 0 (-(x - c₀ * (t - t₀)) - B) ^ 2 := by rfl

@[simp, grind =] theorem exteriorConeField_apply (c₀ B t₀ t x : ℝ) (i : Fin 1) :
    exteriorConeField c₀ B t₀ t x i =
      max 0 (x - c₀ * (t - t₀) - B) ^ 2 + max 0 (-(x - c₀ * (t - t₀)) - B) ^ 2 := by rfl

/-- `exteriorConeField c₀ B t₀` is a classical `C^1` solution of `∂_t u + c₀ ∂_x u = 0` on
`[t₀, t₁]` (`t₀ ≤ t₁`). -/
theorem isClassicalDiagSolOn_exteriorConeField (c₀ B t₀ : ℝ) {t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) :
    IsClassicalDiagSolOn univ (fun _ _ _ _ ↦ c₀) 0
      (fun x _ ↦ max 0 (x - B) ^ 2 + max 0 (-x - B) ^ 2) t₀ t₁ (exteriorConeField c₀ B t₀) := by
  have hc1 : ContDiff ℝ 1 (uncurry (exteriorConeField c₀ B t₀)) :=
    contDiff_pi.mpr fun _ ↦ by
      have hξ₁ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 - c₀ * (p.1 - t₀) - B) := by fun_prop
      have hξ₂ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ -(p.2 - c₀ * (p.1 - t₀)) - B) := by fun_prop
      exact (contDiff_max_zero_sq.comp hξ₁).add (contDiff_max_zero_sq.comp hξ₂)
  rw [isClassicalDiagSolOn_iff]
  refine ⟨ht₀₁, hc1.contDiffOn, fun _ _ _ ↦ mem_univ _, fun x ↦ by ext i; simp, fun t _ x i ↦ ?_⟩
  let ξ : ℝ := x - c₀ * (t - t₀)
  have ht₁ : HasDerivAt (fun τ ↦ x - c₀ * (τ - t₀) - B) (-c₀) t := by
    simpa using (((hasDerivAt_id' t).sub_const t₀).const_mul c₀).const_sub x |>.sub_const B
  have ht₂ : HasDerivAt (fun τ ↦ -(x - c₀ * (τ - t₀)) - B) c₀ t := by
    simpa using (((hasDerivAt_id' t).sub_const t₀).const_mul c₀).const_sub x |>.neg.sub_const B
  have hx₁ : HasDerivAt (fun y ↦ y - c₀ * (t - t₀) - B) 1 x := by
    simpa using ((hasDerivAt_id' x).sub_const (c₀ * (t - t₀))).sub_const B
  have hx₂ : HasDerivAt (fun y ↦ -(y - c₀ * (t - t₀)) - B) (-1) x := by
    simpa using ((hasDerivAt_id' x).sub_const (c₀ * (t - t₀))).neg.sub_const B
  have hdt := ((hasDerivAt_max_zero_sq (ξ - B)).comp t ht₁).add
    ((hasDerivAt_max_zero_sq (-ξ - B)).comp t ht₂)
  have hdx := ((hasDerivAt_max_zero_sq (ξ - B)).comp x hx₁).add
    ((hasDerivAt_max_zero_sq (-ξ - B)).comp x hx₂)
  exact ⟨_, _, hdt.hasDerivWithinAt, hdx, by simp only [Pi.zero_apply]; ring⟩

/-- **Non-vacuous domain-of-dependence agreement**: when `B ≥ R + |c₀| * (t₁ - t₀)`, the smooth
solution `exteriorConeField c₀ B t₀` agrees with `0` on `[-B, B]` at `t = t₀`, is strictly nonzero
outside `[-B, B]` (e.g. at `x = max 0 B + 1`), and vanishes throughout
`trapezoidCone t₀ t₁ |c₀| R`. -/
theorem exteriorConeField_eq_zero_on_trapezoidCone (c₀ t₀ : ℝ) {t₁ R B : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hB : R + |c₀| * (t₁ - t₀) ≤ B) :
    (∀ p ∈ trapezoidCone t₀ t₁ |c₀| R, exteriorConeField c₀ B t₀ p.1 p.2 = 0) ∧
      exteriorConeField c₀ B t₀ t₀ (max 0 B + 1) ≠ 0 := by
  refine ⟨fun p hp ↦ ?_, fun hzero ↦ ?_⟩
  · have heq := eq_on_trapezoidCone (isClassicalDiagSolOn_exteriorConeField c₀ B t₀ ht₀₁)
      (isClassicalDiagSolOn_const ht₀₁ (mem_univ (0 : Fin 1 → ℝ)) (fun _ _ _ ↦ rfl))
      (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)
      (fun _ _ _ _ ↦ le_rfl)
      (K₁ := 0) (fun _ _ _ _ _ ↦ by simp)
      (Llam := 0) (fun _ _ _ ↦ by simp)
      (Lg := 0) (fun _ _ _ ↦ by simp)
      (fun x hx ↦ by
        ext i
        have hxB : |x| ≤ B := hx.trans hB
        obtain ⟨hlo, hhi⟩ := abs_le.mp hxB
        simp [max_eq_left (by linarith : x - B ≤ 0), max_eq_left (by linarith : -x - B ≤ 0)])
      p hp
    exact heq
  · have hval := congrFun hzero 0
    simp only [exteriorConeField_apply, sub_self, mul_zero, sub_zero, Pi.zero_apply] at hval
    have hpos : 0 < max 0 (max 0 B + 1 - B) ^ 2 := by
      have h1 : 1 ≤ max 0 B + 1 - B := by linarith [le_max_right 0 B]
      rw [max_eq_right (by linarith : 0 ≤ max 0 B + 1 - B)]
      positivity
    have hnn : 0 ≤ max 0 (-(max 0 B + 1) - B) ^ 2 := sq_nonneg _
    linarith

/-- **Sharpness of the trapezoidal base radius `R + |c₀| * (t₁ - t₀)`**: for any smaller radius
`B < R + |c₀| * (t₁ - t₀)` (`t₀ ≤ t₁`, `0 ≤ R`), `exteriorConeField c₀ B t₀` vanishes on `[-B, B]`
at `t = t₀`, yet fails to vanish at the top slice `t = t₁` inside `trapezoidCone t₀ t₁ |c₀| R`. -/
theorem exists_exteriorConeField_ne_zero_in_trapezoidCone (c₀ t₀ : ℝ) {t₁ R B : ℝ}
    (ht₀₁ : t₀ ≤ t₁) (hR : 0 ≤ R) (hB : B < R + |c₀| * (t₁ - t₀)) :
    (∀ x : ℝ, |x| ≤ B → exteriorConeField c₀ B t₀ t₀ x = 0) ∧
      ∃ x₁ : ℝ, (t₁, x₁) ∈ trapezoidCone t₀ t₁ |c₀| R ∧ exteriorConeField c₀ B t₀ t₁ x₁ ≠ 0 := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · ext i
    obtain ⟨hlo, hhi⟩ := abs_le.mp hx
    simp [max_eq_left (by linarith : x - B ≤ 0), max_eq_left (by linarith : -x - B ≤ 0)]
  · by_cases hc₀ : 0 ≤ c₀
    · refine ⟨-R, mem_trapezoidCone.mpr ⟨ht₀₁, le_rfl, by simp [abs_of_nonneg hR]⟩, fun hz ↦ ?_⟩
      have hval := congrFun hz 0
      simp only [exteriorConeField_apply, Pi.zero_apply] at hval
      have hgt : 0 < -(-R - c₀ * (t₁ - t₀)) - B := by
        rw [abs_of_nonneg hc₀] at hB; linarith
      have hpos : 0 < max 0 (-(-R - c₀ * (t₁ - t₀)) - B) ^ 2 := by
        rw [max_eq_right hgt.le]; positivity
      linarith [sq_nonneg (max 0 (-R - c₀ * (t₁ - t₀) - B))]
    · have hc₀_neg : c₀ < 0 := not_le.mp hc₀
      refine ⟨R, mem_trapezoidCone.mpr ⟨ht₀₁, le_rfl, by simp [abs_of_nonneg hR]⟩, fun hz ↦ ?_⟩
      have hval := congrFun hz 0
      simp only [exteriorConeField_apply, Pi.zero_apply] at hval
      have hgt : 0 < R - c₀ * (t₁ - t₀) - B := by
        rw [abs_of_neg hc₀_neg] at hB; linarith
      have hpos : 0 < max 0 (R - c₀ * (t₁ - t₀) - B) ^ 2 := by
        rw [max_eq_right hgt.le]; positivity
      linarith [sq_nonneg (max 0 (-(R - c₀ * (t₁ - t₀)) - B))]

/-- **Separation for `dampedTransportWitness c₀ 0 t₀` vs `0` inside `trapezoidCone`**: whenever
`t₀ ≤ t₁` and `0 < R + |c₀| * (t₁ - t₀)`, both `dampedTransportWitness c₀ 0 t₀` and `0` solve
`∂_t u + c₀ ∂_x u = 0` on `[t₀, t₁]`, yet disagree inside `trapezoidCone t₀ t₁ |c₀| R`. -/
theorem exists_dampedTransportWitness_ne_zero_in_trapezoidCone (c₀ t₀ : ℝ) {t₁ R : ℝ}
    (ht₀₁ : t₀ ≤ t₁) (hbase : 0 < R + |c₀| * (t₁ - t₀)) :
    IsClassicalDiagSolOn univ (fun _ _ _ _ ↦ c₀) (fun _ _ w i ↦ -(0 : ℝ) * w i)
        (fun x _ ↦ sin x) t₀ t₁ (dampedTransportWitness c₀ 0 t₀) ∧
      IsClassicalDiagSolOn (n := 1) univ (fun _ _ _ _ ↦ c₀) (fun _ _ w i ↦ -(0 : ℝ) * w i)
        0 t₀ t₁ 0 ∧
      ∃ p ∈ trapezoidCone t₀ t₁ |c₀| R, dampedTransportWitness c₀ 0 t₀ p.1 p.2 ≠ 0 := by
  refine ⟨(isCompactlyEnclosedDiagSolOn_dampedTransportWitness c₀ 0 t₀ ht₀₁).isClassicalDiagSolOn,
    isClassicalDiagSolOn_const ht₀₁ (mem_univ 0) (fun _ _ _ ↦ by ext; simp), ?_⟩
  let x₀ : ℝ := min (Real.pi / 2) (R + |c₀| * (t₁ - t₀))
  have hx₀_pos : 0 < x₀ := lt_min (half_pos Real.pi_pos) hbase
  have hx₀_le : x₀ ≤ R + |c₀| * (t₁ - t₀) := min_le_right _ _
  have hx₀_lt_pi : x₀ < Real.pi := (min_le_left _ _).trans_lt (half_lt_self Real.pi_pos)
  refine ⟨(t₀, x₀), mem_trapezoidCone.mpr ⟨le_rfl, ht₀₁, by rwa [abs_of_pos hx₀_pos]⟩, fun hz ↦ ?_⟩
  have hval := congrFun hz 0
  simp only [dampedTransportWitness_apply, neg_zero, mul_zero, sub_self, sub_zero, Real.exp_zero,
    one_mul, Pi.zero_apply] at hval
  exact (Real.sin_pos_of_pos_of_lt_pi hx₀_pos hx₀_lt_pi).ne' hval

end SharpnessWitnesses

end DiagonalHyperbolic
