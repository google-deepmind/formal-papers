module

public import PaperLib.Analysis.MagneticSchrodinger.ComplexSobolev
public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Periodic Grating Layer Spaces and Compact Embeddings

Sobolev and geometric infrastructure for quasi-periodic Dirichlet problems on bounded-thickness
periodic grating layers:

1. **Layer domains and quasi-periodic eigenvalue predicate**: open layer strip `layerStrip`,
   single-period cell `layerCell`, boundedness `isBounded_layerCell`, and
   `IsLayerDirichletEigenvalue`.
2. **Periodic gauge transform and periodic `H¹₀` cell space**: `layerPeriodicGauge`,
   `IsLayerPeriodicSmoothCutoff`, `ofContDiffLayerCell`, `layerPeriodicSmoothSubmodule`,
   `layerPeriodicH10Submodule`, `LayerPeriodicH10`, `ofLayerPeriodicSmoothCutoff`,
   `LayerPeriodicH10.forall_of_smoothCutoff`, `layerPeriodicValL`, `layerPeriodicPartialL`, and
   `inner_layerPeriodicH10_eq`.
3. **Strip Poincaré inequality and compact embedding**: `exists_layerPeriodicH10_poincare` and
   `isCompactOperator_layerPeriodicValL`.

Foundational results proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Real Topology

/-! ### 1. Layer Domain and Quasi-Periodic Dirichlet Eigenvalue Predicate -/

/-- Open planar layer strip `{p | f (p 0) < p 1 ∧ p 1 < g (p 0)}` between lower profile `f` and
upper profile `g`. -/
def layerStrip (f g : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | f (p 0) < p 1 ∧ p 1 < g (p 0)}

/-- Unapplied definitional equality for `layerStrip`. -/
theorem layerStrip_def (f g : ℝ → ℝ) :
    layerStrip f g = {p | f (p 0) < p 1 ∧ p 1 < g (p 0)} := by rfl

@[simp, grind =]
theorem mem_layerStrip_iff (f g : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ layerStrip f g ↔ f (p 0) < p 1 ∧ p 1 < g (p 0) := Iff.rfl

/-- The layer strip `layerStrip f g` is open whenever `f` and `g` are continuous. -/
theorem isOpen_layerStrip {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IsOpen (layerStrip f g) :=
  (isOpen_lt (hf.comp (PiLp.continuous_apply 2 _ 0)) (PiLp.continuous_apply 2 _ 1)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 1) (hg.comp (PiLp.continuous_apply 2 _ 0)))

/-- Bundled open planar layer strip `Opens (EuclideanSpace ℝ (Fin 2))` for continuous `f, g`. -/
def layerStripOpens {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨layerStrip f g, isOpen_layerStrip hf hg⟩

/-- Unapplied definitional equality for `layerStripOpens`. -/
theorem layerStripOpens_def {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    layerStripOpens hf hg = ⟨layerStrip f g, isOpen_layerStrip hf hg⟩ := by rfl

@[simp, grind =]
theorem coe_layerStripOpens {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (layerStripOpens hf hg : Set (EuclideanSpace ℝ (Fin 2))) = layerStrip f g := by rfl

@[simp, grind =]
theorem mem_layerStripOpens_iff {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ layerStripOpens hf hg ↔ f (p 0) < p 1 ∧ p 1 < g (p 0) := Iff.rfl

/-- Open single-period cell `{p | 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1 ∧ p 1 < g (p 0)}` of a
periodic layer strip. -/
def layerCell (f g : ℝ → ℝ) (Λ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1 ∧ p 1 < g (p 0)}

/-- Unapplied definitional equality for `layerCell`. -/
theorem layerCell_def (f g : ℝ → ℝ) (Λ : ℝ) :
    layerCell f g Λ = {p | 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1 ∧ p 1 < g (p 0)} := by rfl

@[simp, grind =]
theorem mem_layerCell_iff (f g : ℝ → ℝ) (Λ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ layerCell f g Λ ↔ 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1 ∧ p 1 < g (p 0) := Iff.rfl

/-- Openness of the single-period cell `layerCell f g Λ` for continuous profiles `f, g`. -/
theorem isOpen_layerCell {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ) :
    IsOpen (layerCell f g Λ) := by
  have h0 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < Λ} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
  convert h0.inter (isOpen_layerStrip hf hg) using 1
  ext p; simp [layerCell, layerStrip, and_assoc]

/-- Bundled open single-period cell `Opens (EuclideanSpace ℝ (Fin 2))` for continuous `f, g`. -/
def layerCellOpens {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨layerCell f g Λ, isOpen_layerCell hf hg Λ⟩

/-- Unapplied definitional equality for `layerCellOpens`. -/
theorem layerCellOpens_def {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ) :
    layerCellOpens hf hg Λ = ⟨layerCell f g Λ, isOpen_layerCell hf hg Λ⟩ := by rfl

@[simp, grind =]
theorem coe_layerCellOpens {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ) :
    (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2))) = layerCell f g Λ := by rfl

@[simp, grind =]
theorem mem_layerCellOpens_iff {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ layerCellOpens hf hg Λ ↔ 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1 ∧ p 1 < g (p 0) := Iff.rfl

/-- Every single-period cell `layerCell f g Λ` is bounded when `f` and `g` are continuous. -/
theorem isBounded_layerCell {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ) :
    IsBounded (layerCell f g Λ) := by
  by_cases hΛ : 0 < Λ
  · obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := 0) (b := Λ)).exists_bound_of_continuousOn
      hf.continuousOn
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := 0) (b := Λ)).exists_bound_of_continuousOn
      hg.continuousOn
    refine isBounded_iff_forall_norm_le.mpr ⟨max Λ 0 + max Mf 0 + max Mg 0, fun p hp ↦ ?_⟩
    rw [mem_layerCell_iff] at hp
    have hfp := hMf (p 0) ⟨hp.1.le, hp.2.1.le⟩
    have hgp := hMg (p 0) ⟨hp.1.le, hp.2.1.le⟩
    rw [Real.norm_eq_abs] at hfp hgp
    have hp0 : |p 0| ≤ max Λ 0 := by rw [abs_of_pos hp.1]; exact hp.2.1.le.trans (le_max_left _ _)
    have hp1 : |p 1| ≤ max Mf 0 + max Mg 0 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hfp).1, le_max_left Mf 0, le_max_right Mg 0, hp.2.2.1],
       by linarith [(abs_le.mp hgp).2, le_max_right Mf 0, le_max_left Mg 0, hp.2.2.2]⟩
    rw [← Elasticity.planarRealVecMk_eta p]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [Elasticity.norm_sq_planarRealVecMk, ← sq_abs (p 0), ← sq_abs (p 1)]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
  · have hemp : layerCell f g Λ = ∅ := by
      ext p; simp only [mem_layerCell_iff, mem_empty_iff_false, iff_false]
      exact fun h ↦ hΛ (h.1.trans h.2.1)
    rw [hemp]; exact isBounded_empty

/-- Quasi-periodic Dirichlet eigenvalue of the Helmholtz operator on `layerStrip f g` at period `Λ`
and incidence angle `θ`: a wavenumber `κ > 0` admitting a nontrivial `C²` classical solution `v` of
`Δ v + κ² v = 0` in `layerStrip f g`, continuous up to the closure and vanishing on the frontier,
satisfying the quasi-periodicity relation `v(x + Λ, y) = exp(i κ sin θ Λ) v(x, y)`. -/
def IsLayerDirichletEigenvalue (f g : ℝ → ℝ) (Λ θ κ : ℝ) : Prop :=
  0 < κ ∧ ∃ v : EuclideanSpace ℝ (Fin 2) → ℂ,
    ContDiffOn ℝ 2 v (layerStrip f g) ∧
    ContinuousOn v (closure (layerStrip f g)) ∧
    (∀ p ∈ frontier (layerStrip f g), v p = 0) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * (κ * Real.sin θ * Λ : ℝ)) * v p) ∧
    (∀ p ∈ layerStrip f g,
      Elasticity.planarScalarLaplacian v p + ((κ ^ 2 : ℝ) : ℂ) * v p = 0) ∧
    (∃ p ∈ layerStrip f g, v p ≠ 0)

/-- Unapplied definitional equality for `IsLayerDirichletEigenvalue`. -/
theorem isLayerDirichletEigenvalue_def (f g : ℝ → ℝ) (Λ θ κ : ℝ) :
    IsLayerDirichletEigenvalue f g Λ θ κ =
      (0 < κ ∧ ∃ v : EuclideanSpace ℝ (Fin 2) → ℂ,
        ContDiffOn ℝ 2 v (layerStrip f g) ∧
        ContinuousOn v (closure (layerStrip f g)) ∧
        (∀ p ∈ frontier (layerStrip f g), v p = 0) ∧
        (∀ p : EuclideanSpace ℝ (Fin 2),
          v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
            Complex.exp (Complex.I * (κ * Real.sin θ * Λ : ℝ)) * v p) ∧
        (∀ p ∈ layerStrip f g,
          Elasticity.planarScalarLaplacian v p + ((κ ^ 2 : ℝ) : ℂ) * v p = 0) ∧
        (∃ p ∈ layerStrip f g, v p ≠ 0)) := by rfl

@[simp]
theorem isLayerDirichletEigenvalue_iff {f g : ℝ → ℝ} {Λ θ κ : ℝ} :
    IsLayerDirichletEigenvalue f g Λ θ κ ↔
      0 < κ ∧ ∃ v : EuclideanSpace ℝ (Fin 2) → ℂ,
        ContDiffOn ℝ 2 v (layerStrip f g) ∧
        ContinuousOn v (closure (layerStrip f g)) ∧
        (∀ p ∈ frontier (layerStrip f g), v p = 0) ∧
        (∀ p : EuclideanSpace ℝ (Fin 2),
          v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
            Complex.exp (Complex.I * (κ * Real.sin θ * Λ : ℝ)) * v p) ∧
        (∀ p ∈ layerStrip f g,
          Elasticity.planarScalarLaplacian v p + ((κ ^ 2 : ℝ) : ℂ) * v p = 0) ∧
        (∃ p ∈ layerStrip f g, v p ≠ 0) := Iff.rfl

/-! ### 2. Periodic Gauge Transform and Periodic `H¹₀` Space on a Cell -/

/-- Periodic gauge transform `w(x, y) = exp(-i κ sin θ x) v(x, y)` converting a quasi-periodic
field on `layerStrip f g` into a `Λ`-periodic field in `x`. -/
def layerPeriodicGauge (θ κ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (-Complex.I * (κ * Real.sin θ * p 0 : ℝ)) * v p

/-- Unapplied definitional equality for `layerPeriodicGauge`. -/
theorem layerPeriodicGauge_def (θ κ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℂ) :
    layerPeriodicGauge θ κ v =
      fun p ↦ Complex.exp (-Complex.I * (κ * Real.sin θ * p 0 : ℝ)) * v p := by rfl

@[simp, grind =]
theorem layerPeriodicGauge_apply (θ κ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    layerPeriodicGauge θ κ v p =
      Complex.exp (-Complex.I * (κ * Real.sin θ * p 0 : ℝ)) * v p := by rfl

/-- If `v` satisfies the quasi-periodicity condition `v(x + Λ, y) = exp(i κ sin θ Λ) v(x, y)`, then
`layerPeriodicGauge θ κ v` is `Λ`-periodic in the horizontal coordinate. -/
theorem layerPeriodicGauge_periodic {Λ θ κ : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hv : ∀ p : EuclideanSpace ℝ (Fin 2),
      v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * (κ * Real.sin θ * Λ : ℝ)) * v p)
    (p : EuclideanSpace ℝ (Fin 2)) :
    layerPeriodicGauge θ κ v (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      layerPeriodicGauge θ κ v p := by
  rw [layerPeriodicGauge_apply, layerPeriodicGauge_apply, Elasticity.planarRealVecMk_zero_apply,
    hv p, ← mul_assoc, ← Complex.exp_add]
  have hexp : -Complex.I * ((κ * Real.sin θ * (p 0 + Λ) : ℝ) : ℂ) +
      Complex.I * ((κ * Real.sin θ * Λ : ℝ) : ℂ) =
        -Complex.I * ((κ * Real.sin θ * p 0 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp]

/-- Predicate for smooth `Λ`-periodic test functions on `ℝ²` vanishing in a uniform collar of
`{y ≤ f(x)} ∪ {y ≥ g(x)}`. -/
def IsLayerPeriodicSmoothCutoff (f g : ℝ → ℝ) (Λ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧
  (∀ p : EuclideanSpace ℝ (Fin 2),
    φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = φ p) ∧
  (∃ δ > 0, ∀ p : EuclideanSpace ℝ (Fin 2),
    p 1 ≤ f (p 0) + δ ∨ g (p 0) - δ ≤ p 1 → φ p = 0)

/-- Unapplied definitional equality for `IsLayerPeriodicSmoothCutoff`. -/
theorem isLayerPeriodicSmoothCutoff_def (f g : ℝ → ℝ) (Λ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsLayerPeriodicSmoothCutoff f g Λ φ =
      (ContDiff ℝ (⊤ : ℕ∞) φ ∧
        (∀ p : EuclideanSpace ℝ (Fin 2),
          φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = φ p) ∧
        (∃ δ > 0, ∀ p : EuclideanSpace ℝ (Fin 2),
          p 1 ≤ f (p 0) + δ ∨ g (p 0) - δ ≤ p 1 → φ p = 0)) := by rfl

@[simp]
theorem isLayerPeriodicSmoothCutoff_iff {f g : ℝ → ℝ} {Λ : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} :
    IsLayerPeriodicSmoothCutoff f g Λ φ ↔
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ p : EuclideanSpace ℝ (Fin 2),
        φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) = φ p) ∧
      (∃ δ > 0, ∀ p : EuclideanSpace ℝ (Fin 2),
        p 1 ≤ f (p 0) + δ ∨ g (p 0) - δ ≤ p 1 → φ p = 0) := Iff.rfl

private lemma isLayerPeriodicSmoothCutoff_zero (f g : ℝ → ℝ) (Λ : ℝ) :
    IsLayerPeriodicSmoothCutoff f g Λ 0 :=
  ⟨contDiff_const, fun _ ↦ rfl, ⟨1, one_pos, fun _ _ ↦ rfl⟩⟩

private lemma isLayerPeriodicSmoothCutoff_add {f g : ℝ → ℝ} {Λ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h₁ : IsLayerPeriodicSmoothCutoff f g Λ φ₁)
    (h₂ : IsLayerPeriodicSmoothCutoff f g Λ φ₂) :
    IsLayerPeriodicSmoothCutoff f g Λ (φ₁ + φ₂) := by
  obtain ⟨hs₁, hp₁, δ₁, hδ₁, hz₁⟩ := isLayerPeriodicSmoothCutoff_iff.mp h₁
  obtain ⟨hs₂, hp₂, δ₂, hδ₂, hz₂⟩ := isLayerPeriodicSmoothCutoff_iff.mp h₂
  refine ⟨hs₁.add hs₂, fun p ↦ by simp [hp₁ p, hp₂ p],
    ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp ↦ ?_⟩⟩
  rcases hp with hbot | htop
  · simp [hz₁ p (Or.inl (hbot.trans (by linarith [min_le_left δ₁ δ₂]))),
      hz₂ p (Or.inl (hbot.trans (by linarith [min_le_right δ₁ δ₂])))]
  · simp [hz₁ p (Or.inr ((by linarith [min_le_left δ₁ δ₂] : _ ≤ _).trans htop)),
      hz₂ p (Or.inr ((by linarith [min_le_right δ₁ δ₂] : _ ≤ _).trans htop))]

private lemma isLayerPeriodicSmoothCutoff_smul {f g : ℝ → ℝ} {Λ : ℝ} (c : ℂ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ) :
    IsLayerPeriodicSmoothCutoff f g Λ (fun p ↦ c * φ p) := by
  obtain ⟨hs, hp, δ, hδ, hz⟩ := isLayerPeriodicSmoothCutoff_iff.mp hφ
  exact ⟨(contDiff_const (c := c)).mul hs, fun p ↦ by dsimp only; rw [hp p],
    ⟨δ, hδ, fun p hp' ↦ by dsimp only; rw [hz p hp', mul_zero]⟩⟩

private lemma exists_w1p_of_contDiff_layerCell {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (Λ : ℝ) {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : ContDiff ℝ 1 w) :
    ∃ U : TauCeti.W1p volume (layerCellOpens hf hg Λ) 2,
      TauCeti.W1p.value U =ᵐ[volume.restrict (layerCellOpens hf hg Λ)] w ∧
      TauCeti.W1p.gradient U =ᵐ[volume.restrict (layerCellOpens hf hg Λ)] ∇ w :=
  TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := layerCellOpens hf hg Λ) (p := 2)
    isOpen_univ hw.contDiffOn (isBounded_layerCell hf hg Λ).isCompact_closure
    subset_closure (subset_univ _)

/-- Canonical Sobolev restriction to `layerCellOpens hf hg Λ` of a globally `C¹` complex-valued
function `φ : ℝ² → ℂ`. -/
def ofContDiffLayerCell {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ) :
    MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ) :=
  MagneticSchrodinger.ComplexW12.ofPair
    (exists_w1p_of_contDiff_layerCell hf hg Λ (Complex.reCLM.contDiff.comp hφ)).choose
    (exists_w1p_of_contDiff_layerCell hf hg Λ (Complex.imCLM.contDiff.comp hφ)).choose

/-- Pointwise a.e. `L²` value of `ofContDiffLayerCell`. -/
theorem toLp_ofContDiffLayerCell_ae {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ) :
    (MagneticSchrodinger.ComplexW12.toLp (ofContDiffLayerCell hf hg Λ hφ) :
      EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume.restrict (layerCellOpens hf hg Λ)] φ := by
  have hre := (exists_w1p_of_contDiff_layerCell hf hg Λ
    (Complex.reCLM.contDiff.comp hφ)).choose_spec.1
  have him := (exists_w1p_of_contDiff_layerCell hf hg Λ
    (Complex.imCLM.contDiff.comp hφ)).choose_spec.1
  filter_upwards [MagneticSchrodinger.ComplexW12.toLp_apply_ae (ofContDiffLayerCell hf hg Λ hφ),
    hre, him] with p hp hr hi
  rw [hp, MagneticSchrodinger.ComplexW12.rePart_apply, MagneticSchrodinger.ComplexW12.imPart_apply,
    ofContDiffLayerCell, MagneticSchrodinger.ComplexW12.re_ofPair,
    MagneticSchrodinger.ComplexW12.im_ofPair, hr, hi]
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [mul_comm Complex.I]; exact Complex.re_add_im (φ p)

/-- Pointwise a.e. real-part weak gradient of `ofContDiffLayerCell`. -/
theorem reGrad_ofContDiffLayerCell_ae {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ) :
    (MagneticSchrodinger.ComplexW12.reGrad (ofContDiffLayerCell hf hg Λ hφ) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (layerCellOpens hf hg Λ)] ∇ (fun p ↦ (φ p).re) := by
  rw [MagneticSchrodinger.ComplexW12.reGrad_apply, ofContDiffLayerCell,
    MagneticSchrodinger.ComplexW12.re_ofPair]
  exact (exists_w1p_of_contDiff_layerCell hf hg Λ
    (Complex.reCLM.contDiff.comp hφ)).choose_spec.2

/-- Pointwise a.e. imaginary-part weak gradient of `ofContDiffLayerCell`. -/
theorem imGrad_ofContDiffLayerCell_ae {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ) :
    (MagneticSchrodinger.ComplexW12.imGrad (ofContDiffLayerCell hf hg Λ hφ) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (layerCellOpens hf hg Λ)] ∇ (fun p ↦ (φ p).im) := by
  rw [MagneticSchrodinger.ComplexW12.imGrad_apply, ofContDiffLayerCell,
    MagneticSchrodinger.ComplexW12.im_ofPair]
  exact (exists_w1p_of_contDiff_layerCell hf hg Λ
    (Complex.imCLM.contDiff.comp hφ)).choose_spec.2

/-- The Sobolev restriction `ofContDiffLayerCell` of the zero function vanishes. -/
theorem ofContDiffLayerCell_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) : ofContDiffLayerCell hf hg Λ (contDiff_const (c := (0 : ℂ))) = 0 := by
  apply MagneticSchrodinger.ComplexW12.toLp_injective; rw [map_zero]; apply Lp.ext
  filter_upwards [toLp_ofContDiffLayerCell_ae hf hg Λ (contDiff_const (c := (0 : ℂ))),
    Lp.coeFn_zero ℂ 2
      (volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2))))] with p h1 h2
  rw [h1, h2]; rfl

/-- Additivity of `ofContDiffLayerCell` on globally `C¹` complex functions. -/
theorem ofContDiffLayerCell_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h₁ : ContDiff ℝ 1 φ₁) (h₂ : ContDiff ℝ 1 φ₂) :
    ofContDiffLayerCell hf hg Λ (h₁.add h₂) =
      ofContDiffLayerCell hf hg Λ h₁ + ofContDiffLayerCell hf hg Λ h₂ := by
  apply MagneticSchrodinger.ComplexW12.toLp_injective; rw [map_add]; apply Lp.ext
  filter_upwards [toLp_ofContDiffLayerCell_ae hf hg Λ (h₁.add h₂),
    toLp_ofContDiffLayerCell_ae hf hg Λ h₁, toLp_ofContDiffLayerCell_ae hf hg Λ h₂,
    Lp.coeFn_add (MagneticSchrodinger.ComplexW12.toLp (ofContDiffLayerCell hf hg Λ h₁))
      (MagneticSchrodinger.ComplexW12.toLp (ofContDiffLayerCell hf hg Λ h₂))] with p h12 ha hb hadd
  rw [h12, hadd, Pi.add_apply, ha, hb]

/-- Subtractivity of `ofContDiffLayerCell` on globally `C¹` complex functions. -/
theorem ofContDiffLayerCell_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h₁ : ContDiff ℝ 1 φ₁) (h₂ : ContDiff ℝ 1 φ₂) :
    ofContDiffLayerCell hf hg Λ (h₁.sub h₂) =
      ofContDiffLayerCell hf hg Λ h₁ - ofContDiffLayerCell hf hg Λ h₂ := by
  apply MagneticSchrodinger.ComplexW12.toLp_injective; rw [map_sub]; apply Lp.ext
  filter_upwards [toLp_ofContDiffLayerCell_ae hf hg Λ (h₁.sub h₂),
    toLp_ofContDiffLayerCell_ae hf hg Λ h₁, toLp_ofContDiffLayerCell_ae hf hg Λ h₂,
    Lp.coeFn_sub (MagneticSchrodinger.ComplexW12.toLp (ofContDiffLayerCell hf hg Λ h₁))
      (MagneticSchrodinger.ComplexW12.toLp (ofContDiffLayerCell hf hg Λ h₂))] with p h12 ha hb hsub
  rw [h12, hsub, Pi.sub_apply, ha, hb]

/-- Complex scalar homogeneity of `ofContDiffLayerCell` on globally `C¹` complex functions. -/
theorem ofContDiffLayerCell_smul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) (c : ℂ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ) :
    ofContDiffLayerCell hf hg Λ ((contDiff_const (c := c)).mul hφ) =
      c • ofContDiffLayerCell hf hg Λ hφ := by
  apply MagneticSchrodinger.ComplexW12.toLp_injective; rw [map_smul]; apply Lp.ext
  filter_upwards [toLp_ofContDiffLayerCell_ae hf hg Λ ((contDiff_const (c := c)).mul hφ),
    toLp_ofContDiffLayerCell_ae hf hg Λ hφ,
    Lp.coeFn_smul c (MagneticSchrodinger.ComplexW12.toLp (ofContDiffLayerCell hf hg Λ hφ))]
    with p hc hp hsm
  rw [hc, hsm, Pi.smul_apply, smul_eq_mul, hp]

/-- Squared `ComplexW12` norm of `ofContDiffLayerCell hf hg Λ hφ` expressed explicitly as the cell
integral of `‖φ‖² + ‖∇ Re φ‖² + ‖∇ Im φ‖²`. -/
theorem norm_sq_ofContDiffLayerCell_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ) :
    ‖ofContDiffLayerCell hf hg Λ hφ‖ ^ 2 =
      (∫ p in layerCell f g Λ, ‖φ p‖ ^ 2) +
      (∫ p in layerCell f g Λ, ‖∇ (fun q ↦ (φ q).re) p‖ ^ 2) +
      (∫ p in layerCell f g Λ, ‖∇ (fun q ↦ (φ q).im) p‖ ^ 2) := by
  set w := ofContDiffLayerCell hf hg Λ hφ
  have hval : ‖MagneticSchrodinger.ComplexW12.toLp w‖ ^ 2 =
      ∫ p in layerCell f g Λ, ‖φ p‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae <| (toLp_ofContDiffLayerCell_ae hf hg Λ hφ).mono
      fun p hp ↦ by dsimp only [w]; rw [hp]
  have hre : ‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 =
      ∫ p in layerCell f g Λ, ‖∇ (fun q ↦ (φ q).re) p‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae <| (reGrad_ofContDiffLayerCell_ae hf hg Λ hφ).mono
      fun p hp ↦ by dsimp only [w]; rw [hp]
  have him : ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2 =
      ∫ p in layerCell f g Λ, ‖∇ (fun q ↦ (φ q).im) p‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae <| (imGrad_ofContDiffLayerCell_ae hf hg Λ hφ).mono
      fun p hp ↦ by dsimp only [w]; rw [hp]
  rw [MagneticSchrodinger.ComplexW12.norm_sq_eq,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w.re,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w.im,
    ← MagneticSchrodinger.ComplexW12.reGrad_apply, ← MagneticSchrodinger.ComplexW12.imGrad_apply,
    ← hre, ← him, ← hval, MagneticSchrodinger.ComplexW12.norm_toLp_sq]
  ring

/-- Dense core `ℂ`-submodule of restrictions to `layerCellOpens hf hg Λ` of smooth `Λ`-periodic
functions vanishing near the top and bottom profiles. -/
def layerPeriodicSmoothSubmodule {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ) :
    Submodule ℂ (MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)) :=
  Submodule.span ℂ
    {u | ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ),
      u = ofContDiffLayerCell hf hg Λ ((isLayerPeriodicSmoothCutoff_iff.mp hφ).1.of_le (by simp))}

/-- Unapplied definitional equality for `layerPeriodicSmoothSubmodule`. -/
theorem layerPeriodicSmoothSubmodule_def {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) :
    layerPeriodicSmoothSubmodule hf hg Λ =
      Submodule.span ℂ
        {u | ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ),
          u = ofContDiffLayerCell hf hg Λ
            ((isLayerPeriodicSmoothCutoff_iff.mp hφ).1.of_le (by simp))} := by rfl

/-- Closed `ℂ`-submodule of `ComplexW12 volume (layerCellOpens hf hg Λ)` obtained as the
topological closure of smooth `Λ`-periodic functions vanishing near `{y ≤ f(x)} ∪ {y ≥ g(x)}`. -/
def layerPeriodicH10Submodule {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ) :
    Submodule ℂ (MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)) :=
  (layerPeriodicSmoothSubmodule hf hg Λ).topologicalClosure

/-- Unapplied definitional equality for `layerPeriodicH10Submodule`. -/
theorem layerPeriodicH10Submodule_def {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) :
    layerPeriodicH10Submodule hf hg Λ =
      (layerPeriodicSmoothSubmodule hf hg Λ).topologicalClosure := by rfl

/-- The closed subspace `layerPeriodicH10Submodule hf hg Λ` is closed in `ComplexW12`. -/
instance isClosed_layerPeriodicH10Submodule {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) : IsClosed (layerPeriodicH10Submodule hf hg Λ :
      Set (MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ))) :=
  Submodule.isClosed_topologicalClosure _

/-- Periodic Dirichlet Sobolev space `H^1_{0,\mathrm{per}}(Ω_Λ)` on a single grating period cell,
defined as the subtype of `layerPeriodicH10Submodule hf hg Λ`. -/
abbrev LayerPeriodicH10 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ) : Type :=
  layerPeriodicH10Submodule hf hg Λ

/-- Embed a smooth `Λ`-periodic collar-vanishing test function into `LayerPeriodicH10 hf hg Λ`. -/
def ofLayerPeriodicSmoothCutoff {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ) :
    LayerPeriodicH10 hf hg Λ :=
  ⟨ofContDiffLayerCell hf hg Λ ((isLayerPeriodicSmoothCutoff_iff.mp hφ).1.of_le (by simp)),
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, rfl⟩)⟩

@[simp]
theorem coe_ofLayerPeriodicSmoothCutoff {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ) :
    (ofLayerPeriodicSmoothCutoff hf hg Λ hφ :
      MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)) =
      ofContDiffLayerCell hf hg Λ ((isLayerPeriodicSmoothCutoff_iff.mp hφ).1.of_le (by simp)) := by
  rfl

private lemma span_smoothCutoff_representation {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (Λ : ℝ)
    {u : MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)}
    (hu : u ∈ layerPeriodicSmoothSubmodule hf hg Λ) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ),
      u = ofContDiffLayerCell hf hg Λ
        ((isLayerPeriodicSmoothCutoff_iff.mp hφ).1.of_le (by simp)) := by
  rw [layerPeriodicSmoothSubmodule_def] at hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨φ, hφ, rfl⟩; exact ⟨φ, hφ, rfl⟩
  · exact ⟨0, isLayerPeriodicSmoothCutoff_zero f g Λ, (ofContDiffLayerCell_zero hf hg Λ).symm⟩
  · rintro u₁ u₂ _ _ ⟨φ₁, hφ₁, rfl⟩ ⟨φ₂, hφ₂, rfl⟩
    exact ⟨φ₁ + φ₂, isLayerPeriodicSmoothCutoff_add hφ₁ hφ₂,
      (ofContDiffLayerCell_add hf hg Λ _ _).symm⟩
  · rintro c u₁ _ ⟨φ₁, hφ₁, rfl⟩
    exact ⟨fun p ↦ c * φ₁ p, isLayerPeriodicSmoothCutoff_smul c hφ₁,
      (ofContDiffLayerCell_smul hf hg Λ c _).symm⟩

/-- Closed-predicate induction on `LayerPeriodicH10`: if a closed predicate holds on every
`ofLayerPeriodicSmoothCutoff`, then it holds on all of `LayerPeriodicH10`. -/
theorem LayerPeriodicH10.forall_of_smoothCutoff {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (Λ : ℝ) {P : LayerPeriodicH10 hf hg Λ → Prop}
    (hP_closed : IsClosed {u : LayerPeriodicH10 hf hg Λ | P u})
    (hP_cut : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
      (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ),
      P (ofLayerPeriodicSmoothCutoff hf hg Λ hφ))
    (u : LayerPeriodicH10 hf hg Λ) : P u := by
  let S : Set (MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)) :=
    Subtype.val '' {w : LayerPeriodicH10 hf hg Λ | P w}
  have hS_closed : IsClosed S :=
    (isClosed_layerPeriodicH10Submodule hf hg Λ).isClosedEmbedding_subtypeVal.isClosedMap _
      hP_closed
  have hsub : (layerPeriodicSmoothSubmodule hf hg Λ :
      Set (MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ))) ⊆ S := by
    intro w hw
    obtain ⟨φ, hφ, rfl⟩ := span_smoothCutoff_representation hf hg Λ hw
    exact ⟨ofLayerPeriodicSmoothCutoff hf hg Λ hφ, hP_cut φ hφ, rfl⟩
  have hcl : (layerPeriodicH10Submodule hf hg Λ :
      Set (MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ))) ⊆ S := by
    rw [layerPeriodicH10Submodule_def, Submodule.topologicalClosure_coe]
    exact closure_minimal hsub hS_closed
  obtain ⟨w, hwP, hwu⟩ := hcl u.property
  exact (Subtype.ext hwu) ▸ hwP

/-- Continuous `ℂ`-linear `L²` value inclusion `LayerPeriodicH10 hf hg Λ →L[ℂ] L²(Ω_Λ; ℂ)`. -/
def layerPeriodicValL {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ) :
    LayerPeriodicH10 hf hg Λ →L[ℂ]
      MeasureTheory.Lp ℂ 2
        (MeasureTheory.volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))) :=
  MagneticSchrodinger.ComplexW12.toLp.comp (layerPeriodicH10Submodule hf hg Λ).subtypeL

/-- Unapplied definitional equality for `layerPeriodicValL`. -/
theorem layerPeriodicValL_def {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ) :
    layerPeriodicValL hf hg Λ =
      MagneticSchrodinger.ComplexW12.toLp.comp (layerPeriodicH10Submodule hf hg Λ).subtypeL := by
  rfl

@[simp, grind =]
theorem layerPeriodicValL_apply {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ)
    (u : LayerPeriodicH10 hf hg Λ) :
    layerPeriodicValL hf hg Λ u = MagneticSchrodinger.ComplexW12.toLp u.val := by rfl

/-- The `L²` value inclusion `layerPeriodicValL` is contractive pointwise. -/
theorem norm_layerPeriodicValL_apply_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) (u : LayerPeriodicH10 hf hg Λ) :
    ‖layerPeriodicValL hf hg Λ u‖ ≤ ‖u‖ := by
  rw [layerPeriodicValL_apply]; exact MagneticSchrodinger.ComplexW12.norm_toLp_le u.val

/-- The operator norm of `layerPeriodicValL` is at most `1`. -/
theorem norm_layerPeriodicValL_le_one {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) : ‖layerPeriodicValL hf hg Λ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_layerPeriodicValL_apply_le hf hg Λ u

/-- Pointwise a.e. `L²` value of `layerPeriodicValL` on `ofContDiffLayerCell` members. -/
theorem layerPeriodicValL_ofContDiffLayerCell_ae {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (Λ : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hmem : ofContDiffLayerCell hf hg Λ hφ ∈ layerPeriodicH10Submodule hf hg Λ) :
    (layerPeriodicValL hf hg Λ ⟨ofContDiffLayerCell hf hg Λ hφ, hmem⟩ :
      EuclideanSpace ℝ (Fin 2) → ℂ)
      =ᵐ[volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))] φ :=
  toLp_ofContDiffLayerCell_ae hf hg Λ hφ

/-- Pointwise a.e. `L²` value of `layerPeriodicValL` on smooth collar-vanishing cutoffs. -/
theorem layerPeriodicValL_ofLayerPeriodicSmoothCutoff_ae {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (Λ : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ) :
    (layerPeriodicValL hf hg Λ (ofLayerPeriodicSmoothCutoff hf hg Λ hφ) :
      EuclideanSpace ℝ (Fin 2) → ℂ)
      =ᵐ[volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))] φ := by
  rw [layerPeriodicValL_apply, coe_ofLayerPeriodicSmoothCutoff]
  exact toLp_ofContDiffLayerCell_ae hf hg Λ _

/-- Complex coordinate partial derivative equals `(∇ Re φ)_j + i (∇ Im φ)_j` at any
real-differentiable point. -/
theorem grad_re_im_eq_planarPartial {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hd : DifferentiableAt ℝ φ p) (j : Fin 2) :
    ((∇ (fun q ↦ (φ q).re) p j : ℂ) + Complex.I * (∇ (fun q ↦ (φ q).im) p j : ℂ)) =
      Elasticity.planarPartial j φ p := by
  have hre : ∇ (fun q ↦ (φ q).re) p j =
      fderiv ℝ (fun q ↦ (φ q).re) p (Elasticity.planarBasis j) := by
    rw [← inner_gradient_left, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [Elasticity.planarBasis_apply]
  have him : ∇ (fun q ↦ (φ q).im) p j =
      fderiv ℝ (fun q ↦ (φ q).im) p (Elasticity.planarBasis j) := by
    rw [← inner_gradient_left, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [Elasticity.planarBasis_apply]
  have hdf_re : fderiv ℝ (fun q ↦ (φ q).re) p = Complex.reCLM.comp (fderiv ℝ φ p) :=
    (Complex.reCLM.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  have hdf_im : fderiv ℝ (fun q ↦ (φ q).im) p = Complex.imCLM.comp (fderiv ℝ φ p) :=
    (Complex.imCLM.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  rw [hre, him, hdf_re, hdf_im, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I, ← Elasticity.planarPartial_def,
    Complex.re_add_im]

private def planarCoordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private def mulICLM : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).toLinearMap.mkContinuous 1 fun z ↦ by simp

private def reCoordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (planarCoordCLM j)

private def imCoordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  mulICLM.comp (reCoordCLM j)

private def complexW12PartialFun {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ)
    (j : Fin 2) (u : MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)) :
    MeasureTheory.Lp ℂ 2
      (volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))) :=
  let μ := volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))
  (reCoordCLM j).compLpL 2 μ (MagneticSchrodinger.ComplexW12.reGrad u) +
    (imCoordCLM j).compLpL 2 μ (MagneticSchrodinger.ComplexW12.imGrad u)

private lemma complexW12PartialFun_ae {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) (j : Fin 2)
    (u : MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)) :
    (complexW12PartialFun hf hg Λ j u : EuclideanSpace ℝ (Fin 2) → ℂ)
      =ᵐ[volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ (MagneticSchrodinger.ComplexW12.reGrad u p j : ℂ) +
        Complex.I * (MagneticSchrodinger.ComplexW12.imGrad u p j : ℂ) := by
  let μ := volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))
  dsimp only [complexW12PartialFun]
  filter_upwards
    [Lp.coeFn_add ((reCoordCLM j).compLpL 2 μ (MagneticSchrodinger.ComplexW12.reGrad u))
        ((imCoordCLM j).compLpL 2 μ (MagneticSchrodinger.ComplexW12.imGrad u)),
      (reCoordCLM j).coeFn_compLpL (MagneticSchrodinger.ComplexW12.reGrad u),
      (imCoordCLM j).coeFn_compLpL (MagneticSchrodinger.ComplexW12.imGrad u)] with p hadd hre him
  rw [hadd, Pi.add_apply, hre, him]
  rfl

private lemma norm_sq_complexW12PartialFun_sum {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (Λ : ℝ)
    (u : MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)) :
    ‖complexW12PartialFun hf hg Λ 0 u‖ ^ 2 + ‖complexW12PartialFun hf hg Λ 1 u‖ ^ 2 =
      ‖MagneticSchrodinger.ComplexW12.reGrad u‖ ^ 2 +
        ‖MagneticSchrodinger.ComplexW12.imGrad u‖ ^ 2 := by
  let μ := volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))
  have hnorm_j (j : Fin 2) : ‖complexW12PartialFun hf hg Λ j u‖ ^ 2 =
      ∫ p, ((MagneticSchrodinger.ComplexW12.reGrad u p j) ^ 2 +
        (MagneticSchrodinger.ComplexW12.imGrad u p j) ^ 2) ∂μ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae <| (complexW12PartialFun_ae hf hg Λ j u).mono fun p hp ↦ by
      dsimp only; rw [hp, Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]
  have hint_j (j : Fin 2) :
      Integrable (fun p ↦ (MagneticSchrodinger.ComplexW12.reGrad u p j) ^ 2 +
        (MagneticSchrodinger.ComplexW12.imGrad u p j) ^ 2) μ :=
    (Lp.memLp (complexW12PartialFun hf hg Λ j u)).norm.integrable_sq.congr <|
      (complexW12PartialFun_ae hf hg Λ j u).mono fun p hjp ↦ by
        dsimp only; rw [hjp, Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]
  rw [hnorm_j 0, hnorm_j 1, ← integral_add (hint_j 0) (hint_j 1),
    ← Lp.integral_norm_sq_eq_norm_sq (MagneticSchrodinger.ComplexW12.reGrad u),
    ← Lp.integral_norm_sq_eq_norm_sq (MagneticSchrodinger.ComplexW12.imGrad u),
    ← integral_add (Lp.memLp _).norm.integrable_sq (Lp.memLp _).norm.integrable_sq]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  ring

private lemma w1p_gradient_smul {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (r : ℝ)
    (v : TauCeti.W1p volume Ω 2) :
    TauCeti.W1p.gradient (r • v) = r • TauCeti.W1p.gradient v :=
  TauCeti.W1p.gradient.map_smul r v

private lemma complexW12PartialFun_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) (j : Fin 2)
    (u v : MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)) :
    complexW12PartialFun hf hg Λ j (u + v) =
      complexW12PartialFun hf hg Λ j u + complexW12PartialFun hf hg Λ j v := by
  dsimp only [complexW12PartialFun]
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_add,
    ContinuousLinearMap.map_add, ContinuousLinearMap.map_add]
  abel

private lemma imCoord_compLpL_eq_I_smul {μ : Measure (EuclideanSpace ℝ (Fin 2))} (j : Fin 2)
    (g : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) :
    (imCoordCLM j).compLpL 2 μ g = Complex.I • ((reCoordCLM j).compLpL 2 μ g) := by
  refine Lp.ext ?_
  filter_upwards [(imCoordCLM j).coeFn_compLpL g, (reCoordCLM j).coeFn_compLpL g,
    Lp.coeFn_smul Complex.I ((reCoordCLM j).compLpL 2 μ g)] with p him hre hsm
  rw [him, hsm, Pi.smul_apply, hre]; rfl

private lemma complexW12_reGrad_smul {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (c : ℂ)
    (u : MagneticSchrodinger.ComplexW12 volume Ω) :
    MagneticSchrodinger.ComplexW12.reGrad (c • u) =
      c.re • MagneticSchrodinger.ComplexW12.reGrad u -
        c.im • MagneticSchrodinger.ComplexW12.imGrad u := by
  rw [MagneticSchrodinger.ComplexW12.reGrad_apply, MagneticSchrodinger.ComplexW12.re_smul,
    map_sub, w1p_gradient_smul, w1p_gradient_smul,
    MagneticSchrodinger.ComplexW12.reGrad_apply, MagneticSchrodinger.ComplexW12.imGrad_apply]

private lemma complexW12_imGrad_smul {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (c : ℂ)
    (u : MagneticSchrodinger.ComplexW12 volume Ω) :
    MagneticSchrodinger.ComplexW12.imGrad (c • u) =
      c.im • MagneticSchrodinger.ComplexW12.reGrad u +
        c.re • MagneticSchrodinger.ComplexW12.imGrad u := by
  rw [MagneticSchrodinger.ComplexW12.imGrad_apply, MagneticSchrodinger.ComplexW12.im_smul,
    map_add, w1p_gradient_smul, w1p_gradient_smul,
    MagneticSchrodinger.ComplexW12.reGrad_apply, MagneticSchrodinger.ComplexW12.imGrad_apply]

private lemma clm_real_complex_lin {G H : Type*} [AddCommGroup G] [Module ℝ G]
    [AddCommGroup H] [Module ℝ H] [Module ℂ H] [IsScalarTower ℝ ℂ H]
    (L : G →ₗ[ℝ] H) (c : ℂ) (x y : G) :
    L (c.re • x - c.im • y) + Complex.I • L (c.im • x + c.re • y) =
      c • (L x + Complex.I • L y) := by
  rw [L.map_sub, L.map_add, L.map_smul, L.map_smul, L.map_smul, L.map_smul]
  have hcoe : ∀ (r : ℝ) (v : H), r • v = (r : ℂ) • v := fun r v ↦ (algebraMap_smul ℂ r v).symm
  rw [hcoe, hcoe, hcoe, hcoe]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [add_mul, smul_add, add_smul, smul_smul]
  have hI2 : ((c.im : ℂ) * Complex.I) * Complex.I = -(c.im : ℂ) := by
    rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
  rw [hI2, neg_smul, mul_comm Complex.I (c.im : ℂ), mul_comm Complex.I (c.re : ℂ)]; abel

private lemma complexW12PartialFun_smul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) (j : Fin 2) (c : ℂ)
    (u : MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)) :
    complexW12PartialFun hf hg Λ j (c • u) = c • complexW12PartialFun hf hg Λ j u := by
  let μ := volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))
  have hL : ∀ w : MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ),
      complexW12PartialFun hf hg Λ j w =
        ((reCoordCLM j).compLpL 2 μ).toLinearMap (MagneticSchrodinger.ComplexW12.reGrad w) +
          Complex.I • ((reCoordCLM j).compLpL 2 μ).toLinearMap
            (MagneticSchrodinger.ComplexW12.imGrad w) := fun w ↦ by
    dsimp only [complexW12PartialFun]; rw [imCoord_compLpL_eq_I_smul]; rfl
  rw [hL (c • u), hL u, complexW12_reGrad_smul, complexW12_imGrad_smul]
  exact clm_real_complex_lin ((reCoordCLM j).compLpL 2 μ).toLinearMap c _ _

private lemma norm_complexW12PartialFun_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) (j : Fin 2)
    (u : MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ)) :
    ‖complexW12PartialFun hf hg Λ j u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hj_le : ‖complexW12PartialFun hf hg Λ j u‖ ^ 2 ≤
      ‖complexW12PartialFun hf hg Λ 0 u‖ ^ 2 + ‖complexW12PartialFun hf hg Λ 1 u‖ ^ 2 := by
    fin_cases j <;> dsimp <;> linarith [sq_nonneg ‖complexW12PartialFun hf hg Λ 0 u‖,
      sq_nonneg ‖complexW12PartialFun hf hg Λ 1 u‖]
  have hgrad_le : ‖MagneticSchrodinger.ComplexW12.reGrad u‖ ^ 2 +
      ‖MagneticSchrodinger.ComplexW12.imGrad u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [MagneticSchrodinger.ComplexW12.norm_sq_eq,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.re,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.im,
      MagneticSchrodinger.ComplexW12.reGrad_apply,
      MagneticSchrodinger.ComplexW12.imGrad_apply]
    linarith [sq_nonneg ‖TauCeti.W1p.value u.re‖, sq_nonneg ‖TauCeti.W1p.value u.im‖]
  exact hj_le.trans ((norm_sq_complexW12PartialFun_sum hf hg Λ u).le.trans hgrad_le)

private def complexW12PartialL {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ)
    (j : Fin 2) :
    MagneticSchrodinger.ComplexW12 volume (layerCellOpens hf hg Λ) →L[ℂ]
      MeasureTheory.Lp ℂ 2
        (volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))) :=
  LinearMap.mkContinuous
    { toFun := complexW12PartialFun hf hg Λ j
      map_add' := complexW12PartialFun_add hf hg Λ j
      map_smul' := complexW12PartialFun_smul hf hg Λ j }
    1
    (norm_complexW12PartialFun_le hf hg Λ j)

/-- Continuous `ℂ`-linear coordinate partial derivative operator
`∂_j : LayerPeriodicH10 hf hg Λ →L[ℂ] L²(Ω_Λ; ℂ)` sending `u` to `(∇ Re u)_j + i (∇ Im u)_j`. -/
def layerPeriodicPartialL {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ)
    (j : Fin 2) :
    LayerPeriodicH10 hf hg Λ →L[ℂ]
      MeasureTheory.Lp ℂ 2
        (MeasureTheory.volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (complexW12PartialL hf hg Λ j).comp (layerPeriodicH10Submodule hf hg Λ).subtypeL

/-- Pointwise a.e. characterization of `layerPeriodicPartialL` via `reGrad` and `imGrad`. -/
theorem layerPeriodicPartialL_ae {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) (j : Fin 2) (u : LayerPeriodicH10 hf hg Λ) :
    (layerPeriodicPartialL hf hg Λ j u : EuclideanSpace ℝ (Fin 2) → ℂ)
      =ᵐ[volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ (MagneticSchrodinger.ComplexW12.reGrad u.val p j : ℂ) +
        Complex.I * (MagneticSchrodinger.ComplexW12.imGrad u.val p j : ℂ) :=
  complexW12PartialFun_ae hf hg Λ j u.val

/-- Pointwise norm bound `‖layerPeriodicPartialL hf hg Λ j u‖ ≤ ‖u‖`. -/
theorem norm_layerPeriodicPartialL_apply_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) (j : Fin 2) (u : LayerPeriodicH10 hf hg Λ) :
    ‖layerPeriodicPartialL hf hg Λ j u‖ ≤ ‖u‖ := by
  change ‖complexW12PartialL hf hg Λ j u.val‖ ≤ ‖u.val‖
  exact (ContinuousLinearMap.le_opNorm_of_le (complexW12PartialL hf hg Λ j) (le_refl ‖u.val‖)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- The operator norm of `layerPeriodicPartialL` is at most `1`. -/
theorem norm_layerPeriodicPartialL_le_one {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) (j : Fin 2) : ‖layerPeriodicPartialL hf hg Λ j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_layerPeriodicPartialL_apply_le hf hg Λ j u

/-- Pointwise a.e. partial derivative of `ofContDiffLayerCell` under `layerPeriodicPartialL`. -/
theorem layerPeriodicPartialL_ofContDiffLayerCell_ae {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (Λ : ℝ) (j : Fin 2) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ 1 φ)
    (hmem : ofContDiffLayerCell hf hg Λ hφ ∈ layerPeriodicH10Submodule hf hg Λ) :
    (layerPeriodicPartialL hf hg Λ j ⟨ofContDiffLayerCell hf hg Λ hφ, hmem⟩ :
      EuclideanSpace ℝ (Fin 2) → ℂ)
      =ᵐ[volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))]
      Elasticity.planarPartial j φ := by
  filter_upwards [layerPeriodicPartialL_ae hf hg Λ j ⟨ofContDiffLayerCell hf hg Λ hφ, hmem⟩,
    reGrad_ofContDiffLayerCell_ae hf hg Λ hφ, imGrad_ofContDiffLayerCell_ae hf hg Λ hφ]
    with p hp hre him
  rw [hp, hre, him, grad_re_im_eq_planarPartial (hφ.differentiable one_ne_zero p) j]

/-- Pointwise a.e. partial derivative of `ofLayerPeriodicSmoothCutoff` under
`layerPeriodicPartialL`. -/
theorem layerPeriodicPartialL_ofLayerPeriodicSmoothCutoff_ae {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (Λ : ℝ) (j : Fin 2) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : IsLayerPeriodicSmoothCutoff f g Λ φ) :
    (layerPeriodicPartialL hf hg Λ j (ofLayerPeriodicSmoothCutoff hf hg Λ hφ) :
      EuclideanSpace ℝ (Fin 2) → ℂ)
      =ᵐ[volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))]
      Elasticity.planarPartial j φ := by
  have h1 := layerPeriodicPartialL_ofContDiffLayerCell_ae hf hg Λ j
    ((isLayerPeriodicSmoothCutoff_iff.mp hφ).1.of_le (by simp))
    (ofLayerPeriodicSmoothCutoff hf hg Λ hφ).property
  simpa only [ofLayerPeriodicSmoothCutoff] using h1

private lemma layerPeriodicPartialL_apply {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) (j : Fin 2) (u : LayerPeriodicH10 hf hg Λ) :
    layerPeriodicPartialL hf hg Λ j u = complexW12PartialL hf hg Λ j u.val := by rfl

/-- Squared Hilbert norm decomposition
`‖u‖² = ‖J u‖² + ‖∂₀ u‖² + ‖∂₁ u‖²` on `LayerPeriodicH10`. -/
theorem norm_sq_layerPeriodicH10_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) (u : LayerPeriodicH10 hf hg Λ) :
    ‖u‖ ^ 2 = ‖layerPeriodicValL hf hg Λ u‖ ^ 2 +
      ‖layerPeriodicPartialL hf hg Λ 0 u‖ ^ 2 +
      ‖layerPeriodicPartialL hf hg Λ 1 u‖ ^ 2 := by
  change ‖u.val‖ ^ 2 = _
  have hp0 : ‖layerPeriodicPartialL hf hg Λ 0 u‖ = ‖complexW12PartialFun hf hg Λ 0 u.val‖ := by
    rw [layerPeriodicPartialL_apply]; rfl
  have hp1 : ‖layerPeriodicPartialL hf hg Λ 1 u‖ = ‖complexW12PartialFun hf hg Λ 1 u.val‖ := by
    rw [layerPeriodicPartialL_apply]; rfl
  rw [layerPeriodicValL_apply, hp0, hp1, add_assoc, norm_sq_complexW12PartialFun_sum hf hg Λ u.val,
    MagneticSchrodinger.ComplexW12.norm_toLp_sq, MagneticSchrodinger.ComplexW12.norm_sq_eq,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.val.re,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.val.im,
    MagneticSchrodinger.ComplexW12.reGrad_apply, MagneticSchrodinger.ComplexW12.imGrad_apply]
  ring

/-- Complex Hilbert inner product decomposition
`⟪u, v⟫_ℂ = ⟪J u, J v⟫_ℂ + ⟪∂₀ u, ∂₀ v⟫_ℂ + ⟪∂₁ u, ∂₁ v⟫_ℂ` on `LayerPeriodicH10`. -/
theorem inner_layerPeriodicH10_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) (u v : LayerPeriodicH10 hf hg Λ) :
    ⟪u, v⟫_ℂ = ⟪layerPeriodicValL hf hg Λ u, layerPeriodicValL hf hg Λ v⟫_ℂ +
      ⟪layerPeriodicPartialL hf hg Λ 0 u, layerPeriodicPartialL hf hg Λ 0 v⟫_ℂ +
      ⟪layerPeriodicPartialL hf hg Λ 1 u, layerPeriodicPartialL hf hg Λ 1 v⟫_ℂ := by
  let μ := volume.restrict (layerCellOpens hf hg Λ : Set (EuclideanSpace ℝ (Fin 2)))
  let Φ : LayerPeriodicH10 hf hg Λ →ₗ[ℂ]
      WithLp 2 (Lp ℂ 2 μ × WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)) :=
    { toFun := fun w ↦ WithLp.toLp 2 (layerPeriodicValL hf hg Λ w,
        WithLp.toLp 2 (layerPeriodicPartialL hf hg Λ 0 w, layerPeriodicPartialL hf hg Λ 1 w))
      map_add' := fun w₁ w₂ ↦ by simp only [map_add]; rfl
      map_smul' := fun c w ↦ by simp only [map_smul, RingHom.id_apply]; rfl }
  have hnorm : ∀ w : LayerPeriodicH10 hf hg Λ, ‖Φ w‖ = ‖w‖ := fun w ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_layerPeriodicH10_eq hf hg Λ w]
    change ‖WithLp.toLp 2 (layerPeriodicValL hf hg Λ w,
      WithLp.toLp 2 (layerPeriodicPartialL hf hg Λ 0 w, layerPeriodicPartialL hf hg Λ 1 w))‖ ^ 2 =
      _
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]; ring
  have hinner := ((LinearMap.norm_map_iff_inner_map_map Φ).mp hnorm u v).symm
  simpa only [Φ, LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_inner_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, add_assoc] using hinner

/-! ### 3. Strip Poincaré Inequality on `LayerPeriodicH10` -/

private def planarToProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma planarToProdEquiv_symm_apply (q : ℝ × ℝ) :
    planarToProdEquiv.symm q = Elasticity.planarRealVecMk q.1 q.2 := by
  apply Elasticity.euclideanRealFinTwo_ext <;> rfl

private lemma measurePreserving_planarToProdEquiv_symm :
    MeasurePreserving planarToProdEquiv.symm (volume.prod volume) volume := by
  have h1 : MeasurePreserving planarToProdEquiv volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  exact h1.symm planarToProdEquiv

private lemma layerCell_slice_integral_eq {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] {f g : ℝ → ℝ} (Λ : ℝ) (F : EuclideanSpace ℝ (Fin 2) → F₀) (x : ℝ) :
    (∫ y : ℝ, (layerCell f g Λ).indicator F (planarToProdEquiv.symm (x, y))) =
      (Ioo 0 Λ).indicator
        (fun x ↦ ∫ y in Ioo (f x) (g x), F (Elasticity.planarRealVecMk x y)) x := by
  by_cases hx : x ∈ Ioo 0 Λ
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Ioo]
    congr 1; ext y; rw [planarToProdEquiv_symm_apply]
    by_cases hy : y ∈ Ioo (f x) (g x)
    · have hmem : Elasticity.planarRealVecMk x y ∈ layerCell f g Λ := ⟨hx.1, hx.2, hy.1, hy.2⟩
      rw [indicator_of_mem hmem, indicator_of_mem hy]
    · have hnmem : Elasticity.planarRealVecMk x y ∉ layerCell f g Λ :=
        fun h ↦ hy ⟨h.2.2.1, h.2.2.2⟩
      rw [indicator_of_notMem hnmem, indicator_of_notMem hy]
  · rw [indicator_of_notMem hx]
    simp [planarToProdEquiv_symm_apply,
      fun y ↦ indicator_of_notMem (fun h : Elasticity.planarRealVecMk x y ∈ layerCell f g Λ ↦
        hx ⟨h.1, h.2.1⟩) F]

private lemma setIntegral_layerCell_eq_iterated {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → F₀} (hInt : IntegrableOn F (layerCell f g Λ) volume) :
    ∫ p in layerCell f g Λ, F p =
      ∫ x in Ioo 0 Λ, ∫ y in Ioo (f x) (g x), F (Elasticity.planarRealVecMk x y) := by
  have hmCell : MeasurableSet (layerCell f g Λ) := (isOpen_layerCell hf hg Λ).measurableSet
  have hcomp : Integrable (fun z : ℝ × ℝ ↦ (layerCell f g Λ).indicator F
      (planarToProdEquiv.symm z)) (volume.prod volume) :=
    (measurePreserving_planarToProdEquiv_symm.integrable_comp_emb
      planarToProdEquiv.symm.measurableEmbedding).mpr ((integrable_indicator_iff hmCell).mpr hInt)
  rw [← integral_indicator hmCell, ← measurePreserving_planarToProdEquiv_symm.integral_comp
      planarToProdEquiv.symm.measurableEmbedding, integral_prod _ hcomp]
  simp_rw [layerCell_slice_integral_eq]
  exact integral_indicator measurableSet_Ioo

private lemma hasDerivAt_vertical_slice {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (x y : ℝ) :
    HasDerivAt (fun s ↦ ψ (Elasticity.planarRealVecMk x s))
      (∇ ψ (Elasticity.planarRealVecMk x y) 1) y := by
  have hlin : (fun s : ℝ ↦ Elasticity.planarRealVecMk x s) =
      fun s : ℝ ↦ Elasticity.planarRealVecMk x 0 + s • Elasticity.planarBasis 1 := by
    ext s i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
  have hcurve : HasDerivAt (fun s : ℝ ↦ Elasticity.planarRealVecMk x s)
      (Elasticity.planarBasis 1) y := by
    rw [hlin]
    simpa using ((hasDerivAt_id y).smul_const (Elasticity.planarBasis 1)).const_add
      (Elasticity.planarRealVecMk x 0)
  have hval : fderiv ℝ ψ (Elasticity.planarRealVecMk x y) (Elasticity.planarBasis 1) =
      ∇ ψ (Elasticity.planarRealVecMk x y) 1 := by
    rw [← inner_gradient_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp [Elasticity.planarBasis_apply]
  exact hval ▸
    (hψ.differentiable one_ne_zero (Elasticity.planarRealVecMk x y)).hasFDerivAt.comp_hasDerivAt
      y hcurve

private lemma one_dim_poincare_slice {a b : ℝ} {h : ℝ → ℝ} (hab : a ≤ b)
    (hh : ContDiff ℝ 1 h) (hha : h a = 0) :
    ∫ y in Ioo a b, (h y) ^ 2 ≤ (b - a) ^ 2 * ∫ t in Ioo a b, (deriv h t) ^ 2 := by
  have hpt : ∀ y ∈ Ioo a b, (h y) ^ 2 ≤ (b - a) * ∫ t in Ioo a b, (deriv h t) ^ 2 := by
    intro y hy
    have hay : a ≤ y := hy.1.le
    have hcont_d : Continuous (deriv h) := hh.continuous_deriv le_rfl
    have hftc : ∫ t in a..y, deriv h t = h y := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hh.differentiable one_ne_zero t).hasDerivAt)
        (hcont_d.intervalIntegrable a y), hha, sub_zero]
    have hsub : Ioc a y ⊆ Ioo a b := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hy.2⟩
    have hint_ab : IntegrableOn (fun t ↦ (deriv h t) ^ 2) (Ioo a b) volume :=
      (hcont_d.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have : IsFiniteMeasure (volume.restrict (Ioc a y)) :=
      isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hmem_d : MemLp (deriv h) 2 (volume.restrict (Ioc a y)) :=
      (memLp_two_iff_integrable_sq hcont_d.aestronglyMeasurable).mpr (hint_ab.mono_set hsub)
    have hmem_1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc a y)) := memLp_const 1
    have hcs := abs_real_inner_le_norm (hmem_1.toLp (fun _ ↦ (1 : ℝ))) (hmem_d.toLp (deriv h))
    have hn1 : ‖hmem_1.toLp (fun _ ↦ (1 : ℝ))‖ ^ 2 = y - a := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hcongr : ∫ t in Ioc a y, ‖hmem_1.toLp (fun _ ↦ (1 : ℝ)) t‖ ^ 2 =
          ∫ _ in Ioc a y, (1 : ℝ) := integral_congr_ae <| by
        filter_upwards [hmem_1.coeFn_toLp] with t ht; rw [ht]; norm_num
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hay]
    have hnd : ‖hmem_d.toLp (deriv h)‖ ^ 2 = ∫ t in Ioc a y, (deriv h t) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
      filter_upwards [hmem_d.coeFn_toLp] with t ht; rw [ht, Real.norm_eq_abs, sq_abs]
    have hinner_eq : ⟪hmem_1.toLp (fun _ ↦ (1 : ℝ)), hmem_d.toLp (deriv h)⟫_ℝ = h y := by
      rw [L2.inner_def, ← hftc, intervalIntegral.integral_of_le hay]; refine integral_congr_ae ?_
      filter_upwards [hmem_1.coeFn_toLp, hmem_d.coeFn_toLp] with t h1t hdt
      rw [h1t, hdt, RCLike.inner_apply, conj_trivial, mul_one]
    rw [hinner_eq] at hcs
    have hsq_le := pow_le_pow_left₀ (abs_nonneg (h y)) hcs 2
    rw [sq_abs, mul_pow, hn1, hnd] at hsq_le
    have hmono := setIntegral_mono_set hint_ab (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hsub.eventuallySubset
    have hya : y - a ≤ b - a := by linarith [hy.2]
    have hnn : 0 ≤ ∫ t in Ioo a b, (deriv h t) ^ 2 := integral_nonneg (fun _ ↦ sq_nonneg _)
    nlinarith [hy.1]
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hint_c : IntegrableOn
      (fun _ : ℝ ↦ (b - a) * ∫ t in Ioo a b, (deriv h t) ^ 2) (Ioo a b) volume :=
    integrable_const _
  have hint_h : IntegrableOn (fun y ↦ (h y) ^ 2) (Ioo a b) volume :=
    ((hh.continuous.pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint_le := setIntegral_mono_on hint_h hint_c measurableSet_Ioo hpt
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab] at hint_le
  linarith

private lemma integrableOn_iterated_layerCell {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Λ : ℝ) {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hInt : IntegrableOn F (layerCell f g Λ) volume) :
    IntegrableOn (fun x ↦ ∫ y in Ioo (f x) (g x), F (Elasticity.planarRealVecMk x y))
      (Ioo 0 Λ) volume := by
  have hmCell : MeasurableSet (layerCell f g Λ) := (isOpen_layerCell hf hg Λ).measurableSet
  have hcomp : Integrable (fun z : ℝ × ℝ ↦ (layerCell f g Λ).indicator F
      (planarToProdEquiv.symm z)) (volume.prod volume) :=
    (measurePreserving_planarToProdEquiv_symm.integrable_comp_emb
      planarToProdEquiv.symm.measurableEmbedding).mpr ((integrable_indicator_iff hmCell).mpr hInt)
  rw [← integrable_indicator_iff measurableSet_Ioo]
  exact hcomp.integral_prod_left.congr (Eventually.of_forall (layerCell_slice_integral_eq Λ F))

private lemma real_smooth_layerCell_poincare {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Λ H : ℝ} (_hH : 0 ≤ H) (hfg : ∀ x ∈ Ioo 0 Λ, f x ≤ g x ∧ g x - f x ≤ H)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_bot : ∀ x ∈ Ioo 0 Λ, ψ (Elasticity.planarRealVecMk x (f x)) = 0) :
    ∫ p in layerCell f g Λ, (ψ p) ^ 2 ≤ H ^ 2 * ∫ p in layerCell f g Λ, ‖∇ ψ p‖ ^ 2 := by
  have hb := isBounded_layerCell hf hg Λ
  have hint_val : IntegrableOn (fun p ↦ (ψ p) ^ 2) (layerCell f g Λ) volume :=
    (hψ.continuous.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure
      |>.mono_set subset_closure
  have hint_grad : IntegrableOn (fun p ↦ ‖∇ ψ p‖ ^ 2) (layerCell f g Λ) volume :=
    ((hψ.continuous_gradient one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
      hb.isCompact_closure |>.mono_set subset_closure
  rw [setIntegral_layerCell_eq_iterated hf hg Λ hint_val,
    setIntegral_layerCell_eq_iterated hf hg Λ hint_grad, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_iterated_layerCell hf hg Λ hint_val)
    ((integrableOn_iterated_layerCell hf hg Λ hint_grad).const_mul (H ^ 2))
    measurableSet_Ioo fun x hx ↦ ?_
  have haff : ContDiff ℝ 1 (fun y : ℝ ↦ Elasticity.planarRealVecMk x y) := by
    have heq : (fun y : ℝ ↦ Elasticity.planarRealVecMk x y) =
        fun y : ℝ ↦ Elasticity.planarRealVecMk x 0 + y • Elasticity.planarBasis 1 := by
      ext y i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
    rw [heq]; fun_prop
  have hslice_smooth : ContDiff ℝ 1 (fun y ↦ ψ (Elasticity.planarRealVecMk x y)) := hψ.comp haff
  have hd_eq : ∀ y : ℝ, deriv (fun s ↦ ψ (Elasticity.planarRealVecMk x s)) y =
      ∇ ψ (Elasticity.planarRealVecMk x y) 1 := fun y ↦ (hasDerivAt_vertical_slice hψ x y).deriv
  have hpoinc := one_dim_poincare_slice (hfg x hx).1 hslice_smooth (hψ_bot x hx)
  have hHsq : (g x - f x) ^ 2 ≤ H ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (hfg x hx).1) (hfg x hx).2 2
  have hd_le_grad : ∫ y in Ioo (f x) (g x),
      (deriv (fun s ↦ ψ (Elasticity.planarRealVecMk x s)) y) ^ 2 ≤
      ∫ y in Ioo (f x) (g x), ‖∇ ψ (Elasticity.planarRealVecMk x y)‖ ^ 2 := by
    refine setIntegral_mono_on
      (((hslice_smooth.continuous_deriv le_rfl).pow 2).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
      ((((hψ.continuous_gradient one_ne_zero).comp haff.continuous).norm.pow 2
        ).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun y _ ↦ ?_
    rw [hd_eq y]; set v := ∇ ψ (Elasticity.planarRealVecMk x y)
    rw [← Elasticity.planarRealVecMk_eta v, Elasticity.norm_sq_planarRealVecMk]
    simp only [Elasticity.planarRealVecMk_one_apply]; linarith [sq_nonneg (v 0)]
  have hnn : 0 ≤ ∫ y in Ioo (f x) (g x),
      (deriv (fun s ↦ ψ (Elasticity.planarRealVecMk x s)) y) ^ 2 :=
    integral_nonneg (fun _ ↦ sq_nonneg _)
  calc ∫ y in Ioo (f x) (g x), (ψ (Elasticity.planarRealVecMk x y)) ^ 2
      ≤ (g x - f x) ^ 2 * ∫ y in Ioo (f x) (g x),
          (deriv (fun s ↦ ψ (Elasticity.planarRealVecMk x s)) y) ^ 2 := hpoinc
    _ ≤ H ^ 2 * ∫ y in Ioo (f x) (g x),
          (deriv (fun s ↦ ψ (Elasticity.planarRealVecMk x s)) y) ^ 2 :=
        mul_le_mul_of_nonneg_right hHsq hnn
    _ ≤ H ^ 2 * ∫ y in Ioo (f x) (g x), ‖∇ ψ (Elasticity.planarRealVecMk x y)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hd_le_grad (sq_nonneg H)

/-- **Strip Poincaré inequality on `LayerPeriodicH10`**: for a periodic layer of period `Λ > 0`
bounded by `C²` `Λ`-periodic profiles `f < g`, the full `ComplexW12` norm on
`LayerPeriodicH10 hf hg Λ` is controlled by the `L²` norm of the weak gradient. -/
theorem exists_layerPeriodicH10_poincare {f g : ℝ → ℝ} {Λ : ℝ} (_hΛ : 0 < Λ)
    (_hf_per : f.Periodic Λ) (_hg_per : g.Periodic Λ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfg : ∀ x, f x < g x) :
    ∃ c_P > 0, ∀ u : LayerPeriodicH10 hf.continuous hg.continuous Λ,
      c_P * ‖(u : MagneticSchrodinger.ComplexW12 MeasureTheory.volume
        (layerCellOpens hf.continuous hg.continuous Λ))‖ ^ 2 ≤
        ‖MagneticSchrodinger.ComplexW12.reGrad
          (u : MagneticSchrodinger.ComplexW12 MeasureTheory.volume
            (layerCellOpens hf.continuous hg.continuous Λ))‖ ^ 2 +
          ‖MagneticSchrodinger.ComplexW12.imGrad
            (u : MagneticSchrodinger.ComplexW12 MeasureTheory.volume
              (layerCellOpens hf.continuous hg.continuous Λ))‖ ^ 2 := by
  let Ω := layerCellOpens hf.continuous hg.continuous Λ
  let W := MagneticSchrodinger.ComplexW12 MeasureTheory.volume Ω
  obtain ⟨H₀, hH₀⟩ := (isCompact_Icc (a := 0) (b := Λ)).exists_bound_of_continuousOn
    (hg.continuous.sub hf.continuous).continuousOn
  set H : ℝ := max H₀ 1
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_right H₀ 1)
  have hfg_H : ∀ x ∈ Ioo 0 Λ, f x ≤ g x ∧ g x - f x ≤ H := fun x hx ↦ by
    have hb := hH₀ x ⟨hx.1.le, hx.2.le⟩; rw [Real.norm_eq_abs] at hb
    exact ⟨(hfg x).le, (le_abs_self _).trans (hb.trans (le_max_left H₀ 1))⟩
  set c_P : ℝ := (1 + H ^ 2)⁻¹
  have hc_P : 0 < c_P := inv_pos.mpr (by positivity)
  refine ⟨c_P, hc_P, fun u ↦ ?_⟩
  have hclosed : IsClosed {w : LayerPeriodicH10 hf.continuous hg.continuous Λ |
      c_P * ‖(w : W)‖ ^ 2 ≤
        ‖MagneticSchrodinger.ComplexW12.reGrad (w : W)‖ ^ 2 +
          ‖MagneticSchrodinger.ComplexW12.imGrad (w : W)‖ ^ 2} :=
    isClosed_le (continuous_const.mul ((continuous_subtypeVal.norm).pow 2))
      (((MagneticSchrodinger.ComplexW12.reGrad.continuous.comp continuous_subtypeVal).norm.pow 2
        ).add ((MagneticSchrodinger.ComplexW12.imGrad.continuous.comp
          continuous_subtypeVal).norm.pow 2))
  refine LayerPeriodicH10.forall_of_smoothCutoff hf.continuous hg.continuous Λ hclosed
    (fun φ hφ ↦ ?_) u
  obtain ⟨hφ_sm, -, δ, hδ_pos, hφ_zero⟩ := isLayerPeriodicSmoothCutoff_iff.mp hφ
  have hφ1 : ContDiff ℝ 1 φ := hφ_sm.of_le (by simp)
  set w : W := ofContDiffLayerCell hf.continuous hg.continuous Λ hφ1
  have hre1 : ContDiff ℝ 1 (fun p ↦ (φ p).re) := Complex.reCLM.contDiff.comp hφ1
  have him1 : ContDiff ℝ 1 (fun p ↦ (φ p).im) := Complex.imCLM.contDiff.comp hφ1
  have hbdry : ∀ x : ℝ, φ (Elasticity.planarRealVecMk x (f x)) = 0 := fun x ↦
    hφ_zero _ (Or.inl (by simp; linarith))
  have hre_poinc := real_smooth_layerCell_poincare hf.continuous hg.continuous hH_pos.le hfg_H
    hre1 (fun x _ ↦ by simp [hbdry x])
  have him_poinc := real_smooth_layerCell_poincare hf.continuous hg.continuous hH_pos.le hfg_H
    him1 (fun x _ ↦ by simp [hbdry x])
  have hre_grad_norm : ‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 =
      ∫ p in layerCell f g Λ, ‖∇ (fun q ↦ (φ q).re) p‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae <|
      (reGrad_ofContDiffLayerCell_ae hf.continuous hg.continuous Λ hφ1).mono
        fun p hp ↦ by dsimp only [w]; rw [hp]
  have him_grad_norm : ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2 =
      ∫ p in layerCell f g Λ, ‖∇ (fun q ↦ (φ q).im) p‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae <|
      (imGrad_ofContDiffLayerCell_ae hf.continuous hg.continuous Λ hφ1).mono
        fun p hp ↦ by dsimp only [w]; rw [hp]
  have hval_eq : ∫ p in layerCell f g Λ, ‖φ p‖ ^ 2 =
      (∫ p in layerCell f g Λ, ((φ p).re) ^ 2) + ∫ p in layerCell f g Λ, ((φ p).im) ^ 2 := by
    have hb := (isBounded_layerCell hf.continuous hg.continuous Λ).isCompact_closure
    have hre_i : IntegrableOn (fun p ↦ ((φ p).re) ^ 2) (layerCell f g Λ) volume :=
      (hre1.continuous.pow 2).continuousOn.integrableOn_compact hb |>.mono_set subset_closure
    have him_i : IntegrableOn (fun p ↦ ((φ p).im) ^ 2) (layerCell f g Λ) volume :=
      (him1.continuous.pow 2).continuousOn.integrableOn_compact hb |>.mono_set subset_closure
    rw [← integral_add hre_i him_i]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp only; rw [Complex.sq_norm, Complex.normSq_apply]; ring)
  have hw_sq := norm_sq_ofContDiffLayerCell_eq hf.continuous hg.continuous Λ hφ1
  change c_P * ‖w‖ ^ 2 ≤
    ‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 +
      ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2
  have hw_le : ‖w‖ ^ 2 ≤ (1 + H ^ 2) *
      (‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 +
        ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2) := by
    rw [hw_sq, hval_eq, hre_grad_norm, him_grad_norm]; linarith
  have h1H : 0 < 1 + H ^ 2 := by positivity
  calc c_P * ‖w‖ ^ 2
      ≤ c_P * ((1 + H ^ 2) * (‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 +
          ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hw_le hc_P.le
    _ = ‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 +
          ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2 := by
        simp only [c_P]; field_simp [h1H.ne']

/-! ### 4. Compact Value Inclusion on `LayerPeriodicH10` -/

private def layerUnitRect (Λ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (planarCoordCLM 0).prod (planarCoordCLM 1) ⁻¹' (Ioo 0 Λ ×ˢ Ioo 0 1)

private lemma isOpen_layerUnitRect (Λ : ℝ) : IsOpen (layerUnitRect Λ) :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage ((planarCoordCLM 0).prod (planarCoordCLM 1)).continuous

private def layerUnitRectOpens (Λ : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨layerUnitRect Λ, isOpen_layerUnitRect Λ⟩

private lemma convex_layerUnitRect (Λ : ℝ) : Convex ℝ (layerUnitRect Λ) :=
  ((convex_Ioo 0 Λ).prod (convex_Ioo 0 1)).linear_preimage
    ((planarCoordCLM 0).prod (planarCoordCLM 1)).toLinearMap

private lemma isBounded_layerUnitRect {Λ : ℝ} (hΛ : 0 < Λ) : IsBounded (layerUnitRect Λ) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Λ + 1, fun q hq ↦ ?_⟩
  rcases hq with ⟨⟨hq0a, hq0b⟩, ⟨hq1a, hq1b⟩⟩
  change 0 < q 0 at hq0a; change q 0 < Λ at hq0b; change 0 < q 1 at hq1a; change q 1 < 1 at hq1b
  rw [← Elasticity.planarRealVecMk_eta q]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [Elasticity.norm_sq_planarRealVecMk]; nlinarith

private lemma isCompactOperator_valueL_layerUnitRect {Λ : ℝ} (hΛ : 0 < Λ) :
    IsCompactOperator
      (TauCeti.W1p.value (mu := volume) (Omega := layerUnitRectOpens Λ) (p := 2)) := by
  let ν : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hν : ‖ν‖ = 1 := by simp [ν]
  let E := (ℝ ∙ ν)ᗮ
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) :=
    (ℝ ∙ ν).orthogonalDecomposition.trans
      (LinearIsometryEquiv.withLpProdCongr 2
        (LinearIsometryEquiv.toSpanUnitSingleton ν hν).symm (LinearIsometryEquiv.refl ℝ E))
  let g_iso : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) := e.toAffineIsometryEquiv
  let R := layerUnitRectOpens Λ
  let Ω' : Opens (WithLp 2 (ℝ × E)) :=
    ⟨g_iso '' (R : Set (EuclideanSpace ℝ (Fin 2))), g_iso.toHomeomorph.isOpenMap _ R.isOpen⟩
  obtain ⟨L, hLD⟩ := Convex.exists_isLipschitzDomainWith_image_of_isBounded
    (convex_layerUnitRect Λ) R.isOpen (isBounded_layerUnitRect hΛ) g_iso
  have hK' : IsCompactOperator (TauCeti.W1p.value (mu := volume) (Omega := Ω') (p := 2)) :=
    TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomainWith hLD
      (g_iso.lipschitzWith.isBounded_image (isBounded_layerUnitRect hΛ))
  have hΩ'Ω : (Ω' : Set (WithLp 2 (ℝ × E))) =
      g_iso.symm ⁻¹' (R : Set (EuclideanSpace ℝ (Fin 2))) := g_iso.toEquiv.image_eq_preimage_symm _
  have hΩΩ' : (R : Set (EuclideanSpace ℝ (Fin 2))) = e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × E))) :=
    (e.injective.preimage_image _).symm
  have hmp : MeasurePreserving e (volume.restrict (R : Set (EuclideanSpace ℝ (Fin 2))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) := by
    have h1 := e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    rwa [← hΩΩ'] at h1
  let pullL : TauCeti.W1p volume R 2 →L[ℝ] TauCeti.W1p volume Ω' 2 :=
    TauCeti.W1p.compAffineIsometryEquivL g_iso.symm hΩ'Ω
  let pushLpL : Lp ℝ 2 (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (R : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e hmp).toContinuousLinearMap
  have hfac : TauCeti.W1p.value (mu := volume) (Omega := R) (p := 2) =
      pushLpL.comp ((TauCeti.W1p.value (mu := volume) (Omega := Ω') (p := 2)).comp pullL) := by
    ext1 u; refine Lp.ext ?_
    simp only [ContinuousLinearMap.comp_apply]
    filter_upwards [Lp.coeFn_compMeasurePreserving (TauCeti.W1p.value (pullL u)) hmp,
      hmp.quasiMeasurePreserving.ae
        (TauCeti.W1p.value_compAffineIsometryEquivL_ae g_iso.symm hΩ'Ω u)] with x h1 h2
    change TauCeti.W1p.value u x =
      (Lp.compMeasurePreserving e hmp (TauCeti.W1p.value (pullL u)) : _ → ℝ) x
    rw [h1, Function.comp_apply, h2]
    change TauCeti.W1p.value u x = TauCeti.W1p.value u (g_iso.symm (g_iso x))
    rw [g_iso.symm_apply_apply]
  rw [hfac]; exact (hK'.comp_clm pullL).clm_comp pushLpL

private def layerUnflatten (f g : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Elasticity.planarRealVecMk (q 0) (f (q 0) + q 1 * (g (q 0) - f (q 0)))

private def layerFlatten (f g : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Elasticity.planarRealVecMk (p 0) ((p 1 - f (p 0)) / (g (p 0) - f (p 0)))

private lemma layerUnflatten_contDiff {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (layerUnflatten f g) := by
  have heq : layerUnflatten f g = fun q ↦
      (planarCoordCLM 0 q) • Elasticity.planarBasis 0 +
        (f (planarCoordCLM 0 q) + planarCoordCLM 1 q *
          (g (planarCoordCLM 0 q) - f (planarCoordCLM 0 q))) • Elasticity.planarBasis 1 := by
    ext q i; fin_cases i <;> simp [layerUnflatten, planarCoordCLM, Elasticity.planarBasis_apply]
  rw [heq]
  exact ((planarCoordCLM 0).contDiff.smul contDiff_const).add
    (((hf.comp (planarCoordCLM 0).contDiff).add ((planarCoordCLM 1).contDiff.mul
      ((hg.comp (planarCoordCLM 0).contDiff).sub (hf.comp (planarCoordCLM 0).contDiff)))).smul
      contDiff_const)

private lemma layerFlatten_contDiff {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfg : ∀ x, f x < g x) : ContDiff ℝ 2 (layerFlatten f g) := by
  have heq : layerFlatten f g = fun p ↦
      (planarCoordCLM 0 p) • Elasticity.planarBasis 0 +
        ((planarCoordCLM 1 p - f (planarCoordCLM 0 p)) /
          (g (planarCoordCLM 0 p) - f (planarCoordCLM 0 p))) • Elasticity.planarBasis 1 := by
    ext p i; fin_cases i <;> simp [layerFlatten, planarCoordCLM, Elasticity.planarBasis_apply]
  rw [heq]
  exact ((planarCoordCLM 0).contDiff.smul contDiff_const).add
    ((((planarCoordCLM 1).contDiff.sub (hf.comp (planarCoordCLM 0).contDiff)).div
      ((hg.comp (planarCoordCLM 0).contDiff).sub (hf.comp (planarCoordCLM 0).contDiff))
      fun p ↦ sub_ne_zero.mpr (hfg (p 0)).ne').smul contDiff_const)

private lemma layerFlatten_layerUnflatten {f g : ℝ → ℝ} (hfg : ∀ x, f x < g x)
    (q : EuclideanSpace ℝ (Fin 2)) : layerFlatten f g (layerUnflatten f g q) = q := by
  have hne : g (q 0) - f (q 0) ≠ 0 := sub_ne_zero.mpr (hfg (q 0)).ne'
  apply Elasticity.euclideanRealFinTwo_ext (by simp [layerFlatten, layerUnflatten])
  simp only [layerFlatten, layerUnflatten, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply]
  field_simp [hne]; ring

private lemma layerUnflatten_layerFlatten {f g : ℝ → ℝ} (hfg : ∀ x, f x < g x)
    (p : EuclideanSpace ℝ (Fin 2)) : layerUnflatten f g (layerFlatten f g p) = p := by
  have hne : g (p 0) - f (p 0) ≠ 0 := sub_ne_zero.mpr (hfg (p 0)).ne'
  apply Elasticity.euclideanRealFinTwo_ext (by simp [layerFlatten, layerUnflatten])
  simp only [layerFlatten, layerUnflatten, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply]
  field_simp [hne]; ring

private lemma mapsTo_layerUnflatten {f g : ℝ → ℝ} (hfg : ∀ x, f x < g x) (Λ : ℝ) :
    MapsTo (layerUnflatten f g) (layerUnitRect Λ) (layerCell f g Λ) := by
  rintro q ⟨⟨hq0a, hq0b⟩, ⟨hq1a, hq1b⟩⟩
  change 0 < q 0 at hq0a; change q 0 < Λ at hq0b; change 0 < q 1 at hq1a; change q 1 < 1 at hq1b
  have hd : 0 < g (q 0) - f (q 0) := sub_pos.mpr (hfg (q 0))
  refine ⟨hq0a, hq0b, ?_, ?_⟩ <;>
    simp only [layerUnflatten, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply]
  · linarith [mul_pos hq1a hd]
  · nlinarith

private lemma mapsTo_layerFlatten {f g : ℝ → ℝ} (hfg : ∀ x, f x < g x) (Λ : ℝ) :
    MapsTo (layerFlatten f g) (layerCell f g Λ) (layerUnitRect Λ) := fun p hp ↦ by
  have hd : 0 < g (p 0) - f (p 0) := sub_pos.mpr (hfg (p 0))
  refine ⟨⟨hp.1, hp.2.1⟩, ⟨?_, ?_⟩⟩
  · change 0 < (p 1 - f (p 0)) / (g (p 0) - f (p 0)); exact div_pos (sub_pos.mpr hp.2.2.1) hd
  · change (p 1 - f (p 0)) / (g (p 0) - f (p 0)) < 1; rw [div_lt_one hd]; linarith [hp.2.2.2]

private lemma fderiv_layerUnflatten_det {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (layerUnflatten f g) q).det = g (q 0) - f (q 0) := by
  let c0 := planarCoordCLM 0; let c1 := planarCoordCLM 1
  have hc0 : ∀ p, c0 p = p 0 := fun _ ↦ rfl; have hc1 : ∀ p, c1 p = p 1 := fun _ ↦ rfl
  have hf0 : HasFDerivAt (fun p ↦ f (p 0)) ((deriv f (q 0)) • c0) q :=
    (((hf.differentiable (by decide) (q 0)).hasDerivAt.hasFDerivAt).comp q
      c0.hasFDerivAt).congr_fderiv (by ext v; simp [mul_comm])
  have hg0 : HasFDerivAt (fun p ↦ g (p 0)) ((deriv g (q 0)) • c0) q :=
    (((hg.differentiable (by decide) (q 0)).hasDerivAt.hasFDerivAt).comp q
      c0.hasFDerivAt).congr_fderiv (by ext v; simp [mul_comm])
  let dy : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (deriv f (q 0)) • c0 +
      (c1 q • ((deriv g (q 0)) • c0 - (deriv f (q 0)) • c0) + (g (q 0) - f (q 0)) • c1)
  have hsum : HasFDerivAt (fun p ↦ f (p 0) + p 1 * (g (p 0) - f (p 0))) dy q :=
    hf0.add (c1.hasFDerivAt.mul (hg0.sub hf0))
  have heq : layerUnflatten f g = fun p ↦
      c0 p • Elasticity.planarBasis 0 +
        (f (p 0) + p 1 * (g (p 0) - f (p 0))) • Elasticity.planarBasis 1 := by
    ext p i; fin_cases i <;> simp [layerUnflatten, Elasticity.planarBasis_apply, hc0]
  have hF : HasFDerivAt (layerUnflatten f g)
      (c0.smulRight (Elasticity.planarBasis 0) + dy.smulRight (Elasticity.planarBasis 1)) q := by
    rw [heq]
    exact (c0.hasFDerivAt.smul_const (Elasticity.planarBasis 0)).add
      (hsum.smul_const (Elasticity.planarBasis 1))
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
  have hb0 : b.toBasis 0 = Elasticity.planarBasis 0 := by
    ext i; fin_cases i <;> simp [b, Elasticity.planarBasis_apply]
  have hb1 : b.toBasis 1 = Elasticity.planarBasis 1 := by
    ext i; fin_cases i <;> simp [b, Elasticity.planarBasis_apply]
  have hrepr : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), b.toBasis.repr v i = v i :=
    fun v i ↦ by rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have hM00 : LinearMap.toMatrix b.toBasis b.toBasis
      (fderiv ℝ (layerUnflatten f g) q).toLinearMap 0 0 = 1 := by
    simp [LinearMap.toMatrix_apply, hrepr, hF.fderiv, hb0, dy, hc0, hc1,
      Elasticity.planarBasis_apply]
  have hM01 : LinearMap.toMatrix b.toBasis b.toBasis
      (fderiv ℝ (layerUnflatten f g) q).toLinearMap 0 1 = 0 := by
    simp [LinearMap.toMatrix_apply, hrepr, hF.fderiv, hb1, dy, hc0, hc1,
      Elasticity.planarBasis_apply]
  have hM11 : LinearMap.toMatrix b.toBasis b.toBasis
      (fderiv ℝ (layerUnflatten f g) q).toLinearMap 1 1 = g (q 0) - f (q 0) := by
    simp [LinearMap.toMatrix_apply, hrepr, hF.fderiv, hb1, dy, hc0, hc1,
      Elasticity.planarBasis_apply]
  rw [Matrix.det_fin_two, hM00, hM01, hM11]; ring

private lemma isCompactOperator_valueL_layerCell {f g : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfg : ∀ x, f x < g x) :
    IsCompactOperator
      (TauCeti.W1p.value (mu := volume)
        (Omega := layerCellOpens hf.continuous hg.continuous Λ) (p := 2)) := by
  let Ω := layerCellOpens hf.continuous hg.continuous Λ
  let R := layerUnitRectOpens Λ
  let Φ := layerUnflatten f g; let Ψ := layerFlatten f g
  have hΦ_sm : ContDiff ℝ 1 Φ := (layerUnflatten_contDiff hf hg).of_le one_le_two
  have hΨ_sm : ContDiff ℝ 1 Ψ := (layerFlatten_contDiff hf hg hfg).of_le one_le_two
  have hinj_Φ : InjOn Φ R := fun q₁ _ q₂ _ hq ↦ by
    simpa only [Φ, Ψ, layerFlatten_layerUnflatten hfg] using congrArg Ψ hq
  have hinj_Ψ : InjOn Ψ Ω := fun p₁ _ p₂ _ hp ↦ by
    simpa only [Φ, Ψ, layerUnflatten_layerFlatten hfg] using congrArg Φ hp
  have hmaps_Φ : MapsTo Φ R Ω := mapsTo_layerUnflatten hfg Λ
  have hmaps_Ψ : MapsTo Ψ Ω R := mapsTo_layerFlatten hfg Λ
  have hdet_Φ_ne : ∀ q ∈ closure (R : Set (EuclideanSpace ℝ (Fin 2))),
      (fderiv ℝ Φ q).det ≠ 0 := fun q _ ↦ by
    rw [fderiv_layerUnflatten_det hf hg q]; exact sub_ne_zero.mpr (hfg (q 0)).ne'
  obtain ⟨cΦ, LΦ, hcΦ, hdet_Φ_cl, hnorm_Φ_cl⟩ :=
    exists_det_bounds_of_isCompact isOpen_univ hΦ_sm.contDiffOn
      (isBounded_layerUnitRect hΛ).isCompact_closure (subset_univ _) hdet_Φ_ne
  have hdet_Ψ_ne : ∀ p ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (fderiv ℝ Ψ p).det ≠ 0 := fun p _ h0 ↦ by
    have hfcomp := fderiv_comp p (hΦ_sm.differentiable one_ne_zero (Ψ p))
      (hΨ_sm.differentiable one_ne_zero p)
    rw [show Φ ∘ Ψ = id from funext (layerUnflatten_layerFlatten hfg), fderiv_id] at hfcomp
    have hmul : ((fderiv ℝ Φ (Ψ p)).toLinearMap.comp (fderiv ℝ Ψ p).toLinearMap).det =
        (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).det :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        L.toLinearMap.det) hfcomp.symm
    rw [LinearMap.det_comp, LinearMap.det_id] at hmul
    change (fderiv ℝ Φ (Ψ p)).det * (fderiv ℝ Ψ p).det = 1 at hmul
    rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  obtain ⟨cΨ, _LΨ, hcΨ, hdet_Ψ_cl, _⟩ :=
    exists_det_bounds_of_isCompact isOpen_univ hΨ_sm.contDiffOn
      (isBounded_layerCell hf.continuous hg.continuous Λ).isCompact_closure
      (subset_univ _) hdet_Ψ_ne
  let pullW : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume R 2 :=
    TauCeti.W1p.compL Φ ENNReal.ofNat_ne_top (hΦ_sm.differentiable one_ne_zero).differentiableOn
      hinj_Φ hmaps_Φ (fun q hq ↦ hnorm_Φ_cl q (subset_closure hq)) hcΦ
      (fun q hq ↦ hdet_Φ_cl q (subset_closure hq))
  have hmap_Ψ : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))).map Ψ ≤
      (ENNReal.ofReal cΨ)⁻¹ • volume.restrict (R : Set (EuclideanSpace ℝ (Fin 2))) :=
    map_restrict_le_smul_restrict_of_differentiableOn (μ := volume) Ω.isOpen
      (hΨ_sm.differentiable one_ne_zero).differentiableOn hinj_Ψ hmaps_Ψ hcΨ
      (fun p hp ↦ hdet_Ψ_cl p (subset_closure hp))
  have hmΨ : AEMeasurable Ψ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hΨ_sm.continuous.aemeasurable
  have hacΨ := Measure.absolutelyContinuous_of_le_smul hmap_Ψ
  have hmem_push : ∀ v : Lp ℝ 2 (volume.restrict (R : Set (EuclideanSpace ℝ (Fin 2)))),
      MemLp (fun p ↦ v (Ψ p)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := fun v ↦
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr <|
      (eLpNorm_comp_le_of_map_le_smul hmΨ hmap_Ψ 2).trans_lt <| ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcΨ).ne'))
      (Lp.eLpNorm_lt_top v)
  let pushLp : Lp ℝ 2 (volume.restrict (R : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    LinearMap.mkContinuous
      { toFun v := (hmem_push v).toLp _
        map_add' v₁ v₂ := by
          rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _
            (ae_comp_of_map_absolutelyContinuous hmΨ hacΨ (Lp.coeFn_add v₁ v₂))
        map_smul' a v := by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; exact MemLp.toLp_congr _ _
            (ae_comp_of_map_absolutelyContinuous hmΨ hacΨ (Lp.coeFn_smul a v)) }
      ((((ENNReal.ofReal cΨ)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal)
      (fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
          ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcΨ).ne'))
          (Lp.eLpNorm_ne_top v)) (eLpNorm_comp_le_of_map_le_smul hmΨ hmap_Ψ 2))
  have hfac : TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2) =
      pushLp.comp ((TauCeti.W1p.value (mu := volume) (Omega := R) (p := 2)).comp pullW) := by
    ext1 u; refine Lp.ext ?_
    simp only [ContinuousLinearMap.comp_apply]
    have hpull_ae := TauCeti.W1p.value_compL_ae Φ ENNReal.ofNat_ne_top
      (hΦ_sm.differentiable one_ne_zero).differentiableOn hinj_Φ hmaps_Φ
      (fun q hq ↦ hnorm_Φ_cl q (subset_closure hq)) hcΦ
      (fun q hq ↦ hdet_Φ_cl q (subset_closure hq)) u
    filter_upwards [(hmem_push (TauCeti.W1p.value (pullW u))).coeFn_toLp,
      ae_comp_of_map_absolutelyContinuous hmΨ hacΨ hpull_ae] with p h1 h2
    change TauCeti.W1p.value u p =
      ((hmem_push (TauCeti.W1p.value (pullW u))).toLp _ : _ → ℝ) p
    rw [h1, h2]; dsimp only [Φ, Ψ]; rw [layerUnflatten_layerFlatten hfg]
  rw [hfac]
  exact ((isCompactOperator_valueL_layerUnitRect hΛ).comp_clm pullW).clm_comp pushLp

private def ofRealLpCLM {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  Complex.ofRealCLM.compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))

/-- **Compactness of the value inclusion `LayerPeriodicH10 →L[ℂ] L²(Ω_Λ; ℂ)`**: for a periodic
grating layer of period `Λ > 0` bounded by `C²` `Λ`-periodic profiles `f < g`, the embedding
`layerPeriodicValL` is a compact operator. -/
theorem isCompactOperator_layerPeriodicValL {f g : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (_hf_per : f.Periodic Λ) (_hg_per : g.Periodic Λ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfg : ∀ x, f x < g x) :
    IsCompactOperator
      (layerPeriodicValL hf.continuous hg.continuous Λ) := by
  let Ω := layerCellOpens hf.continuous hg.continuous Λ
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hK_real : IsCompactOperator (TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2)) :=
    isCompactOperator_valueL_layerCell hΛ hf hg hfg
  let iRe : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := ofRealLpCLM
  let iIm : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := (mulICLM.compLpL 2 μ).comp ofRealLpCLM
  let toLpR : MagneticSchrodinger.ComplexW12 volume Ω →L[ℝ] Lp ℂ 2 μ :=
    (iRe.comp ((TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2)).comp
      MagneticSchrodinger.ComplexW12.rePart)) +
    (iIm.comp ((TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2)).comp
      MagneticSchrodinger.ComplexW12.imPart))
  have hK_toLpR : IsCompactOperator toLpR :=
    ((hK_real.comp_clm MagneticSchrodinger.ComplexW12.rePart).clm_comp iRe).add
      ((hK_real.comp_clm MagneticSchrodinger.ComplexW12.imPart).clm_comp iIm)
  have h_eq : (MagneticSchrodinger.ComplexW12.toLp (μ := volume) (Ω := Ω) :
      MagneticSchrodinger.ComplexW12 volume Ω → Lp ℂ 2 μ) = toLpR := by
    ext1 u; apply Lp.ext
    filter_upwards [MagneticSchrodinger.ComplexW12.toLp_apply_ae u,
      Lp.coeFn_add (iRe (TauCeti.W1p.value (MagneticSchrodinger.ComplexW12.rePart u)))
        (iIm (TauCeti.W1p.value (MagneticSchrodinger.ComplexW12.imPart u))),
      Complex.ofRealCLM.coeFn_compLpL
        (TauCeti.W1p.value (MagneticSchrodinger.ComplexW12.rePart u)),
      mulICLM.coeFn_compLpL
        (ofRealLpCLM (TauCeti.W1p.value (MagneticSchrodinger.ComplexW12.imPart u))),
      Complex.ofRealCLM.coeFn_compLpL
        (TauCeti.W1p.value (MagneticSchrodinger.ComplexW12.imPart u))]
      with p h1 hadd hre him1 him2
    change (MagneticSchrodinger.ComplexW12.toLp u : _ → ℂ) p = (toLpR u : _ → ℂ) p
    simp only [toLpR, add_apply, ContinuousLinearMap.comp_apply]
    rw [h1, hadd, Pi.add_apply]
    dsimp only [iRe, iIm, ofRealLpCLM, ContinuousLinearMap.comp_apply] at hre him1 him2 ⊢
    rw [hre, him1, him2]; rfl
  have hK_toLp : IsCompactOperator
      (MagneticSchrodinger.ComplexW12.toLp (μ := volume) (Ω := Ω)) := by
    rw [IsCompactOperator, h_eq]; exact hK_toLpR
  rw [layerPeriodicValL_def]
  exact hK_toLp.comp_clm (layerPeriodicH10Submodule hf.continuous hg.continuous Λ).subtypeL

end PeriodicGrating

end
