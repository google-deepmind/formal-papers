/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Intrinsic

import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Extended-Real Moreau–Rockafellar Subdifferential Calculus and Hyperplane Separation

This module develops extended-real convex subdifferential calculus, finite-dimensional hyperplane
separation of arbitrary nonempty disjoint convex sets, local compactness and closed-graph
regularity, support-function directional derivative formulas, and Moreau–Rockafellar sum rules:

1. **Proper extended-real convex functionals and indicators**:
   `VariationalAnalysis.IsProperConvex` packages non-attainment of `⊥`, nonemptiness of the
   effective domain `{x | φ x ≠ ⊤}`, and convexity of the real epigraph, with closure under
   positive scalar multiples, sums with intersecting effective domains, real-valued convex
   coercions, and extended-real set indicators (`Optimization.erealIndicator`).
2. **Finite-dimensional separation without interiority**:
   `VariationalAnalysis.exists_ne_zero_inner_le_of_disjoint` separates any two nonempty disjoint
   convex sets in a finite-dimensional real inner product space by a nonzero hyperplane normal.
3. **Directional derivative support calculus, closed graph, and local compactness**:
   `VariationalAnalysis.convexOn_rightDirDeriv` and
   `VariationalAnalysis.subdifferential_rightDirDeriv_zero` identify `∂(φ'_+(x; ·))(0) = ∂φ(x)`;
   `VariationalAnalysis.mem_subdifferential_of_tendsto_lsc` proves filter closedness of the
   subdifferential graph for proper lower semicontinuous convex functionals; and
   `VariationalAnalysis.subdifferential_nonempty_convex_isCompact`,
   `VariationalAnalysis.isGreatest_inner_subdifferential_eq_rightDirDerivOn`,
   `VariationalAnalysis.isGreatest_inner_subdifferential_eq_rightDirDeriv`, and
   `VariationalAnalysis.subgradientImage_nonempty_and_isCompact` establish local compactness and
   attainment of directional derivatives on interior effective-domain points in finite dimensions.
4. **Singleton subdifferentials at differentiable points**:
   `VariationalAnalysis.subdifferential_eq_singleton_of_hasGradientAt`,
   `VariationalAnalysis.subdifferential_eq_singleton_gradient_of_differentiableAt`,
   `VariationalAnalysis.subdifferential_coe_eq_singleton_of_hasGradientAt`, and
   `VariationalAnalysis.subdifferential_coe_eq_singleton_gradient_of_differentiableAt` characterize
   subdifferentials at Fréchet-differentiable points in Hilbert spaces.
5. **Moreau–Rockafellar sum rules**:
   `VariationalAnalysis.subdifferential_const_mul_pos` (positive homogeneity),
   `VariationalAnalysis.subdifferential_add_eq_of_continuousAt`,
   `VariationalAnalysis.subdifferential_finset_sum_pos_mul_of_continuousAt`, and
   `VariationalAnalysis.subdifferential_finset_sum_pos_mul_of_subsingleton_not_continuousAt`
   (continuity qualification in Hilbert spaces),
   `VariationalAnalysis.subdifferential_add_eq_of_intrinsicInterior` and
   `VariationalAnalysis.subdifferential_finset_sum_pos_mul_of_intrinsicInterior` (relative-interior
   qualification in finite dimensions), and
   `VariationalAnalysis.subdifferential_finset_sum_nonneg_mul` (nonnegative-weight sum rule for
   real-valued convex functions in finite dimensions).
6. **Qualification sharpness and non-strict separation benchmarks**:
   `VariationalAnalysis.exists_proper_lsc_convex_subdifferential_add_strict_ssubset` and
   `VariationalAnalysis.exists_disjoint_convex_not_strictly_separable`.

## Main declarations

- `VariationalAnalysis.IsProperConvex`, `VariationalAnalysis.isProperConvex_coe_of_convexOn`,
  `VariationalAnalysis.isProperConvex_erealIndicator`.
- `VariationalAnalysis.exists_ne_zero_inner_le_of_disjoint`.
- `VariationalAnalysis.convexOn_rightDirDeriv`,
  `VariationalAnalysis.subdifferential_rightDirDeriv_zero`,
  `VariationalAnalysis.mem_subdifferential_of_tendsto_lsc`,
  `VariationalAnalysis.subdifferential_nonempty_convex_isCompact`,
  `VariationalAnalysis.isGreatest_inner_subdifferential_eq_rightDirDerivOn`,
  `VariationalAnalysis.isGreatest_inner_subdifferential_eq_rightDirDeriv`,
  `VariationalAnalysis.subgradientImage_nonempty_and_isCompact`.
- `VariationalAnalysis.subdifferential_eq_singleton_of_hasGradientAt`,
  `VariationalAnalysis.subdifferential_eq_singleton_gradient_of_differentiableAt`,
  `VariationalAnalysis.subdifferential_coe_eq_singleton_of_hasGradientAt`,
  `VariationalAnalysis.subdifferential_coe_eq_singleton_gradient_of_differentiableAt`.
- `VariationalAnalysis.subdifferential_const_mul_pos`,
  `VariationalAnalysis.subdifferential_add_eq_of_continuousAt`,
  `VariationalAnalysis.subdifferential_finset_sum_pos_mul_of_continuousAt`,
  `VariationalAnalysis.subdifferential_finset_sum_pos_mul_of_subsingleton_not_continuousAt`,
  `VariationalAnalysis.subdifferential_add_eq_of_intrinsicInterior`,
  `VariationalAnalysis.subdifferential_finset_sum_pos_mul_of_intrinsicInterior`,
  `VariationalAnalysis.subdifferential_finset_sum_nonneg_mul`.
- `VariationalAnalysis.exists_proper_lsc_convex_subdifferential_add_strict_ssubset`,
  `VariationalAnalysis.exists_disjoint_convex_not_strictly_separable`.

## References

* Christian Kanzow, Tanja Neder, *An adaptive proximal safeguarded augmented Lagrangian method
  for nonsmooth DC problems with convex constraints*, arXiv:2505.15369 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Proper Extended-Real Convex Functions and Indicator Functionals -/

section ProperConvex

variable {H : Type*} [AddCommMonoid H] [SMul ℝ H]

/-- A functional `φ : H → EReal` is proper and convex if it never takes the value `⊥`, its
effective domain `{x | φ x ≠ ⊤}` is nonempty, and its real epigraph `{(x, t) : H × ℝ | φ x ≤ t}`
is convex. -/
def IsProperConvex (φ : H → EReal) : Prop :=
  (∀ x, φ x ≠ ⊥) ∧ {x | φ x ≠ ⊤}.Nonempty ∧ Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}

/-- Explicit defining formula for `VariationalAnalysis.IsProperConvex`. -/
theorem isProperConvex_def (φ : H → EReal) :
    IsProperConvex φ ↔
      (∀ x, φ x ≠ ⊥) ∧ {x | φ x ≠ ⊤}.Nonempty ∧ Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} :=
  Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsProperConvex`. -/
@[simp, grind =]
theorem isProperConvex_iff {φ : H → EReal} :
    IsProperConvex φ ↔
      (∀ x, φ x ≠ ⊥) ∧ {x | φ x ≠ ⊤}.Nonempty ∧ Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} :=
  Iff.rfl

/-- A proper convex functional never attains `⊥`. -/
theorem IsProperConvex.ne_bot {φ : H → EReal} (hφ : IsProperConvex φ) (x : H) : φ x ≠ ⊥ :=
  hφ.1 x

/-- A proper convex functional has nonempty effective domain. -/
theorem IsProperConvex.nonempty_dom {φ : H → EReal} (hφ : IsProperConvex φ) :
    {x | φ x ≠ ⊤}.Nonempty :=
  hφ.2.1

/-- A proper convex functional has convex real epigraph. -/
theorem IsProperConvex.convex_epigraph {φ : H → EReal} (hφ : IsProperConvex φ) :
    Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} :=
  hφ.2.2

/-- The effective domain of a proper convex functional is convex. -/
theorem IsProperConvex.convex_dom {φ : H → EReal} (hφ : IsProperConvex φ) :
    Convex ℝ {x | φ x ≠ ⊤} :=
  TauCeti.convex_setOf_ne_top hφ.convex_epigraph

/-- Positive scalar multiplication preserves `IsProperConvex`. -/
theorem IsProperConvex.const_mul {φ : H → EReal} (hφ : IsProperConvex φ) {α : ℝ} (hα : 0 < α) :
    IsProperConvex (fun x ↦ (α : EReal) * φ x) := by
  refine ⟨fun x ↦ ?_, ?_, (TauCeti.convex_epigraph_coe_mul_iff hα φ).2 hφ.convex_epigraph⟩
  · dsimp only
    rcases eq_or_ne (φ x) ⊤ with htop | htop
    · rw [htop, EReal.coe_mul_top_of_pos hα]
      exact top_ne_bot
    · rw [← EReal.coe_toReal htop (hφ.ne_bot x), ← EReal.coe_mul]
      exact EReal.coe_ne_bot _
  · obtain ⟨x₀, hx₀⟩ := hφ.nonempty_dom
    refine ⟨x₀, ?_⟩
    change (α : EReal) * φ x₀ ≠ ⊤
    rw [← EReal.coe_toReal hx₀ (hφ.ne_bot x₀), ← EReal.coe_mul]
    exact EReal.coe_ne_top _

/-- Adding two proper convex functionals whose effective domains intersect yields a proper convex
functional. -/
theorem IsProperConvex.add_of_inter_nonempty {φ₁ φ₂ : H → EReal}
    (hφ₁ : IsProperConvex φ₁) (hφ₂ : IsProperConvex φ₂)
    (hdom : ({x | φ₁ x ≠ ⊤} ∩ {x | φ₂ x ≠ ⊤}).Nonempty) :
    IsProperConvex (φ₁ + φ₂) := by
  refine ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hφ₁.ne_bot x, hφ₂.ne_bot x⟩, ?_, ?_⟩
  · obtain ⟨x₀, hx₁, hx₂⟩ := hdom
    exact ⟨x₀, EReal.add_ne_top hx₁ hx₂⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    change φ₁ p₁.1 + φ₂ p₁.1 ≤ (p₁.2 : EReal) at hp₁
    change φ₁ p₂.1 + φ₂ p₂.1 ≤ (p₂.2 : EReal) at hp₂
    have htop {q : H × ℝ} (hq : φ₁ q.1 + φ₂ q.1 ≤ (q.2 : EReal)) :
        φ₁ q.1 ≠ ⊤ ∧ φ₂ q.1 ≠ ⊤ ∧ (φ₁ q.1).toReal + (φ₂ q.1).toReal ≤ q.2 := by
      have h1 : φ₁ q.1 ≠ ⊤ := fun h ↦ by
        rw [h, EReal.top_add_of_ne_bot (hφ₂.ne_bot q.1)] at hq
        exact EReal.coe_ne_top _ (top_unique hq)
      have h2 : φ₂ q.1 ≠ ⊤ := fun h ↦ by
        rw [h, EReal.add_top_of_ne_bot (hφ₁.ne_bot q.1)] at hq
        exact EReal.coe_ne_top _ (top_unique hq)
      refine ⟨h1, h2, ?_⟩
      rwa [← EReal.coe_toReal h1 (hφ₁.ne_bot _), ← EReal.coe_toReal h2 (hφ₂.ne_bot _),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
    obtain ⟨h1_top, h2_top, hp₁'⟩ := htop hp₁
    obtain ⟨h3_top, h4_top, hp₂'⟩ := htop hp₂
    have hc₁ := TauCeti.le_coe_of_convex_epigraph hφ₁.convex_epigraph h1_top h3_top ha hb hab
    have hc₂ := TauCeti.le_coe_of_convex_epigraph hφ₂.convex_epigraph h2_top h4_top ha hb hab
    change φ₁ (a • p₁.1 + b • p₂.1) + φ₂ (a • p₁.1 + b • p₂.1) ≤
      ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
    calc φ₁ (a • p₁.1 + b • p₂.1) + φ₂ (a • p₁.1 + b • p₂.1)
        ≤ (((a * (φ₁ p₁.1).toReal + b * (φ₁ p₂.1).toReal) +
            (a * (φ₂ p₁.1).toReal + b * (φ₂ p₂.1).toReal) : ℝ) : EReal) := by
          rw [EReal.coe_add]
          exact add_le_add hc₁ hc₂
      _ ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff]
          nlinarith

/-- On a nonempty space `H`, every real-valued function convex on `Set.univ` is proper and convex
when coerced to `EReal`. -/
theorem isProperConvex_coe_of_convexOn [Nonempty H] {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    IsProperConvex (fun x ↦ (φ x : EReal)) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty H›
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨x₀, EReal.coe_ne_top _⟩, ?_⟩
  simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := φ)).1 hφ

/-- For any nonempty convex subset `C : Set H`, the extended-real indicator functional
`Optimization.erealIndicator C` is proper and convex. -/
theorem isProperConvex_erealIndicator {C : Set H} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) :
    IsProperConvex (Optimization.erealIndicator C) := by
  refine ⟨Optimization.erealIndicator_ne_bot C, ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hC_ne
    refine ⟨x₀, ?_⟩
    change Optimization.erealIndicator C x₀ ≠ ⊤
    rw [Optimization.erealIndicator_of_mem hx₀]
    exact EReal.zero_ne_top
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    change Optimization.erealIndicator C p₁.1 ≤ (p₁.2 : EReal) at hp₁
    change Optimization.erealIndicator C p₂.1 ≤ (p₂.2 : EReal) at hp₂
    have hmem {q : H × ℝ} (hq : Optimization.erealIndicator C q.1 ≤ (q.2 : EReal)) :
        q.1 ∈ C ∧ 0 ≤ q.2 := by
      by_cases hqC : q.1 ∈ C
      · rw [Optimization.erealIndicator_of_mem hqC, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hq
        exact ⟨hqC, hq⟩
      · rw [Optimization.erealIndicator_of_notMem hqC] at hq
        exact (EReal.coe_ne_top _ (top_unique hq)).elim
    obtain ⟨h1C, h1t⟩ := hmem hp₁
    obtain ⟨h2C, h2t⟩ := hmem hp₂
    change Optimization.erealIndicator C (a • p₁.1 + b • p₂.1) ≤
      ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
    rw [Optimization.erealIndicator_of_mem (hC_conv h1C h2C ha hb hab), ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    exact add_nonneg (mul_nonneg ha h1t) (mul_nonneg hb h2t)

private lemma dom_add_eq_inter {α : Type*} {φ₁ φ₂ : α → EReal}
    (h₁ : ∀ x, φ₁ x ≠ ⊥) (h₂ : ∀ x, φ₂ x ≠ ⊥) :
    {x | (φ₁ + φ₂) x ≠ ⊤} = {x | φ₁ x ≠ ⊤} ∩ {x | φ₂ x ≠ ⊤} := by
  ext x
  simp only [mem_ofPred_eq, Pi.add_apply, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun h1 ↦ h (by rw [h1, EReal.top_add_of_ne_bot (h₂ x)]),
      fun h2 ↦ h (by rw [h2, EReal.add_top_of_ne_bot (h₁ x)])⟩,
    fun ⟨h1, h2⟩ ↦ EReal.add_ne_top h1 h2⟩

private lemma dom_pos_mul_eq {α : Type*} {φ : α → EReal} {c : ℝ} (hc : 0 < c) :
    {z | (c : EReal) * φ z ≠ ⊤} = {z | φ z ≠ ⊤} := by
  ext z
  simp only [mem_ofPred_eq]
  induction φ z with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe r =>
    rw [← EReal.coe_mul]
    exact ⟨fun _ ↦ EReal.coe_ne_top _, fun _ ↦ EReal.coe_ne_top _⟩

private lemma convex_strictEpigraph {φ : H → EReal}
    (hφ : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ x, φ x ≠ ⊥) :
    Convex ℝ {p : H × ℝ | φ p.1 < p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change φ p₁.1 < (p₁.2 : EReal) at hp₁
  change φ p₂.1 < (p₂.2 : EReal) at hp₂
  have h1_top : φ p₁.1 ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hp₁ le_top)
  have h2_top : φ p₂.1 ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hp₂ le_top)
  have hc := TauCeti.le_coe_of_convex_epigraph hφ h1_top h2_top ha hb hab
  have h1' : (φ p₁.1).toReal < p₁.2 := by
    rwa [← EReal.coe_toReal h1_top (hbot _), EReal.coe_lt_coe_iff] at hp₁
  have h2' : (φ p₂.1).toReal < p₂.2 := by
    rwa [← EReal.coe_toReal h2_top (hbot _), EReal.coe_lt_coe_iff] at hp₂
  refine hc.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | _
  · rw [zero_add] at hab
    subst hab
    linarith
  · nlinarith

end ProperConvex

/-! ### Finite-Dimensional Separation of Arbitrary Disjoint Convex Sets -/

section SeparationTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Hyperplane separation of arbitrary nonempty disjoint convex sets**: in a finite-dimensional
real inner product space `H`, any two nonempty, convex, disjoint subsets `C₁, C₂ : Set H` (with no
interiority, closedness, or boundedness assumptions) admit a nonzero vector `a : H` such that
`⟪a, x₁⟫_ℝ ≤ ⟪a, x₂⟫_ℝ` for all `x₁ ∈ C₁` and `x₂ ∈ C₂`. -/
theorem exists_ne_zero_inner_le_of_disjoint {C₁ C₂ : Set H}
    (hC₁_ne : C₁.Nonempty) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_conv : Convex ℝ C₂) (hdisj : Disjoint C₁ C₂) :
    ∃ a : H, a ≠ 0 ∧ ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, ⟪a, x₁⟫_ℝ ≤ ⟪a, x₂⟫_ℝ := by
  obtain ⟨a, ha_ne, hle⟩ := (hC₁_conv.sub hC₂_conv).exists_ne_zero_forall_closure_inner_sub_nonpos
    (hC₁_ne.sub hC₂_ne) (fun h0 ↦ hdisj.zero_notMem_sub_set (interior_subset h0))
  refine ⟨a, ha_ne, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have h := hle (x₁ - x₂) (subset_closure (sub_mem_sub hx₁ hx₂))
  rw [sub_zero, real_inner_comm, inner_sub_right] at h
  linarith

end SeparationTheorem

/-! ### Local Compactness, Closed Graph, Support Formula, and Differentiability -/

section SupportCompactClosed

/-- For any real-valued convex function `φ : H → ℝ` on a real vector space `H` and any `x : H`,
the right-hand directional derivative `d ↦ TauCeti.rightDirDeriv φ x d` is convex on `Set.univ`. -/
theorem convexOn_rightDirDeriv {H : Type*} [AddCommGroup H] [Module ℝ H] {φ : H → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (x : H) :
    ConvexOn ℝ Set.univ (fun d ↦ TauCeti.rightDirDeriv φ x d) := by
  have h := TauCeti.convexOn_rightDirDerivOn hφ (x := x)
    (fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ mem_univ _⟩)
  exact (funext fun d ↦ TauCeti.rightDirDerivOn_univ φ x d) ▸ h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For any real-valued convex function `φ : H → ℝ` on a real inner product space `H` and any
`x : H`, the subdifferential of `d ↦ TauCeti.rightDirDeriv φ x d` at `0` coincides with the
subdifferential of `φ` at `x`. -/
theorem subdifferential_rightDirDeriv_zero {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun d ↦ (TauCeti.rightDirDeriv φ x d : EReal)) 0 =
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x := by
  ext ω
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  simp only [TauCeti.rightDirDeriv_zero_right, zero_add, sub_zero, innerₗ_apply_apply]
  constructor
  · intro h y
    have hsec : TauCeti.rightDirDeriv φ x (y - x) ≤ (φ (x + (1 : ℝ) • (y - x)) - φ x) / 1 := by
      rw [TauCeti.rightDirDeriv_eq_rightDirDerivOn_univ]
      exact TauCeti.rightDirDerivOn_le_secant hφ ⟨1, zero_lt_one, mem_univ _⟩ zero_lt_one
        (mem_univ _)
    simp only [one_smul, add_sub_cancel, div_one] at hsec
    linarith [h (y - x)]
  · intro h d
    rw [TauCeti.rightDirDeriv_def]
    refine le_csInf (nonempty_Ioi.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    change 0 < t at ht
    rw [le_div_iff₀' ht]
    have hy := h (x + t • d)
    rw [add_sub_cancel_left, real_inner_smul_left] at hy
    linarith

/-- **Closed graph of the convex subdifferential along filters**: for a proper, lower
semicontinuous, convex functional `φ : H → EReal` on a real inner product space `H`, if `xNet`
and `sNet` converge along a nontrivial filter `l` to `x` and `s` with `sNet ν ∈ ∂φ(xNet ν)`
eventually along `l`, then `s ∈ ∂φ(x)`. -/
theorem mem_subdifferential_of_tendsto_lsc {ι : Type*} {l : Filter ι} [l.NeBot] {φ : H → EReal}
    (hφ : IsProperConvex φ) (hlsc : LowerSemicontinuous φ) {xNet sNet : ι → H} {x s : H}
    (hx : Tendsto xNet l (𝓝 x)) (hs : Tendsto sNet l (𝓝 s))
    (hmem : ∀ᶠ ν in l, sNet ν ∈ TauCeti.subdifferential (innerₗ H) φ (xNet ν)) :
    s ∈ TauCeti.subdifferential (innerₗ H) φ x := by
  have hle_all : ∀ y : H, φ x + (⟪y - x, s⟫_ℝ : EReal) ≤ φ y := by
    intro y
    rcases eq_or_ne (φ y) ⊤ with hy_top | hy_top
    · rw [hy_top]
      exact le_top
    have hinner_lim : Tendsto (fun ν ↦ ⟪y - xNet ν, sNet ν⟫_ℝ) l (𝓝 ⟪y - x, s⟫_ℝ) :=
      (tendsto_const_nhds.sub hx).inner hs
    have hlsc_ineq : ∀ a : ℝ, (a : EReal) < φ x → a + ⟪y - x, s⟫_ℝ ≤ (φ y).toReal :=
      fun a ha ↦ by
        have hbd : ∀ᶠ ν in l, a + ⟪y - xNet ν, sNet ν⟫_ℝ ≤ (φ y).toReal := by
          filter_upwards [hx.eventually (hlsc x (a : EReal) ha), hmem] with ν hν hsν
          have hle := (add_le_add hν.le le_rfl).trans
            (by simpa only [innerₗ_apply_apply] using
              TauCeti.add_le_of_mem_subdifferential (innerₗ H) hsν y)
          rwa [← EReal.coe_add, ← EReal.coe_toReal hy_top (hφ.ne_bot y),
            EReal.coe_le_coe_iff] at hle
        exact le_of_tendsto (tendsto_const_nhds.add hinner_lim) hbd
    rcases eq_or_ne (φ x) ⊤ with hx_top | hx_top
    · exfalso
      have hlt := hlsc_ineq ((φ y).toReal - ⟪y - x, s⟫_ℝ + 1) (hx_top ▸ EReal.coe_lt_top _)
      linarith
    · rw [← EReal.coe_toReal hx_top (hφ.ne_bot x), ← EReal.coe_toReal hy_top (hφ.ne_bot y),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := hlsc_ineq ((φ x).toReal - ε) (by
        conv_rhs => rw [← EReal.coe_toReal hx_top (hφ.ne_bot x)]
        exact EReal.coe_lt_coe_iff.2 (by linarith))
      linarith
  have hx_top : φ x ≠ ⊤ := by
    obtain ⟨y₀, hy₀⟩ := hφ.nonempty_dom
    intro htop
    have h := hle_all y₀
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h
    exact hy₀ (top_unique h)
  exact (TauCeti.mem_subdifferential_iff (innerₗ H)).2
    ⟨hφ.ne_bot x, hx_top, fun y ↦ by simpa only [innerₗ_apply_apply] using hle_all y⟩

/-- Sequential specialization of `VariationalAnalysis.mem_subdifferential_of_tendsto_lsc`: if
`xSeq k → x`, `sSeq k → s`, and `sSeq k ∈ ∂φ(xSeq k)` for all `k : ℕ`, then `s ∈ ∂φ(x)`. -/
theorem mem_subdifferential_of_tendsto_seq_lsc {φ : H → EReal} (hφ : IsProperConvex φ)
    (hlsc : LowerSemicontinuous φ) {xSeq sSeq : ℕ → H} {x s : H}
    (hx : Tendsto xSeq atTop (𝓝 x)) (hs : Tendsto sSeq atTop (𝓝 s))
    (hmem : ∀ k, sSeq k ∈ TauCeti.subdifferential (innerₗ H) φ (xSeq k)) :
    s ∈ TauCeti.subdifferential (innerₗ H) φ x :=
  mem_subdifferential_of_tendsto_lsc hφ hlsc hx hs (Filter.Eventually.of_forall hmem)

/-- For a proper convex functional `φ : H → EReal` on a finite-dimensional real inner product space
`H` and an interior point `x ∈ interior {z | φ z ≠ ⊤}`, the subdifferential `∂φ(x)` is nonempty,
convex, and compact. -/
theorem subdifferential_nonempty_convex_isCompact [FiniteDimensional ℝ H] {φ : H → EReal}
    (hφ : IsProperConvex φ) {x : H} (hx : x ∈ interior {z | φ z ≠ ⊤}) :
    (TauCeti.subdifferential (innerₗ H) φ x).Nonempty ∧
      Convex ℝ (TauCeti.subdifferential (innerₗ H) φ x) ∧
      IsCompact (TauCeti.subdifferential (innerₗ H) φ x) := by
  refine ⟨TauCeti.nonempty_subdifferential_of_mem_intrinsicInterior hφ.convex_epigraph
      (hφ.ne_bot x) (interior_subset_intrinsicInterior hx),
    TauCeti.convex_subdifferential (innerₗ H) φ x, ?_⟩
  rw [← TauCeti.subgradientImage_singleton (innerₗ H) x]
  exact TauCeti.isCompact_subgradientImage hφ.convex_epigraph hφ.ne_bot isCompact_singleton
    (singleton_subset_iff.2 hx)

private lemma image_inner_subdifferential_eq_dual [CompleteSpace H] (φ : H → EReal) (x d : H) :
    (fun s : H ↦ ⟪s, d⟫_ℝ) '' TauCeti.subdifferential (innerₗ H) φ x =
      (fun ℓ : StrongDual ℝ H ↦ ℓ d) ''
        TauCeti.subdifferential (topDualPairing ℝ H).flip φ x := by
  rw [TauCeti.subdifferential_topDualPairing_flip_eq_image_toDual, Set.image_image]
  simp [InnerProductSpace.toDual_apply_apply]

/-- Extended-real directional derivative support formula in finite dimensions: for proper convex
`φ : H → EReal` and `x ∈ interior {z | φ z ≠ ⊤}`, `TauCeti.rightDirDerivOn (fun z ↦ (φ z).toReal)
{z | φ z ≠ ⊤} x d` is attained as the maximum of `⟪s, d⟫_ℝ` over `s ∈ ∂φ(x)`. -/
theorem isGreatest_inner_subdifferential_eq_rightDirDerivOn [FiniteDimensional ℝ H]
    {φ : H → EReal} (hφ : IsProperConvex φ) {x : H} (hx : x ∈ interior {z | φ z ≠ ⊤}) (d : H) :
    IsGreatest ((fun s : H ↦ ⟪s, d⟫_ℝ) '' TauCeti.subdifferential (innerₗ H) φ x)
      (TauCeti.rightDirDerivOn (fun z ↦ (φ z).toReal) {z | φ z ≠ ⊤} x d) := by
  classical
  have hconv := TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot
  have hcont := hconv.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  have hφ_eq : φ = fun z ↦ if z ∈ {w | φ w ≠ ⊤} then ((φ z).toReal : EReal) else ⊤ := by
    ext z
    split_ifs with hz
    · exact (EReal.coe_toReal hz (hφ.ne_bot z)).symm
    · exact not_ne_iff.1 hz
  rw [image_inner_subdifferential_eq_dual]
  have hsub_eq : TauCeti.subdifferential (topDualPairing ℝ H).flip φ x =
      TauCeti.subdifferential (topDualPairing ℝ H).flip
        (fun z ↦ if z ∈ {w | φ w ≠ ⊤} then ((φ z).toReal : EReal) else ⊤) x := by
    conv_lhs => rw [hφ_eq]
  rw [hsub_eq]
  exact TauCeti.isGreatest_eval_subdifferential_ite hconv hx hcont d

/-- Real-valued directional derivative support formula in finite dimensions: for convex
`φ : H → ℝ`, `TauCeti.rightDirDeriv φ x d` is attained as the maximum of `⟪s, d⟫_ℝ` over
`s ∈ ∂φ(x)`. -/
theorem isGreatest_inner_subdifferential_eq_rightDirDeriv [FiniteDimensional ℝ H] {φ : H → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (x d : H) :
    IsGreatest ((fun s : H ↦ ⟪s, d⟫_ℝ) ''
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x)
      (TauCeti.rightDirDeriv φ x d) := by
  rw [image_inner_subdifferential_eq_dual]
  exact TauCeti.isGreatest_eval_subdifferential_coe hφ hφ.locallyLipschitz.continuous.continuousAt d

/-- **Local compactness of the subgradient image**: in a finite-dimensional real inner product
space `H`, for any proper convex functional `φ : H → EReal` and nonempty compact subset
`K ⊆ interior {z | φ z ≠ ⊤}`, the subgradient image `∂φ(K)` is nonempty and compact. -/
theorem subgradientImage_nonempty_and_isCompact [FiniteDimensional ℝ H] {φ : H → EReal}
    (hφ : IsProperConvex φ) {K : Set H} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hKD : K ⊆ interior {z | φ z ≠ ⊤}) :
    (TauCeti.subgradientImage (innerₗ H) φ K).Nonempty ∧
      IsCompact (TauCeti.subgradientImage (innerₗ H) φ K) := by
  refine ⟨?_, TauCeti.isCompact_subgradientImage hφ.convex_epigraph hφ.ne_bot hK_comp hKD⟩
  obtain ⟨x₀, hx₀K⟩ := hK_ne
  obtain ⟨s₀, hs₀⟩ := TauCeti.nonempty_subdifferential_of_mem_intrinsicInterior hφ.convex_epigraph
    (hφ.ne_bot x₀) (interior_subset_intrinsicInterior (hKD hx₀K))
  exact ⟨s₀, (TauCeti.mem_subgradientImage_iff (innerₗ H)).2 ⟨x₀, hx₀K, hs₀⟩⟩

/-- **Singleton subdifferential at gradient points**: in a real Hilbert space `H`, if
`φ : H → EReal` is proper and convex, `x ∈ interior {z | φ z ≠ ⊤}`, and `z ↦ (φ z).toReal` has
gradient `g` at `x`, then `∂φ(x) = {g}`. -/
theorem subdifferential_eq_singleton_of_hasGradientAt [CompleteSpace H] {φ : H → EReal}
    (hφ : IsProperConvex φ) {x g : H} (hx : x ∈ interior {z | φ z ≠ ⊤})
    (hg : HasGradientAt (fun z ↦ (φ z).toReal) g x) :
    TauCeti.subdifferential (innerₗ H) φ x = {g} := by
  ext s
  rw [mem_singleton_iff]
  refine ⟨fun hs ↦ (TauCeti.hasGradientAt_toReal_of_mem_subdifferential hs
      (mem_interior_iff_mem_nhds.1 hx) hg.differentiableAt).unique hg, ?_⟩
  rintro rfl
  have hmem := TauCeti.gradient_toReal_mem_subdifferential hφ.convex_epigraph hφ.ne_bot
    (interior_subset hx) hg.differentiableAt
  rwa [hg.gradient] at hmem

/-- In a real Hilbert space `H`, if `φ : H → EReal` is proper and convex,
`x ∈ interior {z | φ z ≠ ⊤}`, and `z ↦ (φ z).toReal` is Fréchet differentiable at `x`, then
`∂φ(x) = {gradient (fun z ↦ (φ z).toReal) x}`. -/
theorem subdifferential_eq_singleton_gradient_of_differentiableAt [CompleteSpace H]
    {φ : H → EReal} (hφ : IsProperConvex φ) {x : H} (hx : x ∈ interior {z | φ z ≠ ⊤})
    (hd : DifferentiableAt ℝ (fun z ↦ (φ z).toReal) x) :
    TauCeti.subdifferential (innerₗ H) φ x = {gradient (fun z ↦ (φ z).toReal) x} :=
  subdifferential_eq_singleton_of_hasGradientAt hφ hx hd.hasGradientAt

/-- In a real Hilbert space `H`, if `ψ : H → ℝ` is convex on `Set.univ` and has gradient `g` at
`x`, then `∂ψ(x) = {g}`. -/
theorem subdifferential_coe_eq_singleton_of_hasGradientAt [CompleteSpace H] {ψ : H → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) {x g : H} (hg : HasGradientAt ψ g x) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (ψ z : EReal)) x = {g} := by
  have : Nonempty H := ⟨x⟩
  have hprop : IsProperConvex (fun z ↦ (ψ z : EReal)) := isProperConvex_coe_of_convexOn hψ
  have hx : x ∈ interior {z : H | (ψ z : EReal) ≠ ⊤} := by simp
  have hg' : HasGradientAt (fun z ↦ ((ψ z : EReal)).toReal) g x := by simpa using hg
  exact subdifferential_eq_singleton_of_hasGradientAt hprop hx hg'

/-- In a real Hilbert space `H`, if `ψ : H → ℝ` is convex on `Set.univ` and Fréchet differentiable
at `x`, then `∂ψ(x) = {gradient ψ x}`. -/
theorem subdifferential_coe_eq_singleton_gradient_of_differentiableAt [CompleteSpace H]
    {ψ : H → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) {x : H} (hd : DifferentiableAt ℝ ψ x) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (ψ z : EReal)) x = {gradient ψ x} :=
  subdifferential_coe_eq_singleton_of_hasGradientAt hψ hd.hasGradientAt

end SupportCompactClosed

/-! ### Moreau–Rockafellar Subdifferential Sum Rules -/

section SumRules

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positive scalar homogeneity for extended-real subdifferentials: for `α > 0`,
`∂(α * φ)(x) = α • ∂φ(x)`. -/
theorem subdifferential_const_mul_pos {α : ℝ} (hα : 0 < α) (φ : H → EReal) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (α : EReal) * φ z) x =
      α • TauCeti.subdifferential (innerₗ H) φ x := by
  ext s
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hα.ne', TauCeti.mem_subdifferential_iff,
    TauCeti.mem_subdifferential_iff]
  have hbot_iff : (α : EReal) * φ x ≠ ⊥ ↔ φ x ≠ ⊥ := by
    induction φ x with
    | bot => simp [EReal.coe_mul_bot_of_pos hα]
    | top => simp [EReal.coe_mul_top_of_pos hα]
    | coe r =>
      rw [← EReal.coe_mul]
      exact ⟨fun _ ↦ EReal.coe_ne_bot _, fun _ ↦ EReal.coe_ne_bot _⟩
  have htop_iff : (α : EReal) * φ x ≠ ⊤ ↔ φ x ≠ ⊤ := by
    induction φ x with
    | bot => simp [EReal.coe_mul_bot_of_pos hα]
    | top => simp [EReal.coe_mul_top_of_pos hα]
    | coe r =>
      rw [← EReal.coe_mul]
      exact ⟨fun _ ↦ EReal.coe_ne_top _, fun _ ↦ EReal.coe_ne_top _⟩
  rw [hbot_iff, htop_iff]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ forall_congr' fun y ↦ ?_
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add]
  simp only [innerₗ_apply_apply, real_inner_smul_right]
  generalize φ y = z
  induction z with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hα, le_bot_iff, le_bot_iff]
    exact ⟨fun h ↦ (EReal.coe_ne_bot _ h).elim, fun h ↦ (EReal.coe_ne_bot _ h).elim⟩
  | top => simp [EReal.coe_mul_top_of_pos hα]
  | coe r =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hα.le)
      rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul, ← mul_assoc,
        inv_mul_cancel₀ hα.ne', one_mul] at hmul
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hα.le
      rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at hmul

/-- If `φ : X → EReal` never takes `⊥`, `x₀ ∈ interior {z | φ z ≠ ⊤}`, and `z ↦ (φ z).toReal`
is continuous at `x₀`, then `φ` is continuous at `x₀` into `EReal`. -/
theorem continuousAt_of_continuousAt_toReal {X : Type*} [TopologicalSpace X] {φ : X → EReal}
    (hbot : ∀ z, φ z ≠ ⊥) {x₀ : X} (hx₀ : x₀ ∈ interior {z | φ z ≠ ⊤})
    (hcont : ContinuousAt (fun z ↦ (φ z).toReal) x₀) :
    ContinuousAt φ x₀ := by
  have hev : (fun z ↦ ((φ z).toReal : EReal)) =ᶠ[𝓝 x₀] φ := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx₀] with z hz
    exact EReal.coe_toReal hz (hbot z)
  exact (continuous_coe_real_ereal.continuousAt.comp hcont).congr hev

private lemma subdifferential_innerₗ_add_eq [CompleteSpace H] {φ₁ φ₂ : H → EReal}
    (h₁ : Convex ℝ {p : H × ℝ | φ₁ p.1 ≤ p.2}) (h₂ : Convex ℝ {p : H × ℝ | φ₂ p.1 ≤ p.2})
    (hbot₁ : ∀ z, φ₁ z ≠ ⊥) (hbot₂ : ∀ z, φ₂ z ≠ ⊥)
    (hqual : ∃ z₀ : H, φ₁ z₀ ≠ ⊤ ∧ φ₂ z₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, φ₂ w ≤ M) (x : H) :
    TauCeti.subdifferential (innerₗ H) (φ₁ + φ₂) x =
      TauCeti.subdifferential (innerₗ H) φ₁ x + TauCeti.subdifferential (innerₗ H) φ₂ x := by
  obtain ⟨z₀, hz₁, _, M, hM⟩ := hqual
  have hfq : TauCeti.HasFenchelQualification φ₁ φ₂ (ContinuousLinearMap.id ℝ H) :=
    TauCeti.hasFenchelQualification_iff.2
      ⟨hbot₁, hbot₂, z₀, {w | φ₂ w ≤ M}, M, hM, hz₁, fun _ hw ↦ hw⟩
  have hdual := hfq.subdifferential_add_eq h₁ h₂ x
  change TauCeti.subdifferential TauCeti.strongDualPairing (φ₁ + φ₂) x = _ at hdual
  rw [TauCeti.strongDualPairing_def,
    TauCeti.subdifferential_topDualPairing_flip_eq_image_toDual,
    TauCeti.subdifferential_topDualPairing_flip_eq_image_toDual,
    TauCeti.subdifferential_topDualPairing_flip_eq_image_toDual,
    ← Set.image_add (InnerProductSpace.toDual ℝ H)] at hdual
  exact (InnerProductSpace.toDual ℝ H).injective.image_injective hdual

/-- **Two-function Moreau–Rockafellar sum rule under continuity qualification in Hilbert spaces**:
if `φ₁, φ₂ : H → EReal` are proper convex functionals on a real Hilbert space `H` and `φ₂` is
continuous at a common effective-domain point `x₀ ∈ {z | φ₁ z ≠ ⊤} ∩ {z | φ₂ z ≠ ⊤}`, then
`∂(φ₁ + φ₂)(x) = ∂φ₁(x) + ∂φ₂(x)` for every `x : H`. -/
theorem subdifferential_add_eq_of_continuousAt [CompleteSpace H] {φ₁ φ₂ : H → EReal}
    (hφ₁ : IsProperConvex φ₁) (hφ₂ : IsProperConvex φ₂)
    {x₀ : H} (hx₀ : x₀ ∈ {z | φ₁ z ≠ ⊤} ∩ {z | φ₂ z ≠ ⊤})
    (hcont : ContinuousAt φ₂ x₀) (x : H) :
    TauCeti.subdifferential (innerₗ H) (φ₁ + φ₂) x =
      TauCeti.subdifferential (innerₗ H) φ₁ x + TauCeti.subdifferential (innerₗ H) φ₂ x := by
  have hlt : φ₂ x₀ < (((φ₂ x₀).toReal + 1 : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hx₀.2 (hφ₂.ne_bot x₀), EReal.coe_lt_coe_iff]
    exact lt_add_one _
  have hqual : ∃ z₀ : H, φ₁ z₀ ≠ ⊤ ∧ φ₂ z₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, φ₂ w ≤ M :=
    ⟨x₀, hx₀.1, hx₀.2, (φ₂ x₀).toReal + 1,
      (hcont.eventually (isOpen_Iio.mem_nhds hlt)).mono fun _ hw ↦ hw.le⟩
  exact subdifferential_innerₗ_add_eq hφ₁.convex_epigraph hφ₂.convex_epigraph
    hφ₁.ne_bot hφ₂.ne_bot hqual x

private lemma isProperConvex_partial_sum {ι : Type*} {I : Finset ι} {φ : ι → H → EReal}
    (hφ : ∀ i ∈ I, IsProperConvex (φ i)) {α : ι → ℝ} (hα : ∀ i ∈ I, 0 < α i)
    {x₀ : H} (hx₀ : ∀ i ∈ I, φ i x₀ ≠ ⊤) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (K : Finset ι) (hK : K ⊆ I) :
    IsProperConvex (fun z ↦ (α i₀ : EReal) * φ i₀ z + ∑ i ∈ K, (α i : EReal) * φ i z) ∧
      (α i₀ : EReal) * φ i₀ x₀ + ∑ i ∈ K, (α i : EReal) * φ i x₀ ≠ ⊤ := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    have hfx₀ : (α i₀ : EReal) * φ i₀ x₀ ≠ ⊤ := by
      rw [← EReal.coe_toReal (hx₀ i₀ hi₀) ((hφ i₀ hi₀).ne_bot x₀), ← EReal.coe_mul]
      exact EReal.coe_ne_top _
    exact ⟨by simpa using (hφ i₀ hi₀).const_mul (hα i₀ hi₀), by simpa using hfx₀⟩
  | @insert b K' hb ih =>
    have hbI : b ∈ I := hK (Finset.mem_insert_self b K')
    obtain ⟨hprop', htop'⟩ := ih (fun i hi ↦ hK (Finset.mem_insert_of_mem hi))
    have hbmul := (hφ b hbI).const_mul (hα b hbI)
    have hbx₀ : (α b : EReal) * φ b x₀ ≠ ⊤ := by
      rw [← EReal.coe_toReal (hx₀ b hbI) ((hφ b hbI).ne_bot x₀), ← EReal.coe_mul]
      exact EReal.coe_ne_top _
    have heq : (fun z ↦ (α i₀ : EReal) * φ i₀ z + ∑ i ∈ insert b K', (α i : EReal) * φ i z) =
        (fun z ↦ (α i₀ : EReal) * φ i₀ z + ∑ i ∈ K', (α i : EReal) * φ i z) +
          (fun z ↦ (α b : EReal) * φ b z) :=
      funext fun z ↦ by
        rw [Finset.sum_insert hb]
        simp only [Pi.add_apply]
        abel
    refine ⟨heq ▸ hprop'.add_of_inter_nonempty hbmul ⟨x₀, htop', hbx₀⟩, ?_⟩
    rw [show (α i₀ : EReal) * φ i₀ x₀ + ∑ i ∈ insert b K', (α i : EReal) * φ i x₀ =
      ((α i₀ : EReal) * φ i₀ x₀ + ∑ i ∈ K', (α i : EReal) * φ i x₀) +
        (α b : EReal) * φ b x₀ by rw [Finset.sum_insert hb]; abel]
    exact EReal.add_ne_top htop' hbx₀

/-- **Finite-set Moreau–Rockafellar sum rule under continuity qualification in Hilbert spaces**:
for a `Finset` `I`, proper convex functionals `φ : ι → H → EReal` on a real Hilbert space `H`, and
positive weights `α : ι → ℝ`, if there exist `x₀ ∈ ⋂ i ∈ I, {z | φ i z ≠ ⊤}` and `i₀ ∈ I` such
that `φ i` is continuous at `x₀` for all `i ∈ I` with `i ≠ i₀`, then
`∂(∑ i ∈ I, α i * φ i)(x) = {u | ∃ s, (∀ i ∈ I, s i ∈ ∂(φ i)(x)) ∧ u = ∑ i ∈ I, α i • s i}`. -/
theorem subdifferential_finset_sum_pos_mul_of_continuousAt [CompleteSpace H] {ι : Type*}
    (I : Finset ι) {φ : ι → H → EReal} (hφ : ∀ i ∈ I, IsProperConvex (φ i))
    {α : ι → ℝ} (hα : ∀ i ∈ I, 0 < α i)
    {x₀ : H} (hx₀ : x₀ ∈ ⋂ i ∈ I, {z | φ i z ≠ ⊤})
    {i₀ : ι} (hi₀ : i₀ ∈ I) (hcont : ∀ i ∈ I, i ≠ i₀ → ContinuousAt (φ i) x₀) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ ∑ i ∈ I, (α i : EReal) * φ i z) x =
      {u : H | ∃ s : ι → H,
        (∀ i ∈ I, s i ∈ TauCeti.subdifferential (innerₗ H) (φ i) x) ∧
        u = ∑ i ∈ I, α i • s i} := by
  classical
  have hx₀' : ∀ i ∈ I, φ i x₀ ≠ ⊤ := fun i hi ↦ mem_iInter₂.1 hx₀ i hi
  let J : Finset ι := I.erase i₀
  have hI_eq : I = insert i₀ J := (Finset.insert_erase hi₀).symm
  have hi₀J : i₀ ∉ J := Finset.notMem_erase i₀ I
  have hrec : ∀ (K : Finset ι), i₀ ∉ K → K ⊆ I →
      TauCeti.subdifferential (innerₗ H)
        (fun z ↦ (α i₀ : EReal) * φ i₀ z + ∑ i ∈ K, (α i : EReal) * φ i z) x =
      {u : H | ∃ s : ι → H,
        s i₀ ∈ TauCeti.subdifferential (innerₗ H) (φ i₀) x ∧
        (∀ i ∈ K, s i ∈ TauCeti.subdifferential (innerₗ H) (φ i) x) ∧
        u = α i₀ • s i₀ + ∑ i ∈ K, α i • s i} := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      intro _ _
      simp only [Finset.sum_empty, add_zero, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, true_and]
      rw [subdifferential_const_mul_pos (hα i₀ hi₀) (φ i₀) x]
      ext u
      simp only [Set.mem_smul_set, mem_ofPred_eq]
      exact ⟨fun ⟨s₀, hs₀, hu⟩ ↦ ⟨fun _ ↦ s₀, hs₀, hu.symm⟩,
        fun ⟨s, hs, hu⟩ ↦ ⟨s i₀, hs, hu.symm⟩⟩
    | @insert a K ha ih =>
      intro hi₀_not hsub
      have haI : a ∈ I := hsub (Finset.mem_insert_self a K)
      have ha_ne : a ≠ i₀ := fun h ↦ hi₀_not (h ▸ Finset.mem_insert_self a K)
      have hK_sub : K ⊆ I := fun i hi ↦ hsub (Finset.mem_insert_of_mem hi)
      have hi₀_notK : i₀ ∉ K := fun h ↦ hi₀_not (Finset.mem_insert_of_mem h)
      have hαa : 0 < α a := hα a haI
      have hφa : IsProperConvex (φ a) := hφ a haI
      obtain ⟨hF_prop, hF_x₀⟩ := isProperConvex_partial_sum hφ hα hx₀' hi₀ K hK_sub
      have hqual : ∃ z₀ : H,
          ((α i₀ : EReal) * φ i₀ z₀ + ∑ i ∈ K, (α i : EReal) * φ i z₀) ≠ ⊤ ∧
          (α a : EReal) * φ a z₀ ≠ ⊤ ∧
          ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (α a : EReal) * φ a w ≤ M := by
        have hlt : φ a x₀ < (((φ a x₀).toReal + 1 : ℝ) : EReal) := by
          rw [← EReal.coe_toReal (hx₀' a haI) (hφa.ne_bot x₀), EReal.coe_lt_coe_iff]
          exact lt_add_one _
        refine ⟨x₀, hF_x₀, ?_, α a * ((φ a x₀).toReal + 1), ?_⟩
        · rw [← EReal.coe_toReal (hx₀' a haI) (hφa.ne_bot x₀), ← EReal.coe_mul]
          exact EReal.coe_ne_top _
        · filter_upwards [(hcont a haI ha_ne).eventually (isOpen_Iio.mem_nhds hlt)] with w hw_lt
          have hw_top : φ a w ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hw_lt le_top)
          rw [← EReal.coe_toReal hw_top (hφa.ne_bot w), EReal.coe_lt_coe_iff] at hw_lt
          rw [← EReal.coe_toReal hw_top (hφa.ne_bot w), ← EReal.coe_mul, EReal.coe_le_coe_iff]
          exact mul_le_mul_of_nonneg_left hw_lt.le hαa.le
      have hsum_eq : (fun z ↦ (α i₀ : EReal) * φ i₀ z +
            ∑ i ∈ insert a K, (α i : EReal) * φ i z) =
          (fun z ↦ (α i₀ : EReal) * φ i₀ z + ∑ i ∈ K, (α i : EReal) * φ i z) +
            (fun z ↦ (α a : EReal) * φ a z) :=
        funext fun z ↦ by
          rw [Finset.sum_insert ha]
          simp only [Pi.add_apply]
          abel
      rw [hsum_eq, subdifferential_innerₗ_add_eq hF_prop.convex_epigraph
        (hφa.const_mul hαa).convex_epigraph hF_prop.ne_bot (hφa.const_mul hαa).ne_bot hqual x,
        subdifferential_const_mul_pos hαa (φ a) x, ih hi₀_notK hK_sub]
      ext u
      simp only [Set.mem_add, Set.mem_smul_set, mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨sK, hs₀, hsK, rfl⟩, _, ⟨sa, hsa, rfl⟩, rfl⟩
        refine ⟨fun i ↦ if i = a then sa else sK i, by simpa [ha_ne.symm] using hs₀,
          fun i hi ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.1 hi with rfl | hiK
          · simpa using hsa
          · have hne : i ≠ a := fun h ↦ ha (h ▸ hiK)
            simpa [hne] using hsK i hiK
        · rw [Finset.sum_insert ha]
          simp only [ite_true, ha_ne.symm, ite_false]
          have hsumK : ∑ i ∈ K, α i • (if i = a then sa else sK i) = ∑ i ∈ K, α i • sK i :=
            Finset.sum_congr rfl fun i hiK ↦ by
              have hne : i ≠ a := fun h ↦ ha (h ▸ hiK)
              simp [hne]
          rw [hsumK]
          abel
      · rintro ⟨s, hs₀, hs, rfl⟩
        refine ⟨α i₀ • s i₀ + ∑ i ∈ K, α i • s i,
          ⟨s, hs₀, fun i hi ↦ hs i (Finset.mem_insert_of_mem hi), rfl⟩,
          α a • s a, ⟨s a, hs a (Finset.mem_insert_self a K), rfl⟩, ?_⟩
        rw [Finset.sum_insert ha]
        abel
  have hsum_eq : (fun z ↦ ∑ i ∈ I, (α i : EReal) * φ i z) =
      fun z ↦ (α i₀ : EReal) * φ i₀ z + ∑ i ∈ J, (α i : EReal) * φ i z :=
    funext fun z ↦ by conv_lhs => rw [hI_eq, Finset.sum_insert hi₀J]
  rw [hsum_eq, hrec J hi₀J (Finset.erase_subset i₀ I)]
  ext u
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs₀, hsJ, rfl⟩
    refine ⟨s, fun i hi ↦ ?_, ?_⟩
    · rcases eq_or_ne i i₀ with rfl | hne
      · exact hs₀
      · exact hsJ i (Finset.mem_erase.2 ⟨hne, hi⟩)
    · conv_rhs => rw [hI_eq, Finset.sum_insert hi₀J]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, hs i₀ hi₀, fun i hi ↦ hs i (Finset.mem_of_mem_erase hi), ?_⟩
    conv_lhs => rw [hI_eq, Finset.sum_insert hi₀J]

private lemma subdifferential_zero_ereal (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun _ : H ↦ (0 : EReal)) x = {0} := by
  ext s
  rw [TauCeti.mem_subdifferential_iff, mem_singleton_iff]
  simp only [ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
    innerₗ_apply_apply, true_and]
  constructor
  · intro h
    have h1 := h (x + s)
    rw [add_sub_cancel_left, ← EReal.coe_zero, EReal.coe_le_coe_iff,
      real_inner_self_eq_norm_sq] at h1
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg s])
  · rintro rfl y
    simp

/-- Variant of `VariationalAnalysis.subdifferential_finset_sum_pos_mul_of_continuousAt` allowing
`I = ∅` and phrasing the qualification via `{i ∈ I | ¬ ContinuousAt (φ i) x₀}.Subsingleton`. -/
theorem subdifferential_finset_sum_pos_mul_of_subsingleton_not_continuousAt [CompleteSpace H]
    {ι : Type*} (I : Finset ι) {φ : ι → H → EReal} (hφ : ∀ i ∈ I, IsProperConvex (φ i))
    {α : ι → ℝ} (hα : ∀ i ∈ I, 0 < α i)
    {x₀ : H} (hx₀ : x₀ ∈ ⋂ i ∈ I, {z | φ i z ≠ ⊤})
    (hcont : {i : ι | i ∈ I ∧ ¬ ContinuousAt (φ i) x₀}.Subsingleton) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ ∑ i ∈ I, (α i : EReal) * φ i z) x =
      {u : H | ∃ s : ι → H,
        (∀ i ∈ I, s i ∈ TauCeti.subdifferential (innerₗ H) (φ i) x) ∧
        u = ∑ i ∈ I, α i • s i} := by
  rcases I.eq_empty_or_nonempty with rfl | hI_ne
  · simp only [Finset.sum_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
    rw [subdifferential_zero_ereal]
    ext u
    simp only [mem_singleton_iff, mem_ofPred_eq]
    exact ⟨fun hu ↦ ⟨fun _ ↦ 0, hu⟩, fun ⟨_, hu⟩ ↦ hu⟩
  · by_cases hbad_ne : {i : ι | i ∈ I ∧ ¬ ContinuousAt (φ i) x₀}.Nonempty
    · obtain ⟨i₀, hi₀I, hi₀_nc⟩ := hbad_ne
      refine subdifferential_finset_sum_pos_mul_of_continuousAt I hφ hα hx₀ hi₀I
        (fun i hiI hne ↦ ?_) x
      by_contra hnc
      exact hne (hcont ⟨hiI, hnc⟩ ⟨hi₀I, hi₀_nc⟩)
    · obtain ⟨i₀, hi₀I⟩ := hI_ne
      refine subdifferential_finset_sum_pos_mul_of_continuousAt I hφ hα hx₀ hi₀I
        (fun i hiI _ ↦ ?_) x
      by_contra hnc
      exact hbad_ne ⟨i, hiI, hnc⟩

private lemma convex_epigraph_shift_sub_inner {φ : H → EReal}
    (hφ : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (x s : H) (c : ℝ) :
    Convex ℝ {p : H × ℝ | φ (x + p.1) + ((c - ⟪p.1, s⟫_ℝ : ℝ) : EReal) ≤ p.2} := by
  have hshift : Convex ℝ {p : H × ℝ | (fun z ↦ φ (x + z)) p.1 ≤ p.2} := by
    convert hφ.translate_preimage_left (x, (0 : ℝ)) using 1
    ext ⟨z, t⟩
    simp [add_comm]
  have haff := (TauCeti.convex_epigraph_add_affine_iff (innerₗ H)
    (f := fun z ↦ φ (x + z)) (-s) c).2 hshift
  convert haff using 1
  ext ⟨z, t⟩
  simp only [mem_ofPred_eq, innerₗ_apply_apply, inner_neg_right, sub_eq_add_neg, add_comm]

private lemma sep_alpha_neg_of_ri {D₁ D₂ : Set H}
    (h0D₁ : (0 : H) ∈ D₁) (hriD : (intrinsicInterior ℝ D₁ ∩ intrinsicInterior ℝ D₂).Nonempty)
    {aW : Submodule.span ℝ (D₁ ∪ D₂)} {α : ℝ} (hne : WithLp.toLp 2 (aW, α) ≠ 0)
    (hα_nonpos : α ≤ 0)
    (hle_of_zero : α = 0 → ∀ z₁ ∈ D₁, ∀ z₂ ∈ D₂, ⟪(aW : H), z₁⟫_ℝ ≤ ⟪(aW : H), z₂⟫_ℝ) :
    α < 0 := by
  refine lt_of_le_of_ne hα_nonpos fun hα0 ↦ ?_
  have haW_ne : aW ≠ 0 := fun ha0 ↦ hne <| by
    apply WithLp.ofLp_injective 2
    ext
    · exact congrArg Subtype.val ha0
    · exact hα0
  have hle_dom := hle_of_zero hα0
  obtain ⟨z₀, hz₀₁, hz₀₂⟩ := hriD
  let g₁ : H →ᵃ[ℝ] ℝ := AffineMap.const ℝ H ⟪(aW : H), z₀⟫_ℝ - (innerSL ℝ (aW : H)).toAffineMap
  have hg₁_eq : ∀ z ∈ D₁, ⟪(aW : H), z⟫_ℝ = ⟪(aW : H), z₀⟫_ℝ := fun z hz ↦ by
    have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := g₁)
      (fun y hy ↦ by
        change 0 ≤ ⟪(aW : H), z₀⟫_ℝ - ⟪(aW : H), y⟫_ℝ
        linarith [hle_dom y hy z₀ (intrinsicInterior_subset hz₀₂)]) hz₀₁ (by simp [g₁]) hz
    change ⟪(aW : H), z₀⟫_ℝ - ⟪(aW : H), z⟫_ℝ = 0 at h0
    linarith
  let g₂ : H →ᵃ[ℝ] ℝ := (innerSL ℝ (aW : H)).toAffineMap - AffineMap.const ℝ H ⟪(aW : H), z₀⟫_ℝ
  have hg₂_eq : ∀ z ∈ D₂, ⟪(aW : H), z⟫_ℝ = ⟪(aW : H), z₀⟫_ℝ := fun z hz ↦ by
    have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := g₂)
      (fun y hy ↦ by
        change 0 ≤ ⟪(aW : H), y⟫_ℝ - ⟪(aW : H), z₀⟫_ℝ
        linarith [hle_dom z₀ (intrinsicInterior_subset hz₀₁) y hy]) hz₀₂ (by simp [g₂]) hz
    change ⟪(aW : H), z⟫_ℝ - ⟪(aW : H), z₀⟫_ℝ = 0 at h0
    linarith
  have hz₀_zero : ⟪(aW : H), z₀⟫_ℝ = 0 := by simpa using (hg₁_eq 0 h0D₁).symm
  have hker : Submodule.span ℝ (D₁ ∪ D₂) ≤ LinearMap.ker (innerSL ℝ (aW : H)).toLinearMap :=
    Submodule.span_le.2 fun z hz ↦ by
      rcases hz with hz | hz
      · change ⟪(aW : H), z⟫_ℝ = 0
        rw [hg₁_eq z hz, hz₀_zero]
      · change ⟪(aW : H), z⟫_ℝ = 0
        rw [hg₂_eq z hz, hz₀_zero]
  exact haW_ne (Subtype.ext (inner_self_eq_zero.1 (hker aW.property)))

private lemma subdifferential_add_subset (φ₁ φ₂ : H → EReal) (x : H) :
    TauCeti.subdifferential (innerₗ H) φ₁ x + TauCeti.subdifferential (innerₗ H) φ₂ x ⊆
      TauCeti.subdifferential (innerₗ H) (φ₁ + φ₂) x := by
  rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
  rw [TauCeti.mem_subdifferential_iff] at hs₁ hs₂ ⊢
  refine ⟨EReal.add_ne_bot_iff.2 ⟨hs₁.1, hs₂.1⟩, EReal.add_ne_top hs₁.2.1 hs₂.2.1, fun y ↦ ?_⟩
  have h1 := hs₁.2.2 y
  have h2 := hs₂.2.2 y
  simp only [Pi.add_apply, innerₗ_apply_apply, inner_add_right] at h1 h2 ⊢
  rw [← EReal.coe_toReal hs₁.2.1 hs₁.1] at h1 ⊢
  rw [← EReal.coe_toReal hs₂.2.1 hs₂.1] at h2 ⊢
  rw [← EReal.coe_add] at h1 h2
  rw [← EReal.coe_add, ← EReal.coe_add,
    show (φ₁ x).toReal + (φ₂ x).toReal + (⟪y - x, s₁⟫_ℝ + ⟪y - x, s₂⟫_ℝ) =
      ((φ₁ x).toReal + ⟪y - x, s₁⟫_ℝ) + ((φ₂ x).toReal + ⟪y - x, s₂⟫_ℝ) by ring,
    EReal.coe_add]
  exact add_le_add h1 h2

/-- **Two-function Moreau–Rockafellar sum rule under relative-interior qualification**: in a
finite-dimensional real inner product space `H`, if `φ₁, φ₂ : H → EReal` are proper convex
functionals whose effective-domain relative interiors intersect
(`(intrinsicInterior ℝ {z | φ₁ z ≠ ⊤} ∩ intrinsicInterior ℝ {z | φ₂ z ≠ ⊤}).Nonempty`),
then `∂(φ₁ + φ₂)(x) = ∂φ₁(x) + ∂φ₂(x)` for every `x : H`. -/
theorem subdifferential_add_eq_of_intrinsicInterior [FiniteDimensional ℝ H] {φ₁ φ₂ : H → EReal}
    (hφ₁ : IsProperConvex φ₁) (hφ₂ : IsProperConvex φ₂)
    (hri : (intrinsicInterior ℝ {z | φ₁ z ≠ ⊤} ∩ intrinsicInterior ℝ {z | φ₂ z ≠ ⊤}).Nonempty)
    (x : H) :
    TauCeti.subdifferential (innerₗ H) (φ₁ + φ₂) x =
      TauCeti.subdifferential (innerₗ H) φ₁ x + TauCeti.subdifferential (innerₗ H) φ₂ x := by
  refine Subset.antisymm ?_ (subdifferential_add_subset φ₁ φ₂ x)
  intro s hs
  have hx_top : (φ₁ + φ₂) x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential _ hs
  have hx_mem : x ∈ {z | φ₁ z ≠ ⊤} ∩ {z | φ₂ z ≠ ⊤} :=
    dom_add_eq_inter hφ₁.ne_bot hφ₂.ne_bot ▸ hx_top
  have hx₁ : φ₁ x ≠ ⊤ := hx_mem.1
  have hx₂ : φ₂ x ≠ ⊤ := hx_mem.2
  let ψ₁ : H → EReal := fun z ↦ φ₁ (x + z) + (((-(φ₁ x).toReal - ⟪z, s⟫_ℝ : ℝ) : EReal))
  let ψ₂ : H → EReal := fun z ↦ φ₂ (x + z) + (((-(φ₂ x).toReal - ⟪z, (0 : H)⟫_ℝ : ℝ) : EReal))
  have hψ₁_epi : Convex ℝ {p : H × ℝ | ψ₁ p.1 ≤ p.2} :=
    convex_epigraph_shift_sub_inner hφ₁.convex_epigraph x s (-(φ₁ x).toReal)
  have hψ₂_epi : Convex ℝ {p : H × ℝ | ψ₂ p.1 ≤ p.2} :=
    convex_epigraph_shift_sub_inner hφ₂.convex_epigraph x 0 (-(φ₂ x).toReal)
  have hψ₁_bot : ∀ z, ψ₁ z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.2 ⟨hφ₁.ne_bot _, EReal.coe_ne_bot _⟩
  have hψ₂_bot : ∀ z, ψ₂ z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.2 ⟨hφ₂.ne_bot _, EReal.coe_ne_bot _⟩
  have hψ₁_zero : ψ₁ 0 = 0 := by
    dsimp only [ψ₁]
    rw [add_zero, inner_zero_left, sub_zero, ← EReal.coe_toReal hx₁ (hφ₁.ne_bot x),
      EReal.toReal_coe, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  have hψ₂_zero : ψ₂ 0 = 0 := by
    dsimp only [ψ₂]
    rw [add_zero, inner_zero_right, sub_zero, ← EReal.coe_toReal hx₂ (hφ₂.ne_bot x),
      EReal.toReal_coe, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  have hsum_nonneg : ∀ z : H, (0 : EReal) ≤ ψ₁ z + ψ₂ z := fun z ↦ by
    have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hs (x + z)
    simp only [Pi.add_apply, add_sub_cancel_left, innerₗ_apply_apply] at hsub
    rcases eq_or_ne (φ₁ (x + z)) ⊤ with hz1 | hz1
    · have h1 : ψ₁ z = ⊤ := by
        dsimp only [ψ₁]
        rw [hz1, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [h1, EReal.top_add_of_ne_bot (hψ₂_bot z)]
      exact le_top
    rcases eq_or_ne (φ₂ (x + z)) ⊤ with hz2 | hz2
    · have h2 : ψ₂ z = ⊤ := by
        dsimp only [ψ₂]
        rw [hz2, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [h2, EReal.add_top_of_ne_bot (hψ₁_bot z)]
      exact le_top
    rw [← EReal.coe_toReal hx₁ (hφ₁.ne_bot x), ← EReal.coe_toReal hx₂ (hφ₂.ne_bot x),
      ← EReal.coe_toReal hz1 (hφ₁.ne_bot _), ← EReal.coe_toReal hz2 (hφ₂.ne_bot _),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    dsimp only [ψ₁, ψ₂]
    rw [inner_zero_right, sub_zero, ← EReal.coe_toReal hz1 (hφ₁.ne_bot _),
      ← EReal.coe_toReal hz2 (hφ₂.ne_bot _), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith
  let D₁ : Set H := {z | ψ₁ z ≠ ⊤}
  let D₂ : Set H := {z | ψ₂ z ≠ ⊤}
  have hD₁_eq : D₁ = (-x) +ᵥ {z | φ₁ z ≠ ⊤} := by
    ext z
    simp only [D₁, ψ₁, mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    exact ⟨fun h h1 ↦ h (by rw [h1, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]),
      fun h1 ↦ EReal.add_ne_top h1 (EReal.coe_ne_top _)⟩
  have hD₂_eq : D₂ = (-x) +ᵥ {z | φ₂ z ≠ ⊤} := by
    ext z
    simp only [D₂, ψ₂, mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    exact ⟨fun h h2 ↦ h (by rw [h2, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]),
      fun h2 ↦ EReal.add_ne_top h2 (EReal.coe_ne_top _)⟩
  have h0D₁ : (0 : H) ∈ D₁ := by simp [D₁, hψ₁_zero]
  have h0D₂ : (0 : H) ∈ D₂ := by simp [D₂, hψ₂_zero]
  have hriD : (intrinsicInterior ℝ D₁ ∩ intrinsicInterior ℝ D₂).Nonempty := by
    obtain ⟨w₀, hw₁, hw₂⟩ := hri
    let T := (AffineIsometryEquiv.constVAdd ℝ H (-x)).toAffineIsometry
    have hT (S : Set H) : T '' S = (-x) +ᵥ S := Set.image_vadd
    refine ⟨-x + w₀, ?_, ?_⟩
    · rw [hD₁_eq, ← hT, T.intrinsicInterior_image]
      exact ⟨w₀, hw₁, rfl⟩
    · rw [hD₂_eq, ← hT, T.intrinsicInterior_image]
      exact ⟨w₀, hw₂, rfl⟩
  let W : Submodule ℝ H := Submodule.span ℝ (D₁ ∪ D₂)
  let E₁W : Set (WithLp 2 (W × ℝ)) := {p | ψ₁ (p.ofLp.1 : H) ≤ p.ofLp.2}
  let E₂W : Set (WithLp 2 (W × ℝ)) := {p | ψ₂ (p.ofLp.1 : H) < -p.ofLp.2}
  have hE₁W_ne : E₁W.Nonempty := ⟨WithLp.toLp 2 (0, 0), by
    change ψ₁ (0 : H) ≤ ((0 : ℝ) : EReal)
    rw [hψ₁_zero, EReal.coe_zero]⟩
  have hE₂W_ne : E₂W.Nonempty := ⟨WithLp.toLp 2 (0, -1), by
    change ψ₂ (0 : H) < ((-(-1 : ℝ) : ℝ) : EReal)
    rw [hψ₂_zero, neg_neg]
    exact EReal.coe_lt_coe_iff.2 zero_lt_one⟩
  have hE₁W_conv : Convex ℝ E₁W := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦
    hψ₁_epi (x := ((p₁.ofLp.1 : H), p₁.ofLp.2)) (y := ((p₂.ofLp.1 : H), p₂.ofLp.2))
      hp₁ hp₂ ha hb hab
  have hE₂W_conv : Convex ℝ E₂W := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
    have h := (convex_strictEpigraph hψ₂_epi hψ₂_bot)
      (x := ((p₁.ofLp.1 : H), -p₁.ofLp.2)) (y := ((p₂.ofLp.1 : H), -p₂.ofLp.2)) hp₁ hp₂ ha hb hab
    change ψ₂ (a • (p₁.ofLp.1 : H) + b • (p₂.ofLp.1 : H)) <
      -((a * p₁.ofLp.2 + b * p₂.ofLp.2 : ℝ) : EReal)
    rw [← EReal.coe_neg, show -(a * p₁.ofLp.2 + b * p₂.ofLp.2) =
      a * (-p₁.ofLp.2) + b * (-p₂.ofLp.2) by ring]
    simpa only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] using h
  have hE_W_disj : Disjoint E₁W E₂W := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    change ψ₁ (p.ofLp.1 : H) ≤ (p.ofLp.2 : EReal) at hp₁
    change ψ₂ (p.ofLp.1 : H) < ((-p.ofLp.2 : ℝ) : EReal) at hp₂
    have hp1_top : ψ₁ (p.ofLp.1 : H) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₁
    have hp2_top : ψ₂ (p.ofLp.1 : H) ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hp₂ le_top)
    have hle : ψ₁ (p.ofLp.1 : H) + ψ₂ (p.ofLp.1 : H) < (0 : EReal) := by
      rw [← EReal.coe_toReal hp1_top (hψ₁_bot _), ← EReal.coe_toReal hp2_top (hψ₂_bot _),
        ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      rw [← EReal.coe_toReal hp1_top (hψ₁_bot _), EReal.coe_le_coe_iff] at hp₁
      rw [← EReal.coe_toReal hp2_top (hψ₂_bot _), EReal.coe_lt_coe_iff] at hp₂
      linarith
    exact (hsum_nonneg (p.ofLp.1 : H)).not_gt hle
  obtain ⟨vsep, hvsep_ne, hvsep⟩ := exists_ne_zero_inner_le_of_disjoint
    hE₁W_ne hE₁W_conv hE₂W_ne hE₂W_conv hE_W_disj
  set aW : W := vsep.ofLp.1
  set α : ℝ := vsep.ofLp.2
  have hsep_pair : ∀ (z₁ : W) (t₁ : ℝ), ψ₁ z₁ ≤ t₁ → ∀ (z₂ : W) (t₂ : ℝ), ψ₂ z₂ < -t₂ →
      ⟪aW, z₁⟫_ℝ + α * t₁ ≤ ⟪aW, z₂⟫_ℝ + α * t₂ := fun z₁ t₁ h₁ z₂ t₂ h₂ ↦ by
    have h := hvsep (WithLp.toLp 2 (z₁, t₁)) h₁ (WithLp.toLp 2 (z₂, t₂)) h₂
    simpa only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial, aW, α, mul_comm] using h
  have hα_nonpos : α ≤ 0 := by
    by_contra hα_pos
    push Not at hα_pos
    have h := hsep_pair 0 (1 / α) (by
      rw [Submodule.coe_zero, hψ₁_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact (div_pos one_pos hα_pos).le) 0 (-1) (by
      rw [Submodule.coe_zero, hψ₂_zero, ← EReal.coe_neg, neg_neg, ← EReal.coe_zero,
        EReal.coe_lt_coe_iff]
      exact zero_lt_one)
    simp only [inner_zero_right, zero_add] at h
    rw [mul_one_div_cancel hα_pos.ne'] at h
    linarith
  have hα_neg : α < 0 :=
    sep_alpha_neg_of_ri h0D₁ hriD hvsep_ne hα_nonpos fun hα0 z₁ hz₁ z₂ hz₂ ↦ by
      have h := hsep_pair ⟨z₁, Submodule.subset_span (Or.inl hz₁)⟩ (ψ₁ z₁).toReal
        (EReal.le_coe_toReal hz₁) ⟨z₂, Submodule.subset_span (Or.inr hz₂)⟩
        (-(ψ₂ z₂).toReal - 1) (by
          conv_lhs => rw [← EReal.coe_toReal hz₂ (hψ₂_bot z₂)]
          rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
          linarith)
      simpa only [hα0, zero_mul, add_zero, Submodule.coe_inner] using h
  set u : H := (-α)⁻¹ • (aW : H)
  have hu_bound : ∀ z₁ ∈ D₁, ∀ z₂ ∈ D₂,
      ⟪u, z₁⟫_ℝ - (ψ₁ z₁).toReal ≤ ⟪u, z₂⟫_ℝ + (ψ₂ z₂).toReal := fun z₁ hz₁ z₂ hz₂ ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h := hsep_pair ⟨z₁, Submodule.subset_span (Or.inl hz₁)⟩ (ψ₁ z₁).toReal
      (EReal.le_coe_toReal hz₁) ⟨z₂, Submodule.subset_span (Or.inr hz₂)⟩
      (-(ψ₂ z₂).toReal - ε) (by
        conv_lhs => rw [← EReal.coe_toReal hz₂ (hψ₂_bot z₂)]
        rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
        linarith)
    simp only [Submodule.coe_inner] at h
    have hmul := mul_le_mul_of_nonneg_left h (inv_pos.2 (neg_pos.2 hα_neg)).le
    have hα_cancel : (-α)⁻¹ * α = -1 := by field_simp [hα_neg.ne]
    have hmul' : (-α)⁻¹ * ⟪(aW : H), z₁⟫_ℝ + ((-α)⁻¹ * α) * (ψ₁ z₁).toReal ≤
        (-α)⁻¹ * ⟪(aW : H), z₂⟫_ℝ + ((-α)⁻¹ * α) * (-(ψ₂ z₂).toReal - ε) := by linarith [hmul]
    rw [hα_cancel] at hmul'
    simp only [u, real_inner_smul_left]
    linarith
  have hs₁ : s + u ∈ TauCeti.subdifferential (innerₗ H) φ₁ x := by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ hφ₁.ne_bot hx₁]
    intro y hy
    have hb := hu_bound (y - x) (hD₁_eq ▸ ⟨y, hy, by simp [sub_eq_add_neg, add_comm]⟩) 0 h0D₂
    simp only [hψ₂_zero, EReal.toReal_zero, inner_zero_right, add_zero] at hb
    have hψ₁_toReal : (ψ₁ (y - x)).toReal = (φ₁ y).toReal - (φ₁ x).toReal - ⟪y - x, s⟫_ℝ := by
      dsimp only [ψ₁]
      conv_lhs => rw [add_sub_cancel, ← EReal.coe_toReal hy (hφ₁.ne_bot y),
        ← EReal.coe_add, EReal.toReal_coe]
      ring
    rw [hψ₁_toReal, real_inner_comm (y - x) u] at hb
    simp only [innerₗ_apply_apply, inner_add_right]
    linarith
  have hs₂ : -u ∈ TauCeti.subdifferential (innerₗ H) φ₂ x := by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ hφ₂.ne_bot hx₂]
    intro y hy
    have hb := hu_bound 0 h0D₁ (y - x) (hD₂_eq ▸ ⟨y, hy, by simp [sub_eq_add_neg, add_comm]⟩)
    simp only [hψ₁_zero, EReal.toReal_zero, inner_zero_right, sub_zero] at hb
    have hψ₂_toReal : (ψ₂ (y - x)).toReal = (φ₂ y).toReal - (φ₂ x).toReal := by
      dsimp only [ψ₂]
      conv_lhs => rw [add_sub_cancel, inner_zero_right, sub_zero,
        ← EReal.coe_toReal hy (hφ₂.ne_bot y), ← EReal.coe_add, EReal.toReal_coe]
      ring
    rw [hψ₂_toReal, real_inner_comm (y - x) u] at hb
    simp only [innerₗ_apply_apply, inner_neg_right]
    linarith
  exact Set.mem_add.2 ⟨s + u, hs₁, -u, hs₂, add_neg_cancel_right s u⟩

private lemma finset_sum_pos_mul_ri_props {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    {φ : ι → H → EReal} (hφ : ∀ i ∈ J, IsProperConvex (φ i))
    {α : ι → ℝ} (hα : ∀ i ∈ J, 0 < α i)
    (hri : (⋂ i ∈ J, intrinsicInterior ℝ {z | φ i z ≠ ⊤}).Nonempty) :
    IsProperConvex (fun z ↦ ∑ i ∈ J, (α i : EReal) * φ i z) ∧
      intrinsicInterior ℝ {z | (∑ i ∈ J, (α i : EReal) * φ i z) ≠ ⊤} =
        ⋂ i ∈ J, intrinsicInterior ℝ {z | φ i z ≠ ⊤} := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton b =>
    have hb := hφ b (Finset.mem_singleton_self b)
    have hαb := hα b (Finset.mem_singleton_self b)
    refine ⟨by simpa using hb.const_mul hαb, ?_⟩
    simpa using congrArg (intrinsicInterior ℝ) (dom_pos_mul_eq (φ := φ b) hαb)
  | cons b s hbs hs ih =>
    have hb := hφ b (Finset.mem_cons_self b s)
    have hαb := hα b (Finset.mem_cons_self b s)
    have hφs : ∀ i ∈ s, IsProperConvex (φ i) := fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi)
    have hαs : ∀ i ∈ s, 0 < α i := fun i hi ↦ hα i (Finset.mem_cons_of_mem hi)
    have hris : (⋂ i ∈ s, intrinsicInterior ℝ {z | φ i z ≠ ⊤}).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hri
      exact ⟨z₀, mem_iInter₂.2 fun i hi ↦ mem_iInter₂.1 hz₀ i (Finset.mem_cons_of_mem hi)⟩
    obtain ⟨hprop_s, hri_s⟩ := ih hφs hαs hris
    have hsum_eq : (fun z ↦ ∑ i ∈ Finset.cons b s hbs, (α i : EReal) * φ i z) =
        (fun z ↦ (α b : EReal) * φ b z) + (fun z ↦ ∑ i ∈ s, (α i : EReal) * φ i z) :=
      funext fun z ↦ Finset.sum_cons hbs
    have hri_inter_ne : (intrinsicInterior ℝ {z | (α b : EReal) * φ b z ≠ ⊤} ∩
        intrinsicInterior ℝ {z | (∑ i ∈ s, (α i : EReal) * φ i z) ≠ ⊤}).Nonempty := by
      rw [dom_pos_mul_eq hαb, hri_s]
      obtain ⟨z₀, hz₀⟩ := hri
      exact ⟨z₀, mem_iInter₂.1 hz₀ b (Finset.mem_cons_self b s),
        mem_iInter₂.2 fun i hi ↦ mem_iInter₂.1 hz₀ i (Finset.mem_cons_of_mem hi)⟩
    have hdom_inter_ne := hri_inter_ne.mono
      (inter_subset_inter intrinsicInterior_subset intrinsicInterior_subset)
    refine ⟨hsum_eq ▸ (hb.const_mul hαb).add_of_inter_nonempty hprop_s hdom_inter_ne, ?_⟩
    have hdom_eq : {z | (∑ i ∈ Finset.cons b s hbs, (α i : EReal) * φ i z) ≠ ⊤} =
        {z | (α b : EReal) * φ b z ≠ ⊤} ∩ {z | (∑ i ∈ s, (α i : EReal) * φ i z) ≠ ⊤} := by
      simpa only [← hsum_eq] using
        dom_add_eq_inter (hb.const_mul hαb).ne_bot hprop_s.ne_bot
    rw [hdom_eq,
      TauCeti.intrinsicInterior_inter (hb.const_mul hαb).convex_dom hprop_s.convex_dom hri_inter_ne,
      dom_pos_mul_eq hαb, hri_s]
    ext z
    simp

/-- **Finite-set Moreau–Rockafellar sum rule under relative-interior qualification**: in a
finite-dimensional real inner product space `H`, for a nonempty `Finset` `I`, proper convex
functionals `φ : ι → H → EReal`, and positive weights `α : ι → ℝ` (`∀ i ∈ I, 0 < α i`), if
`(⋂ i ∈ I, intrinsicInterior ℝ {z | φ i z ≠ ⊤}).Nonempty`, then
`∂(∑ i ∈ I, α i * φ i)(x) = {u | ∃ s, (∀ i ∈ I, s i ∈ ∂(φ i)(x)) ∧ u = ∑ i ∈ I, α i • s i}`. -/
theorem subdifferential_finset_sum_pos_mul_of_intrinsicInterior [FiniteDimensional ℝ H]
    {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    {φ : ι → H → EReal} (hφ : ∀ i ∈ I, IsProperConvex (φ i))
    {α : ι → ℝ} (hα : ∀ i ∈ I, 0 < α i)
    (hri : (⋂ i ∈ I, intrinsicInterior ℝ {z | φ i z ≠ ⊤}).Nonempty) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ ∑ i ∈ I, (α i : EReal) * φ i z) x =
      {u : H | ∃ s : ι → H,
        (∀ i ∈ I, s i ∈ TauCeti.subdifferential (innerₗ H) (φ i) x) ∧
        u = ∑ i ∈ I, α i • s i} := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sum_singleton, Finset.mem_singleton]
    rw [subdifferential_const_mul_pos (hα a (Finset.mem_singleton_self a)) (φ a) x]
    ext u
    simp only [Set.mem_smul_set, mem_ofPred_eq]
    exact ⟨fun ⟨sa, hsa, hu⟩ ↦ ⟨fun _ ↦ sa, fun i hi ↦ hi ▸ hsa, hu.symm⟩,
      fun ⟨s, hs, hu⟩ ↦ ⟨s a, hs a rfl, hu.symm⟩⟩
  | cons a t hat ht ih =>
    have hαa := hα a (Finset.mem_cons_self a t)
    have hφa := hφ a (Finset.mem_cons_self a t)
    have hαt : ∀ i ∈ t, 0 < α i := fun i hi ↦ hα i (Finset.mem_cons_of_mem hi)
    have hφt : ∀ i ∈ t, IsProperConvex (φ i) := fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi)
    have hrit : (⋂ i ∈ t, intrinsicInterior ℝ {z | φ i z ≠ ⊤}).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hri
      exact ⟨z₀, mem_iInter₂.2 fun i hi ↦ mem_iInter₂.1 hz₀ i (Finset.mem_cons_of_mem hi)⟩
    obtain ⟨hprop_t, hri_t⟩ := finset_sum_pos_mul_ri_props t ht hφt hαt hrit
    have hri_at : (intrinsicInterior ℝ {z | (α a : EReal) * φ a z ≠ ⊤} ∩
        intrinsicInterior ℝ {z | (∑ i ∈ t, (α i : EReal) * φ i z) ≠ ⊤}).Nonempty := by
      rw [dom_pos_mul_eq hαa, hri_t]
      obtain ⟨z₀, hz₀⟩ := hri
      exact ⟨z₀, mem_iInter₂.1 hz₀ a (Finset.mem_cons_self a t),
        mem_iInter₂.2 fun i hi ↦ mem_iInter₂.1 hz₀ i (Finset.mem_cons_of_mem hi)⟩
    have hsum_eq : (fun z ↦ ∑ i ∈ Finset.cons a t hat, (α i : EReal) * φ i z) =
        (fun z ↦ (α a : EReal) * φ a z) + (fun z ↦ ∑ i ∈ t, (α i : EReal) * φ i z) :=
      funext fun z ↦ Finset.sum_cons hat
    rw [hsum_eq, subdifferential_add_eq_of_intrinsicInterior (hφa.const_mul hαa) hprop_t hri_at x,
      subdifferential_const_mul_pos hαa (φ a) x, ih hφt hαt hrit]
    ext u
    simp only [Set.mem_add, Set.mem_smul_set, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨sa, hsa, rfl⟩, _, ⟨st, hst, rfl⟩, rfl⟩
      refine ⟨fun i ↦ if i = a then sa else st i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_cons.1 hi with rfl | hit
        · simpa using hsa
        · have hne : i ≠ a := fun h ↦ hat (h ▸ hit)
          simpa [hne] using hst i hit
      · rw [Finset.sum_cons hat]
        simp only [ite_true]
        congr 1
        refine Finset.sum_congr rfl fun i hit ↦ ?_
        have hne : i ≠ a := fun h ↦ hat (h ▸ hit)
        simp [hne]
    · rintro ⟨s, hs, rfl⟩
      exact ⟨α a • s a, ⟨s a, hs a (Finset.mem_cons_self a t), rfl⟩,
        ∑ i ∈ t, α i • s i, ⟨s, fun i hi ↦ hs i (Finset.mem_cons_of_mem hi), rfl⟩,
        (Finset.sum_cons (f := fun i ↦ α i • s i) hat).symm⟩

private lemma convexOn_finset_sum_nonneg_mul {ι : Type*} (K : Finset ι) {φ : ι → H → ℝ}
    (hφ : ∀ i ∈ K, ConvexOn ℝ Set.univ (φ i)) {lam : ι → ℝ} (hlam : ∀ i ∈ K, 0 ≤ lam i) :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ K, lam i * φ i z) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert b K' hb ih =>
    have h1 : ConvexOn ℝ Set.univ (fun z ↦ lam b * φ b z) :=
      (hφ b (Finset.mem_insert_self b K')).smul (hlam b (Finset.mem_insert_self b K'))
    have h2 : ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ K', lam i * φ i z) :=
      ih (fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hlam i (Finset.mem_insert_of_mem hi))
    have heq : (fun z ↦ ∑ i ∈ insert b K', lam i * φ i z) =
        (fun z ↦ lam b * φ b z) + (fun z ↦ ∑ i ∈ K', lam i * φ i z) :=
      funext fun z ↦ Finset.sum_insert hb
    exact heq ▸ h1.add h2

/-- **Nonnegative-weight Moreau–Rockafellar sum rule for real-valued convex functions**: in a
finite-dimensional real inner product space `H`, for any `Finset` `I`, convex functions
`φ : ι → H → ℝ` on `Set.univ`, and nonnegative weights `lam : ι → ℝ` (`∀ i ∈ I, 0 ≤ lam i`),
`∂(∑ i ∈ I, lam i * φ i)(x) = ∑ i ∈ I, lam i • ∂(φ i)(x)` for every `x : H`. -/
theorem subdifferential_finset_sum_nonneg_mul [FiniteDimensional ℝ H] {ι : Type*} (I : Finset ι)
    {φ : ι → H → ℝ} (hφ : ∀ i ∈ I, ConvexOn ℝ Set.univ (φ i))
    {lam : ι → ℝ} (hlam : ∀ i ∈ I, 0 ≤ lam i) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ ((∑ i ∈ I, lam i * φ i z : ℝ) : EReal)) x =
      ∑ i ∈ I, lam i • TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ i z : EReal)) x := by
  classical
  have : Nonempty H := ⟨x⟩
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, EReal.coe_zero]
    rw [subdifferential_zero_ereal]
    rfl
  | @insert a K ha ih =>
    have hφa : ConvexOn ℝ Set.univ (φ a) := hφ a (Finset.mem_insert_self a K)
    have hlama : 0 ≤ lam a := hlam a (Finset.mem_insert_self a K)
    have hφK : ∀ i ∈ K, ConvexOn ℝ Set.univ (φ i) := fun i hi ↦
      hφ i (Finset.mem_insert_of_mem hi)
    have hlamK : ∀ i ∈ K, 0 ≤ lam i := fun i hi ↦ hlam i (Finset.mem_insert_of_mem hi)
    rcases hlama.eq_or_lt with hlama0 | hlama_pos
    · have hsum_eq : (fun z ↦ ((∑ i ∈ insert a K, lam i * φ i z : ℝ) : EReal)) =
          fun z ↦ ((∑ i ∈ K, lam i * φ i z : ℝ) : EReal) :=
        funext fun z ↦ by rw [Finset.sum_insert ha, ← hlama0, zero_mul, zero_add]
      have hne_a :
          (TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ a z : EReal)) x).Nonempty :=
        (subdifferential_nonempty_convex_isCompact (isProperConvex_coe_of_convexOn hφa)
          (by simp)).1
      rw [hsum_eq, ih hφK hlamK, Finset.sum_insert ha, ← hlama0, Set.zero_smul_set hne_a, zero_add]
    · have hprop_a : IsProperConvex (fun z ↦ (lam a : EReal) * (φ a z : EReal)) :=
        (isProperConvex_coe_of_convexOn hφa).const_mul hlama_pos
      have hprop_K : IsProperConvex (fun z ↦ ((∑ i ∈ K, lam i * φ i z : ℝ) : EReal)) :=
        isProperConvex_coe_of_convexOn (convexOn_finset_sum_nonneg_mul K hφK hlamK)
      have hri : (intrinsicInterior ℝ {z : H | (lam a : EReal) * (φ a z : EReal) ≠ ⊤} ∩
          intrinsicInterior ℝ {z : H | ((∑ i ∈ K, lam i * φ i z : ℝ) : EReal) ≠ ⊤}).Nonempty := by
        rw [dom_pos_mul_eq hlama_pos]
        exact ⟨x, by simp [TauCeti.intrinsicInterior_univ]⟩
      have hsum_eq : (fun z ↦ ((∑ i ∈ insert a K, lam i * φ i z : ℝ) : EReal)) =
          (fun z ↦ (lam a : EReal) * (φ a z : EReal)) +
            (fun z ↦ ((∑ i ∈ K, lam i * φ i z : ℝ) : EReal)) :=
        funext fun z ↦ by
          rw [Finset.sum_insert ha, EReal.coe_add, EReal.coe_mul]
          rfl
      rw [hsum_eq, subdifferential_add_eq_of_intrinsicInterior hprop_a hprop_K hri x,
        subdifferential_const_mul_pos hlama_pos (fun z ↦ (φ a z : EReal)) x, ih hφK hlamK,
        Finset.sum_insert ha]

end SumRules

/-! ### Qualification Sharpness and Non-Closed Unbounded Separation Benchmarks -/

section SharpnessBenchmarks

/-- **Failure of the Moreau–Rockafellar sum rule without qualification**: on `ℝ`, there exist
proper, lower semicontinuous, convex functionals `f₁, f₂ : ℝ → EReal` with nonempty intersection
of effective domains such that `∂f₁(0) + ∂f₂(0) = ∅ ⊂ ℝ = ∂(f₁ + f₂)(0)`. -/
theorem exists_proper_lsc_convex_subdifferential_add_strict_ssubset :
    ∃ f₁ f₂ : ℝ → EReal,
      IsProperConvex f₁ ∧ IsProperConvex f₂ ∧
      LowerSemicontinuous f₁ ∧ LowerSemicontinuous f₂ ∧
      ({x : ℝ | f₁ x ≠ ⊤} ∩ {x : ℝ | f₂ x ≠ ⊤}).Nonempty ∧
      TauCeti.subdifferential (innerₗ ℝ) f₁ 0 +
        TauCeti.subdifferential (innerₗ ℝ) f₂ 0 = ∅ ∧
      TauCeti.subdifferential (innerₗ ℝ) (f₁ + f₂) 0 = Set.univ ∧
      TauCeti.subdifferential (innerₗ ℝ) f₁ 0 +
        TauCeti.subdifferential (innerₗ ℝ) f₂ 0 ⊂
        TauCeti.subdifferential (innerₗ ℝ) (f₁ + f₂) 0 := by
  let f₁ : ℝ → EReal := fun x ↦ if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤
  let f₂ : ℝ → EReal := Optimization.erealIndicator (Iic (0 : ℝ))
  have hf₁_prop : IsProperConvex f₁ := by
    refine ⟨fun x ↦ ?_, ⟨0, by simp [f₁]⟩, ?_⟩
    · dsimp only [f₁]
      split_ifs
      · exact EReal.coe_ne_bot _
      · exact top_ne_bot
    · have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x ↦ -Real.sqrt x) := by
        refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
        change -Real.sqrt (a * x + b * y) ≤ a * (-Real.sqrt x) + b * (-Real.sqrt y)
        have hsq : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
          rw [Real.le_sqrt (by positivity) (by nlinarith [mem_Ici.1 hx, mem_Ici.1 hy])]
          have hid : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 +
              a * b * (Real.sqrt x - Real.sqrt y) ^ 2 =
              (a + b) * (a * Real.sqrt x ^ 2 + b * Real.sqrt y ^ 2) := by ring
          rw [hab, one_mul, Real.sq_sqrt (mem_Ici.1 hx), Real.sq_sqrt (mem_Ici.1 hy)] at hid
          nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt x - Real.sqrt y))]
        linarith
      simpa only [f₁, mem_Ici] using
        (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Ici (0 : ℝ)) (u := fun x ↦ -Real.sqrt x)).1
          hconv
  have hf₂_prop : IsProperConvex f₂ := isProperConvex_erealIndicator ⟨0, le_rfl⟩ (convex_Iic 0)
  have hf₁_lsc : LowerSemicontinuous f₁ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      have hpre : f₁ ⁻¹' Iic ⊥ = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ hf₁_prop.ne_bot x (le_bot_iff.1 hx)
      rw [hpre]
      exact isClosed_empty
    | top => simp [isClosed_univ]
    | coe r =>
      have hpre : f₁ ⁻¹' Iic (r : EReal) = Ici (0 : ℝ) ∩ (fun x ↦ -Real.sqrt x) ⁻¹' Iic r := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_Ici, f₁]
        split_ifs with hx
        · simp only [EReal.coe_le_coe_iff, hx, true_and]
        · simp [hx]
      rw [hpre]
      exact isClosed_Ici.inter (isClosed_Iic.preimage Real.continuous_sqrt.neg)
  have hf₂_lsc : LowerSemicontinuous f₂ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      have hpre : f₂ ⁻¹' Iic ⊥ = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ hf₂_prop.ne_bot x (le_bot_iff.1 hx)
      rw [hpre]
      exact isClosed_empty
    | top => simp [isClosed_univ]
    | coe r =>
      by_cases hr : 0 ≤ r
      · have hpre : f₂ ⁻¹' Iic (r : EReal) = Iic (0 : ℝ) := by
          ext x
          simp only [mem_preimage, mem_Iic, f₂]
          by_cases hx : x ≤ 0
          · rw [Optimization.erealIndicator_of_mem hx, ← EReal.coe_zero, EReal.coe_le_coe_iff]
            exact ⟨fun _ ↦ hx, fun _ ↦ hr⟩
          · rw [Optimization.erealIndicator_of_notMem hx]
            exact ⟨fun h ↦ (EReal.coe_ne_top r (top_unique h)).elim, fun h ↦ (hx h).elim⟩
        rw [hpre]
        exact isClosed_Iic
      · have hpre : f₂ ⁻¹' Iic (r : EReal) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
          simp only [mem_preimage, mem_Iic, f₂] at hx
          by_cases hx0 : x ≤ 0
          · rw [Optimization.erealIndicator_of_mem hx0, ← EReal.coe_zero,
              EReal.coe_le_coe_iff] at hx
            exact hr hx
          · rw [Optimization.erealIndicator_of_notMem hx0] at hx
            exact EReal.coe_ne_top r (top_unique hx)
        rw [hpre]
        exact isClosed_empty
  have hf₁_empty : TauCeti.subdifferential (innerₗ ℝ) f₁ 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun s hs ↦ ?_
    let t : ℝ := 1 / (|s| + 2)
    have ht_pos : 0 < t := by positivity
    have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) hs (t ^ 2)
    have h0 : f₁ 0 = 0 := by simp [f₁]
    have ht2 : f₁ (t ^ 2) = ((-t : ℝ) : EReal) := by
      simp [f₁, sq_nonneg t, Real.sqrt_sq ht_pos.le]
    rw [h0, ht2, zero_add, sub_zero, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
      EReal.coe_le_coe_iff] at hle
    have hst : (|s| + 2) * t = 1 := by
      dsimp only [t]
      field_simp
    have h1 : s * t ≤ -1 := by
      have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ |s| + 2 by positivity)
      have hre : (|s| + 2) * (s * t ^ 2) = s * t * ((|s| + 2) * t) := by ring
      rw [hre, hst, mul_one] at hmul
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ |s| + 2 by positivity)
    have h3 : (|s| + 2) * (s * t) = s := by
      calc (|s| + 2) * (s * t) = s * ((|s| + 2) * t) := by ring
        _ = s := by rw [hst, mul_one]
    rw [h3] at h2
    linarith [neg_abs_le s]
  have hadd_univ : TauCeti.subdifferential (innerₗ ℝ) (f₁ + f₂) 0 = Set.univ := by
    ext s
    simp only [mem_univ, iff_true]
    rw [TauCeti.mem_subdifferential_iff]
    have hf10 : f₁ 0 = 0 := by simp [f₁]
    have hf20 : f₂ 0 = 0 := Optimization.erealIndicator_of_mem (mem_Iic.2 (le_refl (0 : ℝ)))
    refine ⟨by simp [hf10, hf20], by simp [hf10, hf20], fun y ↦ ?_⟩
    simp only [Pi.add_apply, hf10, hf20, zero_add, sub_zero, innerₗ_apply_apply]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have h1 : f₁ y = ⊤ := by simp [f₁, not_le.2 hy]
      rw [h1, EReal.top_add_of_ne_bot (hf₂_prop.ne_bot y)]
      exact le_top
    · simp [hf10, hf20]
    · have h2 : f₂ y = ⊤ := Optimization.erealIndicator_of_notMem (not_le.2 hy)
      rw [h2, EReal.add_top_of_ne_bot (hf₁_prop.ne_bot y)]
      exact le_top
  refine ⟨f₁, f₂, hf₁_prop, hf₂_prop, hf₁_lsc, hf₂_lsc, ?_, by rw [hf₁_empty, Set.empty_add],
    hadd_univ, ?_⟩
  · refine ⟨0, by simp [f₁], ?_⟩
    change Optimization.erealIndicator (Iic (0 : ℝ)) 0 ≠ ⊤
    rw [Optimization.erealIndicator_of_mem (mem_Iic.2 (le_refl (0 : ℝ)))]
    exact EReal.zero_ne_top
  · rw [hf₁_empty, Set.empty_add, hadd_univ]
    exact empty_ssubset.2 ⟨0, mem_univ 0⟩

/-- **Non-strict hyperplane separation of non-closed and unbounded convex sets in `ℝ²`**: there
exist nonempty, convex, disjoint subsets `C₁, C₂ ⊆ EuclideanSpace ℝ (Fin 2)` such that `C₁` is
open and not closed, `C₂` is unbounded, `(closure C₁ ∩ closure C₂).Nonempty`, no `a` and `ε > 0`
satisfy `⟪a, x₁⟫_ℝ + ε ≤ ⟪a, x₂⟫_ℝ` on `C₁ × C₂`, and yet there exists `a ≠ 0` separating `C₁`
and `C₂`. -/
theorem exists_disjoint_convex_not_strictly_separable :
    ∃ C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2)),
      C₁.Nonempty ∧ Convex ℝ C₁ ∧ C₂.Nonempty ∧ Convex ℝ C₂ ∧ Disjoint C₁ C₂ ∧
      IsOpen C₁ ∧ ¬ IsClosed C₁ ∧ ¬ Bornology.IsBounded C₂ ∧
      (closure C₁ ∩ closure C₂).Nonempty ∧
      (¬ ∃ (a : EuclideanSpace ℝ (Fin 2)) (ε : ℝ), 0 < ε ∧
        ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, ⟪a, x₁⟫_ℝ + ε ≤ ⟪a, x₂⟫_ℝ) ∧
      ∃ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 ∧
        ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, ⟪a, x₁⟫_ℝ ≤ ⟪a, x₂⟫_ℝ := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let C₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball p 1
  let C₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | z.ofLp 1 = 0}
  have hC₁_ne : C₁.Nonempty := ⟨p, Metric.mem_ball_self zero_lt_one⟩
  have hC₁_conv : Convex ℝ C₁ := convex_ball p 1
  have hC₂_ne : C₂.Nonempty := ⟨0, rfl⟩
  have hC₂_conv : Convex ℝ C₂ := fun x hx y hy u v _ _ _ ↦ by
    change (u • x + v • y).ofLp 1 = 0
    change x.ofLp 1 = 0 at hx
    change y.ofLp 1 = 0 at hy
    simp [hx, hy]
  have hdisj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rw [Metric.mem_ball, dist_eq_norm] at hz₁
    change z.ofLp 1 = 0 at hz₂
    have hcoord : (1 : ℝ) ≤ ‖z - p‖ := by
      have hle := PiLp.norm_apply_le (z - p) 1
      have hval : ‖(z - p).ofLp 1‖ = 1 := by
        simp [p, hz₂]
      rwa [hval] at hle
    linarith
  have hp_norm : ‖p‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, p]
  have h0_cl₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure C₁ := by
    rw [closure_ball p one_ne_zero, Metric.mem_closedBall, dist_zero_left, hp_norm]
  have h0_not_C₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∉ C₁ := by
    rw [Metric.mem_ball, dist_zero_left, hp_norm]
    exact lt_irrefl 1
  have hC₁_not_cl : ¬ IsClosed C₁ := fun hcl ↦ h0_not_C₁ (hcl.closure_eq ▸ h0_cl₁)
  have hC₂_unbd : ¬ Bornology.IsBounded C₂ := by
    intro hbd
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbd
    let M : ℝ := max R 0 + 1
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![M, 0]
    have hq_mem : q ∈ C₂ := rfl
    have hM_pos : 0 < M := by positivity
    have hq_norm : M ≤ ‖q‖ := by
      have hle := PiLp.norm_apply_le q 0
      simpa [q, Real.norm_of_nonneg hM_pos.le] using hle
    have hqR : ‖q‖ ≤ R := hR q hq_mem
    have hR_le : R ≤ max R 0 := le_max_left R 0
    linarith [show M = max R 0 + 1 from rfl]
  have hcl_inter : (closure C₁ ∩ closure C₂).Nonempty :=
    ⟨0, h0_cl₁, subset_closure (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ C₂ from rfl)⟩
  have hno_strict : ¬ ∃ (a : EuclideanSpace ℝ (Fin 2)) (ε : ℝ), 0 < ε ∧
      ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, ⟪a, x₁⟫_ℝ + ε ≤ ⟪a, x₂⟫_ℝ := by
    rintro ⟨a, ε, hε, hsep⟩
    have hsub : C₁ ⊆ {x₁ : EuclideanSpace ℝ (Fin 2) | ⟪a, x₁⟫_ℝ + ε ≤ 0} := fun x₁ hx₁ ↦ by
      simpa using hsep x₁ hx₁ 0 (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ C₂ from rfl)
    have hcl_sub := closure_minimal hsub
      (isClosed_le ((continuous_const.inner continuous_id).add continuous_const) continuous_const)
    have h0_le := hcl_sub h0_cl₁
    simp only [mem_ofPred_eq, inner_zero_right, zero_add] at h0_le
    linarith
  exact ⟨C₁, C₂, hC₁_ne, hC₁_conv, hC₂_ne, hC₂_conv, hdisj, Metric.isOpen_ball, hC₁_not_cl,
    hC₂_unbd, hcl_inter, hno_strict,
    exists_ne_zero_inner_le_of_disjoint hC₁_ne hC₁_conv hC₂_ne hC₂_conv hdisj⟩

end SharpnessBenchmarks

end VariationalAnalysis
