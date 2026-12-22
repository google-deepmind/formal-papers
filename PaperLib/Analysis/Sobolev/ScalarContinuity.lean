/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.CompactCoercive
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Variational.DirectMethod
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Scalarly Continuous Curves and the Lions–Magenes Lemma

A curve `u : α → X` into a real topological module `X` is *scalarly continuous* within `S ⊆ α` at
`t₀` (or on `S`, written `u ∈ C^0_{\mathrm{sc}}(S; X)`) if `t ↦ φ (u t)` is continuous within `S`
at `t₀` (respectively on `S`) for every `φ : StrongDual ℝ X`. We develop the calculus of scalarly
continuous maps and prove Lemma 8.1 of Lions and Magenes (*Non-Homogeneous Boundary Value Problems
and Applications*, Vol. I, Ch. 3, §8.4): for reflexive `X`, injective `ι : X →L[ℝ] Y`, and `a < b`,
every curve in `L^∞(a, b; X) ∩ C^0_{\mathrm{sc}}([a, b]; Y)` admits a unique representative on
`[a, b]` in `C^0_{\mathrm{sc}}([a, b]; X)` preserving the uniform norm bound everywhere on `[a, b]`.

## Main declarations

* `MeasureTheory.IsScalarlyContinuousWithinAt`, `MeasureTheory.IsScalarlyContinuousOn`,
  `MeasureTheory.isScalarlyContinuousOn_iff_forall_dual`,
  `MeasureTheory.isScalarlyContinuousWithinAt_iff_toWeakSpace`,
  `MeasureTheory.isScalarlyContinuousOn_iff_toWeakSpace`,
  `ContinuousWithinAt.isScalarlyContinuousWithinAt`, `ContinuousOn.isScalarlyContinuousOn`,
  `MeasureTheory.IsScalarlyContinuousWithinAt.comp_continuousLinearMap`,
  `MeasureTheory.IsScalarlyContinuousOn.comp_continuousLinearMap`.
* `MeasureTheory.norm_le_of_isScalarlyContinuousWithinAt_tendsto`,
  `MeasureTheory.norm_le_liminf_of_isScalarlyContinuousWithinAt_tendsto`,
  `MeasureTheory.exists_norm_le_of_isScalarlyContinuousOn_isCompact`,
  `MeasureTheory.dense_range_comp_of_injective_of_surjective_inclusionInDoubleDual`,
  `MeasureTheory.isScalarlyContinuousWithinAt_of_comp_of_norm_le`,
  `MeasureTheory.isScalarlyContinuousOn_of_comp_of_norm_le`,
  `MeasureTheory.eqOn_Icc_of_isScalarlyContinuousOn_ae_eq`,
  `MeasureTheory.exists_isScalarlyContinuousOn_Icc_of_ae_norm_le`,
  `MeasureTheory.lions_magenes_scalar_continuity_iff` (and `InnerProductSpace` specializations).
* `MeasureTheory.dyadicTent`, `MeasureTheory.dyadicTentCurve`, `MeasureTheory.harmonicTentCurve`,
  `MeasureTheory.exists_isScalarlyContinuousOn_not_continuousWithinAt_lp`,
  `MeasureTheory.not_exists_isScalarlyContinuousOn_Icc_ae_eq_indicator`,
  `MeasureTheory.exists_continuousOn_comp_not_isScalarlyContinuousOn_lp`.

## References

* Mauro Bonafini, Van Phu Cuong Le, Riccardo Molinarolo, *On fractional semilinear wave
  equations in non-cylindrical domains*, arXiv:2601.18355 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### Scalar continuity predicates, weak-topology equivalence, and algebra -/

section MonoidDefs
variable {α X : Type*} [TopologicalSpace α] [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- A map `u : α → X` into a real topological module is scalarly continuous within `S` at `t₀` if
`t ↦ φ (u t)` is continuous within `S` at `t₀` for every `φ : StrongDual ℝ X`. -/
def IsScalarlyContinuousWithinAt (u : α → X) (S : Set α) (t₀ : α) : Prop :=
  ∀ φ : StrongDual ℝ X, ContinuousWithinAt (fun t ↦ φ (u t)) S t₀

theorem isScalarlyContinuousWithinAt_def (u : α → X) (S : Set α) (t₀ : α) :
    IsScalarlyContinuousWithinAt u S t₀ ↔
      ∀ φ : StrongDual ℝ X, ContinuousWithinAt (fun t ↦ φ (u t)) S t₀ := Iff.rfl

/-- A map `u : α → X` into a real topological module is scalarly continuous on `S` if it is
scalarly continuous within `S` at every `t₀ ∈ S`. -/
def IsScalarlyContinuousOn (u : α → X) (S : Set α) : Prop :=
  ∀ t₀ ∈ S, IsScalarlyContinuousWithinAt u S t₀

theorem isScalarlyContinuousOn_def (u : α → X) (S : Set α) :
    IsScalarlyContinuousOn u S ↔ ∀ t₀ ∈ S, IsScalarlyContinuousWithinAt u S t₀ := Iff.rfl

theorem isScalarlyContinuousOn_iff_forall_dual {u : α → X} {S : Set α} :
    IsScalarlyContinuousOn u S ↔ ∀ φ : StrongDual ℝ X, ContinuousOn (fun t ↦ φ (u t)) S :=
  ⟨fun h φ t₀ ht₀ ↦ h t₀ ht₀ φ, fun h t₀ ht₀ φ ↦ h φ t₀ ht₀⟩

/-- Scalar continuity is equivalent to continuity into `WeakSpace ℝ X`. -/
theorem isScalarlyContinuousWithinAt_iff_toWeakSpace {u : α → X} {S : Set α} {t₀ : α} :
    IsScalarlyContinuousWithinAt u S t₀ ↔
      ContinuousWithinAt (fun t ↦ toWeakSpace ℝ X (u t)) S t₀ :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.symm

theorem isScalarlyContinuousOn_iff_toWeakSpace {u : α → X} {S : Set α} :
    IsScalarlyContinuousOn u S ↔ ContinuousOn (fun t ↦ toWeakSpace ℝ X (u t)) S :=
  forall₂_congr fun _ _ ↦ isScalarlyContinuousWithinAt_iff_toWeakSpace
end MonoidDefs
end MeasureTheory

section ContinuityDot
variable {α X : Type*} [TopologicalSpace α] [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- Continuity implies scalar continuity within a set at a point. -/
theorem ContinuousWithinAt.isScalarlyContinuousWithinAt {u : α → X} {S : Set α} {t₀ : α}
    (hu : ContinuousWithinAt u S t₀) : MeasureTheory.IsScalarlyContinuousWithinAt u S t₀ :=
  fun φ ↦ φ.continuous.continuousAt.comp_continuousWithinAt hu

/-- Continuity on a set implies scalar continuity on that set. -/
theorem ContinuousOn.isScalarlyContinuousOn {u : α → X} {S : Set α} (hu : ContinuousOn u S) :
    MeasureTheory.IsScalarlyContinuousOn u S :=
  fun _ ht₀ ↦ (hu _ ht₀).isScalarlyContinuousWithinAt
end ContinuityDot

namespace MeasureTheory

section Monoid
variable {α X Y : Type*} [TopologicalSpace α] [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

@[simp] theorem isScalarlyContinuousWithinAt_zero (S : Set α) (t₀ : α) :
    IsScalarlyContinuousWithinAt (0 : α → X) S t₀ :=
  continuousWithinAt_const.isScalarlyContinuousWithinAt

@[simp] theorem isScalarlyContinuousOn_zero (S : Set α) :
    IsScalarlyContinuousOn (0 : α → X) S := continuousOn_const.isScalarlyContinuousOn

@[simp] theorem isScalarlyContinuousWithinAt_const (x : X) (S : Set α) (t₀ : α) :
    IsScalarlyContinuousWithinAt (fun _ : α ↦ x) S t₀ :=
  continuousWithinAt_const.isScalarlyContinuousWithinAt

@[simp] theorem isScalarlyContinuousOn_const (x : X) (S : Set α) :
    IsScalarlyContinuousOn (fun _ : α ↦ x) S := continuousOn_const.isScalarlyContinuousOn

@[simp] theorem isScalarlyContinuousOn_empty (u : α → X) : IsScalarlyContinuousOn u ∅ :=
  fun _ ht ↦ False.elim ht

/-- Congruence of scalar continuity under equality on `S` (and at `t₀`). -/
theorem IsScalarlyContinuousWithinAt.congr {u v : α → X} {S : Set α} {t₀ : α}
    (hu : IsScalarlyContinuousWithinAt u S t₀) (hS : ∀ t ∈ S, v t = u t) (ht₀ : v t₀ = u t₀) :
    IsScalarlyContinuousWithinAt v S t₀ :=
  fun φ ↦ (hu φ).congr (fun t ht ↦ congrArg φ (hS t ht)) (congrArg φ ht₀)

theorem IsScalarlyContinuousOn.congr {u v : α → X} {S : Set α}
    (hu : IsScalarlyContinuousOn u S) (h : EqOn v u S) : IsScalarlyContinuousOn v S :=
  fun t₀ ht₀ ↦ (hu t₀ ht₀).congr h (h ht₀)

/-- Subset monotonicity of scalar continuity. -/
theorem IsScalarlyContinuousWithinAt.mono {u : α → X} {S T : Set α} {t₀ : α}
    (hu : IsScalarlyContinuousWithinAt u T t₀) (hST : S ⊆ T) :
    IsScalarlyContinuousWithinAt u S t₀ := fun φ ↦ (hu φ).mono hST

theorem IsScalarlyContinuousOn.mono {u : α → X} {S T : Set α}
    (hu : IsScalarlyContinuousOn u T) (hST : S ⊆ T) : IsScalarlyContinuousOn u S :=
  fun t₀ ht₀ ↦ (hu t₀ (hST ht₀)).mono hST

/-- Pointwise addition preserves scalar continuity. -/
theorem IsScalarlyContinuousWithinAt.add {u v : α → X} {S : Set α} {t₀ : α}
    (hu : IsScalarlyContinuousWithinAt u S t₀) (hv : IsScalarlyContinuousWithinAt v S t₀) :
    IsScalarlyContinuousWithinAt (fun t ↦ u t + v t) S t₀ :=
  fun φ ↦ ((hu φ).add (hv φ)).congr (fun t _ ↦ map_add φ (u t) (v t)) (map_add φ (u t₀) (v t₀))

theorem IsScalarlyContinuousOn.add {u v : α → X} {S : Set α}
    (hu : IsScalarlyContinuousOn u S) (hv : IsScalarlyContinuousOn v S) :
    IsScalarlyContinuousOn (fun t ↦ u t + v t) S := fun t₀ ht₀ ↦ (hu t₀ ht₀).add (hv t₀ ht₀)

/-- Multiplication by a continuous scalar function preserves scalar continuity. -/
theorem IsScalarlyContinuousWithinAt.smul {f : α → ℝ} {u : α → X} {S : Set α} {t₀ : α}
    (hf : ContinuousWithinAt f S t₀) (hu : IsScalarlyContinuousWithinAt u S t₀) :
    IsScalarlyContinuousWithinAt (fun t ↦ f t • u t) S t₀ :=
  fun φ ↦ (hf.mul (hu φ)).congr (fun t _ ↦ map_smul φ (f t) (u t)) (map_smul φ (f t₀) (u t₀))

theorem IsScalarlyContinuousOn.smul {f : α → ℝ} {u : α → X} {S : Set α}
    (hf : ContinuousOn f S) (hu : IsScalarlyContinuousOn u S) :
    IsScalarlyContinuousOn (fun t ↦ f t • u t) S := fun t₀ ht₀ ↦ (hu t₀ ht₀).smul (hf t₀ ht₀)

theorem IsScalarlyContinuousWithinAt.const_smul {u : α → X} {S : Set α} {t₀ : α}
    (hu : IsScalarlyContinuousWithinAt u S t₀) (c : ℝ) :
    IsScalarlyContinuousWithinAt (fun t ↦ c • u t) S t₀ := hu.smul continuousWithinAt_const

theorem IsScalarlyContinuousOn.const_smul {u : α → X} {S : Set α}
    (hu : IsScalarlyContinuousOn u S) (c : ℝ) :
    IsScalarlyContinuousOn (fun t ↦ c • u t) S := hu.smul continuousOn_const

/-- Postcomposition with `L : X →L[ℝ] Y` preserves scalar continuity. -/
theorem IsScalarlyContinuousWithinAt.comp_continuousLinearMap {u : α → X} {S : Set α} {t₀ : α}
    (hu : IsScalarlyContinuousWithinAt u S t₀) (L : X →L[ℝ] Y) :
    IsScalarlyContinuousWithinAt (fun t ↦ L (u t)) S t₀ := fun ψ ↦ hu (ψ.comp L)

theorem IsScalarlyContinuousOn.comp_continuousLinearMap {u : α → X} {S : Set α}
    (hu : IsScalarlyContinuousOn u S) (L : X →L[ℝ] Y) :
    IsScalarlyContinuousOn (fun t ↦ L (u t)) S :=
  fun t₀ ht₀ ↦ (hu t₀ ht₀).comp_continuousLinearMap L
end Monoid

section Group
variable {α X : Type*} [TopologicalSpace α] [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- Pointwise negation and subtraction preserve scalar continuity. -/
theorem IsScalarlyContinuousWithinAt.neg {u : α → X} {S : Set α} {t₀ : α}
    (hu : IsScalarlyContinuousWithinAt u S t₀) : IsScalarlyContinuousWithinAt (fun t ↦ -u t) S t₀ :=
  fun φ ↦ (hu φ).neg.congr (fun t _ ↦ map_neg φ (u t)) (map_neg φ (u t₀))

theorem IsScalarlyContinuousOn.neg {u : α → X} {S : Set α} (hu : IsScalarlyContinuousOn u S) :
    IsScalarlyContinuousOn (fun t ↦ -u t) S := fun t₀ ht₀ ↦ (hu t₀ ht₀).neg

theorem IsScalarlyContinuousWithinAt.sub {u v : α → X} {S : Set α} {t₀ : α}
    (hu : IsScalarlyContinuousWithinAt u S t₀) (hv : IsScalarlyContinuousWithinAt v S t₀) :
    IsScalarlyContinuousWithinAt (fun t ↦ u t - v t) S t₀ :=
  fun φ ↦ ((hu φ).sub (hv φ)).congr (fun t _ ↦ map_sub φ (u t) (v t)) (map_sub φ (u t₀) (v t₀))

theorem IsScalarlyContinuousOn.sub {u v : α → X} {S : Set α}
    (hu : IsScalarlyContinuousOn u S) (hv : IsScalarlyContinuousOn v S) :
    IsScalarlyContinuousOn (fun t ↦ u t - v t) S := fun t₀ ht₀ ↦ (hu t₀ ht₀).sub (hv t₀ ht₀)
end Group

/-! ### Sequential weak lower semicontinuity and uniform norm boundedness -/

section Seminormed
variable {α X : Type*} [TopologicalSpace α] [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_tendsto_norming_dual {u : α → X} {S : Set α} {t₀ : α}
    (hu : IsScalarlyContinuousWithinAt u S t₀) {seq : ℕ → α}
    (hS : ∀ᶠ k in atTop, seq k ∈ S) (ht : Tendsto seq atTop (𝓝 t₀)) :
    ∃ φ : StrongDual ℝ X, (∀ x, φ x ≤ ‖x‖) ∧
      Tendsto (fun k ↦ φ (u (seq k))) atTop (𝓝 ‖u t₀‖) := by
  obtain ⟨φ, hφ_norm, hφ_eval⟩ := exists_dual_vector'' ℝ (u t₀)
  have hφ_eq : φ (u t₀) = ‖u t₀‖ := by simpa using hφ_eval
  refine ⟨φ, fun x ↦ ?_, hφ_eq ▸ (hu φ).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, hS⟩)⟩
  have hop : |φ x| ≤ ‖φ‖ * ‖x‖ := by simpa only [Real.norm_eq_abs] using φ.le_opNorm x
  linarith [le_abs_self (φ x), mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg x)]

/-- Eventual norm bounds along a sequence in `S` converging to `t₀` transfer to `‖u t₀‖ ≤ M` under
scalar continuity within `S` at `t₀`. -/
theorem norm_le_of_isScalarlyContinuousWithinAt_tendsto {u : α → X} {S : Set α} {t₀ : α}
    (hu : IsScalarlyContinuousWithinAt u S t₀) {seq : ℕ → α}
    (hS : ∀ᶠ k in atTop, seq k ∈ S) (ht : Tendsto seq atTop (𝓝 t₀))
    {M : ℝ} (hM : ∀ᶠ k in atTop, ‖u (seq k)‖ ≤ M) : ‖u t₀‖ ≤ M := by
  obtain ⟨φ, hφ_le, hlim⟩ := exists_tendsto_norming_dual hu hS ht
  exact le_of_tendsto hlim (hM.mono fun k hk ↦ (hφ_le (u (seq k))).trans hk)

/-- Sequential weak lower semicontinuity of the norm along a scalarly continuous map. -/
theorem norm_le_liminf_of_isScalarlyContinuousWithinAt_tendsto {u : α → X} {S : Set α} {t₀ : α}
    (hu : IsScalarlyContinuousWithinAt u S t₀) {seq : ℕ → α}
    (hS : ∀ᶠ k in atTop, seq k ∈ S) (ht : Tendsto seq atTop (𝓝 t₀))
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖u (seq k)‖)) :
    ‖u t₀‖ ≤ liminf (fun k ↦ ‖u (seq k)‖) atTop := by
  obtain ⟨φ, hφ_le, hlim⟩ := exists_tendsto_norming_dual hu hS ht
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ k in atTop, ‖u t₀‖ - ε ≤ ‖u (seq k)‖ :=
    (hlim.eventually (Ioi_mem_nhds (sub_lt_self _ hε))).mono fun k hk ↦
      hk.le.trans (hφ_le (u (seq k)))
  linarith [le_liminf_of_le hbdd.isCobounded_ge hev]

/-- Every scalarly continuous map on a compact set `S` into a real seminormed space `X` is
uniformly bounded in norm on `S` (by Banach–Steinhaus on `StrongDual ℝ X`). -/
theorem exists_norm_le_of_isScalarlyContinuousOn_isCompact {u : α → X} {S : Set α}
    (hS : IsCompact S) (hu : IsScalarlyContinuousOn u S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ S, ‖u t‖ ≤ M := by
  have hbdd : IsBounded (u '' S) :=
    (TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded ℝ).mpr fun φ ↦ by
      rw [image_image]
      exact (hS.image_of_continuousOn (isScalarlyContinuousOn_iff_forall_dual.mp hu φ)).isBounded
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  exact ⟨max C 0, le_max_right C 0,
    fun t ht ↦ (hC (u t) (mem_image_of_mem u ht)).trans (le_max_left C 0)⟩
end Seminormed

/-! ### Hahn–Banach transpose density and pointwise scalar-continuity upgrade -/

private lemma eq_zero_of_forall_strongDual_eq_zero {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {z : Z} (h : ∀ ψ : StrongDual ℝ Z, ψ z = 0) : z = 0 := by
  obtain ⟨ψ₀, -, hψ₀⟩ := exists_dual_vector'' ℝ z
  have hψ₀_eq : ψ₀ z = ‖z‖ := by simpa using hψ₀
  exact norm_eq_zero.mp (hψ₀_eq.symm.trans (h ψ₀))

section TransposeUpgrade
variable {α X Y : Type*} [TopologicalSpace α]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Hahn–Banach density of transposed dual functionals** `{ψ.comp ι | ψ : StrongDual ℝ Y}` in
`StrongDual ℝ X` for reflexive `X` and injective `ι : X →L[ℝ] Y`. -/
theorem dense_range_comp_of_injective_of_surjective_inclusionInDoubleDual
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {ι : X →L[ℝ] Y} (hι : Injective ι) :
    Dense (range fun ψ : StrongDual ℝ Y ↦ ψ.comp ι) := by
  let T : StrongDual ℝ Y →ₗ[ℝ] StrongDual ℝ X :=
    { toFun := fun ψ ↦ ψ.comp ι
      map_add' := fun ψ₁ ψ₂ ↦ ContinuousLinearMap.add_comp ψ₁ ψ₂ ι
      map_smul' := fun c ψ ↦ ContinuousLinearMap.smul_comp c ψ ι }
  change Dense (LinearMap.range T : Set (StrongDual ℝ X))
  rw [Submodule.dense_iff_orthogonalBilin_topDualPairing_flip_eq_bot, Submodule.eq_bot_iff]
  intro Φ hΦ; obtain ⟨x, rfl⟩ := hrefl Φ
  have hιx : ι x = 0 := eq_zero_of_forall_strongDual_eq_zero fun ψ ↦ by
    have hmem : ψ.comp ι ∈ LinearMap.range T := ⟨ψ, rfl⟩
    simpa using hΦ (ψ.comp ι) hmem
  simp [hι (hιx.trans ι.map_zero.symm)]

/-- **Pointwise scalar-continuity upgrade.** For reflexive `X` and injective `ι : X →L[ℝ] Y`, if
`‖u t‖ ≤ M` on `S`, `t₀ ∈ S`, and `ι ∘ u` is scalarly continuous within `S` at `t₀`, then `u` is
scalarly continuous within `S` at `t₀`. -/
theorem isScalarlyContinuousWithinAt_of_comp_of_norm_le
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {ι : X →L[ℝ] Y} (hι : Injective ι) {u : α → X} {S : Set α} {t₀ : α} (ht₀ : t₀ ∈ S)
    {M : ℝ} (hM : ∀ t ∈ S, ‖u t‖ ≤ M)
    (hcomp : IsScalarlyContinuousWithinAt (fun t ↦ ι (u t)) S t₀) :
    IsScalarlyContinuousWithinAt u S t₀ := by
  have hdense := dense_range_comp_of_injective_of_surjective_inclusionInDoubleDual hrefl hι
  intro φ; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  set B : ℝ := max M 0 + 1
  have hB : 0 < B := by positivity
  obtain ⟨_, hψ_ball, ψ, rfl⟩ := Metric.dense_iff.mp hdense φ (ε / (4 * B)) (by positivity)
  have hφψ_norm : ‖φ - ψ.comp ι‖ < ε / (4 * B) := by
    simpa only [mem_ball, dist_eq_norm'] using hψ_ball
  have hψ_cont : ∀ᶠ t in 𝓝[S] t₀, |ψ (ι (u t)) - ψ (ι (u t₀))| < ε / 2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hcomp ψ) (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, hψ_cont] with t ht hψt
  have hdiff_norm : ‖u t - u t₀‖ ≤ 2 * B := by
    have h1 : ‖u t‖ ≤ B := ((hM t ht).trans (le_max_left M 0)).trans (by linarith)
    have h2 : ‖u t₀‖ ≤ B := ((hM t₀ ht₀).trans (le_max_left M 0)).trans (by linarith)
    linarith [norm_sub_le (u t) (u t₀)]
  have herr : |(φ - ψ.comp ι) (u t - u t₀)| ≤ ε / 2 := calc
    |(φ - ψ.comp ι) (u t - u t₀)| ≤ ‖φ - ψ.comp ι‖ * ‖u t - u t₀‖ := by
      simpa only [Real.norm_eq_abs] using (φ - ψ.comp ι).le_opNorm (u t - u t₀)
    _ ≤ (ε / (4 * B)) * (2 * B) :=
      mul_le_mul hφψ_norm.le hdiff_norm (norm_nonneg _) (by positivity)
    _ = ε / 2 := by field_simp [hB.ne']; ring
  have hsplit : φ (u t) - φ (u t₀) =
      (φ - ψ.comp ι) (u t - u t₀) + (ψ (ι (u t)) - ψ (ι (u t₀))) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]; ring
  rw [Real.dist_eq, hsplit]
  linarith [abs_add_le ((φ - ψ.comp ι) (u t - u t₀)) (ψ (ι (u t)) - ψ (ι (u t₀)))]

/-- **Global scalar-continuity upgrade on `S`** from `ι ∘ u` and a uniform norm bound on `S`. -/
theorem isScalarlyContinuousOn_of_comp_of_norm_le
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {ι : X →L[ℝ] Y} (hι : Injective ι) {u : α → X} {S : Set α}
    {M : ℝ} (hM : ∀ t ∈ S, ‖u t‖ ≤ M)
    (hcomp : IsScalarlyContinuousOn (fun t ↦ ι (u t)) S) : IsScalarlyContinuousOn u S :=
  fun t₀ ht₀ ↦ isScalarlyContinuousWithinAt_of_comp_of_norm_le hrefl hι ht₀ hM (hcomp t₀ ht₀)
end TransposeUpgrade

section TransposeUpgradeHilbert
variable {α X Y : Type*} [TopologicalSpace α]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Hilbert-space specializations of transpose density and scalar-continuity upgrade. -/
theorem dense_range_comp_of_injective_of_innerProductSpace {ι : X →L[ℝ] Y} (hι : Injective ι) :
    Dense (range fun ψ : StrongDual ℝ Y ↦ ψ.comp ι) :=
  dense_range_comp_of_injective_of_surjective_inclusionInDoubleDual
    surjective_inclusionInDoubleDual_of_innerProductSpace hι

theorem isScalarlyContinuousWithinAt_of_comp_of_norm_le_of_innerProductSpace
    {ι : X →L[ℝ] Y} (hι : Injective ι) {u : α → X} {S : Set α} {t₀ : α} (ht₀ : t₀ ∈ S)
    {M : ℝ} (hM : ∀ t ∈ S, ‖u t‖ ≤ M)
    (hcomp : IsScalarlyContinuousWithinAt (fun t ↦ ι (u t)) S t₀) :
    IsScalarlyContinuousWithinAt u S t₀ :=
  isScalarlyContinuousWithinAt_of_comp_of_norm_le
    surjective_inclusionInDoubleDual_of_innerProductSpace hι ht₀ hM hcomp

theorem isScalarlyContinuousOn_of_comp_of_norm_le_of_innerProductSpace
    {ι : X →L[ℝ] Y} (hι : Injective ι) {u : α → X} {S : Set α}
    {M : ℝ} (hM : ∀ t ∈ S, ‖u t‖ ≤ M)
    (hcomp : IsScalarlyContinuousOn (fun t ↦ ι (u t)) S) : IsScalarlyContinuousOn u S :=
  isScalarlyContinuousOn_of_comp_of_norm_le
    surjective_inclusionInDoubleDual_of_innerProductSpace hι hM hcomp
end TransposeUpgradeHilbert

/-! ### Full almost-everywhere Lions–Magenes Lemma 8.1 on `[a, b]` -/

private lemma exists_mem_Ioo_of_ae_restrict {S : Set ℝ} {P : ℝ → Prop}
    (hae : ∀ᵐ t ∂volume.restrict S, P t) {l r : ℝ} (hlr : l < r) (hsub : Ioo l r ⊆ S) :
    ∃ t ∈ Ioo l r, P t := by
  by_contra! hnone
  have hpos : 0 < volume.restrict S (Ioo l r) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub,
      Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
  exact hpos.ne' (measure_mono_null (fun t ht ↦ hnone t ht) (ae_iff.mp hae))

private lemma exists_seq_tendsto_of_ae_Icc {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), P t) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    ∃ seq : ℕ → ℝ, (∀ k, seq k ∈ Icc a b ∧ P (seq k)) ∧ Tendsto seq atTop (𝓝 t₀) := by
  have hex (k : ℕ) : ∃ s ∈ Icc a b, P s ∧ dist s t₀ < 1 / ((k : ℝ) + 1) := by
    set δ : ℝ := 1 / (2 * ((k : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hlr : max a (t₀ - δ) < min b (t₀ + δ) :=
      max_lt (lt_min hab (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith))
    have hsub : Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) ⊆ Icc a b := fun s hs ↦
      ⟨(le_max_left a (t₀ - δ)).trans hs.1.le, hs.2.le.trans (min_le_left b (t₀ + δ))⟩
    obtain ⟨s, hs, hPs⟩ := exists_mem_Ioo_of_ae_restrict hae hlr hsub
    refine ⟨s, hsub hs, hPs, (Real.dist_eq s t₀).symm ▸ abs_lt.mpr ?_⟩
    have hl' : t₀ - δ < s := (le_max_right a (t₀ - δ)).trans_lt hs.1
    have hr' : s < t₀ + δ := hs.2.trans_le (min_le_right b (t₀ + δ))
    have hδ2 : 2 * δ = 1 / ((k : ℝ) + 1) := by dsimp [δ]; field_simp
    exact ⟨by linarith, by linarith⟩
  choose seq hseq_Icc hseq_P hseq_dist using hex
  refine ⟨seq, fun k ↦ ⟨hseq_Icc k, hseq_P k⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk ↦ (hseq_dist k).trans ?_⟩
  rw [one_div_lt (by positivity) hε]; linarith [show (N : ℝ) ≤ k from Nat.cast_le.mpr hk]

section LionsMagenes
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Two scalarly continuous curves on `[a, b]` (`a < b`) agreeing a.e. are equal on `[a, b]`. -/
theorem eqOn_Icc_of_isScalarlyContinuousOn_ae_eq {a b : ℝ} (hab : a < b)
    {u₁ u₂ : ℝ → X} (hu₁ : IsScalarlyContinuousOn u₁ (Icc a b))
    (hu₂ : IsScalarlyContinuousOn u₂ (Icc a b))
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), u₁ t = u₂ t) : EqOn u₁ u₂ (Icc a b) := by
  intro t₀ ht₀
  obtain ⟨seq, hseq, hlim⟩ := exists_seq_tendsto_of_ae_Icc hab hae ht₀
  have htS : Tendsto seq atTop (𝓝[Icc a b] t₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun k ↦ (hseq k).1⟩
  refine sub_eq_zero.mp (eq_zero_of_forall_strongDual_eq_zero fun φ ↦ ?_)
  have hl₁ : Tendsto (fun k ↦ φ (u₁ (seq k))) atTop (𝓝 (φ (u₁ t₀))) :=
    (hu₁ t₀ ht₀ φ).tendsto.comp htS
  have hl₂ : Tendsto (fun k ↦ φ (u₁ (seq k))) atTop (𝓝 (φ (u₂ t₀))) :=
    ((hu₂ t₀ ht₀ φ).tendsto.comp htS).congr fun k ↦ congrArg φ (hseq k).2.symm
  rw [map_sub, sub_eq_zero]; exact tendsto_nhds_unique hl₁ hl₂

private lemma exists_norm_le_apply_eq_of_ae_Icc
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {ι : X →L[ℝ] Y} {a b : ℝ} (hab : a < b)
    {M : ℝ} {u_raw : ℝ → X} (hu_norm : ∀ᵐ t ∂volume.restrict (Icc a b), ‖u_raw t‖ ≤ M)
    {y : ℝ → Y} (hy : IsScalarlyContinuousOn y (Icc a b))
    (hu_eq : ∀ᵐ t ∂volume.restrict (Icc a b), ι (u_raw t) = y t) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    ∃ x₀ : X, ‖x₀‖ ≤ M ∧ ι x₀ = y t₀ := by
  have hseq_ball : IsSeqCompact (toWeakSpace ℝ X '' closedBall (0 : X) M) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 M)
  obtain ⟨seq, hseq, hlim⟩ := exists_seq_tendsto_of_ae_Icc hab (hu_norm.and hu_eq) ht₀
  obtain ⟨-, ⟨x₀, hx₀_ball, rfl⟩, φ, hφ, hweak⟩ :=
    hseq_ball (fun k ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hseq k).2.1))
  refine ⟨x₀, mem_closedBall_zero_iff.mp hx₀_ball,
    sub_eq_zero.mp (eq_zero_of_forall_strongDual_eq_zero fun ψ ↦ ?_)⟩
  have htS : Tendsto (seq ∘ φ) atTop (𝓝[Icc a b] t₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim.comp hφ.tendsto_atTop,
      Eventually.of_forall fun k ↦ (hseq (φ k)).1⟩
  have hl₁ : Tendsto (fun k ↦ (ψ.comp ι) (u_raw (seq (φ k)))) atTop (𝓝 ((ψ.comp ι) x₀)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak (ψ.comp ι)
  have hl₂ : Tendsto (fun k ↦ (ψ.comp ι) (u_raw (seq (φ k)))) atTop (𝓝 (ψ (y t₀))) :=
    ((hy t₀ ht₀ ψ).tendsto.comp htS).congr fun k ↦ congrArg ψ (hseq (φ k)).2.2.symm
  rw [map_sub, sub_eq_zero]; exact tendsto_nhds_unique hl₁ hl₂

/-- **Lions–Magenes Scalar Continuity Lemma (full almost-everywhere form).** For reflexive `X`,
injective `ι : X →L[ℝ] Y`, and `a < b`, any a.e. norm-bounded `u_raw : ℝ → X` whose `ι`-image
agrees a.e. on `[a, b]` with `y ∈ C^0_{\mathrm{sc}}([a, b]; Y)` admits a representative `u` on
`[a, b]`, unique on `[a, b]`, lying in `C^0_{\mathrm{sc}}([a, b]; X)` with `‖u t‖ ≤ M` everywhere
on `[a, b]` and vanishing off `[a, b]`. -/
theorem exists_isScalarlyContinuousOn_Icc_of_ae_norm_le
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {ι : X →L[ℝ] Y} (hι : Injective ι) {a b : ℝ} (hab : a < b)
    {M : ℝ} {u_raw : ℝ → X} (hu_norm : ∀ᵐ t ∂volume.restrict (Icc a b), ‖u_raw t‖ ≤ M)
    {y : ℝ → Y} (hy : IsScalarlyContinuousOn y (Icc a b))
    (hu_eq : ∀ᵐ t ∂volume.restrict (Icc a b), ι (u_raw t) = y t) :
    ∃ u : ℝ → X,
      IsScalarlyContinuousOn u (Icc a b) ∧ (∀ t ∈ Icc a b, ι (u t) = y t) ∧
      (∀ t ∈ Icc a b, ‖u t‖ ≤ M) ∧ (∀ᵐ t ∂volume.restrict (Icc a b), u t = u_raw t) ∧
      (∀ t ∉ Icc a b, u t = 0) ∧
      ∀ v : ℝ → X, (∀ t ∈ Icc a b, ι (v t) = y t) → EqOn v u (Icc a b) := by
  classical
  have hex_pt (t : ℝ) (ht : t ∈ Icc a b) :=
    exists_norm_le_apply_eq_of_ae_Icc hrefl hab hu_norm hy hu_eq ht
  let u : ℝ → X := fun t ↦ if ht : t ∈ Icc a b then (hex_pt t ht).choose else 0
  have hu_ι (t : ℝ) (ht : t ∈ Icc a b) : ι (u t) = y t := by
    simp only [u, ht, ↓reduceDIte]; exact (hex_pt t ht).choose_spec.2
  have hu_le (t : ℝ) (ht : t ∈ Icc a b) : ‖u t‖ ≤ M := by
    simp only [u, ht, ↓reduceDIte]; exact (hex_pt t ht).choose_spec.1
  have hu_out (t : ℝ) (ht : t ∉ Icc a b) : u t = 0 := by simp only [u, ht, ↓reduceDIte]
  have hu_ae : ∀ᵐ t ∂volume.restrict (Icc a b), u t = u_raw t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_eq] with t ht hteq
    exact hι ((hu_ι t ht).trans hteq.symm)
  exact ⟨u, isScalarlyContinuousOn_of_comp_of_norm_le hrefl hι hu_le (hy.congr hu_ι),
    hu_ι, hu_le, hu_ae, hu_out, fun v hv t ht ↦ hι ((hv t ht).trans (hu_ι t ht).symm)⟩

/-- **Two-sided Lions–Magenes characterization**
(`L^∞(a, b; X) ∩ C^0_{\mathrm{sc}}([a, b]; Y) = C^0_{\mathrm{sc}}([a, b]; X)`). -/
theorem lions_magenes_scalar_continuity_iff
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {ι : X →L[ℝ] Y} (hι : Injective ι) {a b : ℝ} (hab : a < b) {y : ℝ → Y} :
    (∃ u : ℝ → X, IsScalarlyContinuousOn u (Icc a b) ∧ ∀ t ∈ Icc a b, ι (u t) = y t) ↔
      IsScalarlyContinuousOn y (Icc a b) ∧
        ∃ (M : ℝ) (u_raw : ℝ → X),
          ∀ᵐ t ∂volume.restrict (Icc a b), ‖u_raw t‖ ≤ M ∧ ι (u_raw t) = y t := by
  constructor
  · rintro ⟨u, hu_sc, hu_eq⟩
    obtain ⟨M, -, hM⟩ := exists_norm_le_of_isScalarlyContinuousOn_isCompact isCompact_Icc hu_sc
    refine ⟨(hu_sc.comp_continuousLinearMap ι).congr (fun t ht ↦ (hu_eq t ht).symm), M, u, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using ⟨hM t ht, hu_eq t ht⟩
  · rintro ⟨hy, M, u_raw, hae⟩
    obtain ⟨u, hu_sc, hu_ι, -⟩ := exists_isScalarlyContinuousOn_Icc_of_ae_norm_le hrefl hι hab
      (hae.mono fun _ h ↦ h.1) hy (hae.mono fun _ h ↦ h.2)
    exact ⟨u, hu_sc, hu_ι⟩
end LionsMagenes

section LionsMagenesHilbert
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Hilbert-space specialization of the full a.e. Lions–Magenes theorem on `[a, b]` (`a < b`). -/
theorem exists_isScalarlyContinuousOn_Icc_of_ae_norm_le_of_innerProductSpace
    {ι : X →L[ℝ] Y} (hι : Injective ι) {a b : ℝ} (hab : a < b)
    {M : ℝ} {u_raw : ℝ → X} (hu_norm : ∀ᵐ t ∂volume.restrict (Icc a b), ‖u_raw t‖ ≤ M)
    {y : ℝ → Y} (hy : IsScalarlyContinuousOn y (Icc a b))
    (hu_eq : ∀ᵐ t ∂volume.restrict (Icc a b), ι (u_raw t) = y t) :
    ∃ u : ℝ → X,
      IsScalarlyContinuousOn u (Icc a b) ∧ (∀ t ∈ Icc a b, ι (u t) = y t) ∧
      (∀ t ∈ Icc a b, ‖u t‖ ≤ M) ∧ (∀ᵐ t ∂volume.restrict (Icc a b), u t = u_raw t) ∧
      (∀ t ∉ Icc a b, u t = 0) ∧
      ∀ v : ℝ → X, (∀ t ∈ Icc a b, ι (v t) = y t) → EqOn v u (Icc a b) :=
  exists_isScalarlyContinuousOn_Icc_of_ae_norm_le
    surjective_inclusionInDoubleDual_of_innerProductSpace hι hab hu_norm hy hu_eq

/-- Hilbert-space specialization of the two-sided Lions–Magenes characterization on `[a, b]`. -/
theorem lions_magenes_scalar_continuity_iff_of_innerProductSpace
    {ι : X →L[ℝ] Y} (hι : Injective ι) {a b : ℝ} (hab : a < b) {y : ℝ → Y} :
    (∃ u : ℝ → X, IsScalarlyContinuousOn u (Icc a b) ∧ ∀ t ∈ Icc a b, ι (u t) = y t) ↔
      IsScalarlyContinuousOn y (Icc a b) ∧
        ∃ (M : ℝ) (u_raw : ℝ → X),
          ∀ᵐ t ∂volume.restrict (Icc a b), ‖u_raw t‖ ≤ M ∧ ι (u_raw t) = y t :=
  lions_magenes_scalar_continuity_iff surjective_inclusionInDoubleDual_of_innerProductSpace hι hab
end LionsMagenesHilbert

/-! ### Sharpness examples and counterexamples -/

section Counterexamples

/-- The `n`-th dyadic tent bump `t ↦ max 0 (1 - |2^(n+2) * t - 3|)` supported in
`(2^{-(n+1)}, 2^{-n})` with peak `1` at `3 / 2^(n+2)`. -/
def dyadicTent (n : ℕ) (t : ℝ) : ℝ := max 0 (1 - |(2 : ℝ) ^ (n + 2) * t - 3|)

theorem dyadicTent_def (n : ℕ) (t : ℝ) :
    dyadicTent n t = max 0 (1 - |(2 : ℝ) ^ (n + 2) * t - 3|) := by rfl

private lemma dyadicTent_nonneg (n : ℕ) (t : ℝ) : 0 ≤ dyadicTent n t := le_max_left 0 _

private lemma dyadicTent_le_one (n : ℕ) (t : ℝ) : dyadicTent n t ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (abs_nonneg _))

private lemma continuous_dyadicTent (n : ℕ) : Continuous (dyadicTent n) := by
  unfold dyadicTent; fun_prop

private lemma dyadicTent_bounds_of_ne_zero {n : ℕ} {t : ℝ} (h : dyadicTent n t ≠ 0) :
    2 < (2 : ℝ) ^ (n + 2) * t ∧ (2 : ℝ) ^ (n + 2) * t < 4 := by
  have hpos : 0 < dyadicTent n t := lt_of_le_of_ne (dyadicTent_nonneg n t) h.symm
  have hlt : 0 < 1 - |(2 : ℝ) ^ (n + 2) * t - 3| := by
    by_contra hle; exact hpos.not_ge (by simp [dyadicTent, not_lt.mp hle])
  obtain ⟨h1, h2⟩ := abs_lt.mp (by linarith : |(2 : ℝ) ^ (n + 2) * t - 3| < 1)
  exact ⟨by linarith, by linarith⟩

private lemma pos_of_two_pow_mul_gt_two {n : ℕ} {t : ℝ} (h : 2 < (2 : ℝ) ^ (n + 2) * t) :
    0 < t := by
  by_contra ht; linarith [mul_nonpos_of_nonneg_of_nonpos
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 2)) (not_lt.mp ht)]

private lemma dyadicTent_disjoint {m n : ℕ} {t : ℝ} (hmn : m ≠ n)
    (hm : dyadicTent m t ≠ 0) (hn : dyadicTent n t ≠ 0) : False := by
  wlog hlt : m < n generalizing m n
  · exact this hmn.symm hn hm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
  obtain ⟨hm_lo, -⟩ := dyadicTent_bounds_of_ne_zero hm
  obtain ⟨-, hn_hi⟩ := dyadicTent_bounds_of_ne_zero hn
  have hpow : (2 : ℝ) ^ (m + 3) ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : 4 < (2 : ℝ) ^ (m + 3) * t := calc
    (4 : ℝ) = 2 * 2 := by norm_num
    _ < 2 * ((2 : ℝ) ^ (m + 2) * t) := by linarith
    _ = (2 : ℝ) ^ (m + 3) * t := by ring
  linarith [mul_le_mul_of_nonneg_right hpow (pos_of_two_pow_mul_gt_two hm_lo).le]

private lemma dyadicTent_eq_zero_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) : dyadicTent n t = 0 := by
  by_contra hne; exact (pos_of_two_pow_mul_gt_two (dyadicTent_bounds_of_ne_zero hne).1).not_ge ht

private lemma dyadicTent_peak (n : ℕ) : dyadicTent n (3 / (2 : ℝ) ^ (n + 2)) = 1 := by
  rw [dyadicTent, mul_div_cancel₀ 3 (by positivity : (2 : ℝ) ^ (n + 2) ≠ 0)]; norm_num

private lemma dyadicTent_peak_mem_Icc (n : ℕ) : 3 / (2 : ℝ) ^ (n + 2) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2) ▸ pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

private lemma dyadicTent_mul_eq_single_of_ne_zero (c : ℕ → ℝ) {t : ℝ} {n₀ : ℕ}
    (hn₀ : dyadicTent n₀ t ≠ 0) : (fun n : ℕ ↦ c n * dyadicTent n t) =
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n₀ (c n₀ * dyadicTent n₀ t) : ℕ → ℝ) := by
  ext k; rw [lp.single_apply]
  by_cases hk : k = n₀
  · subst hk; simp
  · simp [hk, show dyadicTent k t = 0 by by_contra hkne; exact dyadicTent_disjoint hk hkne hn₀]

private lemma memℓp_dyadicTent (c : ℕ → ℝ) (t : ℝ) :
    Memℓp (fun n : ℕ ↦ c n * dyadicTent n t) 2 := by
  classical
  by_cases hex : ∃ n₀ : ℕ, dyadicTent n₀ t ≠ 0
  · obtain ⟨n₀, hn₀⟩ := hex; exact (dyadicTent_mul_eq_single_of_ne_zero c hn₀) ▸ lp.memℓp _
  · push Not at hex
    exact (show (fun n : ℕ ↦ c n * dyadicTent n t) = 0 by ext k; simp [hex k]) ▸ zero_memℓp

/-- Weighted dyadic tent curve `t ↦ (n ↦ c n * dyadicTent n t)` in `ℓ²(ℕ, ℝ)`. -/
def dyadicTentCurve (c : ℕ → ℝ) (t : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ c n * dyadicTent n t, memℓp_dyadicTent c t⟩

@[simp, grind =] theorem dyadicTentCurve_apply (c : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    dyadicTentCurve c t n = c n * dyadicTent n t := by rfl

private lemma dyadicTentCurve_eq_single_of_ne_zero (c : ℕ → ℝ) {t : ℝ} {n₀ : ℕ}
    (hn₀ : dyadicTent n₀ t ≠ 0) : dyadicTentCurve c t = lp.single 2 n₀ (c n₀ * dyadicTent n₀ t) :=
  lp.ext_iff.mpr (dyadicTent_mul_eq_single_of_ne_zero c hn₀)

private lemma dyadicTentCurve_of_nonpos (c : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    dyadicTentCurve c t = 0 := by ext n; simp [dyadicTent_eq_zero_of_nonpos n ht]

private lemma dyadicTentCurve_peak (c : ℕ → ℝ) (n : ℕ) :
    dyadicTentCurve c (3 / (2 : ℝ) ^ (n + 2)) = lp.single 2 n (c n) := by
  have hp := dyadicTent_peak n
  rw [dyadicTentCurve_eq_single_of_ne_zero c (hp ▸ one_ne_zero), hp, mul_one]

@[simp, grind =] theorem harmonicDiagOp_dyadicTentCurve (c : ℕ → ℝ) (t : ℝ) :
    IsCoercive.harmonicDiagOp (dyadicTentCurve c t) =
      dyadicTentCurve (fun n ↦ c n / ((n : ℝ) + 1)) t := by
  ext n; rw [IsCoercive.harmonicDiagOp_apply, dyadicTentCurve_apply, dyadicTentCurve_apply,
    mul_div_right_comm]

private lemma continuous_range_sum_lp (N : ℕ)
    (g : ℕ → ℝ → lp (fun _ : ℕ ↦ ℝ) 2) (hg : ∀ n, Continuous (g n)) :
    Continuous (fun t ↦ ∑ n ∈ Finset.range N, g n t) := by
  induction N with
  | zero => simpa using continuous_const
  | succ m ih =>
    rw [show (fun t ↦ ∑ n ∈ Finset.range (m + 1), g n t) =
      fun t ↦ (∑ n ∈ Finset.range m, g n t) + g m t from
      funext fun t ↦ Finset.sum_range_succ (fun n ↦ g n t) m]
    exact ih.add (hg m)

private lemma continuousAt_dyadicTentCurve_zero {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    ContinuousAt (dyadicTentCurve d) 0 := by
  rw [ContinuousAt, dyadicTentCurve_of_nonpos d le_rfl, Metric.tendsto_nhds]
  intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd ε hε
  have hδ : 0 < (1 / 2 : ℝ) ^ (N + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [dist_zero_right]
  by_cases hex : ∃ n : ℕ, dyadicTent n t ≠ 0
  · obtain ⟨n, hn⟩ := hex
    obtain ⟨hlo, -⟩ := dyadicTent_bounds_of_ne_zero hn
    have ht_lt : t < (1 / 2 : ℝ) ^ (N + 1) := (le_abs_self t).trans_lt
      (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)
    have hmul_lt : (2 : ℝ) ^ (N + 2) * t < 2 := calc
      (2 : ℝ) ^ (N + 2) * t < (2 : ℝ) ^ (N + 2) * (1 / 2 : ℝ) ^ (N + 1) :=
        mul_lt_mul_of_pos_left ht_lt (by positivity)
      _ = 2 * ((2 : ℝ) * (1 / 2 : ℝ)) ^ (N + 1) := by rw [pow_succ', mul_pow]; ring
      _ = 2 := by norm_num
    have hN_le_n : N ≤ n := by
      by_contra hlt_n
      have hpow : (2 : ℝ) ^ (n + 2) ≤ (2 : ℝ) ^ (N + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [mul_le_mul_of_nonneg_right hpow (pos_of_two_pow_mul_gt_two hlo).le]
    have hdn : |d n| < ε := by simpa only [Real.dist_eq, sub_zero] using hN n hN_le_n
    rw [dyadicTentCurve_eq_single_of_ne_zero d hn, lp.norm_single two_pos, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (dyadicTent_nonneg n t)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (dyadicTent_le_one n t)).trans_lt hdn
  · push Not at hex
    rw [show dyadicTentCurve d t = 0 by ext k; simp [hex k], norm_zero]; exact hε

private lemma continuousAt_dyadicTentCurve_pos (d : ℕ → ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (dyadicTentCurve d) t₀ := by
  have hpow0 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := (hpow0.eventually (Iio_mem_nhds ht₀)).exists
  let S_fin : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun t ↦ ∑ n ∈ Finset.range N, (d n * dyadicTent n t) • lp.single 2 n (1 : ℝ)
  have hcont_fin : Continuous S_fin := continuous_range_sum_lp N _ fun n ↦
    (continuous_const.mul (continuous_dyadicTent n)).smul continuous_const
  refine hcont_fin.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds hN] with t (ht : (1 / 2 : ℝ) ^ N < t)
  symm
  by_cases hex : ∃ n₀ : ℕ, dyadicTent n₀ t ≠ 0
  · obtain ⟨n₀, hn₀⟩ := hex
    have hn₀_lt : n₀ < N := by
      by_contra hge
      obtain ⟨-, hhi⟩ := dyadicTent_bounds_of_ne_zero hn₀
      have h4 : 4 < (2 : ℝ) ^ (N + 2) * t := calc
        (4 : ℝ) = 4 * ((2 : ℝ) * (1 / 2 : ℝ)) ^ N := by norm_num
        _ = (2 : ℝ) ^ (N + 2) * (1 / 2 : ℝ) ^ N := by rw [mul_pow]; ring
        _ < (2 : ℝ) ^ (N + 2) * t := mul_lt_mul_of_pos_left ht (by positivity)
      have ht_pos : 0 < t := (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ N).trans ht
      have hpow : (2 : ℝ) ^ (N + 2) ≤ (2 : ℝ) ^ (n₀ + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [mul_le_mul_of_nonneg_right hpow ht_pos.le]
    rw [dyadicTentCurve_eq_single_of_ne_zero d hn₀]; dsimp only [S_fin]
    rw [Finset.sum_eq_single n₀]
    · rw [← lp.single_smul, smul_eq_mul, mul_one]
    · intro m _ hmn₀
      have hz : dyadicTent m t = 0 := by by_contra hm; exact dyadicTent_disjoint hmn₀ hm hn₀
      simp [hz]
    · intro habs; exact False.elim (habs (Finset.mem_range.mpr hn₀_lt))
  · push Not at hex
    rw [show dyadicTentCurve d t = 0 by ext k; simp [hex k]]
    exact (Finset.sum_eq_zero fun n _ ↦ by simp [hex n]).symm

/-- Whenever `d : ℕ → ℝ` tends to `0`, `dyadicTentCurve d` is norm-continuous on `ℝ`. -/
theorem continuous_dyadicTentCurve_of_tendsto_zero {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Continuous (dyadicTentCurve d) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rcases lt_trichotomy t₀ 0 with ht₀_neg | rfl | ht₀_pos
  · refine (continuousAt_const (y := (0 : lp (fun _ : ℕ ↦ ℝ) 2))).congr ?_
    filter_upwards [Iio_mem_nhds ht₀_neg] with t ht using (dyadicTentCurve_of_nonpos d ht.le).symm
  · exact continuousAt_dyadicTentCurve_zero hd
  · exact continuousAt_dyadicTentCurve_pos d ht₀_pos

/-- Unit-weight dyadic tent curve `dyadicTentCurve (fun _ ↦ 1)` in `ℓ²(ℕ, ℝ)`. -/
def harmonicTentCurve : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := dyadicTentCurve fun _ ↦ 1

theorem harmonicTentCurve_def : harmonicTentCurve = dyadicTentCurve fun _ ↦ 1 := by rfl

@[simp, grind =] theorem harmonicTentCurve_apply (t : ℝ) (n : ℕ) :
    harmonicTentCurve t n = dyadicTent n t := by simp [harmonicTentCurve]

/-- Strict inclusion `C^0([0, 1]; H) ⊊ C^0_{\mathrm{sc}}([0, 1]; H)` in `H = ℓ²(ℕ, ℝ)`:
`harmonicTentCurve` is scalarly continuous on `[0, 1]` with norm at most `1`, yet fails to be
norm-continuous at `0`. -/
theorem exists_isScalarlyContinuousOn_not_continuousWithinAt_lp :
    (∀ t ∈ Icc (0 : ℝ) 1, ‖harmonicTentCurve t‖ ≤ 1) ∧
      ContinuousOn (fun t ↦ IsCoercive.harmonicDiagOp (harmonicTentCurve t)) (Icc 0 1) ∧
      IsScalarlyContinuousOn harmonicTentCurve (Icc 0 1) ∧
      ¬ ContinuousWithinAt harmonicTentCurve (Icc 0 1) 0 ∧
      ¬ ContinuousOn harmonicTentCurve (Icc 0 1) := by
  have hnorm (t : ℝ) : ‖harmonicTentCurve t‖ ≤ 1 := by
    rw [harmonicTentCurve_def]
    by_cases hex : ∃ n : ℕ, dyadicTent n t ≠ 0
    · obtain ⟨n, hn⟩ := hex
      rw [dyadicTentCurve_eq_single_of_ne_zero _ hn, one_mul, lp.norm_single two_pos,
        Real.norm_of_nonneg (dyadicTent_nonneg n t)]; exact dyadicTent_le_one n t
    · push Not at hex
      rw [show dyadicTentCurve (fun _ ↦ (1 : ℝ)) t = 0 by ext k; simp [hex k], norm_zero]
      exact zero_le_one
  have hcont_comp :
      ContinuousOn (fun t ↦ IsCoercive.harmonicDiagOp (harmonicTentCurve t)) (Icc 0 1) := by
    have heq : (fun t ↦ IsCoercive.harmonicDiagOp (harmonicTentCurve t)) =
        dyadicTentCurve (fun n ↦ 1 / ((n : ℝ) + 1)) := by ext t n; simp [harmonicTentCurve_def]
    exact heq ▸ (continuous_dyadicTentCurve_of_tendsto_zero
      tendsto_one_div_add_atTop_nhds_zero_nat).continuousOn
  have hsc : IsScalarlyContinuousOn harmonicTentCurve (Icc 0 1) :=
    isScalarlyContinuousOn_of_comp_of_norm_le_of_innerProductSpace
      IsCoercive.injective_harmonicDiagOp (fun t _ ↦ hnorm t) hcont_comp.isScalarlyContinuousOn
  have hnot_at0 : ¬ ContinuousWithinAt harmonicTentCurve (Icc 0 1) 0 := by
    intro hcont
    let s : ℕ → ℝ := fun n ↦ 3 / (2 : ℝ) ^ (n + 2)
    have hs_lim : Tendsto s atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 2))
    have hlim_norm := (hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hs_lim, Eventually.of_forall dyadicTent_peak_mem_Icc⟩)).norm
    have h0 : ‖harmonicTentCurve 0‖ = 0 := by
      rw [harmonicTentCurve_def, dyadicTentCurve_of_nonpos _ le_rfl, norm_zero]
    have h1 (n : ℕ) : ‖harmonicTentCurve (s n)‖ = 1 := by
      rw [harmonicTentCurve_def, dyadicTentCurve_peak _ n, lp.norm_single two_pos, norm_one]
    simp only [Function.comp_def, h0, h1, tendsto_const_nhds_iff] at hlim_norm
    exact one_ne_zero hlim_norm
  exact ⟨fun t _ ↦ hnorm t, hcont_comp, hsc, hnot_at0,
    fun hcont ↦ hnot_at0 (hcont 0 ⟨le_rfl, zero_le_one⟩)⟩

/-- **Sharpness of injectivity of `ι` in Lions–Magenes** on `[0, 1]` for `ι = 0 : ℝ →L[ℝ] ℝ`. -/
theorem not_exists_isScalarlyContinuousOn_Icc_ae_eq_indicator :
    (∀ t : ℝ, ‖(Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t‖ ≤ 1) ∧
      ContinuousOn (fun t ↦ (0 : ℝ →L[ℝ] ℝ)
        ((Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t)) (Icc 0 1) ∧
      ¬ ∃ u : ℝ → ℝ, IsScalarlyContinuousOn u (Icc 0 1) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 1),
          u t = (Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t := by
  set u_raw : ℝ → ℝ := (Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ 1)
  have hu_raw_le (t : ℝ) : ‖u_raw t‖ ≤ 1 := by
    dsimp only [u_raw]; by_cases ht : t ∈ Icc (1 / 2 : ℝ) 1
    · rw [Set.indicator_of_mem ht]; norm_num
    · rw [Set.indicator_of_notMem ht]; norm_num
  refine ⟨hu_raw_le, continuousOn_const, fun ⟨u, hu_sc, hae⟩ ↦ ?_⟩
  have hne_half : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (1 / 2)), t ≠ (1 / 2 : ℝ) := by
    refine ae_restrict_of_ae (ae_iff.mpr ?_)
    rw [show {t : ℝ | ¬ t ≠ (1 / 2 : ℝ)} = {1 / 2} by ext t; simp]
    exact measure_singleton (1 / 2 : ℝ)
  have hae_L : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (1 / 2)), u t = 0 := by
    have hae' := ae_mono (Measure.restrict_mono
      (Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1)) le_rfl) hae
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_half, hae'] with t ht hne htu
    exact htu.trans (indicator_of_notMem (fun (hm : t ∈ Icc (1 / 2 : ℝ) 1) ↦
      hne (le_antisymm ht.2 hm.1)) _)
  have hae_R : ∀ᵐ t ∂volume.restrict (Icc (1 / 2 : ℝ) 1), u t = 1 := by
    have hae' := ae_mono (Measure.restrict_mono
      (Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1 / 2)) le_rfl) hae
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae'] with t ht htu
    exact htu.trans (indicator_of_mem ht _)
  have hu0 : u (1 / 2) = 0 :=
    eqOn_Icc_of_isScalarlyContinuousOn_ae_eq (by norm_num : (0 : ℝ) < 1 / 2)
      (hu_sc.mono (Icc_subset_Icc_right (by norm_num))) (isScalarlyContinuousOn_zero _) hae_L
      ⟨by norm_num, le_rfl⟩
  have hu1 : u (1 / 2) = 1 :=
    eqOn_Icc_of_isScalarlyContinuousOn_ae_eq (by norm_num : (1 / 2 : ℝ) < 1)
      (hu_sc.mono (Icc_subset_Icc_left (by norm_num))) (isScalarlyContinuousOn_const 1 _) hae_R
      ⟨le_rfl, by norm_num⟩
  exact zero_ne_one (hu0.symm.trans hu1)

/-- **Sharpness of the `L^∞` norm bound in Lions–Magenes** on `H = ℓ²(ℕ, ℝ)` via `√(n + 1)`-scaled
dyadic tent bumps and `IsCoercive.harmonicDiagOp`. -/
theorem exists_continuousOn_comp_not_isScalarlyContinuousOn_lp :
    ∃ u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
      Injective IsCoercive.harmonicDiagOp ∧
      ContinuousOn (fun t ↦ IsCoercive.harmonicDiagOp (u t)) (Icc 0 1) ∧
      (¬ ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ M) ∧
      ¬ IsScalarlyContinuousOn u (Icc 0 1) := by
  let u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := dyadicTentCurve fun n ↦ √((n : ℝ) + 1)
  have hcont_comp : ContinuousOn (fun t ↦ IsCoercive.harmonicDiagOp (u t)) (Icc 0 1) := by
    have hd_lim : Tendsto (fun n : ℕ ↦ √((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ √((n : ℝ) + 1) / ((n : ℝ) + 1)) =
          fun n : ℕ ↦ √(1 / ((n : ℝ) + 1)) := by
        ext n; have hpos : 0 < (n : ℝ) + 1 := by positivity
        rw [one_div, Real.sqrt_inv, div_eq_iff hpos.ne', inv_mul_eq_div,
          eq_div_iff (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hpos.le]
      rw [heq, ← Real.sqrt_zero]
      exact (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have heq_op : (fun t ↦ IsCoercive.harmonicDiagOp (u t)) =
        dyadicTentCurve (fun n ↦ √((n : ℝ) + 1) / ((n : ℝ) + 1)) := by ext t n; simp [u]
    exact heq_op ▸ (continuous_dyadicTentCurve_of_tendsto_zero hd_lim).continuousOn
  have hnot_bdd : ¬ ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ M := by
    rintro ⟨M, hM⟩; obtain ⟨n, hn⟩ := exists_nat_gt (max M 0 ^ 2)
    have hnorm_tn : ‖u (3 / (2 : ℝ) ^ (n + 2))‖ = √((n : ℝ) + 1) := by
      dsimp [u]; rw [dyadicTentCurve_peak _ n, lp.norm_single two_pos,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hle := (hnorm_tn ▸ hM _ (dyadicTent_peak_mem_Icc n)).trans (le_max_left M 0)
    have hsq : (n : ℝ) + 1 ≤ max M 0 ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt (by positivity)] at this
    linarith
  refine ⟨u, IsCoercive.injective_harmonicDiagOp, hcont_comp, hnot_bdd, fun hsc ↦ ?_⟩
  obtain ⟨M, -, hM⟩ := exists_norm_le_of_isScalarlyContinuousOn_isCompact isCompact_Icc hsc
  exact hnot_bdd ⟨M, hM⟩
end Counterexamples

end MeasureTheory
