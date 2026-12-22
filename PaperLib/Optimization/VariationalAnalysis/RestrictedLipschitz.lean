/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Secant Restricted Isometry Constants and Restricted Lipschitz Maps

Secant restricted isometry constants on real normed spaces, restricted Lipschitz maps on
pseudometric spaces, metric-projection bounds, and sharpness witnesses (standard Lean axioms).

## References

* Oscar Leong, Yann Traonmilin, *A Recovery Theory for Diffusion Priors: Deterministic Analysis
  of the Implicit Prior Algorithm*, arXiv:2509.20511 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace VariationalAnalysis

section SecantRIC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `B : E →L[ℝ] E` has secant restricted isometry constant `δ` on `S ⊆ E` if `0 ≤ δ` and
`‖(B - id) (x₁ - x₂)‖ ≤ δ * ‖x₁ - x₂‖` for all `x₁, x₂ ∈ S`. -/
def HasSecantRIC (B : E →L[ℝ] E) (S : Set E) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S,
    ‖(B - ContinuousLinearMap.id ℝ E) (x₁ - x₂)‖ ≤ δ * ‖x₁ - x₂‖

/-- Definitional unfolding of `VariationalAnalysis.HasSecantRIC`. -/
theorem hasSecantRIC_def (B : E →L[ℝ] E) (S : Set E) (δ : ℝ) :
    HasSecantRIC B S δ =
      (0 ≤ δ ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S,
        ‖(B - ContinuousLinearMap.id ℝ E) (x₁ - x₂)‖ ≤ δ * ‖x₁ - x₂‖) := by rfl

/-- Characterization of `VariationalAnalysis.HasSecantRIC`. -/
@[simp, grind =]
theorem hasSecantRIC_iff {B : E →L[ℝ] E} {S : Set E} {δ : ℝ} :
    HasSecantRIC B S δ ↔
      0 ≤ δ ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S,
        ‖(B - ContinuousLinearMap.id ℝ E) (x₁ - x₂)‖ ≤ δ * ‖x₁ - x₂‖ := Iff.rfl

/-- Any secant restricted isometry constant is nonnegative. -/
theorem HasSecantRIC.nonneg {B : E →L[ℝ] E} {S : Set E} {δ : ℝ}
    (h : HasSecantRIC B S δ) : 0 ≤ δ := h.1

/-- Secant distortion bound for `HasSecantRIC`. -/
theorem HasSecantRIC.bound {B : E →L[ℝ] E} {S : Set E} {δ : ℝ}
    (h : HasSecantRIC B S δ) {x₁ x₂ : E} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    ‖(B - ContinuousLinearMap.id ℝ E) (x₁ - x₂)‖ ≤ δ * ‖x₁ - x₂‖ := h.2 x₁ hx₁ x₂ hx₂

/-- Expanded form of the secant distortion bound for `HasSecantRIC`. -/
theorem HasSecantRIC.sub_id_norm_le {B : E →L[ℝ] E} {S : Set E} {δ : ℝ}
    (h : HasSecantRIC B S δ) {x₁ x₂ : E} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    ‖B (x₁ - x₂) - (x₁ - x₂)‖ ≤ δ * ‖x₁ - x₂‖ := by
  simpa [ContinuousLinearMap.id_apply] using h.bound hx₁ hx₂

/-- Monotonicity of `HasSecantRIC` in the constant `δ`. -/
theorem HasSecantRIC.mono {B : E →L[ℝ] E} {S : Set E} {δ δ' : ℝ}
    (h : HasSecantRIC B S δ) (hδ : δ ≤ δ') : HasSecantRIC B S δ' :=
  ⟨h.nonneg.trans hδ, fun _ hx₁ _ hx₂ ↦
    (h.bound hx₁ hx₂).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))⟩

/-- Antitonicity of `HasSecantRIC` in the constraint set `S`. -/
theorem HasSecantRIC.antitone_set {B : E →L[ℝ] E} {S S' : Set E} {δ : ℝ}
    (h : HasSecantRIC B S δ) (hS : S' ⊆ S) : HasSecantRIC B S' δ :=
  ⟨h.nonneg, fun _ hx₁ _ hx₂ ↦ h.bound (hS hx₁) (hS hx₂)⟩

/-- Every continuous linear operator `B` satisfies `HasSecantRIC B S ‖B - id‖`. -/
theorem hasSecantRIC_opNorm_sub_id (B : E →L[ℝ] E) (S : Set E) :
    HasSecantRIC B S ‖B - ContinuousLinearMap.id ℝ E‖ :=
  ⟨norm_nonneg _, fun x₁ _ x₂ _ ↦ (B - ContinuousLinearMap.id ℝ E).le_opNorm (x₁ - x₂)⟩

/-- The identity operator has secant restricted isometry constant `0` on any set. -/
theorem hasSecantRIC_id (S : Set E) : HasSecantRIC (ContinuousLinearMap.id ℝ E) S 0 := by
  refine ⟨le_rfl, fun x₁ _ x₂ _ ↦ ?_⟩; simp

/-- The exact infimal secant restricted isometry constant of `B` on `S`. -/
noncomputable def secantRIC (B : E →L[ℝ] E) (S : Set E) : ℝ := sInf {δ : ℝ | HasSecantRIC B S δ}

/-- Definitional unfolding of `VariationalAnalysis.secantRIC`. -/
theorem secantRIC_def (B : E →L[ℝ] E) (S : Set E) :
    secantRIC B S = sInf {δ : ℝ | HasSecantRIC B S δ} := by rfl

private theorem bddBelow_hasSecantRIC (B : E →L[ℝ] E) (S : Set E) :
    BddBelow {δ : ℝ | HasSecantRIC B S δ} := ⟨0, fun _ hδ ↦ hδ.nonneg⟩

private theorem nonempty_hasSecantRIC (B : E →L[ℝ] E) (S : Set E) :
    {δ : ℝ | HasSecantRIC B S δ}.Nonempty :=
  ⟨‖B - ContinuousLinearMap.id ℝ E‖, hasSecantRIC_opNorm_sub_id B S⟩

/-- The infimal secant restricted isometry constant is nonnegative. -/
theorem secantRIC_nonneg (B : E →L[ℝ] E) (S : Set E) : 0 ≤ secantRIC B S :=
  Real.sInf_nonneg fun _ hδ ↦ hδ.nonneg

/-- Any valid secant restricted isometry constant upper-bounds `secantRIC`. -/
theorem secantRIC_le {B : E →L[ℝ] E} {S : Set E} {δ : ℝ} (h : HasSecantRIC B S δ) :
    secantRIC B S ≤ δ := csInf_le (bddBelow_hasSecantRIC B S) h

/-- The secant restricted isometry constant is at most `‖B - id‖`. -/
theorem secantRIC_le_opNorm_sub_id (B : E →L[ℝ] E) (S : Set E) :
    secantRIC B S ≤ ‖B - ContinuousLinearMap.id ℝ E‖ :=
  secantRIC_le (hasSecantRIC_opNorm_sub_id B S)

/-- Unconditional attainment: `secantRIC B S` is itself a valid secant restricted isometry
constant for `B` on `S`. -/
theorem hasSecantRIC_secantRIC (B : E →L[ℝ] E) (S : Set E) :
    HasSecantRIC B S (secantRIC B S) := by
  refine ⟨secantRIC_nonneg B S, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  by_cases h0 : ‖x₁ - x₂‖ = 0
  · simp [norm_eq_zero.mp h0]
  · have hpos : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact (div_le_iff₀ hpos).mp <| le_csInf (nonempty_hasSecantRIC B S) fun _ hδ ↦
      (div_le_iff₀ hpos).mpr (hδ.bound hx₁ hx₂)

/-- `secantRIC B S ≤ δ` if and only if `HasSecantRIC B S δ`. -/
theorem secantRIC_le_iff {B : E →L[ℝ] E} {S : Set E} {δ : ℝ} :
    secantRIC B S ≤ δ ↔ HasSecantRIC B S δ :=
  ⟨fun h ↦ (hasSecantRIC_secantRIC B S).mono h, secantRIC_le⟩

/-- The identity operator has exact secant restricted isometry constant `0`. -/
theorem secantRIC_id (S : Set E) : secantRIC (ContinuousLinearMap.id ℝ E) S = 0 :=
  le_antisymm (secantRIC_le (hasSecantRIC_id S)) (secantRIC_nonneg _ _)

end SecantRIC

section RestrictedLipschitz

variable {X : Type*} [PseudoMetricSpace X]

/-- A set-valued map `P : X → Set X` is `β`-restricted Lipschitz on `S ⊆ X` if `0 ≤ β`,
`P z ⊆ S` for every `z`, and `dist y x ≤ β * dist z x` for all `z`, `x ∈ S`, `y ∈ P z`. -/
def IsRestrictedLipschitzOn (S : Set X) (P : X → Set X) (β : ℝ) : Prop :=
  0 ≤ β ∧ (∀ z : X, P z ⊆ S) ∧ ∀ z : X, ∀ x ∈ S, ∀ y ∈ P z, dist y x ≤ β * dist z x

/-- Definitional unfolding of `VariationalAnalysis.IsRestrictedLipschitzOn`. -/
theorem isRestrictedLipschitzOn_def (S : Set X) (P : X → Set X) (β : ℝ) :
    IsRestrictedLipschitzOn S P β =
      (0 ≤ β ∧ (∀ z : X, P z ⊆ S) ∧
        ∀ z : X, ∀ x ∈ S, ∀ y ∈ P z, dist y x ≤ β * dist z x) := by rfl

/-- Characterization of `VariationalAnalysis.IsRestrictedLipschitzOn`. -/
@[simp, grind =]
theorem isRestrictedLipschitzOn_iff {S : Set X} {P : X → Set X} {β : ℝ} :
    IsRestrictedLipschitzOn S P β ↔
      0 ≤ β ∧ (∀ z : X, P z ⊆ S) ∧
        ∀ z : X, ∀ x ∈ S, ∀ y ∈ P z, dist y x ≤ β * dist z x := Iff.rfl

/-- Any restricted Lipschitz constant for a set-valued map is nonnegative. -/
theorem IsRestrictedLipschitzOn.nonneg {S : Set X} {P : X → Set X} {β : ℝ}
    (h : IsRestrictedLipschitzOn S P β) : 0 ≤ β := h.1

/-- Range inclusion for a set-valued restricted Lipschitz map. -/
theorem IsRestrictedLipschitzOn.subset {S : Set X} {P : X → Set X} {β : ℝ}
    (h : IsRestrictedLipschitzOn S P β) (z : X) : P z ⊆ S := h.2.1 z

/-- Distance bound for a set-valued restricted Lipschitz map. -/
theorem IsRestrictedLipschitzOn.dist_le {S : Set X} {P : X → Set X} {β : ℝ}
    (h : IsRestrictedLipschitzOn S P β) (z : X) {x : X} (hx : x ∈ S) {y : X} (hy : y ∈ P z) :
    dist y x ≤ β * dist z x := h.2.2 z x hx y hy

/-- Monotonicity of `IsRestrictedLipschitzOn` in the constant `β`. -/
theorem IsRestrictedLipschitzOn.mono {S : Set X} {P : X → Set X} {β β' : ℝ}
    (h : IsRestrictedLipschitzOn S P β) (hβ : β ≤ β') : IsRestrictedLipschitzOn S P β' :=
  ⟨h.nonneg.trans hβ, h.subset, fun z _ hx _ hy ↦
    (h.dist_le z hx hy).trans (mul_le_mul_of_nonneg_right hβ dist_nonneg)⟩

/-- The infimal restricted Lipschitz constant of a set-valued map `P` relative to `S`. -/
noncomputable def restrictedLipschitzConstOn (S : Set X) (P : X → Set X) : ℝ :=
  sInf {β : ℝ | IsRestrictedLipschitzOn S P β}

/-- Definitional unfolding of `VariationalAnalysis.restrictedLipschitzConstOn`. -/
theorem restrictedLipschitzConstOn_def (S : Set X) (P : X → Set X) :
    restrictedLipschitzConstOn S P = sInf {β : ℝ | IsRestrictedLipschitzOn S P β} := by rfl

private theorem bddBelow_isRestrictedLipschitzOn (S : Set X) (P : X → Set X) :
    BddBelow {β : ℝ | IsRestrictedLipschitzOn S P β} := ⟨0, fun _ hβ ↦ hβ.nonneg⟩

/-- The infimal set-valued restricted Lipschitz constant is nonnegative. -/
theorem restrictedLipschitzConstOn_nonneg (S : Set X) (P : X → Set X) :
    0 ≤ restrictedLipschitzConstOn S P := Real.sInf_nonneg fun _ hβ ↦ hβ.nonneg

/-- Any valid set-valued restricted Lipschitz constant upper-bounds
`restrictedLipschitzConstOn`. -/
theorem restrictedLipschitzConstOn_le {S : Set X} {P : X → Set X} {β : ℝ}
    (h : IsRestrictedLipschitzOn S P β) : restrictedLipschitzConstOn S P ≤ β :=
  csInf_le (bddBelow_isRestrictedLipschitzOn S P) h

/-- Whenever `P` admits a restricted Lipschitz constant on `S`, the infimal constant
`restrictedLipschitzConstOn S P` is attained. -/
theorem isRestrictedLipschitzOn_restrictedLipschitzConstOn {S : Set X} {P : X → Set X}
    (hne : ∃ β : ℝ, IsRestrictedLipschitzOn S P β) :
    IsRestrictedLipschitzOn S P (restrictedLipschitzConstOn S P) := by
  obtain ⟨β₀, hβ₀⟩ := hne
  refine ⟨restrictedLipschitzConstOn_nonneg S P, hβ₀.subset, fun z x hx y hy ↦ ?_⟩
  by_cases h0 : dist z x = 0
  · simp [h0, le_antisymm (by simpa [h0] using hβ₀.dist_le z hx hy) dist_nonneg]
  · have hpos : 0 < dist z x := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
    exact (div_le_iff₀ hpos).mp <| le_csInf ⟨β₀, hβ₀⟩ fun _ hβ ↦
      (div_le_iff₀ hpos).mpr (hβ.dist_le z hx hy)

/-- When `P` admits a finite restricted Lipschitz constant, `restrictedLipschitzConstOn S P ≤ β`
if and only if `IsRestrictedLipschitzOn S P β`. -/
theorem restrictedLipschitzConstOn_le_iff {S : Set X} {P : X → Set X}
    (hne : ∃ β : ℝ, IsRestrictedLipschitzOn S P β) {β : ℝ} :
    restrictedLipschitzConstOn S P ≤ β ↔ IsRestrictedLipschitzOn S P β :=
  ⟨fun h ↦ (isRestrictedLipschitzOn_restrictedLipschitzConstOn hne).mono h,
    restrictedLipschitzConstOn_le⟩

/-- A single-valued map `P : X → X` is `β`-restricted Lipschitz on `S ⊆ X` if `0 ≤ β`,
`P z ∈ S` for every `z`, and `dist (P z) x ≤ β * dist z x` for all `z` and `x ∈ S`. -/
def IsRestrictedLipschitz (S : Set X) (P : X → X) (β : ℝ) : Prop :=
  0 ≤ β ∧ (∀ z : X, P z ∈ S) ∧ ∀ z : X, ∀ x ∈ S, dist (P z) x ≤ β * dist z x

/-- Definitional unfolding of `VariationalAnalysis.IsRestrictedLipschitz`. -/
theorem isRestrictedLipschitz_def (S : Set X) (P : X → X) (β : ℝ) :
    IsRestrictedLipschitz S P β =
      (0 ≤ β ∧ (∀ z : X, P z ∈ S) ∧
        ∀ z : X, ∀ x ∈ S, dist (P z) x ≤ β * dist z x) := by rfl

/-- Characterization of `VariationalAnalysis.IsRestrictedLipschitz`. -/
@[simp, grind =]
theorem isRestrictedLipschitz_iff {S : Set X} {P : X → X} {β : ℝ} :
    IsRestrictedLipschitz S P β ↔
      0 ≤ β ∧ (∀ z : X, P z ∈ S) ∧
        ∀ z : X, ∀ x ∈ S, dist (P z) x ≤ β * dist z x := Iff.rfl

/-- Any restricted Lipschitz constant for a single-valued map is nonnegative. -/
theorem IsRestrictedLipschitz.nonneg {S : Set X} {P : X → X} {β : ℝ}
    (h : IsRestrictedLipschitz S P β) : 0 ≤ β := h.1

/-- Range membership for a single-valued restricted Lipschitz map. -/
theorem IsRestrictedLipschitz.apply_mem {S : Set X} {P : X → X} {β : ℝ}
    (h : IsRestrictedLipschitz S P β) (z : X) : P z ∈ S := h.2.1 z

/-- Distance bound for a single-valued restricted Lipschitz map. -/
theorem IsRestrictedLipschitz.dist_le {S : Set X} {P : X → X} {β : ℝ}
    (h : IsRestrictedLipschitz S P β) (z : X) {x : X} (hx : x ∈ S) :
    dist (P z) x ≤ β * dist z x := h.2.2 z x hx

/-- Monotonicity of `IsRestrictedLipschitz` in the constant `β`. -/
theorem IsRestrictedLipschitz.mono {S : Set X} {P : X → X} {β β' : ℝ}
    (h : IsRestrictedLipschitz S P β) (hβ : β ≤ β') : IsRestrictedLipschitz S P β' :=
  ⟨h.nonneg.trans hβ, h.apply_mem, fun z _ hx ↦
    (h.dist_le z hx).trans (mul_le_mul_of_nonneg_right hβ dist_nonneg)⟩

/-- A single-valued restricted Lipschitz map induces a singleton-valued restricted Lipschitz map
with the same constant. -/
theorem IsRestrictedLipschitz.isRestrictedLipschitzOn_singleton {S : Set X} {P : X → X} {β : ℝ}
    (h : IsRestrictedLipschitz S P β) : IsRestrictedLipschitzOn S (fun z ↦ {P z}) β := by
  refine ⟨h.nonneg, fun z y hy ↦ ?_, fun z x hx y hy ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hy; subst hy; exact h.apply_mem z
  · rw [Set.mem_singleton_iff] at hy; subst hy; exact h.dist_le z hx

/-- Equivalence between `IsRestrictedLipschitzOn` for `z ↦ {P z}` and
`IsRestrictedLipschitz` for `P`. -/
theorem isRestrictedLipschitzOn_singleton_iff {S : Set X} {P : X → X} {β : ℝ} :
    IsRestrictedLipschitzOn S (fun z ↦ {P z}) β ↔ IsRestrictedLipschitz S P β :=
  ⟨fun h ↦ ⟨h.nonneg, fun z ↦ h.subset z rfl, fun z _ hx ↦ h.dist_le z hx rfl⟩,
    IsRestrictedLipschitz.isRestrictedLipschitzOn_singleton⟩

/-- In a metric space, every single-valued restricted Lipschitz map fixes every point of `S`. -/
theorem IsRestrictedLipschitz.apply_eq_self_of_mem {Y : Type*} [MetricSpace Y]
    {S : Set Y} {P : Y → Y} {β : ℝ} (h : IsRestrictedLipschitz S P β) {x : Y} (hx : x ∈ S) :
    P x = x := dist_le_zero.mp (by simpa using h.dist_le x hx)

/-- In a metric space, every single-valued restricted Lipschitz map is idempotent. -/
theorem IsRestrictedLipschitz.idempotent {Y : Type*} [MetricSpace Y]
    {S : Set Y} {P : Y → Y} {β : ℝ} (h : IsRestrictedLipschitz S P β) (z : Y) :
    P (P z) = P z := h.apply_eq_self_of_mem (h.apply_mem z)

/-- The infimal restricted Lipschitz constant of a single-valued map `P` relative to `S`. -/
noncomputable def restrictedLipschitzConst (S : Set X) (P : X → X) : ℝ :=
  sInf {β : ℝ | IsRestrictedLipschitz S P β}

/-- Definitional unfolding of `VariationalAnalysis.restrictedLipschitzConst`. -/
theorem restrictedLipschitzConst_def (S : Set X) (P : X → X) :
    restrictedLipschitzConst S P = sInf {β : ℝ | IsRestrictedLipschitz S P β} := by rfl

private theorem bddBelow_isRestrictedLipschitz (S : Set X) (P : X → X) :
    BddBelow {β : ℝ | IsRestrictedLipschitz S P β} := ⟨0, fun _ hβ ↦ hβ.nonneg⟩

/-- The infimal single-valued restricted Lipschitz constant is nonnegative. -/
theorem restrictedLipschitzConst_nonneg (S : Set X) (P : X → X) :
    0 ≤ restrictedLipschitzConst S P := Real.sInf_nonneg fun _ hβ ↦ hβ.nonneg

/-- Any valid single-valued restricted Lipschitz constant upper-bounds
`restrictedLipschitzConst`. -/
theorem restrictedLipschitzConst_le {S : Set X} {P : X → X} {β : ℝ}
    (h : IsRestrictedLipschitz S P β) : restrictedLipschitzConst S P ≤ β :=
  csInf_le (bddBelow_isRestrictedLipschitz S P) h

/-- The single-valued restricted Lipschitz constant agrees with the set-valued constant of the
singleton map `z ↦ {P z}`. -/
theorem restrictedLipschitzConst_eq_on_singleton (S : Set X) (P : X → X) :
    restrictedLipschitzConst S P = restrictedLipschitzConstOn S (fun z ↦ {P z}) := by
  rw [restrictedLipschitzConst_def, restrictedLipschitzConstOn_def]
  congr 1; ext β; exact isRestrictedLipschitzOn_singleton_iff.symm

/-- Whenever `P` admits a restricted Lipschitz constant on `S`, the infimal constant
`restrictedLipschitzConst S P` is attained. -/
theorem isRestrictedLipschitz_restrictedLipschitzConst {S : Set X} {P : X → X}
    (hne : ∃ β : ℝ, IsRestrictedLipschitz S P β) :
    IsRestrictedLipschitz S P (restrictedLipschitzConst S P) := by
  rw [← isRestrictedLipschitzOn_singleton_iff, restrictedLipschitzConst_eq_on_singleton]
  exact isRestrictedLipschitzOn_restrictedLipschitzConstOn
    (hne.imp fun _ h ↦ h.isRestrictedLipschitzOn_singleton)

/-- When `P` admits a finite restricted Lipschitz constant, `restrictedLipschitzConst S P ≤ β`
if and only if `IsRestrictedLipschitz S P β`. -/
theorem restrictedLipschitzConst_le_iff {S : Set X} {P : X → X}
    (hne : ∃ β : ℝ, IsRestrictedLipschitz S P β) {β : ℝ} :
    restrictedLipschitzConst S P ≤ β ↔ IsRestrictedLipschitz S P β :=
  ⟨fun h ↦ (isRestrictedLipschitz_restrictedLipschitzConst hne).mono h,
    restrictedLipschitzConst_le⟩

end RestrictedLipschitz

section TextbookTheorems

/-- Lower bound `1 ≤ β` for any set-valued restricted Lipschitz map fixing a point `x₁ ∈ S` at
positive distance from another point `x₂ ∈ S`. -/
theorem one_le_of_isRestrictedLipschitzOn {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {P : X → Set X} {β : ℝ} (hP : IsRestrictedLipschitzOn S P β)
    (hfix : ∃ x₁ ∈ S, ∃ x₂ ∈ S, 0 < dist x₁ x₂ ∧ x₁ ∈ P x₁) : 1 ≤ β := by
  obtain ⟨x₁, _, x₂, hx₂, hpos, hx₁P⟩ := hfix
  exact le_of_mul_le_mul_right (by simpa using hP.dist_le x₁ hx₂ hx₁P) hpos

/-- Lower bound `1 ≤ restrictedLipschitzConstOn S P` under a fixed-point separation witness. -/
theorem one_le_restrictedLipschitzConstOn {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {P : X → Set X} (hne : ∃ β : ℝ, IsRestrictedLipschitzOn S P β)
    (hfix : ∃ x₁ ∈ S, ∃ x₂ ∈ S, 0 < dist x₁ x₂ ∧ x₁ ∈ P x₁) :
    1 ≤ restrictedLipschitzConstOn S P :=
  one_le_of_isRestrictedLipschitzOn (isRestrictedLipschitzOn_restrictedLipschitzConstOn hne) hfix

/-- Lower bound `1 ≤ β` for any single-valued restricted Lipschitz map on a set containing two
points at positive distance. -/
theorem one_le_of_isRestrictedLipschitz {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {P : X → X} {β : ℝ} (hP : IsRestrictedLipschitz S P β)
    (hsep : ∃ x₁ ∈ S, ∃ x₂ ∈ S, 0 < dist x₁ x₂) : 1 ≤ β := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hpos⟩ := hsep
  have hzero : dist (P x₁) x₁ = 0 :=
    le_antisymm (by simpa using hP.dist_le x₁ hx₁) dist_nonneg
  have htri : dist x₁ x₂ ≤ dist (P x₁) x₂ := by
    have h := dist_triangle x₁ (P x₁) x₂
    rw [dist_comm x₁ (P x₁), hzero, zero_add] at h
    exact h
  exact le_of_mul_le_mul_right (by simpa using htri.trans (hP.dist_le x₁ hx₂)) hpos

/-- Lower bound `1 ≤ restrictedLipschitzConst S P` on a set with two points at positive
distance. -/
theorem one_le_restrictedLipschitzConst {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {P : X → X} (hne : ∃ β : ℝ, IsRestrictedLipschitz S P β)
    (hsep : ∃ x₁ ∈ S, ∃ x₂ ∈ S, 0 < dist x₁ x₂) : 1 ≤ restrictedLipschitzConst S P :=
  one_le_of_isRestrictedLipschitz (isRestrictedLipschitz_restrictedLipschitzConst hne) hsep

/-- The metric nearest-point map `nearestPts S` is always `2`-restricted Lipschitz on `S`. -/
theorem isRestrictedLipschitzOn_nearestPts {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    IsRestrictedLipschitzOn S (nearestPts S) 2 := by
  refine ⟨by positivity, nearestPts_subset S, fun z x hx y hy ↦ ?_⟩
  have hmin : dist z y ≤ dist z x := (mem_nearestPts_iff.mp hy).2 x hx
  have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x
  rw [dist_comm y z] at htri
  linarith

/-- The infimal restricted Lipschitz constant of `nearestPts S` is at most `2`. -/
theorem restrictedLipschitzConstOn_nearestPts_le_two {X : Type*} [PseudoMetricSpace X]
    (S : Set X) : restrictedLipschitzConstOn S (nearestPts S) ≤ 2 :=
  restrictedLipschitzConstOn_le (isRestrictedLipschitzOn_nearestPts S)

/-- Every single-valued metric projection `P` onto `S` is `2`-restricted Lipschitz. -/
theorem IsMetricProj.isRestrictedLipschitz_two {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {P : X → X} (hP : IsMetricProj S P) : IsRestrictedLipschitz S P 2 :=
  ⟨by positivity, hP.apply_mem, fun z _ hx ↦
    (isRestrictedLipschitzOn_nearestPts S).dist_le z hx (isMetricProj_iff.mp hP z)⟩

/-- Every single-valued metric projection onto `S` has restricted Lipschitz constant at most
`2`. -/
theorem IsMetricProj.restrictedLipschitzConst_le_two {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {P : X → X} (hP : IsMetricProj S P) : restrictedLipschitzConst S P ≤ 2 :=
  restrictedLipschitzConst_le hP.isRestrictedLipschitz_two

/-- Every single-valued metric projection onto a convex subset `S` of a real inner product space
is `1`-restricted Lipschitz. -/
theorem IsMetricProj.isRestrictedLipschitz_one_of_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {P : E → E} (hS : Convex ℝ S) (hP : IsMetricProj S P) :
    IsRestrictedLipschitz S P 1 := by
  refine ⟨zero_le_one, hP.apply_mem, fun z x hx ↦ ?_⟩
  simpa [hP.apply_eq_self_of_mem hx] using (hP.lipschitzWith_one_of_convex hS).dist_le_mul z x

/-- A single-valued metric projection onto a convex subset of a real inner product space has
restricted Lipschitz constant at most `1`. -/
theorem IsMetricProj.restrictedLipschitzConst_le_one_of_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {P : E → E} (hS : Convex ℝ S) (hP : IsMetricProj S P) :
    restrictedLipschitzConst S P ≤ 1 :=
  restrictedLipschitzConst_le (hP.isRestrictedLipschitz_one_of_convex hS)

/-- On any nontrivial convex subset of a real inner product space, a single-valued metric
projection has exact restricted Lipschitz constant `1`. -/
theorem IsMetricProj.restrictedLipschitzConst_eq_one_of_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {P : E → E} (hS : Convex ℝ S) (hnt : S.Nontrivial) (hP : IsMetricProj S P) :
    restrictedLipschitzConst S P = 1 := by
  refine le_antisymm (hP.restrictedLipschitzConst_le_one_of_convex hS) ?_
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnt
  exact one_le_restrictedLipschitzConst ⟨1, hP.isRestrictedLipschitz_one_of_convex hS⟩
    ⟨x₁, hx₁, x₂, hx₂, dist_pos.mpr hne⟩

/-- Orthogonal projection `U.starProjection` onto a submodule `U` with orthogonal projection is
`1`-restricted Lipschitz relative to `(U : Set E)`. -/
theorem isRestrictedLipschitz_starProjection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] :
    IsRestrictedLipschitz (U : Set E) U.starProjection 1 := by
  refine ⟨zero_le_one, fun z ↦ U.starProjection_apply_mem z, fun z x hx ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← U.starProjection_eq_self_iff.mpr hx, ← map_sub]
  exact (U.starProjection.le_opNorm _).trans <| by
    simpa [U.starProjection_eq_self_iff.mpr hx] using
      mul_le_mul_of_nonneg_right U.starProjection_norm_le (norm_nonneg (z - x))

/-- One-step projected-update error bound pairing a set-valued `β`-restricted Lipschitz map `P`
with a continuous linear operator `B` having secant restricted isometry constant `δ` on `S`. -/
theorem IsRestrictedLipschitzOn.dist_sub_apply_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {P : E → Set E} {B : E →L[ℝ] E} {β δ : ℝ}
    (hP : IsRestrictedLipschitzOn S P β) (hB : HasSecantRIC B S δ)
    {x₁ x₂ y : E} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hy : y ∈ P (x₁ - B (x₁ - x₂))) :
    dist y x₂ ≤ β * δ * ‖x₁ - x₂‖ := by
  have hstep : dist (x₁ - B (x₁ - x₂)) x₂ = ‖(B - ContinuousLinearMap.id ℝ E) (x₁ - x₂)‖ := by
    rw [dist_eq_norm, ← norm_neg]; simp only [sub_apply, ContinuousLinearMap.id_apply]
    congr 1; abel
  calc
    dist y x₂ ≤ β * dist (x₁ - B (x₁ - x₂)) x₂ := hP.dist_le _ hx₂ hy
    _ = β * ‖(B - ContinuousLinearMap.id ℝ E) (x₁ - x₂)‖ := by rw [hstep]
    _ ≤ β * (δ * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left (hB.bound hx₁ hx₂) hP.nonneg
    _ = β * δ * ‖x₁ - x₂‖ := by ring

/-- One-step projected-update error bound pairing a single-valued `β`-restricted Lipschitz map
`P` with a continuous linear operator `B` having secant restricted isometry constant `δ` on
`S`. -/
theorem IsRestrictedLipschitz.dist_sub_apply_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {P : E → E} {B : E →L[ℝ] E} {β δ : ℝ}
    (hP : IsRestrictedLipschitz S P β) (hB : HasSecantRIC B S δ)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    dist (P (x₁ - B (x₁ - x₂))) x₂ ≤ β * δ * ‖x₁ - x₂‖ :=
  hP.isRestrictedLipschitzOn_singleton.dist_sub_apply_le hB hx₁ hx₂ rfl

end TextbookTheorems

section SharpnessWitnesses

/-- Exact secant restricted isometry constant of a scalar multiple of the identity on any
nontrivial subset `S` of a real normed space. -/
theorem secantRIC_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {S : Set E} (hnt : S.Nontrivial) :
    secantRIC (c • ContinuousLinearMap.id ℝ E) S = |c - 1| := by
  have hsub : ∀ v : E,
      (c • ContinuousLinearMap.id ℝ E - ContinuousLinearMap.id ℝ E) v = (c - 1) • v :=
    fun v ↦ by simp [sub_smul]
  have hupper : HasSecantRIC (c • ContinuousLinearMap.id ℝ E) S |c - 1| :=
    ⟨abs_nonneg _, fun x₁ _ x₂ _ ↦ by rw [hsub, norm_smul, Real.norm_eq_abs]⟩
  refine le_antisymm (secantRIC_le hupper) ?_
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnt
  have hbound := (hasSecantRIC_secantRIC (c • ContinuousLinearMap.id ℝ E) S).bound hx₁ hx₂
  rw [hsub, norm_smul, Real.norm_eq_abs] at hbound
  exact le_of_mul_le_mul_right hbound (norm_sub_pos_iff.mpr hne)

/-- For every nonzero submodule `U` with orthogonal projection, the exact restricted Lipschitz
constant of `U.starProjection` equals `1`. -/
theorem restrictedLipschitzConst_starProjection_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (hU : U ≠ ⊥) :
    restrictedLipschitzConst (U : Set E) U.starProjection = 1 := by
  refine le_antisymm (restrictedLipschitzConst_le (isRestrictedLipschitz_starProjection U)) ?_
  obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  exact one_le_restrictedLipschitzConst ⟨1, isRestrictedLipschitz_starProjection U⟩
    ⟨v, hvU, 0, U.zero_mem, dist_pos.mpr hv0⟩

/-- Interval clamping `z ↦ max a (min z b)` is a metric projection onto `Set.Icc a b` for
`a ≤ b`. -/
theorem isMetricProj_clamp_Icc {a b : ℝ} (hab : a ≤ b) :
    IsMetricProj (Set.Icc a b) (fun z ↦ max a (min z b)) := by
  rw [isMetricProj_iff]; intro z; rw [mem_nearestPts_iff]
  refine ⟨⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, fun w hw ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total z a with hza | haz
  · have hcl : max a (min z b) = a := by rw [min_eq_left (hza.trans hab), max_eq_left hza]
    rw [hcl, abs_of_nonpos (sub_nonpos.mpr hza), abs_of_nonpos (sub_nonpos.mpr (hza.trans hw.1))]
    linarith [hw.1]
  · rcases le_total z b with hzb | hbz
    · have hcl : max a (min z b) = z := by rw [min_eq_left hzb, max_eq_right haz]
      rw [hcl, sub_self, abs_zero]; exact abs_nonneg _
    · have hcl : max a (min z b) = b := by rw [min_eq_right hbz, max_eq_right hab]
      rw [hcl, abs_of_nonneg (sub_nonneg.mpr hbz), abs_of_nonneg (sub_nonneg.mpr (hw.2.trans hbz))]
      linarith [hw.2]

/-- Interval clamping `z ↦ max a (min z b)` is `1`-restricted Lipschitz on `Set.Icc a b`. -/
theorem isRestrictedLipschitz_clamp_Icc {a b : ℝ} (hab : a ≤ b) :
    IsRestrictedLipschitz (Set.Icc a b) (fun z ↦ max a (min z b)) 1 :=
  (isMetricProj_clamp_Icc hab).isRestrictedLipschitz_one_of_convex (convex_Icc a b)

/-- For `a < b`, interval clamping on `Set.Icc a b` has exact restricted Lipschitz constant `1`. -/
theorem restrictedLipschitzConst_clamp_Icc {a b : ℝ} (hab : a < b) :
    restrictedLipschitzConst (Set.Icc a b) (fun z ↦ max a (min z b)) = 1 :=
  (isMetricProj_clamp_Icc hab.le).restrictedLipschitzConst_eq_one_of_convex
    (convex_Icc a b) ⟨a, Set.left_mem_Icc.mpr hab.le, b, Set.right_mem_Icc.mpr hab.le, hab.ne⟩

/-- Sharpness of `2` for set-valued nearest-point maps on the nonconvex set `{-1, 1} ⊆ ℝ`. -/
theorem restrictedLipschitzConstOn_nearestPts_pair_neg_one_one :
    restrictedLipschitzConstOn ({-1, 1} : Set ℝ) (nearestPts ({-1, 1} : Set ℝ)) = 2 := by
  refine le_antisymm (restrictedLipschitzConstOn_nearestPts_le_two _) ?_
  have hrl := isRestrictedLipschitzOn_restrictedLipschitzConstOn
    ⟨2, isRestrictedLipschitzOn_nearestPts ({-1, 1} : Set ℝ)⟩
  have h1 : (1 : ℝ) ∈ nearestPts ({-1, 1} : Set ℝ) 0 := by
    rw [nearestPts_pair_neg_one_one_zero]; simp
  have hle := hrl.dist_le (0 : ℝ) (show (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) by simp) h1
  norm_num [Real.dist_eq] at hle; exact hle

/-- The sign selector `z ↦ if 0 ≤ z then 1 else -1` is a single-valued metric projection onto
`{-1, 1} ⊆ ℝ`. -/
theorem isMetricProj_sign_pair_neg_one_one :
    IsMetricProj ({-1, 1} : Set ℝ) (fun z ↦ if 0 ≤ z then (1 : ℝ) else -1) := by
  rw [isMetricProj_iff]; intro z
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hneg),
      nearestPts_pair_neg_one_one_of_neg hneg]; simp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, nearestPts_pair_neg_one_one_zero]; simp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos.le h,
      nearestPts_pair_neg_one_one_of_pos hpos]; simp

/-- Sharpness of `2` for single-valued metric projections: the sign selector onto `{-1, 1} ⊆ ℝ`
has exact restricted Lipschitz constant `2`. -/
theorem restrictedLipschitzConst_sign_pair_neg_one_one :
    restrictedLipschitzConst ({-1, 1} : Set ℝ) (fun z ↦ if 0 ≤ z then (1 : ℝ) else -1) = 2 := by
  refine le_antisymm isMetricProj_sign_pair_neg_one_one.restrictedLipschitzConst_le_two ?_
  have hrl := isRestrictedLipschitz_restrictedLipschitzConst
    ⟨2, isMetricProj_sign_pair_neg_one_one.isRestrictedLipschitz_two⟩
  have hle := hrl.dist_le (0 : ℝ) (show (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) by simp)
  norm_num [Real.dist_eq] at hle; exact hle

end SharpnessWitnesses

end VariationalAnalysis
