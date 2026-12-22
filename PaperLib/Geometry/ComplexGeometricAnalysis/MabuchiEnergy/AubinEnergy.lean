/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes

import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Archimedean Monge–Ampère Energy and Aubin Functionals

Core definitions and elementary identities for archimedean Monge–Ampère energy `E_σ`, total volume
`V_σ`, Aubin `I_σ` and `J_σ` functionals, and vertical semipositivity on compact complex manifolds.

## Main declarations

- `TauCeti.SmoothTwoForm.mongeAmpereTotalVolume`,
  `TauCeti.SmoothTwoForm.archimedeanMongeAmpereEnergy`,
  `TauCeti.SmoothTwoForm.archimedeanAubinI`,
  `TauCeti.SmoothTwoForm.archimedeanAubinJ`,
  `TauCeti.SmoothTwoForm.IsArchimedeanVerticallySemipositive`.
- `TauCeti.SmoothTwoForm.archimedeanMongeAmpereEnergy_zero`,
  `TauCeti.SmoothTwoForm.archimedeanAubinI_symm`,
  `TauCeti.SmoothTwoForm.archimedeanAubinJ_add_symm`,
  `TauCeti.SmoothTwoForm.wedgeProd_prefix_eq_cast_wedgePow`,
  `TauCeti.SmoothTwoForm.archimedeanMongeAmpereEnergy_add_const`.
-/

@[expose] public section
noncomputable section

open Finset Function Filter
open scoped Manifold ContDiff ComplexConjugate Topology TauCeti.ComplexManifold

namespace TauCeti
namespace SmoothTwoForm

section ArchimedeanEnergy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

omit [FiniteDimensional ℂ E] in
private lemma funSMulₗ_zero_left {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.funSMulₗ (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) α = 0 := by
  ext x v; simp

omit [FiniteDimensional ℂ E] in
private lemma funSMulₗ_add_left {k : ℕ} (f g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.funSMulₗ (f + g) α = SmoothForm.funSMulₗ f α + SmoothForm.funSMulₗ g α := by
  ext x v; simp [add_mul]

omit [FiniteDimensional ℂ E] in
private lemma funSMulₗ_neg_left {k : ℕ} (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.funSMulₗ (-f) α = -SmoothForm.funSMulₗ f α := by
  ext x v; simp

omit [FiniteDimensional ℂ E] in
private lemma funSMulₗ_smul_left {k : ℕ} (c : ℝ) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.funSMulₗ (c • f) α = c • SmoothForm.funSMulₗ f α := by
  ext x v; simp [mul_assoc]

omit [FiniteDimensional ℂ E] in
private lemma funSMulₗ_const_left {k : ℕ} (c : ℝ) (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.funSMulₗ (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) α = c • α := by
  ext x v; rw [SmoothForm.coe_funSMulₗ, SmoothForm.smul_toRoughForm]; rfl


/-- Normalized total Monge–Ampère volume `V_σ = (1 / n!) ∫_M σ^n` on a complex manifold `M` of
complex dimension `n`. -/
def mongeAmpereTotalVolume (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) : ℝ :=
  (n.factorial : ℝ)⁻¹ *
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (σ.wedgePow n).val

/-- Definitional unfolding of `mongeAmpereTotalVolume`. -/
theorem mongeAmpereTotalVolume_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    σ.mongeAmpereTotalVolume hn = (n.factorial : ℝ)⁻¹ *
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.wedgePow n).val := (rfl)

/-- **Archimedean Monge–Ampère energy**
`E_σ(φ) = (1 / (n + 1)!) ∑_{j=0}^n ∫_M φ σ_φ^j ∧ σ^(n - j)`. -/
def archimedeanMongeAmpereEnergy (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : ℝ :=
  ((n + 1).factorial : ℝ)⁻¹ * ∑ j : Fin (n + 1),
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 * j.val + 2 * (n - j.val) = 2 * n)
        (SmoothForm.funSMulₗ φ (SmoothForm.wedge
          ((σ.perturbedForm φ).wedgePow j.val) (σ.wedgePow (n - j.val))))).val

/-- Definitional unfolding of `archimedeanMongeAmpereEnergy`. -/
theorem archimedeanMongeAmpereEnergy_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanMongeAmpereEnergy hn φ = ((n + 1).factorial : ℝ)⁻¹ * ∑ j : Fin (n + 1),
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 * j.val + 2 * (n - j.val) = 2 * n)
          (SmoothForm.funSMulₗ φ (SmoothForm.wedge
            ((σ.perturbedForm φ).wedgePow j.val) (σ.wedgePow (n - j.val))))).val := (rfl)

/-- **Archimedean Aubin $I_\sigma$-functional**
`I_σ(φ, ψ) = (1 / n!) ∫_M (φ - ψ) (σ_ψ^n - σ_φ^n)`. -/
def archimedeanAubinI (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : ℝ :=
  (n.factorial : ℝ)⁻¹ *
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (SmoothForm.funSMulₗ (φ - ψ)
        ((σ.perturbedForm ψ).wedgePow n - (σ.perturbedForm φ).wedgePow n)).val

/-- Definitional unfolding of `archimedeanAubinI`. -/
theorem archimedeanAubinI_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanAubinI hn φ ψ = (n.factorial : ℝ)⁻¹ *
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (φ - ψ)
          ((σ.perturbedForm ψ).wedgePow n - (σ.perturbedForm φ).wedgePow n)).val := (rfl)

/-- **Archimedean Aubin $J_\sigma$-functional**
`J_σ(φ, ψ) = (1 / n!) ∫_M (φ - ψ) σ_ψ^n - (E_σ(φ) - E_σ(ψ))`. -/
def archimedeanAubinJ (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : ℝ :=
  (n.factorial : ℝ)⁻¹ *
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (φ - ψ) ((σ.perturbedForm ψ).wedgePow n)).val -
    (σ.archimedeanMongeAmpereEnergy hn φ - σ.archimedeanMongeAmpereEnergy hn ψ)

/-- Definitional unfolding of `archimedeanAubinJ`. -/
theorem archimedeanAubinJ_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanAubinJ hn φ ψ =
      (n.factorial : ℝ)⁻¹ *
          integralTopForm
            ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
            (SmoothForm.funSMulₗ (φ - ψ) ((σ.perturbedForm ψ).wedgePow n)).val -
        (σ.archimedeanMongeAmpereEnergy hn φ - σ.archimedeanMongeAmpereEnergy hn ψ) := (rfl)

/-- **Archimedean vertical semipositivity** of a subset `C ⊆ C^∞(M, ℝ)` relative to `σ`:
when `n ≥ 1`, `-∫_M v (i ∂ ∂bar v) ∧ σ_{φ_1} ∧ ⋯ ∧ σ_{φ_{n-1}} ≥ 0` for all `v ∈ C^∞(M, ℝ)` and
`φ_1, …, φ_{n-1} ∈ C`. -/
def IsArchimedeanVerticallySemipositive (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (C : Set C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : Prop :=
  ∀ (hn1 : 1 ≤ n) (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (φ : Fin (n - 1) → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯), (∀ i, φ i ∈ C) →
    0 ≤ -integralTopForm
      ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * (n - 1) = 2 * n)
        (SmoothForm.wedge (SmoothForm.funSMulₗ v (realIDelDelBar E v))
          (wedgeProd fun i ↦ σ.perturbedForm (φ i)))).val

/-- Definitional unfolding of `IsArchimedeanVerticallySemipositive`. -/
theorem isArchimedeanVerticallySemipositive_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (C : Set C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.IsArchimedeanVerticallySemipositive hn C ↔
      ∀ (hn1 : 1 ≤ n) (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
        (φ : Fin (n - 1) → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯), (∀ i, φ i ∈ C) →
        0 ≤ -integralTopForm
          ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 + 2 * (n - 1) = 2 * n)
            (SmoothForm.wedge (SmoothForm.funSMulₗ v (realIDelDelBar E v))
              (wedgeProd fun i ↦ σ.perturbedForm (φ i)))).val := Iff.rfl

/-- Equivalence characterization of `IsArchimedeanVerticallySemipositive`. -/
@[simp, grind =]
theorem isArchimedeanVerticallySemipositive_iff {σ : SmoothTwoForm 𝓘(ℝ, E) M} {n : ℕ}
    {hn : Module.finrank ℂ E = n} {C : Set C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} :
    σ.IsArchimedeanVerticallySemipositive hn C ↔
      ∀ (hn1 : 1 ≤ n) (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
        (φ : Fin (n - 1) → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯), (∀ i, φ i ∈ C) →
        0 ≤ -integralTopForm
          ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 + 2 * (n - 1) = 2 * n)
            (SmoothForm.wedge (SmoothForm.funSMulₗ v (realIDelDelBar E v))
              (wedgeProd fun i ↦ σ.perturbedForm (φ i)))).val := Iff.rfl

/-- `E_σ(0) = 0`. -/
@[simp, grind =]
theorem archimedeanMongeAmpereEnergy_zero (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) : σ.archimedeanMongeAmpereEnergy hn 0 = 0 := by
  rw [archimedeanMongeAmpereEnergy_def]
  simp [funSMulₗ_zero_left, map_zero, integralTopForm_zero]

/-- The Aubin $I_\sigma$-functional vanishes on the diagonal: `I_σ(φ, φ) = 0`. -/
@[simp, grind =]
theorem archimedeanAubinI_self (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanAubinI hn φ φ = 0 := by simp [archimedeanAubinI_def]

/-- The Aubin $J_\sigma$-functional vanishes on the diagonal: `J_σ(φ, φ) = 0`. -/
@[simp, grind =]
theorem archimedeanAubinJ_self (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanAubinJ hn φ φ = 0 := by
  simp [archimedeanAubinJ_def, funSMulₗ_zero_left]

/-- **Symmetry of $I_\sigma$**: `I_σ(φ, ψ) = I_σ(ψ, φ)`. -/
theorem archimedeanAubinI_symm (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanAubinI hn φ ψ = σ.archimedeanAubinI hn ψ φ := by
  rw [archimedeanAubinI_def, archimedeanAubinI_def]
  have h1 : ψ - φ = -(φ - ψ) := (neg_sub φ ψ).symm
  have h2 : (σ.perturbedForm φ).wedgePow n - (σ.perturbedForm ψ).wedgePow n =
      -((σ.perturbedForm ψ).wedgePow n - (σ.perturbedForm φ).wedgePow n) := (neg_sub _ _).symm
  rw [h1, h2, map_neg, funSMulₗ_neg_left, _root_.neg_neg]

/-- **Symmetrized sum identity**: `J_σ(φ, ψ) + J_σ(ψ, φ) = I_σ(φ, ψ)`. -/
theorem archimedeanAubinJ_add_symm [CompactSpace M] (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.archimedeanAubinJ hn φ ψ + σ.archimedeanAubinJ hn ψ φ = σ.archimedeanAubinI hn φ ψ := by
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  let F₁ := SmoothForm.funSMulₗ (φ - ψ) ((σ.perturbedForm ψ).wedgePow n)
  let F₂ := SmoothForm.funSMulₗ (φ - ψ) ((σ.perturbedForm φ).wedgePow n)
  have hneg : (SmoothForm.funSMulₗ (ψ - φ) ((σ.perturbedForm φ).wedgePow n)).val =
      (-1 : ℝ) • F₂.val := by
    have h1 : ψ - φ = (-1 : ℝ) • (φ - ψ) := by ext x; simp
    rw [h1, funSMulₗ_smul_left]; rfl
  have hsub : (SmoothForm.funSMulₗ (φ - ψ)
      ((σ.perturbedForm ψ).wedgePow n - (σ.perturbedForm φ).wedgePow n)).val =
      F₁.val + ((-1 : ℝ) • F₂).val := by
    rw [map_sub]; ext x v; simp [F₁, F₂, sub_eq_add_neg]
  rw [archimedeanAubinJ_def, archimedeanAubinJ_def, archimedeanAubinI_def, hneg, hsub,
    integralTopForm_add_of_compactSpace o (F₁.isSmoothForm.of_le bot_le)
      (((-1 : ℝ) • F₂).isSmoothForm.of_le bot_le), SmoothForm.smul_toRoughForm,
    integralTopForm_smul]
  ring

omit [FiniteDimensional ℂ E] in
/-- A wedge product whose first `j` factors equal `σ₁` and remaining `n - j` factors equal `σ₂`
equals the degree-cast wedge product `σ₁^j ∧ σ₂^(n - j)`. -/
theorem wedgeProd_prefix_eq_cast_wedgePow (σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (j : Fin (n + 1)) :
    wedgeProd (fun i : Fin n ↦ if i.val < j.val then σ₁ else σ₂) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 * j.val + 2 * (n - j.val) = 2 * n)
        (SmoothForm.wedge (σ₁.wedgePow j.val) (σ₂.wedgePow (n - j.val))) := by
  obtain ⟨jv, hjlt⟩ := j
  dsimp only
  obtain ⟨r, rfl⟩ : ∃ r, n = jv + r := ⟨n - jv, by omega⟩
  have hcast_wedge : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (α : SmoothForm 𝓘(ℝ, E) M ℝ k₁)
      (β : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (v : Fin (k₂ + 2) → TangentSpace 𝓘(ℝ, E) x),
      (SmoothForm.wedge (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) hk α) β).val x v =
        (SmoothForm.wedge α β).val x (v ∘ Fin.cast (by omega)) := by
    intro k₁ k₂ hk; subst hk; intro _ _ _ _; rfl
  have haux : ∀ r : ℕ,
      wedgeProd (fun i : Fin (jv + r) ↦ if i.val < jv then σ₁ else σ₂) =
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 * jv + 2 * r = 2 * (jv + r))
          (SmoothForm.wedge (σ₁.wedgePow jv) (σ₂.wedgePow r)) := by
    intro r
    induction r with
    | zero =>
      have hcond : (fun i : Fin (jv + 0) ↦ if i.val < jv then σ₁ else σ₂) = fun _ ↦ σ₁ :=
        funext fun i ↦ ite_eq_left i.isLt
      rw [hcond, wedgeProd_const]
      ext x v; rw [SmoothForm.cast_apply, SmoothForm.coe_wedge]
      have h0 : (σ₂.wedgePow 0).val = RoughForm.ofFunction 𝓘(ℝ, E) fun _ ↦ (1 : ℝ) := by
        funext y; ext u; simp
      rw [h0, RoughForm.wedge_ofFunction]; simp
    | succ r ih =>
      have hinit : Fin.init (fun i : Fin (jv + (r + 1)) ↦ if i.val < jv then σ₁ else σ₂) =
          fun i : Fin (jv + r) ↦ if i.val < jv then σ₁ else σ₂ := by ext i; rfl
      have hlast : (if (Fin.last (jv.add r)).val < jv then σ₁ else σ₂) = σ₂ :=
        ite_eq_right (by change ¬ (jv + r < jv); omega)
      rw [wedgeProd_succ, hinit, hlast, ih]
      ext x v; rw [SmoothForm.cast_apply, hcast_wedge, SmoothForm.wedge_assoc_apply,
        σ₂.wedgePow_succ]
      exact congrArg
        ((SmoothForm.wedge (σ₁.wedgePow jv) (SmoothForm.wedge (σ₂.wedgePow r) σ₂)).val x)
        (funext fun _ ↦ rfl)
  have hcast_eq : ∀ (m : ℕ) (hm : m = r),
      wedgeProd (fun i : Fin (jv + r) ↦ if i.val < jv then σ₁ else σ₂) =
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 * jv + 2 * m = 2 * (jv + r))
          (SmoothForm.wedge (σ₁.wedgePow jv) (σ₂.wedgePow m)) := by
    intro m hm; subst hm; exact haux m
  exact hcast_eq (jv + r - jv) (Nat.add_sub_cancel_left jv r)

private lemma integralTopForm_wedge_perturbedForm_wedgePow_eq [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsClosed) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (j : Fin (n + 1)) :
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 * j.val + 2 * (n - j.val) = 2 * n)
          (SmoothForm.wedge ((σ.perturbedForm φ).wedgePow j.val) (σ.wedgePow (n - j.val)))).val =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.wedgePow n).val := by
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  rw [← wedgeProd_prefix_eq_cast_wedgePow (σ.perturbedForm φ) σ j, ← wedgeProd_const σ n]
  suffices h : ∀ k : ℕ, k ≤ n →
      integralTopForm o
        (wedgeProd fun i : Fin n ↦ if i.val < k then σ.perturbedForm φ else σ).val =
      integralTopForm o (wedgeProd fun _ : Fin n ↦ σ).val from
    h j.val (Nat.le_of_lt_succ j.isLt)
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    let i₀ : Fin n := ⟨k, hkn⟩
    let τ : Fin n → SmoothTwoForm 𝓘(ℝ, E) M := fun i ↦ if i.val < k then σ.perturbedForm φ else σ
    have hsucc : (fun i : Fin n ↦ if i.val < k + 1 then σ.perturbedForm φ else σ) =
        Function.update τ i₀ (σ + realIDelDelBar E φ) := by
      ext i; by_cases hi : i = i₀
      · subst hi; simp [i₀, perturbedForm_def]
      · have hiff : i.val < k + 1 ↔ i.val < k := by
          have : i.val ≠ k := fun hv ↦ hi (Fin.ext hv); omega
        simp [τ, hi, hiff]
    have hself : Function.update τ i₀ σ = τ := Function.update_eq_self_iff.mpr (by simp [τ, i₀])
    rw [hsucc, wedgeProd_update_add, hself]
    let W₀ := wedgeProd τ
    let W₁ := wedgeProd (Function.update τ i₀ (realIDelDelBar E φ))
    have hexact : W₁ ∈ exactForms 𝓘(ℝ, E) M (2 * n) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      let π := Equiv.swap (0 : Fin (m + 1)) i₀
      have hcomp : Function.update τ i₀ (realIDelDelBar E φ) ∘ π =
          Fin.cons (realIDelDelBar E φ)
            (fun l : Fin m ↦ Function.update τ i₀ (realIDelDelBar E φ) (π l.succ)) := by
        ext r; refine Fin.cases (by simp [π]) (fun _ ↦ rfl) r
      have hclosed_tail : (wedgeProd fun l : Fin m ↦
          Function.update τ i₀ (realIDelDelBar E φ) (π l.succ)).IsClosed :=
        wedgeProd_isClosed fun l ↦ by
          have hne : π l.succ ≠ i₀ := fun h ↦
            Fin.succ_ne_zero l (π.injective (h.trans (Equiv.swap_apply_left 0 i₀).symm))
          simp only [Function.update_of_ne hne, τ]; split_ifs
          · exact hσ.perturbedForm φ
          · exact hσ
      dsimp [W₁]; rw [← wedgeProd_comp_perm _ π, hcomp, wedgeProd_cons]
      exact cast_mem_exactForms _ (SmoothForm.wedge_mem_exactForms_of_left_mem
        (realIDelDelBar_mem_exactForms φ)
        ((mem_closedForms 𝓘(ℝ, E) _).mpr ((wedgeProd _).isClosed_def.mp hclosed_tail)))
    have hint0 := integralTopForm_eq_zero_of_mem_exactForms o hexact
    change integralTopForm o (W₀ + W₁).val = integralTopForm o (wedgeProd fun _ ↦ σ).val
    rw [Submodule.coe_add, integralTopForm_add_of_compactSpace o (W₀.isSmoothForm.of_le bot_le)
      (W₁.isSmoothForm.of_le bot_le), hint0, add_zero]
    exact ih (Nat.le_of_lt hkn)

/-- **Constant-shift covariance of archimedean Monge–Ampère energy**:
`E_σ(φ + c) = E_σ(φ) + c * V_σ` for any closed two-form `σ` on compact Hausdorff `M`. -/
theorem archimedeanMongeAmpereEnergy_add_const [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsClosed) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ) :
    σ.archimedeanMongeAmpereEnergy hn (φ + ContMDiffMap.const c) =
      σ.archimedeanMongeAmpereEnergy hn φ + c * σ.mongeAmpereTotalVolume hn := by
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  rw [archimedeanMongeAmpereEnergy_def, archimedeanMongeAmpereEnergy_def,
    mongeAmpereTotalVolume_def, perturbedForm_add_const]
  have hterm : ∀ j : Fin (n + 1),
      integralTopForm o
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 * j.val + 2 * (n - j.val) = 2 * n)
          (SmoothForm.funSMulₗ (φ + ContMDiffMap.const c)
            (SmoothForm.wedge ((σ.perturbedForm φ).wedgePow j.val)
              (σ.wedgePow (n - j.val))))).val =
      integralTopForm o
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 * j.val + 2 * (n - j.val) = 2 * n)
          (SmoothForm.funSMulₗ φ
            (SmoothForm.wedge ((σ.perturbedForm φ).wedgePow j.val)
              (σ.wedgePow (n - j.val))))).val +
        c * integralTopForm o (σ.wedgePow n).val := fun j ↦ by
    let W := SmoothForm.wedge ((σ.perturbedForm φ).wedgePow j.val) (σ.wedgePow (n - j.val))
    let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 2 * j.val + 2 * (n - j.val) = 2 * n)
    have hsplit : L (SmoothForm.funSMulₗ (φ + ContMDiffMap.const c) W) =
        L (SmoothForm.funSMulₗ φ W) + c • L W := by
      rw [funSMulₗ_add_left, funSMulₗ_const_left, map_add, map_smul]
    change integralTopForm o (L (SmoothForm.funSMulₗ (φ + ContMDiffMap.const c) W)).val =
      integralTopForm o (L (SmoothForm.funSMulₗ φ W)).val + c * integralTopForm o (σ.wedgePow n).val
    rw [hsplit, Submodule.coe_add,
      integralTopForm_add_of_compactSpace o
        ((L (SmoothForm.funSMulₗ φ W)).isSmoothForm.of_le bot_le)
        ((c • L W).isSmoothForm.of_le bot_le), SmoothForm.smul_toRoughForm, integralTopForm_smul,
      integralTopForm_wedge_perturbedForm_wedgePow_eq hσ hn φ j]
  have hsum : ∑ j : Fin (n + 1),
        integralTopForm o
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 * j.val + 2 * (n - j.val) = 2 * n)
            (SmoothForm.funSMulₗ (φ + ContMDiffMap.const c)
              (SmoothForm.wedge ((σ.perturbedForm φ).wedgePow j.val)
                (σ.wedgePow (n - j.val))))).val =
      (∑ j : Fin (n + 1),
        integralTopForm o
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 * j.val + 2 * (n - j.val) = 2 * n)
            (SmoothForm.funSMulₗ φ
              (SmoothForm.wedge ((σ.perturbedForm φ).wedgePow j.val)
                (σ.wedgePow (n - j.val))))).val) +
        ((n + 1 : ℕ) : ℝ) * (c * integralTopForm o (σ.wedgePow n).val) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_add]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  congr 1
  calc (n.factorial : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) *
        (c * integralTopForm o (σ.wedgePow n).val))
      = (n.factorial : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ)) *
          (c * integralTopForm o (σ.wedgePow n).val) := by ring
    _ = c * ((n.factorial : ℝ)⁻¹ * integralTopForm o (σ.wedgePow n).val) := by
        rw [inv_mul_cancel₀ hne]; ring


end ArchimedeanEnergy
end SmoothTwoForm
end TauCeti
end
