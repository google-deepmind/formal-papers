/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.QuantumErgodicity
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

import TauCeti.Analysis.InnerProductSpace.Variational.Compatibility
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
import TauCeti.Order.Northcott.Enumeration

/-!
# Variational Spectral Theory and Dirichlet--Neumann Bracketing

Variational spectral theory, eigenvalue counting functions, and Dirichlet--Neumann bracketing
for continuous symmetric nonnegative bilinear forms `E : V →L[ℝ] V →L[ℝ] ℝ` paired with a
continuous linear map `J : V →L[ℝ] H` between real Hilbert spaces, under shift-coercivity
(`α ‖u‖² ≤ E u u + ‖J u‖²`) and compactness of `J`. Passing through the unit-shifted coercive
form `shiftedForm E J = E + ⟪J ·, J ·⟫` on `closure (range J) ≤ H` permits nontrivial form
kernels (such as constants for Neumann Laplacians and resistance forms) without assuming global
injectivity or dense range of `J`.

## Main declarations

* `PaperLib.Analysis.shiftedForm`, `PaperLib.Analysis.IsFormShiftCoercive`,
  `PaperLib.Analysis.forall_apply_eq_smul_inner_iff_shiftedForm`,
  `PaperLib.Analysis.apply_self_eq_zero_iff_mem_ker`,
  `PaperLib.Analysis.nonneg_of_forall_apply_eq_smul_inner`: unit-shifted form and
  shift-coercivity API.
* `PaperLib.Analysis.variationalEigenCount`, `PaperLib.Analysis.variationalEigenCount_mono`,
  `PaperLib.Analysis.variationalEigenCount_le_of_form_le`,
  `PaperLib.Analysis.variationalEigenCount_smul`,
  `PaperLib.Analysis.variationalEigenCount_inv_smul_sqrt_smul`: variational eigenvalue counting
  function and rescaling laws.
* `PaperLib.Analysis.exists_hilbertBasis_variationalEigenvalues`,
  `PaperLib.Analysis.variationalEigenCount_eq_ncard_of_eigenbasis`,
  `PaperLib.Analysis.variationalEigenCount_eq_countingFunction_of_eigenbasis`,
  `PaperLib.Analysis.exists_nat_hilbertBasis_variationalEigenvalues_of_infinite`,
  `PaperLib.Analysis.variationalEigenCount_zero_eq_finrank_ker`: discrete variational eigenbasis,
  Courant--Fischer spectral counting identity, and kernel dimension at cutoff `0`.
* `PaperLib.Analysis.variationalEigenCount_comp_le`,
  `PaperLib.Analysis.variationalEigenCount_restrict_le`,
  `PaperLib.Analysis.variationalEigenCount_le_restrict_add_finrank`,
  `PaperLib.Analysis.variationalEigenCount_le_restrict_add_finrank_of_ker_le`:
  Dirichlet--Neumann bracketing and finite-codimension shift inequalities.
* `PaperLib.Analysis.directSumForm`, `PaperLib.Analysis.directSumMap`,
  `PaperLib.Analysis.variationalEigenCount_directSum`: exact additivity across finite `ℓ²` direct
  sums.
* `PaperLib.Analysis.posVariationalEigenCount`,
  `PaperLib.Analysis.posVariationalEigenCount_add_finrank_ker`,
  `PaperLib.Analysis.posVariationalEigenCount_eq_ncard_of_eigenbasis`,
  `PaperLib.Analysis.posVariationalEigenCount_restrict_add_finrank_ker_le`,
  `PaperLib.Analysis.posVariationalEigenCount_add_finrank_ker_le_restrict`,
  `PaperLib.Analysis.posVariationalEigenCount_directSum`: strictly positive eigenvalue counting
  with explicit kernel-dimension accounting.
* `PaperLib.Analysis.twoPointGraphForm`, `PaperLib.Analysis.twoPointDirichletSubspace`,
  `PaperLib.Analysis.isFormShiftCoercive_twoPointGraphForm`,
  `PaperLib.Analysis.not_isFormShiftCoercive_zero`,
  `PaperLib.Analysis.variationalEigenCount_twoPointDirichlet_lt_neumann_two`: concrete
  `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter Module Set Topology
open scoped InnerProductSpace

namespace PaperLib.Analysis

/-! ### Shifted bilinear forms and shift-coercivity -/

section ShiftedForm

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **unit-shifted bilinear form** `(u, v) ↦ E u v + ⟪J u, J v⟫_ℝ` attached to a continuous
bilinear form `E : V →L[ℝ] V →L[ℝ] ℝ` and a continuous linear map `J : V →L[ℝ] H`. -/
def shiftedForm (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) : V →L[ℝ] V →L[ℝ] ℝ :=
  E + (((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).bilinearComp J J) : V →L[ℝ] V →L[ℝ] ℝ)

/-- Definitional formula for `shiftedForm`. -/
theorem shiftedForm_def (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) :
    shiftedForm E J =
      E + (((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).bilinearComp J J) : V →L[ℝ] V →L[ℝ] ℝ) := by
  rfl

@[simp, grind =]
theorem shiftedForm_apply (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) (u v : V) :
    shiftedForm E J u v = E u v + ⟪J u, J v⟫_ℝ := by
  simp only [shiftedForm, add_apply, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]

/-- On the diagonal, `shiftedForm E J u u = E u u + ‖J u‖ ^ 2`. -/
theorem shiftedForm_self (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) (u : V) :
    shiftedForm E J u u = E u u + ‖J u‖ ^ 2 := by
  rw [shiftedForm_apply, real_inner_self_eq_norm_sq]

/-- Symmetry of `E` transfers to `shiftedForm E J`. -/
theorem shiftedForm_symm {E : V →L[ℝ] V →L[ℝ] ℝ} (hsymm : ∀ u v : V, E u v = E v u)
    (J : V →L[ℝ] H) (u v : V) :
    shiftedForm E J u v = shiftedForm E J v u := by
  rw [shiftedForm_apply, shiftedForm_apply, hsymm u v, real_inner_comm]

/-- A continuous bilinear form `E` is **shift-coercive** relative to `J : V →L[ℝ] H` if the
unit-shifted form `E u u + ‖J u‖ ^ 2` dominates a positive multiple of `‖u‖ ^ 2`. -/
def IsFormShiftCoercive (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) : Prop :=
  ∃ α > 0, ∀ u : V, α * ‖u‖ ^ 2 ≤ E u u + ‖J u‖ ^ 2

/-- Definitional unfolding of `IsFormShiftCoercive`. -/
theorem isFormShiftCoercive_def (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) :
    IsFormShiftCoercive E J ↔ ∃ α > 0, ∀ u : V, α * ‖u‖ ^ 2 ≤ E u u + ‖J u‖ ^ 2 :=
  Iff.rfl

/-- Shift-coercivity of `(E, J)` is equivalent to coercivity of `shiftedForm E J`. -/
@[simp, grind =]
theorem isFormShiftCoercive_iff_isCoercive (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) :
    IsFormShiftCoercive E J ↔ IsCoercive (shiftedForm E J) := by
  constructor
  · rintro ⟨α, hα, hle⟩
    exact ⟨α, hα, fun u ↦ by rw [shiftedForm_self]; nlinarith [hle u]⟩
  · rintro ⟨α, hα, hle⟩
    exact ⟨α, hα, fun u ↦ by have hu := hle u; rw [shiftedForm_self] at hu; nlinarith⟩

/-- Extract `IsCoercive (shiftedForm E J)` from `IsFormShiftCoercive E J`. -/
theorem IsFormShiftCoercive.isCoercive {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (h : IsFormShiftCoercive E J) : IsCoercive (shiftedForm E J) :=
  (isFormShiftCoercive_iff_isCoercive E J).mp h

/-- Every coercive bilinear form `E` is automatically shift-coercive relative to any `J`. -/
theorem IsFormShiftCoercive.of_isCoercive {E : V →L[ℝ] V →L[ℝ] ℝ} (hE : IsCoercive E)
    (J : V →L[ℝ] H) : IsFormShiftCoercive E J := by
  obtain ⟨α, hα, hle⟩ := hE
  exact ⟨α, hα, fun u ↦ by nlinarith [hle u, sq_nonneg ‖J u‖]⟩

/-- Pulling back a shift-coercive pair `(E, J)` along a bounded-below continuous linear map
`ι : W →L[ℝ] V` preserves shift-coercivity. -/
theorem IsFormShiftCoercive.bilinearComp_of_lower_bound {W : Type*} [SeminormedAddCommGroup W]
    [NormedSpace ℝ W] {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (h : IsFormShiftCoercive E J) (ι : W →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hι : ∀ w : W, c * ‖w‖ ≤ ‖ι w‖) :
    IsFormShiftCoercive (E.bilinearComp ι ι) (J.comp ι) := by
  obtain ⟨α, hα, hle⟩ := h
  refine ⟨α * c ^ 2, by positivity, fun w ↦ ?_⟩
  have hsq : c ^ 2 * ‖w‖ ^ 2 ≤ ‖ι w‖ ^ 2 := by
    nlinarith [hι w, mul_nonneg hc.le (norm_nonneg w), norm_nonneg (ι w)]
  simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply]
  nlinarith [hle (ι w)]

/-- Restricting a shift-coercive pair `(E, J)` to any submodule `W ≤ V` preserves
shift-coercivity. -/
theorem IsFormShiftCoercive.restrict {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (h : IsFormShiftCoercive E J) (W : Submodule ℝ V) :
    IsFormShiftCoercive (E.bilinearComp W.subtypeL W.subtypeL) (J.comp W.subtypeL) :=
  h.bilinearComp_of_lower_bound W.subtypeL one_pos fun w ↦ by simp

/-- **Eigenproblem shift equivalence**: `u` solves the variational eigenproblem for `(E, J)` at
eigenvalue `lam` if and only if it solves it for `(shiftedForm E J, J)` at `lam + 1`. -/
theorem forall_apply_eq_smul_inner_iff_shiftedForm (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H)
    (lam : ℝ) (u : V) :
    (∀ v : V, E u v = lam * ⟪J u, J v⟫_ℝ) ↔
      ∀ v : V, shiftedForm E J u v = (lam + 1) * ⟪J u, J v⟫_ℝ := by
  constructor <;> intro h v
  · rw [shiftedForm_apply, h v]; ring
  · have hv := h v; rw [shiftedForm_apply] at hv; linarith

/-- For a symmetric nonnegative continuous bilinear form `E`, `E u u = 0` holds if and only if
`u ∈ LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ)`. -/
theorem apply_self_eq_zero_iff_mem_ker {E : V →L[ℝ] V →L[ℝ] ℝ}
    (hsymm : ∀ u v : V, E u v = E v u) (hnonneg : ∀ u : V, 0 ≤ E u u) (u : V) :
    E u u = 0 ↔ u ∈ LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ) := by
  constructor
  · intro hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    ext v
    rw [zero_apply]
    have hcs : E u v ^ 2 ≤ E u u * E v v :=
      E.toBilinForm.apply_sq_le_of_symm hnonneg ⟨hsymm⟩ u v
    rw [hu, zero_mul] at hcs
    exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  · intro hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
    rw [hu, zero_apply]

end ShiftedForm

section ShiftedFormNormed

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under shift-coercivity and nonnegativity of `E`, every variational eigenvalue is nonnegative
and every nonzero eigenfunction has nonzero `J`-image. -/
theorem nonneg_of_forall_apply_eq_smul_inner {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hcoerc : IsFormShiftCoercive E J) (hnonneg : ∀ w : V, 0 ≤ E w w) {lam : ℝ} {u : V}
    (hu : u ≠ 0) (heq : ∀ v : V, E u v = lam * ⟪J u, J v⟫_ℝ) :
    0 ≤ lam ∧ J u ≠ 0 := by
  have hshift := (forall_apply_eq_smul_inner_iff_shiftedForm E J lam u).mp heq
  have hB : IsCoercive (shiftedForm E J) := hcoerc.isCoercive
  have hJu : J u ≠ 0 := hB.apply_ne_zero_of_forall_apply_eq_smul_inner J hu hshift
  have hnorm_pos : 0 < ‖J u‖ ^ 2 := by
    have hBpos : 0 < shiftedForm E J u u := IsCoercive.apply_self_pos hB hu
    have hlam1 : 0 < lam + 1 := hB.pos_of_forall_apply_eq_smul_inner J hu hshift
    rw [hshift u, real_inner_self_eq_norm_sq] at hBpos
    exact pos_of_mul_pos_right hBpos hlam1.le
  have hEu : 0 ≤ lam * ‖J u‖ ^ 2 := by
    simpa only [heq u, real_inner_self_eq_norm_sq] using hnonneg u
  exact ⟨nonneg_of_mul_nonneg_left hEu hnorm_pos, hJu⟩

end ShiftedFormNormed

/-! ### Variational eigenvalue counting function -/

section CountingDef

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **variational eigenvalue counting function** `N(x; E, J)` at cutoff `x : ℝ`: the supremum
of `finrank ℝ W` over finite-dimensional subspaces `W ≤ V` satisfying `E u u ≤ x * ‖J u‖ ^ 2`. -/
def variationalEigenCount (x : ℝ) (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) : ℕ :=
  sSup {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
    ∀ u ∈ W, E u u ≤ x * ‖J u‖ ^ 2}

/-- Definitional formula for `variationalEigenCount`. -/
theorem variationalEigenCount_def (x : ℝ) (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) :
    variationalEigenCount x E J =
      sSup {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
        ∀ u ∈ W, E u u ≤ x * ‖J u‖ ^ 2} := by
  rfl

/-- `0` always belongs to the dimension set defining `variationalEigenCount`, witnessed by `⊥`. -/
theorem zero_mem_variationalEigenCount_set (x : ℝ) (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) :
    0 ∈ {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
      ∀ u ∈ W, E u u ≤ x * ‖J u‖ ^ 2} :=
  ⟨⊥, inferInstance, finrank_bot ℝ V, fun u hu ↦ by
    rw [(Submodule.mem_bot ℝ).mp hu]; simp⟩

/-- Any finite-dimensional subspace on which `E u u ≤ x * ‖J u‖ ^ 2` gives a lower bound on
`variationalEigenCount x E J`, provided the dimension set is bounded above. -/
theorem finrank_le_variationalEigenCount {x : ℝ} {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hbdd : BddAbove {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
      ∀ u ∈ W, E u u ≤ x * ‖J u‖ ^ 2})
    {W : Submodule ℝ V} [Module.Finite ℝ W] (hW : ∀ u ∈ W, E u u ≤ x * ‖J u‖ ^ 2) :
    Module.finrank ℝ W ≤ variationalEigenCount x E J :=
  le_csSup hbdd ⟨W, inferInstance, rfl, hW⟩

/-- Upper-bound characterization of `variationalEigenCount x E J ≤ N`. -/
theorem variationalEigenCount_le_iff {x : ℝ} {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hbdd : BddAbove {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
      ∀ u ∈ W, E u u ≤ x * ‖J u‖ ^ 2}) {N : ℕ} :
    variationalEigenCount x E J ≤ N ↔
      ∀ W : Submodule ℝ V, Module.Finite ℝ W → (∀ u ∈ W, E u u ≤ x * ‖J u‖ ^ 2) →
        Module.finrank ℝ W ≤ N :=
  ⟨fun hN _ _ hW ↦ (finrank_le_variationalEigenCount hbdd hW).trans hN, fun h ↦
    csSup_le ⟨0, zero_mem_variationalEigenCount_set x E J⟩ fun _ ⟨W, hfin, hd, hW⟩ ↦
      hd ▸ h W hfin hW⟩

/-- Monotonicity of `variationalEigenCount` in the spectral threshold `x`. -/
theorem variationalEigenCount_mono {x y : ℝ} (hxy : x ≤ y)
    {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hbdd : BddAbove {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
      ∀ u ∈ W, E u u ≤ y * ‖J u‖ ^ 2}) :
    variationalEigenCount x E J ≤ variationalEigenCount y E J :=
  csSup_le_csSup hbdd ⟨0, zero_mem_variationalEigenCount_set x E J⟩
    fun _ ⟨W, hfin, hd, hW⟩ ↦
      ⟨W, hfin, hd, fun u hu ↦ (hW u hu).trans (mul_le_mul_of_nonneg_right hxy (sq_nonneg _))⟩

/-- Monotonicity of `variationalEigenCount` in the quadratic form: a larger form has a smaller
counting function. -/
theorem variationalEigenCount_le_of_form_le {x : ℝ} {E₁ E₂ : V →L[ℝ] V →L[ℝ] ℝ}
    {J : V →L[ℝ] H} (hle : ∀ u : V, E₁ u u ≤ E₂ u u)
    (hbdd : BddAbove {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
      ∀ u ∈ W, E₁ u u ≤ x * ‖J u‖ ^ 2}) :
    variationalEigenCount x E₂ J ≤ variationalEigenCount x E₁ J :=
  csSup_le_csSup hbdd ⟨0, zero_mem_variationalEigenCount_set x E₂ J⟩
    fun _ ⟨W, hfin, hd, hW⟩ ↦ ⟨W, hfin, hd, fun u hu ↦ (hle u).trans (hW u hu)⟩

/-- Homogeneous rescaling of `variationalEigenCount`: scaling `E` by `a > 0` and `J` by `b ≠ 0`
rescales the spectral cutoff by `a⁻¹ * b ^ 2`. -/
theorem variationalEigenCount_smul {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (x : ℝ)
    (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) :
    variationalEigenCount x (a • E) (b • J) = variationalEigenCount (a⁻¹ * b ^ 2 * x) E J := by
  have hiff (u : V) : (a • E) u u ≤ x * ‖(b • J) u‖ ^ 2 ↔
      E u u ≤ (a⁻¹ * b ^ 2 * x) * ‖J u‖ ^ 2 := by
    simp only [smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    constructor <;> intro h
    · have h1 := mul_le_mul_of_nonneg_left h (inv_pos.mpr ha).le
      rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at h1
      linarith
    · have h1 := mul_le_mul_of_nonneg_left h ha.le
      have h2 : a * (a⁻¹ * b ^ 2 * x * ‖J u‖ ^ 2) = x * (b ^ 2 * ‖J u‖ ^ 2) := by
        field_simp [ha.ne']
      linarith
  simp only [variationalEigenCount_def, hiff]

/-- Homogeneous rescaling in resistance-form coordinates `E' = r⁻¹ • E`, `J' = √μ₀ • J`. -/
theorem variationalEigenCount_inv_smul_sqrt_smul {r μ₀ : ℝ} (hr : 0 < r) (hμ₀ : 0 < μ₀)
    (x : ℝ) (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) :
    variationalEigenCount x (r⁻¹ • E) (Real.sqrt μ₀ • J) =
      variationalEigenCount (r * μ₀ * x) E J := by
  rw [variationalEigenCount_smul (inv_pos.mpr hr) (Real.sqrt_pos.mpr hμ₀).ne',
    inv_inv, Real.sq_sqrt hμ₀.le]

end CountingDef

section CountingNeg

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a shift-coercive nonnegative form, `variationalEigenCount x E J = 0` whenever `x < 0`. -/
theorem variationalEigenCount_eq_zero_of_lt_zero {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hcoerc : IsFormShiftCoercive E J) (hnonneg : ∀ u : V, 0 ≤ E u u) {x : ℝ} (hx : x < 0) :
    variationalEigenCount x E J = 0 := by
  have hset : {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
      ∀ u ∈ W, E u u ≤ x * ‖J u‖ ^ 2} = {0} := by
    ext d
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ zero_mem_variationalEigenCount_set x E J⟩
    rintro ⟨W, _, rfl, hW⟩
    have hbot : W = ⊥ := (Submodule.eq_bot_iff W).mpr fun u hu ↦ by
      have h3 : x * ‖J u‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.le (sq_nonneg _)
      have hEu : E u u = 0 := le_antisymm ((hW u hu).trans h3) (hnonneg u)
      have hJu : ‖J u‖ ^ 2 = 0 := by nlinarith [hW u hu]
      obtain ⟨α, hα, hαle⟩ := hcoerc
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [hαle u, sq_nonneg ‖u‖]))
    rw [hbot, finrank_bot]
  rw [variationalEigenCount_def, hset, csSup_singleton]

end CountingNeg

/-! ### Spectral decomposition and Courant--Fischer counting identity -/

section SpectralAux

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Corestriction of `J : V →L[ℝ] H` to the closed subspace `closure (range J) ≤ H`. -/
private def rangeClosureMap (J : V →L[ℝ] H) :
    V →L[ℝ] (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure :=
  J.codRestrict (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure fun v ↦
    Submodule.le_topologicalClosure _ ⟨v, rfl⟩

private lemma rangeClosureMap_apply (J : V →L[ℝ] H) (v : V) :
    ((rangeClosureMap J v : (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure) : H) = J v :=
  rfl

private lemma inner_rangeClosureMap (J : V →L[ℝ] H) (u v : V) :
    ⟪rangeClosureMap J u, rangeClosureMap J v⟫_ℝ = ⟪J u, J v⟫_ℝ :=
  rfl

private lemma norm_rangeClosureMap (J : V →L[ℝ] H) (u : V) :
    ‖rangeClosureMap J u‖ = ‖J u‖ :=
  rfl

private lemma denseRange_rangeClosureMap (J : V →L[ℝ] H) :
    DenseRange (rangeClosureMap J) := by
  intro ⟨y, hy⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hy' : y ∈ closure (Set.range J) := by
    change y ∈ closure ((LinearMap.range (J : V →ₗ[ℝ] H) : Set H)) at hy
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hy
  obtain ⟨z, ⟨v, rfl⟩, hvz⟩ := Metric.mem_closure_iff.mp hy' ε hε
  exact ⟨rangeClosureMap J v, ⟨v, rfl⟩, by simpa [Subtype.dist_eq, rangeClosureMap_apply] using hvz⟩

/-- Any orthonormal family of variational eigenfunctions of a shift-coercive compact pair has
finite sublevel sets (`Northcott`). -/
theorem northcott_of_variationalEigenbasis [CompleteSpace V] {ι : Type*}
    {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hcoerc : IsFormShiftCoercive E J) (hnonneg : ∀ w : V, 0 ≤ E w w)
    (hJ : IsCompactOperator J) {lam : ι → ℝ} {u : ι → V}
    (horth : Orthonormal ℝ (fun i : ι ↦ J (u i)))
    (heig : ∀ (i : ι) (v : V), E (u i) v = lam i * ⟪J (u i), J v⟫_ℝ) :
    Northcott lam := by
  have hB : IsCoercive (shiftedForm E J) := hcoerc.isCoercive
  let S : H →L[ℝ] H := hB.formSolutionOperator J
  have hScpt : IsCompactOperator S := hB.isCompactOperator_formSolutionOperator hJ
  have hlam_nn (i : ι) : 0 ≤ lam i := by
    have h1 := hnonneg (u i)
    rwa [heig i (u i), real_inner_self_eq_norm_sq, horth.1 i, one_pow, mul_one] at h1
  have hS_eig (i : ι) : S (J (u i)) = (lam i + 1)⁻¹ • J (u i) := by
    have hpos : 0 < lam i + 1 := by linarith [hlam_nn i]
    have hsol : (lam i + 1)⁻¹ • u i = hB.formSolutionMap J (J (u i)) := by
      refine hB.eq_formSolutionMap J fun v ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul,
        (forall_apply_eq_smul_inner_iff_shiftedForm E J (lam i) (u i)).mp (heig i) v,
        ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    rw [show S (J (u i)) = J (hB.formSolutionMap J (J (u i))) from
      hB.formSolutionOperator_apply J (J (u i)), ← hsol, map_smul]
  refine ⟨fun x ↦ ?_⟩
  let δ : ℝ := (max x 0 + 1)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by linarith [le_max_right x 0])
  refine (hScpt.finite_setOf_le_norm_of_orthonormal horth hS_eig hδ).subset fun i hi ↦ ?_
  change δ ≤ ‖(lam i + 1)⁻¹‖
  have hpos : 0 < lam i + 1 := by linarith [hlam_nn i]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact inv_anti₀ hpos (by linarith [le_max_left x 0, show lam i ≤ x from hi])

/-- At cutoff `0`, `variationalEigenCount 0 E J` equals the (finite) dimension of
`LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ)`. -/
theorem variationalEigenCount_zero_eq_finrank_ker [CompleteSpace V] {E : V →L[ℝ] V →L[ℝ] ℝ}
    {J : V →L[ℝ] H} (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J) :
    FiniteDimensional ℝ (LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ)) ∧
      variationalEigenCount 0 E J =
        Module.finrank ℝ (LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ)) := by
  obtain ⟨α, hα, hle⟩ := hcoerc
  have hker_fin : FiniteDimensional ℝ (LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ)) :=
    hJ.finiteDimensional_ker_of_garding (β := 1) hα (fun w ↦ by simpa using hle w)
  refine ⟨hker_fin, ?_⟩
  have hgreat : IsGreatest {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, E u u ≤ 0 * ‖J u‖ ^ 2}
      (Module.finrank ℝ (LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ))) := by
    refine ⟨⟨LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ), hker_fin, rfl, fun u hu ↦ ?_⟩, ?_⟩
    · rw [zero_mul, (apply_self_eq_zero_iff_mem_ker hsymm hnonneg u).mpr hu]
    · rintro d ⟨W, _, rfl, hW⟩
      refine Submodule.finrank_mono fun u hu ↦ ?_
      rw [← apply_self_eq_zero_iff_mem_ker hsymm hnonneg]
      exact le_antisymm (by simpa using hW u hu) (hnonneg u)
  exact hgreat.csSup_eq

end SpectralAux

section SpectralTheory

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace V] in
private lemma isCompactOperator_rangeClosureMap {J : V →L[ℝ] H} (hJ : IsCompactOperator J) :
    IsCompactOperator (rangeClosureMap J) := by
  let S := (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure
  have hcomp : IsCompactOperator (S.orthogonalProjectionOnto.comp J) :=
    hJ.clm_comp S.orthogonalProjectionOnto
  have heq : S.orthogonalProjectionOnto.comp J = rangeClosureMap J := by
    ext v
    have hv : J v ∈ S := Submodule.le_topologicalClosure _ ⟨v, rfl⟩
    change (S.orthogonalProjectionOnto (J v) : H) = J v
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨J v, hv⟩)
  rwa [heq] at hcomp

/-- Core spectral lower bound: if `w ≠ 0` has `J' w` orthogonal to all eigenmodes with
eigenvalue `≤ x`, then `x * ‖J' w‖ ^ 2 < E w w`. -/
private lemma lt_of_orthogonal_low_modes {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] {ι : Type*}
    {E : V →L[ℝ] V →L[ℝ] ℝ} {J' : V →L[ℝ] H'}
    (hcoerc : IsFormShiftCoercive E J') (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a)
    (b : HilbertBasis ι ℝ H') {lam : ι → ℝ} {u : ι → V}
    (hJu : ∀ i, J' (u i) = b i)
    (heig : ∀ (i : ι) (v : V), E (u i) v = lam i * ⟪J' (u i), J' v⟫_ℝ)
    {x : ℝ} {w : V} (hw : w ≠ 0)
    (horth : ∀ i : ι, lam i ≤ x → ⟪b i, J' w⟫_ℝ = 0) :
    x * ‖J' w‖ ^ 2 < E w w := by
  have hB : IsCoercive (shiftedForm E J') := hcoerc.isCoercive
  have hBw_pos : 0 < shiftedForm E J' w w := IsCoercive.apply_self_pos hB hw
  by_cases hJw0 : J' w = 0
  · rw [hJw0, norm_zero, sq, mul_zero, mul_zero]
    rw [shiftedForm_self, hJw0, norm_zero, sq, mul_zero, add_zero] at hBw_pos
    exact hBw_pos
  by_cases hx1 : x + 1 ≤ 0
  · have hnorm_pos : 0 < ‖J' w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hJw0) 2
    rw [shiftedForm_self] at hBw_pos
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hx1 hnorm_pos.le]
  push Not at hx1
  have hlam_nn (i : ι) : 0 ≤ lam i := by
    have h1 := hnonneg (u i)
    rwa [heig i (u i), hJu i, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at h1
  let S' : H' →L[ℝ] H' := hB.formSolutionOperator J'
  have hS'_diag (i : ι) : S' (b i) = (lam i + 1)⁻¹ • b i := by
    have hpos : 0 < lam i + 1 := by linarith [hlam_nn i]
    have hsol : (lam i + 1)⁻¹ • u i = hB.formSolutionMap J' (b i) := by
      refine hB.eq_formSolutionMap J' fun v ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul,
        (forall_apply_eq_smul_inner_iff_shiftedForm E J' (lam i) (u i)).mp (heig i) v,
        hJu i, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    rw [show S' (b i) = J' (hB.formSolutionMap J' (b i)) from
        hB.formSolutionOperator_apply J' (b i),
      ← hsol, map_smul, hJu i]
  have hsum_inner : HasSum (fun i : ι ↦ (lam i + 1)⁻¹ * ⟪b i, J' w⟫_ℝ ^ 2)
      ⟪J' w, S' (J' w)⟫_ℝ := by
    have h1 := (innerSL ℝ (J' w)).hasSum
      (S'.hasSum_smul_repr_of_apply_eq_smul b (fun i ↦ (lam i + 1)⁻¹) hS'_diag (J' w))
    refine h1.congr_fun fun i ↦ ?_
    simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply, real_inner_comm (J' w)]
    ring
  have hsum_norm : HasSum (fun i : ι ↦ ⟪b i, J' w⟫_ℝ ^ 2) (‖J' w‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.hasSum_norm_inner_sq (J' w)
  have hsum_scaled : HasSum (fun i : ι ↦ (x + 1)⁻¹ * ⟪b i, J' w⟫_ℝ ^ 2)
      ((x + 1)⁻¹ * ‖J' w‖ ^ 2) :=
    hsum_norm.mul_left (x + 1)⁻¹
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, ⟪b i₀, J' w⟫_ℝ ≠ 0 := by
    by_contra! hall
    apply hJw0
    apply b.repr.injective
    ext i
    rw [b.repr_apply_apply, map_zero, FunLike.coe_zero, Pi.zero_apply, hall i]
  have hi₀_gt : x < lam i₀ := lt_of_not_ge fun hle ↦ hi₀ (horth i₀ hle)
  have hterm_le (i : ι) :
      (lam i + 1)⁻¹ * ⟪b i, J' w⟫_ℝ ^ 2 ≤ (x + 1)⁻¹ * ⟪b i, J' w⟫_ℝ ^ 2 := by
    by_cases hle : lam i ≤ x
    · rw [horth i hle, sq, mul_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ hx1 (by linarith)) (sq_nonneg _)
  have hstrict : ⟪J' w, S' (J' w)⟫_ℝ < (x + 1)⁻¹ * ‖J' w‖ ^ 2 := by
    rw [← hsum_inner.tsum_eq, ← hsum_scaled.tsum_eq]
    exact hsum_inner.summable.tsum_lt_tsum (i := i₀) hterm_le
      (mul_lt_mul_of_pos_right (inv_strictAnti₀ hx1 (by linarith)) (sq_pos_of_ne_zero hi₀))
      hsum_scaled.summable
  let z : V := hB.formSolutionMap J' (J' w)
  have hzw : shiftedForm E J' z w = ‖J' w‖ ^ 2 := by
    rw [show shiftedForm E J' z w = ⟪J' w, J' w⟫_ℝ from hB.apply_formSolutionMap J' (J' w) w,
      real_inner_self_eq_norm_sq]
  have hcs : shiftedForm E J' z w ^ 2 ≤ shiftedForm E J' z z * shiftedForm E J' w w :=
    (shiftedForm E J').toBilinForm.apply_sq_le_of_symm hB.apply_self_nonneg
      ⟨shiftedForm_symm hsymm J'⟩ z w
  rw [hzw, (hB.inner_formSolutionOperator_self J' (J' w)).symm] at hcs
  have hnorm_pos : 0 < ‖J' w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hJw0) 2
  have hdiv_lt : ‖J' w‖ ^ 2 < (x + 1)⁻¹ * shiftedForm E J' w w := by
    refine lt_of_mul_lt_mul_right (a := ‖J' w‖ ^ 2) ?_ hnorm_pos.le
    calc ‖J' w‖ ^ 2 * ‖J' w‖ ^ 2 = (‖J' w‖ ^ 2) ^ 2 := by ring
      _ < ((x + 1)⁻¹ * ‖J' w‖ ^ 2) * shiftedForm E J' w w :=
          hcs.trans_lt (mul_lt_mul_of_pos_right hstrict hBw_pos)
      _ = ((x + 1)⁻¹ * shiftedForm E J' w w) * ‖J' w‖ ^ 2 := by ring
  have hB_gt : (x + 1) * ‖J' w‖ ^ 2 < shiftedForm E J' w w := by
    have h1 := mul_lt_mul_of_pos_left hdiv_lt hx1
    rwa [← mul_assoc, mul_inv_cancel₀ hx1.ne', one_mul] at h1
  rw [shiftedForm_self] at hB_gt
  linarith

omit [CompleteSpace H] in
/-- Core Courant--Fischer identity for any Hilbert basis `b` of `H'` (with `J' : V →L[ℝ] H'`
preserving norms) consisting of variational eigenfunctions of `(E, J)`. -/
private lemma isGreatest_variationalEigenCount_of_eigenbasis_aux
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {ι : Type*} {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} {J' : V →L[ℝ] H'}
    (hnorm : ∀ v : V, ‖J' v‖ = ‖J v‖)
    (hcoerc : IsFormShiftCoercive E J') (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ' : IsCompactOperator J')
    (b : HilbertBasis ι ℝ H') {lam : ι → ℝ} {u : ι → V}
    (hJu : ∀ i, J' (u i) = b i)
    (heig : ∀ (i : ι) (v : V), E (u i) v = lam i * ⟪J' (u i), J' v⟫_ℝ) (x : ℝ) :
    IsGreatest {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
      ∀ w ∈ W, E w w ≤ x * ‖J w‖ ^ 2} {i : ι | lam i ≤ x}.ncard := by
  classical
  have hnorth : Northcott lam := northcott_of_variationalEigenbasis hcoerc hnonneg hJ'
    (by convert b.orthonormal using 1; funext i; exact hJu i) heig
  have hFfin : {i : ι | lam i ≤ x}.Finite := hnorth.finite_le x
  let F : Finset ι := hFfin.toFinset
  have hFcard : F.card = {i : ι | lam i ≤ x}.ncard :=
    (Set.ncard_eq_toFinset_card {i : ι | lam i ≤ x} hFfin).symm
  constructor
  · let W₀ : Submodule ℝ V := Submodule.span ℝ (Set.range (fun i : F ↦ u i.val))
    have hli : LinearIndependent ℝ (fun i : F ↦ u i.val) := by
      refine LinearIndependent.of_comp J'.toLinearMap ?_
      simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, hJu] using
        b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
    refine ⟨W₀, FiniteDimensional.span_of_finite ℝ (Set.finite_range _),
      by rw [finrank_span_eq_card hli, Fintype.card_coe, hFcard], fun w hw ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    have hEw : E (∑ i : F, c i • u i.val) (∑ j : F, c j • u j.val) =
        ∑ i : F, lam i.val * c i ^ 2 := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [heig j.val (u i.val), hJu j.val, hJu i.val, b.orthonormal.2
            (Subtype.coe_ne_coe.mpr hji),
          mul_zero, mul_zero]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      rw [heig i.val (u i.val), hJu i.val, real_inner_self_eq_norm_sq, b.orthonormal.1 i.val]
      ring
    have hJw : ‖J (∑ i : F, c i • u i.val)‖ ^ 2 = ∑ i : F, c i ^ 2 := by
      rw [← hnorm, ← real_inner_self_eq_norm_sq]
      simp only [map_sum, map_smul, hJu, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [b.orthonormal.2 (Subtype.coe_ne_coe.mpr hji), mul_zero])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i.val]
      ring
    rw [hEw, hJw, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hFfin.mem_toFinset.mp i.property) (sq_nonneg _)
  · rintro d ⟨W, _hWfin, rfl, hW⟩
    by_contra hlt
    push Not at hlt
    let φ : W →ₗ[ℝ] (F → ℝ) :=
      { toFun := fun w i ↦ ⟪b i.val, J' w.val⟫_ℝ
        map_add' := fun _ _ ↦ by ext i; simp [map_add, inner_add_right]
        map_smul' := fun _ _ ↦ by ext i; simp [map_smul, inner_smul_right] }
    have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      rw [Module.finrank_pi_fintype] at hle
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        smul_eq_mul, mul_one] at hle
      omega
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have horth : ∀ i : ι, lam i ≤ x → ⟪b i, J' w.val⟫_ℝ = 0 := fun i hi ↦ by
      simpa [φ] using congrFun (LinearMap.mem_ker.mp hw_ker) ⟨i, hFfin.mem_toFinset.mpr hi⟩
    have hstrict := lt_of_orthogonal_low_modes hcoerc hsymm hnonneg b hJu heig
      (fun h ↦ hw_ne (Subtype.ext h)) horth
    rw [hnorm] at hstrict
    linarith [hW w.val w.property]

/-- **Spectral theorem and Courant--Fischer counting identity** for a shift-coercive symmetric
nonnegative continuous bilinear form `E` paired with a compact map `J : V →L[ℝ] H` (without
requiring `J` to be injective or have dense range). -/
theorem exists_hilbertBasis_variationalEigenvalues {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J) :
    ∃ (s : Set (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure)
      (b : HilbertBasis s ℝ (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure)
      (lam : s → ℝ) (u : s → V),
      ⇑b = ((↑) : s → (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure) ∧
      (∀ i : s, 0 ≤ lam i) ∧ (∀ i : s, u i ≠ 0) ∧
      (∀ i : s, J (u i) = ((i : (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure) : H)) ∧
      (∀ (i : s) (v : V), E (u i) v = lam i * ⟪J (u i), J v⟫_ℝ) ∧
      Northcott lam ∧
      ∀ x : ℝ, variationalEigenCount x E J = {i : s | lam i ≤ x}.ncard := by
  let J' := rangeClosureMap J
  have hcoerc' : IsFormShiftCoercive E J' := by
    obtain ⟨α, hα, hle⟩ := hcoerc
    exact ⟨α, hα, fun v ↦ by simpa only [J', norm_rangeClosureMap] using hle v⟩
  obtain ⟨s, b, κ, u, hb, -, hune, hJu', heigB, -⟩ :=
    hcoerc'.isCoercive.exists_hilbertBasis_forall_apply_eq_smul_inner
      (isCompactOperator_rangeClosureMap hJ) (denseRange_rangeClosureMap J)
      (shiftedForm_symm hsymm J')
  let lam : s → ℝ := fun i ↦ κ i - 1
  have heig' (i : s) (v : V) : E (u i) v = lam i * ⟪J' (u i), J' v⟫_ℝ :=
    (forall_apply_eq_smul_inner_iff_shiftedForm E J' (lam i) (u i)).mpr (by
      simpa only [lam, sub_add_cancel] using heigB i) v
  have hJu (i : s) : J (u i) = ((i : (LinearMap.range (J : V →ₗ[ℝ] H)).topologicalClosure) : H) :=
    congrArg Subtype.val (hJu' i)
  have heig (i : s) (v : V) : E (u i) v = lam i * ⟪J (u i), J v⟫_ℝ := by
    simpa only [J', inner_rangeClosureMap] using heig' i v
  have hJu'_b (i : s) : J' (u i) = b i := by rw [hJu' i, hb]
  have hnorth : Northcott lam :=
    northcott_of_variationalEigenbasis hcoerc' hnonneg (isCompactOperator_rangeClosureMap hJ)
      (by convert b.orthonormal using 1; funext i; exact hJu'_b i) heig'
  refine ⟨s, b, lam, u, hb,
    fun i ↦ (nonneg_of_forall_apply_eq_smul_inner hcoerc hnonneg (hune i) (heig i)).1,
    hune, hJu, heig, hnorth, fun x ↦ ?_⟩
  exact (isGreatest_variationalEigenCount_of_eigenbasis_aux (norm_rangeClosureMap J)
    hcoerc' hsymm hnonneg (isCompactOperator_rangeClosureMap hJ) b hJu'_b heig' x).csSup_eq

/-- `variationalEigenCount x E J` is attained as the maximum dimension of a qualifying
finite-dimensional subspace under shift-coercivity, symmetry, nonnegativity, and compactness. -/
theorem isGreatest_variationalEigenCount {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J) (x : ℝ) :
    IsGreatest {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
      ∀ w ∈ W, E w w ≤ x * ‖J w‖ ^ 2} (variationalEigenCount x E J) := by
  obtain ⟨s, b, lam, u, hb, -, -, hJu, heig, -, hcount⟩ :=
    exists_hilbertBasis_variationalEigenvalues hcoerc hsymm hnonneg hJ
  have hcoerc' : IsFormShiftCoercive E (rangeClosureMap J) := by
    obtain ⟨α, hα, hle⟩ := hcoerc
    exact ⟨α, hα, fun v ↦ by simpa only [norm_rangeClosureMap] using hle v⟩
  rw [hcount x]
  exact isGreatest_variationalEigenCount_of_eigenbasis_aux (norm_rangeClosureMap J) hcoerc' hsymm
    hnonneg (isCompactOperator_rangeClosureMap hJ) b
    (fun i ↦ Subtype.ext (by rw [rangeClosureMap_apply, hJu i, hb]))
    (fun i v ↦ by simpa only [inner_rangeClosureMap] using heig i v) x

/-- Under shift-coercivity, symmetry, nonnegativity, and compactness of `J`, the dimension set
defining `variationalEigenCount x E J` is bounded above. -/
theorem bddAbove_variationalEigenCount_set {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J) (x : ℝ) :
    BddAbove {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
      ∀ w ∈ W, E w w ≤ x * ‖J w‖ ^ 2} :=
  (isGreatest_variationalEigenCount hcoerc hsymm hnonneg hJ x).bddAbove

omit [CompleteSpace H] in
/-- **Courant--Fischer spectral counting identity** for any given Hilbert basis
`b : HilbertBasis ι ℝ H` of variational eigenfunctions of `(E, J)`. -/
theorem variationalEigenCount_eq_ncard_of_eigenbasis {ι : Type*} {E : V →L[ℝ] V →L[ℝ] ℝ}
    {J : V →L[ℝ] H} (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J)
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {u : ι → V}
    (hJu : ∀ i, J (u i) = b i)
    (heig : ∀ (i : ι) (v : V), E (u i) v = lam i * ⟪J (u i), J v⟫_ℝ) (x : ℝ) :
    variationalEigenCount x E J = {i : ι | lam i ≤ x}.ncard :=
  (isGreatest_variationalEigenCount_of_eigenbasis_aux (fun _ ↦ rfl) hcoerc hsymm hnonneg hJ b
    hJu heig x).csSup_eq

omit [CompleteSpace H] in
/-- Bridge identifying `variationalEigenCount x E J` with
`PaperLib.Northcott.countingFunction lam x` for any Hilbert basis of variational
eigenfunctions. -/
theorem variationalEigenCount_eq_countingFunction_of_eigenbasis {ι : Type*}
    {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J)
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} [Northcott lam] {u : ι → V}
    (hJu : ∀ i, J (u i) = b i)
    (heig : ∀ (i : ι) (v : V), E (u i) v = lam i * ⟪J (u i), J v⟫_ℝ) (x : ℝ) :
    variationalEigenCount x E J = PaperLib.Northcott.countingFunction lam x := by
  rw [variationalEigenCount_eq_ncard_of_eigenbasis hcoerc hsymm hnonneg hJ b hJu heig x,
    PaperLib.Northcott.countingFunction_eq_ncard]

/-- Spectral theorem directly on `H` when `J : V →L[ℝ] H` has dense range. -/
theorem exists_hilbertBasis_variationalEigenvalues_of_denseRange {E : V →L[ℝ] V →L[ℝ] ℝ}
    {J : V →L[ℝ] H} (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J) (hJdense : DenseRange J) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (lam : s → ℝ) (u : s → V),
      ⇑b = ((↑) : s → H) ∧ (∀ i : s, 0 ≤ lam i) ∧ (∀ i : s, u i ≠ 0) ∧
      (∀ i : s, J (u i) = (i : H)) ∧
      (∀ (i : s) (v : V), E (u i) v = lam i * ⟪J (u i), J v⟫_ℝ) ∧
      Northcott lam ∧
      ∀ x : ℝ, variationalEigenCount x E J = {i : s | lam i ≤ x}.ncard := by
  obtain ⟨s, b, κ, u, hb, -, hune, hJu, heigB, -⟩ :=
    hcoerc.isCoercive.exists_hilbertBasis_forall_apply_eq_smul_inner hJ hJdense
      (shiftedForm_symm hsymm J)
  let lam : s → ℝ := fun i ↦ κ i - 1
  have heig (i : s) (v : V) : E (u i) v = lam i * ⟪J (u i), J v⟫_ℝ :=
    (forall_apply_eq_smul_inner_iff_shiftedForm E J (lam i) (u i)).mpr (by
      simpa only [lam, sub_add_cancel] using heigB i) v
  have hJu_b (i : s) : J (u i) = b i := by rw [hJu i, hb]
  refine ⟨s, b, lam, u, hb,
    fun i ↦ (nonneg_of_forall_apply_eq_smul_inner hcoerc hnonneg (hune i) (heig i)).1,
    hune, hJu, heig,
    northcott_of_variationalEigenbasis hcoerc hnonneg hJ
      (by convert b.orthonormal using 1; funext i; exact hJu_b i) heig,
    fun x ↦ variationalEigenCount_eq_ncard_of_eigenbasis hcoerc hsymm hnonneg hJ b hJu_b heig x⟩

/-- When `J : V →L[ℝ] H` has dense range into an infinite-dimensional Hilbert space `H`, the
variational eigenfunctions form a `HilbertBasis ℕ ℝ H` with a nondecreasing sequence of
nonnegative eigenvalues `lam : ℕ → ℝ` tending to `+∞`, matching `HilbertBasis.eigenvalueCount`. -/
theorem exists_nat_hilbertBasis_variationalEigenvalues_of_infinite {E : V →L[ℝ] V →L[ℝ] ℝ}
    {J : V →L[ℝ] H} (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J) (hJdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ (b : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (u : ℕ → V),
      Monotone lam ∧ Tendsto lam atTop atTop ∧ (∀ n, 0 ≤ lam n) ∧ (∀ n, u n ≠ 0) ∧
      (∀ n, J (u n) = b n) ∧
      (∀ (n : ℕ) (v : V), E (u n) v = lam n * ⟪J (u n), J v⟫_ℝ) ∧
      ∀ x : ℝ, variationalEigenCount x E J = HilbertBasis.eigenvalueCount lam x := by
  obtain ⟨s, b₀, lam₀, u₀, hb₀, hlam₀_nn, hu₀_ne, hJu₀, heig₀, hnorth₀, -⟩ :=
    exists_hilbertBasis_variationalEigenvalues_of_denseRange hcoerc hsymm hnonneg hJ hJdense
  have hs_inf : Infinite s := by
    by_contra hfin
    have : Finite s := not_infinite_iff_finite.mp hfin
    have : Fintype s := Fintype.ofFinite s
    exact hinf (Module.Finite.of_basis b₀.toOrthonormalBasis.toBasis)
  obtain ⟨e, he_mono⟩ :=
    TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le lam₀ hnorth₀.finite_le
  have he_tend : Tendsto (lam₀ ∘ e) atTop atTop :=
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le hnorth₀.finite_le e.injective
  have horth_e : Orthonormal ℝ (b₀ ∘ e) := b₀.orthonormal.comp e e.injective
  have hspan_e : (Submodule.span ℝ (Set.range (b₀ ∘ e)))ᗮ = ⊥ := by
    refine le_antisymm (fun x hx ↦ (Submodule.mem_bot ℝ).mpr ?_) bot_le
    apply b₀.repr.injective
    ext i
    rw [b₀.repr_apply_apply, map_zero, FunLike.coe_zero, Pi.zero_apply, real_inner_comm]
    exact (Submodule.mem_orthogonal' _ x).mp hx (b₀ i)
      (Submodule.subset_span ⟨e.symm i, by simp⟩)
  let b : HilbertBasis ℕ ℝ H := HilbertBasis.mkOfOrthogonalEqBot horth_e hspan_e
  have hJu (n : ℕ) : J (u₀ (e n)) = b n := by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot, Function.comp_apply, hb₀, hJu₀]
  refine ⟨b, lam₀ ∘ e, u₀ ∘ e, he_mono, he_tend, fun n ↦ hlam₀_nn (e n),
    fun n ↦ hu₀_ne (e n), hJu, fun n v ↦ heig₀ (e n) v, fun x ↦ ?_⟩
  rw [HilbertBasis.eigenvalueCount_def]
  exact variationalEigenCount_eq_ncard_of_eigenbasis hcoerc hsymm hnonneg hJ b hJu
    (fun n v ↦ heig₀ (e n) v) x

end SpectralTheory

/-! ### Dirichlet--Neumann bracketing and finite-codimension shifts -/

section Bracketing

variable {W V H : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pulling back along an injective continuous linear map preserves upper boundedness of the
variational dimension set. -/
theorem bddAbove_variationalEigenCount_set_comp {x : ℝ} {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    {ι : W →L[ℝ] V} (hι : Function.Injective ι)
    (hbdd : BddAbove {d : ℕ | ∃ S : Submodule ℝ V, Module.Finite ℝ S ∧ Module.finrank ℝ S = d ∧
      ∀ u ∈ S, E u u ≤ x * ‖J u‖ ^ 2}) :
    BddAbove {d : ℕ | ∃ S : Submodule ℝ W, Module.Finite ℝ S ∧ Module.finrank ℝ S = d ∧
      ∀ w ∈ S, (E.bilinearComp ι ι) w w ≤ x * ‖(J.comp ι) w‖ ^ 2} := by
  refine hbdd.mono ?_
  rintro d ⟨S, _, rfl, hS⟩
  refine ⟨S.map ι.toLinearMap, Module.Finite.map S ι.toLinearMap,
    (Submodule.equivMapOfInjective ι.toLinearMap hι S).finrank_eq.symm, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hS w hw

/-- **Variational bracketing along a continuous linear injection**: pulling back `(E, J)` along
an injective `ι : W →L[ℝ] V` can only decrease `variationalEigenCount`. -/
theorem variationalEigenCount_comp_le {x : ℝ} {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    {ι : W →L[ℝ] V} (hι : Function.Injective ι)
    (hbdd : BddAbove {d : ℕ | ∃ S : Submodule ℝ V, Module.Finite ℝ S ∧ Module.finrank ℝ S = d ∧
      ∀ u ∈ S, E u u ≤ x * ‖J u‖ ^ 2}) :
    variationalEigenCount x (E.bilinearComp ι ι) (J.comp ι) ≤ variationalEigenCount x E J :=
  csSup_le_csSup hbdd
    ⟨0, zero_mem_variationalEigenCount_set x (E.bilinearComp ι ι) (J.comp ι)⟩
    fun _ ⟨S, _, hd, hS⟩ ↦
      ⟨S.map ι.toLinearMap, Module.Finite.map S ι.toLinearMap,
        hd ▸ (Submodule.equivMapOfInjective ι.toLinearMap hι S).finrank_eq.symm,
        fun _ ⟨w, hw, hu⟩ ↦ hu ▸ hS w hw⟩

/-- **Finite-codimension shift inequality**: for a submodule `W ≤ V` with finite-dimensional
quotient `V ⧸ W`, the ambient counting function exceeds the restricted counting function on `W`
by at most `finrank ℝ (V ⧸ W)`. -/
theorem variationalEigenCount_le_restrict_add_finrank {x : ℝ} {E : V →L[ℝ] V →L[ℝ] ℝ}
    {J : V →L[ℝ] H} (W : Submodule ℝ V) [Module.Finite ℝ (V ⧸ W)]
    (hbddW : BddAbove {d : ℕ | ∃ S : Submodule ℝ W, Module.Finite ℝ S ∧ Module.finrank ℝ S = d ∧
      ∀ w ∈ S, (E.bilinearComp W.subtypeL W.subtypeL) w w ≤ x * ‖(J.comp W.subtypeL) w‖ ^ 2}) :
    variationalEigenCount x E J ≤
      variationalEigenCount x (E.bilinearComp W.subtypeL W.subtypeL) (J.comp W.subtypeL) +
        Module.finrank ℝ (V ⧸ W) := by
  refine csSup_le ⟨0, zero_mem_variationalEigenCount_set x E J⟩ ?_
  rintro d ⟨S, hSfin, rfl, hS⟩
  let φ : S →ₗ[ℝ] (V ⧸ W) := W.mkQ.comp S.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ (V ⧸ W) :=
    Submodule.finrank_le _
  let S₀ : Submodule ℝ W := S.comap W.subtype
  let eker : LinearMap.ker φ ≃ₗ[ℝ] S₀ :=
    { toFun := fun s ↦ ⟨⟨s.val.val,
        (Submodule.Quotient.mk_eq_zero W).mp s.property⟩, s.val.property⟩
      invFun := fun w ↦ ⟨⟨w.val.val, w.property⟩,
          (Submodule.Quotient.mk_eq_zero W).mpr w.val.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : Module.Finite ℝ S₀ := Module.Finite.equiv eker
  have hS₀_le : Module.finrank ℝ S₀ ≤
      variationalEigenCount x (E.bilinearComp W.subtypeL W.subtypeL) (J.comp W.subtypeL) :=
    finrank_le_variationalEigenCount hbddW fun w hw ↦ hS w.val hw
  rw [← eker.finrank_eq] at hS₀_le
  omega

/-- **Finite-codimension shift via a finite-rank constraint map**: if `f : V →ₗ[ℝ] F` maps into a
finite-dimensional space `F` with `LinearMap.ker f ≤ W`, then the counting function drops by at
most `finrank ℝ F` upon restricting to `W`. -/
theorem variationalEigenCount_le_restrict_add_finrank_of_ker_le {F : Type*}
    [AddCommGroup F] [Module ℝ F] [Module.Finite ℝ F]
    {x : ℝ} {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (W : Submodule ℝ V) (f : V →ₗ[ℝ] F) (hker : LinearMap.ker f ≤ W)
    (hbddW : BddAbove {d : ℕ | ∃ S : Submodule ℝ W, Module.Finite ℝ S ∧ Module.finrank ℝ S = d ∧
      ∀ w ∈ S, (E.bilinearComp W.subtypeL W.subtypeL) w w ≤ x * ‖(J.comp W.subtypeL) w‖ ^ 2}) :
    variationalEigenCount x E J ≤
      variationalEigenCount x (E.bilinearComp W.subtypeL W.subtypeL) (J.comp W.subtypeL) +
        Module.finrank ℝ F := by
  let g : (V ⧸ LinearMap.ker f) →ₗ[ℝ] (V ⧸ W) := Submodule.factor hker
  have hg_surj : Function.Surjective g := Submodule.factor_surjective hker
  have : Module.Finite ℝ (V ⧸ LinearMap.ker f) := Module.Finite.equiv f.quotKerEquivRange.symm
  have : Module.Finite ℝ (V ⧸ W) := Module.Finite.of_surjective g hg_surj
  have hdim_le : Module.finrank ℝ (V ⧸ W) ≤ Module.finrank ℝ F :=
    (LinearMap.finrank_le_finrank_of_surjective hg_surj).trans <|
      f.quotKerEquivRange.finrank_eq.le.trans (Submodule.finrank_le _)
  exact (variationalEigenCount_le_restrict_add_finrank W hbddW).trans
    (Nat.add_le_add_left hdim_le _)

end Bracketing

section BracketingHilbert

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Dirichlet--Neumann subspace bracketing** under the spectral hypotheses on `(E, J)`: for
any submodule `W ≤ V`, restricting `(E, J)` to `W` cannot increase `variationalEigenCount`. -/
theorem variationalEigenCount_restrict_le {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J) (W : Submodule ℝ V) (x : ℝ) :
    variationalEigenCount x (E.bilinearComp W.subtypeL W.subtypeL) (J.comp W.subtypeL) ≤
      variationalEigenCount x E J :=
  variationalEigenCount_comp_le Subtype.val_injective
    (bddAbove_variationalEigenCount_set hcoerc hsymm hnonneg hJ x)

end BracketingHilbert

/-! ### Finite `ℓ²` direct sums -/

section DirectSum

variable {ι : Type*}
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- The **direct-sum bilinear form** on `PiLp 2 V` sending `(u, v)` to `∑ i, E i (u i) (v i)`. -/
def directSumForm [Fintype ι] (E : ∀ i : ι, V i →L[ℝ] V i →L[ℝ] ℝ) :
    PiLp 2 V →L[ℝ] PiLp 2 V →L[ℝ] ℝ :=
  ∑ i : ι, (E i).bilinearComp (PiLp.proj 2 V i) (PiLp.proj 2 V i)

/-- Definitional formula for `directSumForm`. -/
theorem directSumForm_def [Fintype ι] (E : ∀ i : ι, V i →L[ℝ] V i →L[ℝ] ℝ) :
    directSumForm E = ∑ i : ι, (E i).bilinearComp (PiLp.proj 2 V i) (PiLp.proj 2 V i) := by
  rfl

@[simp, grind =]
theorem directSumForm_apply [Fintype ι] (E : ∀ i : ι, V i →L[ℝ] V i →L[ℝ] ℝ) (u v : PiLp 2 V) :
    directSumForm E u v = ∑ i : ι, E i (u i) (v i) := by
  simp only [directSumForm, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.bilinearComp_apply, PiLp.proj_apply]

/-- The **direct-sum continuous linear map** `PiLp 2 V →L[ℝ] PiLp 2 H` acting coordinatewise by
`J i`. -/
def directSumMap (J : ∀ i : ι, V i →L[ℝ] H i) : PiLp 2 V →L[ℝ] PiLp 2 H :=
  ((PiLp.continuousLinearEquiv 2 ℝ H).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i ↦ (J i).comp (PiLp.proj 2 V i))

/-- Definitional formula for `directSumMap`. -/
theorem directSumMap_def (J : ∀ i : ι, V i →L[ℝ] H i) :
    directSumMap J = ((PiLp.continuousLinearEquiv 2 ℝ H).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun i ↦ (J i).comp (PiLp.proj 2 V i)) := by
  rfl

@[simp, grind =]
theorem directSumMap_apply (J : ∀ i : ι, V i →L[ℝ] H i) (u : PiLp 2 V) (i : ι) :
    directSumMap J u i = J i (u i) := by
  rfl

/-- Squared norm identity for `directSumMap J`. -/
theorem norm_directSumMap_sq [Fintype ι] (J : ∀ i : ι, V i →L[ℝ] H i) (u : PiLp 2 V) :
    ‖directSumMap J u‖ ^ 2 = ∑ i : ι, ‖J i (u i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [directSumMap_apply]

/-- **Direct-sum additivity of `variationalEigenCount`**: across a finite `ℓ²` direct sum of
shift-coercive compact variational pairs, the counting function is the sum of the component
counting functions. -/
theorem variationalEigenCount_directSum [Fintype ι] [∀ i, CompleteSpace (V i)]
    [∀ i, CompleteSpace (H i)]
    (E : ∀ i : ι, V i →L[ℝ] V i →L[ℝ] ℝ) (J : ∀ i : ι, V i →L[ℝ] H i)
    (hcoerc : ∀ i, IsFormShiftCoercive (E i) (J i))
    (hsymm : ∀ i (a b : V i), E i a b = E i b a)
    (hnonneg : ∀ i (a : V i), 0 ≤ E i a a)
    (hJ : ∀ i, IsCompactOperator (J i)) (x : ℝ) :
    variationalEigenCount x (directSumForm E) (directSumMap J) =
      ∑ i : ι, variationalEigenCount x (E i) (J i) := by
  classical
  have hspec (i : ι) :=
    exists_hilbertBasis_variationalEigenvalues (hcoerc i) (hsymm i) (hnonneg i) (hJ i)
  choose s b lam u hb _hlam_nn _hu_ne hJu heig hnorth hcount using hspec
  let F (i : ι) : Finset (s i) := (hnorth i |>.finite_le x).toFinset
  have hFcard (i : ι) : (F i).card = variationalEigenCount x (E i) (J i) := by
    rw [hcount i x, ← Set.ncard_eq_toFinset_card _ ((hnorth i).finite_le x)]
  have hupper : ∀ W : Submodule ℝ (PiLp 2 V), Module.Finite ℝ W →
      (∀ w ∈ W, directSumForm E w w ≤ x * ‖directSumMap J w‖ ^ 2) →
      Module.finrank ℝ W ≤ ∑ i : ι, variationalEigenCount x (E i) (J i) := by
    intro W _hWfin hW
    by_contra hlt
    push Not at hlt
    let φ : W →ₗ[ℝ] ((Σ i : ι, F i) → ℝ) :=
      { toFun := fun w p ↦ ⟪b p.1 p.2.val, rangeClosureMap (J p.1) (w.val p.1)⟫_ℝ
        map_add' := fun _ _ ↦ by ext p; simp [map_add, inner_add_right]
        map_smul' := fun _ _ ↦ by ext p; simp [map_smul, inner_smul_right] }
    have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      rw [Module.finrank_pi_fintype] at hle
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_sigma,
        Fintype.card_coe, smul_eq_mul, mul_one, hFcard] at hle
      omega
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, (w : PiLp 2 V) i₀ ≠ 0 := by
      by_contra! hall
      exact hw_ne (Subtype.ext (PiLp.ext hall))
    have hcomp_lt (i : ι) (hwi : (w : PiLp 2 V) i ≠ 0) :
        x * ‖J i ((w : PiLp 2 V) i)‖ ^ 2 < E i ((w : PiLp 2 V) i) ((w : PiLp 2 V) i) := by
      have hcoerc' : IsFormShiftCoercive (E i) (rangeClosureMap (J i)) := by
        obtain ⟨α, hα, hle⟩ := hcoerc i
        exact ⟨α, hα, fun v ↦ by simpa only [norm_rangeClosureMap] using hle v⟩
      have hlt' := lt_of_orthogonal_low_modes hcoerc' (hsymm i) (hnonneg i) (b i)
        (fun k ↦ Subtype.ext (by rw [rangeClosureMap_apply, hJu i k, hb i]))
        (fun k v ↦ by simpa only [inner_rangeClosureMap] using heig i k v) hwi
        (fun k hk ↦ by
          simpa [φ] using congrFun (LinearMap.mem_ker.mp hw_ker)
            ⟨i, ⟨k, ((hnorth i).finite_le x).mem_toFinset.mpr hk⟩⟩)
      simpa only [norm_rangeClosureMap] using hlt'
    have hsum_lt : ∑ i : ι, x * ‖J i ((w : PiLp 2 V) i)‖ ^ 2 <
        ∑ i : ι, E i ((w : PiLp 2 V) i) ((w : PiLp 2 V) i) := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hcomp_lt i₀ hi₀⟩
      by_cases hwi : (w : PiLp 2 V) i = 0
      · simp [hwi]
      · exact (hcomp_lt i hwi).le
    rw [← Finset.mul_sum, ← norm_directSumMap_sq, ← directSumForm_apply] at hsum_lt
    linarith [hW w.val w.property]
  have hopt (i : ι) :=
    (isGreatest_variationalEigenCount (hcoerc i) (hsymm i) (hnonneg i) (hJ i) x).1
  choose W hWfin hWdim hWbound using hopt
  let Wsum : Submodule ℝ (PiLp 2 V) :=
    { carrier := {w : PiLp 2 V | ∀ i, w i ∈ W i}
      add_mem' := fun ha hb i ↦ (W i).add_mem (ha i) (hb i)
      zero_mem' := fun i ↦ (W i).zero_mem
      smul_mem' := fun r _ ha i ↦ (W i).smul_mem r (ha i) }
  let eW : Wsum ≃ₗ[ℝ] (∀ i : ι, W i) :=
    { toFun := fun w i ↦ ⟨w.val i, w.property i⟩
      invFun := fun f ↦ ⟨WithLp.toLp 2 (fun i ↦ (f i).val), fun i ↦ (f i).property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ Subtype.ext (PiLp.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ rfl }
  have hgreat : IsGreatest {d : ℕ | ∃ S : Submodule ℝ (PiLp 2 V), Module.Finite ℝ S ∧
      Module.finrank ℝ S = d ∧ ∀ w ∈ S, directSumForm E w w ≤ x * ‖directSumMap J w‖ ^ 2}
      (∑ i : ι, variationalEigenCount x (E i) (J i)) := by
    refine ⟨⟨Wsum, Module.Finite.equiv eW.symm, ?_, fun w hw ↦ ?_⟩,
      fun _ ⟨S, hSfin, hd, hS⟩ ↦ hd ▸ hupper S hSfin hS⟩
    · rw [eW.finrank_eq, Module.finrank_pi_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ hWdim i
    · rw [directSumForm_apply, norm_directSumMap_sq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hWbound i (w i) (hw i)
  exact hgreat.csSup_eq

end DirectSum

/-! ### Strictly positive eigenvalue counting function -/

section PositiveCount

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **strictly positive variational eigenvalue counting function**
`N⁺(x; E, J) = N(x; E, J) - N(0; E, J)`, counting eigenvalues `0 < λ ≤ x` with multiplicity. -/
def posVariationalEigenCount (x : ℝ) (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) : ℕ :=
  variationalEigenCount x E J - variationalEigenCount 0 E J

/-- Definitional formula for `posVariationalEigenCount`. -/
theorem posVariationalEigenCount_def (x : ℝ) (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) :
    posVariationalEigenCount x E J =
      variationalEigenCount x E J - variationalEigenCount 0 E J := by
  rfl

/-- `posVariationalEigenCount x E J = 0` for every nonpositive cutoff `x ≤ 0`. -/
theorem posVariationalEigenCount_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0)
    {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hbdd0 : BddAbove {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
      ∀ u ∈ W, E u u ≤ 0 * ‖J u‖ ^ 2}) :
    posVariationalEigenCount x E J = 0 :=
  Nat.sub_eq_zero_of_le (variationalEigenCount_mono hx hbdd0)

/-- Monotonicity of `posVariationalEigenCount` in the spectral cutoff. -/
theorem posVariationalEigenCount_mono {x y : ℝ} (hxy : x ≤ y)
    {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hbdd : BddAbove {d : ℕ | ∃ W : Submodule ℝ V, Module.Finite ℝ W ∧ Module.finrank ℝ W = d ∧
      ∀ u ∈ W, E u u ≤ y * ‖J u‖ ^ 2}) :
    posVariationalEigenCount x E J ≤ posVariationalEigenCount y E J :=
  Nat.sub_le_sub_right (variationalEigenCount_mono hxy hbdd) _

/-- Homogeneous rescaling of `posVariationalEigenCount`. -/
theorem posVariationalEigenCount_smul {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (x : ℝ)
    (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) :
    posVariationalEigenCount x (a • E) (b • J) =
      posVariationalEigenCount (a⁻¹ * b ^ 2 * x) E J := by
  rw [posVariationalEigenCount_def, posVariationalEigenCount_def,
    variationalEigenCount_smul ha hb x E J, variationalEigenCount_smul ha hb 0 E J, mul_zero]

/-- Resistance-form rescaling of `posVariationalEigenCount`. -/
theorem posVariationalEigenCount_inv_smul_sqrt_smul {r μ₀ : ℝ} (hr : 0 < r) (hμ₀ : 0 < μ₀)
    (x : ℝ) (E : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) :
    posVariationalEigenCount x (r⁻¹ • E) (Real.sqrt μ₀ • J) =
      posVariationalEigenCount (r * μ₀ * x) E J := by
  rw [posVariationalEigenCount_smul (inv_pos.mpr hr) (Real.sqrt_pos.mpr hμ₀).ne',
    inv_inv, Real.sq_sqrt hμ₀.le]

end PositiveCount

section PositiveCountHilbert

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For `0 ≤ x`, adding `finrank ℝ (LinearMap.ker E)` to `posVariationalEigenCount x E J`
recovers `variationalEigenCount x E J`. -/
theorem posVariationalEigenCount_add_finrank_ker {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J) {x : ℝ} (hx : 0 ≤ x) :
    posVariationalEigenCount x E J +
        Module.finrank ℝ (LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ)) =
      variationalEigenCount x E J := by
  rw [posVariationalEigenCount_def,
    ← (variationalEigenCount_zero_eq_finrank_ker hcoerc hsymm hnonneg hJ).2]
  exact Nat.sub_add_cancel
    (variationalEigenCount_mono hx (bddAbove_variationalEigenCount_set hcoerc hsymm hnonneg hJ x))

/-- Spectral multiplicity identity for `posVariationalEigenCount` in any variational eigenbasis:
`posVariationalEigenCount x E J = #{i | 0 < lam i ∧ lam i ≤ x}`. -/
theorem posVariationalEigenCount_eq_ncard_of_eigenbasis {ι : Type*}
    {E : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J)
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} {u : ι → V}
    (hJu : ∀ i, J (u i) = b i)
    (heig : ∀ (i : ι) (v : V), E (u i) v = lam i * ⟪J (u i), J v⟫_ℝ) (x : ℝ) :
    posVariationalEigenCount x E J = {i : ι | 0 < lam i ∧ lam i ≤ x}.ncard := by
  have hnorth : Northcott lam := northcott_of_variationalEigenbasis hcoerc hnonneg hJ
    (by convert b.orthonormal using 1; funext i; exact hJu i) heig
  rcases le_or_gt x 0 with hx | hx
  · have hemp : {i : ι | 0 < lam i ∧ lam i ≤ x} = ∅ := by
      ext i; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2⟩; linarith
    rw [hemp, Set.ncard_empty]
    exact posVariationalEigenCount_eq_zero_of_nonpos hx
      (bddAbove_variationalEigenCount_set hcoerc hsymm hnonneg hJ 0)
  · rw [posVariationalEigenCount_def,
      variationalEigenCount_eq_ncard_of_eigenbasis hcoerc hsymm hnonneg hJ b hJu heig x,
      variationalEigenCount_eq_ncard_of_eigenbasis hcoerc hsymm hnonneg hJ b hJu heig 0]
    have hsplit : {i : ι | lam i ≤ x} =
        {i : ι | lam i ≤ 0} ∪ {i : ι | 0 < lam i ∧ lam i ≤ x} := by
      ext i; simp only [mem_ofPred_eq, mem_union]
      exact ⟨fun hi ↦ (le_or_gt (lam i) 0).imp_right (fun h0 ↦ ⟨h0, hi⟩),
        fun h ↦ h.elim (fun h0 ↦ h0.trans hx.le) And.right⟩
    have hdisj : Disjoint {i : ι | lam i ≤ 0} {i : ι | 0 < lam i ∧ lam i ≤ x} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
    rw [hsplit, Set.ncard_union_eq hdisj (hnorth.finite_le 0)
      ((hnorth.finite_le x).subset fun _ h ↦ h.2), Nat.add_sub_cancel_left]

/-- Exact subspace bracketing for `posVariationalEigenCount` on a closed submodule `W ≤ V`,
making the kernel-dimension adjustment explicit. -/
theorem posVariationalEigenCount_restrict_add_finrank_ker_le {E : V →L[ℝ] V →L[ℝ] ℝ}
    {J : V →L[ℝ] H} (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J)
    (W : Submodule ℝ V) (hWclosed : IsClosed (W : Set V)) {x : ℝ} (hx : 0 ≤ x) :
    posVariationalEigenCount x (E.bilinearComp W.subtypeL W.subtypeL) (J.comp W.subtypeL) +
        Module.finrank ℝ
          (LinearMap.ker (E.bilinearComp W.subtypeL W.subtypeL : W →ₗ[ℝ] W →L[ℝ] ℝ)) ≤
      posVariationalEigenCount x E J +
        Module.finrank ℝ (LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ)) := by
  have : CompleteSpace W := hWclosed.completeSpace_coe
  rw [posVariationalEigenCount_add_finrank_ker (hcoerc.restrict W) (fun a b ↦ hsymm a.val b.val)
      (fun a ↦ hnonneg a.val) (hJ.comp_clm W.subtypeL) hx,
    posVariationalEigenCount_add_finrank_ker hcoerc hsymm hnonneg hJ hx]
  exact variationalEigenCount_restrict_le hcoerc hsymm hnonneg hJ W x

/-- Exact finite-codimension upper bracketing for `posVariationalEigenCount` on a closed
submodule `W ≤ V` with finite-dimensional quotient `V ⧸ W`. -/
theorem posVariationalEigenCount_add_finrank_ker_le_restrict {E : V →L[ℝ] V →L[ℝ] ℝ}
    {J : V →L[ℝ] H} (hcoerc : IsFormShiftCoercive E J) (hsymm : ∀ a b : V, E a b = E b a)
    (hnonneg : ∀ a : V, 0 ≤ E a a) (hJ : IsCompactOperator J)
    (W : Submodule ℝ V) (hWclosed : IsClosed (W : Set V)) [Module.Finite ℝ (V ⧸ W)]
    {x : ℝ} (hx : 0 ≤ x) :
    posVariationalEigenCount x E J +
        Module.finrank ℝ (LinearMap.ker (E : V →ₗ[ℝ] V →L[ℝ] ℝ)) ≤
      posVariationalEigenCount x (E.bilinearComp W.subtypeL W.subtypeL) (J.comp W.subtypeL) +
        Module.finrank ℝ
          (LinearMap.ker (E.bilinearComp W.subtypeL W.subtypeL : W →ₗ[ℝ] W →L[ℝ] ℝ)) +
        Module.finrank ℝ (V ⧸ W) := by
  have : CompleteSpace W := hWclosed.completeSpace_coe
  have hcoercW := hcoerc.restrict W
  have hJW := hJ.comp_clm W.subtypeL
  rw [posVariationalEigenCount_add_finrank_ker hcoerc hsymm hnonneg hJ hx,
    posVariationalEigenCount_add_finrank_ker hcoercW (fun a b ↦ hsymm a.val b.val)
      (fun a ↦ hnonneg a.val) hJW hx]
  exact variationalEigenCount_le_restrict_add_finrank W
    (bddAbove_variationalEigenCount_set hcoercW (fun a b ↦ hsymm a.val b.val)
      (fun a ↦ hnonneg a.val) hJW x)

/-- Direct-sum additivity of `posVariationalEigenCount` across finite `ℓ²` direct sums. -/
theorem posVariationalEigenCount_directSum {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, CompleteSpace (V i)]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)]
    (E : ∀ i : ι, V i →L[ℝ] V i →L[ℝ] ℝ) (J : ∀ i : ι, V i →L[ℝ] H i)
    (hcoerc : ∀ i, IsFormShiftCoercive (E i) (J i))
    (hsymm : ∀ i (a b : V i), E i a b = E i b a)
    (hnonneg : ∀ i (a : V i), 0 ≤ E i a a)
    (hJ : ∀ i, IsCompactOperator (J i)) (x : ℝ) :
    posVariationalEigenCount x (directSumForm E) (directSumMap J) =
      ∑ i : ι, posVariationalEigenCount x (E i) (J i) := by
  rw [posVariationalEigenCount_def,
    variationalEigenCount_directSum E J hcoerc hsymm hnonneg hJ x,
    variationalEigenCount_directSum E J hcoerc hsymm hnonneg hJ 0]
  rcases le_or_gt x 0 with hx | hx
  · have hle (i : ι) : variationalEigenCount x (E i) (J i) ≤ variationalEigenCount 0 (E i) (J i) :=
      variationalEigenCount_mono hx
        (bddAbove_variationalEigenCount_set (hcoerc i) (hsymm i) (hnonneg i) (hJ i) 0)
    rw [Nat.sub_eq_zero_of_le (Finset.sum_le_sum fun i _ ↦ hle i)]
    exact (Finset.sum_eq_zero fun i _ ↦ Nat.sub_eq_zero_of_le (hle i)).symm
  · have hle (i : ι) : variationalEigenCount 0 (E i) (J i) ≤ variationalEigenCount x (E i) (J i) :=
      variationalEigenCount_mono hx.le
        (bddAbove_variationalEigenCount_set (hcoerc i) (hsymm i) (hnonneg i) (hJ i) x)
    have hadd : (∑ i : ι, posVariationalEigenCount x (E i) (J i)) +
        ∑ i : ι, variationalEigenCount 0 (E i) (J i) =
        ∑ i : ι, variationalEigenCount x (E i) (J i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    omega

end PositiveCountHilbert

/-! ### Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- The 2-point discrete graph Laplacian (Neumann energy) bilinear form on
`EuclideanSpace ℝ (Fin 2)`: `E u v = (u 0 - u 1) * (v 0 - v 1)`. -/
def twoPointGraphForm :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 - PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp d d

/-- Definitional formula for `twoPointGraphForm`. -/
theorem twoPointGraphForm_def :
    twoPointGraphForm =
      let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 - PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp d d := by
  rfl

@[simp, grind =]
theorem twoPointGraphForm_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    twoPointGraphForm u v = (u 0 - u 1) * (v 0 - v 1) := by
  simp [twoPointGraphForm]
  ring

/-- The Dirichlet subspace `{u ∈ ℝ² | u 0 = 0}` of `EuclideanSpace ℝ (Fin 2)`. -/
def twoPointDirichletSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.ker (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap

@[simp, grind =]
theorem mem_twoPointDirichletSubspace_iff (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ twoPointDirichletSubspace ↔ u 0 = 0 :=
  Iff.rfl

/-- Positive witness for `IsFormShiftCoercive`: `twoPointGraphForm` paired with `id` on
`EuclideanSpace ℝ (Fin 2)` is shift-coercive. -/
theorem isFormShiftCoercive_twoPointGraphForm :
    IsFormShiftCoercive twoPointGraphForm
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨1, one_pos, fun u ↦ by
    rw [one_mul, ContinuousLinearMap.id_apply, twoPointGraphForm_apply]
    nlinarith [sq_nonneg (u 0 - u 1)]⟩

/-- `twoPointGraphForm` is not itself coercive, showing `IsFormShiftCoercive` strictly generalizes
`IsCoercive`. -/
theorem not_isCoercive_twoPointGraphForm : ¬ IsCoercive twoPointGraphForm := by
  rintro ⟨α, hα, hle⟩
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hc : ‖c‖ ^ 2 = 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [c]
  have h1 := hle c
  rw [twoPointGraphForm_apply] at h1
  simp only [c, sub_self, mul_zero] at h1
  nlinarith

/-- Negative witness for `IsFormShiftCoercive` on `[Nontrivial]` `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isFormShiftCoercive_zero :
    ¬ IsFormShiftCoercive (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rintro ⟨α, hα, hle⟩
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he : ‖e‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e, Fin.sum_univ_two]
  have h1 := hle e
  simp only [zero_apply, norm_zero, sq, mul_zero, add_zero] at h1
  nlinarith

private lemma twoPoint_eigenbasis_count (x : ℝ) :
    variationalEigenCount x twoPointGraphForm
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) =
      {i : Fin 2 | (if i = 0 then (0 : ℝ) else 2) ≤ x}.ncard := by
  let s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![s2⁻¹, s2⁻¹], WithLp.toLp 2 ![s2⁻¹, -s2⁻¹]]
  have he_orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      (rw [PiLp.inner_apply, Fin.sum_univ_two]
       simp only [e, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_toLp, RCLike.inner_apply,
         conj_trivial, ↓reduceIte, Fin.one_eq_zero_iff, Fin.zero_eq_one_iff, Nat.reduceEqDiff])
    · ring_nf; rw [inv_pow, hs2_sq]; norm_num
    · ring
    · ring
    · ring_nf; rw [inv_pow, hs2_sq]; norm_num
  let b : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (OrthonormalBasis.mkOfOrthogonalEqBot he_orth (by
      have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range e)) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
        rw [finrank_span_eq_card he_orth.linearIndependent, Fintype.card_fin,
          finrank_euclideanSpace_fin]
      rw [Submodule.eq_top_of_finrank_eq hdim, Submodule.top_orthogonal_eq_bot])).toHilbertBasis
  have heig (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
      twoPointGraphForm (e i) v = (if i = 0 then (0 : ℝ) else 2) *
        ⟪ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) (e i),
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) v⟫_ℝ := by
    fin_cases i
    · simp [e, PiLp.inner_apply, Fin.sum_univ_two]
    · simp [e, PiLp.inner_apply, Fin.sum_univ_two]; ring
  exact variationalEigenCount_eq_ncard_of_eigenbasis isFormShiftCoercive_twoPointGraphForm
    (fun u v ↦ by simp only [twoPointGraphForm_apply]; ring)
    (fun u ↦ by rw [twoPointGraphForm_apply]; exact mul_self_nonneg _)
    (isCompactOperator_of_locallyCompactSpace_dom _) b
    (fun i ↦ by simp [b]) heig x

/-- Neumann counting function of `twoPointGraphForm` at `x = 0`, `1`, and `2`. -/
theorem variationalEigenCount_twoPointGraphForm_zero :
    variationalEigenCount 0 twoPointGraphForm
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = 1 := by
  rw [twoPoint_eigenbasis_count]
  have h : {i : Fin 2 | (if i = 0 then (0 : ℝ) else 2) ≤ 0} = {0} := by
    ext i; fin_cases i <;> norm_num
  rw [h, Set.ncard_singleton]

/-- Neumann counting function of `twoPointGraphForm` at `x = 1` equals `1`. -/
theorem variationalEigenCount_twoPointGraphForm_one :
    variationalEigenCount 1 twoPointGraphForm
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = 1 := by
  rw [twoPoint_eigenbasis_count]
  have h : {i : Fin 2 | (if i = 0 then (0 : ℝ) else 2) ≤ 1} = {0} := by
    ext i; fin_cases i <;> norm_num
  rw [h, Set.ncard_singleton]

/-- Neumann counting function of `twoPointGraphForm` at `x = 2` equals `2`. -/
theorem variationalEigenCount_twoPointGraphForm_two :
    variationalEigenCount 2 twoPointGraphForm
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = 2 := by
  rw [twoPoint_eigenbasis_count]
  have h : {i : Fin 2 | (if i = 0 then (0 : ℝ) else 2) ≤ 2} = Set.univ := by
    ext i; fin_cases i <;> norm_num
  rw [h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma twoPointDirichlet_energy (w : twoPointDirichletSubspace) :
    (twoPointGraphForm.bilinearComp twoPointDirichletSubspace.subtypeL
      twoPointDirichletSubspace.subtypeL) w w =
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
        twoPointDirichletSubspace.subtypeL w‖ ^ 2 := by
  have hw0 : w.val 0 = 0 := (mem_twoPointDirichletSubspace_iff w.val).mp w.property
  have hsq : ‖w.val‖ ^ 2 = w.val 0 ^ 2 + w.val 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two]
  simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    twoPointGraphForm_apply, hsq, hw0]
  ring

private lemma finrank_twoPointDirichletSubspace :
    Module.finrank ℝ twoPointDirichletSubspace = 1 := by
  let e : twoPointDirichletSubspace ≃ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ w.val 1
      invFun := fun r ↦ ⟨WithLp.toLp 2 ![0, r], (mem_twoPointDirichletSubspace_iff _).mpr rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ Subtype.ext (PiLp.ext fun i ↦ by
        fin_cases i
        · exact ((mem_twoPointDirichletSubspace_iff w.val).mp w.property).symm
        · rfl)
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- Dirichlet counting function on `twoPointDirichletSubspace` at `x = 0` equals `0`. -/
theorem variationalEigenCount_twoPointDirichlet_zero :
    variationalEigenCount 0
      (twoPointGraphForm.bilinearComp twoPointDirichletSubspace.subtypeL
        twoPointDirichletSubspace.subtypeL)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
        twoPointDirichletSubspace.subtypeL) = 0 := by
  have hset : {d : ℕ | ∃ S : Submodule ℝ twoPointDirichletSubspace, Module.Finite ℝ S ∧
      Module.finrank ℝ S = d ∧
      ∀ w ∈ S, (twoPointGraphForm.bilinearComp twoPointDirichletSubspace.subtypeL
        twoPointDirichletSubspace.subtypeL) w w ≤
        0 * ‖((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
          twoPointDirichletSubspace.subtypeL) w‖ ^ 2} = {0} := by
    ext d
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ zero_mem_variationalEigenCount_set _ _ _⟩
    rintro ⟨S, _, rfl, hS⟩
    have hbot : S = ⊥ := (Submodule.eq_bot_iff S).mpr fun w hw ↦ by
      have h1 := hS w hw
      rw [twoPointDirichlet_energy, zero_mul] at h1
      exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))))
    rw [hbot, finrank_bot]
  rw [variationalEigenCount_def, hset, csSup_singleton]

/-- Dirichlet counting function on `twoPointDirichletSubspace` at any `x ≥ 1` equals `1`. -/
theorem variationalEigenCount_twoPointDirichlet_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    variationalEigenCount x
      (twoPointGraphForm.bilinearComp twoPointDirichletSubspace.subtypeL
        twoPointDirichletSubspace.subtypeL)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
        twoPointDirichletSubspace.subtypeL) = 1 := by
  have hgreat : IsGreatest
      {d : ℕ | ∃ S : Submodule ℝ twoPointDirichletSubspace, Module.Finite ℝ S ∧
        Module.finrank ℝ S = d ∧
        ∀ w ∈ S, (twoPointGraphForm.bilinearComp twoPointDirichletSubspace.subtypeL
          twoPointDirichletSubspace.subtypeL) w w ≤
          x * ‖((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
            twoPointDirichletSubspace.subtypeL) w‖ ^ 2} 1 := by
    refine ⟨⟨⊤, inferInstance, by rw [finrank_top, finrank_twoPointDirichletSubspace],
      fun w _ ↦ ?_⟩, fun _ ⟨S, _, hd, _⟩ ↦
      hd ▸ (Submodule.finrank_le S).trans finrank_twoPointDirichletSubspace.le⟩
    rw [twoPointDirichlet_energy]
    nlinarith [sq_nonneg ‖((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
      twoPointDirichletSubspace.subtypeL) w‖]
  exact hgreat.csSup_eq

/-- Strict Dirichlet--Neumann bracketing witness on `EuclideanSpace ℝ (Fin 2)`: at `x = 2`,
the Dirichlet count (`1`) is strictly smaller than the Neumann count (`2`). -/
theorem variationalEigenCount_twoPointDirichlet_lt_neumann_two :
    variationalEigenCount 2
      (twoPointGraphForm.bilinearComp twoPointDirichletSubspace.subtypeL
        twoPointDirichletSubspace.subtypeL)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
        twoPointDirichletSubspace.subtypeL) <
      variationalEigenCount 2 twoPointGraphForm
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  rw [variationalEigenCount_twoPointDirichlet_of_one_le (by norm_num),
    variationalEigenCount_twoPointGraphForm_two]
  norm_num

/-- Sharpness witness for `posVariationalEigenCount` bracketing: at `x = 1`, the Dirichlet
positive count (`1`) strictly exceeds the Neumann positive count (`0`), confirming that the
`finrank ker` adjustment in `posVariationalEigenCount_restrict_add_finrank_ker_le` is sharp. -/
theorem posVariationalEigenCount_twoPointGraphForm_lt_dirichlet_one :
    posVariationalEigenCount 1 twoPointGraphForm
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) <
      posVariationalEigenCount 1
        (twoPointGraphForm.bilinearComp twoPointDirichletSubspace.subtypeL
          twoPointDirichletSubspace.subtypeL)
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
          twoPointDirichletSubspace.subtypeL) := by
  rw [posVariationalEigenCount_def, posVariationalEigenCount_def,
    variationalEigenCount_twoPointGraphForm_one, variationalEigenCount_twoPointGraphForm_zero,
    variationalEigenCount_twoPointDirichlet_of_one_le le_rfl,
    variationalEigenCount_twoPointDirichlet_zero]
  norm_num

end Witnesses

end PaperLib.Analysis

end
