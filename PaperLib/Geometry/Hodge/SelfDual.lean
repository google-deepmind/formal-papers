/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hodge.Harmonic
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Circle Harmonic Realizations and Middle-Degree Self-Dual Harmonic Splitting

This module completes the Riemannian geometric Hodge theory:

1. **Nontrivial circle realization (`S¹ ⊆ ℂ`, `m = 1`)**: on the round unit circle `Circle` with
   its counterclockwise orientation `TauCeti.circleOrientation`, the constant `0`-form `1` and the
   Riemannian volume `1`-form `vol_{o_{S¹}}` are nonzero harmonic forms with nonzero de Rham
   classes, providing `[Nontrivial]` instances on `harmonicForms` in degrees `0` and `1`, whereas
   the differential `d(Re|_{S¹})` of the real-part coordinate function is a nonzero exact `1`-form
   that is not harmonic.
2. **Middle-degree self-dual and anti-self-dual harmonic splitting (`m = k + k`, `k` even)**:
   both middle-degree projections `P_+` and `P_-` commute with the Hodge Laplacian `Δ`, preserve
   `harmonicForms`, swap under orientation reversal, and induce an internal complementation
   `ℋ^k(M) = ℋ^k_+(M, o) ⊕ ℋ^k_-(M, o)` and `ℝ`-linear isomorphism
   `TauCeti.harmonicSelfDualDecompEquiv`. On a compact Hausdorff boundaryless manifold, closed
   (anti-)self-dual `k`-forms are automatically harmonic, satisfy orthogonal and definite
   cup-wedge intersection identities, and inject into disjoint subspaces of `H^k_dR(M)`.

## Main declarations

- `TauCeti.circleConstOneForm`, `TauCeti.circleExactOneForm`,
  `TauCeti.circleVolumeForm_mem_harmonicForms`, `TauCeti.circleExactOneForm_notMem_harmonicForms`,
  `TauCeti.exists_smoothForm_circle_one_mem_harmonicForms_and_notMem`:
  nontrivial harmonic `0`-form and `1`-form witnesses and exact non-harmonic `1`-form witness on
  `Circle`.
- `TauCeti.harmonicSelfDualForms`, `TauCeti.harmonicAntiSelfDualForms`,
  `TauCeti.isCompl_harmonicSelfDualForms_submoduleOf`, `TauCeti.harmonicSelfDualDecompEquiv`,
  `TauCeti.finrank_harmonicForms_eq_add_selfDual`:
  middle-degree self-dual and anti-self-dual harmonic subspaces, internal complementation, bundled
  product isomorphism, and finite-dimensional dimension decomposition.
- `TauCeti.harmonicSelfDualForms_eq_closedForms_inf_selfDualForms`,
  `TauCeti.harmonicAntiSelfDualForms_eq_closedForms_inf_antiSelfDualForms`,
  `TauCeti.integralTopForm_wedge_selfDual_antiSelfDual_eq_zero`,
  `TauCeti.integralTopForm_wedge_self_of_mem_harmonicSelfDualForms`,
  `TauCeti.integralTopForm_wedge_self_of_mem_harmonicAntiSelfDualForms`,
  `TauCeti.disjoint_map_toDeRhamCohomology_harmonicSelfDual_antiSelfDual`:
  automatic harmonicity of closed (anti-)self-dual forms on compact boundaryless manifolds,
  cup-wedge orthogonality and definiteness, and cohomological disjointness.
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti

/-! ### 1. Circle realization (`S¹ ⊆ ℂ`, `m = 1`) -/

section CircleWitnesses

attribute [local instance] finrank_real_complex_fact'

/-- Circle `S¹ = Metric.sphere (0 : ℂ) 1` inherits the analytic round Riemannian bundle structure
from `ℂ`. -/
local instance instRiemannianBundleCircle :
    RiemannianBundle (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  instRiemannianBundleSphere (E := ℂ) (n := 1)

/-- The round Riemannian bundle structure on `Circle` is real-analytic (`ω`). -/
local instance instIsContMDiffRiemannianBundleCircle :
    IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)

/-- The constant smooth `0`-form `1` on `Circle`. -/
def circleConstOneForm : SmoothForm (𝓡 1) Circle ℝ 0 :=
  SmoothForm.ofFunction (ContMDiffMap.const (1 : ℝ))

theorem circleConstOneForm_def :
    circleConstOneForm = SmoothForm.ofFunction (ContMDiffMap.const (1 : ℝ)) := by
  rfl

@[simp, grind =]
theorem coe_circleConstOneForm :
    (circleConstOneForm : RoughForm (𝓡 1) Circle ℝ 0) = RoughForm.ofFunction (𝓡 1) (fun _ ↦ 1) := by
  rw [circleConstOneForm_def, SmoothForm.coe_ofFunction]
  rfl

/-- On the round unit circle `S¹`, the constant `0`-form `1` is harmonic. -/
theorem circleConstOneForm_mem_harmonicForms :
    circleConstOneForm ∈ harmonicForms circleOrientation (Nat.zero_add 1) := by
  rw [harmonicForms_zero_eq_closedForms_harmonic, mem_closedForms_zero_iff]
  simp only [coe_circleConstOneForm, RoughForm.ofFunction_apply]
  exact IsLocallyConstant.const 1

/-- The constant `0`-form `1` on `Circle` is nonzero. -/
theorem circleConstOneForm_ne_zero : circleConstOneForm ≠ 0 := by
  intro h
  have h1 : circleConstOneForm.val (1 : Circle) 0 = 0 := by simp [h]
  simp [coe_circleConstOneForm] at h1

/-- The de Rham class of the constant `0`-form `1` in `H^0_dR(S¹)` is nonzero. -/
theorem deRhamCohomology_mk_circleConstOneForm_ne_zero :
    deRhamCohomology.mk (𝓡 1) 0
        ⟨circleConstOneForm,
          harmonicForms_le_closedForms circleOrientation (Nat.zero_add 1)
            circleConstOneForm_mem_harmonicForms⟩ ≠
      0 := by
  have hcls := harmonicForms.toDeRhamCohomology_ne_zero circleOrientation (Nat.zero_add 1)
    (α := ⟨circleConstOneForm, circleConstOneForm_mem_harmonicForms⟩) fun h ↦
      circleConstOneForm_ne_zero (congrArg Subtype.val h)
  rwa [harmonicForms.toDeRhamCohomology_apply] at hcls

/-- `[Nontrivial]` witness for `harmonicForms circleOrientation (Nat.zero_add 1)` on `Circle`. -/
scoped instance instNontrivialHarmonicFormsCircleZero :
    Nontrivial (harmonicForms circleOrientation (Nat.zero_add 1)) :=
  ⟨⟨⟨circleConstOneForm, circleConstOneForm_mem_harmonicForms⟩, 0,
    fun h ↦ circleConstOneForm_ne_zero (congrArg Subtype.val h)⟩⟩

/-- On the round unit circle `S¹`, the Riemannian volume `1`-form `vol_{o_{S¹}}` is harmonic. -/
theorem circleVolumeForm_mem_harmonicForms :
    SmoothForm.riemannianVolumeForm circleOrientation ∈
      harmonicForms circleOrientation (Nat.add_zero 1) :=
  SmoothForm.riemannianVolumeForm_mem_harmonicForms circleOrientation (Nat.add_zero 1)

/-- On the round unit circle `S¹`, `vol_{o_{S¹}}` is nonzero. -/
theorem circleVolumeForm_ne_zero :
    SmoothForm.riemannianVolumeForm circleOrientation ≠ 0 :=
  SmoothForm.riemannianVolumeForm_ne_zero circleOrientation

/-- On the round unit circle `S¹`, the de Rham class `[vol_{o_{S¹}}] ∈ H^1_dR(S¹)` is nonzero. -/
theorem deRhamCohomology_mk_circleVolumeForm_ne_zero :
    deRhamCohomology.mk (𝓡 1) 1
        ⟨SmoothForm.riemannianVolumeForm circleOrientation,
          SmoothForm.riemannianVolumeForm_mem_closedForms circleOrientation⟩ ≠
      0 :=
  SmoothForm.deRhamCohomology_mk_riemannianVolumeForm_ne_zero circleOrientation

/-- `[Nontrivial]` witness for `harmonicForms circleOrientation (Nat.add_zero 1)` on `Circle`. -/
scoped instance instNontrivialHarmonicFormsCircleOne :
    Nontrivial (harmonicForms circleOrientation (Nat.add_zero 1)) :=
  ⟨⟨⟨SmoothForm.riemannianVolumeForm circleOrientation, circleVolumeForm_mem_harmonicForms⟩, 0,
    fun h ↦ circleVolumeForm_ne_zero (congrArg Subtype.val h)⟩⟩

/-- The smooth real-part coordinate function `z ↦ Re(z)` on `Circle`. -/
def circleReSmoothFun : C^∞⟮𝓡 1, Circle; ℝ⟯ :=
  ⟨fun z : Circle ↦ (z : ℂ).re,
    Complex.reCLM.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))⟩

@[simp, grind =]
theorem circleReSmoothFun_apply (z : Circle) : circleReSmoothFun z = (z : ℂ).re := by
  rfl

/-- The exact smooth `1`-form `d(Re|_{S¹})` on `Circle`. -/
def circleExactOneForm : SmoothForm (𝓡 1) Circle ℝ 1 :=
  mextDerivₗ (𝓡 1) 0 (SmoothForm.ofFunction circleReSmoothFun)

theorem circleExactOneForm_def :
    circleExactOneForm = mextDerivₗ (𝓡 1) 0 (SmoothForm.ofFunction circleReSmoothFun) := by
  rfl

/-- `circleExactOneForm` belongs to `exactForms (𝓡 1) Circle 1`. -/
theorem circleExactOneForm_mem_exactForms :
    circleExactOneForm ∈ exactForms (𝓡 1) Circle 1 := by
  rw [circleExactOneForm_def, exactForms_succ]
  exact LinearMap.mem_range_self _ _

/-- `circleExactOneForm = d(Re|_{S¹})` is nonzero in `Ω^1(S¹)` because `Re(1) = 1 ≠ -1 = Re(-1)` on
connected `S¹`. -/
theorem circleExactOneForm_ne_zero : circleExactOneForm ≠ 0 := by
  intro h0
  rw [circleExactOneForm_def] at h0
  have hclosed : SmoothForm.ofFunction circleReSmoothFun ∈ closedForms (𝓡 1) Circle 0 :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero (𝓡 1) _).2 h0
  have hloc : IsLocallyConstant (fun z : Circle ↦ (z : ℂ).re) := by
    simpa [SmoothForm.coe_ofFunction] using (mem_closedForms_zero_iff (𝓡 1) _).1 hclosed
  have heq := hloc.apply_eq_of_preconnectedSpace (1 : Circle) (-1 : Circle)
  simp only [Circle.coe_one, Complex.one_re, Circle.coe_neg, Complex.neg_re] at heq
  linarith

/-- Non-tautology witness: the nonzero exact `1`-form `d(Re|_{S¹})` on `S¹` is NOT harmonic. -/
theorem circleExactOneForm_notMem_harmonicForms :
    circleExactOneForm ∉ harmonicForms circleOrientation (Nat.add_zero 1) := by
  intro hharm
  exact circleExactOneForm_ne_zero
    (Submodule.disjoint_def.1 (disjoint_harmonicForms_exactForms circleOrientation (Nat.add_zero 1))
      circleExactOneForm hharm circleExactOneForm_mem_exactForms)

/-- Active positive and negative `[Nontrivial]` separation witness for `harmonicForms` on
`SmoothForm (𝓡 1) Circle ℝ 1`. -/
theorem exists_smoothForm_circle_one_mem_harmonicForms_and_notMem :
    (∃ η₁ : SmoothForm (𝓡 1) Circle ℝ 1,
      η₁ ≠ 0 ∧ η₁ ∈ harmonicForms circleOrientation (Nat.add_zero 1)) ∧
    (∃ η₂ : SmoothForm (𝓡 1) Circle ℝ 1,
      η₂ ∈ exactForms (𝓡 1) Circle 1 ∧ η₂ ≠ 0 ∧
        η₂ ∉ harmonicForms circleOrientation (Nat.add_zero 1)) :=
  ⟨⟨SmoothForm.riemannianVolumeForm circleOrientation,
      circleVolumeForm_ne_zero, circleVolumeForm_mem_harmonicForms⟩,
   ⟨circleExactOneForm, circleExactOneForm_mem_exactForms,
      circleExactOneForm_ne_zero, circleExactOneForm_notMem_harmonicForms⟩⟩

end CircleWitnesses

/-! ### 2. Middle-degree self-dual and anti-self-dual harmonic splitting -/

section MiddleDegreeSelfDual

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ}

/-- Reversing the orientation swaps smooth self-dual and anti-self-dual middle-degree forms. -/
@[simp]
theorem SmoothForm.selfDualForms_neg_orientation (o : Manifold.Orientation I M (Fin (k + k))) :
    SmoothForm.selfDualForms (-o) = SmoothForm.antiSelfDualForms o := by
  ext α
  rw [SmoothForm.mem_selfDualForms, SmoothForm.mem_antiSelfDualForms,
    SmoothForm.hodgeStar_neg_orientation, neg_eq_iff_eq_neg]

/-- Reversing the orientation swaps smooth anti-self-dual and self-dual middle-degree forms. -/
@[simp]
theorem SmoothForm.antiSelfDualForms_neg_orientation (o : Manifold.Orientation I M (Fin (k + k))) :
    SmoothForm.antiSelfDualForms (-o) = SmoothForm.selfDualForms o := by
  rw [← SmoothForm.selfDualForms_neg_orientation (-o), neg_neg]

/-- Smooth self-dual and anti-self-dual forms meet trivially. -/
theorem SmoothForm.disjoint_selfDualForms_antiSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) :
    Disjoint (SmoothForm.selfDualForms o) (SmoothForm.antiSelfDualForms o) := by
  rw [Submodule.disjoint_def]
  intro α hpos hneg
  have h1 := SmoothForm.mem_selfDualForms.1 hpos
  have h2 := SmoothForm.mem_antiSelfDualForms.1 hneg
  have hsum : α + α = 0 := by
    nth_rw 1 [← h1]
    rw [h2, neg_add_cancel]
  exact smul_eq_zero.1 (by rwa [two_smul] : (2 : ℝ) • α = 0) |>.resolve_left two_ne_zero

/-- The **self-dual harmonic `k`-forms** `ℋ^k_+(M, o) = ℋ^k(M) ∩ Ω^k_+(M, o)` on an oriented
smooth Riemannian manifold of middle dimension `k + k`. -/
def harmonicSelfDualForms (o : Manifold.Orientation I M (Fin (k + k))) :
    Submodule ℝ (SmoothForm I M ℝ k) :=
  harmonicForms o rfl ⊓ SmoothForm.selfDualForms o

/-- The **anti-self-dual harmonic `k`-forms** `ℋ^k_-(M, o) = ℋ^k(M) ∩ Ω^k_-(M, o)` on an oriented
smooth Riemannian manifold of middle dimension `k + k`. -/
def harmonicAntiSelfDualForms (o : Manifold.Orientation I M (Fin (k + k))) :
    Submodule ℝ (SmoothForm I M ℝ k) :=
  harmonicForms o rfl ⊓ SmoothForm.antiSelfDualForms o

theorem harmonicSelfDualForms_def (o : Manifold.Orientation I M (Fin (k + k))) :
    harmonicSelfDualForms o = harmonicForms o rfl ⊓ SmoothForm.selfDualForms o := by
  rfl

theorem harmonicAntiSelfDualForms_def (o : Manifold.Orientation I M (Fin (k + k))) :
    harmonicAntiSelfDualForms o = harmonicForms o rfl ⊓ SmoothForm.antiSelfDualForms o := by
  rfl

/-- A middle-degree form is self-dual harmonic iff it is both harmonic and self-dual. -/
@[grind =]
theorem mem_harmonicSelfDualForms (o : Manifold.Orientation I M (Fin (k + k)))
    (α : SmoothForm I M ℝ k) :
    α ∈ harmonicSelfDualForms o ↔ α ∈ harmonicForms o rfl ∧ α ∈ SmoothForm.selfDualForms o := by
  rfl

/-- A middle-degree form is anti-self-dual harmonic iff it is both harmonic and anti-self-dual. -/
@[grind =]
theorem mem_harmonicAntiSelfDualForms (o : Manifold.Orientation I M (Fin (k + k)))
    (α : SmoothForm I M ℝ k) :
    α ∈ harmonicAntiSelfDualForms o ↔
      α ∈ harmonicForms o rfl ∧ α ∈ SmoothForm.antiSelfDualForms o := by
  rfl

/-- Every self-dual harmonic form is harmonic. -/
theorem harmonicSelfDualForms_le_harmonicForms (o : Manifold.Orientation I M (Fin (k + k))) :
    harmonicSelfDualForms o ≤ harmonicForms o rfl :=
  inf_le_left

/-- Every self-dual harmonic form is self-dual. -/
theorem harmonicSelfDualForms_le_selfDualForms (o : Manifold.Orientation I M (Fin (k + k))) :
    harmonicSelfDualForms o ≤ SmoothForm.selfDualForms o :=
  inf_le_right

/-- Every anti-self-dual harmonic form is harmonic. -/
theorem harmonicAntiSelfDualForms_le_harmonicForms (o : Manifold.Orientation I M (Fin (k + k))) :
    harmonicAntiSelfDualForms o ≤ harmonicForms o rfl :=
  inf_le_left

/-- Every anti-self-dual harmonic form is anti-self-dual. -/
theorem harmonicAntiSelfDualForms_le_antiSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) :
    harmonicAntiSelfDualForms o ≤ SmoothForm.antiSelfDualForms o :=
  inf_le_right

/-- Reversing the orientation exchanges `harmonicSelfDualForms` and `harmonicAntiSelfDualForms`. -/
@[simp]
theorem harmonicSelfDualForms_neg_orientation (o : Manifold.Orientation I M (Fin (k + k))) :
    harmonicSelfDualForms (-o) = harmonicAntiSelfDualForms o := by
  rw [harmonicSelfDualForms_def, harmonicAntiSelfDualForms_def, harmonicForms_neg_orientation,
    SmoothForm.selfDualForms_neg_orientation]

/-- Reversing the orientation exchanges `harmonicAntiSelfDualForms` and `harmonicSelfDualForms`. -/
@[simp]
theorem harmonicAntiSelfDualForms_neg_orientation (o : Manifold.Orientation I M (Fin (k + k))) :
    harmonicAntiSelfDualForms (-o) = harmonicSelfDualForms o := by
  rw [harmonicAntiSelfDualForms_def, harmonicSelfDualForms_def, harmonicForms_neg_orientation,
    SmoothForm.antiSelfDualForms_neg_orientation]

private theorem selfDualPart_eq_half_add_hodgeStar (o : Manifold.Orientation I M (Fin (k + k)))
    (α : SmoothForm I M ℝ k) :
    SmoothForm.selfDualPart o α = (2⁻¹ : ℝ) • (α + SmoothForm.hodgeStar o rfl α) := by
  apply Subtype.ext
  rw [SmoothForm.coe_selfDualPart, RoughForm.selfDualPart_apply, Submodule.coe_smul,
    Submodule.coe_add, SmoothForm.coe_hodgeStar]

private theorem antiSelfDualPart_eq_half_sub_hodgeStar (o : Manifold.Orientation I M (Fin (k + k)))
    (α : SmoothForm I M ℝ k) :
    SmoothForm.antiSelfDualPart o α = (2⁻¹ : ℝ) • (α - SmoothForm.hodgeStar o rfl α) := by
  apply Subtype.ext
  rw [SmoothForm.coe_antiSelfDualPart, RoughForm.antiSelfDualPart_apply, Submodule.coe_smul,
    Submodule.coe_sub, SmoothForm.coe_hodgeStar]

/-- The self-dual projection `P_+` commutes with the middle-degree Hodge Laplacian `Δ`. -/
theorem SmoothForm.hodgeLaplacian_selfDualPart (o : Manifold.Orientation I M (Fin (k + k)))
    (α : SmoothForm I M ℝ k) :
    SmoothForm.hodgeLaplacian o rfl (SmoothForm.selfDualPart o α) =
      SmoothForm.selfDualPart o (SmoothForm.hodgeLaplacian o rfl α) := by
  rw [selfDualPart_eq_half_add_hodgeStar, selfDualPart_eq_half_add_hodgeStar,
    map_smul, map_add, SmoothForm.hodgeStar_hodgeLaplacian o rfl rfl α]

/-- The anti-self-dual projection `P_-` commutes with the middle-degree Hodge Laplacian `Δ`. -/
theorem SmoothForm.hodgeLaplacian_antiSelfDualPart (o : Manifold.Orientation I M (Fin (k + k)))
    (α : SmoothForm I M ℝ k) :
    SmoothForm.hodgeLaplacian o rfl (SmoothForm.antiSelfDualPart o α) =
      SmoothForm.antiSelfDualPart o (SmoothForm.hodgeLaplacian o rfl α) := by
  rw [antiSelfDualPart_eq_half_sub_hodgeStar, antiSelfDualPart_eq_half_sub_hodgeStar,
    map_smul, map_sub, SmoothForm.hodgeStar_hodgeLaplacian o rfl rfl α]

/-- In even middle degree `k`, `P_+` maps `harmonicForms o rfl` into `harmonicSelfDualForms o`. -/
theorem SmoothForm.selfDualPart_mem_harmonicSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k) {α : SmoothForm I M ℝ k}
    (hα : α ∈ harmonicForms o rfl) :
    SmoothForm.selfDualPart o α ∈ harmonicSelfDualForms o := by
  rw [mem_harmonicSelfDualForms]
  refine ⟨?_, SmoothForm.selfDualPart_mem_selfDualForms o hk α⟩
  rw [mem_harmonicForms, SmoothForm.hodgeLaplacian_selfDualPart,
    (mem_harmonicForms o rfl α).1 hα, map_zero]

/-- In even middle degree `k`, `P_-` maps `harmonicForms o rfl` into
`harmonicAntiSelfDualForms o`. -/
theorem SmoothForm.antiSelfDualPart_mem_harmonicAntiSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k) {α : SmoothForm I M ℝ k}
    (hα : α ∈ harmonicForms o rfl) :
    SmoothForm.antiSelfDualPart o α ∈ harmonicAntiSelfDualForms o := by
  rw [mem_harmonicAntiSelfDualForms]
  refine ⟨?_, SmoothForm.antiSelfDualPart_mem_antiSelfDualForms o hk α⟩
  rw [mem_harmonicForms, SmoothForm.hodgeLaplacian_antiSelfDualPart,
    (mem_harmonicForms o rfl α).1 hα, map_zero]

/-- `harmonicForms o rfl` is invariant under `SmoothForm.selfDualPart o` when `k` is even. -/
theorem SmoothForm.selfDualPart_mem_harmonicForms
    (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k) {α : SmoothForm I M ℝ k}
    (hα : α ∈ harmonicForms o rfl) :
    SmoothForm.selfDualPart o α ∈ harmonicForms o rfl :=
  (SmoothForm.selfDualPart_mem_harmonicSelfDualForms o hk hα).1

/-- `harmonicForms o rfl` is invariant under `SmoothForm.antiSelfDualPart o` when `k` is even. -/
theorem SmoothForm.antiSelfDualPart_mem_harmonicForms
    (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k) {α : SmoothForm I M ℝ k}
    (hα : α ∈ harmonicForms o rfl) :
    SmoothForm.antiSelfDualPart o α ∈ harmonicForms o rfl :=
  (SmoothForm.antiSelfDualPart_mem_harmonicAntiSelfDualForms o hk hα).1

/-- Self-dual and anti-self-dual harmonic forms are disjoint: `ℋ^k_+(M, o) ∩ ℋ^k_-(M, o) = {0}`. -/
theorem disjoint_harmonicSelfDualForms_harmonicAntiSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) :
    Disjoint (harmonicSelfDualForms o) (harmonicAntiSelfDualForms o) :=
  (SmoothForm.disjoint_selfDualForms_antiSelfDualForms o).mono
    (harmonicSelfDualForms_le_selfDualForms o) (harmonicAntiSelfDualForms_le_antiSelfDualForms o)

/-- In even middle degree `k`, `ℋ^k_+(M, o) ⊔ ℋ^k_-(M, o) = ℋ^k(M)`. -/
theorem harmonicSelfDualForms_sup_harmonicAntiSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k) :
    harmonicSelfDualForms o ⊔ harmonicAntiSelfDualForms o = harmonicForms o rfl := by
  refine le_antisymm
    (sup_le (harmonicSelfDualForms_le_harmonicForms o)
      (harmonicAntiSelfDualForms_le_harmonicForms o))
    fun α hα ↦ ?_
  rw [← SmoothForm.selfDualPart_add_antiSelfDualPart o α]
  exact Submodule.add_mem_sup
    (SmoothForm.selfDualPart_mem_harmonicSelfDualForms o hk hα)
    (SmoothForm.antiSelfDualPart_mem_harmonicAntiSelfDualForms o hk hα)

/-- Internal complementation `IsCompl` of `ℋ^k_+(M, o)` and `ℋ^k_-(M, o)` viewed as submodules of
`ℋ^k(M)` for even `k`. -/
theorem isCompl_harmonicSelfDualForms_submoduleOf
    (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k) :
    IsCompl ((harmonicSelfDualForms o).submoduleOf (harmonicForms o rfl))
      ((harmonicAntiSelfDualForms o).submoduleOf (harmonicForms o rfl)) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro ⟨α, hα⟩ ⟨hp, hm⟩
    rw [Submodule.mem_bot]
    exact Subtype.ext (Submodule.disjoint_def.1
      (disjoint_harmonicSelfDualForms_harmonicAntiSelfDualForms o) α hp hm)
  · ext ⟨α, hα⟩
    simp only [Submodule.mem_top, iff_true]
    have hsplit : (⟨α, hα⟩ : harmonicForms o rfl) =
        ⟨SmoothForm.selfDualPart o α, SmoothForm.selfDualPart_mem_harmonicForms o hk hα⟩ +
        ⟨SmoothForm.antiSelfDualPart o α, SmoothForm.antiSelfDualPart_mem_harmonicForms o hk hα⟩ :=
      Subtype.ext (SmoothForm.selfDualPart_add_antiSelfDualPart o α).symm
    rw [hsplit]
    exact Submodule.add_mem_sup
      (SmoothForm.selfDualPart_mem_harmonicSelfDualForms o hk hα)
      (SmoothForm.antiSelfDualPart_mem_harmonicAntiSelfDualForms o hk hα)

/-- Canonical middle-degree `ℝ`-linear splitting isomorphism
`ℋ^k(M) ≃ₗ[ℝ] ℋ^k_+(M, o) × ℋ^k_-(M, o)` sending `α ↦ (P_+ α, P_- α)` with inverse
`(β_+, β_-) ↦ β_+ + β_-`. -/
def harmonicSelfDualDecompEquiv (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k) :
    harmonicForms o rfl ≃ₗ[ℝ] harmonicSelfDualForms o × harmonicAntiSelfDualForms o where
  toFun α :=
    (⟨SmoothForm.selfDualPart o α.val, SmoothForm.selfDualPart_mem_harmonicSelfDualForms o hk
        α.property⟩,
     ⟨SmoothForm.antiSelfDualPart o α.val,
        SmoothForm.antiSelfDualPart_mem_harmonicAntiSelfDualForms o hk α.property⟩)
  invFun p := ⟨p.1.val + p.2.val, add_mem p.1.property.1 p.2.property.1⟩
  map_add' α₁ α₂ := Prod.ext
    (Subtype.ext (map_add (SmoothForm.selfDualPart o) α₁.val α₂.val))
    (Subtype.ext (map_add (SmoothForm.antiSelfDualPart o) α₁.val α₂.val))
  map_smul' c α := Prod.ext
    (Subtype.ext (map_smul (SmoothForm.selfDualPart o) c α.val))
    (Subtype.ext (map_smul (SmoothForm.antiSelfDualPart o) c α.val))
  left_inv α := Subtype.ext (SmoothForm.selfDualPart_add_antiSelfDualPart o α.val)
  right_inv p := by
    rcases p with ⟨⟨βp, hβp⟩, ⟨βm, hβm⟩⟩
    have hp_id : SmoothForm.selfDualPart o βp = βp :=
      (SmoothForm.isProj_selfDualPart o hk).map_id βp hβp.2
    have hm_id : SmoothForm.antiSelfDualPart o βm = βm :=
      (SmoothForm.isProj_antiSelfDualPart o hk).map_id βm hβm.2
    have hp_zero : SmoothForm.selfDualPart o βm = 0 := by
      rw [← LinearMap.mem_ker, SmoothForm.ker_selfDualPart]
      exact hβm.2
    have hm_zero : SmoothForm.antiSelfDualPart o βp = 0 := by
      rw [← LinearMap.mem_ker, SmoothForm.ker_antiSelfDualPart]
      exact hβp.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp [map_add, hp_id, hp_zero]
    · simp [map_add, hm_zero, hm_id]

theorem harmonicSelfDualDecompEquiv_def (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k)
    (α : harmonicForms o rfl) :
    harmonicSelfDualDecompEquiv o hk α =
      (⟨SmoothForm.selfDualPart o α.val,
          SmoothForm.selfDualPart_mem_harmonicSelfDualForms o hk α.property⟩,
       ⟨SmoothForm.antiSelfDualPart o α.val,
          SmoothForm.antiSelfDualPart_mem_harmonicAntiSelfDualForms o hk α.property⟩) := by
  rfl

@[simp, grind =]
theorem coe_fst_harmonicSelfDualDecompEquiv (o : Manifold.Orientation I M (Fin (k + k)))
    (hk : Even k) (α : harmonicForms o rfl) :
    ((harmonicSelfDualDecompEquiv o hk α).1 : SmoothForm I M ℝ k) =
      SmoothForm.selfDualPart o α.val := by
  rfl

@[simp, grind =]
theorem coe_snd_harmonicSelfDualDecompEquiv (o : Manifold.Orientation I M (Fin (k + k)))
    (hk : Even k) (α : harmonicForms o rfl) :
    ((harmonicSelfDualDecompEquiv o hk α).2 : SmoothForm I M ℝ k) =
      SmoothForm.antiSelfDualPart o α.val := by
  rfl

@[simp, grind =]
theorem coe_harmonicSelfDualDecompEquiv_symm (o : Manifold.Orientation I M (Fin (k + k)))
    (hk : Even k) (p : harmonicSelfDualForms o × harmonicAntiSelfDualForms o) :
    ((harmonicSelfDualDecompEquiv o hk).symm p : SmoothForm I M ℝ k) = p.1.val + p.2.val := by
  rfl

/-- Whenever `harmonicForms o rfl` is finite-dimensional over `ℝ` (`k` even), its dimension is the
sum of the self-dual and anti-self-dual harmonic dimensions. -/
theorem finrank_harmonicForms_eq_add_selfDual (o : Manifold.Orientation I M (Fin (k + k)))
    (hk : Even k) [Module.Finite ℝ (harmonicForms o rfl)] :
    Module.finrank ℝ (harmonicForms o rfl) =
      Module.finrank ℝ (harmonicSelfDualForms o) +
        Module.finrank ℝ (harmonicAntiSelfDualForms o) := by
  have _ : Module.Finite ℝ (harmonicSelfDualForms o) :=
    Submodule.finiteDimensional_of_le (harmonicSelfDualForms_le_harmonicForms o)
  have _ : Module.Finite ℝ (harmonicAntiSelfDualForms o) :=
    Submodule.finiteDimensional_of_le (harmonicAntiSelfDualForms_le_harmonicForms o)
  rw [(harmonicSelfDualDecompEquiv o hk).finrank_eq, Module.finrank_prod]

section CompactSelfDual

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- On a compact Hausdorff boundaryless oriented Riemannian manifold of middle dimension `k + k`,
every closed self-dual `k`-form is automatically harmonic:
`ℋ^k_+(M, o) = Z^k(M) ∩ Ω^k_+(M, o)`. -/
theorem harmonicSelfDualForms_eq_closedForms_inf_selfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) :
    harmonicSelfDualForms o = closedForms I M k ⊓ SmoothForm.selfDualForms o := by
  refine le_antisymm
    (inf_le_inf_right _ (harmonicForms_le_closedForms o rfl))
    fun α hα ↦ ?_
  obtain ⟨hclosed, hsd⟩ := Submodule.mem_inf.1 hα
  rw [mem_harmonicSelfDualForms]
  refine ⟨?_, hsd⟩
  rcases k with _ | j
  · rwa [harmonicForms_zero_eq_closedForms_harmonic o rfl]
  · rw [mem_harmonicForms_add_one_iff o rfl α]
    have hd : mextDerivₗ I (j + 1) α = 0 := (mem_closedForms_iff_mextDerivₗ_eq_zero I α).1 hclosed
    refine ⟨hd, ?_⟩
    exact (SmoothForm.codifferential_eq_zero_iff_mextDerivₗ_hodgeStar_eq_zero o rfl α).2
      (by rwa [SmoothForm.mem_selfDualForms.1 hsd])

/-- On a compact Hausdorff boundaryless oriented Riemannian manifold of middle dimension `k + k`,
every closed anti-self-dual `k`-form is automatically harmonic:
`ℋ^k_-(M, o) = Z^k(M) ∩ Ω^k_-(M, o)`. -/
theorem harmonicAntiSelfDualForms_eq_closedForms_inf_antiSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) :
    harmonicAntiSelfDualForms o = closedForms I M k ⊓ SmoothForm.antiSelfDualForms o := by
  rw [← harmonicSelfDualForms_neg_orientation o,
    harmonicSelfDualForms_eq_closedForms_inf_selfDualForms (-o),
    SmoothForm.selfDualForms_neg_orientation]

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- Cup-wedge orthogonality: on an oriented smooth Riemannian manifold of middle dimension
`k + k`, `∫_M α_+ ∧ α_- = 0` for all `α_+ ∈ ℋ^k_+(M, o)` and `α_- ∈ ℋ^k_-(M, o)`. -/
theorem integralTopForm_wedge_selfDual_antiSelfDual_eq_zero
    (o : Manifold.Orientation I M (Fin (k + k))) {αp αm : SmoothForm I M ℝ k}
    (hαp : αp ∈ harmonicSelfDualForms o) (hαm : αm ∈ harmonicAntiSelfDualForms o) :
    integralTopForm o (SmoothForm.wedge αp αm).val = 0 := by
  have hzero : (SmoothForm.wedge αp αm).val = 0 := by
    funext x
    ext v
    have hstar : SmoothForm.hodgeStar o rfl αm = -αm := SmoothForm.mem_antiSelfDualForms.1 hαm.2
    have hneg : αm = -SmoothForm.hodgeStar o rfl αm := by rw [hstar, neg_neg]
    have hw :=
      congrFun (SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o rfl αp αm) x
    have horth : alternatingFormInner (TangentSpace I x) k (αp.val x) (αm.val x) = 0 :=
      RoughForm.alternatingFormInner_eq_zero_of_mem_selfDualForms o
        (SmoothForm.coe_mem_selfDualForms_iff.2 hαp.2)
        (SmoothForm.coe_mem_antiSelfDualForms_iff.2 hαm.2) x
    rw [hneg, map_neg, Submodule.coe_neg, Pi.neg_apply, neg_apply]
    have hv : (SmoothForm.wedge αp (SmoothForm.hodgeStar o rfl αm)).val x v = 0 := by
      have hcast := congrArg (fun A : TangentSpace I x [⋀^Fin (k + k)]→L[ℝ] ℝ ↦ A v) hw
      simpa [horth] using hcast.symm
    rw [hv, neg_zero]
    rfl
  rw [hzero, integralTopForm_zero]

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- Positive cup-wedge formula on `ℋ^k_+(M, o)`: `∫_M α_+ ∧ α_+ = ∫_M |α_+|^2 vol_o`. -/
theorem integralTopForm_wedge_self_of_mem_harmonicSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) {αp : SmoothForm I M ℝ k}
    (hαp : αp ∈ harmonicSelfDualForms o) :
    integralTopForm o (SmoothForm.wedge αp αp).val =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (αp.val x) (αp.val x) •
        riemannianVolumeForm o x) := by
  congr 1
  rw [SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o rfl αp αp,
    SmoothForm.mem_selfDualForms.1 hαp.2]
  rfl

/-- For every `α_+ ∈ ℋ^k_+(M, o)`, `∫_M α_+ ∧ α_+ ≥ 0`. -/
theorem integralTopForm_wedge_self_nonneg_of_mem_harmonicSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) {αp : SmoothForm I M ℝ k}
    (hαp : αp ∈ harmonicSelfDualForms o) :
    0 ≤ integralTopForm o (SmoothForm.wedge αp αp).val := by
  rw [integralTopForm_wedge_self_of_mem_harmonicSelfDualForms o hαp,
    ← harmonicForms.poincarePairing_hodgeStar_eq_integralTopForm o rfl ⟨αp, hαp.1⟩ ⟨αp, hαp.1⟩]
  exact harmonicForms.poincarePairing_hodgeStar_self_nonneg o rfl ⟨αp, hαp.1⟩

/-- Strict positivity on `ℋ^k_+(M, o)` for `k ≥ 1`: if `α_+ ≠ 0`, then `∫_M α_+ ∧ α_+ > 0`. -/
theorem integralTopForm_wedge_self_pos_of_mem_harmonicSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) (hk₀ : 0 < k) {αp : SmoothForm I M ℝ k}
    (hαp : αp ∈ harmonicSelfDualForms o) (hne : αp ≠ 0) :
    0 < integralTopForm o (SmoothForm.wedge αp αp).val := by
  have _ : NeZero (k + k) := ⟨by omega⟩
  rw [integralTopForm_wedge_self_of_mem_harmonicSelfDualForms o hαp,
    ← harmonicForms.poincarePairing_hodgeStar_eq_integralTopForm o rfl ⟨αp, hαp.1⟩ ⟨αp, hαp.1⟩]
  exact harmonicForms.poincarePairing_hodgeStar_self_pos o rfl fun h ↦ hne (congrArg Subtype.val h)

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- Negative cup-wedge formula on `ℋ^k_-(M, o)`: `∫_M α_- ∧ α_- = -∫_M |α_-|^2 vol_o`. -/
theorem integralTopForm_wedge_self_of_mem_harmonicAntiSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) {αm : SmoothForm I M ℝ k}
    (hαm : αm ∈ harmonicAntiSelfDualForms o) :
    integralTopForm o (SmoothForm.wedge αm αm).val =
      -integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (αm.val x) (αm.val x) •
        riemannianVolumeForm o x) := by
  have hneg : (SmoothForm.wedge αm αm).val =
      -(fun x ↦ alternatingFormInner (TangentSpace I x) k (αm.val x) (αm.val x) •
        riemannianVolumeForm o x) := by
    have hcast : ∀ φ : SmoothForm I M ℝ (k + k),
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) rfl φ = φ :=
      fun _ ↦ rfl
    rw [SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o rfl αm αm,
      SmoothForm.mem_antiSelfDualForms.1 hαm.2, map_neg, hcast, Submodule.coe_neg, neg_neg]
  rw [hneg, ← neg_one_smul ℝ, integralTopForm_smul, neg_one_mul]

/-- For every `α_- ∈ ℋ^k_-(M, o)`, `∫_M α_- ∧ α_- ≤ 0`. -/
theorem integralTopForm_wedge_self_nonpos_of_mem_harmonicAntiSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) {αm : SmoothForm I M ℝ k}
    (hαm : αm ∈ harmonicAntiSelfDualForms o) :
    integralTopForm o (SmoothForm.wedge αm αm).val ≤ 0 := by
  rw [integralTopForm_wedge_self_of_mem_harmonicAntiSelfDualForms o hαm, neg_nonpos,
    ← harmonicForms.poincarePairing_hodgeStar_eq_integralTopForm o rfl ⟨αm, hαm.1⟩ ⟨αm, hαm.1⟩]
  exact harmonicForms.poincarePairing_hodgeStar_self_nonneg o rfl ⟨αm, hαm.1⟩

/-- Strict negativity on `ℋ^k_-(M, o)` for `k ≥ 1`: if `α_- ≠ 0`, then `∫_M α_- ∧ α_- < 0`. -/
theorem integralTopForm_wedge_self_neg_of_mem_harmonicAntiSelfDualForms
    (o : Manifold.Orientation I M (Fin (k + k))) (hk₀ : 0 < k) {αm : SmoothForm I M ℝ k}
    (hαm : αm ∈ harmonicAntiSelfDualForms o) (hne : αm ≠ 0) :
    integralTopForm o (SmoothForm.wedge αm αm).val < 0 := by
  have _ : NeZero (k + k) := ⟨by omega⟩
  rw [integralTopForm_wedge_self_of_mem_harmonicAntiSelfDualForms o hαm, neg_lt_zero,
    ← harmonicForms.poincarePairing_hodgeStar_eq_integralTopForm o rfl ⟨αm, hαm.1⟩ ⟨αm, hαm.1⟩]
  exact harmonicForms.poincarePairing_hodgeStar_self_pos o rfl fun h ↦ hne (congrArg Subtype.val h)

/-- On a compact Hausdorff boundaryless oriented Riemannian manifold of middle dimension `k + k`,
the images of `ℋ^k_+(M, o)` and `ℋ^k_-(M, o)` in `H^k_dR(M)` under
`harmonicForms.toDeRhamCohomology` intersect trivially. -/
theorem disjoint_map_toDeRhamCohomology_harmonicSelfDual_antiSelfDual
    (o : Manifold.Orientation I M (Fin (k + k))) :
    Disjoint
      (((harmonicSelfDualForms o).submoduleOf (harmonicForms o rfl)).map
        (harmonicForms.toDeRhamCohomology o rfl))
      (((harmonicAntiSelfDualForms o).submoduleOf (harmonicForms o rfl)).map
        (harmonicForms.toDeRhamCohomology o rfl)) := by
  refine Submodule.disjoint_map (harmonicForms.toDeRhamCohomology_injective o rfl) ?_
  rw [Submodule.disjoint_def]
  rintro ⟨α, _⟩ hp hm
  exact Subtype.ext (Submodule.disjoint_def.1
    (disjoint_harmonicSelfDualForms_harmonicAntiSelfDualForms o) α hp hm)

end CompactSelfDual

end MiddleDegreeSelfDual

end TauCeti
