/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HodgeRegularity

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Analysis.InnerProductSpace.Variational.Compatibility

/-!
# Proof of the Hodge Decomposition and Finite-Dimensionality of Harmonic Forms

This module assembles the two elliptic-PDE pillars (`isCompactOperator_hodgeInc` from
`HodgeCompactness` and `exists_smoothForm_of_weak_laplacian` from `HodgeRegularity`) with the
Fredholm/Gårding variational framework (`IsCompactOperator.finiteDimensional_ker_of_garding` and
`IsCompactOperator.exists_forall_apply_eq_iff_of_garding`) to prove:

* `TauCeti.hodge_decomposition_and_finite_harmonicForms_proof`: for every compact Hausdorff
  boundaryless oriented smooth Riemannian manifold `(M, g, o)` of dimension `m = k + l`,
  `harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤ ∧
   Module.Finite ℝ (harmonicForms o hkl)`.
-/

public section

noncomputable section

open Bundle Module PaperLib Set
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

/-- Every form in the range of the Hodge Laplacian lies in `exactForms ⊔ coexactForms`. -/
private theorem hodgeLaplacian_mem_exactForms_sup_coexactForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    SmoothForm.hodgeLaplacian o hkl α ∈ exactForms I M k ⊔ coexactForms o hkl := by
  rcases k with _ | k' <;> rcases l with _ | l'
  · rw [SmoothForm.hodgeLaplacian_zero_zero]
    exact zero_mem _
  · rw [SmoothForm.hodgeLaplacian_zero_add_one o hkl (by omega)]
    exact Submodule.mem_sup_right ((mem_coexactForms_add_one o hkl _).2 ⟨mextDerivₗ I 0 α, rfl⟩)
  · rw [SmoothForm.hodgeLaplacian_add_one_zero]
    exact Submodule.mem_sup_left (by rw [exactForms_succ]; exact ⟨_, rfl⟩)
  · rw [SmoothForm.hodgeLaplacian_add_one_add_one o hkl (by omega)]
    exact add_mem
      (Submodule.mem_sup_right ((mem_coexactForms_add_one o hkl _).2 ⟨_, rfl⟩))
      (Submodule.mem_sup_left (by rw [exactForms_succ]; exact ⟨_, rfl⟩))

/-- Zero-dimensional case (`m = 0`): every `0`-form is harmonic, and `M` is discrete and compact,
hence finite, so `harmonicForms o hkl` embeds into `M → ℝ` and is finite-dimensional. -/
private theorem hodge_decomposition_and_finite_harmonicForms_zero
    [BoundarylessManifold I M] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 0)) (hkl : k + l = 0) :
    harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤ ∧
      Module.Finite ℝ (harmonicForms o hkl) := by
  obtain rfl : k = 0 := by omega
  obtain rfl : l = 0 := by omega
  have hharm_top : harmonicForms o hkl = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    rw [mem_harmonicForms, SmoothForm.hodgeLaplacian_zero_zero]
  refine ⟨by rw [hharm_top, top_sup_eq, top_sup_eq], ?_⟩
  by_cases hM : IsEmpty M
  · have _ : Subsingleton (harmonicForms o hkl) :=
      ⟨fun φ ψ ↦ Subtype.ext (Subtype.ext (funext fun x ↦ hM.elim x))⟩
    exact Module.Finite.of_surjective (0 : (Fin 0 → ℝ) →ₗ[ℝ] harmonicForms o hkl)
      fun x ↦ ⟨0, Subsingleton.elim _ _⟩
  · rw [not_isEmpty_iff] at hM
    obtain ⟨x₀⟩ := hM
    obtain ⟨c, _⟩ := HodgeChart.exists_hodgeChart o x₀
    have hE_sub : Subsingleton E :=
      c.bE.equivFun.injective.subsingleton
    have hH_sub : Subsingleton H := I.injective.subsingleton
    have hdisc : DiscreteTopology M := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      have hsrc_eq : (chartAt H x).source = {x} := by
        ext y
        constructor
        · intro hy
          have heq : chartAt H x y = chartAt H x x := Subsingleton.elim _ _
          exact (chartAt H x).injOn hy (mem_chart_source H x) heq
        · intro hy
          rw [Set.mem_singleton_iff.1 hy]
          exact mem_chart_source H x
      rw [← hsrc_eq]
      exact (chartAt H x).open_source
    have _ : Finite M := finite_of_compact_of_discrete
    let eval₀ : SmoothForm I M ℝ 0 →ₗ[ℝ] (M → ℝ) :=
      { toFun := fun φ x ↦ φ.val x Fin.elim0
        map_add' := fun φ ψ ↦ by funext x; rfl
        map_smul' := fun r φ ↦ by funext x; rfl }
    have heval₀_inj : Function.Injective eval₀ := by
      intro φ ψ hφψ
      apply Subtype.ext
      funext x
      ext v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      rw [hv]
      exact congrFun hφψ x
    exact Module.Finite.of_injective (eval₀.comp (harmonicForms o hkl).subtype)
      (heval₀_inj.comp Subtype.val_injective)

/-- Positive-dimensional case (`NeZero m`, with Borel measurable structure on `E`): combines
Rellich compactness (`isCompactOperator_hodgeInc`), Gårding's inequality for `hodgeDirichlet`,
Fredholm solvability (`IsCompactOperator.exists_forall_apply_eq_iff_of_garding`), and elliptic
regularity (`exists_smoothForm_of_weak_laplacian`). -/
private theorem hodge_decomposition_and_finite_harmonicForms_pos
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [NeZero m]
    [MeasurableSpace E] [BorelSpace E]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤ ∧
      Module.Finite ℝ (harmonicForms o hkl) := by
  have hcomp : IsCompactOperator (hodgeInc o hkl) := isCompactOperator_hodgeInc o hkl
  have hgarding : ∀ w : HodgeH1 o hkl,
      (1 : ℝ) * ‖w‖ ^ 2 ≤ hodgeDirichlet o hkl w w + 1 * ‖hodgeInc o hkl w‖ ^ 2 := fun w ↦
    (norm_sq_eq_hodgeDirichlet_add o hkl w).le
  have _ : FiniteDimensional ℝ (hodgeDirichlet o hkl).ker :=
    hcomp.finiteDimensional_ker_of_garding zero_lt_one hgarding
  let toKer : harmonicForms o hkl →ₗ[ℝ] (hodgeDirichlet o hkl).ker :=
    { toFun := fun φ ↦ ⟨toV o hkl φ.val, by
        rw [LinearMap.mem_ker]
        ext v
        rw [zero_apply]
        change hodgeDirichlet o hkl (toV o hkl φ.val) v = 0
        rw [hodgeDirichlet_comm, hodgeDirichlet_toV_right,
          (mem_harmonicForms o hkl φ.val).1 φ.property, map_zero, inner_zero_right]⟩
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext (map_add (toV o hkl) φ₁.val φ₂.val)
      map_smul' := fun r φ ↦ Subtype.ext (map_smul (toV o hkl) r φ.val) }
  have htoKer_inj : Function.Injective toKer := by
    intro φ₁ φ₂ hEq
    have hV : toV o hkl φ₁.val = toV o hkl φ₂.val := congrArg Subtype.val hEq
    have hH : toH o hkl φ₁.val = toH o hkl φ₂.val := by
      have := congrArg (hodgeInc o hkl) hV
      simpa only [hodgeInc_toV] using this
    exact Subtype.ext (toH_injective o hkl hH)
  have hfin : Module.Finite ℝ (harmonicForms o hkl) :=
    Module.Finite.of_injective toKer htoKer_inj
  refine ⟨?_, hfin⟩
  let K : Submodule ℝ (HodgeL2 o hkl) := (harmonicForms o hkl).map (toH o hkl)
  have _ : FiniteDimensional ℝ K := Module.Finite.map (harmonicForms o hkl) (toH o hkl)
  have _ : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  rw [eq_top_iff]
  intro η _
  obtain ⟨h, hh_mem, hh_eq⟩ : ∃ h ∈ harmonicForms o hkl,
      toH o hkl h = K.starProjection (toH o hkl η) :=
    Submodule.mem_map.1 (K.starProjection_apply_mem (toH o hkl η))
  let f : SmoothForm I M ℝ k := η - h
  have hf_orth : ∀ γ ∈ harmonicForms o hkl, ⟪toH o hkl f, toH o hkl γ⟫_ℝ = 0 := by
    intro γ hγ
    rw [show toH o hkl f = toH o hkl η - K.starProjection (toH o hkl η) by
      simp [f, map_sub, hh_eq]]
    exact K.starProjection_inner_eq_zero (toH o hkl η) (toH o hkl γ) (Submodule.mem_map_of_mem hγ)
  let ℓ : StrongDual ℝ (HodgeH1 o hkl) := (innerSL ℝ (toH o hkl f)).comp (hodgeInc o hkl)
  have hcompat : ∀ w : HodgeH1 o hkl, (∀ v : HodgeH1 o hkl, hodgeDirichlet o hkl v w = 0) →
      ℓ w = 0 := by
    intro w hw
    have hweak0 : ∀ φ : SmoothForm I M ℝ k,
        ⟪hodgeInc o hkl w, toH o hkl (SmoothForm.hodgeLaplacian o hkl φ)⟫_ℝ =
          ⟪toH o hkl 0, toH o hkl φ⟫_ℝ := fun φ ↦ by
      rw [← hodgeDirichlet_toV_right, hodgeDirichlet_comm, hw (toV o hkl φ), map_zero,
        inner_zero_left]
    obtain ⟨α₀, hα₀_eq, hα₀_lap⟩ :=
      exists_smoothForm_of_weak_laplacian o hkl (hodgeInc o hkl w) 0 hweak0
    change ⟪toH o hkl f, hodgeInc o hkl w⟫_ℝ = 0
    rw [← hα₀_eq]
    exact hf_orth α₀ ((mem_harmonicForms o hkl α₀).2 hα₀_lap)
  obtain ⟨u_V, hu_V⟩ :=
    (hcomp.exists_forall_apply_eq_iff_of_garding zero_lt_one hgarding ℓ).2 hcompat
  have hweak_f : ∀ φ : SmoothForm I M ℝ k,
      ⟪hodgeInc o hkl u_V, toH o hkl (SmoothForm.hodgeLaplacian o hkl φ)⟫_ℝ =
        ⟪toH o hkl f, toH o hkl φ⟫_ℝ := fun φ ↦ by
    rw [← hodgeDirichlet_toV_right, hu_V (toV o hkl φ)]
    simp [ℓ]
  obtain ⟨α, _, hα_lap⟩ :=
    exists_smoothForm_of_weak_laplacian o hkl (hodgeInc o hkl u_V) f hweak_f
  have hdecomp : η = h + SmoothForm.hodgeLaplacian o hkl α := by
    rw [hα_lap]
    simp [f]
  rw [hdecomp, sup_assoc]
  exact Submodule.add_mem_sup hh_mem (hodgeLaplacian_mem_exactForms_sup_coexactForms o hkl α)

/-- Complete proof under standard Lean axioms of
`TauCeti.hodge_decomposition_and_finite_harmonicForms`. -/
theorem hodge_decomposition_and_finite_harmonicForms_proof
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤ ∧
      Module.Finite ℝ (harmonicForms o hkl) := by
  cases m with
  | zero => exact hodge_decomposition_and_finite_harmonicForms_zero o hkl
  | succ m' =>
    have _ : NeZero (m' + 1) := ⟨Nat.succ_ne_zero m'⟩
    exact @hodge_decomposition_and_finite_harmonicForms_pos E H M _ _ _ I _ _ _ _ _ _ (m' + 1) k l
      _ _ _ _ (borel E) (@BorelSpace.mk E _ (borel E) rfl) o hkl

end Helpers

end TauCeti
