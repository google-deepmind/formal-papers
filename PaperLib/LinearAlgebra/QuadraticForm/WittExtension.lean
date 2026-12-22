/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension

import Mathlib.Data.ZMod.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.QuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Witt's Extension Theorem for Arbitrary Subspaces

Over a field `K` with `[Invertible (2 : K)]`, `TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension`
proves Witt's extension theorem (`QuadraticMap.IsometryEquiv.exists_extension`) assuming that the
source subspace `W` is regular (`(Q.restrict W).Nondegenerate`), with no assumption on the ambient
form `Q`.

This module establishes the complementary full-generality **Witt extension theorem for arbitrary
(possibly degenerate or isotropic) subspaces** of a finite-dimensional nondegenerate quadratic space
`(V, Q)`, together with its matrix orthogonal-group specialization and exact hypothesis-sharpness
witnesses:

* `QuadraticMap.IsometryEquiv.exists_extension_of_nondegenerate`,
  `QuadraticMap.IsometryEquiv.extensionOfNondegenerate`,
  `QuadraticMap.IsometryEquiv.extensionOfNondegenerate_apply`: any isometry between arbitrary
  subspaces `W, W' ≤ V` of a finite-dimensional nondegenerate quadratic space `(V, Q)` extends to
  a global self-isometry `e : Q.IsometryEquiv Q`.
* `QuadraticMap.Isometry.exists_extension_of_nondegenerate`: injective-isometry version for
  `f : (Q.restrict W) →qᵢ Q`.
* `QuadraticMap.exists_isometryEquiv_apply_eq_of_polarBilin_eq`: extension for linearly
  independent families `u, v : ι → V` having identical polar Gram pairings.
* `Matrix.exists_orthogonalGroup_mulVec_eq_of_dotProduct_eq`: any two linearly independent families
  `u, v : ι → n → K` with identical pairwise dot products are related by a matrix
  `A ∈ Matrix.orthogonalGroup n K`.
* **Exact sharpness and isotropic witnesses**:
  - Over `ZMod 5`, the 1D subspace spanned by `![1, 2]` is isotropic (degenerate), `O(2, ZMod 5)`
    maps `![1, 2]` to `![2, 1]`, while `SO(2, ZMod 5)` cannot
    (`Matrix.exists_orthogonalGroup_zmod5_mulVec_eq`,
    `Matrix.not_exists_specialOrthogonalGroup_zmod5_mulVec_eq`).
  - Over `ℚ`, the degenerate ambient form `Q(x) = x₀ x₁` on `ℚ³` fails `Q.Nondegenerate` and
    admits isometric 1D subspaces `ℚ ∙ ![1, 0, 0]` and `ℚ ∙ ![0, 0, 1]` that cannot extend to
    `Q.IsometryEquiv Q` (`QuadraticMap.not_exists_extension_ratDegenerateAmbientForm`).
  - Over `ZMod 2`, the defective form `Q(x) = x₀ x₁ + x₂²` on `(ZMod 2)³` satisfies
    `Q.Nondegenerate`, yet isometric 1D subspaces `(ZMod 2) ∙ ![1, 1, 0]` and
    `(ZMod 2) ∙ ![0, 0, 1]` cannot extend to `Q.IsometryEquiv Q`, showing `[Invertible (2 : K)]`
    is sharp (`QuadraticMap.not_exists_extension_f2DefectiveNondegenerateForm`).

## References

* David Covert, Derrick Hart, Alex Iosevich, Ignacio Uriarte-Tuero, *An analog of the
  Furstenberg-Katznelson-Weiss theorem on triangles in sets of positive density in finite field
  geometries*, arXiv:0804.4894 (2008) (source licensed under CC BY 3.0).
-/

public section

namespace QuadraticMap

universe u v w

section WittExtension

variable {K : Type u} [Field K] [Invertible (2 : K)]
  {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem exists_dual_isotropic_of_mem_radical
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {W : Submodule K V}
    {eW : W} (heW_rad : eW ∈ (Q.restrict W).radical) (heW_ne : eW ≠ 0)
    {W₁ : Submodule K W} (hW₁ : IsCompl (K ∙ eW) W₁) :
    ∃ u : V, u ∈ LinearMap.BilinForm.orthogonal Q.polarBilin (W₁.map W.subtype) ∧
      Q.polarBilin (eW : V) u = 1 ∧ Q u = 0 ∧ u ∉ W := by
  let B : LinearMap.BilinForm K V := Q.polarBilin
  have hB : B.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mpr hQ
  let U₁ : Submodule K V := W₁.map W.subtype
  have hU₁_le : U₁ ≤ W := by
    rintro _ ⟨w₁, _, rfl⟩
    exact w₁.property
  have he_not_mem_U₁ : (eW : V) ∉ U₁ := by
    rintro ⟨z, hz, hz_eq⟩
    have hze : z = eW := Subtype.coe_injective hz_eq
    rw [hze] at hz
    have hbot : eW ∈ (⊥ : Submodule K W) :=
      hW₁.inf_eq_bot ▸ ⟨Submodule.mem_span_singleton_self _, hz⟩
    exact heW_ne ((Submodule.mem_bot K).mp hbot)
  have hU₁_lt : U₁ < W := lt_of_le_of_ne hU₁_le fun h ↦ he_not_mem_U₁ (by rw [h]; exact eW.property)
  have hrank_lt : Module.finrank K (B.orthogonal W) < Module.finrank K (B.orthogonal U₁) := by
    rw [B.finrank_orthogonal hB W, B.finrank_orthogonal hB U₁]
    have hlt := Submodule.finrank_lt_finrank_of_lt hU₁_lt
    have hle := Submodule.finrank_le W
    omega
  have hnot_le : ¬ B.orthogonal U₁ ≤ B.orthogonal W := fun h ↦
    Nat.not_lt.mpr (Submodule.finrank_mono h) hrank_lt
  obtain ⟨y, hyU₁, hyW⟩ := not_le_iff_exists_mem_notMem.mp hnot_le
  have hBey_ne : B (eW : V) y ≠ 0 := by
    intro hBey
    apply hyW
    intro w hw
    have hw_top : (⟨w, hw⟩ : W) ∈ (K ∙ eW) ⊔ W₁ := hW₁.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨a, ha, w₁, hw₁, hsum⟩ := Submodule.mem_sup.mp hw_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    have hw_eq : w = c • (eW : V) + (w₁ : V) := congrArg Subtype.val hsum.symm
    rw [hw_eq, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hBey, mul_zero, zero_add]
    exact hyU₁ (w₁ : V) ⟨w₁, hw₁, rfl⟩
  have hQe : Q (eW : V) = 0 := (QuadraticMap.mem_radical_iff'.mp heW_rad).1
  have hBe : ∀ w : W, B (eW : V) (w : V) = 0 := fun w ↦ by
    have hker := (QuadraticMap.radical_eq_ker_polarBilin (Q := Q.restrict W)).le heW_rad
    have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hker) w
    simp only [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
      LinearMap.zero_apply] at h0
    exact h0
  let y₁ : V := (B (eW : V) y)⁻¹ • y
  have hy₁U₁ : y₁ ∈ B.orthogonal U₁ := Submodule.smul_mem _ _ hyU₁
  have heU₁ : (eW : V) ∈ B.orthogonal U₁ := by
    rintro _ ⟨w₁, _, rfl⟩
    rw [Q.isSymm_polarBilin.eq]
    exact hBe w₁
  let u : V := y₁ - (Q y₁) • (eW : V)
  have huU₁ : u ∈ B.orthogonal U₁ := Submodule.sub_mem _ hy₁U₁ (Submodule.smul_mem _ _ heU₁)
  have hBe_y₁ : B (eW : V) y₁ = 1 := by
    simp [y₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hBey_ne]
  have hBeu : B (eW : V) u = 1 := by
    simp only [u, map_sub, map_smul, smul_eq_mul, hBe_y₁, hBe eW, mul_zero, sub_zero]
  have hQu : Q u = 0 := by
    have hu_eq : u = y₁ + (-Q y₁) • (eW : V) := by simp only [u, sub_eq_add_neg, neg_smul]
    rw [hu_eq, QuadraticMap.map_add Q y₁ ((-Q y₁) • (eW : V)),
      QuadraticMap.map_smul Q (-Q y₁) (eW : V), hQe, smul_zero, add_zero,
      QuadraticMap.polar_smul_right, smul_eq_mul, ← QuadraticMap.polarBilin_apply_apply,
      Q.isSymm_polarBilin.eq y₁ (eW : V)]
    change Q y₁ + (-Q y₁) * B (eW : V) y₁ = 0
    rw [hBe_y₁]
    ring
  have hu_not_mem : u ∉ W := by
    intro huW
    have h0 := hBe ⟨u, huW⟩
    rw [hBeu] at h0
    exact one_ne_zero h0
  exact ⟨u, huU₁, hBeu, hQu, hu_not_mem⟩

private theorem isCompl_map_linearEquiv {R : Type*} [Ring R] {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') {A B : Submodule R M} (h : IsCompl A B) :
    IsCompl (A.map e.toLinearMap) (B.map e.toLinearMap) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hab' : a = b := e.injective hab.symm
    subst hab'
    have hbot : a = 0 := Submodule.disjoint_def.mp h.disjoint a ha hb
    simp [hbot]
  · rw [codisjoint_iff, ← Submodule.map_sup, h.sup_eq_top, Submodule.map_top]
    exact LinearEquiv.range e

private noncomputable def supSpanEquiv {K' : Type*} [Field K'] {V' : Type*}
    [AddCommGroup V'] [Module K' V'] (W : Submodule K' V') {u : V'} (hu : u ∉ W) :
    (W × K') ≃ₗ[K'] ↥(W ⊔ K' ∙ u) := by
  let g : (W × K') →ₗ[K'] V' := W.subtype.coprod (LinearMap.toSpanSingleton K' V' u)
  have hker : LinearMap.ker g = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨w, c⟩ hwc
    have hsum : (w : V') + c • u = 0 := by simpa [g] using hwc
    by_cases hc : c = 0
    · subst hc
      simp only [zero_smul, add_zero, ZeroMemClass.coe_eq_zero] at hsum
      simp [hsum]
    · have hcu : c • u ∈ W := by
        rw [eq_neg_of_add_eq_zero_right hsum]
        exact neg_mem w.property
      have huW : u ∈ W := by
        simpa [inv_smul_smul₀ hc] using W.smul_mem c⁻¹ hcu
      exact (hu huW).elim
  have hrange : LinearMap.range g = W ⊔ K' ∙ u := by
    apply le_antisymm
    · rintro _ ⟨⟨w, c⟩, rfl⟩
      exact Submodule.add_mem _ (Submodule.mem_sup_left w.property)
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self u)))
    · refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · intro w hw
        exact ⟨(⟨w, hw⟩, 0), by simp [g]⟩
      · rintro _ rfl
        exact ⟨(0, 1), by simp [g]⟩
  exact (LinearEquiv.ofInjective g (LinearMap.ker_eq_bot.mp hker)).trans
    (LinearEquiv.ofEq _ _ hrange)

private theorem supSpanEquiv_apply_coe {K' : Type*} [Field K'] {V' : Type*}
    [AddCommGroup V'] [Module K' V'] (W : Submodule K' V') {u : V'} (hu : u ∉ W)
    (w : W) (c : K') :
    (supSpanEquiv W hu (w, c) : V') = (w : V') + c • u := by
  simp [supSpanEquiv]

private theorem exists_extension_of_nondegenerate_aux
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) :
    ∀ r : ℕ, ∀ (W W' : Submodule K V),
      Module.finrank K (Q.restrict W).radical ≤ r →
      (f : (Q.restrict W).IsometryEquiv (Q.restrict W')) →
      ∃ e : Q.IsometryEquiv Q, ∀ x : W, e (x : V) = (f x : V) := by
  intro r
  induction r with
  | zero =>
    intro W W' hr f
    have hrad : (Q.restrict W).radical = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
    exact f.exists_extension (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hrad)
  | succ r ih =>
    intro W W' hr f
    by_cases h0 : Module.finrank K (Q.restrict W).radical ≤ r
    · exact ih W W' h0 f
    · have hpos : 0 < Module.finrank K (Q.restrict W).radical := by omega
      have hne_bot : (Q.restrict W).radical ≠ ⊥ := fun h ↦ by
        rw [h, finrank_bot] at hpos
        exact Nat.lt_irrefl 0 hpos
      obtain ⟨eW, heW_rad, heW_ne⟩ := (Submodule.ne_bot_iff _).mp hne_bot
      obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl (K ∙ eW)
      obtain ⟨u, huU₁, hBeu, hQu, hu_not_mem⟩ :=
        exists_dual_isotropic_of_mem_radical hQ heW_rad heW_ne hW₁
      let eW' : W' := f eW
      have heW'_rad : eW' ∈ (Q.restrict W').radical := by
        rw [← f.map_radical]
        exact ⟨eW, heW_rad, rfl⟩
      have heW'_ne : eW' ≠ 0 := by
        simpa [eW'] using (map_ne_zero_iff f f.injective).mpr heW_ne
      let W₁' : Submodule K W' := W₁.map f.toLinearMap
      have hW₁' : IsCompl (K ∙ eW') W₁' := by
        have hspan : (K ∙ eW).map f.toLinearMap = K ∙ eW' := by
          simp [Submodule.map_span, eW']
        simpa only [hspan] using isCompl_map_linearEquiv f.toLinearEquiv hW₁
      obtain ⟨v, hvU₁', hBe'v, hQv, hv_not_mem⟩ :=
        exists_dual_isotropic_of_mem_radical hQ heW'_rad heW'_ne hW₁'
      let W_ext : Submodule K V := W ⊔ K ∙ u
      let W'_ext : Submodule K V := W' ⊔ K ∙ v
      let eL : (W × K) ≃ₗ[K] W_ext := supSpanEquiv W hu_not_mem
      let eR : (W' × K) ≃ₗ[K] W'_ext := supSpanEquiv W' hv_not_mem
      let f_lin : W_ext ≃ₗ[K] W'_ext :=
        eL.symm.trans ((f.toLinearEquiv.prodCongr (LinearEquiv.refl K K)).trans eR)
      have hf_lin_apply (w : W) (c : K) :
          (f_lin (eL (w, c)) : V) = (f w : V) + c • v := by
        simp only [f_lin, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, IsometryEquiv.coe_toLinearEquiv]
        exact supSpanEquiv_apply_coe W' hv_not_mem (f w) c
      have hmap_ext : ∀ x : W_ext, Q (f_lin x : V) = Q (x : V) := by
        intro x
        obtain ⟨⟨w, c⟩, rfl⟩ := eL.surjective x
        have hw_top : w ∈ (K ∙ eW) ⊔ W₁ := hW₁.sup_eq_top.symm ▸ Submodule.mem_top
        obtain ⟨a_elem, ha, w₁, hw₁, hw_eq⟩ := Submodule.mem_sup.mp hw_top
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha
        have hw_val : (w : V) = a • (eW : V) + (w₁ : V) := congrArg Subtype.val hw_eq.symm
        have hfw_val : (f w : V) = a • (eW' : V) + (f w₁ : V) := by
          have hfw : f w = a • eW' + f w₁ := by
            rw [← hw_eq, map_add, map_smul]
          exact congrArg Subtype.val hfw
        have hBu : QuadraticMap.polar Q (w : V) u = a := by
          rw [← Q.polarBilin_apply_apply, hw_val, map_add, LinearMap.add_apply, map_smul,
            LinearMap.smul_apply, smul_eq_mul, hBeu, mul_one]
          have hw₁u : Q.polarBilin (w₁ : V) u = 0 := huU₁ (w₁ : V) ⟨w₁, hw₁, rfl⟩
          rw [hw₁u, add_zero]
        have hBv : QuadraticMap.polar Q (f w : V) v = a := by
          rw [← Q.polarBilin_apply_apply, hfw_val, map_add, LinearMap.add_apply, map_smul,
            LinearMap.smul_apply, smul_eq_mul, hBe'v, mul_one]
          have hfw₁v : Q.polarBilin (f w₁ : V) v = 0 :=
            hvU₁' (f w₁ : V) ⟨f w₁, ⟨w₁, hw₁, rfl⟩, rfl⟩
          rw [hfw₁v, add_zero]
        have hfwQ : Q (f w : V) = Q (w : V) := by
          simpa only [QuadraticMap.restrict_apply] using f.map_app w
        rw [hf_lin_apply, supSpanEquiv_apply_coe, QuadraticMap.map_add Q (f w : V) (c • v),
          QuadraticMap.map_add Q (w : V) (c • u)]
        simp only [QuadraticMap.map_smul, hQv, hQu, smul_zero, add_zero,
          QuadraticMap.polar_smul_right, hBv, hBu, hfwQ]
      let f_ext : (Q.restrict W_ext).IsometryEquiv (Q.restrict W'_ext) :=
        { f_lin with
          map_app' := fun x ↦ by
            simpa only [QuadraticMap.restrict_apply, LinearEquiv.toFun_eq_coe] using hmap_ext x }
      have hrad_lt :
          Module.finrank K (Q.restrict W_ext).radical <
            Module.finrank K (Q.restrict W).radical := by
        let R_ext : Submodule K V := ((Q.restrict W_ext).radical).map W_ext.subtype
        let R_W : Submodule K V := ((Q.restrict W).radical).map W.subtype
        have hR_le : R_ext ≤ R_W := by
          rintro _ ⟨x, hx, rfl⟩
          obtain ⟨⟨w, b⟩, hx_eq⟩ := eL.surjective x
          subst hx_eq
          have hx_val : (eL (w, b) : V) = (w : V) + b • u :=
            supSpanEquiv_apply_coe W hu_not_mem w b
          have hw_top : w ∈ (K ∙ eW) ⊔ W₁ := hW₁.sup_eq_top.symm ▸ Submodule.mem_top
          obtain ⟨a_elem, ha, w₁, hw₁, hw_eq⟩ := Submodule.mem_sup.mp hw_top
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha
          have hw_val : (w : V) = a • (eW : V) + (w₁ : V) := congrArg Subtype.val hw_eq.symm
          have hx_polar : ∀ z ∈ W_ext, Q.polarBilin (eL (w, b) : V) z = 0 := by
            intro z hz
            have hker := (QuadraticMap.radical_eq_ker_polarBilin (Q := Q.restrict W_ext)).le hx
            have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hker) ⟨z, hz⟩
            simpa only [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
              LinearMap.zero_apply] using h0
          have hBe_w : ∀ w' : W, Q.polarBilin (eW : V) (w' : V) = 0 := fun w' ↦ by
            have hker := (QuadraticMap.radical_eq_ker_polarBilin (Q := Q.restrict W)).le heW_rad
            have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hker) w'
            simpa only [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
              LinearMap.zero_apply] using h0
          have hb0 : b = 0 := by
            have h1 := hx_polar (eW : V) (Submodule.mem_sup_left eW.property)
            rw [hx_val, hw_val, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
              map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
              smul_eq_mul, hBe_w eW, Q.isSymm_polarBilin.eq (w₁ : V) (eW : V), hBe_w w₁,
              Q.isSymm_polarBilin.eq u (eW : V), hBeu] at h1
            simpa using h1
          have ha0 : a = 0 := by
            have h1 := hx_polar u (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
            rw [hx_val, hb0, zero_smul, add_zero, hw_val, map_add, LinearMap.add_apply, map_smul,
              LinearMap.smul_apply, smul_eq_mul, hBeu, mul_one,
              huU₁ (w₁ : V) ⟨w₁, hw₁, rfl⟩, add_zero] at h1
            exact h1
          have hw₁_rad : w₁ ∈ (Q.restrict W).radical := by
            rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker]
            ext w'
            have h1 := hx_polar (w' : V) (Submodule.mem_sup_left w'.property)
            rw [hx_val, hb0, zero_smul, add_zero, hw_val, ha0, zero_smul, zero_add] at h1
            simpa only [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
              LinearMap.zero_apply] using h1
          have hx_eq_w₁ : (eL (w, b) : V) = (w₁ : V) := by
            rw [hx_val, hb0, zero_smul, add_zero, hw_val, ha0, zero_smul, zero_add]
          change (eL (w, b) : V) ∈ R_W
          rw [hx_eq_w₁]
          exact ⟨w₁, hw₁_rad, rfl⟩
        have he_mem : (eW : V) ∈ R_W := ⟨eW, heW_rad, rfl⟩
        have he_not_mem : (eW : V) ∉ R_ext := by
          rintro ⟨x, hx, hx_eq⟩
          have hker := (QuadraticMap.radical_eq_ker_polarBilin (Q := Q.restrict W_ext)).le hx
          have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hker)
            ⟨u, Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)⟩
          simp only [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
            LinearMap.zero_apply] at h0
          change Q.polarBilin (x : V) u = 0 at h0
          rw [show (x : V) = (eW : V) from hx_eq, hBeu] at h0
          exact one_ne_zero h0
        have hR_lt : R_ext < R_W := lt_of_le_of_ne hR_le fun h ↦ he_not_mem (h ▸ he_mem)
        have hlt := Submodule.finrank_lt_finrank_of_lt hR_lt
        simpa only [R_ext, R_W, Submodule.finrank_map_subtype_eq] using hlt
      obtain ⟨e, he⟩ := ih W_ext W'_ext (by omega) f_ext
      refine ⟨e, fun x ↦ ?_⟩
      have hx_ext := he (eL (x, 0))
      have hLx : (eL (x, 0) : V) = (x : V) := by
        simpa only [zero_smul, add_zero] using supSpanEquiv_apply_coe W hu_not_mem x 0
      have hRx : (f_ext (eL (x, 0)) : V) = (f x : V) := by
        change (f_lin (eL (x, 0)) : V) = (f x : V)
        simpa only [zero_smul, add_zero] using hf_lin_apply x 0
      rwa [hLx, hRx] at hx_ext

/-- **Witt's extension theorem for arbitrary subspaces.** Over a field `K` in which `2` is
invertible, any isometric equivalence between two arbitrary (possibly degenerate or isotropic)
subspaces of a finite-dimensional nondegenerate quadratic space `(V, Q)` extends to an ambient
isometry `e : Q.IsometryEquiv Q`. -/
theorem IsometryEquiv.exists_extension_of_nondegenerate
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {W W' : Submodule K V}
    (f : (Q.restrict W).IsometryEquiv (Q.restrict W')) :
    ∃ e : Q.IsometryEquiv Q, ∀ x : W, e (x : V) = (f x : V) :=
  exists_extension_of_nondegenerate_aux hQ (Module.finrank K (Q.restrict W).radical) W W' le_rfl f

/-- A chosen global isometry extending an isometry between arbitrary subspaces of a
finite-dimensional nondegenerate quadratic space. -/
noncomputable def IsometryEquiv.extensionOfNondegenerate
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {W W' : Submodule K V}
    (f : (Q.restrict W).IsometryEquiv (Q.restrict W')) : Q.IsometryEquiv Q :=
  (f.exists_extension_of_nondegenerate hQ).choose

/-- Witt's chosen extension agrees with the given subspace isometry on `W`. -/
@[simp]
theorem IsometryEquiv.extensionOfNondegenerate_apply
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {W W' : Submodule K V}
    (f : (Q.restrict W).IsometryEquiv (Q.restrict W')) (x : W) :
    f.extensionOfNondegenerate hQ (x : V) = (f x : V) :=
  (f.exists_extension_of_nondegenerate hQ).choose_spec x

/-- **Witt's extension theorem for injective isometries.** Every injective quadratic isometry
`f : (Q.restrict W) →qᵢ Q` out of an arbitrary subspace `W` of a finite-dimensional nondegenerate
quadratic space extends to a global self-isometry `e : Q.IsometryEquiv Q`. Injectivity is
essential when `W` is degenerate, since a map collapsing the radical of `Q.restrict W` still
preserves `Q`. -/
theorem Isometry.exists_extension_of_nondegenerate
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {W : Submodule K V}
    (f : (Q.restrict W) →qᵢ Q) (hf : Function.Injective f) :
    ∃ e : Q.IsometryEquiv Q, ∀ x : W, e (x : V) = f x := by
  let f_equiv : (Q.restrict W).IsometryEquiv (Q.restrict (LinearMap.range f.toLinearMap)) :=
    { LinearEquiv.ofInjective f.toLinearMap hf with
      map_app' := fun x ↦ by
        simp [QuadraticMap.restrict_apply] }
  obtain ⟨e, he⟩ := f_equiv.exists_extension_of_nondegenerate hQ
  refine ⟨e, fun x ↦ ?_⟩
  exact (he x).trans rfl

/-- **Witt's extension theorem for linearly independent families.** Any two linearly independent
families `u, v : ι → V` in a finite-dimensional nondegenerate quadratic space with identical
pairwise polar pairings are carried into one another by a global isometry `e : Q.IsometryEquiv Q`.
-/
theorem exists_isometryEquiv_apply_eq_of_polarBilin_eq
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {ι : Type w} {u v : ι → V}
    (hu : LinearIndependent K u) (hv : LinearIndependent K v)
    (hpolar : ∀ i j, Q.polarBilin (u i) (u j) = Q.polarBilin (v i) (v j)) :
    ∃ e : Q.IsometryEquiv Q, ∀ i, e (u i) = v i := by
  let W : Submodule K V := Submodule.span K (Set.range u)
  let W' : Submodule K V := Submodule.span K (Set.range v)
  let bu : Module.Basis ι K W := Module.Basis.span hu
  let bv : Module.Basis ι K W' := Module.Basis.span hv
  let f₀ : W ≃ₗ[K] W' := bu.equiv bv (Equiv.refl ι)
  have hbu_apply (i : ι) : (bu i : V) = u i :=
    congrArg Subtype.val (Module.Basis.span_apply hu i)
  have hbv_apply (i : ι) : (bv i : V) = v i :=
    congrArg Subtype.val (Module.Basis.span_apply hv i)
  have hf₀_apply (i : ι) : (f₀ (bu i) : V) = v i := by
    change ((bu.equiv bv (Equiv.refl ι) (bu i) : W') : V) = v i
    rw [bu.equiv_apply, Equiv.refl_apply, hbv_apply]
  have hB : ((Q.restrict W').polarBilin).compl₁₂ f₀.toLinearMap f₀.toLinearMap =
      (Q.restrict W).polarBilin := by
    refine bu.ext fun i ↦ bu.ext fun j ↦ ?_
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
      QuadraticMap.polarBilin_restrict,
      LinearMap.domRestrict₁₂_apply]
    rw [hf₀_apply i, hf₀_apply j, hbu_apply i, hbu_apply j]
    exact (hpolar i j).symm
  have h2 : IsUnit (2 : K) := isUnit_of_invertible (2 : K)
  let f : (Q.restrict W).IsometryEquiv (Q.restrict W') :=
    { f₀ with
      map_app' := fun x ↦ by
        have hp := LinearMap.congr_fun₂ hB x x
        simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
          QuadraticMap.polarBilin_restrict,
          LinearMap.domRestrict₁₂_apply, QuadraticMap.polarBilin_apply_apply,
          QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at hp
        exact h2.mul_left_cancel hp }
  obtain ⟨e, he⟩ := f.exists_extension_of_nondegenerate hQ
  refine ⟨e, fun i ↦ ?_⟩
  have hfb : (f (bu i) : V) = v i := hf₀_apply i
  rw [← hbu_apply i, he (bu i), hfb]

end WittExtension

end QuadraticMap

namespace Matrix

universe u v w

/-- **Matrix Witt extension for dot-product preserving families.** Over a field `K` in which `2`
is invertible, if `u, v : ι → n → K` are two linearly independent families with identical pairwise
dot products `u i ⬝ᵥ u j = v i ⬝ᵥ v j`, then there exists an orthogonal matrix
`A : Matrix.orthogonalGroup n K` satisfying `A *ᵥ u i = v i` for all `i`. -/
theorem exists_orthogonalGroup_mulVec_eq_of_dotProduct_eq
    {K : Type u} [Field K] [Invertible (2 : K)]
    {n : Type v} [Fintype n] [DecidableEq n] {ι : Type w}
    {u v : ι → n → K} (hu : LinearIndependent K u) (hv : LinearIndependent K v)
    (hdot : ∀ i j, u i ⬝ᵥ u j = v i ⬝ᵥ v j) :
    ∃ A : Matrix.orthogonalGroup n K, ∀ i, (A : Matrix n n K) *ᵥ u i = v i := by
  let Q : QuadraticForm K (n → K) := Matrix.toQuadraticForm' (1 : Matrix n n K)
  have hQ_ker : Q.polarBilin.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    ext i
    have h0 := LinearMap.congr_fun hx (Pi.single i 1)
    simp only [Q, QuadraticMap.polarBilin_apply_apply, TauCeti.polar_toQuadraticForm'_one,
      LinearMap.zero_apply, dotProduct_single, mul_one] at h0
    exact (isUnit_of_invertible (2 : K)).mul_right_eq_zero.mp h0
  have hQ : Q.Nondegenerate := QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot hQ_ker
  have hpolar : ∀ i j, Q.polarBilin (u i) (u j) = Q.polarBilin (v i) (v j) := fun i j ↦ by
    simp only [Q, QuadraticMap.polarBilin_apply_apply, TauCeti.polar_toQuadraticForm'_one,
      hdot i j]
  obtain ⟨e, he⟩ := QuadraticMap.exists_isometryEquiv_apply_eq_of_polarBilin_eq hQ hu hv hpolar
  let h2 : IsSMulRegular K (2 : K) := (isUnit_of_invertible (2 : K)).isSMulRegular K
  let g := (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q).symm e
  let A : Matrix.orthogonalGroup n K := TauCeti.standardOrthogonalGroupEquiv h2 g
  refine ⟨A, fun i ↦ ?_⟩
  have hA : ((TauCeti.standardOrthogonalGroupEquiv h2).symm A : (n → K) ≃ₗ[K] (n → K)) (u i) =
      (A : Matrix n n K) *ᵥ u i :=
    TauCeti.standardOrthogonalGroupEquiv_symm_apply h2 A (u i)
  have hg : (TauCeti.standardOrthogonalGroupEquiv h2).symm A = g :=
    (TauCeti.standardOrthogonalGroupEquiv h2).symm_apply_apply g
  have hge : ((g : (n → K) ≃ₗ[K] (n → K)) : (n → K) → (n → K)) = ⇑e :=
    TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm Q e
  rw [← hA, hg]
  exact (congrFun hge (u i)).trans (he i)

end Matrix

section SharpnessAndWitnesses

namespace QuadraticMap

/-- Over `ZMod 5`, the 1-dimensional subspace spanned by the isotropic vector `![1, 2]` is
degenerate for the standard sum-of-squares form, so regular-subspace Witt extension does not
apply to it. -/
theorem not_nondegenerate_restrict_zmod5_isotropic :
    ¬ ((Matrix.toQuadraticForm' (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))).restrict
      (ZMod 5 ∙ (![1, 2] : Fin 2 → ZMod 5))).Nondegenerate := by
  intro hnd
  let Q : QuadraticForm (ZMod 5) (Fin 2 → ZMod 5) :=
    Matrix.toQuadraticForm' (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
  let W : Submodule (ZMod 5) (Fin 2 → ZMod 5) := ZMod 5 ∙ (![1, 2] : Fin 2 → ZMod 5)
  let u : W := ⟨![1, 2], Submodule.mem_span_singleton_self _⟩
  have h12_iso : (![1, 2] : Fin 2 → ZMod 5) ⬝ᵥ (![1, 2] : Fin 2 → ZMod 5) = 0 := by decide
  have hu_rad : u ∈ (Q.restrict W).radical := by
    rw [QuadraticMap.mem_radical_iff']
    refine ⟨?_, fun y ↦ ?_⟩
    · simp only [QuadraticMap.restrict_apply, Q, u, TauCeti.toQuadraticForm'_one_apply]
      exact h12_iso
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.property
      have hy : (y : Fin 2 → ZMod 5) = c • ![1, 2] := hc.symm
      simp only [QuadraticMap.restrict_apply, Submodule.coe_add, Q, u, hy,
        TauCeti.toQuadraticForm'_one_apply]
      rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_dotProduct, h12_iso]
      simp
  rw [hnd.radical_eq_bot, Submodule.mem_bot] at hu_rad
  have h1 := congrFun (congrArg Subtype.val hu_rad) 0
  change (1 : ZMod 5) = 0 at h1
  revert h1
  decide

/-- Degenerate ambient form over `ℚ`: `Q(x) = x 0 * x 1` on `Fin 3 → ℚ`. -/
@[expose] def ratDegenerateAmbientForm : QuadraticForm ℚ (Fin 3 → ℚ) :=
  QuadraticMap.proj (R := ℚ) (A := ℚ) (0 : Fin 3) (1 : Fin 3)

/-- Definitional formula for `QuadraticMap.ratDegenerateAmbientForm`. -/
theorem ratDegenerateAmbientForm_def :
    ratDegenerateAmbientForm = QuadraticMap.proj (R := ℚ) (A := ℚ) (0 : Fin 3) (1 : Fin 3) :=
  rfl

@[simp, grind =]
theorem ratDegenerateAmbientForm_apply (x : Fin 3 → ℚ) :
    ratDegenerateAmbientForm x = x 0 * x 1 := rfl

/-- `ratDegenerateAmbientForm` is degenerate: `![0, 0, 1]` lies in its radical. -/
theorem not_nondegenerate_ratDegenerateAmbientForm :
    ¬ ratDegenerateAmbientForm.Nondegenerate := by
  intro hnd
  have hrad : (![0, 0, 1] : Fin 3 → ℚ) ∈ ratDegenerateAmbientForm.radical := by
    rw [QuadraticMap.mem_radical_iff']
    have h0 : (![0, 0, 1] : Fin 3 → ℚ) 0 = 0 := rfl
    have h1 : (![0, 0, 1] : Fin 3 → ℚ) 1 = 0 := rfl
    refine ⟨?_, fun y ↦ ?_⟩
    · simp only [ratDegenerateAmbientForm_apply, h0, h1, mul_zero]
    · simp only [ratDegenerateAmbientForm_apply, Pi.add_apply, h0, h1, zero_add]
  rw [hnd.radical_eq_bot, Submodule.mem_bot] at hrad
  have h2 := congrFun hrad 2
  change (1 : ℚ) = 0 at h2
  norm_num at h2

/-- Sharpness of ambient nondegeneracy: for `ratDegenerateAmbientForm` on `Fin 3 → ℚ`, the 1D
subspaces `ℚ ∙ ![1, 0, 0]` and `ℚ ∙ ![0, 0, 1]` are isometric, yet no subspace isometry between
them extends to `ratDegenerateAmbientForm.IsometryEquiv ratDegenerateAmbientForm`. -/
theorem not_exists_extension_ratDegenerateAmbientForm :
    Nonempty ((ratDegenerateAmbientForm.restrict (ℚ ∙ (![1, 0, 0] : Fin 3 → ℚ))).IsometryEquiv
        (ratDegenerateAmbientForm.restrict (ℚ ∙ (![0, 0, 1] : Fin 3 → ℚ)))) ∧
      ∀ f : (ratDegenerateAmbientForm.restrict (ℚ ∙ (![1, 0, 0] : Fin 3 → ℚ))).IsometryEquiv
          (ratDegenerateAmbientForm.restrict (ℚ ∙ (![0, 0, 1] : Fin 3 → ℚ))),
        ¬ ∃ e : ratDegenerateAmbientForm.IsometryEquiv ratDegenerateAmbientForm,
          ∀ x : ↥(ℚ ∙ (![1, 0, 0] : Fin 3 → ℚ)), e (x : Fin 3 → ℚ) = (f x : Fin 3 → ℚ) := by
  let u : Fin 3 → ℚ := ![1, 0, 0]
  let v : Fin 3 → ℚ := ![0, 0, 1]
  have hu0 : u 0 = 1 := rfl
  have hu1 : u 1 = 0 := rfl
  have hv0 : v 0 = 0 := rfl
  have hv1 : v 1 = 0 := rfl
  have hv2 : v 2 = 1 := rfl
  let g : ↥(ℚ ∙ u) ≃ₗ[ℚ] ↥(ℚ ∙ v) :=
    { toFun := fun x ↦
        ⟨(x : Fin 3 → ℚ) 0 • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)⟩
      invFun := fun y ↦
        ⟨(y : Fin 3 → ℚ) 2 • u, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [add_smul])
      map_smul' := fun c x ↦ Subtype.ext (by simp [smul_eq_mul, mul_smul])
      left_inv := fun x ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
        have hx : (x : Fin 3 → ℚ) = c • u := hc.symm
        apply Subtype.ext
        change (((x : Fin 3 → ℚ) 0 • v) 2) • u = (x : Fin 3 → ℚ)
        rw [hx]
        simp [hu0, hv2]
      right_inv := fun y ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.property
        have hy : (y : Fin 3 → ℚ) = c • v := hc.symm
        apply Subtype.ext
        change (((y : Fin 3 → ℚ) 2 • u) 0) • v = (y : Fin 3 → ℚ)
        rw [hy]
        simp [hv2, hu0] }
  refine ⟨⟨{ g with map_app' := fun x ↦ ?_ }⟩, fun f ⟨e, he⟩ ↦ ?_⟩
  · have hq : ∀ w : Fin 3 → ℚ, w ∈ ℚ ∙ u → ratDegenerateAmbientForm w = 0 := by
      rintro w hw
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw
      simp [hu1]
    have hq' : ∀ w : Fin 3 → ℚ, w ∈ ℚ ∙ v → ratDegenerateAmbientForm w = 0 := by
      rintro w hw
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw
      simp [hv0]
    simp only [QuadraticMap.restrict_apply, LinearEquiv.toFun_eq_coe]
    rw [hq' _ (g x).property, hq _ x.property]
  · let x₀ : ↥(ℚ ∙ u) := ⟨u, Submodule.mem_span_singleton_self u⟩
    have hfx_rad : (f x₀ : Fin 3 → ℚ) ∈ ratDegenerateAmbientForm.radical := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (f x₀).property
      rw [← hc, show (![0, 0, 1] : Fin 3 → ℚ) = v from rfl, QuadraticMap.mem_radical_iff']
      refine ⟨?_, fun y ↦ ?_⟩
      · simp only [ratDegenerateAmbientForm_apply, Pi.smul_apply, smul_eq_mul, hv0, mul_zero,
          zero_mul]
      · simp only [ratDegenerateAmbientForm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hv0, hv1, mul_zero, zero_add]
    have hu_rad : u ∈ ratDegenerateAmbientForm.radical := by
      have hmem : e u ∈ ratDegenerateAmbientForm.radical := by
        simpa [x₀, he x₀] using hfx_rad
      have hsymm : e.symm (e u) ∈ ratDegenerateAmbientForm.radical := by
        rw [← e.symm.map_radical]
        exact ⟨e u, hmem, rfl⟩
      simpa using hsymm
    have hbad := (QuadraticMap.mem_radical_iff'.mp hu_rad).2 ![0, 1, 0]
    have hy0 : (![0, 1, 0] : Fin 3 → ℚ) 0 = 0 := rfl
    have hy1 : (![0, 1, 0] : Fin 3 → ℚ) 1 = 1 := rfl
    simp only [ratDegenerateAmbientForm_apply, Pi.add_apply, hu0, hu1, hy0, hy1] at hbad
    norm_num at hbad

/-- Defective nondegenerate quadratic form over `ZMod 2`: `Q(x) = x 0 * x 1 + x 2 * x 2` on
`Fin 3 → ZMod 2`. Its radical is trivial and its polar bilinear kernel has rank `1`, so it
satisfies `QuadraticMap.Nondegenerate`. -/
@[expose] def f2DefectiveNondegenerateForm : QuadraticForm (ZMod 2) (Fin 3 → ZMod 2) :=
  QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 3) (1 : Fin 3) +
    QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (2 : Fin 3) (2 : Fin 3)

/-- Definitional formula for `QuadraticMap.f2DefectiveNondegenerateForm`. -/
theorem f2DefectiveNondegenerateForm_def :
    f2DefectiveNondegenerateForm =
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 3) (1 : Fin 3) +
        QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (2 : Fin 3) (2 : Fin 3) :=
  rfl

@[simp, grind =]
theorem f2DefectiveNondegenerateForm_apply (x : Fin 3 → ZMod 2) :
    f2DefectiveNondegenerateForm x = x 0 * x 1 + x 2 * x 2 := rfl

/-- `f2DefectiveNondegenerateForm` is `Nondegenerate` in characteristic `2` despite having a
1-dimensional polar bilinear kernel. -/
theorem nondegenerate_f2DefectiveNondegenerateForm :
    f2DefectiveNondegenerateForm.Nondegenerate := by
  refine ⟨Submodule.eq_bot_iff _ |>.mpr fun x hx ↦ ?_, ?_⟩
  · obtain ⟨hx0, hadd⟩ := QuadraticMap.mem_radical_iff'.mp hx
    have h100 := hadd ![1, 0, 0]
    have h010 := hadd ![0, 1, 0]
    have he10 : (![1, 0, 0] : Fin 3 → ZMod 2) 0 = 1 := rfl
    have he11 : (![1, 0, 0] : Fin 3 → ZMod 2) 1 = 0 := rfl
    have he12 : (![1, 0, 0] : Fin 3 → ZMod 2) 2 = 0 := rfl
    have he20 : (![0, 1, 0] : Fin 3 → ZMod 2) 0 = 0 := rfl
    have he21 : (![0, 1, 0] : Fin 3 → ZMod 2) 1 = 1 := rfl
    have he22 : (![0, 1, 0] : Fin 3 → ZMod 2) 2 = 0 := rfl
    simp only [f2DefectiveNondegenerateForm_apply, Pi.add_apply,
      he10, he11, he12, he20, he21, he22, add_zero, mul_zero, zero_mul] at hx0 h100 h010
    have hx1 : x 1 = 0 := by
      have : ∀ a b c : ZMod 2, a * b + c * c = 0 → (a + 1) * b + c * c = 0 → b = 0 := by decide
      exact this (x 0) (x 1) (x 2) hx0 h100
    have hx0' : x 0 = 0 := by
      have : ∀ a b c : ZMod 2, a * b + c * c = 0 → a * (b + 1) + c * c = 0 → a = 0 := by decide
      exact this (x 0) (x 1) (x 2) hx0 h010
    have hx2 : x 2 = 0 := by
      rw [hx1, mul_zero, zero_add] at hx0
      have : ∀ c : ZMod 2, c * c = 0 → c = 0 := by decide
      exact this (x 2) hx0
    ext i
    fin_cases i <;> simp [hx0', hx1, hx2]
  · have hle : f2DefectiveNondegenerateForm.polarBilin.ker ≤
        ZMod 2 ∙ (![0, 0, 1] : Fin 3 → ZMod 2) := by
      intro x hx
      have h100 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ![1, 0, 0]
      have h010 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ![0, 1, 0]
      have he10 : (![1, 0, 0] : Fin 3 → ZMod 2) 0 = 1 := rfl
      have he11 : (![1, 0, 0] : Fin 3 → ZMod 2) 1 = 0 := rfl
      have he12 : (![1, 0, 0] : Fin 3 → ZMod 2) 2 = 0 := rfl
      have he20 : (![0, 1, 0] : Fin 3 → ZMod 2) 0 = 0 := rfl
      have he21 : (![0, 1, 0] : Fin 3 → ZMod 2) 1 = 1 := rfl
      have he22 : (![0, 1, 0] : Fin 3 → ZMod 2) 2 = 0 := rfl
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        f2DefectiveNondegenerateForm_apply, Pi.add_apply, he10, he11, he12, he20, he21, he22,
        add_zero, mul_zero, zero_mul, LinearMap.zero_apply] at h100 h010
      have hx1 : x 1 = 0 := by
        have : ∀ a b c : ZMod 2, (a + 1) * b + c * c - (a * b + c * c) - 0 = 0 → b = 0 := by
          decide
        exact this (x 0) (x 1) (x 2) h100
      have hx0 : x 0 = 0 := by
        have : ∀ a b c : ZMod 2, a * (b + 1) + c * c - (a * b + c * c) - 0 = 0 → a = 0 := by
          decide
        exact this (x 0) (x 1) (x 2) h010
      refine Submodule.mem_span_singleton.mpr ⟨x 2, ?_⟩
      ext i
      fin_cases i <;> simp [hx0, hx1]
    exact (Submodule.rank_mono hle).trans ((rank_span_le _).trans (by simp))

/-- Sharpness of `[Invertible (2 : K)]`: over `ZMod 2`, `f2DefectiveNondegenerateForm` is
`Nondegenerate`, yet the isometric 1D subspaces `(ZMod 2) ∙ ![1, 1, 0]` and
`(ZMod 2) ∙ ![0, 0, 1]` admit no extension to `f2DefectiveNondegenerateForm.IsometryEquiv`. -/
theorem not_exists_extension_f2DefectiveNondegenerateForm :
    Nonempty ((f2DefectiveNondegenerateForm.restrict
        (ZMod 2 ∙ (![1, 1, 0] : Fin 3 → ZMod 2))).IsometryEquiv
        (f2DefectiveNondegenerateForm.restrict (ZMod 2 ∙ (![0, 0, 1] : Fin 3 → ZMod 2)))) ∧
      ∀ f : (f2DefectiveNondegenerateForm.restrict
          (ZMod 2 ∙ (![1, 1, 0] : Fin 3 → ZMod 2))).IsometryEquiv
          (f2DefectiveNondegenerateForm.restrict (ZMod 2 ∙ (![0, 0, 1] : Fin 3 → ZMod 2))),
        ¬ ∃ e : f2DefectiveNondegenerateForm.IsometryEquiv f2DefectiveNondegenerateForm,
          ∀ x : ↥(ZMod 2 ∙ (![1, 1, 0] : Fin 3 → ZMod 2)),
            e (x : Fin 3 → ZMod 2) = (f x : Fin 3 → ZMod 2) := by
  let u : Fin 3 → ZMod 2 := ![1, 1, 0]
  let v : Fin 3 → ZMod 2 := ![0, 0, 1]
  have hu0 : u 0 = 1 := rfl
  have hv2 : v 2 = 1 := rfl
  let g : ↥(ZMod 2 ∙ u) ≃ₗ[ZMod 2] ↥(ZMod 2 ∙ v) :=
    { toFun := fun x ↦
        ⟨(x : Fin 3 → ZMod 2) 0 • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)⟩
      invFun := fun y ↦
        ⟨(y : Fin 3 → ZMod 2) 2 • u, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [add_smul])
      map_smul' := fun c x ↦ Subtype.ext (by simp [smul_eq_mul, mul_smul])
      left_inv := fun x ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
        have hx : (x : Fin 3 → ZMod 2) = c • u := hc.symm
        apply Subtype.ext
        change (((x : Fin 3 → ZMod 2) 0 • v) 2) • u = (x : Fin 3 → ZMod 2)
        rw [hx]
        simp [hu0, hv2]
      right_inv := fun y ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.property
        have hy : (y : Fin 3 → ZMod 2) = c • v := hc.symm
        apply Subtype.ext
        change (((y : Fin 3 → ZMod 2) 2 • u) 0) • v = (y : Fin 3 → ZMod 2)
        rw [hy]
        simp [hv2, hu0] }
  refine ⟨⟨{ g with map_app' := fun x ↦ ?_ }⟩, fun f ⟨e, he⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
    have hgx : (g x : Fin 3 → ZMod 2) = c • v := by
      change (x : Fin 3 → ZMod 2) 0 • v = c • v
      rw [← hc]
      simp
    have hx_val : (x : Fin 3 → ZMod 2) = c • u := hc.symm
    have hQu : f2DefectiveNondegenerateForm u = 1 := by decide
    have hQv : f2DefectiveNondegenerateForm v = 1 := by decide
    simp only [QuadraticMap.restrict_apply, LinearEquiv.toFun_eq_coe, hgx, hx_val,
      QuadraticMap.map_smul, hQu, hQv]
  · let x₀ : ↥(ZMod 2 ∙ u) := ⟨u, Submodule.mem_span_singleton_self u⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (f x₀).property
    have hv0 : v 0 = 0 := rfl
    have hv1 : v 1 = 0 := rfl
    have hker : (f x₀ : Fin 3 → ZMod 2) ∈ f2DefectiveNondegenerateForm.polarBilin.ker := by
      rw [LinearMap.mem_ker, ← hc, show (![0, 0, 1] : Fin 3 → ZMod 2) = v from rfl]
      apply LinearMap.ext
      intro y
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
      simp only [f2DefectiveNondegenerateForm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hv0, hv1, hv2, mul_zero, zero_add, LinearMap.zero_apply]
      have hz2 : ∀ a d : ZMod 2, (a + d) * (a + d) - a * a - d * d = 0 := by decide
      calc
        y 0 * y 1 + (c * 1 + y 2) * (c * 1 + y 2) - c * 1 * (c * 1) -
            (y 0 * y 1 + y 2 * y 2) =
          (c + y 2) * (c + y 2) - c * c - y 2 * y 2 := by ring
        _ = 0 := hz2 c (y 2)
    have hpolar0 : QuadraticMap.polar f2DefectiveNondegenerateForm u ![1, 0, 0] = 0 := by
      have h1 := LinearMap.congr_fun (LinearMap.mem_ker.mp hker) (e ![1, 0, 0])
      rw [QuadraticMap.polarBilin_apply_apply, ← he x₀, e.polar_apply] at h1
      exact h1
    revert hpolar0
    decide

end QuadraticMap

namespace Matrix

/-- Over `ZMod 5`, there exists an orthogonal matrix in `O(2, ZMod 5)` mapping the nonzero
isotropic vector `![1, 2]` to `![2, 1]`. -/
theorem exists_orthogonalGroup_zmod5_mulVec_eq :
    ∃ A : Matrix.orthogonalGroup (Fin 2) (ZMod 5),
      (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ ![1, 2] = ![2, 1] :=
  ⟨⟨!![0, 1; 1, 0], by rw [Matrix.mem_orthogonalGroup_iff]; decide⟩, by decide⟩

/-- Over `ZMod 5`, no special orthogonal matrix in `SO(2, ZMod 5)` maps `![1, 2]` to `![2, 1]`:
the isotropic lines spanned by `![1, 2]` and `![2, 1]` are distinct eigenspaces of
`SO(2, ZMod 5)`. -/
theorem not_exists_specialOrthogonalGroup_zmod5_mulVec_eq :
    ¬ ∃ B : Matrix.specialOrthogonalGroup (Fin 2) (ZMod 5),
      (B : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ ![1, 2] = ![2, 1] := by
  rintro ⟨B, hB⟩
  have hspec := (Matrix.mem_specialOrthogonalGroup_fin_two_iff).mp B.property
  have h0 := congrFun hB 0
  have h1 := congrFun hB 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one] at h0 h1
  have hrel : (2 : ZMod 5) * 2 - 1 = 0 := by
    calc
      (2 : ZMod 5) * 2 - 1 =
          2 * ((B.val 0 0 + B.val 0 1 * 2) : ZMod 5) - (B.val 1 0 + B.val 1 1 * 2) := by
        rw [h0, h1]
      _ = 2 * (B.val 1 1 + -B.val 1 0 * 2) - (B.val 1 0 + B.val 1 1 * 2) := by
        rw [hspec.1, hspec.2.1]
      _ = 0 := by
        have h5 : ∀ a b : ZMod 5, 2 * (a + -b * 2) - (b + a * 2) = 0 := by decide
        exact h5 (B.val 1 1) (B.val 1 0)
  revert hrel
  decide

end Matrix

end SharpnessAndWitnesses

end
