/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.DisjointUnion
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.MayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.StarConvex

import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing

/-!
# Harmonic Forms, Hodge Star Duality, and Extreme-Degree Classifications

For an oriented smooth Riemannian manifold $(M, g, o)$ of dimension $m = k + l$, this module
upgrades the smooth Hodge star to a linear isomorphism on smooth forms and on harmonic forms,
establishes star duality between closed and coclosed forms and between exact and coexact subspaces,
identifies the $L^2$-inner product of harmonic representatives on a compact Hausdorff boundaryless
manifold with the Poincaré pairing against compactly supported dual classes, classifies harmonic
$0$-forms and harmonic top-degree $m$-forms via locally constant real functions.

## Main declarations

- `TauCeti.SmoothForm.hodgeStarEquiv`, `TauCeti.SmoothForm.hodgeStar_mem_harmonicForms_iff`,
  `TauCeti.harmonicForms.hodgeStarEquiv`, `TauCeti.harmonicForms.finrank_eq_of_add_eq`:
  bundled $\mathbb{R}$-linear Hodge star isomorphisms on $\Omega^k(M)$ and $\mathcal{H}^k(M)$,
  orientation-reversal negation, and equality of finite complementary harmonic dimensions.
- `TauCeti.SmoothForm.mextDerivₗ_eq_zero_iff_codifferential_hodgeStar_eq_zero`,
  `TauCeti.SmoothForm.codifferential_eq_zero_iff_mextDerivₗ_hodgeStar_eq_zero`,
  `TauCeti.SmoothForm.map_hodgeStar_exactForms`, `TauCeti.SmoothForm.map_hodgeStar_coexactForms`,
  `TauCeti.exactFormsHodgeStarEquivCoexactForms`,
  `TauCeti.coexactFormsHodgeStarEquivExactForms`:
  Hodge star duality between closed and coclosed forms and between exact and coexact subspaces.
- `TauCeti.harmonicForms.hodgeStarToCompactlySupportedClosedForms`,
  `TauCeti.harmonicForms.toCompactlySupportedDeRhamCohomologyDual`,
  `TauCeti.harmonicForms.poincarePairing_hodgeStar_eq_integralTopForm`,
  `TauCeti.harmonicForms.poincarePairing_hodgeStar_self_nonneg`,
  `TauCeti.harmonicForms.poincarePairing_hodgeStar_self_eq_zero_iff`,
  `TauCeti.harmonicForms.poincarePairing_hodgeStar_self_pos`:
  $L^2$-Poincaré pairing formula and nonnegativity / positive definiteness on compact Hausdorff
  boundaryless oriented Riemannian manifolds.
- `TauCeti.harmonicForms_zero_eq_closedForms_harmonic`,
  `TauCeti.harmonicForms.toDeRhamCohomologyZeroEquiv`,
  `TauCeti.harmonicFormsZeroEquivLocallyConstant`, `TauCeti.finrank_harmonicForms_zero`,
  `TauCeti.SmoothForm.riemannianVolumeForm`,
  `TauCeti.SmoothForm.riemannianVolumeForm_mem_harmonicForms`,
  `TauCeti.harmonicFormsTopEquivLocallyConstant`, `TauCeti.finrank_harmonicForms_top_harmonic`,
  `TauCeti.SmoothForm.riemannianVolumeForm_ne_zero`,
  `TauCeti.SmoothForm.deRhamCohomology_mk_riemannianVolumeForm_ne_zero`:
  degree-$0$ and top-degree $m$ harmonic classifications and nonvanishing of $[\mathrm{vol}_o]$.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti

/-! ### 1. Smooth and harmonic Hodge star linear equivalences -/

section HodgeStarEquiv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

private theorem neg_one_pow_sq_eq_one (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

namespace SmoothForm

/-- On an oriented smooth Riemannian manifold of dimension `m = k + l`, the smooth Hodge star
upgrades to an `ℝ`-linear isomorphism `Ω^k(M) ≃ₗ[ℝ] Ω^l(M)` with explicit inverse
`(-1)^(k * l) • ⋆_{o, l, k}`. -/
def hodgeStarEquiv (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℝ k ≃ₗ[ℝ] SmoothForm I M ℝ l :=
  LinearEquiv.ofLinearMap (hodgeStar o hkl)
    ((-1 : ℝ) ^ (k * l) • hodgeStar o (by omega : l + k = m))
    (LinearMap.ext fun β ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
        hodgeStar_hodgeStar o (by omega : l + k = m) hkl, smul_smul, mul_comm l k,
        neg_one_pow_sq_eq_one, one_smul])
    (LinearMap.ext fun α ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hodgeStar_hodgeStar o hkl (by omega : l + k = m), smul_smul,
        neg_one_pow_sq_eq_one, one_smul])

@[simp, grind =]
theorem coe_toLinearMap_hodgeStarEquiv (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    (hodgeStarEquiv o hkl : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l) = hodgeStar o hkl := by
  rfl

@[simp, grind =]
theorem hodgeStarEquiv_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    hodgeStarEquiv o hkl α = hodgeStar o hkl α := by
  rfl

/-- Explicit inverse formula for `SmoothForm.hodgeStarEquiv` along any complementary proof
`hlk : l + k = m`. -/
@[simp, grind =]
theorem hodgeStarEquiv_symm_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (β : SmoothForm I M ℝ l) :
    (hodgeStarEquiv o hkl).symm β = (-1 : ℝ) ^ (k * l) • hodgeStar o hlk β := by
  have hproof : (by omega : l + k = m) = hlk := Subsingleton.elim _ _
  change ((-1 : ℝ) ^ (k * l) • hodgeStar o (by omega : l + k = m)) β = _
  rw [hproof, LinearMap.smul_apply]

/-- Reversing the orientation negates `SmoothForm.hodgeStarEquiv`. -/
theorem hodgeStarEquiv_neg_orientation (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    hodgeStarEquiv (-o) hkl α = -hodgeStarEquiv o hkl α :=
  hodgeStar_neg_orientation o hkl α

/-- The smooth Hodge star is injective. -/
theorem hodgeStar_injective (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Function.Injective (hodgeStar o hkl) :=
  (hodgeStarEquiv o hkl).injective

/-- The smooth Hodge star is surjective. -/
theorem hodgeStar_surjective (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Function.Surjective (hodgeStar o hkl) :=
  (hodgeStarEquiv o hkl).surjective

/-- The smooth Hodge star is bijective. -/
theorem hodgeStar_bijective (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Function.Bijective (hodgeStar o hkl) :=
  (hodgeStarEquiv o hkl).bijective

@[simp, grind =]
theorem hodgeStar_eq_zero_iff (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    hodgeStar o hkl α = 0 ↔ α = 0 :=
  (hodgeStarEquiv o hkl).map_eq_zero_iff

/-- Because the smooth Hodge star commutes with the Hodge Laplacian, `⋆_o α` is harmonic in degree
`l` if and only if `α` is harmonic in degree `k`. -/
@[grind =]
theorem hodgeStar_mem_harmonicForms_iff (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (α : SmoothForm I M ℝ k) :
    hodgeStar o hkl α ∈ harmonicForms o hlk ↔ α ∈ harmonicForms o hkl := by
  rw [mem_harmonicForms, mem_harmonicForms, ← hodgeStar_hodgeLaplacian o hkl hlk α,
    hodgeStar_eq_zero_iff]

/-- `hodgeStarEquiv o hkl α` is harmonic in degree `l` if and only if `α` is harmonic in degree
`k`. -/
@[grind =]
theorem hodgeStarEquiv_mem_harmonicForms_iff (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (α : SmoothForm I M ℝ k) :
    hodgeStarEquiv o hkl α ∈ harmonicForms o hlk ↔ α ∈ harmonicForms o hkl :=
  hodgeStar_mem_harmonicForms_iff o hkl hlk α

/-- The image of `harmonicForms o hkl` under `SmoothForm.hodgeStar o hkl` is
`harmonicForms o hlk`. -/
@[simp]
theorem map_hodgeStar_harmonicForms (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) :
    (harmonicForms o hkl).map (hodgeStar o hkl) = harmonicForms o hlk := by
  ext β
  rw [← coe_toLinearMap_hodgeStarEquiv, Submodule.mem_map_equiv]
  rw [hodgeStarEquiv_symm_apply o hkl hlk β,
    Submodule.smul_mem_iff _ (pow_ne_zero _ (by norm_num))]
  exact hodgeStar_mem_harmonicForms_iff o hlk hkl β

end SmoothForm

/-- Restricting the smooth Hodge star to harmonic forms gives a canonical `ℝ`-linear isomorphism
`ℋ^k(M) ≃ₗ[ℝ] ℋ^l(M)` with explicit inverse `(-1)^(k * l) • ⋆_{o, l, k}`. -/
def harmonicForms.hodgeStarEquiv (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) :
    harmonicForms o hkl ≃ₗ[ℝ] harmonicForms o hlk where
  toFun α := ⟨SmoothForm.hodgeStar o hkl α.val,
    (SmoothForm.hodgeStar_mem_harmonicForms_iff o hkl hlk α.val).2 α.property⟩
  invFun β := ⟨(-1 : ℝ) ^ (k * l) • SmoothForm.hodgeStar o hlk β.val,
    Submodule.smul_mem _ _
      ((SmoothForm.hodgeStar_mem_harmonicForms_iff o hlk hkl β.val).2 β.property)⟩
  map_add' α₁ α₂ := Subtype.ext (map_add (SmoothForm.hodgeStar o hkl) α₁.val α₂.val)
  map_smul' c α := Subtype.ext (map_smul (SmoothForm.hodgeStar o hkl) c α.val)
  left_inv α := Subtype.ext <| by
    simp only [SmoothForm.hodgeStar_hodgeStar o hkl hlk, smul_smul, neg_one_pow_sq_eq_one, one_smul]
  right_inv β := Subtype.ext <| by
    simp only [map_smul, SmoothForm.hodgeStar_hodgeStar o hlk hkl, smul_smul, mul_comm l k,
      neg_one_pow_sq_eq_one, one_smul]

theorem harmonicForms.hodgeStarEquiv_def (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (α : harmonicForms o hkl) :
    harmonicForms.hodgeStarEquiv o hkl hlk α =
      ⟨SmoothForm.hodgeStar o hkl α.val,
        (SmoothForm.hodgeStar_mem_harmonicForms_iff o hkl hlk α.val).2 α.property⟩ := by
  rfl

@[simp, grind =]
theorem harmonicForms.coe_hodgeStarEquiv (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (α : harmonicForms o hkl) :
    (harmonicForms.hodgeStarEquiv o hkl hlk α : SmoothForm I M ℝ l) =
      SmoothForm.hodgeStar o hkl α.val := by
  rfl

@[simp, grind =]
theorem harmonicForms.coe_hodgeStarEquiv_symm (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (β : harmonicForms o hlk) :
    ((harmonicForms.hodgeStarEquiv o hkl hlk).symm β : SmoothForm I M ℝ k) =
      (-1 : ℝ) ^ (k * l) • SmoothForm.hodgeStar o hlk β.val := by
  rfl

/-- Reversing the orientation negates `harmonicForms.hodgeStarEquiv` up to the canonical equality
`harmonicForms (-o) = harmonicForms o`. -/
theorem harmonicForms.hodgeStarEquiv_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (α : harmonicForms (-o) hkl) :
    (harmonicForms.hodgeStarEquiv (-o) hkl hlk α : SmoothForm I M ℝ l) =
      -(harmonicForms.hodgeStarEquiv o hkl hlk
        ⟨α.val, (harmonicForms_neg_orientation o hkl) ▸ α.property⟩ : SmoothForm I M ℝ l) :=
  SmoothForm.hodgeStar_neg_orientation o hkl α.val

/-- Complementary harmonic subspaces have equal `ℝ`-dimension. -/
theorem harmonicForms.finrank_eq_of_add_eq (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) :
    Module.finrank ℝ (harmonicForms o hkl) = Module.finrank ℝ (harmonicForms o hlk) :=
  (harmonicForms.hodgeStarEquiv o hkl hlk).finrank_eq

end HodgeStarEquiv

/-! ### 2. Hodge star duality of closed, coclosed, exact, and coexact subspaces -/

section SubspaceDuality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

namespace SmoothForm

/-- For `k + (l + 1) = m`, a smooth `k`-form `α` has `dα = 0` if and only if its Hodge star
`⋆_o α` is coclosed (`d*(⋆_o α) = 0`). -/
theorem mextDerivₗ_eq_zero_iff_codifferential_hodgeStar_eq_zero
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + (l + 1) = m) (hlk : l + 1 + k = m)
    (α : SmoothForm I M ℝ k) :
    mextDerivₗ I k α = 0 ↔ codifferential o hlk (hodgeStar o hkl α) = 0 := by
  have hkl' : k + 1 + l = m := by omega
  rw [← hodgeStar_eq_zero_iff o hkl' (mextDerivₗ I k α),
    hodgeStar_mextDeriv o hkl hlk hkl' α,
    smul_eq_zero_iff_right (pow_ne_zero _ (by norm_num))]

/-- For `k + (l + 1) = m`, a smooth `k`-form lies in `closedForms I M k` if and only if its Hodge
star is coclosed. -/
theorem mem_closedForms_iff_codifferential_hodgeStar_eq_zero
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + (l + 1) = m) (hlk : l + 1 + k = m)
    (α : SmoothForm I M ℝ k) :
    α ∈ closedForms I M k ↔ codifferential o hlk (hodgeStar o hkl α) = 0 := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero,
    mextDerivₗ_eq_zero_iff_codifferential_hodgeStar_eq_zero o hkl hlk α]

/-- Dually, for `k + 1 + l = m`, a smooth `(k + 1)`-form `β` is coclosed (`d*β = 0`) if and only if
its Hodge star `⋆_o β` is closed (`d(⋆_o β) = 0`). -/
theorem codifferential_eq_zero_iff_mextDerivₗ_hodgeStar_eq_zero
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1)) :
    codifferential o hkl β = 0 ↔ mextDerivₗ I l (hodgeStar o hkl β) = 0 := by
  have hkl' : k + (l + 1) = m := by omega
  rw [← hodgeStar_eq_zero_iff o hkl' (codifferential o hkl β),
    hodgeStar_codifferential o hkl hkl' β,
    smul_eq_zero_iff_right (pow_ne_zero _ (by norm_num))]

/-- For `k + 1 + l = m`, a smooth `(k + 1)`-form is coclosed if and only if its Hodge star belongs
to `closedForms I M l`. -/
theorem codifferential_eq_zero_iff_hodgeStar_mem_closedForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1)) :
    codifferential o hkl β = 0 ↔ hodgeStar o hkl β ∈ closedForms I M l := by
  rw [codifferential_eq_zero_iff_mextDerivₗ_hodgeStar_eq_zero o hkl β,
    mem_closedForms_iff_mextDerivₗ_eq_zero]

/-- The Hodge star maps the exact subspace `exactForms I M k` onto the coexact subspace
`coexactForms o hlk` (`k + l = m`). -/
@[simp]
theorem map_hodgeStar_exactForms (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) :
    (exactForms I M k).map (hodgeStar o hkl) = coexactForms o hlk := by
  rcases k with _ | j
  · rw [exactForms_zero, Submodule.map_bot, coexactForms_zero o hlk]
  · have hlj1 : l + (j + 1) = m := hlk
    have hlj1' : l + 1 + j = m := by omega
    have hj1l : j + 1 + l = m := hkl
    have hjl1 : j + (l + 1) = m := by omega
    rw [exactForms_succ, coexactForms_add_one o hlj1]
    ext η
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
      refine ⟨(-1 : ℝ) ^ (j + 1) • hodgeStar o hjl1 γ, ?_⟩
      rw [map_smul, ← hodgeStar_mextDeriv o hjl1 (by omega : l + 1 + j = m) hj1l γ]
    · rintro ⟨ψ, rfl⟩
      set γ : SmoothForm I M ℝ j := (-1 : ℝ) ^ (j + 1 + (l + 1) * j) • hodgeStar o hlj1' ψ
      refine ⟨mextDerivₗ I j γ, ⟨γ, rfl⟩, ?_⟩
      have hstarγ : hodgeStar o hjl1 γ = (-1 : ℝ) ^ (j + 1) • ψ := by
        simp only [γ, map_smul, hodgeStar_hodgeStar o hlj1' hjl1 ψ, smul_smul, ← pow_add]
        have heven : (-1 : ℝ) ^ ((j + 1 + (l + 1) * j) + (l + 1) * j) = (-1 : ℝ) ^ (j + 1) := by
          rw [add_assoc, ← two_mul, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        rw [heven]
      rw [hodgeStar_mextDeriv o hjl1 (by omega : l + 1 + j = m) hj1l γ, hstarγ, map_smul, smul_smul,
        neg_one_pow_sq_eq_one, one_smul]

/-- The Hodge star maps the coexact subspace `coexactForms o hkl` onto the exact subspace
`exactForms I M l` (`k + l = m`). -/
@[simp]
theorem map_hodgeStar_coexactForms (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    (coexactForms o hkl).map (hodgeStar o hkl) = exactForms I M l := by
  have hlk : l + k = m := by omega
  rw [← map_hodgeStar_exactForms o hlk hkl, ← Submodule.map_comp]
  have hcomp : hodgeStar o hkl ∘ₗ hodgeStar o hlk =
      (-1 : ℝ) ^ (l * k) • (LinearMap.id : SmoothForm I M ℝ l →ₗ[ℝ] SmoothForm I M ℝ l) :=
    LinearMap.ext fun α ↦ hodgeStar_hodgeStar o hlk hkl α
  rw [hcomp, Submodule.map_smul _ _ _ (pow_ne_zero _ (by norm_num)), Submodule.map_id]

end SmoothForm

/-- Bundled `ℝ`-linear isomorphism `B^k(M) ≃ₗ[ℝ] B*_l(M)` induced by the smooth Hodge star for
`k + l = m`. -/
def exactFormsHodgeStarEquivCoexactForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) :
    exactForms I M k ≃ₗ[ℝ] coexactForms o hlk where
  toFun α := ⟨SmoothForm.hodgeStar o hkl α.val, by
    rw [← SmoothForm.map_hodgeStar_exactForms o hkl hlk]
    exact Submodule.mem_map_of_mem α.property⟩
  invFun β := ⟨(-1 : ℝ) ^ (k * l) • SmoothForm.hodgeStar o hlk β.val,
    Submodule.smul_mem _ _ <| by
      rw [← SmoothForm.map_hodgeStar_coexactForms o hlk]
      exact Submodule.mem_map_of_mem β.property⟩
  map_add' α₁ α₂ := Subtype.ext (map_add (SmoothForm.hodgeStar o hkl) α₁.val α₂.val)
  map_smul' c α := Subtype.ext (map_smul (SmoothForm.hodgeStar o hkl) c α.val)
  left_inv α := Subtype.ext <| by
    simp only [SmoothForm.hodgeStar_hodgeStar o hkl hlk, smul_smul, neg_one_pow_sq_eq_one, one_smul]
  right_inv β := Subtype.ext <| by
    simp only [map_smul, SmoothForm.hodgeStar_hodgeStar o hlk hkl, smul_smul, mul_comm l k,
      neg_one_pow_sq_eq_one, one_smul]

@[simp, grind =]
theorem coe_exactFormsHodgeStarEquivCoexactForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (α : exactForms I M k) :
    (exactFormsHodgeStarEquivCoexactForms o hkl hlk α : SmoothForm I M ℝ l) =
      SmoothForm.hodgeStar o hkl α.val := by
  rfl

@[simp, grind =]
theorem coe_exactFormsHodgeStarEquivCoexactForms_symm (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (β : coexactForms o hlk) :
    ((exactFormsHodgeStarEquivCoexactForms o hkl hlk).symm β : SmoothForm I M ℝ k) =
      (-1 : ℝ) ^ (k * l) • SmoothForm.hodgeStar o hlk β.val := by
  rfl

/-- Bundled `ℝ`-linear isomorphism `B*_k(M) ≃ₗ[ℝ] B^l(M)` induced by the smooth Hodge star for
`k + l = m`. -/
def coexactFormsHodgeStarEquivExactForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) :
    coexactForms o hkl ≃ₗ[ℝ] exactForms I M l where
  toFun α := ⟨SmoothForm.hodgeStar o hkl α.val, by
    rw [← SmoothForm.map_hodgeStar_coexactForms o hkl]
    exact Submodule.mem_map_of_mem α.property⟩
  invFun β := ⟨(-1 : ℝ) ^ (k * l) • SmoothForm.hodgeStar o hlk β.val,
    Submodule.smul_mem _ _ <| by
      rw [← SmoothForm.map_hodgeStar_exactForms o hlk hkl]
      exact Submodule.mem_map_of_mem β.property⟩
  map_add' α₁ α₂ := Subtype.ext (map_add (SmoothForm.hodgeStar o hkl) α₁.val α₂.val)
  map_smul' c α := Subtype.ext (map_smul (SmoothForm.hodgeStar o hkl) c α.val)
  left_inv α := Subtype.ext <| by
    simp only [SmoothForm.hodgeStar_hodgeStar o hkl hlk, smul_smul, neg_one_pow_sq_eq_one, one_smul]
  right_inv β := Subtype.ext <| by
    simp only [map_smul, SmoothForm.hodgeStar_hodgeStar o hlk hkl, smul_smul, mul_comm l k,
      neg_one_pow_sq_eq_one, one_smul]

@[simp, grind =]
theorem coe_coexactFormsHodgeStarEquivExactForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (α : coexactForms o hkl) :
    (coexactFormsHodgeStarEquivExactForms o hkl hlk α : SmoothForm I M ℝ l) =
      SmoothForm.hodgeStar o hkl α.val := by
  rfl

@[simp, grind =]
theorem coe_coexactFormsHodgeStarEquivExactForms_symm (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (β : exactForms I M l) :
    ((coexactFormsHodgeStarEquivExactForms o hkl hlk).symm β : SmoothForm I M ℝ k) =
      (-1 : ℝ) ^ (k * l) • SmoothForm.hodgeStar o hlk β.val := by
  rfl

end SubspaceDuality

/-! ### 3. Harmonic `L²`-Poincaré pairing, degree-`0` and top-degree classifications -/

section PoincareAndExtremeDegrees

section SmoothVolumeForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m : ℕ}

namespace SmoothForm

/-- The Riemannian volume form `vol_o ∈ Ω^m(M)` packaged as a bundled smooth top-degree form. -/
def riemannianVolumeForm (o : Manifold.Orientation I M (Fin m)) : SmoothForm I M ℝ m :=
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  ⟨TauCeti.riemannianVolumeForm o,
    (isSmoothForm_riemannianVolumeForm (n := ∞) o).mem_smoothBundleForms⟩

@[simp, grind =]
theorem coe_riemannianVolumeForm (o : Manifold.Orientation I M (Fin m)) :
    (riemannianVolumeForm o : RoughForm I M ℝ m) = TauCeti.riemannianVolumeForm o := by
  rfl

theorem riemannianVolumeForm_apply (o : Manifold.Orientation I M (Fin m)) (x : M)
    (v : Fin m → TangentSpace I x) :
    (riemannianVolumeForm o).val x v =
      (let _ := o.fact_finrank_tangentSpace x
       (o.orientationAt x).volumeForm v) :=
  TauCeti.riemannianVolumeForm_apply o x v

/-- Reversing the orientation negates the smooth Riemannian volume form. -/
@[simp]
theorem riemannianVolumeForm_neg_orientation (o : Manifold.Orientation I M (Fin m)) :
    riemannianVolumeForm (-o) = -riemannianVolumeForm o := by
  ext x v
  let _ := o.fact_finrank_tangentSpace x
  have hvol : ((-o).orientationAt x).volumeForm v = -(o.orientationAt x).volumeForm v := by
    rw [Manifold.Orientation.orientationAt_neg, Orientation.volumeForm_neg_orientation,
      neg_apply]
  simpa only [Submodule.coe_neg, Pi.neg_apply, neg_apply,
    riemannianVolumeForm_apply] using hvol

/-- The smooth Hodge star of a smooth `0`-form `SmoothForm.ofFunction f` is `f • vol_o`. -/
@[simp]
theorem hodgeStar_ofFunction (o : Manifold.Orientation I M (Fin m)) (hm : 0 + m = m)
    (f : C^∞⟮I, M; ℝ⟯) :
    hodgeStar o hm (ofFunction f) = funSMulₗ f (riemannianVolumeForm o) := by
  apply Subtype.ext
  rw [coe_hodgeStar, coe_ofFunction, RoughForm.hodgeStar_ofFunction, coe_funSMulₗ,
    coe_riemannianVolumeForm]

/-- The smooth Hodge star of `f • vol_o` is `SmoothForm.ofFunction f`. -/
@[simp]
theorem hodgeStar_funSMul_riemannianVolumeForm (o : Manifold.Orientation I M (Fin m))
    (hm : m + 0 = m) (f : C^∞⟮I, M; ℝ⟯) :
    hodgeStar o hm (funSMulₗ f (riemannianVolumeForm o)) = ofFunction f := by
  apply Subtype.ext
  rw [coe_hodgeStar, coe_funSMulₗ, coe_riemannianVolumeForm,
    RoughForm.hodgeStar_smul_riemannianVolumeForm, coe_ofFunction]

/-- The smooth Hodge star of `vol_o` is the constant smooth `0`-form `1`. -/
@[simp]
theorem hodgeStar_riemannianVolumeForm (o : Manifold.Orientation I M (Fin m)) (hm : m + 0 = m) :
    hodgeStar o hm (riemannianVolumeForm o) = ofFunction (ContMDiffMap.const (1 : ℝ)) := by
  have h1 : funSMulₗ (ContMDiffMap.const (1 : ℝ)) (riemannianVolumeForm o) =
      riemannianVolumeForm o := by
    apply Subtype.ext
    funext x
    rw [coe_funSMulₗ]
    exact one_smul ℝ _
  rw [← h1, hodgeStar_funSMul_riemannianVolumeForm]

/-- The smooth Riemannian volume form is closed. -/
theorem riemannianVolumeForm_mem_closedForms (o : Manifold.Orientation I M (Fin m)) :
    riemannianVolumeForm o ∈ closedForms I M m :=
  mem_closedForms_of_finrank_le I (by simpa using o.card_eq.symm.le) _

/-- In positive dimension `m ≥ 1` on a nonempty manifold, the smooth Riemannian volume form is
nonzero. -/
theorem riemannianVolumeForm_ne_zero [NeZero m] [Nonempty M]
    (o : Manifold.Orientation I M (Fin m)) :
    riemannianVolumeForm o ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let _ := o.fact_finrank_tangentSpace x
  let b := (o.orientationAt x).finOrthonormalBasis (NeZero.pos m) Fact.out
  have hb : b.toBasis.orientation = o.orientationAt x :=
    Orientation.finOrthonormalBasis_orientation (NeZero.pos m) Fact.out (o.orientationAt x)
  intro hzero
  have hval := TauCeti.riemannianVolumeForm_apply_orthonormal o x b hb
  rw [← coe_riemannianVolumeForm, hzero] at hval
  exact one_ne_zero hval.symm

end SmoothForm

end SmoothVolumeForm

section CompactPoincare

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {m k l : ℕ}

/-- On a compact Hausdorff boundaryless oriented Riemannian manifold of dimension `m = k + l`,
the Hodge star of a harmonic `k`-form `β` packaged as a compactly supported closed `l`-form. -/
def harmonicForms.hodgeStarToCompactlySupportedClosedForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    harmonicForms o hkl →ₗ[ℝ] compactlySupportedClosedForms I M l where
  toFun β := ⟨SmoothForm.hodgeStar o hkl β.val,
    (mem_compactlySupportedClosedForms I).2
      ⟨by simp [compactlySupportedForms_eq_top],
       harmonicForms_le_closedForms o (by omega : l + k = m)
         ((SmoothForm.hodgeStar_mem_harmonicForms_iff o hkl (by omega : l + k =
           m) β.val).2 β.property)⟩⟩
  map_add' β₁ β₂ := Subtype.ext (map_add (SmoothForm.hodgeStar o hkl) β₁.val β₂.val)
  map_smul' c β := Subtype.ext (map_smul (SmoothForm.hodgeStar o hkl) c β.val)

@[simp, grind =]
theorem harmonicForms.coe_hodgeStarToCompactlySupportedClosedForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (β : harmonicForms o hkl) :
    (harmonicForms.hodgeStarToCompactlySupportedClosedForms o hkl β : SmoothForm I M ℝ l) =
      SmoothForm.hodgeStar o hkl β.val := by
  rfl

/-- Compactly supported de Rham class `[⋆_o β]_c ∈ H^l_c(M)` of the Hodge star of a harmonic
`k`-form `β` on a compact Hausdorff boundaryless oriented Riemannian manifold. -/
def harmonicForms.toCompactlySupportedDeRhamCohomologyDual
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    harmonicForms o hkl →ₗ[ℝ] compactlySupportedDeRhamCohomology I M l :=
  compactlySupportedDeRhamCohomology.mk I l ∘ₗ
    harmonicForms.hodgeStarToCompactlySupportedClosedForms o hkl

@[simp, grind =]
theorem harmonicForms.toCompactlySupportedDeRhamCohomologyDual_apply
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (β : harmonicForms o hkl) :
    harmonicForms.toCompactlySupportedDeRhamCohomologyDual o hkl β =
      compactlySupportedDeRhamCohomology.mk I l
        (harmonicForms.hodgeStarToCompactlySupportedClosedForms o hkl β) := by
  rfl

/-- Reversing the orientation negates the Hodge-star dual map to compactly supported de Rham
cohomology. -/
theorem harmonicForms.toCompactlySupportedDeRhamCohomologyDual_neg_orientation
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (β : harmonicForms (-o) hkl) :
    harmonicForms.toCompactlySupportedDeRhamCohomologyDual (-o) hkl β =
      -harmonicForms.toCompactlySupportedDeRhamCohomologyDual o hkl
        ⟨β.val, (harmonicForms_neg_orientation o hkl) ▸ β.property⟩ := by
  rw [toCompactlySupportedDeRhamCohomologyDual_apply,
    toCompactlySupportedDeRhamCohomologyDual_apply, ← map_neg]
  congr 1
  apply Subtype.ext
  exact SmoothForm.hodgeStar_neg_orientation o hkl β.val

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
private theorem integralTopForm_cast_eq {a b : ℕ} (hab : a = b)
    (o : Manifold.Orientation I M (Fin b)) (φ : SmoothForm I M ℝ a) :
    integralTopForm o ((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      hab φ) : RoughForm I M ℝ b) =
      integralTopForm (o.reindex (finCongr hab.symm)) φ.val := by
  subst hab
  have hrefl : o.reindex (finCongr rfl) = o := by
    ext x
    simp
  rw [hrefl]
  rfl

/-- **Harmonic `L²`-Poincaré pairing identity**: on a compact Hausdorff boundaryless oriented
Riemannian manifold of dimension `m = k + l`, the Poincaré pairing of `[α] ∈ H^k_dR(M)` and
`[⋆_o β]_c ∈ H^l_c(M)` equals the `L²`-inner product `∫_M ⟨α, β⟩ vol_o`. -/
theorem harmonicForms.poincarePairing_hodgeStar_eq_integralTopForm
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β : harmonicForms o hkl) :
    poincarePairing I M (o.reindex (finCongr hkl.symm))
        (harmonicForms.toDeRhamCohomology o hkl α)
        (harmonicForms.toCompactlySupportedDeRhamCohomologyDual o hkl β) =
      integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val.val x) (β.val.val x) •
        riemannianVolumeForm o x) := by
  rw [harmonicForms.toDeRhamCohomology_apply,
    harmonicForms.toCompactlySupportedDeRhamCohomologyDual_apply, poincarePairing_mk,
    harmonicForms.coe_hodgeStarToCompactlySupportedClosedForms,
    SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o hkl α.val β.val,
    integralTopForm_cast_eq hkl o, SmoothForm.coe_wedge]

/-- For every harmonic form `α ∈ ℋ^k(M)`, the self-pairing `⟨[α], [⋆_o α]_c⟩_M` is nonnegative. -/
theorem harmonicForms.poincarePairing_hodgeStar_self_nonneg
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α : harmonicForms o hkl) :
    0 ≤ poincarePairing I M (o.reindex (finCongr hkl.symm))
        (harmonicForms.toDeRhamCohomology o hkl α)
        (harmonicForms.toCompactlySupportedDeRhamCohomologyDual o hkl α) := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := ⟨by omega, by omega⟩
    have hmE : Module.finrank ℝ E = 0 := by simpa using o.card_eq.symm
    rcases isEmpty_or_nonempty M with hM | hM
    · have hα0 : α = 0 := Subtype.ext <| Subtype.ext <| funext fun x ↦ (IsEmpty.false x).elim
      simp [hα0]
    · classical
      have hsubE : Subsingleton E := Module.finrank_zero_iff.1 hmE
      have hsrc_eq (x : M) : (extChartAt I x).source = {x} := by
        ext y
        simp only [Set.mem_singleton_iff]
        exact ⟨fun hy ↦ (extChartAt I x).injOn hy (mem_extChartAt_source x) (Subsingleton.elim _ _),
          fun h ↦ h.symm ▸ mem_extChartAt_source x⟩
      have hdiscM : DiscreteTopology M :=
        discreteTopology_iff_isOpen_singleton.2 fun x ↦
          hsrc_eq x ▸ isOpen_extChartAt_source x
      have hfinM : Finite M := Set.finite_univ_iff.1 isCompact_univ.finite_of_discrete
      let _ : Fintype M := Fintype.ofFinite M
      let _ : MeasurableSpace E := borel E
      have : BorelSpace E := ⟨rfl⟩
      rw [harmonicForms.poincarePairing_hodgeStar_eq_integralTopForm]
      let g : M → ℝ := fun x ↦
        (alternatingFormInner (TangentSpace I x) 0 (α.val.val x) (α.val.val x) •
          riemannianVolumeForm o x) 0
      let f : M → RoughForm I M ℝ 0 := fun y ↦
        RoughForm.ofFunction I (fun z ↦ if z = y then g y else 0)
      have hdecomp : (fun x ↦
        alternatingFormInner (TangentSpace I x) 0 (α.val.val x) (α.val.val x) •
          riemannianVolumeForm o x) = ∑ y : M, f y := by
        funext x
        ext v
        rw [Finset.sum_apply, sum_apply,
          Finset.sum_eq_single x
            (fun y _ hyx ↦ by simp [f, RoughForm.ofFunction_apply, Ne.symm hyx])
            (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
        have hv0 : v = 0 := Subsingleton.elim _ _
        simp [f, g, RoughForm.ofFunction_apply, hv0]
      let b0 : Module.Basis (Fin 0) ℝ E := Module.finBasisOfFinrankEq ℝ E hmE
      have hf_smooth (y : M) : IsSmoothForm I 0 (f y) := by
        rw [isSmoothForm_def, contMDiff_zero_iff]
        exact continuous_of_discreteTopology
      have htsupp (y : M) :
          _root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) (f y) ⊆ {y} := by
        refine closure_minimal (fun z hz ↦ ?_) isClosed_singleton
        by_contra hzy
        have hne : z ≠ y := by simpa only [Set.mem_singleton_iff] using hzy
        refine hz ?_
        ext v
        simp [f, RoughForm.ofFunction_apply, hne]
        rfl
      have hf_int (y : M) (_ : y ∈ (Finset.univ : Finset M)) : IntegrableTopForm (f y) :=
        (hf_smooth y).integrableTopForm
          (isCompact_singleton.of_isClosed_subset (_root_.isClosed_tsupport _) (htsupp y)) b0
      rw [hdecomp, integralTopForm_sum o f Finset.univ hf_int]
      refine Finset.sum_nonneg fun y _ ↦ ?_
      obtain ⟨l_lift, rfl⟩ := o.exists_lift
      have hsrc : _root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) (f y) ⊆ (extChartAt I y).source :=
        (htsupp y).trans (Set.singleton_subset_iff.mpr (mem_extChartAt_source y))
      rw [integralTopForm_eq_chartIntegral l_lift (f y) (hf_int y (Finset.mem_univ y)) y hsrc,
        l_lift.chartIntegral_eq_integral (f y) b0 y]
      have ht (z : E) : z ∈ (extChartAt I y).target := by
        have h := mem_extChartAt_target (I := I) y
        rwa [Subsingleton.elim (extChartAt I y y) z] at h
      have hx_eq (z : E) : (extChartAt I y).symm z = y := by
        have hmap := (extChartAt I y).map_target (ht z)
        rwa [hsrc_eq y, Set.mem_singleton_iff] at hmap
      have hcoef (z : E) :
          (f y).signedInChartAt b0 y (fun w ↦ l_lift.signAt y w) z =
            (l_lift.signAt y y : ℝ) * g y := by
        rw [RoughForm.signedInChartAt_apply, dite_eq_left (ht z), RoughForm.inChartAt_ofFunction]
        simp only [hx_eq z, ite_true, ContinuousAlternatingMap.constOfIsEmpty_apply]
      simp_rw [hcoef]
      have hhaar_univ : b0.addHaar Set.univ = 1 := by
        have hp : _root_.parallelepiped ℝ b0 = Set.univ := by
          rw [parallelepiped_basis_eq]; ext x; simp
        exact hp ▸ b0.addHaar_self
      rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
        hhaar_univ, ENNReal.toReal_one, one_smul]
      let _ := (Manifold.Orientation.mk l_lift).fact_finrank_tangentSpace y
      let c0 : Module.Basis (Fin 0) ℝ (TangentSpace I y) := b0
      have hsb := l_lift.signBasis_orientationAt b0 y
      have hgy : g y = alternatingFormInner (TangentSpace I y) 0 (α.val.val y) (α.val.val y) *
          (l_lift.orientationAt y).volumeForm c0 := by
        have hc0 : (0 : Fin 0 → TangentSpace I y) = c0 := Subsingleton.elim _ _
        simp only [g, smul_apply, smul_eq_mul,
          riemannianVolumeForm_apply, Manifold.Orientation.orientationAt_mk, hc0]
      have hprod : (Orientation.signBasis l_lift.modelOrientation b0 : ℝ) *
          ((l_lift.signAt y y : ℝ) * g y) =
          alternatingFormInner (TangentSpace I y) 0 (α.val.val y) (α.val.val y) *
            ((Orientation.signBasis (l_lift.orientationAt y) c0 : ℝ) *
              (l_lift.orientationAt y).volumeForm c0) := by
        have hsb' : (Orientation.signBasis (l_lift.orientationAt y) c0 : ℝ) =
            (Orientation.signBasis l_lift.modelOrientation b0 : ℝ) * (l_lift.signAt y y : ℝ) := by
          change (Orientation.signBasis (l_lift.orientationAt y) b0 : ℝ) = _
          rw [hsb, Units.val_mul, Int.cast_mul]
        rw [hgy, hsb']
        ring
      rw [hprod]
      have hpos_one : (Orientation.signBasis (l_lift.orientationAt y) c0 : ℝ) *
          (l_lift.orientationAt y).volumeForm c0 = 1 := by
        rcases (l_lift.orientationAt y).eq_or_eq_neg_of_isEmpty with ho | ho
        · have hob : c0.orientation = l_lift.orientationAt y := by rw [c0.orientation_isEmpty, ho]
          rw [← hob, _root_.Orientation.signBasis_orientation, hob, ho,
            Orientation.volumeForm_zero_pos]
          simp
        · rw [ho, Orientation.signBasis_neg, Orientation.volumeForm_zero_neg,
            ← c0.orientation_isEmpty, _root_.Orientation.signBasis_orientation]
          simp
      rw [hpos_one, mul_one]
      exact alternatingFormInner_self_nonneg _
  · have _ : NeZero m := ⟨hm⟩
    rw [harmonicForms.poincarePairing_hodgeStar_eq_integralTopForm]
    exact RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o α.val.val

/-- On a compact Hausdorff boundaryless oriented Riemannian manifold of positive dimension `m ≥ 1`,
`⟨[α], [⋆_o α]_c⟩_M = 0` if and only if `α = 0`. -/
theorem harmonicForms.poincarePairing_hodgeStar_self_eq_zero_iff [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α : harmonicForms o hkl) :
    poincarePairing I M (o.reindex (finCongr hkl.symm))
        (harmonicForms.toDeRhamCohomology o hkl α)
        (harmonicForms.toCompactlySupportedDeRhamCohomologyDual o hkl α) = 0 ↔
      α = 0 := by
  rw [harmonicForms.poincarePairing_hodgeStar_eq_integralTopForm,
    SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl
      (by simp [compactlySupportedForms_eq_top]),
    ZeroMemClass.coe_eq_zero]

/-- On a compact Hausdorff boundaryless oriented Riemannian manifold of positive dimension `m ≥ 1`,
every nonzero harmonic `k`-form `α` has strictly positive Poincaré pairing with `[⋆_o α]_c`. -/
theorem harmonicForms.poincarePairing_hodgeStar_self_pos [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) {α : harmonicForms o hkl}
    (hα : α ≠ 0) :
    0 < poincarePairing I M (o.reindex (finCongr hkl.symm))
        (harmonicForms.toDeRhamCohomology o hkl α)
        (harmonicForms.toCompactlySupportedDeRhamCohomologyDual o hkl α) :=
  (harmonicForms.poincarePairing_hodgeStar_self_nonneg o hkl α).lt_of_ne'
    ((harmonicForms.poincarePairing_hodgeStar_self_eq_zero_iff o hkl α).not.mpr hα)

/-- Every nonzero harmonic `k`-form on a compact Hausdorff boundaryless oriented Riemannian
manifold defines a nonzero de Rham cohomology class in `H^k_dR(M)`. -/
theorem harmonicForms.toDeRhamCohomology_ne_zero
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) {α : harmonicForms o hkl}
    (hα : α ≠ 0) :
    harmonicForms.toDeRhamCohomology o hkl α ≠ 0 := fun h0 ↦
  hα (harmonicForms.toDeRhamCohomology_injective o hkl (h0.trans (map_zero _).symm))

/-- Every nonzero harmonic `k`-form on a compact Hausdorff boundaryless oriented Riemannian
manifold of positive dimension `m ≥ 1` has nonzero compactly supported dual class
`[⋆_o α]_c ∈ H^l_c(M)`. -/
theorem harmonicForms.toCompactlySupportedDeRhamCohomologyDual_ne_zero [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) {α : harmonicForms o hkl}
    (hα : α ≠ 0) :
    harmonicForms.toCompactlySupportedDeRhamCohomologyDual o hkl α ≠ 0 := by
  intro h0
  have hpos := harmonicForms.poincarePairing_hodgeStar_self_pos o hkl hα
  rw [h0, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Degree-`0` and top-degree `m` harmonic classifications -/

/-- On a compact Hausdorff boundaryless oriented Riemannian manifold, harmonic `0`-forms coincide
with closed `0`-forms: `ℋ^0(M) = Z^0(M)`. -/
@[simp]
theorem harmonicForms_zero_eq_closedForms_harmonic (o : Manifold.Orientation I M (Fin m)) (hl : 0 +
    l = m) :
    harmonicForms o hl = closedForms I M 0 := by
  ext f
  rw [mem_harmonicForms_zero_iff o hl f, mem_closedForms_iff_mextDerivₗ_eq_zero]

/-- On a compact Hausdorff boundaryless oriented Riemannian manifold, the harmonic-to-de Rham map
`ℋ^0(M) → H^0_dR(M)` upgrades to an `ℝ`-linear isomorphism. -/
def harmonicForms.toDeRhamCohomologyZeroEquiv (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) :
    harmonicForms o hl ≃ₗ[ℝ] deRhamCohomology I M 0 :=
  LinearEquiv.ofBijective (harmonicForms.toDeRhamCohomology o hl)
    ⟨harmonicForms.toDeRhamCohomology_injective o hl, fun c ↦ by
      obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I 0 c
      refine ⟨⟨φ.val, (harmonicForms_zero_eq_closedForms_harmonic o hl).symm ▸ φ.property⟩, ?_⟩
      rw [harmonicForms.toDeRhamCohomology_apply]⟩

@[simp, grind =]
theorem harmonicForms.toDeRhamCohomologyZeroEquiv_apply (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) (f : harmonicForms o hl) :
    harmonicForms.toDeRhamCohomologyZeroEquiv o hl f =
      harmonicForms.toDeRhamCohomology o hl f := by
  rfl

@[simp, grind =]
theorem harmonicForms.coe_toDeRhamCohomologyZeroEquiv_symm (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) (φ : closedForms I M 0) :
    ((harmonicForms.toDeRhamCohomologyZeroEquiv o hl).symm (deRhamCohomology.mk I 0 φ) :
      SmoothForm I M ℝ 0) = φ.val := by
  have heq : (harmonicForms.toDeRhamCohomologyZeroEquiv o hl).symm (deRhamCohomology.mk I 0 φ) =
      ⟨φ.val, (harmonicForms_zero_eq_closedForms_harmonic o hl).symm ▸ φ.property⟩ := by
    apply (harmonicForms.toDeRhamCohomologyZeroEquiv o hl).injective
    rw [LinearEquiv.apply_symm_apply, harmonicForms.toDeRhamCohomologyZeroEquiv_apply,
      harmonicForms.toDeRhamCohomology_apply]
  exact congrArg Subtype.val heq

/-- Evaluation on the empty tangent tuple identifies `ℋ^0(M)` linearly with
`LocallyConstant M ℝ` on a compact Hausdorff boundaryless oriented Riemannian manifold. -/
def harmonicFormsZeroEquivLocallyConstant (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) :
    harmonicForms o hl ≃ₗ[ℝ] LocallyConstant M ℝ :=
  LinearEquiv.ofEq (harmonicForms o hl) (closedForms I M 0)
    (harmonicForms_zero_eq_closedForms_harmonic o hl) ≪≫ₗ closedFormsZeroEquiv I M

theorem harmonicFormsZeroEquivLocallyConstant_def (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) :
    harmonicFormsZeroEquivLocallyConstant o hl =
      LinearEquiv.ofEq (harmonicForms o hl) (closedForms I M 0)
        (harmonicForms_zero_eq_closedForms_harmonic o hl) ≪≫ₗ closedFormsZeroEquiv I M := by
  rfl

@[simp, grind =]
theorem harmonicFormsZeroEquivLocallyConstant_apply (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) (f : harmonicForms o hl) (x : M) :
    harmonicFormsZeroEquivLocallyConstant o hl f x = f.val.val x 0 := by
  rw [harmonicFormsZeroEquivLocallyConstant_def, LinearEquiv.trans_apply,
    closedFormsZeroEquiv_apply]
  rfl

@[simp, grind =]
theorem coe_harmonicFormsZeroEquivLocallyConstant_symm (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) (g : LocallyConstant M ℝ) :
    ((harmonicFormsZeroEquivLocallyConstant o hl).symm g : SmoothForm I M ℝ 0).val =
      RoughForm.ofFunction I g := by
  rw [harmonicFormsZeroEquivLocallyConstant_def, LinearEquiv.symm_trans_apply]
  exact coe_closedFormsZeroEquiv_symm_apply I g

/-- On a connected compact Hausdorff boundaryless oriented Riemannian manifold, `ℋ^0(M)` is
finite-dimensional. -/
instance instModuleFiniteHarmonicFormsZeroOfConnected [ConnectedSpace M]
    (o : Manifold.Orientation I M (Fin m)) (hl : 0 + l = m) :
    Module.Finite ℝ (harmonicForms o hl) := by
  have hbij : Function.Bijective (deRhamCohomology.const I M) :=
    ⟨deRhamCohomology.const_injective, fun c ↦ (deRhamCohomology.exists_eq_const c).imp
      fun _ h ↦ h.symm⟩
  have _ : Module.Finite ℝ (deRhamCohomology I M 0) :=
    Module.Finite.equiv (LinearEquiv.ofBijective _ hbij)
  exact Module.Finite.equiv (harmonicForms.toDeRhamCohomologyZeroEquiv o hl).symm

/-- On a compact connected Hausdorff boundaryless oriented Riemannian manifold, the space of
harmonic `0`-forms is `1`-dimensional. -/
theorem finrank_harmonicForms_zero [ConnectedSpace M] (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) :
    Module.finrank ℝ (harmonicForms o hl) = 1 := by
  rw [(harmonicForms.toDeRhamCohomologyZeroEquiv o hl).finrank_eq, finrank_deRhamCohomology_zero]

/-- On a compact Hausdorff boundaryless oriented Riemannian manifold of dimension `m`, the smooth
Riemannian volume form `vol_o` is harmonic. -/
theorem SmoothForm.riemannianVolumeForm_mem_harmonicForms (o : Manifold.Orientation I M (Fin m))
    (hm : m + 0 = m) :
    SmoothForm.riemannianVolumeForm o ∈ harmonicForms o hm := by
  rw [← SmoothForm.hodgeStar_mem_harmonicForms_iff o hm (Nat.zero_add m),
    SmoothForm.hodgeStar_riemannianVolumeForm o hm, harmonicForms_zero_eq_closedForms_harmonic,
    mem_closedForms_zero_iff]
  simp only [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  exact IsLocallyConstant.const 1

/-- Canonical `ℝ`-linear isomorphism `LocallyConstant M ℝ ≃ₗ[ℝ] ℋ^m(M)` sending a locally constant
real function `f` to `f • vol_o = ⋆_{o, 0, m}(f)`. -/
def harmonicFormsTopEquivLocallyConstant (o : Manifold.Orientation I M (Fin m))
    (hm : m + 0 = m) :
    LocallyConstant M ℝ ≃ₗ[ℝ] harmonicForms o hm :=
  (harmonicFormsZeroEquivLocallyConstant o (Nat.zero_add m)).symm ≪≫ₗ
    harmonicForms.hodgeStarEquiv o (Nat.zero_add m) hm

theorem harmonicFormsTopEquivLocallyConstant_def (o : Manifold.Orientation I M (Fin m))
    (hm : m + 0 = m) :
    harmonicFormsTopEquivLocallyConstant o hm =
      (harmonicFormsZeroEquivLocallyConstant o (Nat.zero_add m)).symm ≪≫ₗ
        harmonicForms.hodgeStarEquiv o (Nat.zero_add m) hm := by
  rfl

@[simp, grind =]
theorem coe_harmonicFormsTopEquivLocallyConstant (o : Manifold.Orientation I M (Fin m))
    (hm : m + 0 = m) (f : LocallyConstant M ℝ) :
    (harmonicFormsTopEquivLocallyConstant o hm f : SmoothForm I M ℝ m).val =
      fun x ↦ f x • TauCeti.riemannianVolumeForm o x := by
  change (SmoothForm.hodgeStar o (Nat.zero_add m)
    ((harmonicFormsZeroEquivLocallyConstant o (Nat.zero_add m)).symm f).val).val = _
  rw [SmoothForm.coe_hodgeStar, coe_harmonicFormsZeroEquivLocallyConstant_symm,
    RoughForm.hodgeStar_ofFunction]

@[simp, grind =]
theorem harmonicFormsTopEquivLocallyConstant_symm_apply (o : Manifold.Orientation I M (Fin m))
    (hm : m + 0 = m) (η : harmonicForms o hm) (x : M) :
    (harmonicFormsTopEquivLocallyConstant o hm).symm η x =
      (SmoothForm.hodgeStar o hm η.val).val x 0 := by
  simp [harmonicFormsTopEquivLocallyConstant_def]

/-- On a connected compact Hausdorff boundaryless oriented Riemannian manifold, `ℋ^m(M)` is
finite-dimensional. -/
instance instModuleFiniteHarmonicFormsTopOfConnected [ConnectedSpace M]
    (o : Manifold.Orientation I M (Fin m)) (hm : m + 0 = m) :
    Module.Finite ℝ (harmonicForms o hm) :=
  Module.Finite.equiv (harmonicForms.hodgeStarEquiv o (Nat.zero_add m) hm)

/-- On a compact connected Hausdorff boundaryless oriented Riemannian manifold of dimension `m`,
the space of harmonic top-degree `m`-forms is `1`-dimensional. -/
theorem finrank_harmonicForms_top_harmonic [ConnectedSpace M] (o : Manifold.Orientation I M (Fin m))
    (hm : m + 0 = m) :
    Module.finrank ℝ (harmonicForms o hm) = 1 := by
  rw [← harmonicForms.finrank_eq_of_add_eq o (Nat.zero_add m) hm, finrank_harmonicForms_zero]

/-- On a compact nonempty Hausdorff boundaryless oriented Riemannian manifold of positive dimension
`m ≥ 1`, the de Rham cohomology class `[vol_o] ∈ H^m_dR(M)` is nonzero. -/
theorem SmoothForm.deRhamCohomology_mk_riemannianVolumeForm_ne_zero [NeZero m] [Nonempty M]
    (o : Manifold.Orientation I M (Fin m)) :
    deRhamCohomology.mk I m
        ⟨SmoothForm.riemannianVolumeForm o, SmoothForm.riemannianVolumeForm_mem_closedForms o⟩ ≠
      0 := by
  have hmem := SmoothForm.riemannianVolumeForm_mem_harmonicForms o (Nat.add_zero m)
  have hne : (⟨SmoothForm.riemannianVolumeForm o, hmem⟩ : harmonicForms o (Nat.add_zero m)) ≠ 0 :=
    fun h ↦ SmoothForm.riemannianVolumeForm_ne_zero o (congrArg Subtype.val h)
  have hcls := harmonicForms.toDeRhamCohomology_ne_zero o (Nat.add_zero m) hne
  rwa [harmonicForms.toDeRhamCohomology_apply] at hcls

end CompactPoincare

end PoincareAndExtremeDegrees

end TauCeti
