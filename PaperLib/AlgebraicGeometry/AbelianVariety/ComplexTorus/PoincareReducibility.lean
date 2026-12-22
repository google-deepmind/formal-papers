/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.CMSplitting
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Isogeny
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.NeronSeveri
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Rosati

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Poincaré Complete Reducibility and Picard Numbers of Isotypic Products

This module develops Hermitian orthogonal complements (`HermitianForm.orthogonalSubspace`) on
complex vector spaces, proves that the orthogonal complement of any complex subtorus subspace with
respect to a polarization is again a complex subtorus subspace whose product with the original
subtorus is isogenous to the ambient torus (`IsPolarization.coprod_subtorusIncl_isIsogeny`,
`IsPolarizable.exists_subtorus_complement`), establishes reindexing and splitting isomorphisms for
finite indexed products of complex tori (`finPiCongr`, `finPiAddIso`, `finPiZeroIso`,
`finPiOneIso`, `finPiSuccIso`), proves Poincaré's complete reducibility theorem decomposing every
polarizable complex torus up to isogeny into powers of pairwise non-isogenous simple polarizable
complex tori (`IsPolarizable.exists_simple_pow_decomposition`), and derives Schur homomorphism
vanishing, Picard number additivity across pairwise Hom-orthogonal factors, and the simple subtorus
criterion (`exists_subtorus_areIsogenous_iff_exists_factor`), under standard Lean axioms.

## Main declarations

- `PaperLib.AlgebraicGeometry.ComplexTorus.HermitianForm.orthogonalSubspace`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.HermitianForm.IsPositiveDef.isCompl_orthogonalSubspace`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsPolarization.isSubtorusSubspace_orthogonalSubspace`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsPolarization.coprod_subtorusIncl_isIsogeny`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsPolarizable.exists_subtorus_complement`: Hermitian
  orthogonal complements and Poincaré's subtorus complement theorem.
- `PaperLib.AlgebraicGeometry.ComplexTorus.finPiCongr`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finPiAddIso`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finPiZeroIso`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finPiOneIso`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finPiSuccIso`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsPolarizable.exists_simple_pow_decomposition`: finite
  product reindexing/splitting isomorphisms and Poincaré's complete reducibility into simple powers.
- `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.eq_zero_of_isSimple_of_not_areIsogenous`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_hom_eq_zero_of_isSimple_of_not_areIsogenous`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_hom_pow_eq_zero_of_isSimple_of_not_areIsogenous`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.picardNumber_finPi_of_finrank_hom_eq_zero`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.picardNumber_finPi_pow_of_pairwise_not_areIsogenous`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.exists_subtorus_areIsogenous_iff_exists_factor`: Schur
  homomorphism vanishing, Picard number additivity, and simple subtorus characterization.

## References

* Robert Auffarth, Jorge Duque Franco, *On the Picard number and the extension degree of period
  matrices of complex tori*, arXiv:2503.21642 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Function Module Set

universe u v

namespace PaperLib.AlgebraicGeometry

namespace ComplexTorus

/-! ### 1. Hermitian orthogonal complements and Poincaré's subtorus complement theorem -/

/-- The `H`-orthogonal subspace `{v : V | ∀ w ∈ W, H v w = 0}` of a `ℂ`-submodule `W ⊆ V` with
respect to a Hermitian form `H`. -/
def HermitianForm.orthogonalSubspace {V : Type u} [AddCommGroup V] [Module ℂ V]
    (H : HermitianForm V) (W : Submodule ℂ V) : Submodule ℂ V where
  carrier := {v : V | ∀ w ∈ W, H v w = 0}
  zero_mem' _ _ := H.map_zero_left _
  add_mem' {v₁ v₂} hv₁ hv₂ w hw := by rw [H.map_add_left, hv₁ w hw, hv₂ w hw, add_zero]
  smul_mem' c {v} hv w hw := by rw [H.map_smul_left, hv w hw, mul_zero]

/-- Underlying set characterization of `HermitianForm.orthogonalSubspace`. -/
theorem HermitianForm.orthogonalSubspace_def {V : Type u} [AddCommGroup V] [Module ℂ V]
    (H : HermitianForm V) (W : Submodule ℂ V) :
    (H.orthogonalSubspace W : Set V) = {v : V | ∀ w ∈ W, H v w = 0} :=
  Set.ext fun _ ↦ Iff.rfl

@[grind =]
theorem HermitianForm.mem_orthogonalSubspace_iff {V : Type u} [AddCommGroup V] [Module ℂ V]
    (H : HermitianForm V) (W : Submodule ℂ V) {v : V} :
    v ∈ H.orthogonalSubspace W ↔ ∀ w ∈ W, H v w = 0 := Iff.rfl

@[simp, grind =]
theorem HermitianForm.orthogonalSubspace_bot {V : Type u} [AddCommGroup V] [Module ℂ V]
    (H : HermitianForm V) : H.orthogonalSubspace ⊥ = ⊤ :=
  eq_top_iff.mpr fun v _ w hw ↦ by rw [Submodule.mem_bot] at hw; rw [hw, H.map_zero_right]

/-- Antitonicity of `H.orthogonalSubspace` with respect to submodule inclusion. -/
theorem HermitianForm.orthogonalSubspace_antitone {V : Type u} [AddCommGroup V] [Module ℂ V]
    (H : HermitianForm V) {W₁ W₂ : Submodule ℂ V} (h : W₁ ≤ W₂) :
    H.orthogonalSubspace W₂ ≤ H.orthogonalSubspace W₁ :=
  fun _ hv w hw ↦ hv w (h hw)

/-- Every `ℂ`-submodule `W` is contained in its double `H`-orthogonal complement. -/
theorem HermitianForm.le_orthogonalSubspace_orthogonalSubspace {V : Type u} [AddCommGroup V]
    [Module ℂ V] (H : HermitianForm V) (W : Submodule ℂ V) :
    W ≤ H.orthogonalSubspace (H.orthogonalSubspace W) :=
  fun w hw u hu ↦ by rw [H.symm, hu w hw, star_zero]

/-- For a positive-definite Hermitian form `H`, the orthogonal complement of `⊤` is `⊥`. -/
theorem HermitianForm.IsPositiveDef.orthogonalSubspace_top {V : Type u} [AddCommGroup V]
    [Module ℂ V] {H : HermitianForm V} (hH : H.IsPositiveDef) :
    H.orthogonalSubspace ⊤ = ⊥ :=
  eq_bot_iff.mpr fun v hv ↦ by
    rw [Submodule.mem_bot]
    exact hH.eq_zero_of_forall_right fun w ↦ hv w Submodule.mem_top

/-- If `H` is a positive-definite Hermitian form on a finite-dimensional complex vector space `V`,
then every `ℂ`-submodule `W ⊆ V` and its `H`-orthogonal subspace `H.orthogonalSubspace W` are
complementary (`V = W ⊕ W⊥`). -/
theorem HermitianForm.IsPositiveDef.isCompl_orthogonalSubspace {V : Type u} [AddCommGroup V]
    [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    {H : HermitianForm V} (hH : H.IsPositiveDef) (W : Submodule ℂ V) :
    IsCompl W (H.orthogonalSubspace W) := by
  have _ : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  have hHW : (H.comp W.subtype).IsPositiveDef := hH.comp_of_injective W.subtype_injective
  refine ⟨disjoint_iff.mpr <| eq_bot_iff.mpr fun v ⟨hvW, hvO⟩ ↦ ?_,
    codisjoint_iff.mpr <| eq_top_iff.mpr fun v _ ↦ ?_⟩
  · rw [Submodule.mem_bot]
    exact (hH.eq_zero_iff v).mp (by rw [hvO v hvW, Complex.zero_re])
  · let L : W →ₗ[ℂ] ℂ :=
      { toFun w := H w.val v
        map_add' w₁ w₂ := H.map_add_left w₁.val w₂.val v
        map_smul' c w := H.map_smul_left c w.val v }
    let p : W := hHW.rieszVec L
    have hp : v - p.val ∈ H.orthogonalSubspace W := by
      rw [mem_orthogonalSubspace_iff]
      intro w hw
      have hspec : H w p.val = H w v := hHW.rieszVec_spec L ⟨w, hw⟩
      have hsymm : H p.val w = H v w := by rw [H.symm w p.val, hspec, ← H.symm w v]
      rw [H.map_sub_left, hsymm, sub_self]
    exact Submodule.mem_sup.mpr ⟨p.val, p.property, v - p.val, hp, add_sub_cancel p.val v⟩

/-- Double-orthogonal involution `(W⊥)⊥ = W` for positive-definite Hermitian forms on
finite-dimensional complex vector spaces. -/
theorem HermitianForm.IsPositiveDef.orthogonalSubspace_orthogonalSubspace {V : Type u}
    [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    {H : HermitianForm V} (hH : H.IsPositiveDef) (W : Submodule ℂ V) :
    H.orthogonalSubspace (H.orthogonalSubspace W) = W := by
  have hle := H.le_orthogonalSubspace_orthogonalSubspace W
  have hc₁ := Submodule.finrank_add_eq_of_isCompl (hH.isCompl_orthogonalSubspace W)
  have hc₂ := Submodule.finrank_add_eq_of_isCompl
    (hH.isCompl_orthogonalSubspace (H.orthogonalSubspace W))
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- **Poincaré's subtorus complement lemma**: if `H` is a polarization on `X` and `W ⊆ X.space`
defines a complex subtorus of `X`, then `H.orthogonalSubspace W` also defines a complex subtorus
of `X`. -/
theorem IsPolarization.isSubtorusSubspace_orthogonalSubspace {X : ComplexTorus.{u}}
    {H : HermitianForm X.space} (hH : X.IsPolarization H) {W : Submodule ℂ X.space}
    (hW : X.IsSubtorusSubspace W) :
    X.IsSubtorusSubspace (H.orthogonalSubspace W) := by
  let Y : ComplexTorus.{u} := X.subtorus W hW
  let H₁ : HermitianForm Y.space := H.comp W.subtype
  have hHY : Y.IsPolarization H₁ := hH.subtorus W hW
  have hHY_pos : H₁.IsPositiveDef := ((isPolarization_iff Y H₁).mp hHY).2
  let ι : Y.Hom X := X.subtorusIncl W hW
  let ψ : X.RatHom Y := ratHomAdjoint hHY hH (toRatHom ι)
  obtain ⟨n, g, hn, hng⟩ := exists_nat_smul_eq_toRatHom ψ
  have hker : LinearMap.ker g.analyticRep = H.orthogonalSubspace W := by
    ext v
    rw [LinearMap.mem_ker, HermitianForm.mem_orthogonalSubspace_iff]
    have hg_apply : g.analyticRep v = (n : ℂ) • ratAnalyticRep X Y ψ v := by
      have h1 := LinearMap.congr_fun (congrArg (ratAnalyticRep X Y) hng) v
      rw [ratAnalyticRep_toRatHom, map_smul, LinearMap.smul_apply,
        ← algebraMap_smul ℂ (n : ℚ), map_natCast] at h1
      exact h1.symm
    rw [hg_apply, smul_eq_zero_iff_right (Nat.cast_ne_zero.mpr hn.ne')]
    have hψ_rep : ratAnalyticRep X Y ψ = hHY_pos.pairAdjoint H ι.analyticRep := by
      rw [ratAnalyticRep_ratHomAdjoint, ratAnalyticRep_toRatHom]
    have hι_u : ∀ u : Y.space, ι.analyticRep u = (u : W).val := fun u ↦
      LinearMap.congr_fun (analyticRep_subtorusIncl X W hW) u
    rw [hψ_rep]
    constructor
    · intro h0 w hw
      let u : Y.space := (⟨w, hw⟩ : W)
      have hw0 : H w v = 0 := by
        have hspec := hHY_pos.pairAdjoint_spec H ι.analyticRep u v
        rw [h0, HermitianForm.map_zero_right, hι_u u] at hspec
        exact hspec
      rw [H.symm w v, hw0, star_zero]
    · intro hv
      refine hHY_pos.eq_zero_of_forall_left fun u ↦ ?_
      rw [← hHY_pos.pairAdjoint_spec H ι.analyticRep u v, hι_u u, H.symm v (u : W).val,
        hv (u : W).val (u : W).property, star_zero]
  exact hker ▸ g.isSubtorusSubspace_ker

/-- If `H` is a polarization on `X` and `W` is a subtorus subspace of `X`, the addition homomorphism
`(X.subtorus W hW) × (X.subtorus (H.orthogonalSubspace W) _) → X` is an isogeny. -/
theorem IsPolarization.coprod_subtorusIncl_isIsogeny {X : ComplexTorus.{u}}
    {H : HermitianForm X.space} (hH : X.IsPolarization H) {W : Submodule ℂ X.space}
    (hW : X.IsSubtorusSubspace W) :
    ((X.subtorusIncl W hW).coprod
      (X.subtorusIncl (H.orthogonalSubspace W)
        (hH.isSubtorusSubspace_orthogonalSubspace hW))).IsIsogeny := by
  let W' := H.orthogonalSubspace W
  let hW' := hH.isSubtorusSubspace_orthogonalSubspace hW
  have hcompl : IsCompl W W' := ((isPolarization_iff X H).mp hH).2.isCompl_orthogonalSubspace W
  let A : ((X.subtorus W hW).prod (X.subtorus W' hW')).space →ₗ[ℂ] X.space :=
    W.subtype.comp (LinearMap.fst ℂ W W') + W'.subtype.comp (LinearMap.snd ℂ W W')
  have hfA : ((X.subtorusIncl W hW).coprod (X.subtorusIncl W' hW')).analyticRep = A := by
    change ((X.subtorusIncl W hW).comp (fst _ _) +
      (X.subtorusIncl W' hW').comp (snd _ _)).analyticRep = A
    rw [map_add, analyticRep_comp, analyticRep_comp, analyticRep_subtorusIncl,
      analyticRep_subtorusIncl, analyticRep_fst, analyticRep_snd]
    rfl
  rw [Hom.isIsogeny_iff_bijective_analyticRep, hfA]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro p hp
    let p' : W × W' := p
    have hsum : p'.1.val + p'.2.val = 0 := hp
    have heq : p'.1.val = -p'.2.val := eq_neg_of_add_eq_zero_left hsum
    have hp1 : p'.1.val = 0 :=
      Submodule.disjoint_def.mp hcompl.disjoint p'.1.val p'.1.property
          (heq ▸ W'.neg_mem p'.2.property)
    have hp2 : p'.2.val = 0 := by rw [hp1, zero_add] at hsum; exact hsum
    exact Prod.ext (Subtype.ext hp1) (Subtype.ext hp2)
  · have hx : x ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨w, hw⟩, ⟨w', hw'⟩), rfl⟩

/-- **Poincaré's complementary subtorus theorem**: for every polarizable complex torus `X` and
every subtorus subspace `W ⊆ X.space`, there exists a complementary subtorus subspace `W'`
(`IsCompl W W'`) such that `(X.subtorus W hW).prod (X.subtorus W' hW')` is isogenous to `X`. -/
theorem IsPolarizable.exists_subtorus_complement {X : ComplexTorus.{u}} (hX : X.IsPolarizable)
    (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W) :
    ∃ (W' : Submodule ℂ X.space) (hW' : X.IsSubtorusSubspace W'),
      IsCompl W W' ∧ ((X.subtorus W hW).prod (X.subtorus W' hW')).AreIsogenous X := by
  obtain ⟨H, hH⟩ := (isPolarizable_iff X).mp hX
  exact ⟨H.orthogonalSubspace W, hH.isSubtorusSubspace_orthogonalSubspace hW,
    ((isPolarization_iff X H).mp hH).2.isCompl_orthogonalSubspace W,
    ⟨_, hH.coprod_subtorusIncl_isIsogeny hW⟩⟩

/-! ### 2. Finite product reindexing/splitting isomorphisms and Poincaré complete reducibility -/

/-- Reindexing isomorphism `(∏ i : I, Y (e i)) ≅ (∏ j : J, Y j)` along a bijection `e : I ≃ J`. -/
def finPiCongr {I J : Type v} [Fintype I] [Fintype J] (e : I ≃ J) (Y : J → ComplexTorus.{u}) :
    (finPi fun i ↦ Y (e i)).Iso (finPi Y) :=
  Iso.ofAnalyticEquiv (LinearEquiv.piCongrLeft ℂ (fun j ↦ (Y j).space) e)
    (fun v hv j _ ↦ by
      let v' : ∀ k : I, (Y (e k)).space := v
      obtain ⟨i, rfl⟩ := e.surjective j
      change Equiv.piCongrLeft (fun k ↦ (Y k).space) e v' (e i) ∈ (Y (e i)).lattice
      rw [Equiv.piCongrLeft_apply_apply]; exact hv i trivial)
    (fun w hw i _ ↦ by
      let w' : ∀ k : J, (Y k).space := w
      change (Equiv.piCongrLeft (fun k ↦ (Y k).space) e).symm w' i ∈ (Y (e i)).lattice
      rw [Equiv.piCongrLeft_symm_apply]; exact hw (e i) trivial)

@[simp, grind =]
theorem analyticRep_finPiCongr_hom_apply {I J : Type v} [Fintype I] [Fintype J] (e : I ≃ J)
    (Y : J → ComplexTorus.{u}) (v : (finPi fun i ↦ Y (e i)).space) (i : I) :
    ((finPiCongr e Y).hom.analyticRep v : ∀ j : J, (Y j).space) (e i) =
      (v : ∀ k : I, (Y (e k)).space) i := by
  have h : (finPiCongr e Y).hom.analyticRep =
      ((LinearEquiv.piCongrLeft ℂ (fun j ↦ (Y j).space) e).toLinearMap :
        (finPi fun k ↦ Y (e k)).space →ₗ[ℂ] (finPi Y).space) :=
    Iso.analyticRep_ofAnalyticEquiv_hom _ _ _
  exact (congrFun (α := J) (β := fun j ↦ (Y j).space) (LinearMap.congr_fun h v) (e i)).trans
    (Equiv.piCongrLeft_apply_apply (fun k ↦ (Y k).space) e v i)

@[simp, grind =]
theorem analyticRep_finPiCongr_inv_apply {I J : Type v} [Fintype I] [Fintype J] (e : I ≃ J)
    (Y : J → ComplexTorus.{u}) (w : (finPi Y).space) (i : I) :
    ((finPiCongr e Y).inv.analyticRep w : ∀ k : I, (Y (e k)).space) i =
      (w : ∀ j : J, (Y j).space) (e i) := by
  have h : (finPiCongr e Y).inv.analyticRep =
      ((LinearEquiv.piCongrLeft ℂ (fun j ↦ (Y j).space) e).symm.toLinearMap :
        (finPi Y).space →ₗ[ℂ] (finPi fun k ↦ Y (e k)).space) :=
    analyticRep_ofAnalytic _ _
  exact (congrFun (α := I) (β := fun k ↦ (Y (e k)).space) (LinearMap.congr_fun h w) i).trans
    (Equiv.piCongrLeft_symm_apply (fun k ↦ (Y k).space) e w i)

/-- Splitting isomorphism `(∏ k : Fin (m + n), Y k) ≅ (∏ i : Fin m, ...) × (∏ j : Fin n, ...)`
along `Fin.castAdd` and `Fin.natAdd`. -/
def finPiAddIso {m n : ℕ} (Y : Fin (m + n) → ComplexTorus.{u}) :
    (finPi Y).Iso
      ((finPi fun i : Fin m ↦ Y (Fin.castAdd n i)).prod
        (finPi fun j : Fin n ↦ Y (Fin.natAdd m j))) :=
  Iso.ofAnalyticEquiv
    { toFun v := (fun i ↦ v (Fin.castAdd n i), fun j ↦ v (Fin.natAdd m j))
      invFun p := Fin.addCases (motive := fun k ↦ (Y k).space) p.1 p.2
      left_inv v := funext fun k ↦ Fin.addCases_castAdd_natAdd v k
      right_inv p := by
        let p' : (∀ i : Fin m, (Y (Fin.castAdd n i)).space) ×
            (∀ j : Fin n, (Y (Fin.natAdd m j)).space) := p
        exact Prod.ext
          (funext fun i ↦ Fin.addCases_left (motive := fun k ↦ (Y k).space)
            (left := p'.1) (right := p'.2) i)
          (funext fun j ↦ Fin.addCases_right (motive := fun k ↦ (Y k).space)
            (left := p'.1) (right := p'.2) j)
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (fun v hv ↦ ⟨fun i _ ↦ hv (Fin.castAdd n i) trivial, fun j _ ↦ hv (Fin.natAdd m j) trivial⟩)
    (fun p hp k _ ↦ by
      let p' : (∀ i : Fin m, (Y (Fin.castAdd n i)).space) ×
          (∀ j : Fin n, (Y (Fin.natAdd m j)).space) := p
      refine Fin.addCases (motive := fun r ↦
          Fin.addCases (motive := fun s ↦ (Y s).space) p'.1 p'.2 r ∈ (Y r).lattice)
        (fun i ↦ by rw [Fin.addCases_left]; exact hp.1 i trivial)
        (fun j ↦ by rw [Fin.addCases_right]; exact hp.2 j trivial) k)

/-- Canonical isomorphism `(∏ i : Fin 0, Y i) ≅ zero` for an empty `Fin 0`-indexed product. -/
def finPiZeroIso (Y : Fin 0 → ComplexTorus.{u}) : (finPi Y).Iso zero.{u} :=
  Iso.ofAnalyticEquiv
    { toFun _ := PUnit.unit, invFun _ i := i.elim0, left_inv _ := funext fun i ↦ i.elim0,
      right_inv u := by cases u; rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (fun _ _ ↦ trivial) (fun _ _ i _ ↦ i.elim0)

/-- Canonical isomorphism `(∏ i : Fin 1, Y i) ≅ Y 0` for a `Fin 1`-indexed singleton product. -/
def finPiOneIso (Y : Fin 1 → ComplexTorus.{u}) : (finPi Y).Iso (Y 0) :=
  Iso.ofAnalyticEquiv
    { toFun v := v 0
      invFun y := Fin.cases (motive := fun i : Fin 1 ↦ (Y i).space) y (fun j ↦ j.elim0)
      left_inv v := funext fun i ↦ by refine Fin.cases rfl (fun j ↦ j.elim0) i
      right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (fun v hv ↦ hv 0 trivial) (fun w hw i _ ↦ by refine Fin.cases hw (fun j ↦ j.elim0) i)

/-- Head-tail splitting isomorphism `(∏ k : Fin (n + 1), Y k) ≅ Y 0 × (∏ i : Fin n, Y i.succ)`. -/
def finPiSuccIso {n : ℕ} (Y : Fin (n + 1) → ComplexTorus.{u}) :
    (finPi Y).Iso ((Y 0).prod (finPi fun i : Fin n ↦ Y i.succ)) :=
  Iso.ofAnalyticEquiv
    { toFun v := (v 0, fun i ↦ v i.succ)
      invFun p := Fin.cases (motive := fun k : Fin (n + 1) ↦ (Y k).space) p.1 p.2
      left_inv v := funext fun k ↦ by refine Fin.cases rfl (fun _ ↦ rfl) k
      right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (fun v hv ↦ ⟨hv 0 trivial, fun i _ ↦ hv i.succ trivial⟩)
    (fun p hp k _ ↦ by refine Fin.cases hp.1 (fun i ↦ hp.2 i trivial) k)

private def prodAssocIso (X Y Z : ComplexTorus.{u}) :
    (X.prod (Y.prod Z)).Iso ((X.prod Y).prod Z) :=
  Iso.ofAnalyticEquiv
    { toFun p := ((p.1, p.2.1), p.2.2), invFun q := (q.1.1, (q.1.2, q.2)),
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) (fun _ hq ↦ ⟨hq.1.1, ⟨hq.1.2, hq.2⟩⟩)

private lemma exists_simple_finPi_of_dim :
    ∀ (d : ℕ) {X : ComplexTorus.{u}}, X.dim = d → X.IsPolarizable →
      ∃ (m : ℕ) (S : Fin m → ComplexTorus.{u}),
        (∀ i : Fin m, (S i).IsPolarizable ∧ (S i).IsSimple) ∧ X.AreIsogenous (finPi S) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro X hd hX
    by_cases hd0 : d = 0
    · subst hd0
      let S : Fin 0 → ComplexTorus.{u} := fun i ↦ i.elim0
      have hsub : Subsingleton X.space := finrank_zero_iff.mp hd
      have hisog : (0 : X.Hom (finPi S)).IsIsogeny :=
        (Hom.isIsogeny_iff_dim_eq_and_injective_analyticRep _).mpr
          ⟨by simp [hd, S], fun x y _ ↦ Subsingleton.elim x y⟩
      exact ⟨0, S, fun i ↦ i.elim0, ⟨0, hisog⟩⟩
    · have hpos : 0 < X.dim := hd ▸ Nat.pos_of_ne_zero hd0
      by_cases hsim : X.IsSimple
      · let S : Fin 1 → ComplexTorus.{u} := fun _ ↦ X
        exact ⟨1, S, fun _ ↦ ⟨hX, hsim⟩, (finPiOneIso S).symm.areIsogenous⟩
      · have hns := (isSimple_iff_dim X).not.mp hsim; push Not at hns
        obtain ⟨W, hW, hW_pos, hW_lt⟩ := hns hpos
        obtain ⟨W', hW', _, hiso⟩ := hX.exists_subtorus_complement W hW
        let X₁ := X.subtorus W hW; let X₂ := X.subtorus W' hW'
        have hdim_sum : X₁.dim + X₂.dim = d := by
          have h := hiso.dim_eq; rw [dim_prod] at h; exact h.trans hd
        have hX₁_pos : 0 < X₁.dim := by simpa [X₁, dim_subtorus] using hW_pos
        have hX₁_lt : X₁.dim < d := by simpa [X₁, dim_subtorus, hd] using hW_lt
        obtain ⟨m₁, S₁, hS₁, hiso₁⟩ := ih X₁.dim hX₁_lt rfl (hX.subtorus W hW)
        obtain ⟨m₂, S₂, hS₂, hiso₂⟩ := ih X₂.dim (by omega) rfl (hX.subtorus W' hW')
        let S : Fin (m₁ + m₂) → ComplexTorus.{u} := Fin.addCases S₁ S₂
        have hS_prop : ∀ k : Fin (m₁ + m₂), (S k).IsPolarizable ∧ (S k).IsSimple :=
          Fin.addCases (fun i ↦ by dsimp only [S]; rw [Fin.addCases_left]; exact hS₁ i)
            (fun j ↦ by dsimp only [S]; rw [Fin.addCases_right]; exact hS₂ j)
        have hcast₁ : (finPi S₁).AreIsogenous (finPi fun i : Fin m₁ ↦ S (Fin.castAdd m₂ i)) :=
          AreIsogenous.finPi fun i ↦ by dsimp only [S]; rw [Fin.addCases_left]
        have hcast₂ : (finPi S₂).AreIsogenous (finPi fun j : Fin m₂ ↦ S (Fin.natAdd m₁ j)) :=
          AreIsogenous.finPi fun j ↦ by dsimp only [S]; rw [Fin.addCases_right]
        exact ⟨m₁ + m₂, S, hS_prop,
          hiso.symm.trans ((AreIsogenous.prod (hiso₁.trans hcast₁) (hiso₂.trans hcast₂)).trans
            (finPiAddIso S).symm.areIsogenous)⟩

private lemma group_simple_finPi :
    ∀ {m : ℕ} (S : Fin m → ComplexTorus.{u}),
      (∀ i : Fin m, (S i).IsPolarizable ∧ (S i).IsSimple) →
      ∃ (r : ℕ) (B : Fin r → ComplexTorus.{u}) (k : Fin r → ℕ),
        (∀ i : Fin r, (B i).IsPolarizable ∧ (B i).IsSimple ∧ 1 ≤ k i) ∧
          Pairwise (fun i j ↦ ¬ (B i).AreIsogenous (B j)) ∧
          (finPi S).AreIsogenous (finPi fun i : Fin r ↦ (B i).pow (k i))
  | 0, S, _ =>
    ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      (finPiZeroIso S).areIsogenous.trans (finPiZeroIso _).symm.areIsogenous⟩
  | m + 1, S, hS => by
    classical
    obtain ⟨r, B, k, hBk, hpair, hiso⟩ :=
      group_simple_finPi (fun j : Fin m ↦ S j.succ) (fun j ↦ hS j.succ)
    have hhead : (finPi S).AreIsogenous ((S 0).prod (finPi fun i : Fin r ↦ (B i).pow (k i))) :=
      (finPiSuccIso S).areIsogenous.trans (AreIsogenous.prod (AreIsogenous.refl _) hiso)
    by_cases hex : ∃ i₀ : Fin r, (B i₀).AreIsogenous (S 0)
    · obtain ⟨i₀, hi₀⟩ := hex
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₀).ne'
      let k' : Fin (n + 1) → ℕ := Function.update k i₀ (k i₀ + 1)
      let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 i₀
      have hσ0 : σ 0 = i₀ := Equiv.swap_apply_left 0 i₀
      have hσ_succ : ∀ j : Fin n, σ j.succ ≠ i₀ := fun j hj ↦
        Fin.succ_ne_zero j (σ.injective (hj.trans hσ0.symm))
      let tail : Fin n → ComplexTorus.{u} := fun j ↦ (B (σ j.succ)).pow (k (σ j.succ))
      let tail' : Fin n → ComplexTorus.{u} := fun j ↦ (B (σ j.succ)).pow (k' (σ j.succ))
      have hk'_prop : ∀ i : Fin (n + 1), (B i).IsPolarizable ∧ (B i).IsSimple ∧ 1 ≤ k' i :=
        fun i ↦ ⟨(hBk i).1, (hBk i).2.1, by
          by_cases hi : i = i₀ <;> simp [k', hi, (hBk i).2.2]⟩
      have h1 : (finPi fun i ↦ (B i).pow (k i)).AreIsogenous
          (((B i₀).pow (k i₀)).prod (finPi tail)) :=
        (finPiCongr σ (fun i ↦ (B i).pow (k i))).symm.areIsogenous.trans
          ((finPiSuccIso (fun i ↦ (B (σ i)).pow (k (σ i)))).areIsogenous.trans
            (AreIsogenous.prod (by rw [hσ0]) (AreIsogenous.refl _)))
      have h2 : ((S 0).prod (((B i₀).pow (k i₀)).prod (finPi tail))).AreIsogenous
          (((B i₀).pow (k' i₀)).prod (finPi tail')) := by
        have hpow : ((B i₀).prod ((B i₀).pow (k i₀))).AreIsogenous ((B i₀).pow (k' i₀)) := by
          rw [show k' i₀ = k i₀ + 1 from Function.update_self i₀ (k i₀ + 1) k]
          exact (finPiSuccIso (fun _ : Fin (k i₀ + 1) ↦ B i₀)).symm.areIsogenous
        have htail : (finPi tail).AreIsogenous (finPi tail') :=
          AreIsogenous.finPi fun j ↦ by
            dsimp only [tail, tail']
            rw [show k' (σ j.succ) = k (σ j.succ) from Function.update_of_ne (hσ_succ j) _ k]
        exact (AreIsogenous.prod hi₀.symm (AreIsogenous.refl _)).trans
          ((prodAssocIso _ _ _).areIsogenous.trans (AreIsogenous.prod hpow htail))
      have h3 : (((B i₀).pow (k' i₀)).prod (finPi tail')).AreIsogenous
          (finPi fun i ↦ (B i).pow (k' i)) :=
        (AreIsogenous.prod (by rw [hσ0]) (AreIsogenous.refl _)).trans
          ((finPiSuccIso (fun i ↦ (B (σ i)).pow (k' (σ i)))).symm.areIsogenous.trans
            (finPiCongr σ (fun i ↦ (B i).pow (k' i))).areIsogenous)
      exact ⟨n + 1, B, k', hk'_prop, hpair,
        hhead.trans ((AreIsogenous.prod (AreIsogenous.refl _) h1).trans (h2.trans h3))⟩
    · let B' : Fin (r + 1) → ComplexTorus.{u} := Fin.cases (S 0) B
      let k' : Fin (r + 1) → ℕ := Fin.cases 1 k
      have hB'k' : ∀ i : Fin (r + 1), (B' i).IsPolarizable ∧ (B' i).IsSimple ∧ 1 ≤ k' i :=
        Fin.cases ⟨(hS 0).1, (hS 0).2, le_rfl⟩ hBk
      have hpair' : Pairwise (fun i j : Fin (r + 1) ↦ ¬ (B' i).AreIsogenous (B' j)) := by
        intro i j hij
        refine Fin.cases (fun j hij ↦ ?_) (fun i j hij ↦ ?_) i j hij
        · refine Fin.cases (fun h ↦ absurd rfl h) (fun j _ h0j ↦ hex ⟨j, h0j.symm⟩) j hij
        · refine Fin.cases (fun _ hi0 ↦ hex ⟨i, hi0⟩)
            (fun j hij' ↦ hpair (fun h ↦ hij' (congrArg Fin.succ h))) j hij
      have hpow1 : (S 0).AreIsogenous ((B' 0).pow (k' 0)) :=
        (finPiOneIso (fun _ : Fin 1 ↦ S 0)).symm.areIsogenous
      have hiso' : ((S 0).prod (finPi fun i : Fin r ↦ (B i).pow (k i))).AreIsogenous
          (finPi fun i : Fin (r + 1) ↦ (B' i).pow (k' i)) :=
        (AreIsogenous.prod hpow1 (AreIsogenous.refl _)).trans
          (finPiSuccIso (fun i : Fin (r + 1) ↦ (B' i).pow (k' i))).symm.areIsogenous
      exact ⟨r + 1, B', k', hB'k', hpair', hhead.trans hiso'⟩

/-- **Poincaré's Complete Reducibility Theorem**: every polarizable complex torus `X` is isogenous
to a finite product `∏ i : Fin r, (B i) ^ (k i)` where each `B i` is polarizable and simple, the
multiplicities satisfy `1 ≤ k i`, and the factors `B i` are pairwise non-isogenous. -/
theorem IsPolarizable.exists_simple_pow_decomposition {X : ComplexTorus.{u}}
    (hX : X.IsPolarizable) :
    ∃ (r : ℕ) (B : Fin r → ComplexTorus.{u}) (k : Fin r → ℕ),
      (∀ i : Fin r, (B i).IsPolarizable ∧ (B i).IsSimple ∧ 1 ≤ k i) ∧
        Pairwise (fun i j ↦ ¬ (B i).AreIsogenous (B j)) ∧
        X.AreIsogenous (ComplexTorus.finPi fun i : Fin r ↦ (B i).pow (k i)) := by
  obtain ⟨m, S, hS, hiso₁⟩ := exists_simple_finPi_of_dim X.dim rfl hX
  obtain ⟨r, B, k, hBk, hpair, hiso₂⟩ := group_simple_finPi S hS
  exact ⟨r, B, k, hBk, hpair, hiso₁.trans hiso₂⟩

/-! ### 3. Schur Hom-vanishing, Picard additivity, and the simple subtorus criterion -/

/-- **Schur's lemma for simple complex tori**: any homomorphism between non-isogenous simple
complex tori is zero. -/
theorem Hom.eq_zero_of_isSimple_of_not_areIsogenous {A B : ComplexTorus.{u}}
    (hA : A.IsSimple) (hB : B.IsSimple) (hAB : ¬ A.AreIsogenous B) (f : A.Hom B) : f = 0 := by
  by_contra hf
  exact hAB ⟨f, Hom.isIsogeny_of_isSimple hA hB hf⟩

/-- If `A` and `B` are non-isogenous simple complex tori, then `finrank ℤ (A.Hom B) = 0`. -/
theorem finrank_hom_eq_zero_of_isSimple_of_not_areIsogenous {A B : ComplexTorus.{u}}
    (hA : A.IsSimple) (hB : B.IsSimple) (hAB : ¬ A.AreIsogenous B) :
    Module.finrank ℤ (A.Hom B) = 0 := by
  have _ : Subsingleton (A.Hom B) :=
    ⟨fun f g ↦ sub_eq_zero.mp (Hom.eq_zero_of_isSimple_of_not_areIsogenous hA hB hAB (f - g))⟩
  exact Module.finrank_zero_of_subsingleton

/-- If `A` and `B` are non-isogenous simple complex tori, then for all `k₁, k₂ : ℕ`,
`finrank ℤ ((A.pow k₁).Hom (B.pow k₂)) = 0`. -/
theorem finrank_hom_pow_eq_zero_of_isSimple_of_not_areIsogenous {A B : ComplexTorus.{u}}
    (hA : A.IsSimple) (hB : B.IsSimple) (hAB : ¬ A.AreIsogenous B) (k₁ k₂ : ℕ) :
    Module.finrank ℤ ((A.pow k₁).Hom (B.pow k₂)) = 0 := by
  change Module.finrank ℤ ((finPi fun _ : Fin k₁ ↦ A).Hom (finPi fun _ : Fin k₂ ↦ B)) = 0
  rw [finrank_hom_finPi_left]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [finrank_hom_finPi_right]
  exact Finset.sum_eq_zero fun _ _ ↦ finrank_hom_eq_zero_of_isSimple_of_not_areIsogenous hA hB hAB

/-- **Picard number additivity across Hom-orthogonal factors**: if `Y : Fin r → ComplexTorus` is a
family of polarizable complex tori with `finrank ℤ ((Y i).Hom (Y j)) = 0` for all `i ≠ j`, then
`(finPi Y).picardNumber = ∑ i, (Y i).picardNumber`. -/
theorem picardNumber_finPi_of_finrank_hom_eq_zero {r : ℕ} {Y : Fin r → ComplexTorus.{u}}
    (hpol : ∀ i : Fin r, (Y i).IsPolarizable)
    (hhom : ∀ i j : Fin r, i ≠ j → Module.finrank ℤ ((Y i).Hom (Y j)) = 0) :
    (finPi Y).picardNumber = ∑ i : Fin r, (Y i).picardNumber := by
  induction r with
  | zero =>
    rw [(finPiZeroIso Y).picardNumber_eq, picardNumber_eq_zero_of_dim_eq_zero dim_zero]; simp
  | succ n ih =>
    rw [(finPiSuccIso Y).picardNumber_eq,
      picardNumber_prod (hpol 0) (IsPolarizable.finPi fun i : Fin n ↦ hpol i.succ),
      finrank_hom_finPi_right]
    have hsum0 : (∑ i : Fin n, Module.finrank ℤ ((Y 0).Hom (Y i.succ))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hhom 0 i.succ (Fin.succ_ne_zero i).symm
    have htail : (finPi fun i : Fin n ↦ Y i.succ).picardNumber =
        ∑ i : Fin n, (Y i.succ).picardNumber :=
      ih (fun i ↦ hpol i.succ) fun i j hij ↦ hhom i.succ j.succ ((Fin.succ_injective n).ne hij)
    rw [hsum0, add_zero, htail, Fin.sum_univ_succ]

/-- **Picard number of an isotypic decomposition**: if `B : Fin r → ComplexTorus` is a family of
pairwise non-isogenous simple polarizable complex tori, then for any `k : Fin r → ℕ`,
`(finPi fun i ↦ (B i).pow (k i)).picardNumber = ∑ i, ((B i).pow (k i)).picardNumber`. -/
theorem picardNumber_finPi_pow_of_pairwise_not_areIsogenous {r : ℕ}
    {B : Fin r → ComplexTorus.{u}} (k : Fin r → ℕ)
    (hpol : ∀ i : Fin r, (B i).IsPolarizable) (hsim : ∀ i : Fin r, (B i).IsSimple)
    (hpair : Pairwise fun i j ↦ ¬ (B i).AreIsogenous (B j)) :
    (finPi fun i ↦ (B i).pow (k i)).picardNumber = ∑ i : Fin r, ((B i).pow (k i)).picardNumber :=
  picardNumber_finPi_of_finrank_hom_eq_zero (fun i ↦ (hpol i).pow (k i)) fun i j hij ↦
    finrank_hom_pow_eq_zero_of_isSimple_of_not_areIsogenous
      (hsim i) (hsim j) (hpair hij) (k i) (k j)

private def powProj (X : ComplexTorus.{u}) {k : ℕ} (m : Fin k) : (X.pow k).Hom X :=
  finPiProj (fun _ : Fin k ↦ X) m

private lemma analyticRep_powProj (X : ComplexTorus.{u}) {k : ℕ} (m : Fin k) :
    (powProj X m).analyticRep = (LinearMap.proj m : (X.pow k).space →ₗ[ℂ] X.space) :=
  analyticRep_finPiProj (fun _ : Fin k ↦ X) m

private lemma analyticRep_finPiSingle_injective {I : Type v} [Fintype I] [DecidableEq I]
    (Y : I → ComplexTorus.{u}) (i : I) : Injective (finPiSingle Y i).analyticRep := by
  rw [analyticRep_finPiSingle]
  intro x y hxy
  have hi : Pi.single (M := fun k ↦ (Y k).space) i x i =
      Pi.single (M := fun k ↦ (Y k).space) i y i :=
    congrFun (α := I) (β := fun k ↦ (Y k).space) hxy i
  rwa [Pi.single_eq_same, Pi.single_eq_same] at hi

private def powSingle (X : ComplexTorus.{u}) {k : ℕ} (m : Fin k) : X.Hom (X.pow k) :=
  finPiSingle (fun _ : Fin k ↦ X) m

private lemma analyticRep_powSingle_injective (X : ComplexTorus.{u}) {k : ℕ} (m : Fin k) :
    Injective (powSingle X m).analyticRep :=
  analyticRep_finPiSingle_injective (fun _ : Fin k ↦ X) m

/-- **Simple subtorus criterion on a Poincaré decomposition**: if `S` is simple and `X` is
isogenous to `∏ i : Fin r, (B i) ^ (k i)` with each `B i` simple and `1 ≤ k i`, then `X` contains
a complex subtorus isogenous to `S` if and only if some factor `B i` is isogenous to `S`. -/
theorem exists_subtorus_areIsogenous_iff_exists_factor {X S : ComplexTorus.{u}} {r : ℕ}
    {B : Fin r → ComplexTorus.{u}} {k : Fin r → ℕ} (hS : S.IsSimple)
    (hsim : ∀ i : Fin r, (B i).IsSimple) (hk : ∀ i : Fin r, 1 ≤ k i)
    (hiso : X.AreIsogenous (finPi fun i : Fin r ↦ (B i).pow (k i))) :
    (∃ (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W),
      (X.subtorus W hW).AreIsogenous S) ↔
      ∃ i : Fin r, (B i).AreIsogenous S := by
  let P : Fin r → ComplexTorus.{u} := fun i ↦ (B i).pow (k i)
  constructor
  · rintro ⟨W, hW, hWS⟩
    obtain ⟨g, hg⟩ := hWS.symm; obtain ⟨f, hf⟩ := hiso
    let h : S.Hom (finPi P) := f.comp ((X.subtorusIncl W hW).comp g)
    have hh_inj : Injective h.analyticRep := by
      dsimp only [h]; rw [analyticRep_comp, analyticRep_comp, analyticRep_subtorusIncl]
      exact (f.isIsogeny_iff_bijective_analyticRep.mp hf).1.comp
        (W.subtype_injective.comp (g.isIsogeny_iff_bijective_analyticRep.mp hg).1)
    have _ : Nontrivial S.space := Module.nontrivial_of_finrank_pos hS.1
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : S.space)
    have hhv₀ : h.analyticRep v₀ ≠ 0 := fun h0 ↦
      hv₀ (hh_inj (h0.trans (map_zero h.analyticRep).symm))
    have hex : ∃ (i : Fin r) (m : Fin (k i)),
        ((h.analyticRep v₀ : ∀ j, (P j).space) i : Fin (k i) → (B i).space) m ≠ 0 := by
      by_contra hall; push Not at hall
      exact hhv₀ (funext fun i ↦ funext fun m ↦ hall i m)
    obtain ⟨i, m, him⟩ := hex
    let p : S.Hom (B i) := (powProj (B i) m).comp ((finPiProj P i).comp h)
    have hp_ne : p ≠ 0 := fun hp0 ↦ him <| by
      have h0 : p.analyticRep v₀ = 0 := by rw [hp0, map_zero, LinearMap.zero_apply]
      dsimp only [p] at h0
      rw [analyticRep_comp, LinearMap.comp_apply, analyticRep_comp, LinearMap.comp_apply,
        analyticRep_powProj, analyticRep_finPiProj] at h0
      exact h0
    exact ⟨i, AreIsogenous.symm ⟨p, Hom.isIsogeny_of_isSimple hS (hsim i) hp_ne⟩⟩
  · rintro ⟨i, hiS⟩
    obtain ⟨e, he⟩ := hiS.symm; obtain ⟨f, hf⟩ := hiso.symm
    let m₀ : Fin (k i) := ⟨0, hk i⟩
    let u : S.Hom X := f.comp ((finPiSingle P i).comp ((powSingle (B i) m₀).comp e))
    have hu_inj : Injective u.analyticRep := by
      dsimp only [u]; rw [analyticRep_comp, analyticRep_comp, analyticRep_comp]
      exact (f.isIsogeny_iff_bijective_analyticRep.mp hf).1.comp
        ((analyticRep_finPiSingle_injective P i).comp
          ((analyticRep_powSingle_injective (B i) m₀).comp
            (e.isIsogeny_iff_bijective_analyticRep.mp he).1))
    let W : Submodule ℂ X.space := LinearMap.range u.analyticRep
    have hW : X.IsSubtorusSubspace W := u.isSubtorusSubspace_range
    let A : S.space →ₗ[ℂ] (X.subtorus W hW).space := u.analyticRep.rangeRestrict
    have hA : ∀ v ∈ S.lattice, A v ∈ (X.subtorus W hW).lattice :=
      fun _ hv ↦ analyticRep_mem_lattice u hv
    let q : S.Hom (X.subtorus W hW) := Hom.ofAnalytic A hA
    have hq : q.IsIsogeny := by
      rw [Hom.isIsogeny_iff_bijective_analyticRep, show q.analyticRep = A from
        analyticRep_ofAnalytic A hA]
      exact ⟨fun x y hxy ↦ hu_inj (congrArg Subtype.val hxy),
        u.analyticRep.surjective_rangeRestrict⟩
    exact ⟨W, hW, AreIsogenous.symm ⟨q, hq⟩⟩

/-! ### 4. Concrete upper-half-plane abelian surface and power benchmarks -/

private lemma not_areIsogenous_ofUpperHalfPlane_I_cbrt_two :
    let hτ : ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I).im ≠ 0 := by simp
    ¬ (ofUpperHalfPlane Complex.I (by simp)).AreIsogenous
      (ofUpperHalfPlane ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I) hτ) := by
  intro hτ hiso
  exact not_hasComplexMultiplication_ofUpperHalfPlane_cbrt_two_mul_I
    (hiso.hasComplexMultiplication_iff.mp hasComplexMultiplication_ofUpperHalfPlane_I)

/-- **Concrete `2`-dimensional Picard additivity benchmark**: the product `E_i × E_{2^(1/3) i}` of
the Gaussian CM elliptic curve and the non-CM elliptic curve `ℂ / (ℤ · 2^(1/3) i + ℤ)` has Picard
number `2`. -/
theorem picardNumber_prod_ofUpperHalfPlane_I_cbrt_two :
    have hτ : ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I).im ≠ 0 := by simp
    ((ofUpperHalfPlane Complex.I (by simp)).prod
      (ofUpperHalfPlane ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I) hτ)).picardNumber = 2 := by
  intro hτ
  let E₁ := ofUpperHalfPlane Complex.I (by simp)
  let E₂ := ofUpperHalfPlane ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I) hτ
  have hE₁ : E₁.IsEllipticCurve := isEllipticCurve_ofUpperHalfPlane _ _
  have hE₂ : E₂.IsEllipticCurve := isEllipticCurve_ofUpperHalfPlane _ hτ
  rw [picardNumber_prod hE₁.isPolarizable hE₂.isPolarizable, hE₁.picardNumber_eq_one,
    hE₂.picardNumber_eq_one,
    finrank_hom_eq_zero_of_isSimple_of_not_areIsogenous hE₁.isSimple hE₂.isSimple
      not_areIsogenous_ofUpperHalfPlane_I_cbrt_two]

/-- **Concrete negative simple-subtorus benchmark**: for every `k ≥ 1`, the `k`-fold power
`(E_i)^k` of the Gaussian CM elliptic curve contains no complex subtorus isogenous to the non-CM
elliptic curve `E_{2^(1/3) i}`. -/
theorem not_exists_subtorus_pow_I_areIsogenous_cbrt_two {k : ℕ} (hk : 1 ≤ k) :
    have hτ : ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I).im ≠ 0 := by simp
    ¬ ∃ (W : Submodule ℂ ((ofUpperHalfPlane Complex.I (by simp)).pow k).space)
      (hW : ((ofUpperHalfPlane Complex.I (by simp)).pow k).IsSubtorusSubspace W),
      (((ofUpperHalfPlane Complex.I (by simp)).pow k).subtorus W hW).AreIsogenous
        (ofUpperHalfPlane ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I) hτ) := by
  intro hτ hex
  let E₁ := ofUpperHalfPlane Complex.I (by simp)
  let E₂ := ofUpperHalfPlane ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I) hτ
  have hE₁ : E₁.IsSimple := (isEllipticCurve_ofUpperHalfPlane _ _).isSimple
  have hE₂ : E₂.IsSimple := (isEllipticCurve_ofUpperHalfPlane _ hτ).isSimple
  have hiso : (E₁.pow k).AreIsogenous (finPi fun _ : Fin 1 ↦ E₁.pow k) :=
    (finPiOneIso fun _ : Fin 1 ↦ E₁.pow k).symm.areIsogenous
  obtain ⟨_, hi⟩ :=
    (exists_subtorus_areIsogenous_iff_exists_factor hE₂ (fun _ ↦ hE₁) (fun _ ↦ hk) hiso).mp hex
  exact not_areIsogenous_ofUpperHalfPlane_I_cbrt_two hi

end ComplexTorus

end PaperLib.AlgebraicGeometry
