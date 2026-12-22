/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BrauerConfiguration.BrauerTree

/-!
# Configuration Equivalences and Canonical Star Brauer Trees

This module constructs:
1. Bundled ribbon-angle equivalences `ConfigEquiv` between Brauer
   configurations across arbitrary half-edge universes `u₁` and `u₂`, together with composition,
   symmetry, and the induced unpruned algebra isomorphism
   `ConfigEquiv.fullBrauerAlgEquiv`.
2. The canonical `(e, m)`-star Brauer tree `starBrauerTree` on `Fin (2 * e)`
   (`e ≥ 1`, `m ≥ 1`), proving its `IsBrauerTree` instance, polygon count `e`, and exceptional
   multiplicity `m`.
3. Star recognition (`nonempty_configEquiv_starBrauerTree`) and single-edge
   reduction (`nonempty_configEquiv_starBrauerTree_of_card_polygon_eq_one`).

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

universe w u u₁ u₂ u₃

namespace PaperLib.BrauerTreeDerived

open BrauerConfiguration

open TauCeti TauCeti.PathAlgebra TauCeti.Quiver

section ConfigEquiv

/-- A *configuration equivalence* between two ribbon-angle Brauer configurations `Γ₁` and `Γ₂` is a
bijection of half-edges intertwining the cyclic vertex permutations `σ`, the polygon equivalence
relations `ψ`, and the vertex multiplicities `m`. -/
structure ConfigEquiv {H₁ : Type u₁} {H₂ : Type u₂}
    (Γ₁ : BrauerConfiguration H₁) (Γ₂ : BrauerConfiguration H₂) where
  /-- Underlying bijection between half-edge types. -/
  toEquiv : H₁ ≃ H₂
  /-- Intertwining of cyclic vertex permutations `σ`. -/
  map_σ : ∀ h : H₁, toEquiv (Γ₁.σ h) = Γ₂.σ (toEquiv h)
  /-- Bidirectional preservation of polygon equivalence `ψ`. -/
  map_ψ : ∀ h₁ h₂ : H₁, Γ₁.ψ h₁ h₂ ↔ Γ₂.ψ (toEquiv h₁) (toEquiv h₂)
  /-- Preservation of incident vertex multiplicities `m`. -/
  map_m : ∀ h : H₁, Γ₁.m (Γ₁.s h) = Γ₂.m (Γ₂.s (toEquiv h))

namespace ConfigEquiv

variable {H₁ : Type u₁} {H₂ : Type u₂} {H₃ : Type u₃}
  {Γ₁ : BrauerConfiguration H₁} {Γ₂ : BrauerConfiguration H₂} {Γ₃ : BrauerConfiguration H₃}

private theorem map_σ_pow (e : ConfigEquiv Γ₁ Γ₂) (n : ℕ) (h : H₁) :
    e.toEquiv ((Γ₁.σ ^ n) h) = (Γ₂.σ ^ n) (e.toEquiv h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e.map_σ, ih]

/-- Inverse configuration equivalence `ConfigEquiv Γ₂ Γ₁`. -/
def symm (e : ConfigEquiv Γ₁ Γ₂) : ConfigEquiv Γ₂ Γ₁ where
  toEquiv := e.toEquiv.symm
  map_σ h := e.toEquiv.injective (by
    rw [e.toEquiv.apply_symm_apply, e.map_σ, e.toEquiv.apply_symm_apply])
  map_ψ h₁ h₂ := by
    rw [e.map_ψ, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]
  map_m h := by
    have hm := e.map_m (e.toEquiv.symm h)
    rw [e.toEquiv.apply_symm_apply] at hm
    exact hm.symm

/-- Composition of configuration equivalences `ConfigEquiv Γ₁ Γ₃`. -/
def trans (e₁ : ConfigEquiv Γ₁ Γ₂) (e₂ : ConfigEquiv Γ₂ Γ₃) : ConfigEquiv Γ₁ Γ₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_σ h := by
    change e₂.toEquiv (e₁.toEquiv (Γ₁.σ h)) = Γ₃.σ (e₂.toEquiv (e₁.toEquiv h))
    rw [e₁.map_σ, e₂.map_σ]
  map_ψ h₁ h₂ := (e₁.map_ψ h₁ h₂).trans (e₂.map_ψ (e₁.toEquiv h₁) (e₁.toEquiv h₂))
  map_m h := (e₁.map_m h).trans (e₂.map_m (e₁.toEquiv h))

@[simp]
theorem symm_toEquiv (e : ConfigEquiv Γ₁ Γ₂) : e.symm.toEquiv = e.toEquiv.symm := by
  unfold symm
  rfl

@[simp]
theorem symm_symm (e : ConfigEquiv Γ₁ Γ₂) : e.symm.symm = e := by
  cases e
  rfl

/-- Induced polygon equivalence `Γ₁.Polygon ≃ Γ₂.Polygon`. -/
def polygonEquiv (e : ConfigEquiv Γ₁ Γ₂) : Γ₁.Polygon ≃ Γ₂.Polygon where
  toFun := Quotient.lift (fun h ↦ Γ₂.polygonOf (e.toEquiv h)) fun _ _ hψ ↦
    (Γ₂.polygonOf_eq_iff).mpr ((e.map_ψ _ _).mp hψ)
  invFun := Quotient.lift (fun h ↦ Γ₁.polygonOf (e.symm.toEquiv h)) fun _ _ hψ ↦
    (Γ₁.polygonOf_eq_iff).mpr ((e.symm.map_ψ _ _).mp hψ)
  left_inv U := by
    obtain ⟨h, rfl⟩ := Γ₁.exists_polygonOf_eq U
    change Γ₁.polygonOf (e.toEquiv.symm (e.toEquiv h)) = Γ₁.polygonOf h
    rw [e.toEquiv.symm_apply_apply]
  right_inv U := by
    obtain ⟨h, rfl⟩ := Γ₂.exists_polygonOf_eq U
    change Γ₂.polygonOf (e.toEquiv (e.toEquiv.symm h)) = Γ₂.polygonOf h
    rw [e.toEquiv.apply_symm_apply]

@[simp]
theorem polygonEquiv_polygonOf (e : ConfigEquiv Γ₁ Γ₂) (h : H₁) :
    e.polygonEquiv (Γ₁.polygonOf h) = Γ₂.polygonOf (e.toEquiv h) := by
  unfold polygonEquiv
  rfl

private theorem map_valency (e : ConfigEquiv Γ₁ Γ₂) (h : H₁) :
    Γ₂.valency (Γ₂.s (e.toEquiv h)) = Γ₁.valency (Γ₁.s h) := by
  rw [Γ₁.valency_s, Γ₂.valency_s, Γ₁.anglePeriod_def, Γ₂.anglePeriod_def]
  have hper : ∀ n : ℕ, (Γ₂.σ ^ n) (e.toEquiv h) = e.toEquiv h ↔ (Γ₁.σ ^ n) h = h := fun n ↦ by
    rw [← e.map_σ_pow, e.toEquiv.injective.eq_iff]
  have hdvd₁ : Function.minimalPeriod Γ₂.σ (e.toEquiv h) ∣ Function.minimalPeriod Γ₁.σ h := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    exact (hper _).mpr (Function.isPeriodicPt_minimalPeriod Γ₁.σ h)
  have hdvd₂ : Function.minimalPeriod Γ₁.σ h ∣ Function.minimalPeriod Γ₂.σ (e.toEquiv h) := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    exact (hper _).mp (Function.isPeriodicPt_minimalPeriod Γ₂.σ (e.toEquiv h))
  exact Nat.dvd_antisymm hdvd₁ hdvd₂

private theorem map_specialCycleLength (e : ConfigEquiv Γ₁ Γ₂) (h : H₁) :
    Γ₂.specialCycleLength (e.toEquiv h) = Γ₁.specialCycleLength h := by
  rw [Γ₁.specialCycleLength_apply, Γ₂.specialCycleLength_apply, ← e.map_m, e.map_valency]

private theorem map_isTruncated_iff (e : ConfigEquiv Γ₁ Γ₂) (h : H₁) :
    Γ₂.IsTruncated (Γ₂.s (e.toEquiv h)) ↔ Γ₁.IsTruncated (Γ₁.s h) := by
  rw [Γ₁.isTruncated_iff, Γ₂.isTruncated_iff, ← e.map_m, e.map_valency]

/-- Induced quiver prefunctor `Γ₁.FullQuiverVertex ⥤q Γ₂.FullQuiverVertex`. -/
def toFullPrefunctor (e : ConfigEquiv Γ₁ Γ₂) :
    Prefunctor Γ₁.FullQuiverVertex Γ₂.FullQuiverVertex where
  obj u := ⟨e.polygonEquiv u.polygon⟩
  map α :=
    { angle := e.toEquiv α.angle
      source_eq := by
        rcases α with ⟨h, rfl, rfl⟩
        rfl
      target_eq := by
        rcases α with ⟨h, rfl, rfl⟩
        apply FullQuiverVertex.ext
        change Γ₂.polygonOf (Γ₂.σ (e.toEquiv h)) = e.polygonEquiv (Γ₁.polygonOf (Γ₁.σ h))
        rw [polygonEquiv_polygonOf, e.map_σ] }

private theorem bijective_toFullPrefunctor_obj (e : ConfigEquiv Γ₁ Γ₂) :
    Function.Bijective e.toFullPrefunctor.obj := by
  refine ⟨fun ⟨u₁⟩ ⟨u₂⟩ h ↦ ?_, fun ⟨v⟩ ↦ ⟨⟨e.polygonEquiv.symm v⟩, ?_⟩⟩
  · have hp : e.polygonEquiv u₁ = e.polygonEquiv u₂ := congrArg FullQuiverVertex.polygon h
    exact FullQuiverVertex.ext (e.polygonEquiv.injective hp)
  · exact FullQuiverVertex.ext (e.polygonEquiv.apply_symm_apply v)

private noncomputable def toFullPathAlgHom (R : Type w) [CommRing R]
    [Finite H₁] [Finite H₂] (e : ConfigEquiv Γ₁ Γ₂) :
    pathAlgebra R Γ₁.FullQuiverVertex →ₐ[R] pathAlgebra R Γ₂.FullQuiverVertex :=
  PathAlgebra.mapAlgHom R e.toFullPrefunctor e.bijective_toFullPrefunctor_obj

private theorem toFullPathAlgHom_ofPath_fullOrbit (R : Type w) [CommRing R]
    [Finite H₁] [Finite H₂] (e : ConfigEquiv Γ₁ Γ₂) (h : H₁) (n : ℕ) :
    e.toFullPathAlgHom R (ofPath (Γ₁.fullOrbitTotalPath h n)) =
      ofPath (Γ₂.fullOrbitTotalPath (e.toEquiv h) n) := by
  induction n with
  | zero =>
    rw [Γ₁.ofPath_fullOrbitTotalPath_zero R, Γ₂.ofPath_fullOrbitTotalPath_zero R]
    unfold toFullPathAlgHom
    rw [PathAlgebra.mapAlgHom_vertexIdempotent]
    rfl
  | succ n ih =>
    rw [Γ₁.ofPath_fullOrbitTotalPath_succ R, Γ₂.ofPath_fullOrbitTotalPath_succ R, map_mul, ih]
    congr 1
    unfold toFullPathAlgHom
    rw [PathAlgebra.mapAlgHom_ofArrow]
    have _hmap : e.toFullPrefunctor.obj (Γ₁.fullVertex ((Γ₁.σ ^ n) h)) =
        Γ₂.fullVertex ((Γ₂.σ ^ n) (e.toEquiv h)) := by
      apply FullQuiverVertex.ext
      change e.polygonEquiv (Γ₁.polygonOf ((Γ₁.σ ^ n) h)) =
        Γ₂.polygonOf ((Γ₂.σ ^ n) (e.toEquiv h))
      rw [polygonEquiv_polygonOf, e.map_σ_pow]
    have _hmap₂ : e.toFullPrefunctor.obj (Γ₁.fullVertex (Γ₁.σ ((Γ₁.σ ^ n) h))) =
        Γ₂.fullVertex (Γ₂.σ ((Γ₂.σ ^ n) (e.toEquiv h))) := by
      apply FullQuiverVertex.ext
      change e.polygonEquiv (Γ₁.polygonOf (Γ₁.σ ((Γ₁.σ ^ n) h))) =
        Γ₂.polygonOf (Γ₂.σ ((Γ₂.σ ^ n) (e.toEquiv h)))
      rw [polygonEquiv_polygonOf, e.map_σ, e.map_σ_pow]
    rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ← TotalPath.ofHom_def, ← TotalPath.ofHom_def]
    congr 1
    refine TotalPath.ext_of_length_pos_toTotalList (by simp) ?_
    simp only [TotalPath.ofHom_def, TotalPath.toTotalList_mk, Quiver.Path.toTotalList_toPath,
      List.cons.injEq, and_true]
    exact Γ₂.fullArrowTotalEquiv.injective (e.map_σ_pow n h)

private theorem toFullPathAlgHom_comp_symm (R : Type w) [CommRing R]
    [Finite H₁] [Finite H₂] (e : ConfigEquiv Γ₁ Γ₂) :
    (e.symm.toFullPathAlgHom R).comp (e.toFullPathAlgHom R) =
      AlgHom.id R (pathAlgebra R Γ₁.FullQuiverVertex) := by
  refine algHom_ext_vertexIdempotent_ofArrow R (fun u ↦ ?_) (fun {u v} α ↦ ?_)
  · rcases u with ⟨U⟩
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    unfold toFullPathAlgHom
    rw [PathAlgebra.mapAlgHom_vertexIdempotent, PathAlgebra.mapAlgHom_vertexIdempotent]
    congr 1
    apply FullQuiverVertex.ext
    exact e.polygonEquiv.symm_apply_apply U
  · rcases α with ⟨h, rfl, rfl⟩
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    unfold toFullPathAlgHom
    rw [PathAlgebra.mapAlgHom_ofArrow, PathAlgebra.mapAlgHom_ofArrow,
      ofArrow_eq_ofPath, ofArrow_eq_ofPath, ← TotalPath.ofHom_def, ← TotalPath.ofHom_def]
    congr 1
    refine TotalPath.ext_of_length_pos_toTotalList (by simp) ?_
    simp only [TotalPath.ofHom_def, TotalPath.toTotalList_mk, Quiver.Path.toTotalList_toPath,
      List.cons.injEq, and_true]
    exact Γ₁.fullArrowTotalEquiv.injective (e.toEquiv.symm_apply_apply h)

private theorem fullBrauerIdeal_le_ker (R : Type w) [CommRing R]
    [Finite H₁] [Finite H₂] (e : ConfigEquiv Γ₁ Γ₂) :
    ∀ x ∈ Γ₁.fullBrauerIdeal R,
      (Γ₂.mkQFullBrauerAlgebra R).comp (e.toFullPathAlgHom R) x = 0 := by
  rw [Γ₁.forall_mem_fullBrauerIdeal_apply_eq_zero_iff R]
  intro r hr
  rw [AlgHom.comp_apply, Γ₂.mkQFullBrauerAlgebra_eq_zero_iff R]
  rcases (Γ₁.mem_fullBrauerRelationSet_iff R).mp hr with hr1 | hr2
  · obtain ⟨h, f, hp, rfl⟩ := (Γ₁.mem_fullBC1Set_iff R).mp hr1
    rw [map_sub, Γ₁.fullSpecialCycleElem_def R, Γ₁.fullSpecialCycleElem_def R,
      fullSpecialCycleTotalPath_def, fullSpecialCycleTotalPath_def,
      e.toFullPathAlgHom_ofPath_fullOrbit R, e.toFullPathAlgHom_ofPath_fullOrbit R,
      ← e.map_specialCycleLength h, ← e.map_specialCycleLength f,
      ← fullSpecialCycleTotalPath_def, ← fullSpecialCycleTotalPath_def,
      ← Γ₂.fullSpecialCycleElem_def R, ← Γ₂.fullSpecialCycleElem_def R]
    refine Γ₂.fullBC1_mem_fullBrauerIdeal R ?_
    rw [Γ₂.polygonOf_eq_iff, ← e.map_ψ]
    exact (Γ₁.polygonOf_eq_iff).mp hp
  · obtain ⟨u, m, v, α, β, hnot, rfl⟩ := (Γ₁.mem_fullBC2Set_iff R).mp hr2
    unfold toFullPathAlgHom
    rw [PathAlgebra.mapAlgHom_ofPath, Prefunctor.mapTotalPath_mk, Prefunctor.mapPath_comp,
      Prefunctor.mapPath_toPath, Prefunctor.mapPath_toPath]
    refine Γ₂.fullBC2_mem_fullBrauerIdeal R (e.toFullPrefunctor.map α)
      (e.toFullPrefunctor.map β) ?_
    rw [Γ₂.isSubpathOfFullSpecialCycle_iff]
    rintro ⟨hangle, hnt⟩
    apply hnot
    rw [Γ₁.isSubpathOfFullSpecialCycle_iff]
    refine ⟨e.toEquiv.injective ?_, (e.map_isTruncated_iff α.angle).not.mp hnt⟩
    rw [e.map_σ]
    exact hangle

/-- Induced `R`-algebra homomorphism `Γ₁.FullBrauerAlgebra R →ₐ[R] Γ₂.FullBrauerAlgebra R`. -/
noncomputable def toFullBrauerAlgHom (R : Type w) [CommRing R]
    [Finite H₁] [Finite H₂] (e : ConfigEquiv Γ₁ Γ₂) :
    Γ₁.FullBrauerAlgebra R →ₐ[R] Γ₂.FullBrauerAlgebra R :=
  Ideal.Quotient.liftₐ (Γ₁.fullBrauerIdeal R)
    ((Γ₂.mkQFullBrauerAlgebra R).comp (e.toFullPathAlgHom R))
    (e.fullBrauerIdeal_le_ker R)

private theorem toFullBrauerAlgHom_mkQ (R : Type w) [CommRing R]
    [Finite H₁] [Finite H₂] (e : ConfigEquiv Γ₁ Γ₂)
    (x : pathAlgebra R Γ₁.FullQuiverVertex) :
    e.toFullBrauerAlgHom R (Γ₁.mkQFullBrauerAlgebra R x) =
      Γ₂.mkQFullBrauerAlgebra R (e.toFullPathAlgHom R x) := by
  unfold toFullBrauerAlgHom
  exact Ideal.Quotient.liftₐ_apply (Γ₁.fullBrauerIdeal R)
    ((Γ₂.mkQFullBrauerAlgebra R).comp (e.toFullPathAlgHom R))
    (e.fullBrauerIdeal_le_ker R) x

/-- Canonical `R`-algebra isomorphism `Γ₁.FullBrauerAlgebra R ≃ₐ[R] Γ₂.FullBrauerAlgebra R`
induced by a configuration equivalence `e : ConfigEquiv Γ₁ Γ₂`. -/
noncomputable def fullBrauerAlgEquiv (R : Type w) [CommRing R]
    [Finite H₁] [Finite H₂] (e : ConfigEquiv Γ₁ Γ₂) :
    Γ₁.FullBrauerAlgebra R ≃ₐ[R] Γ₂.FullBrauerAlgebra R :=
  AlgEquiv.ofAlgHom (e.toFullBrauerAlgHom R) (e.symm.toFullBrauerAlgHom R)
    (Ideal.Quotient.algHom_ext R (algHom_ext_vertexIdempotent_ofArrow R
      (fun u ↦ by
        change e.toFullBrauerAlgHom R (e.symm.toFullBrauerAlgHom R
          (Γ₂.mkQFullBrauerAlgebra R (vertexIdempotent R u))) =
          Γ₂.mkQFullBrauerAlgebra R (vertexIdempotent R u)
        rw [toFullBrauerAlgHom_mkQ, toFullBrauerAlgHom_mkQ]
        have hcomp := AlgHom.congr_fun (e.symm.toFullPathAlgHom_comp_symm R) (vertexIdempotent R u)
        rw [AlgHom.comp_apply, AlgHom.id_apply, e.symm_symm] at hcomp
        rw [hcomp])
      (fun α ↦ by
        change e.toFullBrauerAlgHom R (e.symm.toFullBrauerAlgHom R
          (Γ₂.mkQFullBrauerAlgebra R (ofArrow α))) =
          Γ₂.mkQFullBrauerAlgebra R (ofArrow α)
        rw [toFullBrauerAlgHom_mkQ, toFullBrauerAlgHom_mkQ]
        have hcomp := AlgHom.congr_fun (e.symm.toFullPathAlgHom_comp_symm R) (ofArrow α)
        rw [AlgHom.comp_apply, AlgHom.id_apply, e.symm_symm] at hcomp
        rw [hcomp])))
    (Ideal.Quotient.algHom_ext R (algHom_ext_vertexIdempotent_ofArrow R
      (fun u ↦ by
        change e.symm.toFullBrauerAlgHom R (e.toFullBrauerAlgHom R
          (Γ₁.mkQFullBrauerAlgebra R (vertexIdempotent R u))) =
          Γ₁.mkQFullBrauerAlgebra R (vertexIdempotent R u)
        rw [toFullBrauerAlgHom_mkQ, toFullBrauerAlgHom_mkQ]
        have hcomp := AlgHom.congr_fun (e.toFullPathAlgHom_comp_symm R) (vertexIdempotent R u)
        rw [AlgHom.comp_apply, AlgHom.id_apply] at hcomp
        rw [hcomp])
      (fun α ↦ by
        change e.symm.toFullBrauerAlgHom R (e.toFullBrauerAlgHom R
          (Γ₁.mkQFullBrauerAlgebra R (ofArrow α))) =
          Γ₁.mkQFullBrauerAlgebra R (ofArrow α)
        rw [toFullBrauerAlgHom_mkQ, toFullBrauerAlgHom_mkQ]
        have hcomp := AlgHom.congr_fun (e.toFullPathAlgHom_comp_symm R) (ofArrow α)
        rw [AlgHom.comp_apply, AlgHom.id_apply] at hcomp
        rw [hcomp])))

end ConfigEquiv

end ConfigEquiv

section StarBrauerTree

/-- Cyclic star vertex permutation on `Fin (2 * e)` (`e ≥ 1`), cycling even half-edges
`0 ↦ 2 ↦ ⋯ ↦ 2 * (e - 1) ↦ 0` around the central vertex and fixing odd leaf half-edges
`2 * i + 1`. -/
def starVertexPerm (e : ℕ) [NeZero e] : Equiv.Perm (Fin (2 * e)) where
  toFun h :=
    ⟨if h.val % 2 = 0 then
        if h.val + 2 < 2 * e then h.val + 2 else 0
      else h.val, by
      have hpos : 0 < e := NeZero.pos e
      have hlt : h.val < 2 * e := h.isLt
      split_ifs
      · omega
      · omega
      · omega⟩
  invFun h :=
    ⟨if h.val % 2 = 0 then
        if h.val = 0 then 2 * (e - 1) else h.val - 2
      else h.val, by
      have hpos : 0 < e := NeZero.pos e
      have hlt : h.val < 2 * e := h.isLt
      split_ifs
      · omega
      · omega
      · omega⟩
  left_inv h := by
    have hpos : 0 < e := NeZero.pos e
    have hlt : h.val < 2 * e := h.isLt
    ext
    dsimp only
    by_cases hev : h.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      by_cases h2 : h.val + 2 < 2 * e
      · have hev' : (h.val + 2) % 2 = 0 := by omega
        have hne0 : ¬ (h.val + 2 = 0) := by omega
        simp only [h2, hev', hne0, ↓reduceIte]
        omega
      · simp only [h2, Nat.zero_mod, ↓reduceIte]
        omega
    · simp only [hev, ↓reduceIte]
  right_inv h := by
    have hpos : 0 < e := NeZero.pos e
    have hlt : h.val < 2 * e := h.isLt
    ext
    dsimp only
    by_cases hev : h.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      by_cases h0 : h.val = 0
      · have hev' : (2 * (e - 1)) % 2 = 0 := by omega
        have hge : ¬ (2 * (e - 1) + 2 < 2 * e) := by omega
        simp only [h0, hev', hge, ↓reduceIte]
      · have hev' : (h.val - 2) % 2 = 0 := by omega
        have hlt' : h.val - 2 + 2 < 2 * e := by omega
        simp only [h0, hev', hlt', ↓reduceIte]
        omega
    · simp only [hev, ↓reduceIte]

@[simp]
theorem starVertexPerm_apply_val {e : ℕ} [NeZero e] (h : Fin (2 * e)) :
    (starVertexPerm e h).val =
      if h.val % 2 = 0 then
        if h.val + 2 < 2 * e then h.val + 2 else 0
      else h.val := by
  unfold starVertexPerm
  rfl

private theorem starVertexPerm_pow_zero_even (e : ℕ) [NeZero e] :
    ∀ k : ℕ, k < e →
      ((starVertexPerm e ^ k) ⟨0, Nat.mul_pos Nat.zero_lt_two (NeZero.pos e)⟩).val = 2 * k
  | 0, _ => rfl
  | k + 1, hk => by
    have _hpos : 0 < e := NeZero.pos e
    rw [pow_succ', Equiv.Perm.mul_apply]
    have ih := starVertexPerm_pow_zero_even e k (by omega)
    rw [starVertexPerm_apply_val, ih]
    have hev : (2 * k) % 2 = 0 := by omega
    have hlt : 2 * k + 2 < 2 * e := by omega
    rw [ite_eq_left hev, ite_eq_left hlt]
    omega

private theorem starVertexPerm_even_mod (e : ℕ) [NeZero e] :
    ∀ (n : ℕ) (h : Fin (2 * e)), h.val % 2 = 0 → ((starVertexPerm e ^ n) h).val % 2 = 0
  | 0, _, hh => hh
  | n + 1, h, hh => by
    rw [pow_succ', Equiv.Perm.mul_apply, starVertexPerm_apply_val]
    have ih := starVertexPerm_even_mod e n h hh
    rw [ite_eq_left ih]
    split_ifs
    · omega
    · omega

private theorem starVertexPerm_odd_fix (e : ℕ) [NeZero e] :
    ∀ (n : ℕ) (x : Fin (2 * e)), x.val % 2 ≠ 0 → (starVertexPerm e ^ n) x = x
  | 0, _, _ => rfl
  | n + 1, x, hx => by
    rw [pow_succ', Equiv.Perm.mul_apply, starVertexPerm_odd_fix e n x hx]
    ext
    rw [starVertexPerm_apply_val, ite_eq_right hx]

private theorem starVertexPerm_sameCycle_iff (e : ℕ) [NeZero e] (h₁ h₂ : Fin (2 * e)) :
    (starVertexPerm e).SameCycle h₁ h₂ ↔
      (h₁.val % 2 = 0 ∧ h₂.val % 2 = 0) ∨ h₁ = h₂ := by
  have hpos : 0 < e := NeZero.pos e
  let z₀ : Fin (2 * e) := ⟨0, by omega⟩
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hev : h₁.val % 2 = 0
    · refine Or.inl ⟨hev, ?_⟩
      cases z with
      | ofNat n => exact starVertexPerm_even_mod e n h₁ hev
      | negSucc n =>
        let y := (starVertexPerm e ^ Int.negSucc n) h₁
        change y.val % 2 = 0
        by_contra hodd
        have hback : (starVertexPerm e ^ (n + 1)) y = h₁ := by
          dsimp only [y]
          rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
          have hz : (↑(n + 1) : ℤ) + Int.negSucc n = 0 := by omega
          rw [hz, zpow_zero, Equiv.Perm.coe_one, id_eq]
        have hy_eq : (starVertexPerm e ^ (n + 1)) y = y :=
          starVertexPerm_odd_fix e (n + 1) y hodd
        have hyh₁ : y = h₁ := hy_eq.symm.trans hback
        exact hodd (hyh₁ ▸ hev)
    · refine Or.inr ?_
      have hfix : starVertexPerm e h₁ = h₁ := by
        ext
        rw [starVertexPerm_apply_val, ite_eq_right hev]
      exact (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix z).symm
  · rintro (⟨hev₁, hev₂⟩ | rfl)
    · have hk₁ : (starVertexPerm e ^ ((h₁.val / 2 : ℕ) : ℤ)) z₀ = h₁ := by
        rw [zpow_natCast]
        ext
        rw [starVertexPerm_pow_zero_even e (h₁.val / 2) (by omega)]
        omega
      have hk₂ : (starVertexPerm e ^ ((h₂.val / 2 : ℕ) : ℤ)) z₀ = h₂ := by
        rw [zpow_natCast]
        ext
        rw [starVertexPerm_pow_zero_even e (h₂.val / 2) (by omega)]
        omega
      have hsc₁ : (starVertexPerm e).SameCycle z₀ h₁ := ⟨((h₁.val / 2 : ℕ) : ℤ), hk₁⟩
      have hsc₂ : (starVertexPerm e).SameCycle z₀ h₂ := ⟨((h₂.val / 2 : ℕ) : ℤ), hk₂⟩
      exact hsc₁.symm.trans hsc₂
    · exact Equiv.Perm.SameCycle.rfl

/-- Canonical `(e, m)`-star Brauer tree on `Fin (2 * e)` (`e ≥ 1`, `m ≥ 1`), with central vertex of
multiplicity `m` and `e` external leaf vertices of multiplicity `1`. -/
def starBrauerTree (e m : ℕ) [NeZero e] [NeZero m] : BrauerConfiguration (Fin (2 * e)) where
  σ := starVertexPerm e
  ψ := Equiv.Perm.SameCycle.setoid (pathPolygonPerm e)
  m := Quotient.lift (fun h : Fin (2 * e) ↦ if h.val % 2 = 0 then m else 1) fun h₁ h₂ hsc ↦ by
    have hsc' : (starVertexPerm e).SameCycle h₁ h₂ := hsc
    rcases (starVertexPerm_sameCycle_iff e h₁ h₂).mp hsc' with ⟨hev₁, hev₂⟩ | rfl
    · rw [ite_eq_left hev₁, ite_eq_left hev₂]
    · rfl
  nonempty_angle := ⟨⟨0, Nat.mul_pos Nat.zero_lt_two (NeZero.pos e)⟩⟩
  m_pos w := by
    obtain ⟨h, rfl⟩ := Quotient.exists_rep w
    change 0 < (if h.val % 2 = 0 then m else 1)
    split_ifs
    · exact NeZero.pos m
    · exact Nat.zero_lt_one
  exists_ne_ψ h := ⟨pathPolygonPerm e h, pathPolygonPerm_ne_self h, ⟨1, by simp⟩⟩

@[simp]
theorem starBrauerTree_σ (e m : ℕ) [NeZero e] [NeZero m] :
    (starBrauerTree e m).σ = starVertexPerm e := by
  unfold starBrauerTree
  rfl

@[simp]
theorem starBrauerTree_m_s (e m : ℕ) [NeZero e] [NeZero m] (h : Fin (2 * e)) :
    (starBrauerTree e m).m ((starBrauerTree e m).s h) = if h.val % 2 = 0 then m else 1 := by
  unfold starBrauerTree
  rfl

private theorem s_starBrauerTree_eq_iff (e m : ℕ) [NeZero e] [NeZero m] (h₁ h₂ : Fin (2 * e)) :
    (starBrauerTree e m).s h₁ = (starBrauerTree e m).s h₂ ↔
      (h₁.val % 2 = 0 ∧ h₂.val % 2 = 0) ∨ h₁ = h₂ := by
  rw [(starBrauerTree e m).s_eq_iff]
  exact starVertexPerm_sameCycle_iff e h₁ h₂

private theorem polygonOf_starBrauerTree_eq_iff (e m : ℕ) [NeZero e] [NeZero m]
    (h₁ h₂ : Fin (2 * e)) :
    (starBrauerTree e m).polygonOf h₁ = (starBrauerTree e m).polygonOf h₂ ↔
      h₁.val / 2 = h₂.val / 2 := by
  rw [(starBrauerTree e m).polygonOf_eq_iff]
  change (pathPolygonPerm e).SameCycle h₁ h₂ ↔ _
  have hsq : pathPolygonPerm e ^ (2 : ℤ) = 1 := by
    ext z : 1
    change pathPolygonPerm e (pathPolygonPerm e z) = z
    exact pathPolygonPerm_involutive e z
  have hsc : (pathPolygonPerm e).SameCycle h₁ h₂ ↔ h₂ = h₁ ∨ h₂ = pathPolygonPerm e h₁ := by
    constructor
    · rintro ⟨k, rfl⟩
      rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · left
        rw [show q + q = 2 * q by omega, zpow_mul, hsq, one_zpow]
        rfl
      · right
        rw [zpow_add, zpow_mul, hsq, one_zpow, zpow_one, one_mul]
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.rfl
      · exact ⟨1, by simp⟩
  rw [hsc]
  simp only [Fin.ext_iff, pathPolygonPerm_apply_val]
  split_ifs
  · omega
  · omega

private theorem isEdge_starBrauerTree (e m : ℕ) [NeZero e] [NeZero m]
    (U : (starBrauerTree e m).Polygon) : (starBrauerTree e m).IsEdge U := by
  obtain ⟨h, rfl⟩ := (starBrauerTree e m).exists_polygonOf_eq U
  rw [isEdge_iff, polygonSize_def]
  have hset : (starBrauerTree e m).polygonFinset ((starBrauerTree e m).polygonOf h) =
      {h, pathPolygonPerm e h} := by
    ext x
    rw [mem_polygonFinset_iff, Finset.mem_insert, Finset.mem_singleton,
      polygonOf_starBrauerTree_eq_iff]
    simp only [Fin.ext_iff, pathPolygonPerm_apply_val]
    split_ifs
    · omega
    · omega
  rw [hset, Finset.card_pair (pathPolygonPerm_ne_self h).symm]

private theorem partner_starBrauerTree (e m : ℕ) [NeZero e] [NeZero m] (h : Fin (2 * e)) :
    (starBrauerTree e m).partner h = pathPolygonPerm e h := by
  have hedge := isEdge_starBrauerTree e m ((starBrauerTree e m).polygonOf h)
  symm
  refine hedge.eq_partner_of_ne ?_ (pathPolygonPerm_ne_self h)
  rw [polygonOf_starBrauerTree_eq_iff, pathPolygonPerm_apply_val]
  split_ifs
  · omega
  · omega

/-- Polygon equivalence `(starBrauerTree e m).Polygon ≃ Fin e`. -/
def starBrauerTreePolygonEquiv (e m : ℕ) [NeZero e] [NeZero m] :
    (starBrauerTree e m).Polygon ≃ Fin e where
  toFun := Quotient.lift (fun h : Fin (2 * e) ↦ (⟨h.val / 2, by omega⟩ : Fin e)) fun h₁ h₂ hψ ↦ by
    ext
    exact (polygonOf_starBrauerTree_eq_iff e m h₁ h₂).mp
      (((starBrauerTree e m).polygonOf_eq_iff).mpr hψ)
  invFun i := (starBrauerTree e m).polygonOf ⟨2 * i.val, by omega⟩
  left_inv U := by
    obtain ⟨h, rfl⟩ := (starBrauerTree e m).exists_polygonOf_eq U
    change (starBrauerTree e m).polygonOf ⟨2 * (h.val / 2), _⟩ = (starBrauerTree e m).polygonOf h
    rw [polygonOf_starBrauerTree_eq_iff]
    dsimp only
    omega
  right_inv i := by
    ext
    change (2 * i.val) / 2 = i.val
    omega

/-- `starBrauerTree e m` has `e` polygons. -/
@[simp]
theorem card_polygon_starBrauerTree (e m : ℕ) [NeZero e] [NeZero m] :
    Nat.card (starBrauerTree e m).Polygon = e := by
  rw [Nat.card_congr (starBrauerTreePolygonEquiv e m), Nat.card_fin]

private def starFinSimpleGraph (e : ℕ) : SimpleGraph (Fin (e + 1)) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h2 h1⟩

private theorem starFinSimpleGraph_adj {e : ℕ} (u v : Fin (e + 1)) :
    (starFinSimpleGraph e).Adj u v ↔
      (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0) := Iff.rfl

private theorem isTree_starFinSimpleGraph (e : ℕ) : (starFinSimpleGraph e).IsTree := by
  refine ⟨⟨fun u v ↦ ?_⟩, fun w c hc ↦ ?_⟩
  · have h0 : ∀ x : Fin (e + 1), (starFinSimpleGraph e).Reachable 0 x := fun x ↦ by
      by_cases hx : x = 0
      · subst hx
        exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable
          ((starFinSimpleGraph_adj 0 x).mpr (Or.inl ⟨rfl, Fin.val_ne_of_ne hx⟩))
    exact (h0 u).symm.trans (h0 v)
  · have hlen : 3 ≤ c.length := hc.three_le_length
    have hnd : c.support.tail.Nodup := hc.support_nodup
    cases c with
    | nil => cases hlen
    | @cons _ v₁ _ h₁ c₁ =>
      cases c₁ with
      | nil => simp at hlen
      | @cons _ v₂ _ h₂ c₂ =>
        cases c₂ with
        | nil => simp at hlen
        | @cons _ v₃ _ h₃ c₃ =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
          rw [starFinSimpleGraph_adj] at h₁ h₂ h₃
          rcases h₁ with ⟨hw0, hv₁⟩ | ⟨hv₁, _⟩
          · have hv₂0 : v₂ = 0 := by
              rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h hv₁
              · exact Fin.ext h
            have hw0' : w = 0 := Fin.ext hw0
            subst hv₂0 hw0'
            rw [List.nodup_cons, List.nodup_cons] at hnd
            exact hnd.2.1 (SimpleGraph.Walk.end_mem_support _)
          · have hv₁0 : v₁ = 0 := Fin.ext hv₁
            subst hv₁0
            have hv₃0 : v₃ = 0 := by
              rcases h₂ with ⟨_, hv₂⟩ | ⟨_, h00⟩
              · rcases h₃ with ⟨h, _⟩ | ⟨h, _⟩
                · exact absurd h hv₂
                · exact Fin.ext h
              · exact absurd (rfl : (0 : Fin (e + 1)).val = 0) h00
            subst hv₃0
            rw [List.nodup_cons] at hnd
            exact hnd.1 (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))

private def starVertexMap (e : ℕ) (h : Fin (2 * e)) : Fin (e + 1) :=
  ⟨if h.val % 2 = 0 then 0 else h.val / 2 + 1, by
    have hlt := h.isLt
    split_ifs
    · omega
    · omega⟩

private theorem starVertexMap_val (e : ℕ) (h : Fin (2 * e)) :
    (starVertexMap e h).val = if h.val % 2 = 0 then 0 else h.val / 2 + 1 := rfl

private def starBrauerTreeVertexEquiv (e m : ℕ) [NeZero e] [NeZero m] :
    (starBrauerTree e m).Vertex ≃ Fin (e + 1) where
  toFun := Quotient.lift (starVertexMap e) fun h₁ h₂ hsc ↦ by
    have hsc' : (starVertexPerm e).SameCycle h₁ h₂ := hsc
    ext
    rw [starVertexMap_val, starVertexMap_val]
    rcases (starVertexPerm_sameCycle_iff e h₁ h₂).mp hsc' with ⟨hev₁, hev₂⟩ | rfl
    · rw [ite_eq_left hev₁, ite_eq_left hev₂]
    · rfl
  invFun v := (starBrauerTree e m).s
    ⟨if v.val = 0 then 0 else 2 * (v.val - 1) + 1, by
      have hpos : 0 < e := NeZero.pos e
      have hlt := v.isLt
      split_ifs
      · omega
      · omega⟩
  left_inv w := by
    obtain ⟨h, rfl⟩ := (starBrauerTree e m).s_surjective w
    have _hpos : 0 < e := NeZero.pos e
    change (starBrauerTree e m).s ⟨if (starVertexMap e h).val = 0 then 0
      else 2 * ((starVertexMap e h).val - 1) + 1, _⟩ = (starBrauerTree e m).s h
    rw [s_starBrauerTree_eq_iff]
    by_cases hev : h.val % 2 = 0
    · have hm0 : (starVertexMap e h).val = 0 := by
        rw [starVertexMap_val, ite_eq_left hev]
      refine Or.inl ⟨?_, hev⟩
      change (if (starVertexMap e h).val = 0 then 0 else 2 * ((starVertexMap e h).val - 1) + 1) %
        2 = 0
      rw [ite_eq_left hm0]
    · have hm0 : (starVertexMap e h).val ≠ 0 := by
        rw [starVertexMap_val, ite_eq_right hev]
        omega
      refine Or.inr ?_
      ext
      change (if (starVertexMap e h).val = 0 then 0 else 2 * ((starVertexMap e h).val - 1) + 1) =
        h.val
      rw [ite_eq_right hm0, starVertexMap_val, ite_eq_right hev]
      omega
  right_inv v := by
    have _hpos : 0 < e := NeZero.pos e
    ext
    change (if (if v.val = 0 then 0 else 2 * (v.val - 1) + 1) % 2 = 0 then 0
      else (if v.val = 0 then 0 else 2 * (v.val - 1) + 1) / 2 + 1) = v.val
    by_cases hv : v.val = 0
    · rw [ite_eq_left hv, ite_eq_left rfl]
      exact hv.symm
    · have hodd : ¬ ((2 * (v.val - 1) + 1) % 2 = 0) := by omega
      rw [ite_eq_right hv, ite_eq_right hodd]
      omega

private theorem starBrauerTreeVertexEquiv_s_val (e m : ℕ) [NeZero e] [NeZero m]
    (h : Fin (2 * e)) :
    (starBrauerTreeVertexEquiv e m ((starBrauerTree e m).s h)).val =
      if h.val % 2 = 0 then 0 else h.val / 2 + 1 := rfl

private noncomputable def starBrauerTreeUnderlyingIso (e m : ℕ) [NeZero e] [NeZero m] :
    (starBrauerTree e m).underlyingSimpleGraph ≃g starFinSimpleGraph e where
  toEquiv := starBrauerTreeVertexEquiv e m
  map_rel_iff' := @fun w₁ w₂ ↦ by
    obtain ⟨h₁, rfl⟩ := (starBrauerTree e m).s_surjective w₁
    obtain ⟨h₂, rfl⟩ := (starBrauerTree e m).s_surjective w₂
    rw [(starBrauerTree e m).underlyingSimpleGraph_adj, starFinSimpleGraph_adj,
      starBrauerTreeVertexEquiv_s_val, starBrauerTreeVertexEquiv_s_val]
    constructor
    · intro hadj
      rcases hadj with ⟨h10, h2n⟩ | ⟨h20, h1n⟩
      · have hev₁ : h₁.val % 2 = 0 := by
          by_contra hn
          rw [ite_eq_right hn] at h10
          omega
        have hodd₂ : ¬ (h₂.val % 2 = 0) := fun hv ↦ h2n (ite_eq_left hv)
        refine ⟨fun hs ↦ ?_, ⟨2 * (h₂.val / 2), by omega⟩, ?_, ?_⟩
        · rcases (s_starBrauerTree_eq_iff e m h₁ h₂).mp hs with ⟨_, hv⟩ | rfl
          · exact hodd₂ hv
          · exact hodd₂ hev₁
        · rw [s_starBrauerTree_eq_iff]
          refine Or.inl ⟨?_, hev₁⟩
          change (2 * (h₂.val / 2)) % 2 = 0
          omega
        · rw [partner_starBrauerTree, s_starBrauerTree_eq_iff]
          refine Or.inr ?_
          ext
          rw [pathPolygonPerm_apply_val]
          change (if (2 * (h₂.val / 2)) % 2 = 0 then 2 * (h₂.val / 2) + 1
            else 2 * (h₂.val / 2) - 1) = h₂.val
          have hev' : (2 * (h₂.val / 2)) % 2 = 0 := by omega
          rw [ite_eq_left hev']
          omega
      · have hev₂ : h₂.val % 2 = 0 := by
          by_contra hn
          rw [ite_eq_right hn] at h20
          omega
        have hodd₁ : ¬ (h₁.val % 2 = 0) := fun hv ↦ h1n (ite_eq_left hv)
        refine ⟨fun hs ↦ ?_, h₁, rfl, ?_⟩
        · rcases (s_starBrauerTree_eq_iff e m h₁ h₂).mp hs with ⟨hv, _⟩ | rfl
          · exact hodd₁ hv
          · exact hodd₁ hev₂
        · rw [partner_starBrauerTree, s_starBrauerTree_eq_iff]
          refine Or.inl ⟨?_, hev₂⟩
          rw [pathPolygonPerm_apply_val, ite_eq_right hodd₁]
          omega
    · rintro ⟨_, h, hs₁, hs₂⟩
      rw [partner_starBrauerTree] at hs₂
      by_cases hev : h.val % 2 = 0
      · have hev₁ : h₁.val % 2 = 0 := by
          rcases (s_starBrauerTree_eq_iff e m h h₁).mp hs₁ with ⟨_, hv⟩ | rfl
          · exact hv
          · exact hev
        have hodd₂ : ¬ (h₂.val % 2 = 0) := by
          rcases (s_starBrauerTree_eq_iff e m (pathPolygonPerm e h) h₂).mp hs₂ with ⟨hp, _⟩ | rfl
          · rw [pathPolygonPerm_apply_val, ite_eq_left hev] at hp
            omega
          · rw [pathPolygonPerm_apply_val, ite_eq_left hev]
            omega
        have hne₂ : (if h₂.val % 2 = 0 then 0 else h₂.val / 2 + 1) ≠ 0 := by
          rw [ite_eq_right hodd₂]
          omega
        exact Or.inl ⟨ite_eq_left hev₁, hne₂⟩
      · have hodd₁ : ¬ (h₁.val % 2 = 0) := by
          rcases (s_starBrauerTree_eq_iff e m h h₁).mp hs₁ with ⟨hv, _⟩ | rfl
          · exact absurd hv hev
          · exact hev
        have hev₂ : h₂.val % 2 = 0 := by
          rcases (s_starBrauerTree_eq_iff e m (pathPolygonPerm e h) h₂).mp hs₂ with ⟨_, hv⟩ | rfl
          · exact hv
          · rw [pathPolygonPerm_apply_val, ite_eq_right hev]
            omega
        have hne₁ : (if h₁.val % 2 = 0 then 0 else h₁.val / 2 + 1) ≠ 0 := by
          rw [ite_eq_right hodd₁]
          omega
        exact Or.inr ⟨ite_eq_left hev₂, hne₁⟩

/-- `starBrauerTree e m` is a Brauer tree for all `e ≥ 1` and `m ≥ 1`. -/
instance instIsBrauerTreeStarBrauerTree (e m : ℕ) [NeZero e] [NeZero m] :
    (starBrauerTree e m).IsBrauerTree := by
  refine ((starBrauerTree e m).isBrauerTree_iff).mpr ⟨isEdge_starBrauerTree e m, ?_, ?_, ?_, ?_⟩
  · intro h hs
    rw [partner_starBrauerTree, s_starBrauerTree_eq_iff] at hs
    rcases hs with ⟨hp, hh⟩ | hp
    · rw [pathPolygonPerm_apply_val, ite_eq_left hh] at hp
      omega
    · exact pathPolygonPerm_ne_self h hp
  · intro h₁ h₂ hs₁ hs₂
    rw [partner_starBrauerTree, partner_starBrauerTree, s_starBrauerTree_eq_iff] at hs₂
    rw [s_starBrauerTree_eq_iff] at hs₁
    rcases hs₁ with ⟨hev₁, _⟩ | rfl
    · rcases hs₂ with ⟨hp₁, _⟩ | hp
      · rw [pathPolygonPerm_apply_val, ite_eq_left hev₁] at hp₁
        omega
      · exact (pathPolygonPerm e).injective hp
    · rfl
  · exact (starBrauerTreeUnderlyingIso e m).symm.isTree_iff.mp (isTree_starFinSimpleGraph e)
  · intro w₁ w₂ hw₁ hw₂
    obtain ⟨h₁, rfl⟩ := (starBrauerTree e m).s_surjective w₁
    obtain ⟨h₂, rfl⟩ := (starBrauerTree e m).s_surjective w₂
    rw [starBrauerTree_m_s] at hw₁ hw₂
    have hev₁ : h₁.val % 2 = 0 := by
      by_contra hn
      rw [ite_eq_right hn] at hw₁
      omega
    have hev₂ : h₂.val % 2 = 0 := by
      by_contra hn
      rw [ite_eq_right hn] at hw₂
      omega
    exact (s_starBrauerTree_eq_iff e m h₁ h₂).mpr (Or.inl ⟨hev₁, hev₂⟩)

/-- `starBrauerTree e m` has exceptional multiplicity `m`. -/
@[simp]
theorem exceptionalMult_starBrauerTree (e m : ℕ) [NeZero e] [NeZero m] :
    (starBrauerTree e m).exceptionalMult = m := by
  have hpos : 0 < e := NeZero.pos e
  have hm_pos : 0 < m := NeZero.pos m
  by_cases hm1 : m = 1
  · subst hm1
    have hmf : (starBrauerTree e 1).IsMultiplicityFree :=
      { m_eq_one := fun w ↦ by
          obtain ⟨h, rfl⟩ := (starBrauerTree e 1).s_surjective w
          rw [starBrauerTree_m_s]
          split_ifs
          · rfl
          · rfl }
    exact ((starBrauerTree e 1).exceptionalMult_eq_one_iff).mpr hmf
  · have hgt : 1 < (starBrauerTree e m).m ((starBrauerTree e m).s ⟨0, by omega⟩) := by
      rw [starBrauerTree_m_s]
      change 1 < m
      omega
    rw [IsBrauerTree.exceptionalMult_eq_m_of_gt_one hgt, starBrauerTree_m_s]
    rfl

/-- Parameter congruence equivalence between `starBrauerTree e₁ m₁` and `starBrauerTree e₂ m₂`
when `e₁ = e₂` and `m₁ = m₂`. -/
def configEquivStarCongr {e₁ e₂ m₁ m₂ : ℕ} [NeZero e₁] [NeZero e₂] [NeZero m₁] [NeZero m₂]
    (he : e₁ = e₂) (hm : m₁ = m₂) :
    ConfigEquiv (starBrauerTree e₁ m₁) (starBrauerTree e₂ m₂) := by
  subst he hm
  exact
    { toEquiv := Equiv.refl _
      map_σ := fun _ ↦ rfl
      map_ψ := fun _ _ ↦ Iff.rfl
      map_m := fun _ ↦ rfl }

/-- **Star Recognition Theorem**: any Brauer tree `Γ` possessing a vertex `w₀` outside which all
vertices have multiplicity `1` and all half-edges have their partner at `w₀` admits a configuration
equivalence with `starBrauerTree (Nat.card Γ.Polygon) Γ.exceptionalMult`. -/
theorem nonempty_configEquiv_starBrauerTree {H : Type u} [Fintype H]
    (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (w₀ : Γ.Vertex)
    (hm_other : ∀ w : Γ.Vertex, w ≠ w₀ → Γ.m w = 1)
    (hstar : ∀ h : H, Γ.s h ≠ w₀ → Γ.s (Γ.partner h) = w₀) :
    have : NeZero (Nat.card Γ.Polygon) :=
      ⟨Nat.ne_of_gt (@Nat.card_pos _ Γ.polygon_nonempty _)⟩
    have : NeZero Γ.exceptionalMult := ⟨Nat.ne_of_gt Γ.exceptionalMult_pos⟩
    Nonempty (ConfigEquiv Γ (starBrauerTree (Nat.card Γ.Polygon) Γ.exceptionalMult)) := by
  classical
  let e := Nat.card Γ.Polygon
  let m := Γ.exceptionalMult
  have he_pos : 0 < e := @Nat.card_pos _ Γ.polygon_nonempty _
  have : NeZero e := ⟨Nat.ne_of_gt he_pos⟩
  have : NeZero m := ⟨Nat.ne_of_gt Γ.exceptionalMult_pos⟩
  obtain ⟨hedge, hloop, hunique, _, _⟩ := (Γ.isBrauerTree_iff).mp inferInstance
  have hm_w₀ : Γ.m w₀ = m := by
    by_cases hgt : 1 < Γ.m w₀
    · exact (IsBrauerTree.exceptionalMult_eq_m_of_gt_one hgt).symm
    · have hm1 : Γ.m w₀ = 1 := by
        have := Γ.m_pos w₀
        omega
      have hmf : Γ.IsMultiplicityFree :=
        { m_eq_one := fun w ↦ if hw : w = w₀ then hw ▸ hm1 else hm_other w hw }
      exact hm1.trans ((Γ.exceptionalMult_eq_one_iff).mpr hmf).symm
  have hcardH : Fintype.card H = 2 * e := by
    rw [Γ.card_eq_two_mul_card_polygon_of_forall_isEdge hedge, ← Nat.card_eq_fintype_card]
  have hpart_bij : Finset.card (Γ.vertexFinset w₀) =
      Finset.card (Finset.univ.filter fun h : H ↦ Γ.s h ≠ w₀) := by
    refine Finset.card_bij (fun h _ ↦ Γ.partner h) (fun h hh ↦ ?_) (fun _ _ _ _ hp ↦
      Γ.partner_injective hp) (fun h hh ↦ ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Γ.mem_vertexFinset_iff] at hh
      rw [← hh]
      exact hloop h
    · rw [Finset.mem_filter] at hh
      exact ⟨Γ.partner h, (Γ.mem_vertexFinset_iff).mpr (hstar h hh.2), Γ.partner_partner h⟩
  have hval_w₀ : Γ.valency w₀ = e := by
    rw [Γ.valency_eq_card_vertexFinset]
    let s₁ := Γ.vertexFinset w₀
    let s₂ := Finset.univ.filter fun h : H ↦ Γ.s h ≠ w₀
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun h h1 h2 ↦
      (Finset.mem_filter.mp h2).2 ((Γ.mem_vertexFinset_iff).mp h1)
    have hunion : s₁ ∪ s₂ = Finset.univ := by
      ext h
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, s₁, s₂, mem_vertexFinset_iff,
        Finset.mem_filter, true_and]
      exact em (Γ.s h = w₀)
    have hcompl : s₁.card + s₂.card = Fintype.card H := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    dsimp only [s₁, s₂] at hcompl
    rw [← hpart_bij, hcardH] at hcompl
    omega
  have hfix_other : ∀ h : H, Γ.s h ≠ w₀ → Γ.σ h = h := fun h hne ↦ by
    have hne' : Γ.s (Γ.σ h) ≠ w₀ := by
      rwa [Γ.s_σ]
    exact hunique (Γ.s_σ h) ((hstar (Γ.σ h) hne').trans (hstar h hne).symm)
  obtain ⟨h₀, hh₀⟩ := Γ.s_surjective w₀
  let φ : Fin (2 * e) → H := fun i ↦
    if i.val % 2 = 0 then (Γ.σ ^ (i.val / 2)) h₀
    else Γ.partner ((Γ.σ ^ (i.val / 2)) h₀)
  have hs_even : ∀ a : ℕ, Γ.s ((Γ.σ ^ a) h₀) = w₀ := fun a ↦ by
    rw [Γ.s_σ_pow, hh₀]
  have hs_odd : ∀ a : ℕ, Γ.s (Γ.partner ((Γ.σ ^ a) h₀)) ≠ w₀ := fun a ↦ by
    have hl := hloop ((Γ.σ ^ a) h₀)
    rwa [hs_even a] at hl
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    dsimp only [φ] at hij
    by_cases hi : i.val % 2 = 0
    · rw [ite_eq_left hi] at hij
      by_cases hj : j.val % 2 = 0
      · rw [ite_eq_left hj] at hij
        have hmod := (Γ.σ_pow_eq_pow_iff_modeq_valency h₀ (i.val / 2) (j.val / 2)).mp hij
        rw [hh₀, hval_w₀] at hmod
        have heq : i.val / 2 = j.val / 2 := hmod.eq_of_lt_of_lt (by omega) (by omega)
        ext
        omega
      · rw [ite_eq_right hj] at hij
        exact absurd (hij ▸ hs_even (i.val / 2)) (hs_odd (j.val / 2))
    · rw [ite_eq_right hi] at hij
      by_cases hj : j.val % 2 = 0
      · rw [ite_eq_left hj] at hij
        exact absurd (hij.symm ▸ hs_even (j.val / 2)) (hs_odd (i.val / 2))
      · rw [ite_eq_right hj] at hij
        have hij' := Γ.partner_injective hij
        have hmod := (Γ.σ_pow_eq_pow_iff_modeq_valency h₀ (i.val / 2) (j.val / 2)).mp hij'
        rw [hh₀, hval_w₀] at hmod
        have heq : i.val / 2 = j.val / 2 := hmod.eq_of_lt_of_lt (by omega) (by omega)
        ext
        omega
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [Fintype.card_fin, hcardH]⟩
  let eqv := Equiv.ofBijective φ hφ_bij
  refine ⟨ConfigEquiv.symm
    { toEquiv := eqv
      map_σ := fun i ↦ ?_
      map_ψ := fun i j ↦ ?_
      map_m := fun i ↦ ?_ }⟩
  · change φ (starVertexPerm e i) = Γ.σ (φ i)
    by_cases hi : i.val % 2 = 0
    · have h1 : (starVertexPerm e i).val % 2 = 0 := by
        rw [starVertexPerm_apply_val, ite_eq_left hi]
        split_ifs
        · omega
        · omega
      dsimp only [φ]
      rw [ite_eq_left h1, ite_eq_left hi, starVertexPerm_apply_val, ite_eq_left hi]
      by_cases h2 : i.val + 2 < 2 * e
      · rw [ite_eq_left h2, show (i.val + 2) / 2 = i.val / 2 + 1 by omega, pow_succ',
          Equiv.Perm.mul_apply]
      · rw [ite_eq_right h2]
        have hi_last : i.val / 2 + 1 = e := by omega
        have hcyc : Γ.σ ((Γ.σ ^ (i.val / 2)) h₀) = h₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', hi_last, ← hval_w₀, ← hh₀]
          exact Γ.σ_pow_valency_apply h₀
        exact hcyc.symm
    · have hfix_star : starVertexPerm e i = i := by
        ext
        rw [starVertexPerm_apply_val, ite_eq_right hi]
      rw [hfix_star]
      dsimp only [φ]
      rw [ite_eq_right hi]
      exact (hfix_other _ (hs_odd (i.val / 2))).symm
  · rw [← (starBrauerTree e m).polygonOf_eq_iff, ← Γ.polygonOf_eq_iff,
      polygonOf_starBrauerTree_eq_iff]
    change i.val / 2 = j.val / 2 ↔ Γ.polygonOf (φ i) = Γ.polygonOf (φ j)
    have hpol_φ : ∀ k : Fin (2 * e), Γ.polygonOf (φ k) = Γ.polygonOf ((Γ.σ ^ (k.val / 2)) h₀) := by
      intro k
      dsimp only [φ]
      split_ifs
      · rfl
      · exact Γ.polygonOf_partner _
    rw [hpol_φ i, hpol_φ j]
    refine ⟨fun hEq ↦ by rw [hEq], fun hp ↦ ?_⟩
    by_cases hEq : (Γ.σ ^ (i.val / 2)) h₀ = (Γ.σ ^ (j.val / 2)) h₀
    · have hmod := (Γ.σ_pow_eq_pow_iff_modeq_valency h₀ (i.val / 2) (j.val / 2)).mp hEq
      rw [hh₀, hval_w₀] at hmod
      exact hmod.eq_of_lt_of_lt (by omega) (by omega)
    · have hpart := (hedge _).eq_partner_of_ne hp hEq
      exact absurd (hpart ▸ hs_even (i.val / 2)) (hs_odd (j.val / 2))
  · rw [starBrauerTree_m_s]
    change (if i.val % 2 = 0 then m else 1) = Γ.m (Γ.s (φ i))
    dsimp only [φ]
    by_cases hi : i.val % 2 = 0
    · rw [ite_eq_left hi, ite_eq_left hi, hs_even, hm_w₀]
    · rw [ite_eq_right hi, ite_eq_right hi, hm_other _ (hs_odd (i.val / 2))]

/-- Every single-edge Brauer tree (`Nat.card Γ.Polygon = 1`) is configuration-equivalent to
`starBrauerTree 1 Γ.exceptionalMult`. -/
theorem nonempty_configEquiv_starBrauerTree_of_card_polygon_eq_one {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h1 : Nat.card Γ.Polygon = 1) :
    have : NeZero Γ.exceptionalMult := ⟨Nat.ne_of_gt Γ.exceptionalMult_pos⟩
    Nonempty (ConfigEquiv Γ (starBrauerTree 1 Γ.exceptionalMult)) := by
  classical
  cases nonempty_fintype H
  have : NeZero (Nat.card Γ.Polygon) := ⟨by omega⟩
  have : NeZero Γ.exceptionalMult := ⟨Nat.ne_of_gt Γ.exceptionalMult_pos⟩
  obtain ⟨_, hloop, _, _, hatMost⟩ := (Γ.isBrauerTree_iff).mp inferInstance
  have hroot : ∃ w₀ : Γ.Vertex, ∀ w : Γ.Vertex, w ≠ w₀ → Γ.m w = 1 := by
    by_cases hex : ∃ w₀ : Γ.Vertex, 1 < Γ.m w₀
    · obtain ⟨w₀, hw₀⟩ := hex
      refine ⟨w₀, fun w hne ↦ ?_⟩
      by_contra hne1
      have hgt : 1 < Γ.m w := by
        have := Γ.m_pos w
        omega
      exact hne (hatMost hgt hw₀)
    · obtain ⟨h₀⟩ := Γ.nonempty
      refine ⟨Γ.s h₀, fun w _ ↦ ?_⟩
      have hle : ¬ (1 < Γ.m w) := fun hw ↦ hex ⟨w, hw⟩
      have := Γ.m_pos w
      omega
  obtain ⟨w₀, hm_other⟩ := hroot
  have hcardV : Fintype.card Γ.Vertex = 2 := by
    have hV := IsBrauerTree.card_vertex_eq_card_polygon_add_one (Γ := Γ)
    rw [Nat.card_eq_fintype_card, h1] at hV
    exact hV
  have hstar : ∀ h : H, Γ.s h ≠ w₀ → Γ.s (Γ.partner h) = w₀ := by
    intro h hne
    by_contra hne₂
    have hnl : Γ.s (Γ.partner h) ≠ Γ.s h := hloop h
    let S : Finset Γ.Vertex := {w₀, Γ.s h, Γ.s (Γ.partner h)}
    have hne₂' : w₀ ≠ Γ.s (Γ.partner h) := Ne.symm hne₂
    have hmem₁ : w₀ ∉ ({Γ.s h, Γ.s (Γ.partner h)} : Finset Γ.Vertex) := by
      simp [hne.symm, hne₂']
    have hmem₂ : Γ.s h ∉ ({Γ.s (Γ.partner h)} : Finset Γ.Vertex) := by
      simp [hnl.symm]
    have hcardS : S.card = 3 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem hmem₁, Finset.card_insert_of_notMem hmem₂,
        Finset.card_singleton]
    have hle : S.card ≤ Fintype.card Γ.Vertex := Finset.card_le_univ S
    omega
  obtain ⟨eqv⟩ := nonempty_configEquiv_starBrauerTree Γ w₀ hm_other hstar
  exact ⟨eqv.trans (configEquivStarCongr h1 rfl)⟩

end StarBrauerTree

end PaperLib.BrauerTreeDerived
