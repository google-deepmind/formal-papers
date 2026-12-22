module

public import PaperLib.GroupTheory.GroupCohomology.InnerConjugation
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Basic

import PaperLib.GroupTheory.GroupHomology.InnerConjugation
import TauCeti.Algebra.BigOperators.RightInverse
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Coinduced
import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced
import TauCeti.RepresentationTheory.Homological.GroupHomology.LowDegree
import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Delta
import TauCeti.RepresentationTheory.Induction.DimensionShift

/-!
# Mackey Double-Coset Formulas and the Cartan–Eilenberg Stable Elements Theorem

Mackey double-coset decomposition formulas for ordinary group cohomology (`groupCohomology`) and
group homology (`groupHomology`), $G$-stable subgroup cohomology elements, and the
Cartan–Eilenberg stable elements theorem over any commutative ring `k` and group `G`.

## Main declarations

* `Rep.mackeyConjIso`, `groupCohomology.mackeyConjRes`, `groupCohomology.mackeySummandMap`,
  `groupHomology.mackeyConjCores`, `groupHomology.mackeySummandMap`,
  `groupHomology.innerConjToResHom`.
* `groupCohomology.mackeySummandMap_eq_of_mk_eq`, `groupHomology.mackeySummandMap_eq_of_mk_eq`,
  `groupCohomology.corestriction_comp_res_eq_sum_mackeySummandMap`,
  `groupCohomology.corestriction_comp_res_eq_sum_mackeySummandMap_out`,
  `groupHomology.res_comp_transfer_eq_sum_mackeySummandMap`,
  `groupHomology.res_comp_transfer_eq_sum_mackeySummandMap_out`.
* `groupCohomology.IsStableElement`, `groupCohomology.stableSubmodule`,
  `groupCohomology.isStableElement_res`, `groupCohomology.resToStable`,
  `groupCohomology.res_corestriction_of_isStableElement`,
  `groupCohomology.cartanEilenbergPPrimaryEquiv`, `groupCohomology.sylowPPrimaryEquivStable`,
  `groupCohomology.equivStableOfIsUnitIndex`,
  `groupCohomology.stableSubmodule_eq_conjInvariants_of_normal`,
  `groupCohomology.sylowNormalPPrimaryEquivConjInvariants`,
  `groupCohomology.DihedralThree.stableSubmodule_normal_zmodThree_eq_bot`,
  `groupCohomology.DihedralThree.exists_ne_zero_not_isStableElement_zmodThree`,
  `groupCohomology.DihedralThree.stableSubmodule_reflSubgroup_zmodTwo_eq_top`,
  `groupCohomology.DihedralThree.exists_ne_zero_isStableElement_reflSubgroup_zmodTwo`.

## References

* Michael C. Burkhart, *Fixed point conditions for non-coprime actions*, arXiv:2308.12286 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Rep Representation
open scoped Pointwise

universe u

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

/-- Equivariant conjugation isomorphism over `K_s = (TauCeti.mackeySubgroup s H K).subgroupOf K`
carrying `Res_{γ_s}(Res_H A)` (`γ_s(y) = s⁻¹ y s`) to `Res_{K_s}(Res_K A)` via `a ↦ A.ρ s a`. -/
noncomputable def mackeyConjIso (H K : Subgroup G) (s : G) (A : Rep.{u} k G) :
    Rep.res (TauCeti.mackeyToH s H K) (Rep.res H.subtype A) ≅
      Rep.res ((TauCeti.mackeySubgroup s H K).subgroupOf K).subtype (Rep.res K.subtype A) :=
  Rep.mkIso <| Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (A.ρ s) (A.ρ s⁻¹)
      (by ext a; simp [← Rep.ρ_mul]) (by ext a; simp [← Rep.ρ_mul]))
    fun y ↦ by
      ext a; simp only [LinearEquiv.toLinearMap_ofLinearMap, MonoidHom.comp_apply,
        Subgroup.coe_subtype, TauCeti.coe_mackeyToH_apply, ← Rep.ρ_mul]; congr 2; group

/-- Defining expression for `Rep.mackeyConjIso`. -/
theorem mackeyConjIso_def (H K : Subgroup G) (s : G) (A : Rep.{u} k G) :
    mackeyConjIso H K s A = Rep.mkIso (Representation.Equiv.mk
      (LinearEquiv.ofLinearMap (A.ρ s) (A.ρ s⁻¹)
        (by ext a; simp [← Rep.ρ_mul]) (by ext a; simp [← Rep.ρ_mul]))
      fun y ↦ by
        ext a; simp only [LinearEquiv.toLinearMap_ofLinearMap, MonoidHom.comp_apply,
          Subgroup.coe_subtype, TauCeti.coe_mackeyToH_apply, ← Rep.ρ_mul]; congr 2; group) := (rfl)

/-- Underlying `k`-linear map of `(Rep.mackeyConjIso H K s A).hom` is `A.ρ s`. -/
@[simp] theorem mackeyConjIso_hom_hom_toLinearMap (H K : Subgroup G) (s : G) (A : Rep.{u} k G) :
    (dsimp% only (mackeyConjIso H K s A).hom.hom.toLinearMap) = A.ρ s := (rfl)

/-- Underlying `k`-linear map of `(Rep.mackeyConjIso H K s A).inv` is `A.ρ s⁻¹`. -/
@[simp] theorem mackeyConjIso_inv_hom_toLinearMap (H K : Subgroup G) (s : G) (A : Rep.{u} k G) :
    (dsimp% only (mackeyConjIso H K s A).inv.hom.toLinearMap) = A.ρ s⁻¹ := (rfl)

/-- Forward action of `Rep.mackeyConjIso` on underlying vectors (`a ↦ A.ρ s a`). -/
@[simp, grind =] theorem mackeyConjIso_hom_hom_apply (H K : Subgroup G) (s : G) (A : Rep.{u} k G)
    (a : A) : (dsimp% only ((mackeyConjIso H K s A).hom.hom a)) = A.ρ s a := (rfl)

/-- Inverse action of `Rep.mackeyConjIso` on underlying vectors (`a ↦ A.ρ s⁻¹ a`). -/
@[simp, grind =] theorem mackeyConjIso_inv_hom_apply (H K : Subgroup G) (s : G) (A : Rep.{u} k G)
    (a : A) : (dsimp% only ((mackeyConjIso H K s A).inv.hom a)) = A.ρ s⁻¹ a := (rfl)

end Rep

/-! ### Cohomological Mackey Summands and Double-Coset Decomposition -/

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- Conjugated restriction `c_s^* : Hⁿ(H, Res_H A) ⟶ Hⁿ(K_s, Res_{K_s}(Res_K A))` along
`TauCeti.mackeyToH s H K : y ↦ s⁻¹ y s` with coefficient map `(Rep.mackeyConjIso H K s A).hom`. -/
noncomputable def mackeyConjRes (H K : Subgroup G) (s : G) (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology (Rep.res H.subtype A) n ⟶ groupCohomology
      (Rep.res ((TauCeti.mackeySubgroup s H K).subgroupOf K).subtype (Rep.res K.subtype A)) n :=
  groupCohomology.map (TauCeti.mackeyToH s H K) (Rep.mackeyConjIso H K s A).hom n

/-- Defining expression for `groupCohomology.mackeyConjRes`. -/
theorem mackeyConjRes_def (H K : Subgroup G) (s : G) (A : Rep.{u} k G) (n : ℕ) :
    mackeyConjRes H K s A n =
      groupCohomology.map (TauCeti.mackeyToH s H K) (Rep.mackeyConjIso H K s A).hom n := (rfl)

/-- At `s ∈ H` for `K = H`, `mackeyConjRes H H s A n` coincides with ordinary restriction. -/
theorem mackeyConjRes_self_of_mem {H : Subgroup G} {s : G} (hs : s ∈ H) (A : Rep.{u} k G) (n : ℕ) :
    mackeyConjRes H H s A n =
      groupCohomology.map ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype
        (𝟙 (Rep.res ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype (Rep.res H.subtype A)))
        n :=
  map_eq_of_conj (⟨s, hs⟩ : H) (fun y ↦ by ext; simp) (fun _ ↦ rfl) n

/-- The cohomological Mackey summand `cor_{K_s}^K ∘ c_s^* : Hⁿ(H, Res_H A) ⟶ Hⁿ(K, Res_K A)`
attached to `s : G` for `[H.FiniteIndex]`. -/
noncomputable def mackeySummandMap (H K : Subgroup G) [H.FiniteIndex] (s : G) (A : Rep.{u} k G)
    (n : ℕ) : groupCohomology (Rep.res H.subtype A) n ⟶ groupCohomology (Rep.res K.subtype A) n :=
  mackeyConjRes H K s A n ≫ TauCeti.groupCohomology.corestriction
    ((TauCeti.mackeySubgroup s H K).subgroupOf K) (Rep.res K.subtype A) n

/-- Defining expression for `groupCohomology.mackeySummandMap`. -/
theorem mackeySummandMap_def (H K : Subgroup G) [H.FiniteIndex] (s : G) (A : Rep.{u} k G) (n : ℕ) :
    mackeySummandMap H K s A n = mackeyConjRes H K s A n ≫ TauCeti.groupCohomology.corestriction
      ((TauCeti.mackeySubgroup s H K).subgroupOf K) (Rep.res K.subtype A) n := (rfl)

/-- Pointwise evaluation of `groupCohomology.mackeySummandMap` as corestriction of
`mackeyConjRes`. -/
@[simp, grind =] theorem mackeySummandMap_apply (H K : Subgroup G) [H.FiniteIndex] (s : G)
    (A : Rep.{u} k G) (n : ℕ) (ξ : groupCohomology (Rep.res H.subtype A) n) :
    mackeySummandMap H K s A n ξ =
      TauCeti.groupCohomology.corestriction ((TauCeti.mackeySubgroup s H K).subgroupOf K)
        (Rep.res K.subtype A) n (mackeyConjRes H K s A n ξ) := (rfl)

/-- For `K = H` and `s = 1`, the cohomological Mackey summand `mackeySummandMap H H 1 A n` is the
identity morphism. -/
@[simp] theorem mackeySummandMap_self_one (H : Subgroup G) [H.FiniteIndex] (A : Rep.{u} k G)
    (n : ℕ) : mackeySummandMap H H (1 : G) A n = 𝟙 (groupCohomology (Rep.res H.subtype A) n) := by
  rw [mackeySummandMap_def, mackeyConjRes_self_of_mem H.one_mem,
    TauCeti.groupCohomology.map_subtype_id_comp_corestriction,
    TauCeti.mackeySubgroup_subgroupOf_self_of_mem H.one_mem, Subgroup.index_top, one_smul]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex Fintype.ofFinite in
/-- **Cohomological Mackey Double-Coset Formula**: for `[H.FiniteIndex]`, arbitrary `K ≤ G`, and
any `r : K \ G / H → G` satisfying `∀ D, DoubleCoset.mk K H (r D) = D`,
`cor_H^G ≫ res_K^G = ∑ D : K \ G / H, mackeySummandMap H K (r D) A n`. -/
theorem corestriction_comp_res_eq_sum_mackeySummandMap (H K : Subgroup G) [H.FiniteIndex]
    {r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G}
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D) (A : Rep.{u} k G) (n : ℕ) :
    TauCeti.groupCohomology.corestriction H A n ≫
        groupCohomology.map K.subtype (𝟙 (Rep.res K.subtype A)) n =
      ∑ D, mackeySummandMap H K (r D) A n := by
  induction n generalizing A with
  | zero =>
    rw [← cancel_epi (H0Iso (Rep.res H.subtype A)).inv,
      ← cancel_mono (H0Iso (Rep.res K.subtype A)).hom]
    ext a
    have hresK (z : groupCohomology A 0) :
        (((H0Iso (Rep.res K.subtype A)).hom
          ((groupCohomology.map K.subtype (𝟙 (Rep.res K.subtype A)) 0) z)).val : A) =
          ((H0Iso A).hom z).val := map_H0Iso_hom_f_apply K.subtype (𝟙 (Rep.res K.subtype A)) z
    have hrhs (D : DoubleCoset.Quotient (K : Set G) (H : Set G)) :
        (((H0Iso (Rep.res K.subtype A)).hom
          (mackeySummandMap H K (r D) A 0 ((H0Iso (Rep.res H.subtype A)).inv a))).val : A) =
          relNorm (Rep.res K.subtype A).ρ
            ((TauCeti.mackeySubgroup (r D) H K).subgroupOf K) (A.ρ (r D) a.val) := by
      let Ks := (TauCeti.mackeySubgroup (r D) H K).subgroupOf K
      set y := (H0Iso _).hom (mackeyConjRes H K (r D) A 0 ((H0Iso (Rep.res H.subtype A)).inv a))
      have hy : (y.val : A) = A.ρ (r D) a.val :=
        (map_H0Iso_hom_f_apply (TauCeti.mackeyToH (r D) H K)
          (Rep.mackeyConjIso H K (r D) A).hom _).trans
          (congrArg (A.ρ (r D))
            (by rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, Iso.inv_hom_id_assoc]; rfl))
      have hcor := congrArg (fun f ↦ (f.hom y).val)
        (Rep.H0Iso_inv_comp_corestriction_comp_H0Iso_hom (Rep.res K.subtype A) Ks)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        coe_relNormInvariants] at hcor
      have hiy : (H0Iso _).inv y =
          mackeyConjRes H K (r D) A 0 ((H0Iso (Rep.res H.subtype A)).inv a) := by
        dsimp [y]; rw [← ModuleCat.comp_apply, Iso.hom_inv_id]; rfl
      rw [hiy] at hcor; exact hcor.trans (congrArg (relNorm (Rep.res K.subtype A).ρ Ks) hy)
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, ModuleCat.hom_sum, LinearMap.sum_apply,
      Submodule.coe_sum, ModuleCat.hom_comp, LinearMap.comp_apply, hresK, hrhs]
    have hlhs := congrArg (fun f ↦ (f.hom a).val)
      (Rep.H0Iso_inv_comp_corestriction_comp_H0Iso_hom A H)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      coe_relNormInvariants] at hlhs
    rw [hlhs, relNorm_apply, TauCeti.sum_mackeyQuotientEquiv H K r hr]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [relNorm_apply]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    change A.ρ (TauCeti.mackeyQuotientEquiv H K r hr ⟨D, w⟩).out a.val =
      A.ρ (w.out : G) (A.ρ (r D) a.val)
    rw [← mul_apply_eq_comp, ← map_mul]
    apply A.ρ.apply_eq_apply_of_quotientGroup_mk_eq ((mem_invariants _ _).1 a.property)
    rw [QuotientGroup.out_eq', TauCeti.mackeyQuotientEquiv_apply, TauCeti.mackeyCoset_out]
  | succ n ih =>
    have hstep {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
        (hzH : Limits.IsZero (groupCohomology (res H.subtype X.X₂) (n + 1))) :
        TauCeti.groupCohomology.corestriction H X.X₁ (n + 1) ≫
          groupCohomology.map K.subtype (𝟙 (Rep.res K.subtype X.X₁)) (n + 1) =
          ∑ D, mackeySummandMap H K (r D) X.X₁ (n + 1) := by
      have hXH := (shortExact_res H.subtype).2 hX
      have hXK := (shortExact_res K.subtype).2 hX
      refine (epi_δ_of_isZero hXH n hzH).left_cancellation _ _ ?_
      have hKnat := TauCeti.groupCohomology.δ_naturality K.subtype hX hXK
        { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := 𝟙 _, comm₁₂ := rfl, comm₂₃ := rfl } n (n + 1) rfl
      have hL : δ hXH n (n + 1) rfl ≫ (TauCeti.groupCohomology.corestriction H X.X₁ (n + 1) ≫
            groupCohomology.map K.subtype (𝟙 (Rep.res K.subtype X.X₁)) (n + 1)) =
          (TauCeti.groupCohomology.corestriction H X.X₃ n ≫
            groupCohomology.map K.subtype (𝟙 (Rep.res K.subtype X.X₃)) n) ≫ δ hXK n (n + 1) rfl :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (TauCeti.groupCohomology.δ_comp_corestriction H hX n (n + 1) rfl)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hKnat).trans
            (Category.assoc _ _ _).symm)))
      have hR (s : G) : δ hXH n (n + 1) rfl ≫ mackeySummandMap H K s X.X₁ (n + 1) =
          mackeySummandMap H K s X.X₃ n ≫ δ hXK n (n + 1) rfl := by
        let Ks := (TauCeti.mackeySubgroup s H K).subgroupOf K
        have hconj := TauCeti.groupCohomology.δ_naturality (TauCeti.mackeyToH s H K) hXH
          ((shortExact_res Ks.subtype).2 hXK)
          { τ₁ := (Rep.mackeyConjIso H K s X.X₁).hom, τ₂ := (Rep.mackeyConjIso H K s X.X₂).hom
            τ₃ := (Rep.mackeyConjIso H K s X.X₃).hom
            comm₁₂ := Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext (Rep.hom_comm_apply X.f s)))
            comm₂₃ := Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext (Rep.hom_comm_apply X.g s))) }
          n (n + 1) rfl
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hconj).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (TauCeti.groupCohomology.δ_comp_corestriction Ks hXK n (n + 1) rfl)).trans
            (Category.assoc _ _ _).symm)))
      rw [hL, ih X.X₃, Preadditive.comp_sum, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun D _ ↦ (hR (r D)).symm
    exact dimensionShiftUpSES_X₁ A ▸ hstep (dimensionShiftUpSES_shortExact A)
      (dimensionShiftUpSES_X₂ A ▸ isZero_res_coindBot_succ H A.V n)

attribute [local instance] Fintype.ofFinite in
/-- Specialization of the cohomological Mackey double-coset formula to `Quotient.out`. -/
theorem corestriction_comp_res_eq_sum_mackeySummandMap_out (H K : Subgroup G) [H.FiniteIndex]
    (A : Rep.{u} k G) (n : ℕ) :
    TauCeti.groupCohomology.corestriction H A n ≫
        groupCohomology.map K.subtype (𝟙 (Rep.res K.subtype A)) n =
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G), mackeySummandMap H K D.out A n :=
  corestriction_comp_res_eq_sum_mackeySummandMap H K DoubleCoset.out_eq' A n

/-- **Representative invariance of the cohomological Mackey summand** on `(K, H)`-double cosets. -/
theorem mackeySummandMap_eq_of_mk_eq (H K : Subgroup G) [H.FiniteIndex] {s s' : G}
    (h : DoubleCoset.mk K H s = DoubleCoset.mk K H s') (A : Rep.{u} k G) (n : ℕ) :
    mackeySummandMap H K s A n = mackeySummandMap H K s' A n := by
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (K : Set G) (H : Set G))
  exact Function.RightInverse.eq_of_sum_eq DoubleCoset.out_eq' (fun t ↦ mackeySummandMap H K t A n)
    (fun r hr ↦ (corestriction_comp_res_eq_sum_mackeySummandMap H K hr A n).symm.trans
      (corestriction_comp_res_eq_sum_mackeySummandMap H K DoubleCoset.out_eq' A n)) h

end groupCohomology

/-! ### Homological Inner Conjugation, Mackey Summands, and Double-Coset Decomposition -/

namespace groupHomology

section HomologicalInnerConj

variable {k G : Type u} [CommRing k] [Group G]

/-- Covariant inner-conjugation representation morphism `A ⟶ Res(MulAut.conj g⁻¹)(A)` acting on
vectors as `a ↦ A.ρ g⁻¹ a`, dual to `groupCohomology.innerConjResHom`. -/
noncomputable def innerConjToResHom (A : Rep.{u} k G) (g : G) :
    A ⟶ Rep.res (MulAut.conj g⁻¹).toMonoidHom A :=
  Rep.ofHom ⟨A.ρ g⁻¹, fun x ↦ by
    ext a; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      ← Rep.ρ_mul]; congr 2; group⟩

/-- Defining expression for `groupHomology.innerConjToResHom`. -/
theorem innerConjToResHom_def (A : Rep.{u} k G) (g : G) :
    innerConjToResHom A g = Rep.ofHom ⟨A.ρ g⁻¹, fun x ↦ by
      ext a; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        inv_inv, ← Rep.ρ_mul]; congr 2; group⟩ := (rfl)

/-- Underlying `k`-linear map of `groupHomology.innerConjToResHom A g` is `A.ρ g⁻¹`. -/
@[simp] theorem innerConjToResHom_hom_toLinearMap (A : Rep.{u} k G) (g : G) :
    (dsimp% only (innerConjToResHom A g).hom.toLinearMap) = A.ρ g⁻¹ := (rfl)

/-- Action of `groupHomology.innerConjToResHom A g` on underlying vectors (`a ↦ A.ρ g⁻¹ a`). -/
@[simp, grind =] theorem innerConjToResHom_hom_apply (A : Rep.{u} k G) (g : G) (a : A) :
    (dsimp% only ((innerConjToResHom A g).hom a)) = A.ρ g⁻¹ a := (rfl)

end HomologicalInnerConj

variable {k G : Type u} [CommRing k] [Group G]

/-- Conjugated corestriction `(c_s)_* : H_n(K_s, Res_{K_s}(Res_K A)) ⟶ H_n(H, Res_H A)` along
`TauCeti.mackeyToH s H K : y ↦ s⁻¹ y s` with coefficient map `(Rep.mackeyConjIso H K s A).inv`. -/
noncomputable def mackeyConjCores (H K : Subgroup G) (s : G) (A : Rep.{u} k G) (n : ℕ) :
    groupHomology
      (Rep.res ((TauCeti.mackeySubgroup s H K).subgroupOf K).subtype (Rep.res K.subtype A)) n ⟶
      groupHomology (Rep.res H.subtype A) n :=
  groupHomology.map (TauCeti.mackeyToH s H K) (Rep.mackeyConjIso H K s A).inv n

/-- Defining expression for `groupHomology.mackeyConjCores`. -/
theorem mackeyConjCores_def (H K : Subgroup G) (s : G) (A : Rep.{u} k G) (n : ℕ) :
    mackeyConjCores H K s A n =
      groupHomology.map (TauCeti.mackeyToH s H K) (Rep.mackeyConjIso H K s A).inv n := (rfl)

/-- At `s ∈ H` for `K = H`, `mackeyConjCores H H s A n` coincides with covariant corestriction. -/
theorem mackeyConjCores_self_of_mem {H : Subgroup G} {s : G} (hs : s ∈ H) (A : Rep.{u} k G)
    (n : ℕ) : mackeyConjCores H H s A n =
      groupHomology.map ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype
        (𝟙 (Rep.res ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype (Rep.res H.subtype A)))
        n :=
  map_eq_of_conj (⟨s, hs⟩⁻¹ : H) (fun y ↦ by ext; simp) (fun _ ↦ rfl) n

/-- The homological Mackey summand `(c_s)_* ∘ tr_{K_s}^K : H_n(K, Res_K A) ⟶ H_n(H, Res_H A)`
attached to `s : G` for `[H.FiniteIndex]`. -/
noncomputable def mackeySummandMap (H K : Subgroup G) [H.FiniteIndex] (s : G) (A : Rep.{u} k G)
    (n : ℕ) : groupHomology (Rep.res K.subtype A) n ⟶ groupHomology (Rep.res H.subtype A) n :=
  TauCeti.groupHomology.transfer (Rep.res K.subtype A)
    ((TauCeti.mackeySubgroup s H K).subgroupOf K) n ≫ mackeyConjCores H K s A n

/-- Defining expression for `groupHomology.mackeySummandMap`. -/
theorem mackeySummandMap_def (H K : Subgroup G) [H.FiniteIndex] (s : G) (A : Rep.{u} k G) (n : ℕ) :
    mackeySummandMap H K s A n = TauCeti.groupHomology.transfer (Rep.res K.subtype A)
      ((TauCeti.mackeySubgroup s H K).subgroupOf K) n ≫ mackeyConjCores H K s A n := (rfl)

/-- Pointwise evaluation of `groupHomology.mackeySummandMap` as `mackeyConjCores` applied to
`transfer`. -/
@[simp, grind =] theorem mackeySummandMap_apply (H K : Subgroup G) [H.FiniteIndex] (s : G)
    (A : Rep.{u} k G) (n : ℕ) (z : groupHomology (Rep.res K.subtype A) n) :
    mackeySummandMap H K s A n z = mackeyConjCores H K s A n
      (TauCeti.groupHomology.transfer (Rep.res K.subtype A)
        ((TauCeti.mackeySubgroup s H K).subgroupOf K) n z) := (rfl)

/-- For `K = H` and `s = 1`, the homological Mackey summand `mackeySummandMap H H 1 A n` is the
identity morphism. -/
@[simp] theorem mackeySummandMap_self_one (H : Subgroup G) [H.FiniteIndex] (A : Rep.{u} k G)
    (n : ℕ) : mackeySummandMap H H (1 : G) A n = 𝟙 (groupHomology (Rep.res H.subtype A) n) := by
  rw [mackeySummandMap_def, mackeyConjCores_self_of_mem H.one_mem,
    TauCeti.groupHomology.transfer_comp_map_subtype_id,
    TauCeti.mackeySubgroup_subgroupOf_self_of_mem H.one_mem, Subgroup.index_top, one_smul]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex Fintype.ofFinite in
/-- **Homological Mackey Double-Coset Formula**: for `[H.FiniteIndex]`, arbitrary `K ≤ G`, and
any `r : K \ G / H → G` satisfying `∀ D, DoubleCoset.mk K H (r D) = D`,
`cores_K^G ≫ tr_H^G = ∑ D : K \ G / H, groupHomology.mackeySummandMap H K (r D) A n`. -/
theorem res_comp_transfer_eq_sum_mackeySummandMap (H K : Subgroup G) [H.FiniteIndex]
    {r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G}
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D) (A : Rep.{u} k G) (n : ℕ) :
    groupHomology.map K.subtype (𝟙 (Rep.res K.subtype A)) n ≫
        TauCeti.groupHomology.transfer A H n =
      ∑ D, mackeySummandMap H K (r D) A n := by
  induction n generalizing A with
  | zero =>
    rw [← cancel_epi (H0π (Rep.res K.subtype A))]; ext a
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply]
    rw [H0π_comp_map_apply, TauCeti.groupHomology.transfer_zero_H0π]
    have hrhs (D : DoubleCoset.Quotient (K : Set G) (H : Set G)) :
        (mackeySummandMap H K (r D) A 0).hom ((H0π (Rep.res K.subtype A)).hom a) =
          (H0π (Rep.res H.subtype A)).hom (A.ρ (r D)⁻¹ (relTransfer (Rep.res K.subtype A).ρ
            ((TauCeti.mackeySubgroup (r D) H K).subgroupOf K) a)) := by
      change (mackeyConjCores H K (r D) A 0).hom ((TauCeti.groupHomology.transfer
        (Rep.res K.subtype A) ((TauCeti.mackeySubgroup (r D) H K).subgroupOf K) 0).hom
        ((H0π (Rep.res K.subtype A)).hom a)) = _
      rw [TauCeti.groupHomology.transfer_zero_H0π, mackeyConjCores_def, H0π_comp_map_apply]; rfl
    simp only [hrhs, ← map_sum]
    refine (TauCeti.groupHomology.H0π_eq_iff (Rep.res H.subtype A)).2 ?_
    rw [relTransfer_apply, TauCeti.sum_mackeyQuotientEquiv H K r hr]
    simp only [relTransfer_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun D _ ↦ Submodule.sum_mem _ fun w _ ↦ ?_
    set q := TauCeti.mackeyQuotientEquiv H K r hr ⟨D, w⟩
    have hq : (QuotientGroup.mk ((w.out : G) * r D) : G ⧸ H) = q := by
      dsimp [q]; rw [TauCeti.mackeyQuotientEquiv_apply, TauCeti.mackeyCoset_out]
    let h : H := ⟨((w.out : G) * r D)⁻¹ * q.out, QuotientGroup.eq.1 (hq.trans q.out_eq'.symm)⟩
    change A.ρ q.out⁻¹ a - A.ρ (r D)⁻¹ (A.ρ (w.out : G)⁻¹ a) ∈
      Coinvariants.ker (Rep.res H.subtype A).ρ
    have heq : A.ρ q.out⁻¹ a = (Rep.res H.subtype A).ρ h⁻¹ (A.ρ (r D)⁻¹ (A.ρ (w.out : G)⁻¹ a)) := by
      change A.ρ q.out⁻¹ a = A.ρ (h⁻¹ : G) (A.ρ (r D)⁻¹ (A.ρ (w.out : G)⁻¹ a))
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
      congr 2; simp [h, mul_assoc]
    rw [heq]; exact Coinvariants.sub_mem_ker h⁻¹ _
  | succ n ih =>
    have hstep {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
        (hzH : Limits.IsZero (groupHomology (res H.subtype X.X₂) (n + 1))) :
        groupHomology.map K.subtype (𝟙 (Rep.res K.subtype X.X₃)) (n + 1) ≫
          TauCeti.groupHomology.transfer X.X₃ H (n + 1) =
          ∑ D, mackeySummandMap H K (r D) X.X₃ (n + 1) := by
      have hXH := (shortExact_res H.subtype).2 hX
      have hXK := (shortExact_res K.subtype).2 hX
      refine (mono_δ_of_isZero hXH n hzH).right_cancellation _ _ ?_
      have hKnat := TauCeti.groupHomology.δ_naturality K.subtype hXK hX
        { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := 𝟙 _, comm₁₂ := rfl, comm₂₃ := rfl } (n + 1) n rfl
      have hL : (groupHomology.map K.subtype (𝟙 (Rep.res K.subtype X.X₃)) (n + 1) ≫
            TauCeti.groupHomology.transfer X.X₃ H (n + 1)) ≫ δ hXH (n + 1) n rfl =
          δ hXK (n + 1) n rfl ≫ (groupHomology.map K.subtype (𝟙 (Rep.res K.subtype X.X₁)) n ≫
            TauCeti.groupHomology.transfer X.X₁ H n) :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (TauCeti.groupHomology.δ_comp_transfer H hX (n + 1) n rfl).symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hKnat.symm).trans
            (Category.assoc _ _ _))))
      have hR (s : G) : mackeySummandMap H K s X.X₃ (n + 1) ≫ δ hXH (n + 1) n rfl =
          δ hXK (n + 1) n rfl ≫ mackeySummandMap H K s X.X₁ n := by
        let Ks := (TauCeti.mackeySubgroup s H K).subgroupOf K
        have hconj := TauCeti.groupHomology.δ_naturality (TauCeti.mackeyToH s H K)
          ((shortExact_res Ks.subtype).2 hXK) hXH
          { τ₁ := (Rep.mackeyConjIso H K s X.X₁).inv, τ₂ := (Rep.mackeyConjIso H K s X.X₂).inv
            τ₃ := (Rep.mackeyConjIso H K s X.X₃).inv
            comm₁₂ := Rep.hom_ext <| IntertwiningMap.ext <|
              LinearMap.ext (Rep.hom_comm_apply X.f s⁻¹)
            comm₂₃ := Rep.hom_ext <| IntertwiningMap.ext <|
              LinearMap.ext (Rep.hom_comm_apply X.g s⁻¹) }
          (n + 1) n rfl
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hconj.symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            (TauCeti.groupHomology.δ_comp_transfer Ks hXK (n + 1) n rfl).symm).trans
            (Category.assoc _ _ _))))
      rw [hL, ih X.X₁, Preadditive.comp_sum, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun D _ ↦ (hR (r D)).symm
    exact dimensionShiftDownSES_X₃ A ▸ hstep (dimensionShiftDownSES_shortExact A)
      (dimensionShiftDownSES_X₂ A ▸ isZero_res_indBot_succ H A.V n)

attribute [local instance] Fintype.ofFinite in
/-- Specialization of the homological Mackey double-coset formula to `Quotient.out`. -/
theorem res_comp_transfer_eq_sum_mackeySummandMap_out (H K : Subgroup G) [H.FiniteIndex]
    (A : Rep.{u} k G) (n : ℕ) :
    groupHomology.map K.subtype (𝟙 (Rep.res K.subtype A)) n ≫
        TauCeti.groupHomology.transfer A H n =
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G), mackeySummandMap H K D.out A n :=
  res_comp_transfer_eq_sum_mackeySummandMap H K DoubleCoset.out_eq' A n

/-- **Representative invariance of the homological Mackey summand** on `(K, H)`-double cosets. -/
theorem mackeySummandMap_eq_of_mk_eq (H K : Subgroup G) [H.FiniteIndex] {s s' : G}
    (h : DoubleCoset.mk K H s = DoubleCoset.mk K H s') (A : Rep.{u} k G) (n : ℕ) :
    mackeySummandMap H K s A n = mackeySummandMap H K s' A n := by
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (K : Set G) (H : Set G))
  exact Function.RightInverse.eq_of_sum_eq DoubleCoset.out_eq' (fun t ↦ mackeySummandMap H K t A n)
    (fun r hr ↦ (res_comp_transfer_eq_sum_mackeySummandMap H K hr A n).symm.trans
      (res_comp_transfer_eq_sum_mackeySummandMap H K DoubleCoset.out_eq' A n)) h

end groupHomology

/-! ### $G$-Stable Cohomology Elements and the Cartan–Eilenberg Theorem -/

namespace groupCohomology

section StableAndCartanEilenberg

variable {k G : Type u} [CommRing k] [Group G]

/-- A subgroup cohomology class `ξ ∈ Hⁿ(H, Res_H A)` is **$G$-stable** if for every `s : G`, its
ordinary restriction to `H_s = (H ⊓ sHs⁻¹).subgroupOf H` agrees with `mackeyConjRes H H s A n ξ`. -/
def IsStableElement (H : Subgroup G) (A : Rep.{u} k G) (n : ℕ)
    (ξ : groupCohomology (Rep.res H.subtype A) n) : Prop :=
  ∀ s : G, groupCohomology.map ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype
    (𝟙 (Rep.res ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype (Rep.res H.subtype A))) n ξ =
    mackeyConjRes H H s A n ξ

/-- Defining expression for `groupCohomology.IsStableElement`. -/
theorem isStableElement_def (H : Subgroup G) (A : Rep.{u} k G) (n : ℕ)
    (ξ : groupCohomology (Rep.res H.subtype A) n) :
    IsStableElement H A n ξ ↔ ∀ s : G,
      groupCohomology.map ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype
        (𝟙 (Rep.res ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype (Rep.res H.subtype A)))
        n ξ = mackeyConjRes H H s A n ξ := (Iff.rfl)

/-- Criterion for `groupCohomology.IsStableElement` in terms of Mackey subgroup restrictions. -/
@[simp, grind =] theorem isStableElement_iff {H : Subgroup G} {A : Rep.{u} k G} {n : ℕ}
    {ξ : groupCohomology (Rep.res H.subtype A) n} :
    IsStableElement H A n ξ ↔ ∀ s : G,
      groupCohomology.map ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype
        (𝟙 (Rep.res ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype (Rep.res H.subtype A)))
        n ξ = mackeyConjRes H H s A n ξ := (Iff.rfl)

/-- The `k`-submodule `Hⁿ(H, Res_H A)^st ⊆ Hⁿ(H, Res_H A)` of $G$-stable cohomology classes. -/
noncomputable def stableSubmodule (H : Subgroup G) (A : Rep.{u} k G) (n : ℕ) :
    Submodule k (groupCohomology (Rep.res H.subtype A) n) where
  carrier := {ξ | IsStableElement H A n ξ}
  zero_mem' _ := by rw [map_zero, map_zero]
  add_mem' hξ hη s := by rw [map_add, map_add, hξ s, hη s]
  smul_mem' c ξ hξ s := by
    change (groupCohomology.map ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype (𝟙 _) n).hom
      (c • ξ) = (mackeyConjRes H H s A n).hom (c • ξ)
    rw [map_smul, map_smul, hξ s]

/-- Defining expression for `groupCohomology.stableSubmodule`. -/
theorem stableSubmodule_def (H : Subgroup G) (A : Rep.{u} k G) (n : ℕ) :
    (stableSubmodule H A n : Set (groupCohomology (Rep.res H.subtype A) n)) =
      {ξ | IsStableElement H A n ξ} := (rfl)

/-- Membership in `stableSubmodule H A n` is equivalent to `IsStableElement H A n`. -/
@[simp, grind =] theorem mem_stableSubmodule_iff {H : Subgroup G} {A : Rep.{u} k G} {n : ℕ}
    {ξ : groupCohomology (Rep.res H.subtype A) n} :
    ξ ∈ stableSubmodule H A n ↔ IsStableElement H A n ξ := (Iff.rfl)

/-- **Restriction lands in $G$-stable elements**: for every subgroup `H ≤ G`, degree `n : ℕ`, and
ambient class `x ∈ Hⁿ(G, A)`, `res_H^G x` is $G$-stable. -/
theorem isStableElement_res (H : Subgroup G) (A : Rep.{u} k G) (n : ℕ) (x : groupCohomology A n) :
    IsStableElement H A n
      (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n x) := fun s ↦ by
  have heq : groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n ≫
        groupCohomology.map ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype
          (𝟙 (Rep.res ((TauCeti.mackeySubgroup s H H).subgroupOf H).subtype (Rep.res H.subtype A)))
          n =
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n ≫ mackeyConjRes H H s A n := by
    rw [mackeyConjRes_def, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
    exact (map_eq_of_conj s (fun y ↦ by simp) (fun _ ↦ rfl) n).symm
  exact congrArg (fun f ↦ f x) heq

/-- Every restricted cohomology class `res_H^G x` belongs to `stableSubmodule H A n`. -/
theorem res_mem_stableSubmodule (H : Subgroup G) (A : Rep.{u} k G) (n : ℕ)
    (x : groupCohomology A n) :
    groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n x ∈ stableSubmodule H A n :=
  isStableElement_res H A n x

/-- Restriction `Hⁿ(G, A) →ₗ[k] Hⁿ(H, Res_H A)^st` corestricted to `stableSubmodule H A n`. -/
noncomputable def resToStable (H : Subgroup G) (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology A n →ₗ[k] stableSubmodule H A n :=
  (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n).hom.codRestrict
    (stableSubmodule H A n) (res_mem_stableSubmodule H A n)

/-- Defining expression for `groupCohomology.resToStable`. -/
theorem resToStable_def (H : Subgroup G) (A : Rep.{u} k G) (n : ℕ) :
    resToStable H A n = (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n).hom.codRestrict
      (stableSubmodule H A n) (res_mem_stableSubmodule H A n) := (rfl)

/-- Underlying cohomology class of `groupCohomology.resToStable H A n x` is `res_H^G x`. -/
@[simp, grind =] theorem coe_resToStable_apply (H : Subgroup G) (A : Rep.{u} k G) (n : ℕ)
    (x : groupCohomology A n) :
    (resToStable H A n x : groupCohomology (Rep.res H.subtype A) n) =
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n x := (rfl)

/-- **Mackey collapse on $G$-stable elements**: if `H ≤ G` has finite index and
`ξ ∈ Hⁿ(H, Res_H A)` is $G$-stable, then `res_H^G (cor_H^G ξ) = H.index • ξ`. -/
theorem res_corestriction_of_isStableElement (H : Subgroup G) [H.FiniteIndex]
    {A : Rep.{u} k G} {n : ℕ} {ξ : groupCohomology (Rep.res H.subtype A) n}
    (hξ : IsStableElement H A n ξ) :
    groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n
        (TauCeti.groupCohomology.corestriction H A n ξ) = H.index • ξ := by
  classical
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) (H : Set G))
  have hmackey := congrArg (fun f ↦ f.hom ξ)
    (corestriction_comp_res_eq_sum_mackeySummandMap_out H H A n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    mackeySummandMap_apply] at hmackey
  have hterm (D : DoubleCoset.Quotient (H : Set G) (H : Set G)) :
      TauCeti.groupCohomology.corestriction ((TauCeti.mackeySubgroup D.out H H).subgroupOf H)
          (Rep.res H.subtype A) n (mackeyConjRes H H D.out A n ξ) =
        (TauCeti.mackeySubgroup D.out H H).relIndex H • ξ := by
    rw [← hξ D.out, TauCeti.groupCohomology.map_subtype_id_comp_corestriction_apply,
      Subgroup.relIndex]
  simp only [hterm, ← Finset.sum_smul] at hmackey
  exact hmackey.trans (congrArg (· • ξ) (TauCeti.index_eq_sum_relIndex_mackeySubgroup H H).symm)

/-- `res_H^G (cor_H^G ξ) = H.index • ξ` for `ξ ∈ stableSubmodule H A n`. -/
theorem res_corestriction_mem_stableSubmodule (H : Subgroup G) [H.FiniteIndex]
    {A : Rep.{u} k G} {n : ℕ} {ξ : groupCohomology (Rep.res H.subtype A) n}
    (hξ : ξ ∈ stableSubmodule H A n) :
    groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n
        (TauCeti.groupCohomology.corestriction H A n ξ) = H.index • ξ :=
  res_corestriction_of_isStableElement H hξ


private noncomputable def coprimePPrimaryLinearEquiv {p m : ℕ} (hcop : m.Coprime p)
    (M : Type*) [AddCommGroup M] [Module k M] :
    TauCeti.pPowerTorsion p k M ≃ₗ[k] TauCeti.pPowerTorsion p k M :=
  LinearEquiv.ofBijective (m • LinearMap.id)
    ⟨fun x y hxy ↦ Subtype.ext <| by
      have hsub : m • (x.val - y.val) = 0 := by
        rw [smul_sub]; exact sub_eq_zero.2 (congrArg Subtype.val hxy)
      obtain ⟨j, hj⟩ := TauCeti.mem_pPowerTorsion_iff.1
        ((TauCeti.pPowerTorsion p k M).sub_mem x.property y.property)
      exact sub_eq_zero.1 <| (nsmul_eq_zero_iff_of_coprime (hcop.pow_right j)).1 ⟨hsub, hj⟩,
    fun y ↦ by
      obtain ⟨j, hj⟩ := TauCeti.mem_pPowerTorsion_iff.1 y.property
      obtain ⟨a, ha⟩ := exists_nsmul_eq_self_of_coprime
        ((hcop.pow_right j).of_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero hj))
      exact ⟨a • y, Subtype.ext (by change m • (a • y.val) = y.val; rw [smul_comm m a, ha])⟩⟩

private lemma nsmul_coprimePPrimaryLinearEquiv_symm {p m : ℕ} (hcop : m.Coprime p)
    {M : Type*} [AddCommGroup M] [Module k M] (x : TauCeti.pPowerTorsion p k M) :
    m • ((coprimePPrimaryLinearEquiv (k := k) hcop M).symm x : M) = x.val :=
  congrArg Subtype.val ((coprimePPrimaryLinearEquiv (k := k) hcop M).apply_symm_apply x)

/-- **Cartan–Eilenberg Stable Elements Isomorphism on $p$-Power Torsion**: for any subgroup
`P ≤ G` of finite index coprime to `p` (`Nat.Coprime P.index p`), restriction `res_P^G` induces a
canonical `k`-linear isomorphism `Hⁿ(G, A)[p^∞] ≃ₗ[k] Hⁿ(P, Res_P A)[p^∞] ⊓ Hⁿ(P, Res_P A)^st`. -/
noncomputable def cartanEilenbergPPrimaryEquiv (P : Subgroup G) [P.FiniteIndex] {p : ℕ}
    (hcop : Nat.Coprime P.index p) (A : Rep.{u} k G) (n : ℕ) :
    TauCeti.pPowerTorsion p k (groupCohomology A n) ≃ₗ[k]
      ↥(TauCeti.pPowerTorsion p k (groupCohomology (Rep.res P.subtype A) n) ⊓
        stableSubmodule P A n) :=
  let resMap := (groupCohomology.map P.subtype (𝟙 (Rep.res P.subtype A)) n).hom
  let corMap := (TauCeti.groupCohomology.corestriction P A n).hom
  let fwd : TauCeti.pPowerTorsion p k (groupCohomology A n) →ₗ[k]
      ↥(TauCeti.pPowerTorsion p k (groupCohomology (Rep.res P.subtype A) n) ⊓
        stableSubmodule P A n) :=
    (resMap.comp (TauCeti.pPowerTorsion p k (groupCohomology A n)).subtype).codRestrict _ fun x ↦
      ⟨TauCeti.mapsTo_pPowerTorsion resMap x.property, res_mem_stableSubmodule P A n x.val⟩
  let bwd : ↥(TauCeti.pPowerTorsion p k (groupCohomology (Rep.res P.subtype A) n) ⊓
      stableSubmodule P A n) →ₗ[k] TauCeti.pPowerTorsion p k (groupCohomology A n) :=
    ((corMap.comp
      (TauCeti.pPowerTorsion p k (groupCohomology (Rep.res P.subtype A) n)).subtype).codRestrict
      (TauCeti.pPowerTorsion p k (groupCohomology A n))
      (fun z ↦ TauCeti.mapsTo_pPowerTorsion corMap z.property)).comp
      (((coprimePPrimaryLinearEquiv (k := k) hcop
        (groupCohomology (Rep.res P.subtype A) n)).symm.toLinearMap).comp
        (Submodule.inclusion inf_le_left))
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun ξ ↦ Subtype.ext <| by
      set u := (coprimePPrimaryLinearEquiv (k := k) hcop _).symm (⟨ξ.val, ξ.property.1⟩ :
        TauCeti.pPowerTorsion p k (groupCohomology (Rep.res P.subtype A) n))
      obtain ⟨j, hj⟩ := TauCeti.mem_pPowerTorsion_iff.1 ξ.property.1
      obtain ⟨a, ha⟩ := exists_nsmul_eq_self_of_coprime
        ((hcop.pow_right j).of_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero hj))
      have h2 : coprimePPrimaryLinearEquiv (k :=
          k) hcop _ (a • ⟨ξ.val, ξ.property.1⟩) = ⟨ξ.val, ξ.property.1⟩ :=
        Subtype.ext (by change P.index • (a • ξ.val) = ξ.val; rw [smul_comm P.index a, ha])
      have hu_eq : u.val = a • ξ.val :=
        congrArg Subtype.val ((coprimePPrimaryLinearEquiv (k := k) hcop _).symm_apply_eq.2 h2.symm)
      have hst : u.val ∈ stableSubmodule P A n :=
          hu_eq ▸ (stableSubmodule P A n).nsmul_mem ξ.property.2 a
      exact (res_corestriction_of_isStableElement P hst).trans
        (nsmul_coprimePPrimaryLinearEquiv_symm hcop ⟨ξ.val, ξ.property.1⟩))
    (LinearMap.ext fun x ↦ by
      apply (coprimePPrimaryLinearEquiv (k := k) hcop (groupCohomology A n)).injective
      apply Subtype.ext
      have hbwd : P.index • (bwd (fwd x)).val =
          corMap (P.index • ((coprimePPrimaryLinearEquiv (k := k) hcop _).symm
            ⟨resMap x.val, TauCeti.mapsTo_pPowerTorsion resMap x.property⟩).val) :=
        (map_nsmul corMap P.index _).symm
      exact hbwd.trans ((congrArg corMap (nsmul_coprimePPrimaryLinearEquiv_symm hcop _)).trans
        (TauCeti.groupCohomology.map_subtype_id_comp_corestriction_apply P A n x.val)))

/-- Forward coercion of `cartanEilenbergPPrimaryEquiv` equals restriction `res_P^G`. -/
@[simp, grind =] theorem coe_cartanEilenbergPPrimaryEquiv_apply (P : Subgroup G) [P.FiniteIndex]
    {p : ℕ} (hcop : Nat.Coprime P.index p) (A : Rep.{u} k G) (n : ℕ)
    (x : TauCeti.pPowerTorsion p k (groupCohomology A n)) :
    ((cartanEilenbergPPrimaryEquiv P hcop A n x :
        ↥(TauCeti.pPowerTorsion p k (groupCohomology (Rep.res P.subtype A) n) ⊓
          stableSubmodule P A n)) : groupCohomology (Rep.res P.subtype A) n) =
      groupCohomology.map P.subtype (𝟙 (Rep.res P.subtype A)) n x.val := (rfl)

/-- Multiplying the inverse of `cartanEilenbergPPrimaryEquiv` by `P.index` yields corestriction. -/
@[simp] theorem index_nsmul_coe_cartanEilenbergPPrimaryEquiv_symm_apply (P : Subgroup G)
    [P.FiniteIndex] {p : ℕ} (hcop : Nat.Coprime P.index p) (A : Rep.{u} k G) (n : ℕ)
    (ξ : ↥(TauCeti.pPowerTorsion p k (groupCohomology (Rep.res P.subtype A) n) ⊓
      stableSubmodule P A n)) :
    P.index • ((cartanEilenbergPPrimaryEquiv P hcop A n).symm ξ : groupCohomology A n) =
      TauCeti.groupCohomology.corestriction P A n ξ.val :=
  (map_nsmul (TauCeti.groupCohomology.corestriction P A n).hom P.index _).symm.trans
    (congrArg (TauCeti.groupCohomology.corestriction P A n)
      (nsmul_coprimePPrimaryLinearEquiv_symm hcop ⟨ξ.val, ξ.property.1⟩))

/-- **Cartan–Eilenberg Sylow Decomposition**: for a finite group `G`, a prime `p`, and a Sylow
$p$-subgroup `P : Sylow p G`, restriction `res_P^G` induces a canonical `k`-linear isomorphism
`Hⁿ⁺¹(G, A)[p^∞] ≃ₗ[k] Hⁿ⁺¹(P, Res_P A)^st` in every positive degree `n + 1`. -/
noncomputable def sylowPPrimaryEquivStable [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (A : Rep.{u} k G) (n : ℕ) :
    TauCeti.pPowerTorsion p k (groupCohomology A (n + 1)) ≃ₗ[k]
      stableSubmodule (P : Subgroup G) A (n + 1) :=
  (cartanEilenbergPPrimaryEquiv (P : Subgroup G)
    (((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 (Sylow.not_dvd_index P)).symm)
    A (n + 1)).trans <| LinearEquiv.ofEq _ _ <| by
      have htop : TauCeti.pPowerTorsion p k
          (groupCohomology (Rep.res (P : Subgroup G).subtype A) (n + 1)) = ⊤ := by
        rw [eq_top_iff]; intro x _; obtain ⟨m, hm⟩ := P.isPGroup.exists_card_eq
        exact TauCeti.mem_pPowerTorsion_iff.2 ⟨m, by rw [← hm]; exact natCard_nsmul_eq_zero x⟩
      rw [htop, top_inf_eq]

/-- Forward coercion of `sylowPPrimaryEquivStable` equals restriction `res_P^G`. -/
@[simp, grind =] theorem coe_sylowPPrimaryEquivStable_apply [Finite G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) (A : Rep.{u} k G) (n : ℕ)
    (x : TauCeti.pPowerTorsion p k (groupCohomology A (n + 1))) :
    (sylowPPrimaryEquivStable p P A n x :
        groupCohomology (Rep.res (P : Subgroup G).subtype A) (n + 1)) =
      groupCohomology.map (P : Subgroup G).subtype (𝟙 (Rep.res (P : Subgroup G).subtype A))
        (n + 1) x.val := (rfl)

/-- **Invertible-Index Stable Elements Isomorphism**: if `P ≤ G` has finite index and
`IsUnit (P.index : k)`, then in every degree `n : ℕ`, `resToStable P A n` is a `k`-linear
isomorphism `Hⁿ(G, A) ≃ₗ[k] Hⁿ(P, Res_P A)^st` with inverse `(P.index : k)⁻¹ • cor_P^G`. -/
noncomputable def equivStableOfIsUnitIndex (P : Subgroup G) [P.FiniteIndex]
    (hu : IsUnit (P.index : k)) (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology A n ≃ₗ[k] stableSubmodule P A n :=
  have hval : ((hu.unit⁻¹ : kˣ) : k) * (P.index : k) = 1 :=
    (congrArg (((hu.unit⁻¹ : kˣ) : k) * ·) (IsUnit.unit_spec hu).symm).trans (Units.inv_mul hu.unit)
  LinearEquiv.ofLinearMap (resToStable P A n)
    ((hu.unit⁻¹ : kˣ) •
      ((TauCeti.groupCohomology.corestriction P A n).hom.comp (stableSubmodule P A n).subtype))
    (LinearMap.ext fun ξ ↦ Subtype.ext <| by
      change (resToStable P A n
        ((hu.unit⁻¹ : kˣ) • TauCeti.groupCohomology.corestriction P A n ξ.val) :
          groupCohomology (Rep.res P.subtype A) n) = ξ.val
      rw [LinearMap.map_smul_of_tower, Submodule.coe_smul_of_tower, coe_resToStable_apply,
        res_corestriction_of_isStableElement P ξ.property, ← Nat.cast_smul_eq_nsmul k,
        Units.smul_def, smul_smul, hval, one_smul])
    (LinearMap.ext fun x ↦ by
      change (hu.unit⁻¹ : kˣ) • TauCeti.groupCohomology.corestriction P A n
        (groupCohomology.map P.subtype (𝟙 (Rep.res P.subtype A)) n x) = x
      rw [TauCeti.groupCohomology.map_subtype_id_comp_corestriction_apply,
        ← Nat.cast_smul_eq_nsmul k, Units.smul_def, smul_smul, hval, one_smul])

/-- Forward coercion of `equivStableOfIsUnitIndex` equals restriction `res_P^G`. -/
@[simp, grind =] theorem coe_equivStableOfIsUnitIndex_apply (P : Subgroup G) [P.FiniteIndex]
    (hu : IsUnit (P.index : k)) (A : Rep.{u} k G) (n : ℕ) (x : groupCohomology A n) :
    (equivStableOfIsUnitIndex P hu A n x : groupCohomology (Rep.res P.subtype A) n) =
      groupCohomology.map P.subtype (𝟙 (Rep.res P.subtype A)) n x := (rfl)

/-- Inverse evaluation of `equivStableOfIsUnitIndex` scales corestriction by `(P.index : k)⁻¹`. -/
@[simp, grind =] theorem equivStableOfIsUnitIndex_symm_apply (P : Subgroup G) [P.FiniteIndex]
    (hu : IsUnit (P.index : k)) (A : Rep.{u} k G) (n : ℕ) (ξ : stableSubmodule P A n) :
    (equivStableOfIsUnitIndex P hu A n).symm ξ =
      (hu.unit⁻¹ : kˣ) • TauCeti.groupCohomology.corestriction P A n ξ.val := (rfl)

/-! ### Normal-Subgroup Fixed-Point Identification and Dihedral `D₃` Separation Witnesses -/

/-- **Normal-Subgroup Fixed-Point Identification**: for any normal subgroup `N` of `G`,
`Hⁿ(N, Res_N A)^st = Hⁿ(N, Res_N A)^{G/N}` as `k`-submodules of `Hⁿ(N, Res_N A)`. -/
theorem stableSubmodule_eq_conjInvariants_of_normal (N : Subgroup G) [N.Normal]
    (A : Rep.{u} k G) (n : ℕ) : stableSubmodule N A n = conjInvariants A N n := by
  refine Submodule.ext fun ξ ↦ ?_
  rw [mem_stableSubmodule_iff, isStableElement_iff, mem_conjInvariants_iff]
  have hconj_comp (s : G) : mackeyConjRes N N s A n = conjActMap A N s n ≫
      groupCohomology.map ((TauCeti.mackeySubgroup s N N).subgroupOf N).subtype (𝟙 _) n := by
    rw [mackeyConjRes_def, conjActMap_def, ← groupCohomology.map_comp]
    refine groupCohomology.map_congr (by ext y; simp) ?_ n
    ext a; change (mackeyConjIso N N s A).hom.hom a = (normalConjResHom A N s).hom a; simp
  have hmono (s : G) : Function.Injective
      (groupCohomology.map ((TauCeti.mackeySubgroup s N N).subgroupOf N).subtype
        (𝟙 (Rep.res ((TauCeti.mackeySubgroup s N N).subgroupOf N).subtype (Rep.res N.subtype A)))
        n) := by
    let e := TauCeti.mackeySubgroupNormalEquiv (H := N) s
    let iso := groupCohomology.mapIso (B := Rep.res N.subtype A)
      (A := Rep.res ((TauCeti.mackeySubgroup s N N).subgroupOf N).subtype (Rep.res N.subtype A))
      e.symm (LinearEquiv.refl k A.V) (fun y ↦ LinearMap.ext fun a ↦ by
        have hyeq : y = (e.symm y : N) := (e.apply_symm_apply y).symm.trans
          (TauCeti.coe_mackeySubgroupNormalEquiv_apply s (e.symm y))
        exact congrArg (fun u : N ↦ A.ρ (u : G) a) hyeq) n
    have hiso : iso.hom =
        groupCohomology.map ((TauCeti.mackeySubgroup s N N).subgroupOf N).subtype (𝟙 _) n :=
      groupCohomology.map_congr (MonoidHom.ext fun y ↦ by
        change e.symm.symm y = ((TauCeti.mackeySubgroup s N N).subgroupOf N).subtype y
        exact TauCeti.coe_mackeySubgroupNormalEquiv_apply s y) (by ext a; rfl) n
    rw [← hiso]; exact iso.toLinearEquiv.injective
  refine ⟨fun h g ↦ hmono g ?_, fun h s ↦ ?_⟩
  · have hg := h g; rw [hconj_comp g, ModuleCat.comp_apply] at hg; exact hg.symm
  · rw [hconj_comp s, ModuleCat.comp_apply]; exact congrArg _ (h s).symm

/-- **Normal Sylow $p$-Subgroup Fixed-Point Decomposition**: when `G` is finite, `p` is prime, and
`P : Sylow p G` is normal in `G`, restriction induces a canonical `k`-linear isomorphism
`Hⁿ⁺¹(G, A)[p^∞] ≃ₗ[k] Hⁿ⁺¹(P, Res_P A)^{G/P}` in every positive degree `n + 1`. -/
noncomputable def sylowNormalPPrimaryEquivConjInvariants [Finite G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) [(P : Subgroup G).Normal] (A : Rep.{u} k G) (n : ℕ) :
    TauCeti.pPowerTorsion p k (groupCohomology A (n + 1)) ≃ₗ[k]
      conjInvariants A (P : Subgroup G) (n + 1) :=
  (sylowPPrimaryEquivStable p P A n).trans
    (LinearEquiv.ofEq _ _ (stableSubmodule_eq_conjInvariants_of_normal (P : Subgroup G) A (n + 1)))

/-- Forward coercion of `sylowNormalPPrimaryEquivConjInvariants` equals restriction `res_P^G`. -/
@[simp, grind =] theorem coe_sylowNormalPPrimaryEquivConjInvariants_apply [Finite G] (p : ℕ)
    [Fact p.Prime] (P : Sylow p G) [(P : Subgroup G).Normal] (A : Rep.{u} k G) (n : ℕ)
    (x : TauCeti.pPowerTorsion p k (groupCohomology A (n + 1))) :
    (sylowNormalPPrimaryEquivConjInvariants p P A n x :
        groupCohomology (Rep.res (P : Subgroup G).subtype A) (n + 1)) =
      groupCohomology.map (P : Subgroup G).subtype (𝟙 (Rep.res (P : Subgroup G).subtype A))
        (n + 1) x.val := (rfl)

end StableAndCartanEilenberg

namespace DihedralThree

private noncomputable def h1TrivEquivZMod {H : Subgroup DihedralThree} (n : ℕ) [NeZero n]
    (e : Additive H ≃+ ZMod n) :
    groupCohomology (Rep.res H.subtype (Rep.trivial (ZMod n) DihedralThree (ZMod n))) 1 ≃ₗ[ZMod n]
      ZMod n :=
  let T := Rep.res H.subtype (Rep.trivial (ZMod n) DihedralThree (ZMod n))
  (H1IsoOfIsTrivial T).toLinearEquiv.trans
    { toFun φ := φ (e.symm 1), map_add' _ _ := rfl, map_smul' _ _ := rfl
      invFun z := (AddMonoidHom.mulRight z).comp e.toAddMonoidHom
      left_inv φ := AddMonoidHom.ext fun x ↦ by
        have hx : x = (e x).val • e.symm 1 := e.injective <| by
          rw [map_nsmul, e.apply_symm_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
        change e x * φ (e.symm 1) = φ x
        conv_rhs => rw [hx, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
      right_inv z := by change e (e.symm 1) * z = z; rw [e.apply_symm_apply, one_mul] }

/-- `DihedralThree` is a finite group of order `6`. -/
instance instFinite : Finite DihedralThree :=
  Finite.of_equiv (Multiplicative (ZMod 3) × Multiplicative (ZMod 2))
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.left, x.right), fun p ↦ by cases p; rfl,
      fun x ↦ by cases x; rfl⟩

/-- Trivial `ZMod 3`-linear representation of `DihedralThree` on `ZMod 3`. -/
noncomputable abbrev trivialRepModThree : Rep (ZMod 3) DihedralThree :=
  Rep.trivial (ZMod 3) DihedralThree (ZMod 3)

/-- `H¹(C₃, ZMod 3)` over `ZMod 3` is nontrivial. -/
scoped instance instNontrivialNormalSubgroupH1ModThree :
    Nontrivial (groupCohomology (Rep.res normalSubgroup.subtype trivialRepModThree) 1) :=
  let eqv := h1TrivEquivZMod 3 normalAddEquiv
  ⟨eqv.symm 1, 0, fun h ↦ by have h1 := congrArg eqv h; simp at h1⟩

/-- On `DihedralThree` at `p = 3` over `ZMod 3`, `H¹(C₃, ZMod 3)^st = ⊥` even though
`H¹(C₃, ZMod 3) ≃ₗ[ZMod 3] ZMod 3` is nontrivial. -/
theorem stableSubmodule_normal_zmodThree_eq_bot :
    stableSubmodule normalSubgroup trivialRepModThree 1 = ⊥ := by
  let eqv := h1TrivEquivZMod 3 normalAddEquiv
  rw [stableSubmodule_eq_conjInvariants_of_normal, eq_bot_iff]; intro z hz
  have h := (mem_conjInvariants_iff trivialRepModThree normalSubgroup 1 z).1 hz reflElem
  have hneg : (conjActMap trivialRepModThree normalSubgroup reflElem 1).hom z = -z := by
    induction z using H1_induction_on with | @h c => ?_
    apply eqv.injective
    have hev (d : cocycles₁ (Rep.res normalSubgroup.subtype trivialRepModThree)) :
        eqv (H1π _ d) = d (Additive.toMul (normalAddEquiv.symm 1)) :=
      H1IsoOfIsTrivial_H1π_apply_apply d (normalAddEquiv.symm 1)
    rw [conjActMap_def, H1π_comp_map_apply, map_neg, hev, hev]
    let g₀ : normalSubgroup := Additive.toMul (normalAddEquiv.symm 1)
    change (normalConjResHom trivialRepModThree normalSubgroup reflElem).hom
      (c (normalConjHom normalSubgroup reflElem g₀)) = -c g₀
    rw [normalConjResHom_hom_apply]
    have hconj_rot : normalConjHom normalSubgroup reflElem rotGen = rotGen⁻¹ :=
      Subtype.ext ((coe_normalConjHom_apply _ _ _).trans reflElem_conj_rotElem)
    have hval : normalAddEquiv (Additive.ofMul g₀) = 1 := normalAddEquiv.apply_symm_apply 1
    have hne : normalAddEquiv (Additive.ofMul rotGen) ≠ 0 := fun h0 ↦
      rotElem_ne_one (congrArg Subtype.val (Additive.ofMul.injective
        (normalAddEquiv.injective (h0.trans (map_zero _).symm))))
    have hor : normalAddEquiv (Additive.ofMul rotGen) = 1 ∨
        normalAddEquiv (Additive.ofMul rotGen) = -1 := by
      generalize normalAddEquiv (Additive.ofMul rotGen) = v at hne; revert v hne; decide
    have hg₀ : normalConjHom normalSubgroup reflElem g₀ = g₀⁻¹ := by
      rcases hor with h1 | hm1
      · rw [show g₀ = rotGen from Additive.ofMul.injective
          (normalAddEquiv.injective (hval.trans h1.symm))]; exact hconj_rot
      · rw [show g₀ = rotGen⁻¹ from Additive.ofMul.injective (normalAddEquiv.injective
          (by rw [hval, ofMul_inv, map_neg, hm1, neg_neg])), map_inv, hconj_rot]
    exact (congrArg c hg₀).trans (cocycles₁_map_inv c g₀)
  rw [hneg] at h; rw [Submodule.mem_bot]; apply eqv.injective
  have h2 := congrArg eqv h; rw [map_neg] at h2; rw [map_zero]
  exact (by decide : ∀ v : ZMod 3, -v = v → v = 0) _ h2

/-- Negative separation witness on `DihedralThree` at `p = 3`: there exists a nonzero cohomology
class in `H¹(C₃, ZMod 3)` that is not `DihedralThree`-stable. -/
theorem exists_ne_zero_not_isStableElement_zmodThree :
    ∃ ξ : groupCohomology (Rep.res normalSubgroup.subtype trivialRepModThree) 1,
      ξ ≠ 0 ∧ ¬ IsStableElement normalSubgroup trivialRepModThree 1 ξ := by
  obtain ⟨ξ, hξ⟩ :=
    exists_ne (0 : groupCohomology (Rep.res normalSubgroup.subtype trivialRepModThree) 1)
  exact ⟨ξ, hξ, fun hst ↦ hξ <| by
    have hmem : ξ ∈ stableSubmodule normalSubgroup trivialRepModThree 1 := hst
    rwa [stableSubmodule_normal_zmodThree_eq_bot, Submodule.mem_bot] at hmem⟩

/-- The reflection subgroup `C₂ ≤ C₃ ⋊ C₂` of index `3`, image of `SemidirectProduct.inr`. -/
abbrev reflSubgroup : Subgroup DihedralThree :=
  (SemidirectProduct.inr : Multiplicative (ZMod 2) →* DihedralThree).range

private lemma mem_reflSubgroup_iff {x : DihedralThree} : x ∈ reflSubgroup ↔ x.left = 1 :=
  ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun hx ↦ ⟨x.right, by ext <;> simp [hx]⟩⟩

private def reflSubgroupMulEquiv : reflSubgroup ≃* Multiplicative (ZMod 2) where
  toFun x := x.val.right
  invFun q := ⟨SemidirectProduct.inr q, q, rfl⟩
  left_inv x := Subtype.ext <| by have hx := mem_reflSubgroup_iff.1 x.property; ext <;> simp [hx]
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma card_reflSubgroup : Nat.card reflSubgroup = 2 := by
  rw [Nat.card_congr reflSubgroupMulEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- `reflSubgroup` is not normal in `DihedralThree`. -/
theorem not_normal_reflSubgroup : ¬ reflSubgroup.Normal := fun hN ↦ by
  let r : DihedralThree := SemidirectProduct.inr reflElem.right
  have hr : r ∈ reflSubgroup := ⟨reflElem.right, rfl⟩
  have hrot_inl : rotElem = SemidirectProduct.inl rotElem.left := by
    have hrr : rotElem.right = 1 := rotElem_mem_normalSubgroup; ext <;> simp [hrr]
  set l : DihedralThree := SemidirectProduct.inl reflElem.left
  have hlcomm : l * rotElem = rotElem * l := by
    rw [hrot_inl, ← map_mul, mul_comm reflElem.left, map_mul]
  have hr_conj : r⁻¹ * rotElem * r = rotElem⁻¹ := by
    have hdec : reflElem = l * r := by ext <;> simp [l, r]
    calc r⁻¹ * rotElem * r = r⁻¹ * l⁻¹ * (l * rotElem) * r := by group
      _ = (l * r)⁻¹ * rotElem * (l * r) := by rw [hlcomm]; group
      _ = rotElem⁻¹ := by rw [← hdec, reflElem_conj_rotElem]
  have hcN : rotElem * r⁻¹ * rotElem⁻¹ * r ∈ normalSubgroup := by
    have h1 := normalSubgroup.mul_mem rotElem_mem_normalSubgroup
      ((inferInstance : normalSubgroup.Normal).conj_mem rotElem⁻¹
        (normalSubgroup.inv_mem rotElem_mem_normalSubgroup) r⁻¹)
    rwa [inv_inv, ← mul_assoc, ← mul_assoc] at h1
  have hcR : rotElem * r⁻¹ * rotElem⁻¹ * r ∈ reflSubgroup :=
    reflSubgroup.mul_mem (hN.conj_mem r⁻¹ (reflSubgroup.inv_mem hr) rotElem) hr
  have hc1 : rotElem * r⁻¹ * rotElem⁻¹ * r = 1 := by
    ext <;> [exact mem_reflSubgroup_iff.1 hcR; exact hcN]
  have h2 : rotElem * (r⁻¹ * rotElem * r)⁻¹ = 1 := by
    rw [show (r⁻¹ * rotElem * r)⁻¹ = r⁻¹ * rotElem⁻¹ * r by group]; simpa [mul_assoc] using hc1
  have hgen : rotGen⁻¹ = rotGen :=
    Subtype.ext (hr_conj.symm.trans ((eq_inv_of_mul_eq_one_left h2).trans (inv_inv _)).symm)
  have ho2 : (2 : ℕ) • Additive.ofMul rotGen = 0 := Additive.toMul.injective <| by
    rw [toMul_nsmul, pow_two, toMul_ofMul, toMul_zero, ← inv_eq_iff_mul_eq_one, hgen]
  have ho3 : (3 : ℕ) • Additive.ofMul rotGen = 0 := normalAddEquiv.injective <| by
    rw [map_nsmul, map_zero, nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_mul]
  exact rotElem_ne_one (congrArg (fun u : normalSubgroup ↦ (u : DihedralThree))
    (Additive.ofMul.injective (by simpa [succ_nsmul] using congrArg₂ (· - ·) ho3 ho2)))

/-- Trivial `ZMod 2`-linear representation of `DihedralThree` on `ZMod 2`. -/
noncomputable abbrev trivialRepModTwo : Rep (ZMod 2) DihedralThree :=
  Rep.trivial (ZMod 2) DihedralThree (ZMod 2)

/-- On `DihedralThree` at `p = 2` for the non-normal reflection subgroup `reflSubgroup`, every
class in `H¹(reflSubgroup, ZMod 2)` is `DihedralThree`-stable (`stableSubmodule = ⊤`). -/
theorem stableSubmodule_reflSubgroup_zmodTwo_eq_top :
    stableSubmodule reflSubgroup trivialRepModTwo 1 = ⊤ := by
  rw [eq_top_iff]; intro ξ _ s
  have hp : (Nat.card reflSubgroup).Prime := by rw [card_reflSubgroup]; decide
  rcases TauCeti.mackeySubgroup_self_eq_bot_or_conj_smul_eq_self_of_prime_card hp s with
    hbot | hconj
  · let Hs := (TauCeti.mackeySubgroup s reflSubgroup reflSubgroup).subgroupOf reflSubgroup
    have hsub : Subsingleton Hs := by dsimp [Hs]; rw [hbot, Subgroup.bot_subgroupOf]; infer_instance
    exact (ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton
      (Rep.res Hs.subtype (Rep.res reflSubgroup.subtype trivialRepModTwo)) 0)).allEq _ _
  · have hs : s ∈ reflSubgroup := by
      let N : Subgroup DihedralThree := Subgroup.normalizer (reflSubgroup : Set DihedralThree)
      have hsN : s ∈ N := Subgroup.mem_normalizer_iff.2 fun h ↦
        ⟨fun hh ↦ hconj ▸ Subgroup.mem_pointwise_smul_iff_inv_smul_mem.2
          (by simpa [MulAut.smul_def, mul_assoc] using hh), fun hh ↦ by
          have hh' : s * h * s⁻¹ ∈ (MulAut.conj s • reflSubgroup : Subgroup DihedralThree) := by
            rwa [hconj]
          simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, mul_assoc]
            using hh'⟩
      have hidx : reflSubgroup.index = 3 := by
        let e : DihedralThree ≃ Multiplicative (ZMod 3) × Multiplicative (ZMod 2) :=
          ⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩, fun x ↦ by cases x; rfl,
            fun p ↦ by cases p; rfl⟩
        have h6 : Nat.card DihedralThree = 6 := by
          rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
            Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]
        have hm := reflSubgroup.index_mul_card; rw [h6, card_reflSubgroup] at hm; omega
      have hmul : reflSubgroup.relIndex N * N.index = 3 :=
        (Subgroup.relIndex_mul_index Subgroup.le_normalizer).trans hidx
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).1
          ⟨reflSubgroup.relIndex N, hmul.symm.trans (mul_comm _ _)⟩ with h1 | h3
      · exact (not_normal_reflSubgroup
          (Subgroup.normalizer_eq_top_iff.1 (Subgroup.index_eq_one.1 h1))).elim
      · rw [h3] at hmul
        exact (Subgroup.relIndex_eq_one.1 (by omega : reflSubgroup.relIndex N = 1)) hsN
    exact (mackeyConjRes_self_of_mem hs trivialRepModTwo 1) ▸ rfl

/-- `stableSubmodule reflSubgroup trivialRepModTwo 1` is nontrivial. -/
scoped instance instNontrivialStableSubmoduleReflSubgroupModTwo :
    Nontrivial (stableSubmodule reflSubgroup trivialRepModTwo 1) :=
  let eqv := h1TrivEquivZMod 2 reflSubgroupMulEquiv.toAdditive
  ⟨⟨eqv.symm 1, stableSubmodule_reflSubgroup_zmodTwo_eq_top.symm ▸ Submodule.mem_top⟩, 0,
    fun h ↦ by have h1 := congrArg eqv (congrArg Subtype.val h); simp at h1⟩

/-- Positive separation witness on `DihedralThree` at `p = 2`: on the non-normal reflection
subgroup `reflSubgroup ≤ DihedralThree`, there exists a nonzero `DihedralThree`-stable class in
`H¹(reflSubgroup, ZMod 2)`. -/
theorem exists_ne_zero_isStableElement_reflSubgroup_zmodTwo :
    ¬ reflSubgroup.Normal ∧
      ∃ ξ : groupCohomology (Rep.res reflSubgroup.subtype trivialRepModTwo) 1,
        ξ ≠ 0 ∧ IsStableElement reflSubgroup trivialRepModTwo 1 ξ := by
  obtain ⟨⟨ξ, hξ_mem⟩, hne⟩ := exists_ne (0 : stableSubmodule reflSubgroup trivialRepModTwo 1)
  exact ⟨not_normal_reflSubgroup, ξ, fun h0 ↦ hne (Subtype.ext h0), hξ_mem⟩

end DihedralThree

end groupCohomology

end
