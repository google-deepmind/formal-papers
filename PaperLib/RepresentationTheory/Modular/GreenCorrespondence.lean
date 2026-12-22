module

public import PaperLib.RepresentationTheory.Modular.GreenSource

import Mathlib.Algebra.Field.ZMod
import TauCeti.CategoryTheory.Preadditive.Projective.Basic
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Green's Correspondence and Trivial-Intersection Specializations

This module formalizes the Green correspondence relation `Rep.IsGreenCorrespondent Q N U W`
between representations of a group $G$ and of an overgroup $N \ge N_G(Q)$, proving backward
induction ($\mathrm{Ind}_N^G W \cong U \oplus X$), forward restriction ($\mathrm{Res}_N^G U \cong W
\oplus Y$), summand duality between restriction and induction retracts, left and right uniqueness up
to isomorphism, trivial-intersection projective-complement and projective-free specializations
(including normal-Sylow trivial intersection), and concrete $\mathfrak{S}_3$ positive and negative
witnesses over $\mathbb{F}_2$.

## Main declarations

- `Rep.IsGreenCorrespondent`: the Green correspondence relation with respect to $(G, Q, N)$.
- `Rep.isGreenVertex_of_isRelProjective_of_retract_res`: Green vertex recognition from a restricted
  retract with Green vertex $Q_N$.
- `Rep.exists_greenCorrespondent_ind`, `Rep.exists_greenCorrespondent_res`: backward induction and
  forward restriction splittings with off-diagonal Green vertex bounds.
- `Rep.isGreenCorrespondent_iff_nonempty_retract_ind`,
  `Rep.IsGreenCorrespondent.nonempty_iso_right`, `Rep.IsGreenCorrespondent.nonempty_iso_left`:
  summand duality and left/right isomorphism uniqueness of Green correspondents.
- `Rep.exists_greenCorrespondent_ind_projective_of_ti`,
  `Rep.exists_greenCorrespondent_res_projective_of_ti`,
  `Rep.exists_greenCorrespondent_res_projective_of_ti_of_normal_sylow`: trivial-intersection
  projective-complement and projective-free specializations.
- `Rep.isGreenCorrespondent_permFinThree_zmod_two`,
  `Rep.not_isGreenCorrespondent_permFinThree_leftRegular_zmod_two`: concrete $\mathfrak{S}_3$
  witnesses over `ZMod 2`.

## References

* Morton E. Harris, *A Classification of the Isomorphism Types of Indecomposable and Simple
  Modules that Refines the Green Theory in Finite Group Modular Representation Theory*,
  arXiv:2501.17197 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra Pointwise

namespace Rep
universe u
noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section GreenCorrespondentDefs
variable {k G : Type u} [CommRing k] [Group G]

/-- `U : Rep k G` and `W : Rep k N` are **Green correspondents** with respect to `(G, Q, N)` if
`U.IsGreenVertex Q`, `W.IsGreenVertex (Q.subgroupOf N)`, and `W` is a retract of
`Rep.res N.subtype U`. -/
def IsGreenCorrespondent (Q N : Subgroup G) (U : Rep.{u} k G) (W : Rep.{u} k N) : Prop :=
  U.IsGreenVertex Q ∧ W.IsGreenVertex (Q.subgroupOf N) ∧ Nonempty (Retract W (Rep.res N.subtype U))

theorem isGreenCorrespondent_def (Q N : Subgroup G) (U : Rep.{u} k G) (W : Rep.{u} k N) :
    IsGreenCorrespondent Q N U W =
      (U.IsGreenVertex Q ∧ W.IsGreenVertex (Q.subgroupOf N) ∧
        Nonempty (Retract W (Rep.res N.subtype U))) := rfl

@[simp, grind =] theorem isGreenCorrespondent_iff {Q N : Subgroup G} {U : Rep.{u} k G}
    {W : Rep.{u} k N} : IsGreenCorrespondent Q N U W ↔
      U.IsGreenVertex Q ∧ W.IsGreenVertex (Q.subgroupOf N) ∧
        Nonempty (Retract W (Rep.res N.subtype U)) := Iff.rfl

/-- Left vertex projection from `Rep.IsGreenCorrespondent`. -/
theorem IsGreenCorrespondent.isGreenVertex_left {Q N : Subgroup G} {U : Rep.{u} k G}
    {W : Rep.{u} k N} (h : IsGreenCorrespondent Q N U W) : U.IsGreenVertex Q := h.1

/-- Right vertex projection from `Rep.IsGreenCorrespondent`. -/
theorem IsGreenCorrespondent.isGreenVertex_right {Q N : Subgroup G} {U : Rep.{u} k G}
    {W : Rep.{u} k N} (h : IsGreenCorrespondent Q N U W) : W.IsGreenVertex (Q.subgroupOf N) := h.2.1

/-- Restriction retract projection from `Rep.IsGreenCorrespondent`. -/
theorem IsGreenCorrespondent.nonempty_retract_res {Q N : Subgroup G} {U : Rep.{u} k G}
    {W : Rep.{u} k N} (h : IsGreenCorrespondent Q N U W) :
    Nonempty (Retract W (Rep.res N.subtype U)) := h.2.2

/-- Transport of `Rep.IsGreenCorrespondent` along isomorphisms of `U` and `W`. -/
theorem IsGreenCorrespondent.of_iso {Q N : Subgroup G} {U U' : Rep.{u} k G} {W W' : Rep.{u} k N}
    (eU : U ≅ U') (eW : W ≅ W') (h : IsGreenCorrespondent Q N U W) :
    IsGreenCorrespondent Q N U' W' :=
  let ⟨r⟩ := h.2.2
  ⟨h.1.of_iso eU, h.2.1.of_iso eW, ⟨(Retract.ofIso eW.symm).trans
    (r.trans (Retract.ofIso ((Rep.resFunctor N.subtype).mapIso eU)))⟩⟩

/-- Isomorphism invariance of `Rep.IsGreenCorrespondent`. -/
theorem isGreenCorrespondent_congr {Q N : Subgroup G} {U U' : Rep.{u} k G} {W W' : Rep.{u} k N}
    (eU : U ≅ U') (eW : W ≅ W') :
    IsGreenCorrespondent Q N U W ↔ IsGreenCorrespondent Q N U' W' :=
  ⟨fun h ↦ h.of_iso eU eW, fun h ↦ h.of_iso eU.symm eW.symm⟩

end GreenCorrespondentDefs

section GreenCorrespondence
variable {k G : Type u} [Field k] [Group G] [Finite G]

private lemma nonempty_iso_left_of_retract_biprod {H₀ : Type u} [Group H₀]
    {M U X A : Rep.{u} k H₀} [Module.Finite k X] [Module.Finite k A]
    (hU : Indecomposable U) (hA : Indecomposable A) (e : M ≅ U ⊞ X) (r : Retract A M)
    (hno : ∀ B : Rep.{u} k H₀, Indecomposable B → Nonempty (Retract B X) →
      Nonempty (A ≅ B) → False) : Nonempty (A ≅ U) := by
  have := (Rep.indecomposable_iff_isLocalRing_end_of_field A).mp hA
  obtain ⟨n, B, hB_ind, _, _, ⟨eX⟩⟩ := exists_indecomposable_iso_biproduct_of_field X
  let fam : Option (Fin n) → Rep.{u} k H₀ := Option.elim' U B
  let eTot := e ≪≫ biprod.mapIso (Iso.refl U) eX ≪≫ (TauCeti.biproductOptionIso fam).symm
  obtain ⟨j, ⟨rj⟩⟩ := exists_retract_of_retract_biproduct (r.trans (Retract.ofIso eTot))
  cases j with
  | none => exact nonempty_iso_of_retract_indecomposable hA hU rj
  | some i =>
    exact (hno (B i) (hB_ind i)
      ⟨⟨biproduct.ι B i ≫ eX.inv, eX.hom ≫ biproduct.π B i, by simp⟩⟩
      (nonempty_iso_of_retract_indecomposable hA (hB_ind i) rj)).elim

private lemma card_le_of_retract_res {P Q N : Subgroup G} (hQleN : Q ≤ N)
    {U : Rep.{u} k G} {W : Rep.{u} k N} [Module.Finite k W]
    (hU : U.IsRelProjective P) (hW : W.IsGreenVertex (Q.subgroupOf N))
    (r : Retract W (Rep.res N.subtype U)) : Nat.card Q ≤ Nat.card P := by
  have := (Rep.indecomposable_iff_isLocalRing_end_of_field W).mp hW.indecomposable
  obtain ⟨σU, hσU⟩ := Rep.isRelProjective_iff.mp hU
  let rRes := (⟨σU, (Rep.indResAdjunction k P.subtype).counit.app U, hσU⟩ :
    Retract U _).map (Rep.resFunctor N.subtype)
  let eMack := Rep.mackeyDecomposition (H := P) (K := N) (Rep.res P.subtype U) ≪≫
    directSumIsoBiproduct (fun d : DoubleCoset.Quotient (N : Set G) (P : Set G) ↦
      Rep.mackeySummand P N d.out (Rep.res P.subtype U))
  obtain ⟨d, ⟨rWd⟩⟩ := exists_retract_of_retract_biproduct
    ((r.trans rRes).trans (Retract.ofIso eMack))
  have hW_rel := (isRelProjective_mackeySummand P N d.out (Rep.res P.subtype U)).of_retract
    rWd.i rWd.r rWd.retract
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQleN).toEquiv]
  exact Subgroup.card_le_of_isSubconjugate_inf_conj_smul_subgroupOf
    (hW.isSubconjugate_of_isRelProjective_of_field hW_rel)

/-- **Green vertex recognition from a restricted retract**: if `Q ≤ N`, `U : Rep k G` is
indecomposable and relatively `Q`-projective, `W : Rep k N` is finite-dimensional with Green vertex
`Q.subgroupOf N`, and `W` is a retract of `Rep.res N.subtype U`, then `U.IsGreenVertex Q`. -/
theorem isGreenVertex_of_isRelProjective_of_retract_res {Q N : Subgroup G} (hQleN : Q ≤ N)
    {U : Rep.{u} k G} {W : Rep.{u} k N} [Module.Finite k W]
    (hU_ind : Indecomposable U) (hU_rel : U.IsRelProjective Q)
    (hW : W.IsGreenVertex (Q.subgroupOf N)) (hr : Nonempty (Retract W (Rep.res N.subtype U))) :
    U.IsGreenVertex Q :=
  let ⟨r⟩ := hr
  ⟨hU_ind, ⟨hU_rel, fun _ hP hPQ ↦
    (Subgroup.eq_of_le_of_card_ge hPQ (card_le_of_retract_res hQleN hP hW r)).ge⟩⟩

private lemma exists_notMem_le_inf_conj_smul_of_retract_mackeyOffDiag {P Q N : Subgroup G}
    (hQleN : Q ≤ N) (hPQ : P ≤ Q) {U : Rep.{u} k G} [Module.Finite k U]
    {W : Rep.{u} k N} [Module.Finite k W] (hP : U.IsGreenVertex P)
    (hW : W.IsRelProjective (Q.subgroupOf N))
    (rUN : Retract (Rep.res N.subtype U) (mackeyOffDiag N N W)) :
    ∃ g : G, g ∉ N ∧ P ≤ Q ⊓ MulAut.conj g • Q := by
  have hPN : P ≤ N := hPQ.trans hQleN
  obtain ⟨S, _, ⟨rSU⟩, hS_src⟩ := Rep.exists_isGreenSource hP
  obtain ⟨rUS⟩ := hS_src.nonempty_retract_ind
  let ePN : P.subgroupOf N ≃* P := Subgroup.subgroupOfEquivOfLe hPN
  let S' : Rep.{u} k (P.subgroupOf N) := Rep.res ePN.toMonoidHom S
  have hS'_ind : Indecomposable S' := by
    let E := MulEquiv.resFunctorEquiv (k := k) ePN
    have h1 := E.functor.indecomposable_obj_of_map_bijective hS_src.indecomposable_source
      (E.fullyFaithfulFunctor.map_bijective _ _)
    rwa [MulEquiv.resFunctorEquiv_functor] at h1
  have : Module.Finite k S' := inferInstanceAs (Module.Finite k S.V)
  have := (Rep.indecomposable_iff_isLocalRing_end_of_field S').mp hS'_ind
  have : Module.Finite k (Rep.res N.subtype U) := inferInstanceAs (Module.Finite k U.V)
  obtain ⟨m, L, hL_ind, _, _, ⟨eResU⟩⟩ :=
    exists_indecomposable_iso_biproduct_of_field (Rep.res N.subtype U)
  have hcomp_PN : N.subtype.comp (P.subgroupOf N).subtype = P.subtype.comp ePN.toMonoidHom :=
    MonoidHom.ext fun _ ↦ rfl
  let eIterRes := (TauCeti.Rep.resFunctorCompIso ePN.toMonoidHom P.subtype).app U ≪≫
    eqToIso (congrArg (fun φ ↦ Rep.res φ U) hcomp_PN.symm) ≪≫
    ((TauCeti.Rep.resFunctorCompIso (P.subgroupOf N).subtype N.subtype).symm).app U
  let FN := Rep.resFunctor.{u} (k := k) (P.subgroupOf N).subtype
  have : PreservesBiproductsOfShape (Fin m) FN := inferInstance
  obtain ⟨j, ⟨rS'Lj⟩⟩ := exists_retract_of_retract_biproduct
    ((rSU.map (Rep.resFunctor ePN.toMonoidHom)).trans
      (Retract.ofIso (eIterRes ≪≫ FN.mapIso eResU ≪≫ FN.mapBiproduct L)))
  obtain ⟨g₀, hg₀_not, hLj_rel, _⟩ := exists_notMem_isSubconjugate_of_retract_mackeyOffDiag
    hQleN hW (hL_ind j)
    ⟨(⟨biproduct.ι L j ≫ eResU.inv, eResU.hom ≫ biproduct.π L j, by simp⟩ :
      Retract (L j) _).trans rUN⟩
  let H₀ : Subgroup N := (N ⊓ MulAut.conj g₀ • Q).subgroupOf N
  obtain ⟨σLj, hσLj⟩ := Rep.isRelProjective_iff.mp hLj_rel
  let eMackN :=
    Rep.mackeyDecomposition (H := H₀) (K := P.subgroupOf N) (Rep.res H₀.subtype (L j)) ≪≫
      directSumIsoBiproduct (fun d : DoubleCoset.Quotient (P.subgroupOf N : Set N) (H₀ : Set N) ↦
        Rep.mackeySummand H₀ (P.subgroupOf N) d.out (Rep.res H₀.subtype (L j)))
  obtain ⟨dN, ⟨rS'dN⟩⟩ := exists_retract_of_retract_biproduct
    ((rS'Lj.trans ((⟨σLj, (Rep.indResAdjunction k H₀.subtype).counit.app (L j), hσLj⟩ :
      Retract (L j) _).map FN)).trans (Retract.ofIso eMackN))
  let n₀ : N := dN.out
  let K_PN := (P.subgroupOf N ⊓ MulAut.conj n₀ • H₀).subgroupOf (P.subgroupOf N)
  have hS'_rel : S'.IsRelProjective K_PN :=
    (isRelProjective_mackeySummand H₀ (P.subgroupOf N) n₀ (Rep.res H₀.subtype (L j))).of_retract
      rS'dN.i rS'dN.r rS'dN.retract
  have hIndN_rel := hS'_rel.ind_map_subtype.ind_map_subtype
  let eIndP : Rep.ind N.subtype (Rep.ind (P.subgroupOf N).subtype S') ≅ Rep.ind P.subtype S :=
    (TauCeti.Rep.indFunctorSubgroupOfIso hPN).app S' ≪≫
      (Rep.indFunctor k P.subtype).mapIso
        ((TauCeti.Rep.resFunctorCompIso ePN.symm.toMonoidHom ePN.toMonoidHom).app S ≪≫
          eqToIso (congrArg (fun φ ↦ Rep.res φ S)
            (MonoidHom.ext fun _ ↦ Subtype.ext rfl :
              ePN.toMonoidHom.comp ePN.symm.toMonoidHom = MonoidHom.id P)))
  have hU_rel := (hIndN_rel.of_iso eIndP).of_retract rUS.i rUS.r rUS.retract
  have hsub_le_P : (K_PN.map (P.subgroupOf N).subtype).map N.subtype ≤ P := by
    rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩; exact Subgroup.mem_subgroupOf.mp y.property
  have heq_P := hP.eq_of_le_of_isRelProjective hsub_le_P hU_rel
  refine ⟨(n₀ : G) * g₀, fun hmem ↦ hg₀_not ?_, fun x hxP ↦ Subgroup.mem_inf.mpr ⟨hPQ hxP, ?_⟩⟩
  · exact (by group : g₀ = (n₀ : G)⁻¹ * ((n₀ : G) * g₀)) ▸ N.mul_mem (N.inv_mem n₀.property) hmem
  · obtain ⟨_, ⟨y, hyK, rfl⟩, rfl⟩ := heq_P.symm ▸ hxP
    have hy_conj := (TauCeti.mem_conj_smul n₀ H₀ y.val).mp (Subgroup.mem_subgroupOf.mp hyK).2
    have hy_g0 := (TauCeti.mem_conj_smul g₀ Q _).mp (Subgroup.mem_subgroupOf.mp hy_conj).2
    exact (TauCeti.mem_conj_smul ((n₀ : G) * g₀) Q _).mpr (by simpa [mul_assoc] using hy_g0)

/-- **Green's correspondence (backward induction)**: if `N_G(Q) ≤ N` and `W : Rep k N` is
finite-dimensional with Green vertex `Q.subgroupOf N`, then `Rep.ind N.subtype W ≅ U ⊞ X` where `U`
and `W` are Green correspondents and every indecomposable retract of `X` has Green vertex
`G`-subconjugate to `Q ⊓ g • Q` for some `g ∉ N` (hence of cardinality `< Nat.card Q`). -/
theorem exists_greenCorrespondent_ind {Q N : Subgroup G}
    (hQN : Subgroup.normalizer (Q : Set G) ≤ N) {W : Rep.{u} k N} [Module.Finite k W]
    (hW : W.IsGreenVertex (Q.subgroupOf N)) :
    ∃ U X : Rep.{u} k G, Module.Finite k U ∧ Module.Finite k X ∧
      Nonempty (Rep.ind N.subtype W ≅ U ⊞ X) ∧ IsGreenCorrespondent Q N U W ∧
      ∀ L : Rep.{u} k G, Indecomposable L → Nonempty (Retract L X) →
        ∃ P_L : Subgroup G, L.IsGreenVertex P_L ∧
          (∃ g : G, g ∉ N ∧ Subgroup.IsSubconjugate P_L (Q ⊓ MulAut.conj g • Q)) ∧
          Nat.card P_L < Nat.card Q := by
  have hQleN : Q ≤ N := Subgroup.le_of_normalizer_le hQN
  have := (Rep.indecomposable_iff_isLocalRing_end_of_field W).mp hW.indecomposable
  have : Module.Finite k (Rep.ind N.subtype W) := TauCeti.Rep.finiteDimensional_ind W
  obtain ⟨m, U_fam, hU_ind, hU_fin, _, ⟨eIndW⟩⟩ :=
    exists_indecomposable_iso_biproduct_of_field (Rep.ind N.subtype W)
  have hIndW_relQ : (Rep.ind N.subtype W).IsRelProjective Q := by
    have h1 := hW.isRelProjective.ind_map_subtype
    rwa [Subgroup.map_subgroupOf_eq_of_le hQleN] at h1
  have hU_relQ (i : Fin m) : (U_fam i).IsRelProjective Q :=
    (hIndW_relQ.of_iso eIndW).of_retract (biproduct.ι U_fam i) (biproduct.π U_fam i) (by simp)
  let FR := Rep.resFunctor.{u} (k := k) N.subtype
  have : PreservesBiproductsOfShape (Fin m) FR := inferInstance
  let eResAll := (resIndSelfMackeyOffDiagIso N W).symm ≪≫ FR.mapIso eIndW ≪≫ FR.mapBiproduct U_fam
  obtain ⟨i₀, ⟨rW_i₀⟩⟩ := exists_retract_of_retract_biproduct
    ((⟨biprod.inl, biprod.fst, by simp⟩ : Retract W _).trans (Retract.ofIso eResAll))
  have hUi₀_vtx :=
    isGreenVertex_of_isRelProjective_of_retract_res hQleN (hU_ind i₀) (hU_relQ i₀) hW ⟨rW_i₀⟩
  let X : Rep.{u} k G := biproduct (Subtype.restrict (· ≠ i₀) U_fam)
  let eSplitG : Rep.ind N.subtype W ≅ U_fam i₀ ⊞ X :=
    eIndW ≪≫ TauCeti.biproductSubtypeNeIso U_fam i₀
  have hX_fin : Module.Finite k X := module_finite_of_retract
    ((⟨biprod.inr, biprod.snd, by simp⟩ : Retract X _).trans (Retract.ofIso eSplitG.symm))
  let _ := rW_i₀.instIsSplitMonoI
  let Z₀ := cokernel rW_i₀.i
  let eSplitUi₀ : FR.obj (U_fam i₀) ≅ W ⊞ Z₀ := biprod.uniqueUpToIso _ _
    (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel rW_i₀.i))
  have : PreservesBinaryBiproducts FR := preservesBinaryBiproducts_of_preservesBiproducts FR
  let eResBip : W ⊞ (Z₀ ⊞ FR.obj X) ≅ W ⊞ mackeyOffDiag N N W :=
    (biprod.associator W Z₀ (FR.obj X)).symm ≪≫
      biprod.mapIso eSplitUi₀.symm (Iso.refl (FR.obj X)) ≪≫
      (FR.mapBiprod (U_fam i₀) X).symm ≪≫ FR.mapIso eSplitG.symm ≪≫ resIndSelfMackeyOffDiagIso N W
  obtain ⟨eOffX⟩ := nonempty_iso_right_of_biprod_iso eResBip
  have rResX_off : Retract (FR.obj X) (mackeyOffDiag N N W) :=
    (⟨biprod.inr, biprod.snd, by simp⟩ : Retract (FR.obj X) _).trans (Retract.ofIso eOffX)
  refine ⟨U_fam i₀, X, hU_fin i₀, hX_fin, ⟨eSplitG⟩,
    isGreenCorrespondent_iff.mpr ⟨hUi₀_vtx, hW, ⟨rW_i₀⟩⟩, fun L hL_ind ⟨rLX⟩ ↦ ?_⟩
  have : Module.Finite k L := module_finite_of_retract rLX
  have := (Rep.indecomposable_iff_isLocalRing_end_of_field L).mp hL_ind
  obtain ⟨j, ⟨rLj⟩⟩ := exists_retract_of_retract_biproduct rLX
  obtain ⟨eLUj⟩ := nonempty_iso_of_retract_indecomposable hL_ind (hU_ind j.val) rLj
  obtain ⟨P_j, hPj_le, hPj_vtx⟩ := Rep.exists_isGreenVertex_le Q (hU_ind j.val) (hU_relQ j.val)
  have rResUj_X : Retract (FR.obj (U_fam j.val)) (FR.obj X) :=
    { i := FR.map (biproduct.ι (Subtype.restrict (· ≠ i₀) U_fam) j)
      r := FR.map (biproduct.π (Subtype.restrict (· ≠ i₀) U_fam) j)
      retract := by rw [← FR.map_comp, biproduct.ι_π_self]; exact FR.map_id (U_fam j.val) }
  obtain ⟨g, hg_not, hPj_inf⟩ := exists_notMem_le_inf_conj_smul_of_retract_mackeyOffDiag
    hQleN hPj_le hPj_vtx hW.isRelProjective (rResUj_X.trans rResX_off)
  have hsub_Pj : Subgroup.IsSubconjugate P_j (Q ⊓ MulAut.conj g • Q) :=
    Subgroup.isSubconjugate_iff.mpr ⟨1, by simpa using hPj_inf⟩
  exact ⟨P_j, hPj_vtx.of_iso eLUj.symm, ⟨g, hg_not, hsub_Pj⟩,
    (Subgroup.isStrictSubconjugate_of_isSubconjugate_inf_conj_smul hQN hg_not hsub_Pj).card_lt⟩

/-- **Green's correspondence (forward restriction)**: if `N_G(Q) ≤ N` and `U : Rep k G` is
finite-dimensional with Green vertex `Q`, then `Rep.res N.subtype U ≅ W ⊞ Y` where `U` and `W` are
Green correspondents, `U` is a retract of `Rep.ind N.subtype W`, and every indecomposable retract of
`Y` has Green vertex in `N` that is `N`-subconjugate to `(N ⊓ g • Q).subgroupOf N` for some `g ∉ N`
(hence never `N`-conjugate to `Q.subgroupOf N`). -/
theorem exists_greenCorrespondent_res {Q N : Subgroup G}
    (hQN : Subgroup.normalizer (Q : Set G) ≤ N) {U : Rep.{u} k G} [Module.Finite k U]
    (hU : U.IsGreenVertex Q) :
    ∃ W Y : Rep.{u} k N, Module.Finite k W ∧ Module.Finite k Y ∧
      Nonempty (Rep.res N.subtype U ≅ W ⊞ Y) ∧ IsGreenCorrespondent Q N U W ∧
      Nonempty (Retract U (Rep.ind N.subtype W)) ∧
      ∀ L : Rep.{u} k N, Indecomposable L → Nonempty (Retract L Y) →
        ∃ P_L : Subgroup N, L.IsGreenVertex P_L ∧
          (∃ g : G, g ∉ N ∧ Subgroup.IsSubconjugate P_L ((N ⊓ MulAut.conj g • Q).subgroupOf N)) ∧
          ¬ Subgroup.IsConjugate P_L (Q.subgroupOf N) := by
  have hQleN : Q ≤ N := Subgroup.le_of_normalizer_le hQN
  have := (Rep.indecomposable_iff_isLocalRing_end_of_field U).mp hU.indecomposable
  let eQN : Q.subgroupOf N ≃* Q := Subgroup.subgroupOfEquivOfLe hQleN
  let U_QN : Rep.{u} k (Q.subgroupOf N) := Rep.res eQN.toMonoidHom (Rep.res Q.subtype U)
  have : Module.Finite k U_QN := inferInstanceAs (Module.Finite k U.V)
  let M_N : Rep.{u} k N := Rep.ind (Q.subgroupOf N).subtype U_QN
  have : Module.Finite k M_N := TauCeti.Rep.finiteDimensional_ind U_QN
  have hcomp_QN : eQN.toMonoidHom.comp eQN.symm.toMonoidHom = MonoidHom.id Q :=
    MonoidHom.ext fun _ ↦ Subtype.ext rfl
  let eStages : Rep.ind N.subtype M_N ≅ Rep.ind Q.subtype (Rep.res Q.subtype U) :=
    (TauCeti.Rep.indFunctorSubgroupOfIso hQleN).app U_QN ≪≫
      (Rep.indFunctor k Q.subtype).mapIso
        ((TauCeti.Rep.resFunctorCompIso eQN.symm.toMonoidHom eQN.toMonoidHom).app
          (Rep.res Q.subtype U) ≪≫
          eqToIso (congrArg (fun φ ↦ Rep.res φ (Rep.res Q.subtype U)) hcomp_QN))
  obtain ⟨σU, hσU⟩ := Rep.isRelProjective_iff.mp hU.isRelProjective
  obtain ⟨m, W_fam, hW_ind, hW_fin, _, ⟨eMN⟩⟩ := exists_indecomposable_iso_biproduct_of_field M_N
  let FG := Rep.indFunctor.{u} k N.subtype
  have : PreservesBiproductsOfShape (Fin m) FG := inferInstance
  obtain ⟨i₀, ⟨rU_Wi₀⟩⟩ := exists_retract_of_retract_biproduct
    ((⟨σU, (Rep.indResAdjunction k Q.subtype).counit.app U, hσU⟩ : Retract U _).trans
      (Retract.ofIso (eStages.symm ≪≫ FG.mapIso eMN ≪≫ FG.mapBiproduct W_fam)))
  let W : Rep.{u} k N := W_fam i₀
  have : Module.Finite k W := hW_fin i₀
  have hW_relQN : W.IsRelProjective (Q.subgroupOf N) :=
    ((Rep.isRelProjective_ind (Q.subgroupOf N) U_QN).of_iso eMN).of_retract
      (biproduct.ι W_fam i₀) (biproduct.π W_fam i₀) (biproduct.ι_π_self W_fam i₀)
  obtain ⟨R₀, hR₀_le, hW_vtxR₀⟩ :=
    Rep.exists_isGreenVertex_le (Q.subgroupOf N) (hW_ind i₀) hW_relQN
  have hU_rel_map := hW_vtxR₀.isRelProjective.ind_map_subtype.of_retract
    rU_Wi₀.i rU_Wi₀.r rU_Wi₀.retract
  have hmap_le_Q : R₀.map N.subtype ≤ Q := by
    rintro _ ⟨r, hr, rfl⟩; exact Subgroup.mem_subgroupOf.mp (hR₀_le hr)
  have hmap_eq_Q := hU.eq_of_le_of_isRelProjective hmap_le_Q hU_rel_map
  have hR₀_eq_QN : R₀ = Q.subgroupOf N := le_antisymm hR₀_le fun x hx ↦ by
    obtain ⟨r, hr, hrx⟩ := hmap_eq_Q.symm ▸ (Subgroup.mem_subgroupOf.mp hx : (x : G) ∈ Q)
    exact N.subtype_injective hrx ▸ hr
  obtain ⟨U₀, X₀, _, hX₀_fin, ⟨eIndW⟩, hCorr₀, hX₀_vtx⟩ :=
    exists_greenCorrespondent_ind hQN (hR₀_eq_QN ▸ hW_vtxR₀)
  obtain ⟨eUU₀⟩ := nonempty_iso_left_of_retract_biprod hCorr₀.isGreenVertex_left.indecomposable
    hU.indecomposable eIndW rU_Wi₀ fun B hB_ind hBX ⟨eUB⟩ ↦ by
      obtain ⟨P_B, hPB_vtx, _, hPB_lt⟩ := hX₀_vtx B hB_ind hBX
      exact hPB_lt.ne (hU.isConjugate_of_field (hPB_vtx.of_iso eUB.symm)).card_eq.symm
  have hCorr : IsGreenCorrespondent Q N U W := hCorr₀.of_iso eUU₀.symm (Iso.refl W)
  obtain ⟨rW_U⟩ := hCorr.nonempty_retract_res
  let FR := Rep.resFunctor.{u} (k := k) N.subtype
  let _ := rW_U.instIsSplitMonoI
  let Y := cokernel rW_U.i
  let eSplitU : FR.obj U ≅ W ⊞ Y := biprod.uniqueUpToIso _ _
    (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel rW_U.i))
  have : Module.Finite k (FR.obj U) := inferInstanceAs (Module.Finite k U.V)
  have hY_fin : Module.Finite k Y :=
    module_finite_of_retract ⟨biprod.inr ≫ eSplitU.inv, eSplitU.hom ≫ biprod.snd, by simp⟩
  have : PreservesBinaryBiproducts FR := preservesBinaryBiproducts_of_preservesBiproducts FR
  let eIndU₀X₀ : FR.obj (Rep.ind N.subtype W) ≅ (W ⊞ Y) ⊞ FR.obj X₀ :=
    FR.mapIso eIndW ≪≫ FR.mapBiprod U₀ X₀ ≪≫
      biprod.mapIso (FR.mapIso eUU₀.symm ≪≫ eSplitU) (Iso.refl (FR.obj X₀))
  let eResBip : W ⊞ (Y ⊞ FR.obj X₀) ≅ W ⊞ mackeyOffDiag N N W :=
    (biprod.associator W Y (FR.obj X₀)).symm ≪≫ eIndU₀X₀.symm ≪≫ resIndSelfMackeyOffDiagIso N W
  obtain ⟨eYOff⟩ := nonempty_iso_right_of_biprod_iso eResBip
  have rY_off := (⟨biprod.inl, biprod.fst, by simp⟩ : Retract Y _).trans (Retract.ofIso eYOff)
  refine ⟨W, Y, hW_fin i₀, hY_fin, ⟨eSplitU⟩, hCorr, ⟨rU_Wi₀⟩, fun L hL_ind ⟨rLY⟩ ↦ ?_⟩
  obtain ⟨g, hg_not, _, P_L, hPL_vtx, hPL_sub⟩ :=
    exists_notMem_isSubconjugate_of_retract_mackeyOffDiag hQleN hW_relQN
      hL_ind ⟨rLY.trans rY_off⟩
  exact ⟨P_L, hPL_vtx, ⟨g, hg_not, hPL_sub⟩,
    Subgroup.not_isConjugate_subgroupOf_of_notMem hQN hg_not hPL_sub⟩

/-- **Right uniqueness of Green correspondents**: if `(U, W₁)` and `(U, W₂)` are Green
correspondents with `U` finite-dimensional under `N_G(Q) ≤ N`, then `Nonempty (W₁ ≅ W₂)`. -/
theorem IsGreenCorrespondent.nonempty_iso_right {Q N : Subgroup G}
    (hQN : Subgroup.normalizer (Q : Set G) ≤ N) {U : Rep.{u} k G} [Module.Finite k U]
    {W₁ W₂ : Rep.{u} k N} (h₁ : IsGreenCorrespondent Q N U W₁)
    (h₂ : IsGreenCorrespondent Q N U W₂) : Nonempty (W₁ ≅ W₂) := by
  obtain ⟨W₀, Y₀, _, hY₀_fin, ⟨eRes⟩, hCorr₀, _, hY₀_vtx⟩ :=
    exists_greenCorrespondent_res hQN h₁.isGreenVertex_left
  have compare (W : Rep.{u} k N) (hW : IsGreenCorrespondent Q N U W) : Nonempty (W ≅ W₀) := by
    obtain ⟨rWU⟩ := hW.nonempty_retract_res
    have : Module.Finite k W := module_finite_of_retract rWU
    exact nonempty_iso_left_of_retract_biprod hCorr₀.isGreenVertex_right.indecomposable
      hW.isGreenVertex_right.indecomposable eRes rWU fun B hB_ind ⟨rBY⟩ ⟨eWB⟩ ↦ by
        have : Module.Finite k B := module_finite_of_retract rBY
        obtain ⟨P_B, hPB_vtx, _, hPB_nc⟩ := hY₀_vtx B hB_ind ⟨rBY⟩
        exact hPB_nc (hPB_vtx.isConjugate_of_field (hW.isGreenVertex_right.of_iso eWB))
  obtain ⟨e1⟩ := compare W₁ h₁
  obtain ⟨e2⟩ := compare W₂ h₂
  exact ⟨e1 ≪≫ e2.symm⟩

/-- Every Green correspondent `(U, W)` with `U` finite-dimensional under `N_G(Q) ≤ N` satisfies
`Nonempty (Retract U (Rep.ind N.subtype W))`. -/
theorem IsGreenCorrespondent.nonempty_retract_ind {Q N : Subgroup G}
    (hQN : Subgroup.normalizer (Q : Set G) ≤ N) {U : Rep.{u} k G} [Module.Finite k U]
    {W : Rep.{u} k N} (h : IsGreenCorrespondent Q N U W) :
    Nonempty (Retract U (Rep.ind N.subtype W)) := by
  obtain ⟨W₀, _, _, _, _, hCorr₀, ⟨rU_W₀⟩, _⟩ :=
    exists_greenCorrespondent_res hQN h.isGreenVertex_left
  obtain ⟨eWW₀⟩ := h.nonempty_iso_right hQN hCorr₀
  exact ⟨rU_W₀.trans (Retract.ofIso ((Rep.indFunctor k N.subtype).mapIso eWW₀.symm))⟩

/-- **Green's correspondence (summand duality)**: for finite-dimensional `U : Rep k G` with Green
vertex `Q` and `W : Rep k N` with Green vertex `Q.subgroupOf N` under `N_G(Q) ≤ N`, `W` is a
retract of `Rep.res N.subtype U` if and only if `U` is a retract of `Rep.ind N.subtype W`. -/
theorem isGreenCorrespondent_iff_nonempty_retract_ind {Q N : Subgroup G}
    (hQN : Subgroup.normalizer (Q : Set G) ≤ N) {U : Rep.{u} k G} [Module.Finite k U]
    {W : Rep.{u} k N} [Module.Finite k W] (hU : U.IsGreenVertex Q)
    (hW : W.IsGreenVertex (Q.subgroupOf N)) :
    Nonempty (Retract W (Rep.res N.subtype U)) ↔ Nonempty (Retract U (Rep.ind N.subtype W)) := by
  refine ⟨fun hr ↦ (isGreenCorrespondent_iff.mpr ⟨hU, hW, hr⟩).nonempty_retract_ind hQN,
    fun ⟨rU_W⟩ ↦ ?_⟩
  obtain ⟨U₀, X₀, _, hX₀_fin, ⟨eIndW⟩, hCorr₀, hX₀_vtx⟩ := exists_greenCorrespondent_ind hQN hW
  obtain ⟨eUU₀⟩ := nonempty_iso_left_of_retract_biprod hCorr₀.isGreenVertex_left.indecomposable
    hU.indecomposable eIndW rU_W fun B hB_ind hBX ⟨eUB⟩ ↦ by
      obtain ⟨P_B, hPB_vtx, _, hPB_lt⟩ := hX₀_vtx B hB_ind hBX
      exact hPB_lt.ne (hU.isConjugate_of_field (hPB_vtx.of_iso eUB.symm)).card_eq.symm
  exact (hCorr₀.of_iso eUU₀.symm (Iso.refl W)).nonempty_retract_res

/-- **Left uniqueness of Green correspondents**: if `(U₁, W)` and `(U₂, W)` are finite-dimensional
Green correspondents under `N_G(Q) ≤ N`, then `Nonempty (U₁ ≅ U₂)`. -/
theorem IsGreenCorrespondent.nonempty_iso_left {Q N : Subgroup G}
    (hQN : Subgroup.normalizer (Q : Set G) ≤ N) {U₁ U₂ : Rep.{u} k G}
    [Module.Finite k U₁] [Module.Finite k U₂] {W : Rep.{u} k N}
    (h₁ : IsGreenCorrespondent Q N U₁ W) (h₂ : IsGreenCorrespondent Q N U₂ W) :
    Nonempty (U₁ ≅ U₂) := by
  obtain ⟨rW₁⟩ := h₁.nonempty_retract_res
  have : Module.Finite k W := module_finite_of_retract rW₁
  obtain ⟨U₀, X₀, _, hX₀_fin, ⟨eIndW⟩, hCorr₀, hX₀_vtx⟩ :=
    exists_greenCorrespondent_ind hQN h₁.isGreenVertex_right
  have compare (U : Rep.{u} k G) [Module.Finite k U] (hU : IsGreenCorrespondent Q N U W) :
      Nonempty (U ≅ U₀) := by
    obtain ⟨rU_W⟩ := hU.nonempty_retract_ind hQN
    exact nonempty_iso_left_of_retract_biprod hCorr₀.isGreenVertex_left.indecomposable
      hU.isGreenVertex_left.indecomposable eIndW rU_W fun B hB_ind hBX ⟨eUB⟩ ↦ by
        obtain ⟨P_B, hPB_vtx, _, hPB_lt⟩ := hX₀_vtx B hB_ind hBX
        exact hPB_lt.ne (hU.isGreenVertex_left.isConjugate_of_field
          (hPB_vtx.of_iso eUB.symm)).card_eq.symm
  obtain ⟨eU₁⟩ := compare U₁ h₁
  obtain ⟨eU₂⟩ := compare U₂ h₂
  exact ⟨eU₁ ≪≫ eU₂.symm⟩

private lemma projective_of_forall_indecomposable_retract_isGreenVertex_bot {K₀ : Type u}
    [Group K₀] [Finite K₀] (X : Rep.{u} k K₀) [Module.Finite k X]
    (h : ∀ L : Rep.{u} k K₀, Indecomposable L → Nonempty (Retract L X) → L.IsGreenVertex ⊥) :
    Projective X := by
  obtain ⟨n, B, hB_ind, _, _, ⟨eX⟩⟩ := exists_indecomposable_iso_biproduct_of_field X
  have _ (i : Fin n) : Projective (B i) := (Rep.isGreenVertex_bot_iff_projective (hB_ind i)).mp
    (h (B i) (hB_ind i) ⟨⟨biproduct.ι B i ≫ eX.inv, eX.hom ≫ biproduct.π B i, by simp⟩⟩)
  exact Projective.of_iso eX.symm (Projective.of_isColimit_cofan (biproduct.isColimit B))

/-- **Trivial-intersection backward induction**: when `N_G(Q) ≤ N`, `Q ≠ ⊥`, and
`Q ⊓ g • Q = ⊥` for all `g ∉ N`, `Rep.ind N.subtype W ≅ U ⊞ X` with `U` projective-free and `X`
projective in `Rep k G`. -/
theorem exists_greenCorrespondent_ind_projective_of_ti {Q N : Subgroup G}
    (hQN : Subgroup.normalizer (Q : Set G) ≤ N) (hQ_ne : Q ≠ ⊥)
    (hTI : ∀ g : G, g ∉ N → Q ⊓ MulAut.conj g • Q = ⊥)
    {W : Rep.{u} k N} [Module.Finite k W] (hW : W.IsGreenVertex (Q.subgroupOf N)) :
    ∃ U X : Rep.{u} k G, Module.Finite k U ∧ Module.Finite k X ∧
      Nonempty (Rep.ind N.subtype W ≅ U ⊞ X) ∧ IsGreenCorrespondent Q N U W ∧
      Module.IsProjectiveFree k[G] U.ρ.asModule ∧ Projective X := by
  obtain ⟨U, X, hU_fin, hX_fin, hIso, hCorr, hX_vtx⟩ := exists_greenCorrespondent_ind hQN hW
  refine ⟨U, X, hU_fin, hX_fin, hIso, hCorr,
    hCorr.isGreenVertex_left.isProjectiveFree_asModule hQ_ne,
    projective_of_forall_indecomposable_retract_isGreenVertex_bot X fun L hL_ind hLX ↦ ?_⟩
  obtain ⟨P_L, hPL_vtx, ⟨g, hg_not, hPL_sub⟩, _⟩ := hX_vtx L hL_ind hLX
  exact (hTI g hg_not ▸ hPL_sub).eq_bot ▸ hPL_vtx

/-- **Trivial-intersection forward restriction**: when `N_G(Q) ≤ N`, `Q ≠ ⊥`, and
`N ⊓ g • Q = ⊥` for all `g ∉ N`, `Rep.res N.subtype U ≅ W ⊞ Y` with `W` projective-free and `Y`
projective in `Rep k N`. -/
theorem exists_greenCorrespondent_res_projective_of_ti {Q N : Subgroup G}
    (hQN : Subgroup.normalizer (Q : Set G) ≤ N) (hQ_ne : Q ≠ ⊥)
    (hTI : ∀ g : G, g ∉ N → N ⊓ MulAut.conj g • Q = ⊥)
    {U : Rep.{u} k G} [Module.Finite k U] (hU : U.IsGreenVertex Q) :
    ∃ W Y : Rep.{u} k N, Module.Finite k W ∧ Module.Finite k Y ∧
      Nonempty (Rep.res N.subtype U ≅ W ⊞ Y) ∧ IsGreenCorrespondent Q N U W ∧
      Nonempty (Retract U (Rep.ind N.subtype W)) ∧
      Module.IsProjectiveFree k[N] W.ρ.asModule ∧ Projective Y := by
  have hQleN : Q ≤ N := Subgroup.le_of_normalizer_le hQN
  have hQN_ne : Q.subgroupOf N ≠ ⊥ := fun hbot ↦ hQ_ne <| by
    rw [← Subgroup.map_subgroupOf_eq_of_le hQleN, hbot, Subgroup.map_bot]
  obtain ⟨W, Y, hW_fin, hY_fin, hIso, hCorr, hRetInd, hY_vtx⟩ :=
    exists_greenCorrespondent_res hQN hU
  refine ⟨W, Y, hW_fin, hY_fin, hIso, hCorr, hRetInd,
    hCorr.isGreenVertex_right.isProjectiveFree_asModule hQN_ne,
    projective_of_forall_indecomposable_retract_isGreenVertex_bot Y fun L hL_ind hLY ↦ ?_⟩
  obtain ⟨P_L, hPL_vtx, ⟨g, hg_not, hPL_sub⟩, _⟩ := hY_vtx L hL_ind hLY
  have hsub_bot : (N ⊓ MulAut.conj g • Q).subgroupOf N = ⊥ := by
    rw [hTI g hg_not]; exact Subgroup.bot_subgroupOf (H := N)
  exact (hsub_bot ▸ hPL_sub).eq_bot ▸ hPL_vtx

/-- **Normal-Sylow trivial-intersection forward restriction**: if `N_G(Q) ≤ N`, `Q ≠ ⊥`,
`Q.subgroupOf N` is a normal Sylow `p`-subgroup of `N`, and `Q ⊓ g • Q = ⊥` for all `g ∉ N`, then
`Rep.res N.subtype U ≅ W ⊞ Y` with `W` projective-free and `Y` projective in `Rep k N`. -/
theorem exists_greenCorrespondent_res_projective_of_ti_of_normal_sylow (p : ℕ) [Fact p.Prime]
    {Q N : Subgroup G} (hQN : Subgroup.normalizer (Q : Set G) ≤ N) (hQ_ne : Q ≠ ⊥)
    [(Q.subgroupOf N).Normal] (hS : ∃ S : Sylow p N, (S : Subgroup N) = Q.subgroupOf N)
    (hTI : ∀ g : G, g ∉ N → Q ⊓ MulAut.conj g • Q = ⊥)
    {U : Rep.{u} k G} [Module.Finite k U] (hU : U.IsGreenVertex Q) :
    ∃ W Y : Rep.{u} k N, Module.Finite k W ∧ Module.Finite k Y ∧
      Nonempty (Rep.res N.subtype U ≅ W ⊞ Y) ∧ IsGreenCorrespondent Q N U W ∧
      Nonempty (Retract U (Rep.ind N.subtype W)) ∧
      Module.IsProjectiveFree k[N] W.ρ.asModule ∧ Projective Y := by
  obtain ⟨S, hSeq⟩ := hS
  have hQleN : Q ≤ N := Subgroup.le_of_normalizer_le hQN
  have hQN_p : IsPGroup p (Q.subgroupOf N) := by rw [← hSeq]; exact S.isPGroup
  have hQp : IsPGroup p Q := hQN_p.of_equiv (Subgroup.subgroupOfEquivOfLe hQleN)
  have hndvd : ¬ p ∣ (Q.subgroupOf N).index := by rw [← hSeq]; exact S.not_dvd_index
  exact exists_greenCorrespondent_res_projective_of_ti hQN hQ_ne
    (Subgroup.inf_conj_smul_eq_bot_of_ti_of_normal_sylow p hQleN hQp hndvd hTI) hU

end GreenCorrespondence

section PermFinThreeWitnesses

private lemma permFinThree_swap_props :
    let G₃ := Equiv.Perm (Fin 3)
    let Q₃ : Subgroup G₃ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    Q₃ = MulAction.stabilizer G₃ (2 : Fin 3) ∧ Nat.card Q₃ = 2 ∧
      Q₃ ≠ ⊥ ∧ Subgroup.normalizer (Q₃ : Set G₃) ≤ Q₃ := by
  intro G₃ Q₃
  have hQ₃_eq : Q₃ = MulAction.stabilizer G₃ (2 : Fin 3) :=
    (TauCeti.stabilizer_perm_fin_three_eq_zpowers (2 : Fin 3)).symm
  have hFrob := hQ₃_eq ▸ TauCeti.isFrobeniusComplement_stabilizer_perm_fin_three (2 : Fin 3)
  exact ⟨hQ₃_eq, hQ₃_eq ▸ TauCeti.card_stabilizer_perm_fin_three (2 : Fin 3),
    hFrob.ne_bot, hFrob.normalizer_eq_self.le⟩

/-- On `S₃ = Equiv.Perm (Fin 3)` at `Q = N = Subgroup.zpowers (Equiv.swap 0 1)` over `ZMod 2`, the
`1`-dimensional trivial representations of `S₃` and `Q` are Green correspondents. -/
theorem isGreenCorrespondent_permFinThree_zmod_two :
    let G₃ := Equiv.Perm (Fin 3)
    let Q₃ : Subgroup G₃ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    Rep.IsGreenCorrespondent Q₃ Q₃
      (Rep.trivial (ZMod 2) G₃ (ZMod 2)) (Rep.trivial (ZMod 2) Q₃ (ZMod 2)) := by
  intro G₃ Q₃
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, hcardQ, _, _⟩ := permFinThree_swap_props
  have hcardG : Nat.card G₃ = 6 := by
    simp [G₃, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  have hidxQ : Q₃.index = 3 := by
    have hm := Subgroup.card_mul_index Q₃; rw [hcardQ, hcardG] at hm; omega
  have huIdx : IsUnit ((Q₃.index : ℕ) : ZMod 2) := by
    rw [hidxQ, isUnit_iff_ne_zero]
    exact fun h0 ↦ absurd ((CharP.cast_eq_zero_iff (ZMod 2) 2 3).mp h0) (by decide)
  let M₃ := Rep.trivial (ZMod 2) G₃ (ZMod 2)
  have hM₃_ndvd : ¬ 2 ∣ Module.finrank (ZMod 2) M₃ := by
    change ¬ 2 ∣ Module.finrank (ZMod 2) (ZMod 2); rw [Module.finrank_self]; decide
  have hdvdG : 2 ∣ (⊥ : Subgroup G₃).index := by
    have hm := Subgroup.card_mul_index (⊥ : Subgroup G₃)
    rw [Subgroup.card_bot, one_mul, hcardG] at hm; rw [hm]; decide
  have hM₃_not_bot : ¬ M₃.IsRelProjective ⊥ :=
    fun hbot ↦ not_dvd_index_of_isRelProjective_of_not_dvd_finrank 2 hbot hM₃_ndvd hdvdG
  have hM₃_vtx : M₃.IsGreenVertex Q₃ := by
    refine ⟨Rep.indecomposable_trivial,
      ⟨Rep.isRelProjective_of_isUnit_index Q₃ huIdx M₃, fun H hH hHQ ↦ ?_⟩⟩
    by_contra hne
    have hle : Nat.card H ≤ 2 := (Subgroup.card_le_of_le hHQ).trans_eq hcardQ
    have hne2 : Nat.card H ≠ 2 := fun hc ↦
      hne (Subgroup.eq_of_le_of_card_ge hHQ (hcardQ.trans hc.symm).le).ge
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hbot : H = ⊥ := Subgroup.card_eq_one.mp (by omega)
    exact hM₃_not_bot (hbot ▸ hH)
  let W₃ := Rep.trivial (ZMod 2) Q₃ (ZMod 2)
  have hW₃_ndvd : ¬ 2 ∣ Module.finrank (ZMod 2) W₃ := by
    change ¬ 2 ∣ Module.finrank (ZMod 2) (ZMod 2); rw [Module.finrank_self]; decide
  have hdvdQ : 2 ∣ (⊥ : Subgroup Q₃).index := by
    have hm := Subgroup.card_mul_index (⊥ : Subgroup Q₃)
    rw [Subgroup.card_bot, one_mul, hcardQ] at hm; rw [hm]
  have hW₃_not_bot : ¬ W₃.IsRelProjective ⊥ :=
    fun hbot ↦ not_dvd_index_of_isRelProjective_of_not_dvd_finrank 2 hbot hW₃_ndvd hdvdQ
  have hW₃_vtx : W₃.IsGreenVertex (Q₃.subgroupOf Q₃) := by
    rw [Subgroup.subgroupOf_self]
    refine ⟨Rep.indecomposable_trivial, ⟨Rep.isRelProjective_top W₃, fun H hH _ ↦ ?_⟩⟩
    by_contra hne
    have hcardTop : Nat.card (⊤ : Subgroup Q₃) = 2 :=
      (Nat.card_congr Subgroup.topEquiv.toEquiv).trans hcardQ
    have hle : Nat.card H ≤ 2 := (Subgroup.card_le_of_le (le_top : H ≤ ⊤)).trans_eq hcardTop
    have hne2 : Nat.card H ≠ 2 := fun hc ↦
      hne (Subgroup.eq_of_le_of_card_ge (le_top : H ≤ ⊤) (hcardTop.trans hc.symm).le).ge
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hbot : H = ⊥ := Subgroup.card_eq_one.mp (by omega)
    exact hW₃_not_bot (hbot ▸ hH)
  exact isGreenCorrespondent_iff.mpr ⟨hM₃_vtx, hW₃_vtx,
    ⟨⟨Rep.ofHom ⟨LinearMap.id, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩,
      Rep.ofHom ⟨LinearMap.id, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩,
      Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))⟩⟩⟩

/-- On `S₃ = Equiv.Perm (Fin 3)` at `Q = N = Subgroup.zpowers (Equiv.swap 0 1)` over `ZMod 2`, the
trivial `S₃`-representation and the left regular `Q`-representation are not Green correspondents. -/
theorem not_isGreenCorrespondent_permFinThree_leftRegular_zmod_two :
    let G₃ := Equiv.Perm (Fin 3)
    let Q₃ : Subgroup G₃ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    ¬ Rep.IsGreenCorrespondent Q₃ Q₃
      (Rep.trivial (ZMod 2) G₃ (ZMod 2)) (Rep.leftRegular (ZMod 2) Q₃) := by
  intro G₃ Q₃ hCorr
  obtain ⟨_, hcardQ, _, _⟩ := permFinThree_swap_props
  have hvtx := hCorr.isGreenVertex_right
  rw [Subgroup.subgroupOf_self] at hvtx
  have hbot_eq_top : (⊥ : Subgroup Q₃) = ⊤ :=
    hvtx.eq_of_le_of_isRelProjective bot_le (Rep.isRelProjective_bot_of_projective _)
  have hc1 : Nat.card (⊥ : Subgroup Q₃) = 1 := Subgroup.card_bot
  have hc2 : Nat.card (⊤ : Subgroup Q₃) = 2 :=
    (Nat.card_congr Subgroup.topEquiv.toEquiv).trans hcardQ
  rw [hbot_eq_top] at hc1; omega

/-- Non-vacuity witness for `Rep.IsGreenCorrespondent` on nontrivial `S₃` carriers over `ZMod 2`. -/
theorem exists_nontrivial_isGreenCorrespondent :
    ∃ (Q N : Subgroup (Equiv.Perm (Fin 3)))
      (U : Rep.{0} (ZMod 2) (Equiv.Perm (Fin 3))) (W : Rep.{0} (ZMod 2) N),
      Q ≠ ⊥ ∧ Subgroup.normalizer (Q : Set (Equiv.Perm (Fin 3))) ≤ N ∧
        Nontrivial U.V ∧ Nontrivial W.V ∧ Rep.IsGreenCorrespondent Q N U W := by
  obtain ⟨_, _, hQ_ne, hnorm⟩ := permFinThree_swap_props
  exact ⟨_, _, Rep.trivial (ZMod 2) _ (ZMod 2), Rep.trivial (ZMod 2) _ (ZMod 2),
    hQ_ne, hnorm, inferInstance, inferInstance, isGreenCorrespondent_permFinThree_zmod_two⟩

/-- Non-tautology witness for `Rep.IsGreenCorrespondent` on nontrivial `S₃` over `ZMod 2`. -/
theorem exists_nontrivial_not_isGreenCorrespondent :
    ∃ (Q N : Subgroup (Equiv.Perm (Fin 3)))
      (U : Rep.{0} (ZMod 2) (Equiv.Perm (Fin 3))) (W : Rep.{0} (ZMod 2) N),
      Q ≠ ⊥ ∧ Subgroup.normalizer (Q : Set (Equiv.Perm (Fin 3))) ≤ N ∧
        Nontrivial U.V ∧ Nontrivial W.V ∧ ¬ Rep.IsGreenCorrespondent Q N U W := by
  obtain ⟨_, _, hQ_ne, hnorm⟩ := permFinThree_swap_props
  let Q₃ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  have hNontrivReg : Nontrivial (Rep.leftRegular (ZMod 2) Q₃).V :=
    inferInstanceAs (Nontrivial (MonoidAlgebra (ZMod 2) Q₃))
  exact ⟨Q₃, Q₃, Rep.trivial (ZMod 2) _ (ZMod 2), Rep.leftRegular (ZMod 2) Q₃,
    hQ_ne, hnorm, inferInstance, hNontrivReg,
    not_isGreenCorrespondent_permFinThree_leftRegular_zmod_two⟩

end PermFinThreeWitnesses
end
end Rep
