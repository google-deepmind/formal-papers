module

public import PaperLib.RepresentationTheory.Induction.RelativeProjectivity
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.AllDegrees
import TauCeti.RepresentationTheory.Homological.TateCohomology.Coinduced
import TauCeti.RepresentationTheory.Homological.TateCohomology.Corestriction.ConnectingMap
import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Delta

/-!
# Relative Trace Factorization and Homology of Relatively Projective Representations

This module develops the relative trace factorization across ordinary group cohomology, group
homology, and Tate cohomology, together with the resulting splitting and acyclicity theorems for
relatively projective representations in `Rep k G`.

Specifically:

- **Relative trace factorization**: for a finite-index subgroup `H ≤ G` and `H`-morphism `φ`,
  `(Rep.relTrace H φ)_*` factors through restriction/transfer and corestriction in ordinary
  cohomology (`groupCohomology.res_comp_map_comp_corestriction_eq_map_relTrace`), group homology
  (`groupHomology.transfer_comp_map_comp_cores_eq_map_relTrace`), and Tate cohomology
  (`TauCeti.TateCohomology.res_comp_map_comp_cor_eq_map_relTrace`).
- **Relatively projective homology and cohomology**: homological corestriction splitting for
  arbitrary subgroups (`Rep.IsRelProjective.isSplitEpi_groupHomology_cores`), `⊥`-projective
  homology vanishing (`Rep.IsRelProjective.isZero_groupHomology_succ_of_bot`), finite-index split
  restriction/transfer/corestriction across ordinary and Tate theories, and complete Tate
  cohomological triviality (`Rep.IsRelProjective.isZero_tateCohomology_res_of_bot`).

## Main declarations

- `groupCohomology.res_comp_map_comp_corestriction_eq_map_relTrace`,
  `groupHomology.transfer_comp_map_comp_cores_eq_map_relTrace`,
  `TauCeti.TateCohomology.res_comp_map_comp_cor_eq_map_relTrace`: relative trace factorization.
- `Rep.IsRelProjective.isSplitEpi_groupHomology_cores`,
  `Rep.IsRelProjective.isZero_groupHomology_of_res`,
  `Rep.IsRelProjective.isZero_groupHomology_succ_of_bot`,
  `Rep.IsRelProjective.isSplitMono_groupCohomology_res`,
  `Rep.IsRelProjective.isSplitEpi_groupCohomology_corestriction`,
  `Rep.IsRelProjective.isZero_groupCohomology_of_res`,
  `Rep.IsRelProjective.isSplitMono_groupHomology_transfer`,
  `Rep.IsRelProjective.isSplitMono_tateCohomology_res`,
  `Rep.IsRelProjective.isSplitEpi_tateCohomology_cor`,
  `Rep.IsRelProjective.isZero_groupCohomology_succ_of_bot`,
  `Rep.IsRelProjective.isZero_tateCohomology_res_of_bot`,
  `Rep.IsRelProjective.isZero_tateCohomology_of_bot`: homological splittings and acyclicity of
  relatively projective representations.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

section RelativeTraceFactorization

private lemma bijective_inv_out_rightRel {G : Type u} [Group G] (H : Subgroup G) :
    Function.Bijective
      (fun q : Quotient (QuotientGroup.rightRel H) ↦ ((q.out⁻¹ : G) : G ⧸ H)) := by
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel H
  refine (Function.Bijective.of_comp_iff' e.symm.bijective _).mp ?_
  have hfn : (e.symm ∘ fun q : Quotient (QuotientGroup.rightRel H) ↦ ((q.out⁻¹ : G) : G ⧸ H)) =
      id := by
    ext q; change e.symm ((q.out⁻¹ : G) : G ⧸ H) = q; rw [e.symm_apply_eq]
    exact ((congrArg e (Quotient.out_eq q)).symm.trans
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel_mk q.out)).symm
  exact hfn ▸ Function.bijective_id

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- **Relative trace factorization in ordinary group cohomology**: for any finite-index subgroup
`H ≤ G` and `H`-equivariant morphism `φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N`, restriction
followed by `φ_*` followed by corestriction equals `(Rep.relTrace H φ)_*` in every degree `n`. -/
@[reassoc]
theorem res_comp_map_comp_corestriction_eq_map_relTrace (H : Subgroup G) [H.FiniteIndex]
    {M N : Rep.{u} k G} (φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N) (n : ℕ) :
    map H.subtype (𝟙 (Rep.res H.subtype M)) n ≫
      map (MonoidHom.id H) φ n ≫
      TauCeti.groupCohomology.corestriction H N n =
    map (MonoidHom.id G) (Rep.relTrace H φ) n := by
  classical
  have hrel : (Rep.resCoindAdjunction k H.subtype).unit.app M ≫
      (Rep.coindFunctor k H.subtype).map φ ≫
      (Rep.coindResAdjunction.{u, u, u} k H).counit.app N = Rep.relTrace H φ := by
    let := H.fintypeQuotientOfFiniteIndex
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))
    simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply]
    rw [Subgroup.coindResAdjunction_counit_app_hom_apply H N,
      Rep.relTrace_eq_sum_of_bijective H _ (bijective_inv_out_rightRel H)]
    exact Finset.sum_congr rfl fun q _ ↦ by simp only [inv_inv]; rfl
  rw [← TauCeti.groupCohomology.map_unit_comp_coindIso_hom, Category.assoc,
    ← TauCeti.groupCohomology.coindIso_hom_naturality_assoc,
    TauCeti.groupCohomology.coindIso_hom_comp_corestriction, ← map_id_comp, ← map_id_comp, hrel]

end groupCohomology

namespace groupHomology

variable {k G : Type u} [CommRing k] [Group G]

/-- **Relative trace factorization in group homology**: for any finite-index subgroup `H ≤ G` and
`H`-equivariant morphism `φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N`, homological transfer
followed by `φ_*` followed by corestriction equals `(Rep.relTrace H φ)_*` in every degree `n`. -/
@[reassoc]
theorem transfer_comp_map_comp_cores_eq_map_relTrace (H : Subgroup G) [H.FiniteIndex]
    {M N : Rep.{u} k G} (φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N) (n : ℕ) :
    TauCeti.groupHomology.transfer M H n ≫
      map (MonoidHom.id H) φ n ≫
      map H.subtype (𝟙 (Rep.res H.subtype N)) n =
    map (MonoidHom.id G) (Rep.relTrace H φ) n := by
  classical
  have hrel : (Rep.resIndAdjunction.{u, u, u} k H).unit.app M ≫
      (Rep.indFunctor k H.subtype).map φ ≫
      (Rep.indResAdjunction k H.subtype).counit.app N = Rep.relTrace H φ := by
    let := H.fintypeQuotientOfFiniteIndex
    have hcounit : (Rep.indResAdjunction k H.subtype).counit.app N =
        (Rep.indCoindIso (Rep.res H.subtype N)).hom ≫
          (Rep.coindResAdjunction.{u, u, u} k H).counit.app N := by
      rw [Rep.coindResAdjunction_counit_app, Iso.hom_inv_id_assoc]
    have hnat : (Rep.indFunctor k H.subtype).map φ ≫
          (Rep.indCoindIso (Rep.res H.subtype N)).hom =
        (Rep.indCoindIso (Rep.res H.subtype M)).hom ≫
          (Rep.coindFunctor k H.subtype).map φ :=
      (Rep.indCoindNatIso k H).hom.naturality φ
    rw [Rep.resIndAdjunction_unit_app, hcounit, Category.assoc,
      ← Category.assoc ((Rep.indFunctor k H.subtype).map φ), hnat]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))
    simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply]
    rw [Subgroup.coindResAdjunction_counit_app_hom_apply H N,
      Rep.relTrace_eq_sum_of_bijective H _ (bijective_inv_out_rightRel H)]
    exact Finset.sum_congr rfl fun q _ ↦ by simp only [inv_inv]; rfl
  have htr : TauCeti.groupHomology.transfer M H n ≫
      (indIso H (Rep.res H.subtype M) n).inv =
      map (MonoidHom.id G) ((Rep.resIndAdjunction.{u, u, u} k H).unit.app M) n :=
    TauCeti.groupHomology.transfer_comp_indIso_inv M H n
  calc TauCeti.groupHomology.transfer M H n ≫
        map (MonoidHom.id H) φ n ≫ map H.subtype (𝟙 (Rep.res H.subtype N)) n
      = TauCeti.groupHomology.transfer M H n ≫
          (map (MonoidHom.id H) φ n ≫ (indIso H (Rep.res H.subtype N) n).inv) ≫
          map (MonoidHom.id G) ((Rep.indResAdjunction k H.subtype).counit.app N) n := by
        rw [← TauCeti.groupHomology.indIso_inv_comp_map_counit H N n, Category.assoc]
    _ = (TauCeti.groupHomology.transfer M H n ≫ (indIso H (Rep.res H.subtype M) n).inv) ≫
          map (MonoidHom.id G) ((Rep.indFunctor k H.subtype).map φ) n ≫
          map (MonoidHom.id G) ((Rep.indResAdjunction k H.subtype).counit.app N) n := by
        rw [TauCeti.groupHomology.indIso_inv_naturality]; simp only [Category.assoc]
    _ = map (MonoidHom.id G) (Rep.relTrace H φ) n := by
        rw [htr, ← map_id_comp, ← map_id_comp, hrel]

end groupHomology

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

attribute [local instance] Subgroup.fintypeOfFinite Subgroup.fintypeQuotientOfFiniteIndex

/-- **Relative trace factorization in Tate cohomology**: for any subgroup `H ≤ G` of a finite group
`G` and `H`-equivariant morphism `φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N`, Tate restriction
followed by `φ_*` followed by Tate corestriction equals `(Rep.relTrace H φ)_*` in every degree
`r : ℤ`. -/
@[reassoc]
theorem res_comp_map_comp_cor_eq_map_relTrace (H : Subgroup G) {M N : Rep.{u} k G}
    (φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N) (r : ℤ) :
    res M H r ≫ (tateCohomologyFunctor r).map φ ≫ cor N H r =
      (tateCohomologyFunctor r).map (Rep.relTrace H φ) := by
  rcases r with (_ | n) | n
  · change res M H 0 ≫ (tateCohomologyFunctor 0).map φ ≫ cor N H 0 =
      (tateCohomologyFunctor 0).map (Rep.relTrace H φ)
    rw [res_zero, cor_zero]
    ext x
    induction x using H0_induction_on with
    | h y =>
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
        H0π_comp_H0Res_apply, H0π_comp_tateCohomologyFunctor_map_apply,
        H0π_comp_H0Cor_apply, H0π_comp_tateCohomologyFunctor_map_apply]
      congr 1
      apply Subtype.ext
      rw [Representation.coe_relNormInvariants, Representation.relNorm_apply]
      erw [LinearMap.codRestrict_apply, LinearMap.codRestrict_apply]
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_inclusion,
        Representation.IntertwiningMap.toLinearMap_apply, Rep.relTrace_hom_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [(Representation.mem_invariants M.ρ y.val).mp y.property (q.out : G)⁻¹]
  · simp only [Int.ofNat_eq_natCast]
    have hres_eq : res M H ((n + 1 : ℕ) : ℤ) = posRes M H n := by
      simpa only [Int.natCast_add, Int.cast_ofNat_Int] using res_ofNat_succ M H n
    rw [hres_eq]
    let iM : tateCohomology M ((n + 1 : ℕ) : ℤ) ≅ _root_.groupCohomology M (n + 1) :=
      (_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).app M
    let iN : tateCohomology N ((n + 1 : ℕ) : ℤ) ≅ _root_.groupCohomology N (n + 1) :=
      (_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).app N
    let jM : tateCohomology (Rep.res H.subtype M) ((n + 1 : ℕ) : ℤ) ≅
        _root_.groupCohomology (Rep.res H.subtype M) (n + 1) :=
      (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).app (Rep.res H.subtype M)
    let jN : tateCohomology (Rep.res H.subtype N) ((n + 1 : ℕ) : ℤ) ≅
        _root_.groupCohomology (Rep.res H.subtype N) (n + 1) :=
      (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).app (Rep.res H.subtype N)
    rw [← cancel_mono iN.hom]
    have hcor : cor N H ((n + 1 : ℕ) : ℤ) ≫ iN.hom =
        jN.hom ≫ TauCeti.groupCohomology.corestriction H N (n + 1) :=
      cor_pos_comp_isoGroupCohomology_hom N H n
    have hφ : (tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map φ ≫ jN.hom =
        jM.hom ≫ _root_.groupCohomology.map (MonoidHom.id H) φ (n + 1) :=
      NatTrans.naturality
        (self := (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).hom) φ
    have hres : posRes M H n ≫ jM.hom =
        iM.hom ≫ _root_.groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) (n + 1) :=
      posRes_comp_isoGroupCohomology_hom M H n
    have htr : (tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map (Rep.relTrace H φ) ≫ iN.hom =
        iM.hom ≫ _root_.groupCohomology.map (MonoidHom.id G) (Rep.relTrace H φ) (n + 1) :=
      NatTrans.naturality
        (self := (_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).hom) (Rep.relTrace H φ)
    calc posRes M H n ≫ (tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map φ ≫
          cor N H ((n + 1 : ℕ) : ℤ) ≫ iN.hom
        = posRes M H n ≫ ((tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map φ ≫ jN.hom) ≫
            TauCeti.groupCohomology.corestriction H N (n + 1) := by rw [hcor, Category.assoc]
      _ = (posRes M H n ≫ jM.hom) ≫ _root_.groupCohomology.map (MonoidHom.id H) φ (n + 1) ≫
            TauCeti.groupCohomology.corestriction H N (n + 1) := by
          rw [hφ]; simp only [Category.assoc]
      _ = iM.hom ≫ _root_.groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) (n + 1) ≫
            _root_.groupCohomology.map (MonoidHom.id H) φ (n + 1) ≫
            TauCeti.groupCohomology.corestriction H N (n + 1) := by rw [hres, Category.assoc]
      _ = (tateCohomologyFunctor ((n + 1 : ℕ) : ℤ)).map (Rep.relTrace H φ) ≫ iN.hom := by
          rw [_root_.groupCohomology.res_comp_map_comp_corestriction_eq_map_relTrace H φ (n + 1),
            ← htr]
  · rw [← cancel_mono (toGroupHomology N n)]
    calc res M H (Int.negSucc n) ≫ (tateCohomologyFunctor (Int.negSucc n)).map φ ≫
          cor N H (Int.negSucc n) ≫ toGroupHomology N n
        = res M H (Int.negSucc n) ≫
          ((tateCohomologyFunctor (Int.negSucc n)).map φ ≫
            toGroupHomology (Rep.res H.subtype N) n) ≫
          _root_.groupHomology.map H.subtype (𝟙 (Rep.res H.subtype N)) n := by
          rw [cor_comp_toGroupHomology, Category.assoc]
      _ = (res M H (Int.negSucc n) ≫ toGroupHomology (Rep.res H.subtype M) n) ≫
          _root_.groupHomology.map (MonoidHom.id H) φ n ≫
          _root_.groupHomology.map H.subtype (𝟙 (Rep.res H.subtype N)) n := by
          rw [tateCohomologyFunctor_map_comp_toGroupHomology]; simp only [Category.assoc]
      _ = toGroupHomology M n ≫ TauCeti.groupHomology.transfer M H n ≫
          _root_.groupHomology.map (MonoidHom.id H) φ n ≫
          _root_.groupHomology.map H.subtype (𝟙 (Rep.res H.subtype N)) n := by
          rw [res_comp_toGroupHomology, Category.assoc]
      _ = (tateCohomologyFunctor (Int.negSucc n)).map (Rep.relTrace H φ) ≫
          toGroupHomology N n := by
          rw [_root_.groupHomology.transfer_comp_map_comp_cores_eq_map_relTrace H φ n,
            tateCohomologyFunctor_map_comp_toGroupHomology]

end TauCeti.TateCohomology

end RelativeTraceFactorization

namespace Rep

noncomputable section

section RelProjectiveHomological

variable {k G : Type u} [CommRing k] [Group G]

private lemma isZero_of_isSplitEpi {C : Type*} [Category C] [HasZeroMorphisms C] {X Y : C}
    (f : X ⟶ Y) [IsSplitEpi f] (hX : IsZero X) : IsZero Y := by
  rw [IsZero.iff_id_eq_zero, ← IsSplitEpi.id f, hX.eq_zero_of_tgt (section_ f), zero_comp]

private lemma isZero_of_isSplitMono {C : Type*} [Category C] [HasZeroMorphisms C] {X Y : C}
    (f : X ⟶ Y) [IsSplitMono f] (hY : IsZero Y) : IsZero X := by
  rw [IsZero.iff_id_eq_zero, ← IsSplitMono.id f, hY.eq_zero_of_src (retraction f), comp_zero]

/-- **Homological corestriction splitting for relatively `H`-projective representations**: for an
arbitrary subgroup `H ≤ G` (without finiteness hypotheses) and a relatively `H`-projective
representation `M : Rep k G`, `groupHomology.map H.subtype (𝟙 (Rep.res H.subtype M)) n` is a split
epimorphism in `ModuleCat k` in every degree `n : ℕ`. -/
theorem IsRelProjective.isSplitEpi_groupHomology_cores {H : Subgroup G} {M : Rep.{u} k G}
    (hM : M.IsRelProjective H) (n : ℕ) :
    IsSplitEpi (groupHomology.map H.subtype (𝟙 (Rep.res H.subtype M)) n) := by
  classical
  obtain ⟨σ, hσ⟩ := isRelProjective_iff.mp hM
  refine IsSplitEpi.mk' ⟨groupHomology.map (MonoidHom.id G) σ n ≫
    (groupHomology.indIso H (Rep.res H.subtype M) n).hom, ?_⟩
  rw [Category.assoc, ← TauCeti.groupHomology.indIso_inv_comp_map_counit,
    Iso.hom_inv_id_assoc, ← groupHomology.map_id_comp, hσ, groupHomology.map_id]

/-- For an arbitrary subgroup `H ≤ G` and a relatively `H`-projective representation `M : Rep k G`,
vanishing of `H_n(H, Res_H^G M)` implies vanishing of `H_n(G, M)`. -/
theorem IsRelProjective.isZero_groupHomology_of_res {H : Subgroup G} {M : Rep.{u} k G}
    (hM : M.IsRelProjective H) {n : ℕ}
    (hzero : IsZero (groupHomology (Rep.res H.subtype M) n)) :
    IsZero (groupHomology M n) := by
  have := hM.isSplitEpi_groupHomology_cores n
  exact isZero_of_isSplitEpi (groupHomology.map H.subtype (𝟙 (Rep.res H.subtype M)) n) hzero

/-- **`⊥`-projective homology vanishing**: if `M : Rep k G` is relatively `⊥`-projective (with no
finiteness hypothesis on `G`), then `H_{n+1}(G, M) = 0` for every `n : ℕ`. -/
theorem IsRelProjective.isZero_groupHomology_succ_of_bot {M : Rep.{u} k G}
    (hM : M.IsRelProjective (⊥ : Subgroup G)) (n : ℕ) :
    IsZero (groupHomology M (n + 1)) :=
  hM.isZero_groupHomology_of_res
    (isZero_groupHomology_succ_of_subsingleton (Rep.res (⊥ : Subgroup G).subtype M) n)

section FiniteIndex

variable {H : Subgroup G} [H.FiniteIndex]

/-- **Split monomorphism of cohomological restriction**: for `[H.FiniteIndex]` and a relatively
`H`-projective representation `M : Rep k G`, `groupCohomology.map H.subtype (𝟙 _) n` is a split
monomorphism in `ModuleCat k` in every degree `n : ℕ`. -/
theorem IsRelProjective.isSplitMono_groupCohomology_res {M : Rep.{u} k G}
    (hM : M.IsRelProjective H) (n : ℕ) :
    IsSplitMono (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) n) := by
  obtain ⟨φ, hφ⟩ := isRelProjective_iff_exists_relTrace_eq_id.mp hM
  refine IsSplitMono.mk' ⟨groupCohomology.map (MonoidHom.id H) φ n ≫
    TauCeti.groupCohomology.corestriction H M n, ?_⟩
  rw [groupCohomology.res_comp_map_comp_corestriction_eq_map_relTrace, hφ, groupCohomology.map_id]

/-- **Split epimorphism of cohomological corestriction**: for `[H.FiniteIndex]` and a relatively
`H`-projective representation `M : Rep k G`, `TauCeti.groupCohomology.corestriction H M n` is a
split epimorphism in `ModuleCat k` in every degree `n : ℕ`. -/
theorem IsRelProjective.isSplitEpi_groupCohomology_corestriction {M : Rep.{u} k G}
    (hM : M.IsRelProjective H) (n : ℕ) :
    IsSplitEpi (TauCeti.groupCohomology.corestriction H M n) := by
  obtain ⟨φ, hφ⟩ := isRelProjective_iff_exists_relTrace_eq_id.mp hM
  refine IsSplitEpi.mk' ⟨groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) n ≫
    groupCohomology.map (MonoidHom.id H) φ n, ?_⟩
  rw [Category.assoc, groupCohomology.res_comp_map_comp_corestriction_eq_map_relTrace, hφ,
    groupCohomology.map_id]

/-- For `[H.FiniteIndex]` and a relatively `H`-projective representation `M : Rep k G`, vanishing
of `H^n(H, Res_H^G M)` implies vanishing of `H^n(G, M)`. -/
theorem IsRelProjective.isZero_groupCohomology_of_res {M : Rep.{u} k G}
    (hM : M.IsRelProjective H) {n : ℕ}
    (hzero : IsZero (groupCohomology (Rep.res H.subtype M) n)) :
    IsZero (groupCohomology M n) := by
  have := hM.isSplitMono_groupCohomology_res n
  exact isZero_of_isSplitMono (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) n) hzero

/-- **Split monomorphism of homological transfer**: for `[H.FiniteIndex]` and a relatively
`H`-projective representation `M : Rep k G`, `TauCeti.groupHomology.transfer M H n` is a split
monomorphism in `ModuleCat k` in every degree `n : ℕ`. -/
theorem IsRelProjective.isSplitMono_groupHomology_transfer {M : Rep.{u} k G}
    (hM : M.IsRelProjective H) (n : ℕ) :
    IsSplitMono (TauCeti.groupHomology.transfer M H n) := by
  obtain ⟨φ, hφ⟩ := isRelProjective_iff_exists_relTrace_eq_id.mp hM
  refine IsSplitMono.mk' ⟨groupHomology.map (MonoidHom.id H) φ n ≫
    groupHomology.map H.subtype (𝟙 (Rep.res H.subtype M)) n, ?_⟩
  rw [groupHomology.transfer_comp_map_comp_cores_eq_map_relTrace, hφ, groupHomology.map_id]

end FiniteIndex

section FiniteGroup

attribute [local instance] Subgroup.fintypeOfFinite

/-- **Split monomorphism of Tate restriction**: for a subgroup `H ≤ G` of a finite group `G` and a
relatively `H`-projective representation `M : Rep k G`, `TauCeti.TateCohomology.res M H r` is a
split monomorphism in `ModuleCat k` in every integer degree `r : ℤ`. -/
theorem IsRelProjective.isSplitMono_tateCohomology_res [Fintype G] {H : Subgroup G}
    {M : Rep.{u} k G} (hM : M.IsRelProjective H) (r : ℤ) :
    IsSplitMono (TauCeti.TateCohomology.res M H r) := by
  obtain ⟨φ, hφ⟩ := isRelProjective_iff_exists_relTrace_eq_id.mp hM
  refine IsSplitMono.mk' ⟨(tateCohomologyFunctor r).map φ ≫
    TauCeti.TateCohomology.cor M H r, ?_⟩
  rw [TauCeti.TateCohomology.res_comp_map_comp_cor_eq_map_relTrace, hφ,
    (tateCohomologyFunctor r).map_id]

/-- **Split epimorphism of Tate corestriction**: for a subgroup `H ≤ G` of a finite group `G` and a
relatively `H`-projective representation `M : Rep k G`, `TauCeti.TateCohomology.cor M H r` is a
split epimorphism in `ModuleCat k` in every integer degree `r : ℤ`. -/
theorem IsRelProjective.isSplitEpi_tateCohomology_cor [Fintype G] {H : Subgroup G}
    {M : Rep.{u} k G} (hM : M.IsRelProjective H) (r : ℤ) :
    IsSplitEpi (TauCeti.TateCohomology.cor M H r) := by
  obtain ⟨φ, hφ⟩ := isRelProjective_iff_exists_relTrace_eq_id.mp hM
  refine IsSplitEpi.mk' ⟨TauCeti.TateCohomology.res M H r ≫
    (tateCohomologyFunctor r).map φ, ?_⟩
  rw [Category.assoc, TauCeti.TateCohomology.res_comp_map_comp_cor_eq_map_relTrace, hφ,
    (tateCohomologyFunctor r).map_id]

/-- **`⊥`-projective cohomology vanishing for finite groups**: if `G` is finite and `M : Rep k G`
is relatively `⊥`-projective, then `H^{n+1}(G, M) = 0` for every `n : ℕ`. -/
theorem IsRelProjective.isZero_groupCohomology_succ_of_bot [Finite G] {M : Rep.{u} k G}
    (hM : M.IsRelProjective (⊥ : Subgroup G)) (n : ℕ) :
    IsZero (groupCohomology M (n + 1)) :=
  hM.isZero_groupCohomology_of_res
    (isZero_groupCohomology_succ_of_subsingleton (Rep.res (⊥ : Subgroup G).subtype M) n)

/-- **Complete Tate cohomological triviality of relatively `⊥`-projective representations**: if
`M : Rep k G` is relatively `⊥`-projective, then for every finite subgroup `S ≤ G` and every
integer degree `r : ℤ`, `tateCohomology (Rep.res S.subtype M) r` vanishes. -/
theorem IsRelProjective.isZero_tateCohomology_res_of_bot {M : Rep.{u} k G}
    (hM : M.IsRelProjective (⊥ : Subgroup G)) (S : Subgroup G) [Fintype S] (r : ℤ) :
    IsZero (tateCohomology (Rep.res S.subtype M) r) := by
  obtain ⟨σ, hσ⟩ := isRelProjective_iff.mp hM
  let e : Rep.ind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype M) ≅
      Rep.indBot k G M.V :=
    (Rep.indFunctor k (⊥ : Subgroup G).subtype).mapIso (Rep.resBotIsoTrivial M)
  let σ' : M ⟶ Rep.indBot k G M.V := σ ≫ e.hom
  let ε' : Rep.indBot k G M.V ⟶ M :=
    e.inv ≫ (Rep.indResAdjunction k (⊥ : Subgroup G).subtype).counit.app M
  have hσ' : σ' ≫ ε' = 𝟙 M := by simp only [σ', ε', Category.assoc, Iso.hom_inv_id_assoc, hσ]
  let F := Rep.resFunctor (k := k) S.subtype ⋙ tateCohomologyFunctor r
  have hid : F.map σ' ≫ F.map ε' = 𝟙 (tateCohomology (Rep.res S.subtype M) r) := by
    change F.map σ' ≫ F.map ε' = 𝟙 (F.obj M)
    rw [← F.map_comp, hσ', F.map_id]
  have hzero : IsZero (F.obj (Rep.indBot k G M.V)) :=
    TauCeti.TateCohomology.isZero_res_indBot S M.V r
  rw [IsZero.iff_id_eq_zero, ← hid, hzero.eq_zero_of_tgt (F.map σ'), zero_comp]

/-- For a finite group `G`, any relatively `⊥`-projective representation `M : Rep k G` has
vanishing Tate cohomology in every integer degree `r : ℤ`. -/
theorem IsRelProjective.isZero_tateCohomology_of_bot [Fintype G] {M : Rep.{u} k G}
    (hM : M.IsRelProjective (⊥ : Subgroup G)) (r : ℤ) :
    IsZero (tateCohomology M r) := by
  have htop := hM.isZero_tateCohomology_res_of_bot ⊤ r
  have := (hM.mono (bot_le : (⊥ : Subgroup G) ≤ ⊤)).isSplitMono_tateCohomology_res r
  exact isZero_of_isSplitMono (TauCeti.TateCohomology.res M ⊤ r) htop

end FiniteGroup

end RelProjectiveHomological

end

end Rep
