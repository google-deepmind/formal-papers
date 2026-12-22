/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import PaperLib.AlgebraicTopology.SpectralSequence.DoubleComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Category.TopCat.Opens
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TauCeti.AlgebraicTopology.Singular.Cech
public import TauCeti.AlgebraicTopology.Singular.Cech.OrderedQuasiIso
public import TauCeti.AlgebraicTopology.Singular.Cech.SpectralSequence

import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.ShortComplex.Exact
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# The Čech–Mayer–Vietoris Five-Term Exact Sequence for Open Covers

This module specializes the first-quadrant double-complex five-term exact sequence and degree-2
vanishing criterion from `PaperLib.AlgebraicTopology.SpectralSequence.DoubleComplex` to
the ordered Čech–singular double complex `TauCeti.cechDoubleComplex U (ModuleCat.of R R)` of an
open cover `U : ι → Opens X` indexed by a linearly ordered type `ι`, over an arbitrary unital ring
`R`.

When every member `U i` is nonempty and every nonempty finite intersection `U_s = ⋂ i ∈ s, U i` is
path-connected, the bottom row `E¹_{•, 0}` identifies with the ordered simplicial chain complex of
the nerve `openCoverNerve U hU`, yielding `E²_{p, 0} ≅ H_p(|N(U)|; R)` and the exact sequence
`H_2(X; R) ⟶ H_2(|N(U)|; R) ⟶ cokernel (cechPairDiff U R) ⟶ H_1(X; R) ⟶ H_1(|N(U)|; R) ⟶ 0`,
together with surjectivity, non-surjectivity, cokernel, kernel, and `H_2`-vanishing corollaries.

## Main declarations

- `AlgebraicTopology.cechRowComplex`, `AlgebraicTopology.cechRowZeroComplexIsoNerveChains`,
  `AlgebraicTopology.cechRowZeroHomologyIsoNerveSingular`: nerve identification of `E¹_{•, 0}` and
  `E²_{p, 0}`.
- `AlgebraicTopology.cechE101IsoDirectSum`, `AlgebraicTopology.cechE111IsoDirectSum`,
  `AlgebraicTopology.cechPairDiff`, `AlgebraicTopology.cechCoverH1Map`,
  `AlgebraicTopology.cechCokerToH1`: explicit direct-sum identifications of
  `E¹_{0, 1}`, `E¹_{1, 1}`, `d¹`, and the cover inclusion map into `H_1(X; R)`.
- `AlgebraicTopology.cech_fiveTerm_exact_H2Nerve`,
  `AlgebraicTopology.cech_fiveTerm_exact_coker`,
  `AlgebraicTopology.cech_fiveTerm_exact_H1X`,
  `AlgebraicTopology.cech_fiveTerm_surjective_H1X`,
  `AlgebraicTopology.cechCokerSumH1IsoNerveH1`,
  `AlgebraicTopology.cech_surjective_sum_H1_of_nerve_H1_zero`,
  `AlgebraicTopology.cech_not_surjective_sum_H1_of_nerve_H1_nontrivial`,
  `AlgebraicTopology.cechKerCokerIsoNerveH2`,
  `AlgebraicTopology.cech_H2_eq_zero_of_rowZero_H2_zero`,
  `AlgebraicTopology.cech_H2_eq_zero`: Čech–Mayer–Vietoris five-term exact sequence and
  corollaries.

## References

* Nicholas Wawrykow, *Homology Generators and Relations for the Ordered Configuration Space of a
  Star Graph*, arXiv:2401.13821 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicTopology ComplexShape TauCeti
open scoped Finset DirectSum

universe v

namespace AlgebraicTopology

section CechRowComplex

variable {X : TopCat.{v}} {ι : Type v} [LinearOrder ι] (U : ι → Opens X) (R : Type v) [Ring R]

/-- The `q`-th row homology complex `E¹_{•, q}` of the ordered Čech–singular double complex of `U`
with coefficients in `R`. -/
abbrev cechRowComplex (q : ℕ) : ChainComplex (ModuleCat.{v} R) ℕ :=
  HomologicalComplex₂.rowHomologyComplex (cechDoubleComplex U (ModuleCat.of R R)) q

/-- Definitional unfolding of `AlgebraicTopology.cechRowComplex`. -/
theorem cechRowComplex_def (q : ℕ) :
    cechRowComplex U R q =
      HomologicalComplex₂.rowHomologyComplex (cechDoubleComplex U (ModuleCat.of R R)) q :=
  (rfl)

/-- Definitional identification of singular homology with homology of the singular chain complex. -/
theorem singularHomology_obj_eq (Y : TopCat.{v}) (q : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj Y =
      (((singularChainComplexFunctor (ModuleCat.{v} R)).obj (ModuleCat.of R R)).obj Y).homology q :=
  (rfl)

private lemma singularHomology_map_eq_homologyMap {Y Z : TopCat.{v}} (f : Y ⟶ Z) (q : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).map f ≫
        eqToHom (singularHomology_obj_eq R Z q) =
      eqToHom (singularHomology_obj_eq R Y q) ≫
        HomologicalComplex.homologyMap
          (((singularChainComplexFunctor (ModuleCat.{v} R)).obj (ModuleCat.of R R)).map f) q := by
  change HomologicalComplex.homologyMap _ q ≫ eqToHom rfl =
    eqToHom rfl ≫ HomologicalComplex.homologyMap _ q
  simp

/-- Summand inclusion `H_q(U_s; R) ⟶ (cechRowComplex U R q).X p` typed syntactically in
`singularHomologyFunctor` and `(cechRowComplex U R q).X p`. -/
private def cechRowSummandι (p q : ℕ) (s : {s : Finset ι // #s = p + 1}) :
    ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (s.val.inf U)) ⟶
      (cechRowComplex U R q).X p :=
  eqToHom (singularHomology_obj_eq R ((Opens.toTopCat X).obj (s.val.inf U)) q) ≫
    HomologicalComplex.homologyMap (cechDoubleComplexι U (ModuleCat.of R R) s) q ≫
    eqToHom (HomologicalComplex₂.rowHomologyComplex_X
      (cechDoubleComplex U (ModuleCat.of R R)) q p).symm

/-- Colimit cofan identifying `(cechRowComplex U R q).X p` as the coproduct of `H_q(U_s; R)`. -/
private def isColimitCechRowCofan (p q : ℕ) :
    IsColimit (Cofan.mk ((cechRowComplex U R q).X p) (cechRowSummandι U R p q)) :=
  IsColimit.ofIsoColimit
    (isColimitCofanMkObjOfIsColimit
      (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (down ℕ) q)
      (fun s : {s : Finset ι // #s = p + 1} ↦
        (cechSingularChains U (ModuleCat.of R R)).obj (op s.val)) _
      (isColimitCechDoubleComplexCofan U (ModuleCat.of R R) p))
    (Cocone.ext (eqToIso (HomologicalComplex₂.rowHomologyComplex_X
      (cechDoubleComplex U (ModuleCat.of R R)) q p).symm) fun j ↦ by
      change HomologicalComplex.homologyMap (cechDoubleComplexι U (ModuleCat.of R R) j.as) q ≫
          eqToHom (HomologicalComplex₂.rowHomologyComplex_X
            (cechDoubleComplex U (ModuleCat.of R R)) q p).symm =
        eqToHom rfl ≫ _
      simp)

private lemma cechRowSummandι_comp_d (p q : ℕ) (s : {s : Finset ι // #s = p + 1 + 1}) :
    cechRowSummandι U R (p + 1) q s ≫ (cechRowComplex U R q).d (p + 1) p =
      ∑ i : s.val, ((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
        (((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).map
            ((Opens.toTopCat X).map
              (homOfLE (Finset.inf_mono (f := U) (s.val.erase_subset i.val)))) ≫
          cechRowSummandι U R p q
            ⟨s.val.erase i,
              by rw [Finset.card_erase_of_mem i.property, s.property, Nat.add_sub_cancel]⟩) := by
  simp only [cechRowSummandι, cechRowComplex, HomologicalComplex₂.rowHomologyComplex_d,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← HomologicalComplex.homologyMap_comp_assoc, ι_cechDoubleComplex_d]
  have hmap :
      HomologicalComplex.homologyMap
          (∑ i : s.val, ((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
            (cechSingularChains U (ModuleCat.of R R)).map (homOfLE (s.val.erase_subset i.val)).op ≫
              cechDoubleComplexι U (ModuleCat.of R R)
                ⟨s.val.erase i, by
                  rw [Finset.card_erase_of_mem i.property, s.property, Nat.add_sub_cancel]⟩) q =
        ∑ i : s.val, ((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
          (HomologicalComplex.homologyMap
              ((cechSingularChains U (ModuleCat.of R R)).map
                (homOfLE (s.val.erase_subset i.val)).op) q ≫
            HomologicalComplex.homologyMap (cechDoubleComplexι U (ModuleCat.of R R)
              ⟨s.val.erase i, by
                rw [Finset.card_erase_of_mem i.property, s.property, Nat.add_sub_cancel]⟩)
              q) := by
    change (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (down ℕ) q).map _ = _
    rw [Functor.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Functor.map_zsmul, Functor.map_comp]; rfl
  rw [hmap, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, ← Category.assoc (eqToHom _),
    ← singularHomology_map_eq_homologyMap R
      ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U) (s.val.erase_subset i.val)))) q,
    Category.assoc]

/-! #### Nerve identification of `E¹_{•, 0}` and `E²_{p, 0}` -/

private lemma card_filter_lt_vertexEmbedding {K : AbstractSimplicialComplex ι} {n : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell K n) (j : Fin (n + 1)) :
    (c.val.val.filter (· < c.vertexEmbedding j)).card = (j : ℕ) := by
  have himg :
      c.val.val.filter (· < c.vertexEmbedding j) = (Finset.Iio j).image c.vertexEmbedding := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    exact ⟨fun ⟨hk, hlt⟩ ↦
        let ⟨i, _, hi⟩ := Finset.mem_image.mp (c.image_vertexEmbedding.symm ▸ hk)
        ⟨i, c.strictMono_vertexEmbedding.lt_iff_lt.mp (hi ▸ hlt), hi⟩,
      fun ⟨i, hi, hk⟩ ↦ hk ▸ ⟨c.vertexEmbedding_mem i, c.strictMono_vertexEmbedding hi⟩⟩
  rw [himg, Finset.card_image_of_injective _ c.vertexEmbedding.injective, Fin.card_Iio]

private def cechRowZeroSummandToNerve (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty) (p : ℕ)
    (s : {s : Finset ι // #s = p + 1}) :
    ((singularHomologyFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (s.val.inf U)) ⟶
      ModuleCat.of R (OrderedSimplicialChain (AbstractSimplicialComplex.openCoverNerve U hU) R p) :=
  by
    classical
    exact if hne : ((s.val.inf U : Opens X) : Set X).Nonempty then
      ((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
        ModuleCat.ofHom (Finsupp.lsingle (R := R)
          (⟨⟨s.val, (AbstractSimplicialComplex.mem_openCoverNerve (U := U) (hU := hU)).mpr
            ⟨Finset.card_pos.mp (by rw [s.property]; omega), hne⟩⟩, s.property⟩ :
            AbstractSimplicialComplex.RealizationCell
              (AbstractSimplicialComplex.openCoverNerve U hU) p) :
          R →ₗ[R] OrderedSimplicialChain (AbstractSimplicialComplex.openCoverNerve U hU) R p)
    else 0

omit [LinearOrder ι] in
private lemma cechRowZeroSummandToNerve_of_nonempty
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty) (p : ℕ)
    (s : {s : Finset ι // #s = p + 1}) (hne : ((s.val.inf U : Opens X) : Set X).Nonempty) :
    cechRowZeroSummandToNerve U R hU p s =
      ((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
        ModuleCat.ofHom (Finsupp.lsingle (R := R)
          (⟨⟨s.val, (AbstractSimplicialComplex.mem_openCoverNerve (U := U) (hU := hU)).mpr
            ⟨Finset.card_pos.mp (by rw [s.property]; omega), hne⟩⟩, s.property⟩ :
            AbstractSimplicialComplex.RealizationCell
              (AbstractSimplicialComplex.openCoverNerve U hU) p) :
          R →ₗ[R] OrderedSimplicialChain (AbstractSimplicialComplex.openCoverNerve U hU) R p) := by
  classical
  exact dite_eq_left hne

private def cechRowZeroCellPt (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty) {p : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell
      (AbstractSimplicialComplex.openCoverNerve U hU) p) :
    (Opens.toTopCat X).obj (c.val.val.inf U) :=
  let hne :=
    ((AbstractSimplicialComplex.mem_openCoverNerve (U := U) (hU := hU)).mp c.val.property).2
  ⟨hne.some, hne.some_mem⟩

private def cechRowZeroNerveInv (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty) (p : ℕ) :
    ModuleCat.of R (OrderedSimplicialChain (AbstractSimplicialComplex.openCoverNerve U hU) R p) ⟶
      (cechRowComplex U R 0).X p :=
  ModuleCat.ofHom (Finsupp.linearCombination R fun c ↦
    cechRowSummandι U R p 0 ⟨c.val.val, c.property⟩
      (singularHomology₀Section (ModuleCat.of R R) (cechRowZeroCellPt U hU c) (1 : R)))

/-- **Nerve identification of `E¹_{•, 0}`.** If every member `U i` is nonempty and every nonempty
finite intersection `⋂ i ∈ s, U i` is path-connected, then `cechRowComplex U R 0` is canonically
isomorphic to `orderedSimplicialChainComplex (openCoverNerve U hU) R`. -/
def cechRowZeroComplexIsoNerveChains
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hconn : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      PathConnectedSpace ↥((s.inf U : Opens X) : Set X)) :
    cechRowComplex U R 0 ≅
      orderedSimplicialChainComplex (AbstractSimplicialComplex.openCoverNerve U hU) R :=
  let eX (p : ℕ) :
      (cechRowComplex U R 0).X p ≅
        (orderedSimplicialChainComplex (AbstractSimplicialComplex.openCoverNerve U hU) R).X p :=
    { hom := Cofan.IsColimit.desc (isColimitCechRowCofan U R p 0)
        (fun s ↦ cechRowZeroSummandToNerve U R hU p s ≫
          eqToHom (orderedSimplicialChainComplex_X R p).symm)
      inv := eqToHom (orderedSimplicialChainComplex_X R p) ≫ cechRowZeroNerveInv U R hU p
      hom_inv_id := by
        refine Cofan.IsColimit.hom_ext (isColimitCechRowCofan U R p 0) _ _ fun s ↦ ?_
        have hfac := Cofan.IsColimit.fac (isColimitCechRowCofan U R p 0)
          (fun t ↦ cechRowZeroSummandToNerve U R hU p t ≫
            eqToHom (orderedSimplicialChainComplex_X R p).symm) s
        rw [cofan_mk_inj] at hfac
        change cechRowSummandι U R p 0 s ≫ _ ≫ _ = cechRowSummandι U R p 0 s ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, hfac, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
        by_cases hne : ((s.val.inf U : Opens X) : Set X).Nonempty
        · have : PathConnectedSpace ((Opens.toTopCat X).obj (s.val.inf U)) :=
            hconn s.val (Finset.card_pos.mp (by rw [s.property]; omega)) hne
          rw [cechRowZeroSummandToNerve_of_nonempty U R hU p s hne, Category.assoc]
          let cs : AbstractSimplicialComplex.RealizationCell
              (AbstractSimplicialComplex.openCoverNerve U hU) p :=
            ⟨⟨s.val, (AbstractSimplicialComplex.mem_openCoverNerve (U := U) (hU := hU)).mpr
              ⟨Finset.card_pos.mp (by rw [s.property]; omega), hne⟩⟩, s.property⟩
          have hlin : ModuleCat.ofHom (Finsupp.lsingle (R := R) cs :
                R →ₗ[R] OrderedSimplicialChain
                  (AbstractSimplicialComplex.openCoverNerve U hU) R p) ≫
              cechRowZeroNerveInv U R hU p =
            singularHomology₀Section (ModuleCat.of R R) (cechRowZeroCellPt U hU cs) ≫
              cechRowSummandι U R p 0 s := by
            apply ModuleCat.hom_ext; refine LinearMap.ext_ring ?_
            simp only [cechRowZeroNerveInv, ModuleCat.hom_comp, LinearMap.comp_apply,
              ModuleCat.hom_ofHom, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
              one_smul]; rfl
          rw [hlin, ← Category.assoc, singularHomology₀ε_singularHomology₀Section, Category.id_comp]
        · have : IsEmpty ((Opens.toTopCat X).obj (s.val.inf U)) := ⟨fun x ↦ hne ⟨x.val, x.property⟩⟩
          exact (TauCeti.isZero_singularHomology_of_isEmpty (ModuleCat.of R R) _ 0).eq_of_src _ _
      inv_hom_id := by
        rw [Category.assoc, ← cancel_epi (eqToHom (orderedSimplicialChainComplex_X R p).symm),
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id,
          ← cancel_mono (eqToHom (orderedSimplicialChainComplex_X R p))]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl]
        apply ModuleCat.hom_ext
        refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
        simp only [cechRowZeroNerveInv, ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.hom_ofHom, Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul,
          ModuleCat.hom_id, LinearMap.id_apply]
        have hfac := Cofan.IsColimit.fac (isColimitCechRowCofan U R p 0)
          (fun t ↦ cechRowZeroSummandToNerve U R hU p t ≫
            eqToHom (orderedSimplicialChainComplex_X R p).symm) ⟨c.val.val, c.property⟩
        rw [cofan_mk_inj] at hfac
        have hne :=
          ((AbstractSimplicialComplex.mem_openCoverNerve (U := U) (hU := hU)).mp c.val.property).2
        have hfac' : cechRowSummandι U R p 0 ⟨c.val.val, c.property⟩ ≫
            (Cofan.IsColimit.desc (isColimitCechRowCofan U R p 0)
              (fun t ↦ cechRowZeroSummandToNerve U R hU p t ≫
                eqToHom (orderedSimplicialChainComplex_X R p).symm) ≫
              eqToHom (orderedSimplicialChainComplex_X R p)) =
            cechRowZeroSummandToNerve U R hU p ⟨c.val.val, c.property⟩ := by
          rw [← Category.assoc, hfac, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        have hx := ConcreteCategory.congr_hom hfac'
          (singularHomology₀Section (ModuleCat.of R R) (cechRowZeroCellPt U hU c) (1 : R))
        refine hx.trans ?_
        rw [cechRowZeroSummandToNerve_of_nonempty U R hU p ⟨c.val.val, c.property⟩ hne,
          ModuleCat.comp_apply]
        have hε := ConcreteCategory.congr_hom
          (singularHomology₀Section_singularHomology₀ε (ModuleCat.of R R)
            (cechRowZeroCellPt U hU c)) (1 : R)
        rw [ModuleCat.comp_apply, ModuleCat.id_apply] at hε
        rw [hε]; rfl }
  HomologicalComplex.Hom.isoOfComponents eX (by
    rintro _ p rfl
    refine Cofan.IsColimit.hom_ext (isColimitCechRowCofan U R (p + 1) 0) _ _ fun s ↦ ?_
    rw [← cancel_mono (eqToHom (orderedSimplicialChainComplex_X R p)), cofan_mk_inj]
    by_cases hne : ((s.val.inf U : Opens X) : Set X).Nonempty
    · let c : AbstractSimplicialComplex.RealizationCell
          (AbstractSimplicialComplex.openCoverNerve U hU) (p + 1) :=
        ⟨⟨s.val, (AbstractSimplicialComplex.mem_openCoverNerve (U := U) (hU := hU)).mpr
          ⟨Finset.card_pos.mp (by rw [s.property]; omega), hne⟩⟩, s.property⟩
      have hfacL := Cofan.IsColimit.fac (isColimitCechRowCofan U R (p + 1) 0)
        (fun t ↦ cechRowZeroSummandToNerve U R hU (p + 1) t ≫
          eqToHom (orderedSimplicialChainComplex_X R (p + 1)).symm) s
      rw [cofan_mk_inj] at hfacL
      have hL : (cechRowSummandι U R (p + 1) 0 s ≫ (eX (p + 1)).hom ≫
            (orderedSimplicialChainComplex (AbstractSimplicialComplex.openCoverNerve U hU) R).d
              (p + 1) p) ≫ eqToHom (orderedSimplicialChainComplex_X R p) =
          ((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
            ModuleCat.ofHom (Finsupp.lsingle (R := R) c :
              R →ₗ[R] OrderedSimplicialChain
                (AbstractSimplicialComplex.openCoverNerve U hU) R (p + 1)) ≫
            ModuleCat.ofHom (OrderedSimplicialChain.boundary R p) := by
        dsimp only [eX]
        rw [orderedSimplicialChainComplex_d, Category.assoc, Category.assoc, Category.assoc,
          Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, ← Category.assoc,
          ← Category.assoc, hfacL, Category.assoc, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp,
          cechRowZeroSummandToNerve_of_nonempty U R hU (p + 1) s hne, Category.assoc]
      have hR : (cechRowSummandι U R (p + 1) 0 s ≫
          (cechRowComplex U R 0).d (p + 1) p ≫ (eX p).hom) ≫
            eqToHom (orderedSimplicialChainComplex_X R p) =
          ((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
            ∑ i : s.val, ((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
              ModuleCat.ofHom (Finsupp.lsingle (R := R)
                (⟨⟨s.val.erase i,
                  (AbstractSimplicialComplex.mem_openCoverNerve (U := U) (hU := hU)).mpr
                    ⟨Finset.card_pos.mp
                      (by rw [Finset.card_erase_of_mem i.property, s.property]; omega),
                      hne.mono (Finset.inf_mono (f := U) (s.val.erase_subset i.val))⟩⟩,
                  by rw [Finset.card_erase_of_mem i.property, s.property, Nat.add_sub_cancel]⟩ :
                  AbstractSimplicialComplex.RealizationCell
                    (AbstractSimplicialComplex.openCoverNerve U hU) p) :
                R →ₗ[R] OrderedSimplicialChain
                  (AbstractSimplicialComplex.openCoverNerve U hU) R p) := by
        rw [← Category.assoc (cechRowSummandι U R (p + 1) 0 s), cechRowSummandι_comp_d,
          Preadditive.sum_comp, Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
        congr 1
        let si : {t : Finset ι // #t = p + 1} :=
          ⟨s.val.erase i,
            by rw [Finset.card_erase_of_mem i.property, s.property, Nat.add_sub_cancel]⟩
        have hfacR := Cofan.IsColimit.fac (isColimitCechRowCofan U R p 0)
          (fun t ↦ cechRowZeroSummandToNerve U R hU p t ≫
            eqToHom (orderedSimplicialChainComplex_X R p).symm) si
        rw [cofan_mk_inj] at hfacR
        have hnei : ((si.val.inf U : Opens X) : Set X).Nonempty :=
          hne.mono (Finset.inf_mono (f := U) (s.val.erase_subset i.val))
        dsimp only [eX]
        rw [Category.assoc, Category.assoc, ← Category.assoc (cechRowSummandι U R p 0 si),
          hfacR, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
          cechRowZeroSummandToNerve_of_nonempty U R hU p si hnei, ← Category.assoc,
          singularHomologyMap_singularHomology₀ε]
      rw [hL, hR]
      congr 1
      apply ModuleCat.hom_ext; refine LinearMap.ext_ring ?_
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        Finsupp.lsingle_apply, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
        LinearMap.smul_apply, OrderedSimplicialChain.boundary_single]
      let e : Fin (p + 2) ≃ s.val :=
        Equiv.ofBijective (fun j ↦ ⟨c.vertexEmbedding j, c.vertexEmbedding_mem j⟩)
          ⟨fun a b hab ↦ c.vertexEmbedding.injective (congrArg Subtype.val hab),
           fun ⟨k, hk⟩ ↦
             let ⟨j, _, hj⟩ := Finset.mem_image.mp (c.image_vertexEmbedding.symm ▸ hk)
             ⟨j, Subtype.ext hj⟩⟩
      symm
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcard : #{k ∈ s.val | k < (e j).val} = (j : ℕ) := card_filter_lt_vertexEmbedding c j
      rw [hcard, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
      congr 1
      change Finsupp.single _ (1 : R) = Finsupp.single _ (1 : R)
      congr 1
      exact AbstractSimplicialComplex.RealizationCell.ext (c.face_val j).symm
    · have : IsEmpty ((Opens.toTopCat X).obj (s.val.inf U)) := ⟨fun x ↦ hne ⟨x.val, x.property⟩⟩
      exact (TauCeti.isZero_singularHomology_of_isEmpty (ModuleCat.of R R) _ 0).eq_of_src _ _)

/-- **Nerve identification of `E²_{p, 0}`.** If every member `U i` is nonempty and every nonempty
finite intersection is path-connected, then `(cechRowComplex U R 0).homology p` is canonically
isomorphic to `H_p(|openCoverNerve U hU|; R)`. -/
def cechRowZeroHomologyIsoNerveSingular
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hconn : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      PathConnectedSpace ↥((s.inf U : Opens X) : Set X)) (p : ℕ) :
    (cechRowComplex U R 0).homology p ≅
      ((singularHomologyFunctor (ModuleCat.{v} R) p).obj (ModuleCat.of R R)).obj
        (TopCat.of (AbstractSimplicialComplex.Realization
          (AbstractSimplicialComplex.openCoverNerve U hU))) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (down ℕ) p).mapIso
      (cechRowZeroComplexIsoNerveChains U R hU hconn) ≪≫
    orderedSimplicialHomologyIsoSingularHomology (AbstractSimplicialComplex.openCoverNerve U hU) R p

/-! #### Explicit direct-sum identifications of `E¹_{0, q}`, `E¹_{1, q}`, and `d¹` -/

private def reindexCofanIsoDirectSum {α β : Type v} [DecidableEq β]
    {F : α → ModuleCat.{v} R} {G : β → ModuleCat.{v} R} {P : ModuleCat.{v} R}
    {f : ∀ a, F a ⟶ P} (hP : IsColimit (Cofan.mk P f))
    (e : α ≃ β) (hFG : ∀ a, F a = G (e a)) :
    P ≅ ModuleCat.of R (⨁ b : β, G b) where
  hom := Cofan.IsColimit.desc hP fun a ↦
    eqToHom (hFG a) ≫ ModuleCat.ofHom (DirectSum.lof R β (fun b ↦ G b) (e a))
  inv := ModuleCat.ofHom <| DirectSum.toModule R β P fun b ↦
    (eqToHom ((hFG (e.symm b)).trans (congrArg G (e.apply_symm_apply b))).symm ≫
      f (e.symm b)).hom
  hom_inv_id := by
    refine Cofan.IsColimit.hom_ext hP _ _ fun a ↦ ?_
    have hfac := Cofan.IsColimit.fac hP (fun a' ↦
      eqToHom (hFG a') ≫ ModuleCat.ofHom (DirectSum.lof R β (fun b ↦ G b) (e a'))) a
    rw [cofan_mk_inj] at hfac
    change f a ≫ _ = f a ≫ 𝟙 P
    rw [Category.comp_id, ← Category.assoc, hfac, Category.assoc]
    have hcomp :
        ModuleCat.ofHom (DirectSum.lof R β (fun b ↦ G b) (e a)) ≫
            ModuleCat.ofHom (DirectSum.toModule R β P fun b ↦
              (eqToHom ((hFG (e.symm b)).trans (congrArg G (e.apply_symm_apply b))).symm ≫
                f (e.symm b)).hom) =
          eqToHom ((hFG (e.symm (e a))).trans (congrArg G (e.apply_symm_apply (e a)))).symm ≫
            f (e.symm (e a)) := by
      apply ModuleCat.hom_ext; apply LinearMap.ext fun x ↦ ?_
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
      exact DirectSum.toModule_lof (ι := β) R (M := fun b ↦ G b) (N := P) (e a) x
    rw [hcomp, ← Category.assoc]
    have hgen : ∀ (a' : α) (ha' : a' = a) (heq : G (e a) = F a'),
        eqToHom (hFG a) ≫ eqToHom heq ≫ f a' = f a := by rintro a' rfl heq; simp
    simpa only [Category.assoc] using hgen (e.symm (e a)) (e.symm_apply_apply a) _
  inv_hom_id := by
    apply ModuleCat.hom_ext
    refine DirectSum.linearMap_ext _ fun b ↦ LinearMap.ext fun x ↦ ?_
    change (Cofan.IsColimit.desc hP fun a ↦
        eqToHom (hFG a) ≫ ModuleCat.ofHom (DirectSum.lof R β (fun b ↦ G b) (e a)))
      ((DirectSum.toModule R β P fun b ↦
        (eqToHom ((hFG (e.symm b)).trans (congrArg G (e.apply_symm_apply b))).symm ≫
          f (e.symm b)).hom) (DirectSum.lof R β (fun b ↦ G b) b x)) =
      DirectSum.lof R β (fun b ↦ G b) b x
    rw [DirectSum.toModule_lof (ι := β) R (M := fun b ↦ G b) (N := P) b x]
    have hfac := Cofan.IsColimit.fac hP (fun a' ↦
      eqToHom (hFG a') ≫ ModuleCat.ofHom (DirectSum.lof R β (fun b ↦ G b) (e a'))) (e.symm b)
    rw [cofan_mk_inj] at hfac
    have hcomp := ConcreteCategory.congr_hom hfac
      (eqToHom ((hFG (e.symm b)).trans (congrArg G (e.apply_symm_apply b))).symm x)
    change (Cofan.IsColimit.desc hP fun a ↦
        eqToHom (hFG a) ≫ ModuleCat.ofHom (DirectSum.lof R β (fun b ↦ G b) (e a)))
      ((f (e.symm b)) ((eqToHom
        ((hFG (e.symm b)).trans (congrArg G (e.apply_symm_apply b))).symm) x)) =
      (eqToHom (hFG (e.symm b)) ≫
        ModuleCat.ofHom (DirectSum.lof R β (fun b ↦ G b) (e (e.symm b))))
        ((eqToHom ((hFG (e.symm b)).trans (congrArg G (e.apply_symm_apply b))).symm) x) at hcomp
    change (Cofan.IsColimit.desc hP fun a ↦
        eqToHom (hFG a) ≫ ModuleCat.ofHom (DirectSum.lof R β (fun b ↦ G b) (e a)))
      ((f (e.symm b)) ((eqToHom
        ((hFG (e.symm b)).trans (congrArg G (e.apply_symm_apply b))).symm) x)) = _
    rw [hcomp]
    have hgen : ∀ (b' : β) (hb' : b' = b) (heq : G b = F (e.symm b)) (heq2 : F (e.symm b) = G b'),
        (eqToHom heq2 ≫ ModuleCat.ofHom (DirectSum.lof R β (fun b ↦ G b) b'))
          ((eqToHom heq) x) = DirectSum.lof R β (fun b ↦ G b) b x := by
      rintro b' rfl heq heq2
      have hx := ConcreteCategory.congr_hom (show eqToHom heq ≫ eqToHom heq2 = 𝟙 _ by simp) x
      rw [ModuleCat.comp_apply, ModuleCat.id_apply] at hx
      rw [ModuleCat.comp_apply, hx]; rfl
    exact hgen (e (e.symm b)) (e.apply_symm_apply b) _ _

private lemma lof_reindexCofanIsoDirectSum_inv {α β : Type v} [DecidableEq β]
    {F : α → ModuleCat.{v} R} {G : β → ModuleCat.{v} R} {P : ModuleCat.{v} R}
    {f : ∀ a, F a ⟶ P} (hP : IsColimit (Cofan.mk P f))
    (e : α ≃ β) (hFG : ∀ a, F a = G (e a)) (a : α) :
    ModuleCat.ofHom (DirectSum.lof R β (fun b ↦ G b) (e a)) ≫
        (reindexCofanIsoDirectSum R hP e hFG).inv =
      eqToHom (hFG a).symm ≫ f a := by
  apply ModuleCat.hom_ext; apply LinearMap.ext fun x ↦ ?_
  change (DirectSum.toModule R β P fun b ↦
      (eqToHom ((hFG (e.symm b)).trans (congrArg G (e.apply_symm_apply b))).symm ≫
        f (e.symm b)).hom) (DirectSum.lof R β (fun b ↦ G b) (e a) x) =
    (eqToHom (hFG a).symm ≫ f a) x
  rw [DirectSum.toModule_lof (ι := β) R (M := fun b ↦ G b) (N := P) (e a) x]
  have hgen : ∀ (a' : α) (ha' : a' = a) (heq : G (e a) = F a'),
      (eqToHom heq ≫ f a') x = (eqToHom (hFG a).symm ≫ f a) x := by rintro a' rfl heq; rfl
  exact hgen (e.symm (e a)) (e.symm_apply_apply a) _

private def singletonFinsetEquiv : {s : Finset ι // #s = 0 + 1} ≃ ι where
  toFun s := (Finset.card_eq_one.mp s.property).choose
  invFun i := ⟨{i}, Finset.card_singleton i⟩
  left_inv s := Subtype.ext (Finset.card_eq_one.mp s.property).choose_spec.symm
  right_inv i := Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm

private def pairFinsetEquiv : {s : Finset ι // #s = 1 + 1} ≃ {p : ι × ι // p.1 < p.2} where
  toFun s :=
    let hne : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; omega)
    ⟨(s.val.min' hne, s.val.max' hne), lt_of_le_of_ne (Finset.min'_le s.val _ (s.val.max'_mem hne))
      fun heq ↦ by
        have hcard := Finset.card_le_card (s := s.val) (t := {s.val.min' hne}) fun x hx ↦ by
          rw [Finset.mem_singleton]
          exact le_antisymm ((s.val.le_max' x hx).trans heq.symm.le) (s.val.min'_le x hx)
        rw [s.property, Finset.card_singleton] at hcard; omega⟩
  invFun p := ⟨{p.val.1, p.val.2}, Finset.card_pair p.property.ne⟩
  left_inv s := by
    apply Subtype.ext
    have hne : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; omega)
    have hlt : s.val.min' hne < s.val.max' hne :=
      lt_of_le_of_ne (Finset.min'_le s.val _ (s.val.max'_mem hne)) fun heq ↦ by
        have hcard := Finset.card_le_card (s := s.val) (t := {s.val.min' hne}) fun x hx ↦ by
          rw [Finset.mem_singleton]
          exact le_antisymm ((s.val.le_max' x hx).trans heq.symm.le) (s.val.min'_le x hx)
        rw [s.property, Finset.card_singleton] at hcard; omega
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by rw [Finset.card_pair hlt.ne, s.property])
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact s.val.min'_mem hne
    · rw [Finset.mem_singleton.mp hx]; exact s.val.max'_mem hne
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · exact le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
        (Finset.le_min' _ (Finset.insert_nonempty _ _) _ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact le_rfl
          · rw [Finset.mem_singleton.mp hx]; exact p.property.le)
    · exact le_antisymm
        (Finset.max'_le _ (Finset.insert_nonempty _ _) _ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact p.property.le
          · rw [Finset.mem_singleton.mp hx])
        (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

omit [LinearOrder ι] in
private lemma singletonFinset_inf_eq (s : {s : Finset ι // #s = 0 + 1}) :
    s.val.inf U = U (singletonFinsetEquiv s) := by
  have hs : s.val = {singletonFinsetEquiv s} := (Finset.card_eq_one.mp s.property).choose_spec
  rw [hs, Finset.inf_singleton]

private lemma pairFinset_inf_eq (s : {s : Finset ι // #s = 1 + 1}) :
    s.val.inf U = U (pairFinsetEquiv s).val.1 ⊓ U (pairFinsetEquiv s).val.2 := by
  have hs : s.val = {(pairFinsetEquiv s).val.1, (pairFinsetEquiv s).val.2} :=
    (congrArg Subtype.val (pairFinsetEquiv.left_inv s)).symm
  rw [hs, Finset.inf_insert, Finset.inf_singleton]

/-- Inclusion of `U i` into `X` on `H_q(-; R)`. -/
def cechOpenHInclusion (q : ℕ) (i : ι) :
    ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (U i)) ⟶
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj X :=
  ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).map
    (Opens.inclusion' (U i))

omit [LinearOrder ι] in
/-- Definitional unfolding of `AlgebraicTopology.cechOpenHInclusion`. -/
theorem cechOpenHInclusion_def (q : ℕ) (i : ι) :
    cechOpenHInclusion U R q i =
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).map
        (Opens.inclusion' (U i)) := by
  rw [cechOpenHInclusion]

/-- Inclusion of `U i ⊓ U j` into `U i` on `H_q(-; R)`. -/
def cechPairHInclusionLeft (q : ℕ) (i j : ι) :
    ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (U i ⊓ U j)) ⟶
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (U i)) :=
  ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).map
    ((Opens.toTopCat X).map (homOfLE inf_le_left))

omit [LinearOrder ι] in
/-- Definitional unfolding of `AlgebraicTopology.cechPairHInclusionLeft`. -/
theorem cechPairHInclusionLeft_def (q : ℕ) (i j : ι) :
    cechPairHInclusionLeft U R q i j =
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).map
        ((Opens.toTopCat X).map (homOfLE inf_le_left)) := by
  rw [cechPairHInclusionLeft]

/-- Inclusion of `U i ⊓ U j` into `U j` on `H_q(-; R)`. -/
def cechPairHInclusionRight (q : ℕ) (i j : ι) :
    ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (U i ⊓ U j)) ⟶
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (U j)) :=
  ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).map
    ((Opens.toTopCat X).map (homOfLE inf_le_right))

omit [LinearOrder ι] in
/-- Definitional unfolding of `AlgebraicTopology.cechPairHInclusionRight`. -/
theorem cechPairHInclusionRight_def (q : ℕ) (i j : ι) :
    cechPairHInclusionRight U R q i j =
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).map
        ((Opens.toTopCat X).map (homOfLE inf_le_right)) := by
  rw [cechPairHInclusionRight]

/-- Explicit direct-sum identification `E¹_{0, q} ≅ ⨁ i : ι, H_q(U i; R)`. -/
def cechE10qIsoDirectSum (q : ℕ) :
    (cechRowComplex U R q).X 0 ≅
      ModuleCat.of R (⨁ i : ι,
        ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj (U i))) :=
  reindexCofanIsoDirectSum R
    (F := fun s : {s : Finset ι // #s = 0 + 1} ↦
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (s.val.inf U)))
    (G := fun i : ι ↦
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (U i)))
    (isColimitCechRowCofan U R 0 q)
    singletonFinsetEquiv
    fun s ↦ congrArg (fun V ↦
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj V)) (singletonFinset_inf_eq U s)

/-- Explicit direct-sum identification `E¹_{0, 1} ≅ ⨁ i : ι, H_1(U i; R)`. -/
abbrev cechE101IsoDirectSum :
    (cechRowComplex U R 1).X 0 ≅
      ModuleCat.of R (⨁ i : ι,
        ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj (U i))) :=
  cechE10qIsoDirectSum U R 1

/-- Explicit direct-sum identification
`E¹_{1, q} ≅ ⨁ (p : {p : ι × ι // p.1 < p.2}), H_q(U p.1 ⊓ U p.2; R)`. -/
def cechE11qIsoDirectSum (q : ℕ) :
    (cechRowComplex U R q).X 1 ≅
      ModuleCat.of R (⨁ p : {p : ι × ι // p.1 < p.2},
        ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj (U p.val.1 ⊓ U p.val.2))) :=
  reindexCofanIsoDirectSum R
    (F := fun s : {s : Finset ι // #s = 1 + 1} ↦
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (s.val.inf U)))
    (G := fun p : {p : ι × ι // p.1 < p.2} ↦
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (U p.val.1 ⊓ U p.val.2)))
    (isColimitCechRowCofan U R 1 q)
    pairFinsetEquiv
    fun s ↦ congrArg (fun V ↦
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj V)) (pairFinset_inf_eq U s)

/-- Explicit direct-sum identification `E¹_{1, 1} ≅ ⨁ (i < j), H_1(U i ⊓ U j; R)`. -/
abbrev cechE111IsoDirectSum :
    (cechRowComplex U R 1).X 1 ≅
      ModuleCat.of R (⨁ p : {p : ι × ι // p.1 < p.2},
        ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj (U p.val.1 ⊓ U p.val.2))) :=
  cechE11qIsoDirectSum U R 1

/-- The explicit pairwise-intersection differential
`⨁ (i < j), H_1(U i ⊓ U j; R) ⟶ ⨁ i, H_1(U i; R)`. -/
def cechPairDiff :
    ModuleCat.of R (⨁ p : {p : ι × ι // p.1 < p.2},
        ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj (U p.val.1 ⊓ U p.val.2))) ⟶
      ModuleCat.of R (⨁ i : ι,
        ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj (U i))) :=
  ModuleCat.ofHom <| DirectSum.toModule R {p : ι × ι // p.1 < p.2} _ fun p ↦
    (DirectSum.lof R ι _ p.val.2).comp (cechPairHInclusionRight U R 1 p.val.1 p.val.2).hom -
      (DirectSum.lof R ι _ p.val.1).comp (cechPairHInclusionLeft U R 1 p.val.1 p.val.2).hom

/-- Evaluation of `cechPairDiff` on a summand `(i < j)`. -/
@[simp]
theorem cechPairDiff_lof (p : {p : ι × ι // p.1 < p.2})
    (x : ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
      ((Opens.toTopCat X).obj (U p.val.1 ⊓ U p.val.2))) :
    cechPairDiff U R (DirectSum.lof R {p : ι × ι // p.1 < p.2} _ p x) =
      DirectSum.lof R ι _ p.val.2 (cechPairHInclusionRight U R 1 p.val.1 p.val.2 x) -
        DirectSum.lof R ι _ p.val.1 (cechPairHInclusionLeft U R 1 p.val.1 p.val.2 x) := by
  simp [cechPairDiff]

/-- The sum of inclusion-induced maps `⨁ i, H_1(U i; R) ⟶ H_1(X; R)`. -/
def cechCoverH1Map :
    ModuleCat.of R (⨁ i : ι,
        ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj (U i))) ⟶
      ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj X :=
  ModuleCat.ofHom <| DirectSum.toModule R ι
    (((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj X)
    fun i ↦ (cechOpenHInclusion U R 1 i).hom

/-- Evaluation of `cechCoverH1Map` on a summand `i : ι`. -/
@[simp]
theorem cechCoverH1Map_lof (i : ι)
    (x : ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
      ((Opens.toTopCat X).obj (U i))) :
    cechCoverH1Map U R (DirectSum.lof R ι _ i x) = cechOpenHInclusion U R 1 i x :=
  DirectSum.toModule_lof (ι := ι) R
    (M := fun j ↦ ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
      ((Opens.toTopCat X).obj (U j)))
    (N := ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj X) i x

private lemma lof_cechE101IsoDirectSum_inv (i : ι) :
    ModuleCat.ofHom (DirectSum.lof R ι _ i) ≫ (cechE101IsoDirectSum U R).inv =
      eqToHom (congrArg (fun V ↦
        ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj V)) (Finset.inf_singleton (b := i) (f := U)).symm) ≫
      cechRowSummandι U R 0 1 ⟨{i}, Finset.card_singleton i⟩ := by
  let H1 : Opens X → ModuleCat.{v} R := fun V ↦
    ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
      ((Opens.toTopCat X).obj V)
  have h :
      ModuleCat.ofHom (DirectSum.lof R ι (fun j ↦ H1 (U j))
          (singletonFinsetEquiv ⟨{i}, Finset.card_singleton i⟩)) ≫
          (cechE101IsoDirectSum U R).inv =
        eqToHom (congrArg H1 (singletonFinset_inf_eq U ⟨{i}, Finset.card_singleton i⟩)).symm ≫
        cechRowSummandι U R 0 1 ⟨{i}, Finset.card_singleton i⟩ := by
    unfold cechE101IsoDirectSum cechE10qIsoDirectSum
    exact lof_reindexCofanIsoDirectSum_inv R (F := fun s : {s : Finset ι // #s = 0 + 1} ↦
        H1 (s.val.inf U)) (G := fun j ↦ H1 (U j)) (isColimitCechRowCofan U R 0 1)
      singletonFinsetEquiv (fun s ↦ congrArg H1 (singletonFinset_inf_eq U s))
      ⟨{i}, Finset.card_singleton i⟩
  have hgen : ∀ (j : ι) (hj : j = i) (hV : (({i} : Finset ι).inf U : Opens X) = U j),
      ModuleCat.ofHom (DirectSum.lof R ι (fun k ↦ H1 (U k)) j) ≫ (cechE101IsoDirectSum U R).inv =
        eqToHom (congrArg H1 hV.symm) ≫ cechRowSummandι U R 0 1 ⟨{i}, Finset.card_singleton i⟩ →
      ModuleCat.ofHom (DirectSum.lof R ι (fun k ↦ H1 (U k)) i) ≫ (cechE101IsoDirectSum U R).inv =
        eqToHom (congrArg H1 (Finset.inf_singleton (b := i) (f := U)).symm) ≫
        cechRowSummandι U R 0 1 ⟨{i}, Finset.card_singleton i⟩ := by
    rintro j rfl hV h0; exact h0
  exact hgen _ (singletonFinsetEquiv.right_inv i)
    (by rw [singletonFinsetEquiv.right_inv i, Finset.inf_singleton]) h

private lemma lof_cechE111IsoDirectSum_inv (p : {p : ι × ι // p.1 < p.2}) :
    ModuleCat.ofHom (DirectSum.lof R {p : ι × ι // p.1 < p.2} _ p) ≫
        (cechE111IsoDirectSum U R).inv =
      eqToHom (congrArg (fun V ↦
        ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj V))
        (by rw [Finset.inf_insert, Finset.inf_singleton] :
          ({p.val.1, p.val.2} : Finset ι).inf U = U p.val.1 ⊓ U p.val.2).symm) ≫
      cechRowSummandι U R 1 1 ⟨{p.val.1, p.val.2}, Finset.card_pair p.property.ne⟩ := by
  let H1 : Opens X → ModuleCat.{v} R := fun V ↦
    ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
      ((Opens.toTopCat X).obj V)
  let G : {p : ι × ι // p.1 < p.2} → ModuleCat.{v} R := fun q ↦ H1 (U q.val.1 ⊓ U q.val.2)
  have h :
      ModuleCat.ofHom (DirectSum.lof R {p : ι × ι // p.1 < p.2} (fun q ↦ G q)
          (pairFinsetEquiv ⟨{p.val.1, p.val.2}, Finset.card_pair p.property.ne⟩)) ≫
          (cechE111IsoDirectSum U R).inv =
        eqToHom (congrArg H1
          (pairFinset_inf_eq U ⟨{p.val.1, p.val.2}, Finset.card_pair p.property.ne⟩)).symm ≫
        cechRowSummandι U R 1 1 ⟨{p.val.1, p.val.2}, Finset.card_pair p.property.ne⟩ := by
    unfold cechE111IsoDirectSum cechE11qIsoDirectSum
    exact lof_reindexCofanIsoDirectSum_inv R (F := fun s : {s : Finset ι // #s = 1 + 1} ↦
        H1 (s.val.inf U)) (G := G) (isColimitCechRowCofan U R 1 1) pairFinsetEquiv
      (fun s ↦ congrArg H1 (pairFinset_inf_eq U s))
        ⟨{p.val.1, p.val.2}, Finset.card_pair p.property.ne⟩
  have hgen : ∀ (q : {p : ι × ι // p.1 < p.2}) (hq : q = p)
      (hV : (({p.val.1, p.val.2} : Finset ι).inf U : Opens X) = U q.val.1 ⊓ U q.val.2),
      ModuleCat.ofHom (DirectSum.lof R {p : ι × ι // p.1 < p.2} (fun r ↦ G r) q) ≫
          (cechE111IsoDirectSum U R).inv =
        eqToHom (congrArg H1 hV.symm) ≫
        cechRowSummandι U R 1 1 ⟨{p.val.1, p.val.2}, Finset.card_pair p.property.ne⟩ →
      ModuleCat.ofHom (DirectSum.lof R {p : ι × ι // p.1 < p.2} (fun r ↦ G r) p) ≫
          (cechE111IsoDirectSum U R).inv =
        eqToHom (congrArg H1 (by rw [Finset.inf_insert, Finset.inf_singleton] :
            ({p.val.1, p.val.2} : Finset ι).inf U = U p.val.1 ⊓ U p.val.2).symm) ≫
        cechRowSummandι U R 1 1 ⟨{p.val.1, p.val.2}, Finset.card_pair p.property.ne⟩ := by
    rintro q rfl hV h0; exact h0
  exact hgen _ (pairFinsetEquiv.right_inv p)
    (by rw [pairFinsetEquiv.right_inv p, Finset.inf_insert, Finset.inf_singleton]) h

/-- Under `cechE111IsoDirectSum` and `cechE101IsoDirectSum`, `(cechRowComplex U R 1).d 1 0` agrees
with `cechPairDiff U R`. -/
theorem cechE111IsoDirectSum_inv_comp_d_comp_cechE101IsoDirectSum_hom :
    (cechE111IsoDirectSum U R).inv ≫ (cechRowComplex U R 1).d 1 0 ≫
        (cechE101IsoDirectSum U R).hom =
      cechPairDiff U R := by
  let H1 : Opens X → ModuleCat.{v} R := fun V ↦
    ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
      ((Opens.toTopCat X).obj V)
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext _ fun p ↦ ?_
  have h1 :
      ModuleCat.ofHom (DirectSum.lof R {p : ι × ι // p.1 < p.2} _ p) ≫
          (cechE111IsoDirectSum U R).inv ≫ (cechRowComplex U R 1).d 1 0 ≫
            (cechE101IsoDirectSum U R).hom =
        ModuleCat.ofHom (DirectSum.lof R {p : ι × ι // p.1 < p.2} _ p) ≫ cechPairDiff U R := by
    rw [← Category.assoc, lof_cechE111IsoDirectSum_inv U R p, Category.assoc]
    have hcomp_d :
        cechRowSummandι U R 1 1 ⟨{p.val.1, p.val.2}, Finset.card_pair p.property.ne⟩ ≫
            (cechRowComplex U R 1).d 1 0 =
          ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
              ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U)
                (Finset.singleton_subset_iff.2
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self p.val.2)))))) ≫
            cechRowSummandι U R 0 1 ⟨{p.val.2}, Finset.card_singleton p.val.2⟩ -
          ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
              ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U)
                (Finset.singleton_subset_iff.2
                  (Finset.mem_insert_self p.val.1 {p.val.2}))))) ≫
            cechRowSummandι U R 0 1 ⟨{p.val.1}, Finset.card_singleton p.val.1⟩ := by
      have hpair := cechRowSummandι_comp_d U R 0 1
        ⟨{p.val.1, p.val.2}, Finset.card_pair p.property.ne⟩
      rw [hpair]
      have hpair_set : ({p.val.1, p.val.2} : Finset ι) =
          insert p.val.1 ({p.val.2} : Finset ι) := rfl
      have hsum :
          ∑ i : ({p.val.1, p.val.2} : Finset ι),
              ((-1 : ℤ) ^ #{j ∈ ({p.val.1, p.val.2} : Finset ι) | j < i.val}) •
                (((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
                    ((Opens.toTopCat X).map
                      (homOfLE (Finset.inf_mono (f := U) (Finset.erase_subset i.val _)))) ≫
                  cechRowSummandι U R 0 1
                    ⟨({p.val.1, p.val.2} : Finset ι).erase i, by
                      rw [Finset.card_erase_of_mem i.property, Finset.card_pair p.property.ne]⟩) =
            ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
                ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U)
                  (Finset.singleton_subset_iff.2
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self p.val.2)))))) ≫
              cechRowSummandι U R 0 1 ⟨{p.val.2}, Finset.card_singleton p.val.2⟩ -
            ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
                ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U)
                  (Finset.singleton_subset_iff.2
                    (Finset.mem_insert_self p.val.1 {p.val.2}))))) ≫
              cechRowSummandι U R 0 1 ⟨{p.val.1}, Finset.card_singleton p.val.1⟩ := by
        let i1 : ({p.val.1, p.val.2} : Finset ι) := ⟨p.val.1, Finset.mem_insert_self _ _⟩
        let i2 : ({p.val.1, p.val.2} : Finset ι) :=
          ⟨p.val.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have huniv : (Finset.univ : Finset ({p.val.1, p.val.2} : Finset ι)) = {i1, i2} := by
          ext ⟨x, hx⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
            true_iff, i1, i2]
          simpa using hx
        have hne : i1 ≠ i2 := fun h ↦ p.property.ne (congrArg Subtype.val h)
        rw [huniv, Finset.sum_pair hne]
        have hc1 : #{j ∈ ({p.val.1, p.val.2} : Finset ι) | j < p.val.1} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> [exact lt_irrefl _; exact not_lt.mpr p.property.le]
        have hc2 : #{j ∈ ({p.val.1, p.val.2} : Finset ι) | j < p.val.2} = 1 := by
          have : {j ∈ ({p.val.1, p.val.2} : Finset ι) | j < p.val.2} = {p.val.1} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hlt⟩ ↦ h.elim id (fun heq ↦ (lt_irrefl _ (heq ▸ hlt)).elim),
              fun h ↦ ⟨Or.inl h, h ▸ p.property⟩⟩
          rw [this, Finset.card_singleton]
        have he1 : ({p.val.1, p.val.2} : Finset ι).erase p.val.1 = {p.val.2} := by
          ext j; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim (fun h ↦ (h1 h).elim) id,
            fun h ↦ ⟨h ▸ p.property.ne', Or.inr h⟩⟩
        have he2 : ({p.val.1, p.val.2} : Finset ι).erase p.val.2 = {p.val.1} := by
          ext j; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim id (fun h ↦ (h1 h).elim),
            fun h ↦ ⟨h ▸ p.property.ne, Or.inl h⟩⟩
        have hterm : ∀ (t t' : {s : Finset ι // #s = 0 + 1}) (ht : t = t')
            (hsub : t.val ⊆ ({p.val.1, p.val.2} : Finset ι))
            (hsub' : t'.val ⊆ ({p.val.1, p.val.2} : Finset ι)),
            ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
                ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U) hsub))) ≫
              cechRowSummandι U R 0 1 t =
            ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
                ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U) hsub'))) ≫
              cechRowSummandι U R 0 1 t' := by rintro t _ rfl _ _; rfl
        have ht1 := hterm
          ⟨({p.val.1, p.val.2} : Finset ι).erase p.val.1, by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_self _ _),
              Finset.card_pair p.property.ne]⟩
          ⟨{p.val.2}, Finset.card_singleton p.val.2⟩ (Subtype.ext he1)
          (Finset.erase_subset _ _)
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have ht2 := hterm
          ⟨({p.val.1, p.val.2} : Finset ι).erase p.val.2, by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
              Finset.card_pair p.property.ne]⟩
          ⟨{p.val.1}, Finset.card_singleton p.val.1⟩ (Subtype.ext he2)
          (Finset.erase_subset _ _)
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
        dsimp only [i1, i2]
        rw [hc1, hc2, pow_zero, pow_one, one_zsmul, neg_one_zsmul, ← sub_eq_add_neg]
        exact congrArg₂ HSub.hSub ht1 ht2
      exact hsum
    rw [← Category.assoc (cechRowSummandι U R 1 1 _), hcomp_d, Preadditive.sub_comp,
      Preadditive.comp_sub]
    have hcomp_iso (i : ι) :
        cechRowSummandι U R 0 1 ⟨{i}, Finset.card_singleton i⟩ ≫ (cechE101IsoDirectSum U R).hom =
          eqToHom (congrArg H1 (Finset.inf_singleton (b := i) (f := U))) ≫
            ModuleCat.ofHom (DirectSum.lof R ι (fun j ↦
              ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
                ((Opens.toTopCat X).obj (U j))) i) := by
      have hinv := congrArg (· ≫ (cechE101IsoDirectSum U R).hom)
        (lof_cechE101IsoDirectSum_inv U R i)
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hinv
      have hmul := congrArg (eqToHom (congrArg H1 (Finset.inf_singleton (b := i) (f := U))) ≫ ·)
        hinv.symm
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at hmul
      exact hmul
    have hnat (i : ι) (hle1 : ({p.val.1, p.val.2} : Finset ι).inf U ≤ ({i} : Finset ι).inf U)
        (hle : U p.val.1 ⊓ U p.val.2 ≤ U i) :
        eqToHom (congrArg H1 (by rw [Finset.inf_insert, Finset.inf_singleton] :
            ({p.val.1, p.val.2} : Finset ι).inf U = U p.val.1 ⊓ U p.val.2).symm) ≫
          ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
            ((Opens.toTopCat X).map (homOfLE hle1)) ≫
          eqToHom (congrArg H1 (Finset.inf_singleton (b := i) (f := U))) =
        ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
          ((Opens.toTopCat X).map (homOfLE hle)) := by
      have hgen : ∀ (A B : Opens X) (hA : A = U p.val.1 ⊓ U p.val.2) (hB : B = U i) (hAB : A ≤ B),
          eqToHom (congrArg H1 hA.symm) ≫
          ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
            ((Opens.toTopCat X).map (homOfLE hAB)) ≫ eqToHom (congrArg H1 hB) =
          ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
            ((Opens.toTopCat X).map (homOfLE hle)) := by rintro A B rfl rfl hAB; simp
      exact hgen _ _ (by rw [Finset.inf_insert, Finset.inf_singleton]) Finset.inf_singleton _
    have hterm_nat (i : ι) (hle1 : ({p.val.1, p.val.2} : Finset ι).inf U ≤ ({i} : Finset ι).inf U)
        (hle : U p.val.1 ⊓ U p.val.2 ≤ U i) :
        eqToHom (congrArg H1 (by rw [Finset.inf_insert, Finset.inf_singleton] :
            ({p.val.1, p.val.2} : Finset ι).inf U = U p.val.1 ⊓ U p.val.2).symm) ≫
          (((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
              ((Opens.toTopCat X).map (homOfLE hle1)) ≫
            cechRowSummandι U R 0 1 ⟨{i}, Finset.card_singleton i⟩) ≫
            (cechE101IsoDirectSum U R).hom =
        ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
            ((Opens.toTopCat X).map (homOfLE hle)) ≫
          ModuleCat.ofHom (DirectSum.lof R ι (fun j ↦
            ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
              ((Opens.toTopCat X).obj (U j))) i) := by
      refine (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _)).trans ?_
      refine (congrArg (fun f ↦ eqToHom _ ≫ _ ≫ f) (hcomp_iso i)).trans ?_
      refine (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (· ≫ _) (hnat i hle1 hle)
    refine (congrArg₂ HSub.hSub (hterm_nat p.val.2 _ inf_le_right)
      (hterm_nat p.val.1 _ inf_le_left)).trans ?_
    apply ModuleCat.hom_ext; apply LinearMap.ext fun y ↦ ?_
    simp [cechPairDiff, cechPairHInclusionLeft, cechPairHInclusionRight]
    rfl
  exact congrArg ModuleCat.Hom.hom h1

/-- Under `cechE101IsoDirectSum`, the augmentation `H_1((cechDoubleComplex U R).X 0) ⟶ H_1(X; R)`
equals `cechCoverH1Map U R`. -/
theorem cechE101IsoDirectSum_inv_comp_cechAugmentation :
    (cechE101IsoDirectSum U R).inv ≫
        eqToHom (HomologicalComplex₂.rowHomologyComplex_X
          (cechDoubleComplex U (ModuleCat.of R R)) 1 0) ≫
        HomologicalComplex.homologyMap (cechAugmentation U (ModuleCat.of R R)) 1 ≫
        eqToHom (singularHomology_obj_eq R X 1).symm =
      cechCoverH1Map U R := by
  let H1 : Opens X → ModuleCat.{v} R := fun V ↦
    ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
      ((Opens.toTopCat X).obj V)
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext _ fun i ↦ ?_
  have h1 :
      ModuleCat.ofHom (DirectSum.lof R ι _ i) ≫ (cechE101IsoDirectSum U R).inv ≫
          eqToHom (HomologicalComplex₂.rowHomologyComplex_X
            (cechDoubleComplex U (ModuleCat.of R R)) 1 0) ≫
          HomologicalComplex.homologyMap (cechAugmentation U (ModuleCat.of R R)) 1 ≫
          eqToHom (singularHomology_obj_eq R X 1).symm =
        ModuleCat.ofHom (DirectSum.lof R ι _ i) ≫ cechCoverH1Map U R := by
    rw [← Category.assoc, lof_cechE101IsoDirectSum_inv U R i, Category.assoc]
    simp only [cechRowSummandι, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hstep1 :
        eqToHom (congrArg H1 (Finset.inf_singleton (b := i) (f := U)).symm) ≫
            eqToHom
              (singularHomology_obj_eq R ((Opens.toTopCat X).obj (({i} : Finset ι).inf U)) 1) ≫
            HomologicalComplex.homologyMap
              (cechDoubleComplexι U (ModuleCat.of R R) ⟨{i}, Finset.card_singleton i⟩) 1 ≫
            HomologicalComplex.homologyMap (cechAugmentation U (ModuleCat.of R R)) 1 ≫
            eqToHom (singularHomology_obj_eq R X 1).symm =
          eqToHom (congrArg H1 (Finset.inf_singleton (b := i) (f := U)).symm) ≫
            ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
              (Opens.inclusion' (({i} : Finset ι).inf U)) := by
      congr 1
      rw [← HomologicalComplex.homologyMap_comp_assoc, ι_cechAugmentation, ← Category.assoc,
        ← singularHomology_map_eq_homologyMap R (Opens.inclusion' (({i} : Finset ι).inf U)) 1,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hgen : ∀ (A : Opens X) (hA : A = U i),
        eqToHom (congrArg H1 hA.symm) ≫
        ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
          (Opens.inclusion' A) =
        ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).map
          (Opens.inclusion' (U i)) := by rintro A rfl; simp
    refine (hstep1.trans (hgen _ Finset.inf_singleton)).trans ?_
    apply ModuleCat.hom_ext; apply LinearMap.ext fun y ↦ ?_
    exact (cechCoverH1Map_lof U R i y).symm
  exact congrArg ModuleCat.Hom.hom h1

/-- The pairwise differential vanishes when composed with `cechCoverH1Map U R`. -/
@[reassoc (attr := simp)]
theorem cechPairDiff_comp_cechCoverH1Map : cechPairDiff U R ≫ cechCoverH1Map U R = 0 := by
  have hd0 :
      HomologicalComplex.homologyMap ((cechDoubleComplex U (ModuleCat.of R R)).d 1 0) 1 ≫
          HomologicalComplex.homologyMap (cechAugmentation U (ModuleCat.of R R)) 1 = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, cechDoubleComplex_d_comp_cechAugmentation]
    exact HomologicalComplex.homologyMap_zero _ _ 1
  rw [← cechE111IsoDirectSum_inv_comp_d_comp_cechE101IsoDirectSum_hom,
    ← cechE101IsoDirectSum_inv_comp_cechAugmentation]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, HomologicalComplex₂.rowHomologyComplex_d,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, reassoc_of% hd0, zero_comp, comp_zero]

/-- The induced map `Φ : cokernel (cechPairDiff U R) ⟶ H_1(X; R)`. -/
def cechCokerToH1 :
    cokernel (cechPairDiff U R) ⟶
      ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj X :=
  cokernel.desc (cechPairDiff U R) (cechCoverH1Map U R) (cechPairDiff_comp_cechCoverH1Map U R)

@[reassoc (attr := simp)]
theorem cokernel_π_cechCokerToH1 :
    cokernel.π (cechPairDiff U R) ≫ cechCokerToH1 U R = cechCoverH1Map U R :=
  cokernel.π_desc _ _ _

/-- Canonical isomorphism `E²_{0, 1} ≅ cokernel (cechPairDiff U R)`. -/
def cechE201IsoCoker : (cechRowComplex U R 1).homology 0 ≅ cokernel (cechPairDiff U R) :=
  HomologicalComplex₂.twoRowE201IsoCokernel (cechDoubleComplex U (ModuleCat.of R R)) ≪≫
    cokernel.mapIso _ _ (cechE111IsoDirectSum U R) (cechE101IsoDirectSum U R) (by
      rw [← Iso.inv_comp_eq]
      exact cechE111IsoDirectSum_inv_comp_d_comp_cechE101IsoDirectSum_hom U R)

private lemma twoRowE101ToE201_comp_cechE201IsoCoker_hom :
    HomologicalComplex₂.twoRowE101ToE201 (cechDoubleComplex U (ModuleCat.of R R)) ≫
        (cechE201IsoCoker U R).hom =
      eqToHom (HomologicalComplex₂.rowHomologyComplex_X
          (cechDoubleComplex U (ModuleCat.of R R)) 1 0).symm ≫
        (cechE101IsoDirectSum U R).hom ≫ cokernel.π (cechPairDiff U R) := by
  dsimp only [cechE201IsoCoker, Iso.trans_hom]
  rw [← Category.assoc, HomologicalComplex₂.twoRowE101ToE201_comp_twoRowE201IsoCokernel_hom,
    Category.assoc]
  congr 1
  exact cokernel.π_desc _ _ _

/-! #### The Čech–Mayer–Vietoris five-term exact sequence and corollaries -/

/-- Homology isomorphism `H_n(Tot(cechDoubleComplex U R)) ≅ H_n(X; R)` for an open cover. -/
def cechTotalHomologyIso (hcover : ⋃ i, (U i : Set X) = Set.univ) (n : ℕ) :
    ((cechDoubleComplex U (ModuleCat.of R R)).total (down ℕ)).homology n ≅
      ((singularHomologyFunctor (ModuleCat.{v} R) n).obj (ModuleCat.of R R)).obj X :=
  have : QuasiIso (cechTotalAugmentation U (ModuleCat.of R R)) :=
    quasiIso_cechTotalAugmentation U (ModuleCat.of R R) hcover
  isoOfQuasiIsoAt (cechTotalAugmentation U (ModuleCat.of R R)) n

/-- **Degree-2 singular homology vanishing from row-0 homology vanishing**: if `H_2(U i; R) = 0`
for all `i`, `H_1(U i ⊓ U j; R) = 0` for all `i < j`, and
`E²_{2, 0} = H_2(cechRowComplex U R 0) = 0` (without requiring higher intersections to be
path-connected), then `H_2(X; R) = 0`. -/
theorem cech_H2_eq_zero_of_rowZero_H2_zero
    (hcover : ⋃ i, (U i : Set X) = Set.univ)
    (hU2 : ∀ i, IsZero (((singularHomologyFunctor (ModuleCat.{v} R) 2).obj (ModuleCat.of R R)).obj
      ((Opens.toTopCat X).obj (U i))))
    (hU11 : ∀ i j, i < j →
      IsZero (((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (U i ⊓ U j))))
    (h20 : IsZero ((cechRowComplex U R 0).homology 2)) :
    IsZero (((singularHomologyFunctor (ModuleCat.{v} R) 2).obj (ModuleCat.of R R)).obj X) := by
  have h02 : IsZero (((cechDoubleComplex U (ModuleCat.of R R)).X 0).homology 2) := by
    have : ∀ i : ι, Subsingleton
        (((singularHomologyFunctor (ModuleCat.{v} R) 2).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj (U i))) :=
      fun i ↦ (ModuleCat.isZero_iff_subsingleton).mp (hU2 i)
    exact ((ModuleCat.isZero_iff_subsingleton).mpr inferInstance).of_iso
      (eqToIso (HomologicalComplex₂.rowHomologyComplex_X
        (cechDoubleComplex U (ModuleCat.of R R)) 2 0).symm ≪≫ cechE10qIsoDirectSum U R 2)
  have h11 : IsZero (((cechDoubleComplex U (ModuleCat.of R R)).X 1).homology 1) := by
    have : ∀ p : {p : ι × ι // p.1 < p.2}, Subsingleton
        (((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj (U p.val.1 ⊓ U p.val.2))) :=
      fun p ↦ (ModuleCat.isZero_iff_subsingleton).mp (hU11 p.val.1 p.val.2 p.property)
    exact ((ModuleCat.isZero_iff_subsingleton).mpr inferInstance).of_iso
      (eqToIso (HomologicalComplex₂.rowHomologyComplex_X
        (cechDoubleComplex U (ModuleCat.of R R)) 1 1).symm ≪≫ cechE11qIsoDirectSum U R 1)
  exact (HomologicalComplex₂.isZero_total_homology_two (cechDoubleComplex U (ModuleCat.of R R))
    h02 h11 h20).of_iso (cechTotalHomologyIso U R hcover 2).symm

section FiveTerm

variable (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
  (hcover : ⋃ i, (U i : Set X) = Set.univ)
  (hconn : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
    PathConnectedSpace ↥((s.inf U : Opens X) : Set X))

/-- The map `H_2(X; R) ⟶ H_2(|N(U)|; R)` in the Čech–Mayer–Vietoris five-term sequence. -/
def cechFiveTermH2XToH2Nerve :
    ((singularHomologyFunctor (ModuleCat.{v} R) 2).obj (ModuleCat.of R R)).obj X ⟶
      ((singularHomologyFunctor (ModuleCat.{v} R) 2).obj (ModuleCat.of R R)).obj
        (TopCat.of (AbstractSimplicialComplex.Realization
          (AbstractSimplicialComplex.openCoverNerve U hU))) :=
  (cechTotalHomologyIso U R hcover 2).inv ≫
    HomologicalComplex₂.twoRowEdgeH2ToE220 (cechDoubleComplex U (ModuleCat.of R R)) ≫
    (cechRowZeroHomologyIsoNerveSingular U R hU hconn 2).hom

/-- The transgression `d² : H_2(|N(U)|; R) ⟶ cokernel (cechPairDiff U R)`. -/
def cechFiveTermTransgression :
    ((singularHomologyFunctor (ModuleCat.{v} R) 2).obj (ModuleCat.of R R)).obj
        (TopCat.of (AbstractSimplicialComplex.Realization
          (AbstractSimplicialComplex.openCoverNerve U hU))) ⟶
      cokernel (cechPairDiff U R) :=
  (cechRowZeroHomologyIsoNerveSingular U R hU hconn 2).inv ≫
    HomologicalComplex₂.twoRowTransgression (cechDoubleComplex U (ModuleCat.of R R)) ≫
    (cechE201IsoCoker U R).hom

/-- The edge map `H_1(X; R) ⟶ H_1(|N(U)|; R)`. -/
def cechFiveTermH1XToH1Nerve :
    ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj X ⟶
      ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
        (TopCat.of (AbstractSimplicialComplex.Realization
          (AbstractSimplicialComplex.openCoverNerve U hU))) :=
  (cechTotalHomologyIso U R hcover 1).inv ≫
    HomologicalComplex₂.twoRowEdgeH1ToE210 (cechDoubleComplex U (ModuleCat.of R R)) ≫
    (cechRowZeroHomologyIsoNerveSingular U R hU hconn 1).hom

/-- Identification of the Čech edge map `E²_{0, 1} ⟶ H_1(Tot) ≅ H_1(X; R)` with
`cechCokerToH1 : cokernel (cechPairDiff U R) ⟶ H_1(X; R)`. -/
theorem cechE201IsoCoker_inv_comp_edge_eq_cechCokerToH1 :
    (cechE201IsoCoker U R).inv ≫
        HomologicalComplex₂.twoRowEdgeE201ToH1 (cechDoubleComplex U (ModuleCat.of R R)) ≫
        (cechTotalHomologyIso U R hcover 1).hom =
      cechCokerToH1 U R := by
  rw [← cancel_epi (cokernel.π (cechPairDiff U R)), cokernel_π_cechCokerToH1,
    ← cancel_epi (cechE101IsoDirectSum U R).hom,
    ← cancel_epi (eqToHom (HomologicalComplex₂.rowHomologyComplex_X
      (cechDoubleComplex U (ModuleCat.of R R)) 1 0).symm)]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (eqToHom _),
    ← twoRowE101ToE201_comp_cechE201IsoCoker_hom, Category.assoc, Iso.hom_inv_id_assoc,
    HomologicalComplex₂.twoRow_columnZero_comp_edgeE201ToH1_assoc]
  have haug :
      HomologicalComplex₂.columnZeroι (cechDoubleComplex U (ModuleCat.of R R)) ≫
          cechTotalAugmentation U (ModuleCat.of R R) =
        cechAugmentation U (ModuleCat.of R R) :=
    HomologicalComplex.hom_ext _ _ fun q ↦ by
      rw [HomologicalComplex.comp_f, HomologicalComplex₂.columnZeroι_f]
      exact ιTotal_cechTotalAugmentation_f_zero U (ModuleCat.of R R) q
  have hhom :
      HomologicalComplex.homologyMap
          (HomologicalComplex₂.columnZeroι (cechDoubleComplex U (ModuleCat.of R R))) 1 ≫
        (cechTotalHomologyIso U R hcover 1).hom =
      HomologicalComplex.homologyMap (cechAugmentation U (ModuleCat.of R R)) 1 ≫
        eqToHom (singularHomology_obj_eq R X 1).symm := by
    change HomologicalComplex.homologyMap _ 1 ≫
        HomologicalComplex.homologyMap (cechTotalAugmentation U (ModuleCat.of R R)) 1 =
      HomologicalComplex.homologyMap (cechAugmentation U (ModuleCat.of R R)) 1 ≫ eqToHom rfl
    rw [← HomologicalComplex.homologyMap_comp, haug, eqToHom_refl, Category.comp_id]
  rw [hhom, ← cechE101IsoDirectSum_inv_comp_cechAugmentation]
  simp only [Iso.hom_inv_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[reassoc (attr := simp)]
theorem cechFiveTermH2XToH2Nerve_comp_transgression :
    cechFiveTermH2XToH2Nerve U R hU hcover hconn ≫
        cechFiveTermTransgression U R hU hconn = 0 := by
  simp only [cechFiveTermH2XToH2Nerve, cechFiveTermTransgression, Category.assoc,
    Iso.hom_inv_id_assoc, HomologicalComplex₂.twoRowEdgeH2ToE220_comp_transgression_assoc,
    zero_comp, comp_zero]

include hcover in
@[reassoc (attr := simp)]
theorem cechFiveTermTransgression_comp_cokerToH1 :
    cechFiveTermTransgression U R hU hconn ≫ cechCokerToH1 U R = 0 := by
  rw [← cechE201IsoCoker_inv_comp_edge_eq_cechCokerToH1 U R hcover]
  simp only [cechFiveTermTransgression, Category.assoc, Iso.hom_inv_id_assoc,
    HomologicalComplex₂.twoRowTransgression_comp_edgeE201ToH1_assoc, zero_comp, comp_zero]

@[reassoc (attr := simp)]
theorem cechCokerToH1_comp_H1XToH1Nerve :
    cechCokerToH1 U R ≫ cechFiveTermH1XToH1Nerve U R hU hcover hconn = 0 := by
  rw [← cechE201IsoCoker_inv_comp_edge_eq_cechCokerToH1 U R hcover]
  simp only [cechFiveTermH1XToH1Nerve, Category.assoc, Iso.hom_inv_id_assoc,
    HomologicalComplex₂.twoRowEdgeE201ToH1_comp_edgeH1ToE210_assoc, zero_comp, comp_zero]

/-- **Čech–Mayer–Vietoris exactness at `H_2(|N(U)|; R)`**:
`H_2(X; R) ⟶ H_2(|N(U)|; R) ⟶ cokernel (cechPairDiff U R)` is exact. -/
theorem cech_fiveTerm_exact_H2Nerve :
    (ShortComplex.mk (cechFiveTermH2XToH2Nerve U R hU hcover hconn)
      (cechFiveTermTransgression U R hU hconn)
      (cechFiveTermH2XToH2Nerve_comp_transgression U R hU hcover hconn)).Exact :=
  ShortComplex.exact_of_iso (ShortComplex.isoMk
    (cechTotalHomologyIso U R hcover 2)
    (cechRowZeroHomologyIsoNerveSingular U R hU hconn 2)
    (cechE201IsoCoker U R)
    (by simp [cechFiveTermH2XToH2Nerve])
    (by simp [cechFiveTermTransgression]))
    (HomologicalComplex₂.twoRow_exact_E220 (cechDoubleComplex U (ModuleCat.of R R)))

/-- **Čech–Mayer–Vietoris exactness at `cokernel (cechPairDiff U R)`**:
`H_2(|N(U)|; R) ⟶ cokernel (cechPairDiff U R) ⟶ H_1(X; R)` is exact. -/
theorem cech_fiveTerm_exact_coker :
    (ShortComplex.mk (cechFiveTermTransgression U R hU hconn) (cechCokerToH1 U R)
      (cechFiveTermTransgression_comp_cokerToH1 U R hU hcover hconn)).Exact := by
  have hcomm :
      HomologicalComplex₂.twoRowEdgeE201ToH1 (cechDoubleComplex U (ModuleCat.of R R)) ≫
          (cechTotalHomologyIso U R hcover 1).hom =
        (cechE201IsoCoker U R).hom ≫ cechCokerToH1 U R := by
    rw [← cechE201IsoCoker_inv_comp_edge_eq_cechCokerToH1 U R hcover, Iso.hom_inv_id_assoc]
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk
    (cechRowZeroHomologyIsoNerveSingular U R hU hconn 2)
    (cechE201IsoCoker U R)
    (cechTotalHomologyIso U R hcover 1)
    (by simp [cechFiveTermTransgression])
    hcomm.symm)
    (HomologicalComplex₂.twoRow_exact_E201 (cechDoubleComplex U (ModuleCat.of R R)))

/-- **Čech–Mayer–Vietoris exactness at `H_1(X; R)`**:
`cokernel (cechPairDiff U R) ⟶ H_1(X; R) ⟶ H_1(|N(U)|; R)` is exact. -/
theorem cech_fiveTerm_exact_H1X :
    (ShortComplex.mk (cechCokerToH1 U R) (cechFiveTermH1XToH1Nerve U R hU hcover hconn)
      (cechCokerToH1_comp_H1XToH1Nerve U R hU hcover hconn)).Exact := by
  have hcomm :
      HomologicalComplex₂.twoRowEdgeE201ToH1 (cechDoubleComplex U (ModuleCat.of R R)) ≫
          (cechTotalHomologyIso U R hcover 1).hom =
        (cechE201IsoCoker U R).hom ≫ cechCokerToH1 U R := by
    rw [← cechE201IsoCoker_inv_comp_edge_eq_cechCokerToH1 U R hcover, Iso.hom_inv_id_assoc]
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk
    (cechE201IsoCoker U R)
    (cechTotalHomologyIso U R hcover 1)
    (cechRowZeroHomologyIsoNerveSingular U R hU hconn 1)
    hcomm.symm
    (by simp [cechFiveTermH1XToH1Nerve]))
    (HomologicalComplex₂.twoRow_exact_H1 (cechDoubleComplex U (ModuleCat.of R R)))

/-- **Surjectivity of `H_1(X; R) ⟶ H_1(|N(U)|; R)`** in the Čech–Mayer–Vietoris five-term
sequence. -/
theorem cech_fiveTerm_surjective_H1X :
    Function.Surjective (cechFiveTermH1XToH1Nerve U R hU hcover hconn) := by
  rw [← ModuleCat.epi_iff_surjective, cechFiveTermH1XToH1Nerve]
  infer_instance

include hcover hconn in
/-- **Cokernel of the sum of cover inclusions on `H_1`**:
`cokernel (cechCoverH1Map U R) ≅ H_1(|N(U)|; R)`. -/
def cechCokerSumH1IsoNerveH1 :
    cokernel (cechCoverH1Map U R) ≅
      ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
        (TopCat.of (AbstractSimplicialComplex.Realization
          (AbstractSimplicialComplex.openCoverNerve U hU))) := by
  have : Epi (cechFiveTermH1XToH1Nerve U R hU hcover hconn) :=
    (ModuleCat.epi_iff_surjective _).mpr (cech_fiveTerm_surjective_H1X U R hU hcover hconn)
  exact (colimit.isColimit _).coconePointUniqueUpToIso
    (isCokernelEpiComp (cech_fiveTerm_exact_H1X U R hU hcover hconn).gIsCokernel
      (cokernel.π (cechPairDiff U R)) (cokernel_π_cechCokerToH1 U R).symm)

include hcover hconn in
/-- **Surjectivity of the sum of cover inclusions on `H_1`**: if `H_1(|N(U)|; R) = 0`, then
`⨁ i, H_1(U i; R) ⟶ H_1(X; R)` is surjective. -/
theorem cech_surjective_sum_H1_of_nerve_H1_zero
    (hN1 : IsZero (((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
      (TopCat.of (AbstractSimplicialComplex.Realization
        (AbstractSimplicialComplex.openCoverNerve U hU))))) :
    Function.Surjective (cechCoverH1Map U R) := by
  have hzero : cechFiveTermH1XToH1Nerve U R hU hcover hconn = 0 := hN1.eq_of_tgt _ _
  have : Epi (cechCokerToH1 U R) :=
    (ShortComplex.exact_iff_epi _ hzero).mp (cech_fiveTerm_exact_H1X U R hU hcover hconn)
  rw [← ModuleCat.epi_iff_surjective, ← cokernel_π_cechCokerToH1]
  exact epi_comp _ _

include hcover hconn in
/-- **Non-surjectivity of the sum of cover inclusions on `H_1`**: if `H_1(|N(U)|; R) ≠ 0`, then
`⨁ i, H_1(U i; R) ⟶ H_1(X; R)` is not surjective. -/
theorem cech_not_surjective_sum_H1_of_nerve_H1_nontrivial
    (hN1 : ¬ IsZero (((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
      (TopCat.of (AbstractSimplicialComplex.Realization
        (AbstractSimplicialComplex.openCoverNerve U hU))))) :
    ¬ Function.Surjective (cechCoverH1Map U R) := by
  intro hsurj
  have : Epi (cechCoverH1Map U R) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  have : Epi (cechFiveTermH1XToH1Nerve U R hU hcover hconn) :=
    (ModuleCat.epi_iff_surjective _).mpr (cech_fiveTerm_surjective_H1X U R hU hcover hconn)
  apply hN1
  have hzero : cechFiveTermH1XToH1Nerve U R hU hcover hconn = 0 := by
    rw [← cancel_epi (cechCoverH1Map U R), comp_zero, ← cokernel_π_cechCokerToH1_assoc,
      cechCokerToH1_comp_H1XToH1Nerve, comp_zero]
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (cechFiveTermH1XToH1Nerve U R hU hcover hconn),
    Category.comp_id, comp_zero, hzero]

include hcover hconn in
/-- **Kernel of `cokernel (cechPairDiff U R) ⟶ H_1(X; R)` when `H_2(X; R) = 0`**:
if `H_2(X; R) = 0`, then `kernel (cechCokerToH1 U R) ≅ H_2(|N(U)|; R)`. -/
def cechKerCokerIsoNerveH2
    (hH2X : IsZero (((singularHomologyFunctor (ModuleCat.{v} R) 2).obj (ModuleCat.of R R)).obj X)) :
    kernel (cechCokerToH1 U R) ≅
      ((singularHomologyFunctor (ModuleCat.{v} R) 2).obj (ModuleCat.of R R)).obj
        (TopCat.of (AbstractSimplicialComplex.Realization
          (AbstractSimplicialComplex.openCoverNerve U hU))) := by
  have hzero : cechFiveTermH2XToH2Nerve U R hU hcover hconn = 0 := hH2X.eq_of_src _ _
  have : Mono (cechFiveTermTransgression U R hU hconn) :=
    (ShortComplex.exact_iff_mono _ hzero).mp (cech_fiveTerm_exact_H2Nerve U R hU hcover hconn)
  have : Epi (kernel.lift (cechCokerToH1 U R) (cechFiveTermTransgression U R hU hconn)
      (cechFiveTermTransgression_comp_cokerToH1 U R hU hcover hconn)) :=
    (cech_fiveTerm_exact_coker U R hU hcover hconn).epi_kernelLift
  have : Mono (kernel.lift (cechCokerToH1 U R) (cechFiveTermTransgression U R hU hconn)
      (cechFiveTermTransgression_comp_cokerToH1 U R hU hcover hconn)) :=
    mono_of_mono_fac (kernel.lift_ι _ _ _)
  have : IsIso (kernel.lift (cechCokerToH1 U R) (cechFiveTermTransgression U R hU hconn)
      (cechFiveTermTransgression_comp_cokerToH1 U R hU hcover hconn)) :=
    isIso_of_mono_of_epi _
  exact (asIso (kernel.lift (cechCokerToH1 U R) (cechFiveTermTransgression U R hU hconn)
    (cechFiveTermTransgression_comp_cokerToH1 U R hU hcover hconn))).symm

include hcover hconn in
/-- **Degree-2 singular homology vanishing from an open cover**: if `H_2(U i; R) = 0` for all `i`,
`H_1(U i ⊓ U j; R) = 0` for all `i < j`, every nonempty finite intersection is path-connected, and
`H_2(|N(U)|; R) = 0`, then `H_2(X; R) = 0`. -/
theorem cech_H2_eq_zero
    (hU2 : ∀ i, IsZero (((singularHomologyFunctor (ModuleCat.{v} R) 2).obj (ModuleCat.of R R)).obj
      ((Opens.toTopCat X).obj (U i))))
    (hU11 : ∀ i j, i < j →
      IsZero (((singularHomologyFunctor (ModuleCat.{v} R) 1).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (U i ⊓ U j))))
    (hN2 : IsZero (((singularHomologyFunctor (ModuleCat.{v} R) 2).obj (ModuleCat.of R R)).obj
      (TopCat.of (AbstractSimplicialComplex.Realization
        (AbstractSimplicialComplex.openCoverNerve U hU))))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{v} R) 2).obj (ModuleCat.of R R)).obj X) :=
  cech_H2_eq_zero_of_rowZero_H2_zero U R hcover hU2 hU11
    (hN2.of_iso (cechRowZeroHomologyIsoNerveSingular U R hU hconn 2))

end FiveTerm

end CechRowComplex

end AlgebraicTopology
