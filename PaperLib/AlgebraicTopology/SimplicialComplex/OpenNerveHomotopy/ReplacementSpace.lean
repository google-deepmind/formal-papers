/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import PaperLib.AlgebraicTopology.SimplicialComplex.OpenNerveHomotopy.OpenConvex

import PaperLib.AlgebraicTopology.SimplicialComplex.NerveHomotopyColimit
import TauCeti.Topology.Category.TopCat.ClosedEmbedding
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# Weak Simplicial Replacement Space for Open Covers

Constructs the weak simplicial replacement `AbstractSimplicialComplex.NerveReplacement U hU` of an
open cover `U : ι → TopologicalSpace.Opens X`, together with its coordinate projections `piX` and
`piK`, the coinduced face-inclusion topology `instTopologicalSpaceNerveReplacement`, homotopy
extension helpers for `Sigma.map` and product cofibrations, and the partition-of-unity homotopy
equivalence `piX_homotopyEquiv` for paracompact Hausdorff spaces. All results are proved under
standard Lean axioms.

## Main definitions

- `AbstractSimplicialComplex.OpenNerve`: nerve of an indexed cover `U : ι → Opens X` in `TopCat`.
- `AbstractSimplicialComplex.NerveReplacement`: weak simplicial replacement
  `{(x, y) ∈ X × |N(U)| | ∀ i ∈ supp(y), x ∈ U i}`.
- `AbstractSimplicialComplex.FaceOpen`: finite intersection `⋂ i ∈ σ, U i` as a subtype of `X`.
- `AbstractSimplicialComplex.faceIncl`: canonical piece inclusion
  `U_σ × Δ^σ → NerveReplacement U hU`.
- `AbstractSimplicialComplex.instTopologicalSpaceNerveReplacement`: topology on
  `NerveReplacement U hU` coinduced by the piece inclusions `faceIncl U hU σ`.
- `AbstractSimplicialComplex.piX`, `AbstractSimplicialComplex.piK`: continuous coordinate
  projections to `X` and to the geometric realization `Realization (OpenNerve U hU)`.

## Main results

- `AbstractSimplicialComplex.isClosed_in_closed_subspace_of_iSup_coinduced`: closedness criterion
  inside a closed subspace of a space carrying an `iSup`-coinduced topology.
- `AbstractSimplicialComplex.hasHomotopyExtensionProperty_prod_univ`,
  `AbstractSimplicialComplex.hasHomotopyExtensionProperty_range_sigmaMap`: preservation of the
  homotopy extension property under products with `Set.univ` and `TopCat` coproducts.
- `AbstractSimplicialComplex.mem_faceOpen_iff`, `AbstractSimplicialComplex.faceIncl_apply`,
  `AbstractSimplicialComplex.continuous_faceIncl`,
  `AbstractSimplicialComplex.continuous_iff_faceIncl`, `AbstractSimplicialComplex.piX_apply`,
  `AbstractSimplicialComplex.piK_apply`: basic membership, continuity, and projection API.
- `AbstractSimplicialComplex.piX_homotopyEquiv`: on a paracompact Hausdorff space covered by `U`,
  `piX U hU` is a homotopy equivalence.

## References

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`,
  Section 4G.
- Graeme Segal, *Classifying spaces and spectral sequences*, Publ. Math. IHÉS **34** (1968),
  105--112, `doi:10.1007/bf02684591`.
- James R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, ISBN `0-13-181629-2`.
* Yuliy Baryshnikov, Joseph Root, *A Topological Proof of The Gibbard-Satterthwaite Theorem*,
  arXiv:2309.03123 (2023) (source licensed under CC BY 4.0).

## Tags

simplicial complex, open cover, nerve, simplicial replacement, homotopy equivalence, paracompact
-/

public section

noncomputable section

open CategoryTheory ContinuousMap Limits Set TauCeti TauCeti.SetLike
open scoped Topology

namespace AbstractSimplicialComplex

universe u

section CoinducedHelpers

/-- Closedness criterion inside a closed subspace of a colimit / `iSup`-coinduced topology. -/
theorem isClosed_in_closed_subspace_of_iSup_coinduced {Y : Type*} {J : Type*}
    {D : J → Type*} [∀ j, TopologicalSpace (D j)] (g : ∀ j, D j → Y)
    [tY : TopologicalSpace Y]
    (htY : tY = ⨆ j, TopologicalSpace.coinduced (g j) inferInstance)
    {S : Set Y} (hS : IsClosed S) {F : Set S}
    (hF : ∀ j, IsClosed ((fun x : g j ⁻¹' S ↦ (⟨g j x.val, x.property⟩ : S)) ⁻¹' F)) :
    IsClosed F := by
  have hS_emb : Topology.IsClosedEmbedding (Subtype.val : S → Y) := hS.isClosedEmbedding_subtypeVal
  rw [hS_emb.isClosed_iff_image_isClosed, htY, isClosed_iSup_iff]
  intro j
  rw [isClosed_coinduced]
  have hpre : g j ⁻¹' (Subtype.val '' F) =
      Subtype.val '' ((fun x : g j ⁻¹' S ↦ (⟨g j x.val, x.property⟩ : S)) ⁻¹' F) := by
    ext d
    constructor
    · rintro ⟨⟨y, hyS⟩, hyF, hyd⟩
      change y = g j d at hyd
      have hdS : d ∈ g j ⁻¹' S := by
        change g j d ∈ S
        rw [← hyd]
        exact hyS
      refine ⟨⟨d, hdS⟩, ?_, rfl⟩
      change (⟨g j d, hdS⟩ : S) ∈ F
      have hsub : (⟨g j d, hdS⟩ : S) = ⟨y, hyS⟩ := Subtype.ext hyd.symm
      rwa [hsub]
    · rintro ⟨⟨d, hdS⟩, hdF, rfl⟩
      exact ⟨⟨g j d, hdS⟩, hdF, rfl⟩
  rw [hpre]
  have hg_cont : Continuous (g j) := by
    rw [continuous_iff_coinduced_le, htY]
    exact le_iSup (fun k ↦ TopologicalSpace.coinduced (g k) inferInstance) j
  exact (hS.preimage hg_cont).isClosedEmbedding_subtypeVal.isClosedMap _ (hF j)

/-- Product with `Set.univ` preserves the homotopy extension property for closed subsets. -/
theorem hasHomotopyExtensionProperty_prod_univ {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set Y} (hA_closed : IsClosed A)
    (hA : HasHomotopyExtensionProperty A) :
    HasHomotopyExtensionProperty ((Set.univ : Set X) ×ˢ A) := by
  obtain ⟨r, hr, hr'⟩ := hA.exists_retraction
  refine hasHomotopyExtensionProperty_of_retraction (isClosed_univ.prod hA_closed)
    (r := ⟨fun q ↦ ((r (q.1, q.2.2)).1, (q.2.1, (r (q.1, q.2.2)).2)), by fun_prop⟩)
    (fun q ↦ ?_) (fun q hq ↦ ?_)
  · obtain h0 | hmem := mem_cylinderExtensionDomain_iff.mp (hr (q.1, q.2.2))
    · exact mem_cylinderExtensionDomain_iff.mpr (Or.inl h0)
    · exact mem_cylinderExtensionDomain_iff.mpr (Or.inr ⟨trivial, hmem⟩)
  · have hq' : (q.1, q.2.2) ∈ cylinderExtensionDomain A := by
      obtain h0 | ⟨_, hy⟩ := mem_cylinderExtensionDomain_iff.mp hq
      · exact mem_cylinderExtensionDomain_iff.mpr (Or.inl h0)
      · exact mem_cylinderExtensionDomain_iff.mpr (Or.inr hy)
    have hreq := hr' (q.1, q.2.2) hq'
    change ((r (q.1, q.2.2)).1, (q.2.1, (r (q.1, q.2.2)).2)) = q
    rw [hreq]

/-- Coproducts of closed cofibrations in `TopCat` have the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_range_sigmaMap {J : Type u} {X Y : J → TopCat.{u}}
    (j : ∀ c, X c ⟶ Y c) (hj_closed : ∀ c, IsClosed (Set.range (j c)))
    (hj_hep : ∀ c, HasHomotopyExtensionProperty (Set.range (j c))) :
    HasHomotopyExtensionProperty (Set.range (Limits.Sigma.map j)) := by
  have hmem : ∀ c {y : Y c}, y ∈ Set.range (j c) →
      Sigma.ι Y c y ∈ Set.range (Limits.Sigma.map j) := by
    rintro c y ⟨x, hx⟩
    exact ⟨Sigma.ι X c x, by
      rw [← ConcreteCategory.comp_apply, Sigma.ι_map]
      exact congrArg (Sigma.ι Y c) hx⟩
  rw [hasHomotopyExtensionProperty_iff]
  intro W _ f H hH
  have hG : ∀ c, ∃ Gc : C(unitInterval × Y c, W),
      (∀ y, Gc (0, y) = f (Sigma.ι Y c y)) ∧
      ∀ (t : unitInterval) (y : Y c) (hy : y ∈ Set.range (j c)),
        Gc (t, y) = H (t, ⟨Sigma.ι Y c y, hmem c hy⟩) := by
    intro c
    let Hc : C(unitInterval × Set.range (j c), W) :=
      H.comp ⟨fun q ↦ (q.1, ⟨Sigma.ι Y c q.2.val, hmem c q.2.property⟩), by fun_prop⟩
    obtain ⟨Gc, hGc0, hGc⟩ := (hj_hep c).exists_extension_of_isClosed (hj_closed c)
      (f.comp (Sigma.ι Y c).hom) Hc fun a ↦ by
        obtain ⟨x, hx⟩ := a.property
        have ha_mem : Sigma.ι Y c (j c x) ∈ Set.range (Limits.Sigma.map j) := hmem c ⟨x, rfl⟩
        have hsub : (⟨Sigma.ι Y c a.val, hmem c a.property⟩ : Set.range (Limits.Sigma.map j)) =
            ⟨Sigma.ι Y c (j c x), ha_mem⟩ :=
          Subtype.ext (congrArg (Sigma.ι Y c) hx.symm)
        calc
          Hc (0, a) = H (0, ⟨Sigma.ι Y c (j c x), ha_mem⟩) :=
            congrArg (fun z ↦ H (0, z)) hsub
          _ = f (Sigma.ι Y c (j c x)) := hH _
          _ = (f.comp (Sigma.ι Y c).hom) a.val :=
            congrArg (fun y ↦ f (Sigma.ι Y c y)) hx
    exact ⟨Gc, hGc0, fun t y hy ↦ hGc t ⟨y, hy⟩⟩
  choose Gc hGc0 hGc using hG
  refine ⟨TopCat.sigmaCylinderDesc Gc, fun q ↦ ?_, fun t a ↦ ?_⟩
  · obtain ⟨c, y, rfl⟩ := TopCat.exists_sigma_ι_eq Y q
    rw [TopCat.sigmaCylinderDesc_ι]
    exact hGc0 c y
  · obtain ⟨q, hq⟩ := a.property
    obtain ⟨c, x, rfl⟩ := TopCat.exists_sigma_ι_eq X q
    have ha : a.val = Sigma.ι Y c (j c x) := by
      rw [← hq, ← ConcreteCategory.comp_apply, Sigma.ι_map, ConcreteCategory.comp_apply]
    have ha_sub : a = ⟨Sigma.ι Y c (j c x), hmem c ⟨x, rfl⟩⟩ := Subtype.ext ha
    rw [ha_sub, TopCat.sigmaCylinderDesc_ι]
    exact hGc c t (j c x) ⟨x, rfl⟩

end CoinducedHelpers

section ReplacementSpace

variable {X : Type u} [TopologicalSpace X] {ι : Type u} (U : ι → TopologicalSpace.Opens X)
  (hU : ∀ i, ((U i : TopologicalSpace.Opens X) : Set X).Nonempty)

/-- Nerve of an indexed open cover `U : ι → Opens X` in `TopCat`. -/
abbrev OpenNerve (U : ι → TopologicalSpace.Opens X)
    (hU : ∀ i, ((U i : TopologicalSpace.Opens X) : Set X).Nonempty) :=
  openCoverNerve (X := TopCat.of X) U hU

/-- Weak simplicial replacement `{(x, y) ∈ X × |N(U)| | x ∈ U_i for all i ∈ supp(y)}`. -/
@[expose]
def NerveReplacement : Type u :=
  { p : X × Realization (OpenNerve U hU) // ∀ i ∈ p.2.val.support, p.1 ∈ U i }

/-- Intersection of open sets indexed by `σ : Finset ι`. -/
abbrev FaceOpen (σ : Finset ι) : Type u :=
  ↥((σ.inf U : TopologicalSpace.Opens X) : Set X)

/-- Membership in `σ.inf U` is pointwise membership in `U i` for `i ∈ σ`. -/
theorem mem_faceOpen_iff {σ : Finset ι} {x : X} :
    x ∈ ((σ.inf U : TopologicalSpace.Opens X) : Set X) ↔ ∀ i ∈ σ, x ∈ U i := by
  rw [TopologicalSpace.Opens.coe_finset_inf]
  simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Function.comp_apply,
    SetLike.mem_coe]

/-- Canonical face inclusion `U_σ × Δ^σ → NerveReplacement U hU`. -/
@[expose]
def faceIncl (σ : Face (OpenNerve U hU)) :
    FaceOpen U σ.val × StandardSimplex σ.val → NerveReplacement U hU :=
  fun q ↦ ⟨(q.1.val, faceInclusion (OpenNerve U hU) σ q.2), fun i hi ↦ by
    have hiσ : i ∈ σ.val := StandardSimplex.support_subset q.2 (by simpa using hi)
    exact (mem_faceOpen_iff U).mp q.1.property i hiσ⟩

@[simp]
theorem faceIncl_apply (σ : Face (OpenNerve U hU))
    (q : FaceOpen U σ.val × StandardSimplex σ.val) :
    (faceIncl U hU σ q).val = (q.1.val, faceInclusion (OpenNerve U hU) σ q.2) := rfl

/-- Coinduced topology on `NerveReplacement U hU` from the pieces `U_σ × Δ^σ`. -/
instance instTopologicalSpaceNerveReplacement : TopologicalSpace (NerveReplacement U hU) :=
  ⨆ σ : Face (OpenNerve U hU), TopologicalSpace.coinduced (faceIncl U hU σ) inferInstance

/-- Continuity of each piece inclusion `faceIncl U hU σ`. -/
theorem continuous_faceIncl (σ : Face (OpenNerve U hU)) :
    Continuous (faceIncl U hU σ) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun τ : Face (OpenNerve U hU) ↦
    TopologicalSpace.coinduced (faceIncl U hU τ) inferInstance) σ)

/-- Universal continuity criterion for maps out of `NerveReplacement U hU`. -/
theorem continuous_iff_faceIncl {Z : Type*} [TopologicalSpace Z]
    {f : NerveReplacement U hU → Z} :
    Continuous f ↔ ∀ σ : Face (OpenNerve U hU), Continuous (f ∘ faceIncl U hU σ) := by
  rw [continuous_iSup_dom]
  exact forall_congr' fun _ ↦ continuous_coinduced_dom

/-- First projection `NerveReplacement U hU → X`. -/
@[expose]
def piX : C(NerveReplacement U hU, X) where
  toFun p := p.val.1
  continuous_toFun := continuous_iff_faceIncl U hU |>.2 fun _ ↦
    continuous_subtypeVal.comp continuous_fst

@[simp]
theorem piX_apply (p : NerveReplacement U hU) : piX U hU p = p.val.1 := rfl

/-- Second projection `NerveReplacement U hU → Realization (OpenNerve U hU)`. -/
@[expose]
def piK : C(NerveReplacement U hU, Realization (OpenNerve U hU)) where
  toFun p := p.val.2
  continuous_toFun := continuous_iff_faceIncl U hU |>.2 fun σ ↦
    (continuous_faceInclusion (OpenNerve U hU) σ).comp continuous_snd

@[simp]
theorem piK_apply (p : NerveReplacement U hU) : piK U hU p = p.val.2 := rfl

private lemma openNerve_eq_nerve :
    OpenNerve U hU = nerve (fun i ↦ (U i : Set X)) hU := by
  ext σ
  change σ ∈ openCoverNerve (X := TopCat.of X) U hU ↔ σ ∈ nerve (fun i ↦ (U i : Set X)) hU
  rw [mem_openCoverNerve, mem_nerve_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, Set.mem_iInter₂.mpr ((mem_faceOpen_iff U).mp hx)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (mem_faceOpen_iff U).mpr (Set.mem_iInter₂.mp hx)⟩

private def realizationEqHomeomorph {K L : AbstractSimplicialComplex ι} (h : K = L) :
    K.Realization ≃ₜ L.Realization :=
  h ▸ Homeomorph.refl _

private lemma realizationEqHomeomorph_val {K L : AbstractSimplicialComplex ι} (h : K = L)
    (y : K.Realization) : (realizationEqHomeomorph h y).val = y.val := by
  subst h; rfl

private lemma realizationEqHomeomorph_symm_val {K L : AbstractSimplicialComplex ι} (h : K = L)
    (y : L.Realization) : ((realizationEqHomeomorph h).symm y).val = y.val := by
  subst h; rfl

private def nerveReplacementHomeomorph :
    NerveReplacement U hU ≃ₜ NerveHomotopyColimit (fun i ↦ (U i : Set X)) hU := by
  have hEq : OpenNerve U hU = nerve (fun i ↦ (U i : Set X)) hU := openNerve_eq_nerve U hU
  let eR : (OpenNerve U hU).Realization ≃ₜ (nerve (fun i ↦ (U i : Set X)) hU).Realization :=
    realizationEqHomeomorph hEq
  have heR_val : ∀ y, (eR y).val = y.val := realizationEqHomeomorph_val hEq
  have heR_symm_val : ∀ y, (eR.symm y).val = y.val := realizationEqHomeomorph_symm_val hEq
  refine {
    toFun := fun p ↦ ⟨p.val.1, eR p.val.2, fun i hi ↦ p.property i (heR_val p.val.2 ▸ hi)⟩
    invFun := fun z ↦ ⟨(z.point, eR.symm z.coord), fun i hi ↦
      z.mem_of_mem_support i (heR_symm_val z.coord ▸ hi)⟩
    left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (eR.symm_apply_apply p.val.2))
    right_inv := fun z ↦ NerveHomotopyColimit.ext rfl (eR.apply_symm_apply z.coord)
    continuous_toFun := (continuous_iff_faceIncl U hU).2 fun σ ↦ by
      let τ : Face (nerve (fun i ↦ (U i : Set X)) hU) := ⟨σ.val, hEq ▸ σ.property⟩
      let g : FaceOpen U σ.val × StandardSimplex σ.val →
          ↥(⋂ i ∈ τ.val, (U i : Set X)) × StandardSimplex τ.val :=
        fun q ↦ (⟨q.1.val, Set.mem_iInter₂.mpr ((mem_faceOpen_iff U).mp q.1.property)⟩, q.2)
      have hg : Continuous g :=
        ((continuous_subtypeVal.comp continuous_fst).subtype_mk _).prodMk continuous_snd
      exact ((NerveHomotopyColimit.continuous_faceMap _ hU τ).comp hg).congr fun q ↦
        NerveHomotopyColimit.ext rfl (Subtype.ext (by
          change (faceInclusion _ τ q.2).val = (eR (faceInclusion _ σ q.2)).val
          rw [heR_val, faceInclusion_val, faceInclusion_val]))
    continuous_invFun := (NerveHomotopyColimit.continuous_iff_faceMap _ hU).2 fun τ ↦ by
      let σ : Face (OpenNerve U hU) := ⟨τ.val, hEq.symm ▸ τ.property⟩
      let g : ↥(⋂ i ∈ τ.val, (U i : Set X)) × StandardSimplex τ.val →
          FaceOpen U σ.val × StandardSimplex σ.val :=
        fun q ↦ (⟨q.1.val, (mem_faceOpen_iff U).mpr (Set.mem_iInter₂.mp q.1.property)⟩, q.2)
      have hg : Continuous g :=
        ((continuous_subtypeVal.comp continuous_fst).subtype_mk _).prodMk continuous_snd
      exact ((continuous_faceIncl U hU σ).comp hg).congr fun q ↦
        Subtype.ext (Prod.ext rfl (Subtype.ext (by
          change (faceInclusion _ σ q.2).val = (eR.symm (faceInclusion _ τ q.2)).val
          rw [heR_symm_val, faceInclusion_val, faceInclusion_val]))) }

/-- On a paracompact Hausdorff space covered by `U`, `piX` is a homotopy equivalence. -/
theorem piX_homotopyEquiv [T2Space X] [ParacompactSpace X]
    (hcover : ⋃ i, (U i : Set X) = Set.univ) :
    ∃ e : ContinuousMap.HomotopyEquiv (NerveReplacement U hU) X, e.toFun = piX U hU := by
  obtain ⟨e, he⟩ := exists_nerveHomotopyColimit_homotopyEquiv_projSpace
    (fun i ↦ (U i : Set X)) (fun i ↦ (U i).isOpen) hU hcover
  refine ⟨(nerveReplacementHomeomorph U hU).toHomotopyEquiv.trans e, ContinuousMap.ext fun p ↦ ?_⟩
  change e.toFun (nerveReplacementHomeomorph U hU p) = p.val.1
  rw [he]
  rfl

end ReplacementSpace

end AbstractSimplicialComplex
