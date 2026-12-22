module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.CohomDimGluing
public import PaperLib.Combinatorics.AbstractCubeComplex.CycleComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotientCovering
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCubeComplex
import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd.CellularCohomology
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.AlgebraicTopology.Sphere.Zero

/-!
# Cohomological Lower Bound for Davis Quotients and Cycle Complex Helpers

Establishes the integral cohomological lower bound on torsion-free parity-preserving finite-index
quotients `D_Γ / Λ` of the Davis complex, together with parity-preserving subgroup existence and
cohomological dimension helpers for `AbstractCubeComplex.cycleCubeComplex`.

## Main declarations

- **Parity homomorphism & quotient subgroup**: `SimpleGraph.racgParityHom`,
  `SimpleGraph.racgParityHom_def`, `SimpleGraph.racgParityHom_racgSimple`,
  `SimpleGraph.exists_torsionFree_quotient_subgroup_parity_length_gt`.
- **Cohomological lower bound**:
  `SimpleGraph.not_isZero_singularCohomology_davisQuotient_int`.
- **Cycle complex helpers**:
  `AbstractCubeComplex.cycleCubeComplex.barycentricSubdivision_hasCohomDimLE_one`,
  `AbstractCubeComplex.cycleCubeComplex.not_isZero_singularCohomology_one_int`,
  `AbstractCubeComplex.cycleCubeComplex.hasCohomDimLE_vertexLink`,
  `AbstractCubeComplex.cycleCubeComplex.hasCohomDimLE_linkActive_vertexLink`.
- **Witnesses**:
  `SimpleGraph.witness_not_isZero_singularCohomology_davisQuotient_cycleGraph_five`,
  `SimpleGraph.witness_isZero_singularCohomology_bot_and_infiniteIndex`,
  `AbstractCubeComplex.witness_cycleCubeComplex_five_cohomDim`.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti
open TauCeti.AbstractSimplicialComplex

namespace SimpleGraph

/-! ### 1. Parity Homomorphism and Parity-Preserving Quotient Subgroups -/

section ParitySubgroup

variable {V : Type*} (Γ : SimpleGraph V)

/-- Canonical parity homomorphism `W(Γ) →* ℤˣ` sending every simple reflection
`Γ.racgSimple v` to `-1`. -/
@[expose] def racgParityHom : Γ.RightAngledCoxeterGroup →* ℤˣ :=
  Γ.racgLift (fun _ ↦ (-1 : ℤˣ)) (fun _ ↦ by decide) (fun _ ↦ Commute.all _ _)

/-- Definitional equation for `Γ.racgParityHom`. -/
theorem racgParityHom_def :
    Γ.racgParityHom =
      Γ.racgLift (fun _ ↦ (-1 : ℤˣ)) (fun _ ↦ by decide) (fun _ ↦ Commute.all _ _) := rfl

/-- `Γ.racgParityHom` sends every simple reflection `Γ.racgSimple v` to `-1`. -/
@[simp, grind =]
theorem racgParityHom_racgSimple (v : V) : Γ.racgParityHom (Γ.racgSimple v) = -1 :=
  Γ.racgLift_racgSimple (fun _ ↦ (-1 : ℤˣ)) (fun _ ↦ by decide) (fun _ ↦ Commute.all _ _) v

/-- Every finite-rank Right-Angled Coxeter Group `W(Γ)` admits a torsion-free finite-index
normal subgroup `Λ ≤ Γ.racgParityHom.ker` whose nontrivial elements all have Coxeter word length
strictly greater than `r`. -/
theorem exists_torsionFree_quotient_subgroup_parity_length_gt [Finite V] (r : ℕ) :
    ∃ Λ : Subgroup Γ.RightAngledCoxeterGroup,
      Λ.Normal ∧ Λ.FiniteIndex ∧ IsMulTorsionFree Λ ∧ Λ ≤ Γ.racgParityHom.ker ∧
        ∀ g ∈ Λ, g ≠ 1 → r < Γ.rightAngledCoxeterSystem.length g := by
  obtain ⟨Λ₀, hnorm₀, _, htf₀, hr₀⟩ := Γ.exists_torsionFree_quotient_subgroup_length_gt r
  let Λ : Subgroup Γ.RightAngledCoxeterGroup := Λ₀ ⊓ Γ.racgParityHom.ker
  have : Finite (Γ.RightAngledCoxeterGroup ⧸ Γ.racgParityHom.ker) :=
    Finite.of_injective _ (QuotientGroup.quotientKerEquivRange Γ.racgParityHom).injective
  have : Γ.racgParityHom.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hnorm_ker : Γ.racgParityHom.ker.Normal := inferInstance
  refine ⟨Λ, ⟨fun n hn g ↦ ⟨hnorm₀.conj_mem n hn.1 g, hnorm_ker.conj_mem n hn.2 g⟩⟩,
    inferInstance, ?_, inf_le_right, fun g hg hg1 ↦ hr₀ g hg.1 hg1⟩
  rw [isMulTorsionFree_iff_not_isOfFinOrder] at htf₀ ⊢
  rintro ⟨g, hg⟩ hg1 hfin_g
  refine htf₀ (a := ⟨g, hg.1⟩) (fun h ↦ hg1 (Subtype.ext
    (congrArg (fun x : Λ₀ ↦ (x : Γ.RightAngledCoxeterGroup)) h))) ?_
  rw [isOfFinOrder_iff_pow_eq_one] at hfin_g ⊢; obtain ⟨m, hm0, hm⟩ := hfin_g
  exact ⟨m, hm0, Subtype.ext (by simpa using congrArg Subtype.val hm)⟩

end ParitySubgroup

/-! ### 2. Card-Refining Linear Orders and Homology/Cohomology Helpers -/

section LinearOrderAndHomologyHelpers

private structure CardOrd {α : Type*} (f : α → ℕ) where val : α

private lemma cardOrd_val_inj {α : Type*} {f : α → ℕ} :
    Function.Injective (CardOrd.val : CardOrd f → α) := by rintro ⟨a⟩ ⟨b⟩ rfl; rfl

@[instance_reducible]
private def cardLinearOrder {α : Type*} [Finite α] (f : α → ℕ) : LinearOrder α := by
  classical
  let : Fintype α := Fintype.ofFinite α
  exact LinearOrder.lift' (fun a ↦ toLex (f a, Fintype.equivFin α a)) fun a b hab ↦
    (Fintype.equivFin α).injective
      (congrArg (fun x : Lex (ℕ × Fin (Fintype.card α)) ↦ (ofLex x).2) hab)

private noncomputable instance instLinearOrderCardOrd {α : Type*} [Finite α] {f : α → ℕ} :
    LinearOrder (CardOrd f) :=
  @LinearOrder.lift' (CardOrd f) α (cardLinearOrder f) CardOrd.val cardOrd_val_inj

private lemma cardOrd_lt {α : Type*} [Finite α] {f : α → ℕ} {a b : CardOrd f}
    (h : f a.val < f b.val) : a < b := by
  classical
  let : Fintype α := Fintype.ofFinite α
  change (toLex (f a.val, Fintype.equivFin α a.val) : Lex (ℕ × Fin (Fintype.card α))) <
    toLex (f b.val, Fintype.equivFin α b.val)
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

private lemma cardOrd_le {α : Type*} [Finite α] {f : α → ℕ} {a b : CardOrd f}
    (hab : a ≤ b) : f a.val ≤ f b.val := by
  by_contra hlt; push Not at hlt; exact not_lt_of_ge hab (cardOrd_lt hlt)

private def cardOrdComplex {α : Type*} (f : α → ℕ) (K : _root_.AbstractSimplicialComplex α) :
    _root_.AbstractSimplicialComplex (CardOrd f) where
  faces := { σ | ∃ τ ∈ K, ∀ x, x ∈ τ ↔ ∃ y ∈ σ, y.val = x }
  isRelLowerSet_faces := by
    rintro σ ⟨τ, hτ, hiff⟩; refine ⟨?_, fun σ' hsub ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hτ).1; obtain ⟨y, hy, _⟩ := (hiff x).mp hx
      exact ⟨y, hy⟩
    · classical
      let τ' := τ.filter (fun x ↦ ∃ y ∈ σ', y.val = x)
      have hne : τ'.Nonempty :=
        ⟨y.val, Finset.mem_filter.mpr ⟨(hiff y.val).mpr ⟨y, hsub hy, rfl⟩, y, hy, rfl⟩⟩
      exact ⟨τ', (K.isRelLowerSet_faces hτ).2 (Finset.filter_subset _ _) hne, fun x ↦
        ⟨fun hx ↦ (Finset.mem_filter.mp hx).2, fun ⟨z, hz, hzx⟩ ↦
          Finset.mem_filter.mpr ⟨(hiff x).mpr ⟨z, hsub hz, hzx⟩, z, hz, hzx⟩⟩⟩
  singleton_mem x := ⟨{x.val}, K.singleton_mem x.val, fun _ ↦ by
    simp [Finset.mem_singleton, eq_comm]⟩

private lemma cardOrdComplex_realizationHomeo {α : Type*} (f : α → ℕ)
    (K : _root_.AbstractSimplicialComplex α) :
    Nonempty ((cardOrdComplex f K).Realization ≃ₜ K.Realization) := by
  classical
  let e : PreAbstractSimplicialComplex.SimplicialEquiv
      (cardOrdComplex f K).toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    { toEquiv := ⟨CardOrd.val, CardOrd.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
      map_mem_iff' := fun σ ↦ by
        change (Finset.map ⟨CardOrd.val, cardOrd_val_inj⟩ σ ∈ K) ↔ _
        rw [Finset.map_eq_image]
        exact ⟨fun h ↦ ⟨σ.image CardOrd.val, h, fun x ↦ Finset.mem_image⟩,
          fun ⟨τ, hτ, hiff⟩ ↦ (by ext x; simp [hiff] : σ.image CardOrd.val = τ) ▸ hτ⟩ }
  exact ⟨e.toSimplicialMap.realizationHomeomorph e.symm.toSimplicialMap
    (by apply DFunLike.ext; intro x; simp) (by apply DFunLike.ext; intro x; simp)⟩

private lemma eq_of_strictMono_of_image_eq {α : Type*} [LinearOrder α] {k : ℕ}
    {f g : Fin (k + 1) → α} (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hs : (Finset.univ.image f).card = k + 1 := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  exact (Finset.orderEmbOfFin_unique hs
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hf).trans
    (Finset.orderEmbOfFin_unique hs (fun i ↦ by
      rw [him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hg).symm

private lemma cardOrd_cell_subset {β : Type*} {Q : Finset β → Prop}
    [Finite { s : Finset β // Q s }] {k : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell
      (cardOrdComplex (fun s : { s : Finset β // Q s } ↦ s.val.card)
        (AbstractSimplicialComplex.orderComplex { s : Finset β // Q s })) k)
    {i j : Fin (k + 1)} (hij : i ≤ j) :
    (c.vertexEmbedding i).val.val ⊆ (c.vertexEmbedding j).val.val := by
  obtain ⟨τ, hτ, hiff⟩ := c.val.property
  have hchain := (AbstractSimplicialComplex.mem_orderComplex_iff'.mp hτ).2
  rcases hchain _ ((hiff _).mpr ⟨c.vertexEmbedding i, c.vertexEmbedding_mem i, rfl⟩)
      _ ((hiff _).mpr ⟨c.vertexEmbedding j, c.vertexEmbedding_mem j, rfl⟩) with h1 | h2
  · exact h1
  · exact (Finset.eq_of_subset_of_card_le h2
      (cardOrd_le (c.strictMono_vertexEmbedding.monotone hij))).symm.subset

private lemma orderedSimplicialCohomology_isZero_iff_singularCohomology
    {ι : Type} [LinearOrder ι] [Finite ι] (K : _root_.AbstractSimplicialComplex ι) (d : ℕ) :
    Limits.IsZero
        (((orderedSimplicialChainComplex K ℤ).linearYonedaObj ℤ (ModuleCat.of ℤ ℤ)).homology d) ↔
      Limits.IsZero ((TopCat.of K.Realization).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) d) := by
  let : Topology.CWComplex (Set.univ : Set K.Realization) :=
    AbstractSimplicialComplex.realizationCWComplex K
  have : Finite (SetLike.Face K) := Subtype.finite
  let : Topology.RelCWComplex.Finite (Set.univ : Set K.Realization) :=
    AbstractSimplicialComplex.finite_realizationCWComplex K
  let isoChain := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ)
    d).mapIso ((TauCeti.ChainComplex.linearYonedaFunctor ℤ (ModuleCat.of ℤ ℤ)).mapIso
      (TauCeti.cellularChainComplexRealizationIso K ℤ).op)
  let isoCell := TauCeti.cellularSingularCohomologyIso (Set.univ : Set K.Realization) ℤ
    (ModuleCat.of ℤ ℤ) d
  have hbase : (Topology.RelCWComplex.skeletonLT (Set.univ : Set K.Realization) (D := ∅)
      (0 : ℕ∞) : Set K.Realization) = (∅ : Set K.Realization) :=
    Topology.CWComplex.skeletonLT_zero_eq_empty (C := (Set.univ : Set K.Realization))
  let fPair : TauCeti.complexBasePair (Set.univ : Set K.Realization) ⟶
      TopPair.ofSubset (X := TopCat.of K.Realization) (∅ : Set K.Realization) :=
    TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ x.val, continuous_subtypeVal⟩)
      (TopCat.ofHom ⟨fun x ↦ ⟨x.val, hbase.subset x.property⟩, continuous_subtypeVal.subtype_mk _⟩)
      (by ext; rfl)
  let gPair : TopPair.ofSubset (X := TopCat.of K.Realization) (∅ : Set K.Realization) ⟶
      TauCeti.complexBasePair (Set.univ : Set K.Realization) :=
    TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x, Set.mem_univ _⟩, continuous_id.subtype_mk _⟩)
      (TopCat.ofHom ⟨fun x ↦ ⟨x.val, hbase.symm.subset x.property⟩,
          continuous_subtypeVal.subtype_mk _⟩)
      (by ext; rfl)
  let ePair : TauCeti.complexBasePair (Set.univ : Set K.Realization) ≅
      TopPair.ofSubset (X := TopCat.of K.Realization) (∅ : Set K.Realization) :=
    ⟨fPair, gPair, by ext : 1 <;> ext <;> rfl, by ext : 1 <;> ext <;> rfl⟩
  let isoPair := (TopPair.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ ℤ) d).mapIso ePair.op
  have : IsEmpty (TopPair.ofSubset (X := TopCat.of K.Realization) (∅ : Set K.Realization)).snd :=
    Subtype.isEmpty_false
  let isoEmpty := asIso (TopPair.singularCohomologyπ (TopPair.ofSubset
    (X := TopCat.of K.Realization) (∅ : Set K.Realization)) (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ ℤ) d)
  exact (isoChain ≪≫ isoCell ≪≫ isoPair.symm ≪≫ isoEmpty).isZero_iff

private def cellEquivOfCardOrd {α : Type*} [DecidableEq α] {f : α → ℕ} [Finite α]
    (K : _root_.AbstractSimplicialComplex α) (k : ℕ) :
    AbstractSimplicialComplex.RealizationCell (cardOrdComplex f K) k ≃
      AbstractSimplicialComplex.RealizationCell K k where
  toFun c := ⟨⟨c.val.val.image CardOrd.val, by
    obtain ⟨τ, hτ, hiff⟩ := c.val.property
    exact (by ext x; exact Finset.mem_image.trans (hiff x).symm :
      c.val.val.image CardOrd.val = τ) ▸ hτ⟩, by
    rw [Finset.card_image_of_injective _ cardOrd_val_inj, c.property]⟩
  invFun d := ⟨⟨d.val.val.image CardOrd.mk, ⟨d.val.val, d.val.property, fun x ↦ by
    simp only [Finset.mem_image]
    exact ⟨fun hx ↦ ⟨⟨x⟩, ⟨x, hx, rfl⟩, rfl⟩, by rintro ⟨_, ⟨y, hy, rfl⟩, h⟩; exact h ▸ hy⟩⟩⟩, by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg CardOrd.val h), d.property]⟩
  left_inv _ := AbstractSimplicialComplex.RealizationCell.ext (by
    ext ⟨x⟩; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, h⟩; exact h ▸ ha, fun hx ↦ ⟨x, ⟨⟨x⟩, hx, rfl⟩, rfl⟩⟩)
  right_inv _ := AbstractSimplicialComplex.RealizationCell.ext (by ext x; simp)

private lemma cellEquivOfCardOrd_vertexEmbedding {α : Type*} [DecidableEq α] [Finite α]
    (f : α → ℕ) (K : _root_.AbstractSimplicialComplex α) (k : ℕ)
    (c : AbstractSimplicialComplex.RealizationCell (cardOrdComplex f K) k) (i : Fin (k + 1)) :
    let _ : LinearOrder α := cardLinearOrder f
    (cellEquivOfCardOrd K k c).vertexEmbedding i = (c.vertexEmbedding i).val := by
  let _ : LinearOrder α := cardLinearOrder f
  have h : ⇑(cellEquivOfCardOrd K k c).vertexEmbedding = fun j ↦ (c.vertexEmbedding j).val := by
    refine eq_of_strictMono_of_image_eq (cellEquivOfCardOrd K k c).strictMono_vertexEmbedding
      (fun a b hab ↦ c.strictMono_vertexEmbedding hab) ?_
    rw [(cellEquivOfCardOrd K k c).image_vertexEmbedding]
    dsimp [cellEquivOfCardOrd]; rw [← c.image_vertexEmbedding]
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, h⟩ ↦ ⟨j, h⟩, fun ⟨j, hj⟩ ↦ ⟨_, ⟨j, rfl⟩, hj⟩⟩
  exact congrFun h i

private lemma cellEquivOfCardOrd_face {α : Type*} [DecidableEq α] [Finite α]
    (f : α → ℕ) (K : _root_.AbstractSimplicialComplex α) (k : ℕ)
    (c : AbstractSimplicialComplex.RealizationCell (cardOrdComplex f K) (k + 1))
    (j : Fin (k + 2)) :
    let _ : LinearOrder α := cardLinearOrder f
    (cellEquivOfCardOrd K (k + 1) c).face j = cellEquivOfCardOrd K k (c.face j) := by
  let _ : LinearOrder α := cardLinearOrder f
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    cellEquivOfCardOrd_vertexEmbedding f K (k + 1) c j]
  dsimp [cellEquivOfCardOrd]
  rw [AbstractSimplicialComplex.RealizationCell.face_val]
  ext x; simp only [Finset.mem_erase, Finset.mem_image]
  exact ⟨fun ⟨hxne, w, hw, hwx⟩ ↦ ⟨w, ⟨fun h ↦ hxne (hwx ▸ congrArg CardOrd.val h), hw⟩, hwx⟩,
    fun ⟨w, ⟨hwne, hw⟩, hwx⟩ ↦ ⟨fun h ↦ hwne (cardOrd_val_inj (hwx.trans h)), w, hw, hwx⟩⟩

end LinearOrderAndHomologyHelpers

/-! ### 3. Cohomological Lower Bound on `|D_Γ / Λ|` -/

section DavisQuotientLowerBound

section QuotientOps

variable {V : Type} (Γ : SimpleGraph V) {Λ : Subgroup Γ.RightAngledCoxeterGroup}

private def cosetRep (q : Γ.DavisQuotientVertex Λ) : Γ.RightAngledCoxeterGroup := by
  classical
  exact if q = Γ.davisQuotientProj Λ 1 then 1 else (Γ.davisQuotientProj_surjective Λ q).choose

private lemma davisQuotientProj_cosetRep (q : Γ.DavisQuotientVertex Λ) :
    Γ.davisQuotientProj Λ (cosetRep Γ q) = q := by
  classical
  dsimp [cosetRep]; split_ifs with h
  exacts [h.symm, (Γ.davisQuotientProj_surjective Λ q).choose_spec]

private def quotientParity (q : Γ.DavisQuotientVertex Λ) : ℤˣ :=
  Γ.racgParityHom (cosetRep Γ q)

private lemma quotientParity_proj (hker : Λ ≤ Γ.racgParityHom.ker)
    (w : Γ.RightAngledCoxeterGroup) :
    quotientParity Γ (Γ.davisQuotientProj Λ w) = Γ.racgParityHom w := by
  obtain ⟨g, hg, hgw⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp
    (davisQuotientProj_cosetRep Γ (Γ.davisQuotientProj Λ w))
  dsimp [quotientParity]; conv_rhs => rw [← hgw]; rw [map_mul, hker hg, one_mul]

private def quotientRightMul (s : V) (q : Γ.DavisQuotientVertex Λ) : Γ.DavisQuotientVertex Λ :=
  Γ.davisQuotientProj Λ (cosetRep Γ q * Γ.racgSimple s)

private lemma quotientRightMul_proj (s : V) (w : Γ.RightAngledCoxeterGroup) :
    quotientRightMul Γ s (Γ.davisQuotientProj Λ w) =
      Γ.davisQuotientProj Λ (w * Γ.racgSimple s) := by
  obtain ⟨g, hg, hgw⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp
    (davisQuotientProj_cosetRep Γ (Γ.davisQuotientProj Λ w))
  dsimp [quotientRightMul]; conv_rhs => rw [← hgw, mul_assoc]
  rw [Γ.davisQuotientProj_mul_mem Λ hg]

private lemma quotientRightMul_involutive (s : V) :
    Function.Involutive (quotientRightMul Γ (Λ := Λ) s) := fun q ↦ by
  obtain ⟨w, rfl⟩ := Γ.davisQuotientProj_surjective Λ q; simp [quotientRightMul_proj, mul_assoc]

private lemma quotientParity_quotientRightMul (hker : Λ ≤ Γ.racgParityHom.ker) (s : V)
    (q : Γ.DavisQuotientVertex Λ) :
    quotientParity Γ (quotientRightMul Γ s q) = -(quotientParity Γ q) := by
  obtain ⟨w, rfl⟩ := Γ.davisQuotientProj_surjective Λ q
  rw [quotientRightMul_proj, quotientParity_proj Γ hker, quotientParity_proj Γ hker, map_mul,
    Γ.racgParityHom_racgSimple]; simp

private def qCube (q : Γ.DavisQuotientVertex Λ) (S : Finset V) (hS : Γ.IsClique (S : Set V)) :
    { τ : Finset (Γ.DavisQuotientVertex Λ) // τ ∈ Γ.davisQuotientCubes Λ } :=
  ⟨by classical exact (Γ.davisCube (cosetRep Γ q) S hS).image (Γ.davisQuotientProj Λ),
    ⟨Γ.davisCube (cosetRep Γ q) S hS, Γ.davisCube_mem_davisCubes _ S hS, rfl⟩⟩

private lemma qCube_eq_of_proj {w : Γ.RightAngledCoxeterGroup} {q : Γ.DavisQuotientVertex Λ}
    (hw : Γ.davisQuotientProj Λ w = q) (S : Finset V) (hS : Γ.IsClique (S : Set V)) :
    (qCube Γ q S hS).val =
      by classical exact (Γ.davisCube w S hS).image (Γ.davisQuotientProj Λ) := by
  classical
  obtain ⟨g, hg, hgw⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp
    (hw.trans (davisQuotientProj_cosetRep Γ q).symm)
  dsimp [qCube]; ext y; simp only [Finset.mem_image, Γ.mem_davisCube_iff hS]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨g⁻¹ * x, by
      rwa [← hgw, show (g * w)⁻¹ * x = w⁻¹ * (g⁻¹ * x) by group] at hx,
      by rw [Γ.davisQuotientProj_mul_mem Λ (Subgroup.inv_mem _ hg), hy]⟩,
    fun ⟨x, hx, hy⟩ ↦ ⟨g * x, by rwa [← hgw, show (g * w)⁻¹ * (g * x) = w⁻¹ * x by group],
      by rw [Γ.davisQuotientProj_mul_mem Λ hg, hy]⟩⟩

private lemma card_qCube (htf : IsMulTorsionFree Λ)
    (q : Γ.DavisQuotientVertex Λ) (S : Finset V) (hS : Γ.IsClique (S : Set V)) :
    (qCube Γ q S hS).val.card = 2 ^ S.card := by
  classical
  dsimp [qCube]
  rw [Finset.card_image_of_injOn (Γ.injOn_davisQuotientProj_davisCube htf
    (Γ.davisCube_mem_davisCubes (cosetRep Γ q) S hS)), Γ.card_davisCube]

private lemma qCube_quotientRightMul {s : V} {S : Finset V} (hs : s ∈ S)
    (hS : Γ.IsClique (S : Set V)) (q : Γ.DavisQuotientVertex Λ) :
    qCube Γ (quotientRightMul Γ s q) S hS = qCube Γ q S hS := by
  apply Subtype.ext
  rw [qCube_eq_of_proj Γ (w := cosetRep Γ q * Γ.racgSimple s)
      (by rw [← quotientRightMul_proj, davisQuotientProj_cosetRep]) S hS,
    qCube_eq_of_proj Γ (w := cosetRep Γ q) (davisQuotientProj_cosetRep Γ q) S hS]
  have hmem : cosetRep Γ q * Γ.racgSimple s ∈ Γ.davisCube (cosetRep Γ q) S hS := by
    rw [Γ.mem_davisCube_iff, inv_mul_cancel_left, Γ.racgSimple_def]
    exact Γ.rightAngledCoxeterSystem.simple_mem_parabolic hs
  rw [Γ.davisCube_eq_of_mem hS hmem]

private lemma singleton_subset_qCube (q : Γ.DavisQuotientVertex Λ) (S : Finset V)
    (hS : Γ.IsClique (S : Set V)) :
    ({q} : Finset (Γ.DavisQuotientVertex Λ)) ⊆ (qCube Γ q S hS).val := by
  classical
  rw [Finset.singleton_subset_iff]
  exact Finset.mem_image.mpr
    ⟨cosetRep Γ q, Γ.self_mem_davisCube (cosetRep Γ q) S hS, davisQuotientProj_cosetRep Γ q⟩

private lemma qCube_mono (q : Γ.DavisQuotientVertex Λ) {S₁ S₂ : Finset V}
    (hS₁ : Γ.IsClique (S₁ : Set V)) (hS₂ : Γ.IsClique (S₂ : Set V)) (hsub : S₁ ⊆ S₂) :
    (qCube Γ q S₁ hS₁).val ⊆ (qCube Γ q S₂ hS₂).val := by
  classical exact Finset.image_subset_image ((Γ.davisCube_subset_davisCube_iff hS₁ hS₂).mpr hsub)

private lemma subset_of_qCube_subset [Finite V] (hnorm : Λ.Normal)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    {A B : Finset V} (hA : Γ.IsClique (A : Set V)) (hB : Γ.IsClique (B : Set V))
    (hsub : (qCube Γ (Γ.davisQuotientProj Λ 1) A hA).val ⊆
      (qCube Γ (Γ.davisQuotientProj Λ 1) B hB).val) : A ⊆ B := by
  classical
  rw [qCube_eq_of_proj Γ (w := 1) rfl, qCube_eq_of_proj Γ (w := 1) rfl] at hsub
  obtain ⟨g, hg, hgsub⟩ := Γ.exists_smul_subset_of_image_subset hnorm hr
    (Γ.davisCube_mem_davisCubes 1 A hA) (Γ.davisCube_mem_davisCubes 1 B hB) hsub
  have hgB : g ∈ Γ.davisCube 1 B hB := by
    simpa using hgsub (Finset.mem_image_of_mem _ (Γ.self_mem_davisCube 1 A hA))
  have hlen : Γ.rightAngledCoxeterSystem.length g ≤ Nat.card V := by
    simpa using Γ.length_inv_mul_le_card_of_mem_davisCube (Γ.davisCube_mem_davisCubes 1 B hB)
      (Γ.self_mem_davisCube 1 B hB) hgB
  have hg1 : g = 1 := by by_contra hne; have := hr g hg hne; omega
  exact (Γ.davisCube_subset_davisCube_iff hA hB).mp fun x hx ↦ by
    simpa [hg1] using hgsub (Finset.mem_image_of_mem _ hx)

private def qLinkIso [Finite V] (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    {τ : Finset (Γ.DavisQuotientVertex Λ) //
      τ ∈ Γ.davisQuotientCubes Λ ∧ {Γ.davisQuotientProj Λ 1} ⊂ τ} ≃o
      {S : Finset V // S ∈ Γ.cliqueComplex} := by
  classical
  let q₀ := Γ.davisQuotientProj Λ 1
  have hlhs : ∀ τ : {τ // τ ∈ Γ.davisQuotientCubes Λ ∧ {q₀} ⊂ τ},
      ∃ S : {S : Finset V // S ∈ Γ.cliqueComplex},
        (qCube Γ q₀ S.val (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2).val = τ.val := by
    rintro ⟨τ, ⟨σ₀, hσ₀, rfl⟩, hss⟩
    have hsub : ({1} : Finset _).image (Γ.davisQuotientProj Λ) ⊆
        σ₀.image (Γ.davisQuotientProj Λ) := by rw [Finset.image_singleton]; exact hss.subset
    obtain ⟨g, hg, hgsub⟩ := Γ.exists_smul_subset_of_image_subset hnorm hr
      (Γ.singleton_mem_davisCubes 1) hσ₀ hsub
    let σ := σ₀.image (fun x ↦ g⁻¹ * x)
    have h1σ : 1 ∈ σ := Finset.mem_image.mpr
      ⟨g * 1, hgsub (Finset.mem_image_of_mem _ (Finset.mem_singleton_self 1)), by group⟩
    obtain ⟨S, hS, hσeq⟩ := Γ.exists_davisCube_eq (Γ.image_mul_mem_davisCubes g⁻¹ hσ₀) h1σ
    have hτeq : σ.image (Γ.davisQuotientProj Λ) = σ₀.image (Γ.davisQuotientProj Λ) := by
      ext y; simp only [σ, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ ↦ ⟨a, ha, by
        rwa [Γ.davisQuotientProj_mul_mem Λ (Subgroup.inv_mem _ hg)] at hy⟩,
        fun ⟨a, ha, hy⟩ ↦ ⟨g⁻¹ * a, ⟨a, ha, rfl⟩, by
          rwa [Γ.davisQuotientProj_mul_mem Λ (Subgroup.inv_mem _ hg)]⟩⟩
    have hSne : S.Nonempty := by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hqeq : (qCube Γ q₀ S hS).val = σ₀.image (Γ.davisQuotientProj Λ) := by
        rw [qCube_eq_of_proj Γ (w := 1) rfl S hS, ← hσeq, hτeq]
      have := Finset.card_lt_card hss
      rw [Finset.card_singleton, ← hqeq, card_qCube Γ htf, hne] at this; simp at this
    exact ⟨⟨S, SimpleGraph.mem_cliqueComplex_iff.mpr ⟨hSne, hS⟩⟩,
      by rw [qCube_eq_of_proj Γ (w := 1) rfl S hS, ← hσeq, hτeq]⟩
  have hinv_mem : ∀ S : {S : Finset V // S ∈ Γ.cliqueComplex},
      (qCube Γ q₀ S.val (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2).val ∈
          Γ.davisQuotientCubes Λ ∧
        {q₀} ⊂ (qCube Γ q₀ S.val (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2).val :=
    fun S ↦ ⟨(qCube Γ q₀ S.val (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2).property,
      Finset.ssubset_iff_subset_ne.mpr
        ⟨singleton_subset_qCube Γ q₀ S.val
            (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2, fun heq ↦ by
        have hcard := congrArg Finset.card heq
        rw [Finset.card_singleton, card_qCube Γ htf] at hcard
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          (Finset.card_pos.mpr (SimpleGraph.mem_cliqueComplex_iff.mp S.property).1)
        omega⟩⟩
  exact
    { toFun := fun τ ↦ (hlhs τ).choose
      invFun := fun S ↦ ⟨(qCube Γ q₀ S.val (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2).val,
        hinv_mem S⟩
      left_inv := fun τ ↦ Subtype.ext (hlhs τ).choose_spec
      right_inv := fun S ↦ Subtype.ext (by
        let S' := (hlhs ⟨(qCube Γ q₀ S.val (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2).val,
          hinv_mem S⟩).choose
        have hqeq : (qCube Γ q₀ S'.val (SimpleGraph.mem_cliqueComplex_iff.mp S'.property).2).val =
            (qCube Γ q₀ S.val (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2).val :=
          (hlhs ⟨(qCube Γ q₀ S.val (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2).val,
            hinv_mem S⟩).choose_spec
        exact Finset.Subset.antisymm
          (subset_of_qCube_subset Γ hnorm hr (SimpleGraph.mem_cliqueComplex_iff.mp S'.property).2
            (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2 hqeq.subset)
          (subset_of_qCube_subset Γ hnorm hr (SimpleGraph.mem_cliqueComplex_iff.mp S.property).2
            (SimpleGraph.mem_cliqueComplex_iff.mp S'.property).2 hqeq.symm.subset))
      map_rel_iff' := fun {τ₁ τ₂} ↦ ⟨fun h ↦ by
          change τ₁.val ⊆ τ₂.val
          rw [← (hlhs τ₁).choose_spec, ← (hlhs τ₂).choose_spec]; exact qCube_mono Γ q₀ _ _ h,
        fun h ↦ subset_of_qCube_subset Γ hnorm hr _ _ (by
          change (qCube Γ q₀ (hlhs τ₁).choose.val
              (SimpleGraph.mem_cliqueComplex_iff.mp (hlhs τ₁).choose.property).2).val ⊆
            (qCube Γ q₀ (hlhs τ₂).choose.val
              (SimpleGraph.mem_cliqueComplex_iff.mp (hlhs τ₂).choose.property).2).val
          rw [(hlhs τ₁).choose_spec, (hlhs τ₂).choose_spec]; exact h)⟩ }

end QuotientOps

private abbrev PClique {V : Type} (Γ : SimpleGraph V) :=
  { S : Finset V // S ∈ Γ.cliqueComplex }

private abbrev PQuot {V : Type} (Γ : SimpleGraph V) (Λ : Subgroup Γ.RightAngledCoxeterGroup) :=
  { τ : Finset (Γ.DavisQuotientVertex Λ) // τ ∈ Γ.davisQuotientCubes Λ }

section LiftingChain

variable {V : Type} (Γ : SimpleGraph V) [Finite V]
variable {Λ : Subgroup Γ.RightAngledCoxeterGroup} [Λ.FiniteIndex]

private def qNode (q : Γ.DavisQuotientVertex Λ) : CardOrd (fun τ : PQuot Γ Λ ↦ τ.val.card) :=
  ⟨⟨{q}, Γ.singleton_mem_davisQuotientCubes Λ q⟩⟩

private def qCubeW (q : Γ.DavisQuotientVertex Λ) (S : CardOrd (fun S : PClique Γ ↦ S.val.card)) :
    CardOrd (fun τ : PQuot Γ Λ ↦ τ.val.card) :=
  ⟨qCube Γ q S.val.val (SimpleGraph.mem_cliqueComplex_iff.mp S.val.property).2⟩

omit [Finite V] in
private lemma qNode_lt_qCubeW (htf : IsMulTorsionFree Λ)
    (q : Γ.DavisQuotientVertex Λ) (S : CardOrd (fun S : PClique Γ ↦ S.val.card)) :
    let : Finite (PQuot Γ Λ) := (Γ.finite_davisQuotientCubes Λ).to_subtype
    qNode Γ q < qCubeW Γ q S := by
  let : Finite (PQuot Γ Λ) := (Γ.finite_davisQuotientCubes Λ).to_subtype
  apply cardOrd_lt
  change ({q} : Finset _).card <
    (qCube Γ q S.val.val (SimpleGraph.mem_cliqueComplex_iff.mp S.val.property).2).val.card
  rw [Finset.card_singleton, card_qCube Γ htf]
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
    (Finset.card_pos.mpr (SimpleGraph.mem_cliqueComplex_iff.mp S.val.property).1)
  omega

private lemma qCubeW_strictMono (htf : IsMulTorsionFree Λ)
    (q : Γ.DavisQuotientVertex Λ) {k : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell
      (cardOrdComplex (fun S : PClique Γ ↦ S.val.card)
        (AbstractSimplicialComplex.orderComplex (PClique Γ))) k) :
    let : Finite (PQuot Γ Λ) := (Γ.finite_davisQuotientCubes Λ).to_subtype
    StrictMono (fun i : Fin (k + 1) ↦ qCubeW Γ q (c.vertexEmbedding i)) := by
  refine fun i j hij ↦ ?_
  have hsub := cardOrd_cell_subset c hij.le
  have hne : (c.vertexEmbedding i).val ≠ (c.vertexEmbedding j).val :=
    fun h ↦ (c.strictMono_vertexEmbedding hij).ne (cardOrd_val_inj h)
  have hcard_lt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne (Subtype.ext h)⟩)
  apply cardOrd_lt; change (qCube Γ q _ _).val.card < (qCube Γ q _ _).val.card
  rw [card_qCube Γ htf, card_qCube Γ htf]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hcard_lt

private def cubeChainCell (htf : IsMulTorsionFree Λ)
    (q : Γ.DavisQuotientVertex Λ) {k : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell
      (cardOrdComplex (fun S : PClique Γ ↦ S.val.card)
        (AbstractSimplicialComplex.orderComplex (PClique Γ))) k) :
    AbstractSimplicialComplex.RealizationCell
      (cardOrdComplex (fun τ : PQuot Γ Λ ↦ τ.val.card)
        (AbstractSimplicialComplex.orderComplex (PQuot Γ Λ))) k :=
  have : Finite (PQuot Γ Λ) := (Γ.finite_davisQuotientCubes Λ).to_subtype
  ⟨⟨Finset.univ.image (fun i : Fin (k + 1) ↦ qCubeW Γ q (c.vertexEmbedding i)), by
    classical
    refine ⟨Finset.univ.image (fun i ↦ (qCubeW Γ q (c.vertexEmbedding i)).val), ?_,
      fun x ↦ by simp⟩
    rw [AbstractSimplicialComplex.mem_orderComplex_iff']
    refine ⟨Finset.image_nonempty.mpr Finset.univ_nonempty, fun a ha b hb ↦ ?_⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    rcases le_total i j with hij | hij
    · exact Or.inl (qCube_mono Γ q _ _ (cardOrd_cell_subset c hij))
    · exact Or.inr (qCube_mono Γ q _ _ (cardOrd_cell_subset c hij))⟩, by
    rw [Finset.card_image_of_injective _ (qCubeW_strictMono Γ htf q c).injective,
      Finset.card_fin]⟩

private def liftCell (htf : IsMulTorsionFree Λ)
    (q : Γ.DavisQuotientVertex Λ) {k : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell
      (cardOrdComplex (fun S : PClique Γ ↦ S.val.card)
        (AbstractSimplicialComplex.orderComplex (PClique Γ))) k) :
    AbstractSimplicialComplex.RealizationCell
      (cardOrdComplex (fun τ : PQuot Γ Λ ↦ τ.val.card)
        (AbstractSimplicialComplex.orderComplex (PQuot Γ Λ))) (k + 1) :=
  have : Finite (PQuot Γ Λ) := (Γ.finite_davisQuotientCubes Λ).to_subtype
  ⟨⟨insert (qNode Γ q) (cubeChainCell Γ htf q c).val.val, by
    classical
    obtain ⟨τ, hτ, hiff⟩ := (cubeChainCell Γ htf q c).val.property
    have hcube := (AbstractSimplicialComplex.mem_orderComplex_iff'.mp hτ).2
    refine ⟨insert (qNode Γ q).val τ, ?_, fun x ↦ by simp [hiff, eq_comm]⟩
    rw [AbstractSimplicialComplex.mem_orderComplex_iff']
    refine ⟨Finset.insert_nonempty _ _, fun a ha b hb ↦ ?_⟩
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Or.inl le_rfl
    · obtain ⟨w, hw, rfl⟩ := (hiff _).mp hb; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact Or.inl (singleton_subset_qCube Γ q _ _)
    · obtain ⟨w, hw, rfl⟩ := (hiff _).mp ha; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact Or.inr (singleton_subset_qCube Γ q _ _)
    · exact hcube a ha b hb⟩, by
    have hnot : qNode Γ q ∉ (cubeChainCell Γ htf q c).val.val := by
      intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact (qNode_lt_qCubeW Γ htf q (c.vertexEmbedding i)).ne hi.symm
    rw [Finset.card_insert_of_notMem hnot, (cubeChainCell Γ htf q c).property]⟩

private lemma liftCell_emb (htf : IsMulTorsionFree Λ)
    (q : Γ.DavisQuotientVertex Λ) {k : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell
      (cardOrdComplex (fun S : PClique Γ ↦ S.val.card)
        (AbstractSimplicialComplex.orderComplex (PClique Γ))) k) :
    let : Finite (PQuot Γ Λ) := (Γ.finite_davisQuotientCubes Λ).to_subtype
    ⇑(liftCell Γ htf q c).vertexEmbedding =
      Fin.cons (qNode Γ q) (fun i ↦ qCubeW Γ q (c.vertexEmbedding i)) := by
  let : Finite (PQuot Γ Λ) := (Γ.finite_davisQuotientCubes Λ).to_subtype
  refine eq_of_strictMono_of_image_eq (liftCell Γ htf q c).strictMono_vertexEmbedding ?_ ?_
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    induction i using Fin.cases with
    | zero => simpa using qNode_lt_qCubeW Γ htf q (c.vertexEmbedding 0)
    | succ j => simpa using qCubeW_strictMono Γ htf q c j.castSucc_lt_succ
  · rw [(liftCell Γ htf q c).image_vertexEmbedding]
    ext x; simp only [liftCell, cubeChainCell, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨by rintro (rfl | ⟨i, rfl⟩); exacts [⟨0, rfl⟩, ⟨i.succ, rfl⟩],
      fun ⟨i, hi⟩ ↦ by cases i using Fin.cases with
        | zero => exact .inl hi.symm | succ j => exact .inr ⟨j, hi⟩⟩

private lemma not_isZero_orderedCohomology_davisQuotient_int
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ) (hker : Λ ≤ Γ.racgParityHom.ker)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    [Finite (PQuot Γ Λ)] {m : ℕ}
    (hCl : ¬ Limits.IsZero ((TopCat.of Γ.cliqueComplex.Realization).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (m + 1))) :
    let K_Q := cardOrdComplex (fun τ : PQuot Γ Λ ↦ τ.val.card)
      (AbstractSimplicialComplex.orderComplex (PQuot Γ Λ))
    ¬ Limits.IsZero
      (((orderedSimplicialChainComplex K_Q ℤ).linearYonedaObj ℤ (ModuleCat.of ℤ ℤ)).homology
        (m + 2)) := by
  have : Finite (Γ.DavisQuotientVertex Λ) := Finite.of_injective
    (fun q ↦ (⟨{q}, Γ.singleton_mem_davisQuotientCubes Λ q⟩ : PQuot Γ Λ))
    fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h)
  let : Fintype (Γ.DavisQuotientVertex Λ) := Fintype.ofFinite _
  let K_Cl0 := AbstractSimplicialComplex.orderComplex (PClique Γ)
  let K_Cl := cardOrdComplex (fun S : PClique Γ ↦ S.val.card) K_Cl0
  let K_Q := cardOrdComplex (fun τ : PQuot Γ Λ ↦ τ.val.card)
    (AbstractSimplicialComplex.orderComplex (PQuot Γ Λ))
  have : Finite (CardOrd (fun S : PClique Γ ↦ S.val.card)) :=
    Finite.of_injective CardOrd.val cardOrd_val_inj
  have : Finite (CardOrd (fun τ : PQuot Γ Λ ↦ τ.val.card)) :=
    Finite.of_injective CardOrd.val cardOrd_val_inj
  let C_Cl := orderedSimplicialChainComplex K_Cl ℤ
  let KC_Cl := C_Cl.linearYonedaObj ℤ (ModuleCat.of ℤ ℤ)
  let C_Q := orderedSimplicialChainComplex K_Q ℤ
  let KC_Q := C_Q.linearYonedaObj ℤ (ModuleCat.of ℤ ℤ)
  have hKC_Cl_nz : ¬ Limits.IsZero (KC_Cl.homology (m + 1)) := by
    obtain ⟨e₁⟩ := cardOrdComplex_realizationHomeo (fun S : PClique Γ ↦ S.val.card) K_Cl0
    let isoHomeo := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) (m + 1)).mapIso (TopCat.isoOfHomeo (X := TopCat.of K_Cl.Realization)
        (Y := TopCat.of Γ.cliqueComplex.Realization)
        (e₁.trans (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
          Γ.cliqueComplex))).op
    rw [orderedSimplicialCohomology_isZero_iff_singularCohomology]
    exact fun h0 ↦ hCl (h0.of_iso isoHomeo)
  have hlift_zero : ∀ (q : Γ.DavisQuotientVertex Λ) {k : ℕ}
      (c : AbstractSimplicialComplex.RealizationCell K_Cl k),
      (liftCell Γ htf q c).face 0 = cubeChainCell Γ htf q c := fun q k c ↦ by
    apply AbstractSimplicialComplex.RealizationCell.ext
    rw [AbstractSimplicialComplex.RealizationCell.face_val,
      congrFun (liftCell_emb Γ htf q c) 0, Fin.cons_zero]
    exact Finset.erase_insert fun hmem ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact (qNode_lt_qCubeW Γ htf q (c.vertexEmbedding i)).ne hi.symm
  have hlift_succ : ∀ (q : Γ.DavisQuotientVertex Λ) {k : ℕ}
      (c : AbstractSimplicialComplex.RealizationCell K_Cl (k + 1)) (j : Fin (k + 2)),
      (liftCell Γ htf q c).face j.succ = liftCell Γ htf q (c.face j) :=
    fun q k c j ↦ by
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [AbstractSimplicialComplex.RealizationCell.face_val,
        congrFun (liftCell_emb Γ htf q c) j.succ, Fin.cons_succ]
      change (insert (qNode Γ q) (cubeChainCell Γ htf q c).val.val).erase
          (qCubeW Γ q (c.vertexEmbedding j)) =
        insert (qNode Γ q) (Finset.univ.image fun i ↦ qCubeW Γ q ((c.face j).vertexEmbedding i))
      rw [Finset.erase_insert_of_ne (qNode_lt_qCubeW Γ htf q (c.vertexEmbedding j)).ne]
      congr 1; ext x
      simp only [cubeChainCell, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
        congrFun (c.vertexEmbedding_face j)]
      exact ⟨by rintro ⟨hxne, i, rfl⟩
                obtain ⟨r, hr'⟩ := Fin.exists_succAbove_eq (fun h ↦ hxne (by subst h; rfl) : i ≠ j)
                exact ⟨r, by simp [hr']⟩,
        by rintro ⟨r, rfl⟩
           exact ⟨fun h ↦ j.succAbove_ne r ((qCubeW_strictMono Γ htf q c).injective h),
             j.succAbove r, rfl⟩⟩
  let liftChain (q : Γ.DavisQuotientVertex Λ) (k : ℕ) :
      OrderedSimplicialChain K_Cl ℤ k →ₗ[ℤ] OrderedSimplicialChain K_Q ℤ (k + 1) :=
    Finsupp.linearCombination ℤ (fun c ↦ Finsupp.single (liftCell Γ htf q c) (1 : ℤ))
  let piChain (k : ℕ) :
      OrderedSimplicialChain K_Cl ℤ k →ₗ[ℤ] OrderedSimplicialChain K_Q ℤ (k + 1) :=
    ∑ q : Γ.DavisQuotientVertex Λ, (quotientParity Γ q : ℤ) • liftChain q k
  have hpi_boundary : ∀ x : OrderedSimplicialChain K_Cl ℤ (m + 1),
      OrderedSimplicialChain.boundary ℤ (m + 1) (piChain (m + 1) x) =
        - piChain m (OrderedSimplicialChain.boundary ℤ m x) := by
    intro x
    have hq_lin : ∀ (q : Γ.DavisQuotientVertex Λ) (y : OrderedSimplicialChain K_Cl ℤ (m + 1)),
        OrderedSimplicialChain.boundary ℤ (m + 1) (liftChain q (m + 1) y) =
          Finsupp.linearCombination ℤ
              (fun c ↦ Finsupp.single (cubeChainCell Γ htf q c) (1 : ℤ)) y -
            liftChain q m (OrderedSimplicialChain.boundary ℤ m y) := fun q y ↦ by
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add a b iha ihb => simp only [map_add, iha, ihb]; abel
      | single c r =>
        rw [show Finsupp.single c r = r • Finsupp.single c (1 : ℤ) by simp]
        simp only [map_smul, ← smul_sub]; congr 1
        dsimp [liftChain]; rw [Finsupp.linearCombination_single, one_smul]
        rw [OrderedSimplicialChain.boundary_single, Fin.sum_univ_succ, hlift_zero]
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ', neg_mul, one_mul,
          neg_smul, Finset.sum_neg_distrib, hlift_succ, OrderedSimplicialChain.boundary_single,
          map_sum, map_smul, Finsupp.linearCombination_single]; abel
    have hterm : ∀ c : AbstractSimplicialComplex.RealizationCell K_Cl (m + 1),
        (∑ q : Γ.DavisQuotientVertex Λ, (quotientParity Γ q : ℤ) •
          Finsupp.single (cubeChainCell Γ htf q c) (1 : ℤ)) = 0 := by
      intro c; obtain ⟨s₀, hs₀⟩ := (c.vertexEmbedding 0).val.property.1
      let S_sum := ∑ q : Γ.DavisQuotientVertex Λ, (quotientParity Γ q : ℤ) •
        Finsupp.single (cubeChainCell Γ htf q c) (1 : ℤ)
      have hinv : ∀ q : Γ.DavisQuotientVertex Λ,
          cubeChainCell Γ htf (quotientRightMul Γ s₀ q) c =
            cubeChainCell Γ htf q c := fun q ↦ by
        apply AbstractSimplicialComplex.RealizationCell.ext
        change Finset.univ.image _ = Finset.univ.image _
        refine Finset.image_congr fun i _ ↦ congrArg CardOrd.mk (Subtype.ext (congrArg Subtype.val
          (qCube_quotientRightMul Γ (cardOrd_cell_subset c (Fin.zero_le i) hs₀)
            (SimpleGraph.mem_cliqueComplex_iff.mp (c.vertexEmbedding i).val.property).2 q)))
      have hneg : S_sum = -S_sum := calc
        S_sum = ∑ q, (quotientParity Γ (quotientRightMul Γ s₀ q) : ℤ) •
            Finsupp.single (cubeChainCell Γ htf (quotientRightMul Γ s₀ q) c) (1 : ℤ) :=
          (Equiv.sum_comp (quotientRightMul_involutive Γ (Λ := Λ) s₀).toPerm _).symm
        _ = ∑ q, (-((quotientParity Γ q : ℤ) •
            Finsupp.single (cubeChainCell Γ htf q c) (1 : ℤ))) :=
          Finset.sum_congr rfl fun q _ ↦ by
            rw [quotientParity_quotientRightMul Γ hker, hinv q]; simp [Units.val_neg, neg_smul]
        _ = -S_sum := by rw [Finset.sum_neg_distrib]
      have h2 : (2 : ℤ) • S_sum = 0 := by
        rw [two_smul]; conv_rhs => rw [← add_neg_cancel S_sum]; rw [← hneg]
      ext d
      have hd := congrArg (fun f : OrderedSimplicialChain K_Q ℤ (m + 1) ↦ f d) h2
      rw [smul_apply, smul_eq_mul, zero_apply] at hd
      exact (mul_eq_zero.mp hd).resolve_left (by decide)
    have hcube_zero : (∑ q : Γ.DavisQuotientVertex Λ, (quotientParity Γ q : ℤ) •
        Finsupp.linearCombination ℤ
          (fun c ↦ Finsupp.single (cubeChainCell Γ htf q c) (1 : ℤ)) x) = 0 := calc
      (∑ q, (quotientParity Γ q : ℤ) • Finsupp.linearCombination ℤ
            (fun c ↦ Finsupp.single (cubeChainCell Γ htf q c) (1 : ℤ)) x)
        = ∑ q, ∑ c ∈ x.support, (x c * (quotientParity Γ q : ℤ)) •
            Finsupp.single (cubeChainCell Γ htf q c) (1 : ℤ) :=
          Finset.sum_congr rfl fun q _ ↦ by
            rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
            exact Finset.sum_congr rfl fun c _ ↦ by rw [smul_smul, mul_comm]
      _ = ∑ c ∈ x.support, x c • ∑ q, (quotientParity Γ q : ℤ) •
            Finsupp.single (cubeChainCell Γ htf q c) (1 : ℤ) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul]
      _ = 0 := Finset.sum_eq_zero fun c _ ↦ by rw [hterm c, smul_zero]
    dsimp [piChain]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hq_lin, smul_sub,
      Finset.sum_sub_distrib, hcube_zero, zero_sub]
  let q₀ := Γ.davisQuotientProj Λ 1
  let v₀ : CardOrd (fun τ : PQuot Γ Λ ↦ τ.val.card) := qNode Γ q₀
  let isoLink := qLinkIso Γ hnorm htf hr
  have hlink_verts : ∀ {k : ℕ} (d : AbstractSimplicialComplex.RealizationCell K_Q (k + 1)),
      d.vertexEmbedding 0 = v₀ →
      ∀ j : Fin (k + 1), {q₀} ⊂ (d.vertexEmbedding j.succ).val.val := fun {k} d hd0 j ↦ by
    have hlt := d.strictMono_vertexEmbedding (Fin.succ_pos j)
    have hsub := cardOrd_cell_subset d (Fin.zero_le j.succ)
    rw [hd0] at hsub hlt
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hlt.ne (cardOrd_val_inj (Subtype.ext h))⟩
  let toClLink {k : ℕ} (d : AbstractSimplicialComplex.RealizationCell K_Q (k + 1))
      (hd0 : d.vertexEmbedding 0 = v₀) (j : Fin (k + 1)) :
      CardOrd (fun S : PClique Γ ↦ S.val.card) :=
    ⟨isoLink ⟨(d.vertexEmbedding j.succ).val.val, (d.vertexEmbedding j.succ).val.property,
      hlink_verts d hd0 j⟩⟩
  have htoClLink_sm : ∀ {k : ℕ} (d : AbstractSimplicialComplex.RealizationCell K_Q (k + 1))
      (hd0 : d.vertexEmbedding 0 = v₀), StrictMono (toClLink d hd0) := fun {k} d hd0 i j hij ↦ by
    have hlt := d.strictMono_vertexEmbedding (Fin.succ_lt_succ_iff.mpr hij)
    have hss := Finset.ssubset_iff_subset_ne.mpr
      ⟨cardOrd_cell_subset d (Fin.le_def.mpr (Nat.succ_le_succ hij.le)),
        fun h ↦ hlt.ne (cardOrd_val_inj (Subtype.ext h))⟩
    dsimp [toClLink]; exact cardOrd_lt (Finset.card_lt_card (isoLink.strictMono hss))
  let linkCell {k : ℕ} (d : AbstractSimplicialComplex.RealizationCell K_Q (k + 1))
      (hd0 : d.vertexEmbedding 0 = v₀) : AbstractSimplicialComplex.RealizationCell K_Cl k :=
    ⟨⟨Finset.univ.image (toClLink d hd0), by
      classical
      refine ⟨Finset.univ.image (fun j ↦ (toClLink d hd0 j).val), ?_, fun x ↦ by simp⟩
      rw [AbstractSimplicialComplex.mem_orderComplex_iff']
      refine ⟨Finset.image_nonempty.mpr Finset.univ_nonempty, fun a ha b hb ↦ ?_⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
      obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
      rcases le_total i j with hij | hij
      · exact Or.inl (isoLink.monotone
          (cardOrd_cell_subset d (Fin.le_def.mpr (Nat.succ_le_succ hij))))
      · exact Or.inr (isoLink.monotone
          (cardOrd_cell_subset d (Fin.le_def.mpr (Nat.succ_le_succ hij))))⟩,
      by rw [Finset.card_image_of_injective _ (htoClLink_sm d hd0).injective, Finset.card_fin]⟩
  dsimp only
  intro hQ_zero
  have hQ_sub : Subsingleton (KC_Q.homology (m + 2)) := ModuleCat.subsingleton_of_isZero hQ_zero
  have hCl_all_zero : ∀ α : KC_Cl.homology (m + 1), α = 0 := by
    intro α
    obtain ⟨ψ_cyc, rfl⟩ := KC_Cl.moduleCat_homologyπ_surjective (m + 1) α
    let ψ_el : KC_Cl.X (m + 1) := KC_Cl.iCycles (m + 1) ψ_cyc
    let ψ_hom : C_Cl.X (m + 1) ⟶ ModuleCat.of ℤ ℤ := ψ_el
    let ψ : OrderedSimplicialChain K_Cl ℤ (m + 1) →ₗ[ℤ] ℤ :=
      (eqToHom (orderedSimplicialChainComplex_X (K := K_Cl) ℤ (m + 1)).symm ≫ ψ_hom).hom
    have hψ_el_d : KC_Cl.d (m + 1) (m + 2) ψ_el = 0 := by
      have hi := ConcreteCategory.congr_hom (KC_Cl.iCycles_d (m + 1) (m + 2)) ψ_cyc
      simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using hi
    have hψ_cocyc : ψ ∘ₗ OrderedSimplicialChain.boundary ℤ (m + 1) = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      have hd_eq : C_Cl.d (m + 2) (m + 1) ≫ ψ_hom = 0 :=
        (TauCeti.ChainComplex.linearYonedaObj_d_apply (m + 1) (m + 2) ψ_el).symm.trans hψ_el_d
      have hpre := congrArg
        (eqToHom (orderedSimplicialChainComplex_X (K := K_Cl) ℤ (m + 2)).symm ≫ ·) hd_eq
      rw [orderedSimplicialChainComplex_d (K := K_Cl) ℤ (m + 1)] at hpre
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        comp_zero] at hpre
      simpa [ψ] using ConcreteCategory.congr_hom hpre x
    let Ψ : OrderedSimplicialChain K_Q ℤ (m + 2) →ₗ[ℤ] ℤ :=
      Finsupp.linearCombination ℤ fun d ↦
        if hd0 : d.vertexEmbedding 0 = v₀ then ψ (Finsupp.single (linkCell d hd0) 1) else 0
    have hΨ_cocyc : Ψ ∘ₗ OrderedSimplicialChain.boundary ℤ (m + 2) = 0 := by
      refine Finsupp.lhom_ext' fun W ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        LinearMap.zero_apply, OrderedSimplicialChain.boundary_single, map_sum, map_smul,
        smul_eq_mul]
      have hW1_ne : (W.vertexEmbedding 1).val.val.card ≥ 2 := by
        have hlt := W.strictMono_vertexEmbedding (Fin.mk_lt_mk.mpr (by decide : (0 : ℕ) < 1) :
          (0 : Fin (m + 4)) < 1)
        have hne : (W.vertexEmbedding 0).val ≠ (W.vertexEmbedding 1).val :=
          fun h ↦ hlt.ne (cardOrd_val_inj h)
        have hss := Finset.ssubset_iff_subset_ne.mpr
          ⟨cardOrd_cell_subset W (Fin.zero_le 1), fun h ↦ hne (Subtype.ext h)⟩
        have h0pos : 1 ≤ (W.vertexEmbedding 0).val.val.card :=
          Finset.card_pos.mpr (Γ.nonempty_of_mem_davisQuotientCubes
              (W.vertexEmbedding 0).val.property)
        have := Finset.card_lt_card hss; omega
      have hWf0_ne : (W.face 0).vertexEmbedding 0 ≠ v₀ := fun h ↦ by
        rw [congrFun (W.vertexEmbedding_face 0) 0] at h
        have hc := congrArg (fun x : CardOrd (fun τ : PQuot Γ Λ ↦ τ.val.card) ↦ x.val.val.card) h
        change (W.vertexEmbedding 1).val.val.card = ({q₀} : Finset _).card at hc
        rw [Finset.card_singleton] at hc; omega
      by_cases hW0 : W.vertexEmbedding 0 = v₀
      · rw [Fin.sum_univ_succ]
        have hterm0 : Ψ (Finsupp.single (W.face 0) 1) = 0 := by
          dsimp [Ψ]; rw [Finsupp.linearCombination_single, one_smul, dite_eq_right]
          intro h; exact absurd h hWf0_ne
        rw [hterm0, mul_zero, zero_add]
        have hlink_emb : ⇑(linkCell W hW0).vertexEmbedding = toClLink W hW0 :=
          eq_of_strictMono_of_image_eq (linkCell W hW0).strictMono_vertexEmbedding
            (htoClLink_sm W hW0) (linkCell W hW0).image_vertexEmbedding
        have hface_link : ∀ j : Fin (m + 3), ∃ hj0 : (W.face j.succ).vertexEmbedding 0 = v₀,
            linkCell (W.face j.succ) hj0 = (linkCell W hW0).face j := fun j ↦ by
          have hj0 : (W.face j.succ).vertexEmbedding 0 = v₀ := by
            rw [congrFun (W.vertexEmbedding_face j.succ) 0]; simpa using hW0
          refine ⟨hj0, AbstractSimplicialComplex.RealizationCell.ext ?_⟩
          rw [AbstractSimplicialComplex.RealizationCell.face_val, congrFun hlink_emb j]
          have h_toCl : ∀ i : Fin (m + 2),
              toClLink (W.face j.succ) hj0 i = toClLink W hW0 (j.succAbove i) := fun i ↦ by
            apply cardOrd_val_inj; dsimp [toClLink]; congr 1; apply Subtype.ext
            have hve := congrFun (W.vertexEmbedding_face j.succ) i.succ
            simp only [Function.comp_apply, Fin.succ_succAbove_succ] at hve
            exact congrArg (fun x : CardOrd _ ↦ x.val.val) hve
          change Finset.univ.image (toClLink (W.face j.succ) hj0) =
            (Finset.univ.image (toClLink W hW0)).erase (toClLink W hW0 j)
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, h_toCl]
          exact ⟨by rintro ⟨i, rfl⟩
                    exact ⟨fun h ↦ j.succAbove_ne i ((htoClLink_sm W hW0).injective h),
                      j.succAbove i, rfl⟩,
            by rintro ⟨hxne, k, rfl⟩
               obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ hxne (by subst h; rfl) : k ≠ j)
               exact ⟨i, rfl⟩⟩
        calc (∑ x : Fin (m + 3), (-1 : ℤ) ^ (x.succ : ℕ) * Ψ (Finsupp.single (W.face x.succ) 1))
            = ∑ x : Fin (m + 3), (-1 : ℤ) ^ (x.succ : ℕ) *
                ψ (Finsupp.single ((linkCell W hW0).face x) 1) :=
              Finset.sum_congr rfl fun x _ ↦ by
                obtain ⟨hx0, hx_eq⟩ := hface_link x
                dsimp [Ψ]; rw [Finsupp.linearCombination_single, one_smul, dite_eq_left hx0, hx_eq]
          _ = - ψ (OrderedSimplicialChain.boundary ℤ (m + 1)
                (Finsupp.single (linkCell W hW0) 1)) := by
              rw [OrderedSimplicialChain.boundary_single, map_sum]
              simp only [Fin.val_succ, pow_succ', neg_mul, one_mul, map_smul, smul_eq_mul,
                Finset.sum_neg_distrib]
          _ = 0 := by simpa using LinearMap.congr_fun hψ_cocyc (Finsupp.single (linkCell W hW0) 1)
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi0 : (W.face i).vertexEmbedding 0 ≠ v₀ := by
          induction i using Fin.cases with
          | zero => exact hWf0_ne
          | succ j => rw [congrFun (W.vertexEmbedding_face j.succ) 0]; simpa using hW0
        dsimp [Ψ]; rw [Finsupp.linearCombination_single, one_smul, dite_eq_right, mul_zero]
        intro h; exact absurd h hi0
    have hΨ_pi : ∀ x : OrderedSimplicialChain K_Cl ℤ (m + 1),
        Ψ (piChain (m + 1) x) = ψ x := fun x ↦ by
      dsimp [piChain]; rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single q₀]
      · have hpar0 : quotientParity Γ q₀ = 1 := by
          dsimp [q₀]; rw [quotientParity_proj Γ hker, map_one]
        rw [LinearMap.smul_apply, hpar0, Units.val_one, one_smul]
        have hcell : ∀ c : AbstractSimplicialComplex.RealizationCell K_Cl (m + 1),
            Ψ (Finsupp.single (liftCell Γ htf q₀ c) 1) = ψ (Finsupp.single c 1) := by
          intro c
          have hc0 : (liftCell Γ htf q₀ c).vertexEmbedding 0 = v₀ := by
            rw [congrFun (liftCell_emb Γ htf q₀ c) 0, Fin.cons_zero]
          have hwrap : ∀ j, toClLink (liftCell Γ htf q₀ c) hc0 j = c.vertexEmbedding j := by
            intro j; apply cardOrd_val_inj; change isoLink _ = (c.vertexEmbedding j).val
            have hve' := congrArg CardOrd.val (congrFun (liftCell_emb Γ htf q₀ c) j.succ)
            rw [Fin.cons_succ] at hve'
            have hiso : (⟨((liftCell Γ htf q₀ c).vertexEmbedding j.succ).val.val,
                ((liftCell Γ htf q₀ c).vertexEmbedding j.succ).val.property,
                hlink_verts (liftCell Γ htf q₀ c) hc0 j⟩ :
                {τ // τ ∈ Γ.davisQuotientCubes Λ ∧ {q₀} ⊂ τ}) =
                isoLink.symm (c.vertexEmbedding j).val :=
              Subtype.ext (congrArg (fun x : PQuot Γ Λ ↦ x.val) hve')
            rw [hiso, isoLink.apply_symm_apply]
          dsimp [Ψ]; rw [Finsupp.linearCombination_single, one_smul, dite_eq_left hc0]
          congr 2; apply AbstractSimplicialComplex.RealizationCell.ext
          change Finset.univ.image (toClLink (liftCell Γ htf q₀ c) hc0) = c.val.val
          rw [Finset.image_congr (fun j _ ↦ hwrap j), c.image_vertexEmbedding]
        induction x using Finsupp.induction_linear with
        | zero => rw [map_zero, map_zero, map_zero]
        | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
        | single c r =>
          rw [show Finsupp.single c r = r • Finsupp.single c (1 : ℤ) by simp,
            map_smul, map_smul, map_smul]
          dsimp [liftChain]; rw [Finsupp.linearCombination_single, one_smul, hcell c]
      · intro q _ hq; rw [LinearMap.smul_apply, map_smul, smul_eq_mul]
        have h0 : ∀ y, Ψ (liftChain q (m + 1) y) = 0 := fun y ↦ by
          induction y using Finsupp.induction_linear with
          | zero => rw [map_zero, map_zero]
          | add a b iha ihb => rw [map_add, map_add, iha, ihb, add_zero]
          | single c r =>
            rw [show Finsupp.single c r = r • Finsupp.single c (1 : ℤ) by simp, map_smul, map_smul]
            have hne : (liftCell Γ htf q c).vertexEmbedding 0 ≠ v₀ := by
              rw [congrFun (liftCell_emb Γ htf q c) 0, Fin.cons_zero]
              exact fun heq ↦ hq (Finset.singleton_injective
                (congrArg (fun x : CardOrd (fun τ : PQuot Γ Λ ↦ τ.val.card) ↦ x.val.val) heq))
            dsimp [Ψ, liftChain]
            rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single,
              one_smul, dite_eq_right, mul_zero]; intro h; exact absurd h hne
        rw [h0 x, mul_zero]
      · intro h; exact absurd (Finset.mem_univ q₀) h
    let Ψ_hom : C_Q.X (m + 2) ⟶ ModuleCat.of ℤ ℤ :=
      eqToHom (orderedSimplicialChainComplex_X (K := K_Q) ℤ (m + 2)) ≫ ModuleCat.ofHom Ψ
    let Ψ_el : KC_Q.X (m + 2) := Ψ_hom
    have hΨ_d : KC_Q.d (m + 2) (m + 3) Ψ_el = 0 := by
      refine (TauCeti.ChainComplex.linearYonedaObj_d_apply (m + 2) (m + 3) Ψ_el).trans ?_
      change C_Q.d (m + 3) (m + 2) ≫ Ψ_hom = 0
      rw [show Ψ_hom = eqToHom (orderedSimplicialChainComplex_X (K := K_Q) ℤ (m + 2)) ≫
        ModuleCat.ofHom Ψ from rfl, ← Category.assoc,
        orderedSimplicialChainComplex_d (K := K_Q) ℤ (m + 2)]
      have hcomp : ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := K_Q) ℤ (m + 2)) ≫
          (eqToHom (orderedSimplicialChainComplex_X (K := K_Q) ℤ (m + 2)).symm ≫
          eqToHom (orderedSimplicialChainComplex_X (K := K_Q) ℤ (m + 2))) ≫
          ModuleCat.ofHom Ψ = 0 := by
        rw [eqToHom_trans, eqToHom_refl, Category.id_comp, ← ModuleCat.ofHom_comp, hΨ_cocyc,
          ModuleCat.ofHom_zero]
      simpa [Category.assoc] using
        congrArg (eqToHom (orderedSimplicialChainComplex_X (K := K_Q) ℤ (m + 3)) ≫ ·) hcomp
    let Ψmap : ModuleCat.of ℤ ℤ ⟶ KC_Q.X (m + 2) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (KC_Q.X (m + 2)) Ψ_el)
    have hΨmap_one : Ψmap (1 : ℤ) = Ψ_el := LinearMap.toSpanSingleton_apply_one ℤ _ Ψ_el
    have hΨmap_d : Ψmap ≫ KC_Q.d (m + 2) (m + 3) = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change (KC_Q.d (m + 2) (m + 3)) (Ψmap (1 : ℤ)) = 0
      rw [hΨmap_one, hΨ_d]
    let Ψcyc : KC_Q.cycles (m + 2) := KC_Q.liftCycles Ψmap (m + 3) (by simp) hΨmap_d (1 : ℤ)
    have hΨcyc_i : KC_Q.iCycles (m + 2) Ψcyc = Ψ_el := by
      have hli := ConcreteCategory.congr_hom (KC_Q.liftCycles_i Ψmap (m + 3) (by simp) hΨmap_d)
        (1 : ℤ)
      change KC_Q.iCycles (m + 2) Ψcyc = Ψmap (1 : ℤ) at hli
      exact hli.trans hΨmap_one
    have hprevQ : (ComplexShape.up ℕ).prev (m + 2) = m + 1 := by simp
    obtain ⟨Φ_el, hΦ_el⟩ :=
      (KC_Q.moduleCat_homologyπ_eq_zero_iff hprevQ Ψcyc).1 (Subsingleton.elim _ _)
    have hΦ_d : KC_Q.d (m + 1) (m + 2) Φ_el = Ψ_el := by
      have hi := congrArg (KC_Q.iCycles (m + 2)) hΦ_el
      rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply] at hi
      exact hi.trans hΨcyc_i
    let Φ_hom : C_Q.X (m + 1) ⟶ ModuleCat.of ℤ ℤ := Φ_el
    have hC_d : C_Q.d (m + 2) (m + 1) ≫ Φ_hom = Ψ_hom :=
      (TauCeti.ChainComplex.linearYonedaObj_d_apply (m + 1) (m + 2) Φ_el).symm.trans hΦ_d
    let Φ : OrderedSimplicialChain K_Q ℤ (m + 1) →ₗ[ℤ] ℤ :=
      (eqToHom (orderedSimplicialChainComplex_X (K := K_Q) ℤ (m + 1)).symm ≫ Φ_hom).hom
    have hΦ_bnd : ∀ y : OrderedSimplicialChain K_Q ℤ (m + 2),
        Φ (OrderedSimplicialChain.boundary ℤ (m + 1) y) = Ψ y := fun y ↦ by
      have hpre := congrArg
        (eqToHom (orderedSimplicialChainComplex_X (K := K_Q) ℤ (m + 2)).symm ≫ ·) hC_d
      rw [orderedSimplicialChainComplex_d (K := K_Q) ℤ (m + 1)] at hpre
      simp only [Ψ_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp] at hpre
      exact ConcreteCategory.congr_hom hpre y
    let η : OrderedSimplicialChain K_Cl ℤ m →ₗ[ℤ] ℤ := - (Φ ∘ₗ piChain m)
    let η_el : KC_Cl.X m :=
      eqToHom (orderedSimplicialChainComplex_X (K := K_Cl) ℤ m) ≫ ModuleCat.ofHom η
    have hη_d : KC_Cl.d m (m + 1) η_el = ψ_el := by
      refine (TauCeti.ChainComplex.linearYonedaObj_d_apply m (m + 1) η_el).trans ?_
      change C_Cl.d (m + 1) m ≫ η_el = ψ_hom
      ext zC
      let x : OrderedSimplicialChain K_Cl ℤ (m + 1) :=
        (eqToHom (orderedSimplicialChainComplex_X (K := K_Cl) ℤ (m + 1)) : C_Cl.X (m + 1) ⟶ _) zC
      have hcancel :
          (eqToHom (orderedSimplicialChainComplex_X (K := K_Cl) ℤ (m + 1)).symm :
            _ ⟶ C_Cl.X (m + 1)) x = zC := by
        simpa only [ConcreteCategory.comp_apply, eqToHom_refl, ConcreteCategory.id_apply] using
          ConcreteCategory.congr_hom (eqToHom_trans
            (orderedSimplicialChainComplex_X (K := K_Cl) ℤ (m + 1))
            (orderedSimplicialChainComplex_X (K := K_Cl) ℤ (m + 1)).symm) zC
      have hLHS : (C_Cl.d (m + 1) m ≫ η_el) zC =
          η (OrderedSimplicialChain.boundary ℤ m x) := by
        rw [orderedSimplicialChainComplex_d (K := K_Cl) ℤ m]
        simp only [η_el, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rfl
      have hRHS : ψ_hom zC = ψ x := by
        dsimp [ψ]; rw [← hcancel]
      rw [hLHS, hRHS]
      calc η (OrderedSimplicialChain.boundary ℤ m x)
          = - Φ (piChain m (OrderedSimplicialChain.boundary ℤ m x)) := rfl
        _ = Φ (- piChain m (OrderedSimplicialChain.boundary ℤ m x)) := (map_neg Φ _).symm
        _ = Φ (OrderedSimplicialChain.boundary ℤ (m + 1) (piChain (m + 1) x)) := by
            rw [hpi_boundary]
        _ = Ψ (piChain (m + 1) x) := hΦ_bnd (piChain (m + 1) x)
        _ = ψ x := hΨ_pi x
    have hprevCl : (ComplexShape.up ℕ).prev (m + 1) = m := by simp
    refine (KC_Cl.moduleCat_homologyπ_eq_zero_iff hprevCl ψ_cyc).2 ⟨η_el, ?_⟩
    apply KC_Cl.moduleCat_iCycles_injective
    simpa [HomologicalComplex.moduleCat_iCycles_toCycles_apply, ψ_el] using hη_d
  have : Subsingleton (KC_Cl.homology (m + 1)) :=
    ⟨fun a b ↦ (hCl_all_zero a).trans (hCl_all_zero b).symm⟩
  exact hKC_Cl_nz (ModuleCat.isZero_of_subsingleton _)

end LiftingChain

/-- **Cohomological lower bound for Davis quotients**: if `Γ : SimpleGraph V` is finite,
`Λ ≤ W(Γ)` is a normal, torsion-free, finite-index subgroup contained in `Γ.racgParityHom.ker`
and avoiding nontrivial elements of length `≤ 2 * Nat.card V`, and
`Hⁿ(|Γ.cliqueComplex|; ℤ)` is nonzero (`n ≥ 1`), then `Hⁿ⁺¹(|D_Γ / Λ|; ℤ)` is nonzero. -/
theorem not_isZero_singularCohomology_davisQuotient_int
    {V : Type} (Γ : SimpleGraph V) [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} [Λ.FiniteIndex]
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ) (hker : Λ ≤ Γ.racgParityHom.ker)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    {n : ℕ} (hn : 1 ≤ n)
    (hCl : ¬ Limits.IsZero ((TopCat.of Γ.cliqueComplex.Realization).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)) :
    ¬ Limits.IsZero ((TopCat.of (Γ.DavisQuotientSpace Λ)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have : Finite (PQuot Γ Λ) := (Γ.finite_davisQuotientCubes Λ).to_subtype
  have : Finite (CardOrd (fun τ : PQuot Γ Λ ↦ τ.val.card)) :=
    Finite.of_injective CardOrd.val cardOrd_val_inj
  let K_Q := cardOrdComplex (fun τ : PQuot Γ Λ ↦ τ.val.card)
    (AbstractSimplicialComplex.orderComplex (PQuot Γ Λ))
  have hnot := not_isZero_orderedCohomology_davisQuotient_int Γ hnorm htf hker hr hCl
  dsimp only at hnot
  rw [orderedSimplicialCohomology_isZero_iff_singularCohomology] at hnot
  obtain ⟨e⟩ := cardOrdComplex_realizationHomeo (fun τ : PQuot Γ Λ ↦ τ.val.card)
    (AbstractSimplicialComplex.orderComplex (PQuot Γ Λ))
  let isoHomeo := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ ℤ) (m + 2)).mapIso (TopCat.isoOfHomeo (X := TopCat.of K_Q.Realization)
      (Y := TopCat.of (Γ.DavisQuotientSpace Λ)) e).op
  exact fun h0 ↦ hnot (h0.of_iso isoHomeo.symm)

end DavisQuotientLowerBound

end SimpleGraph

/-! ### 4. Cycle Complex Cohomological Dimension Helpers -/

namespace AbstractCubeComplex

section CycleCohomDim

private lemma isZero_sphere_ulift_int (d q : ℕ) (hq : q + 1 ≠ d) :
    Limits.IsZero ((TopCat.sphere.{0} d).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (q + 1)) := by
  let eL : ULift.{0} ℤ ≃ₗ[ℤ] ℤ :=
    { toFun := ULift.down, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := ULift.up, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (TauCeti.isZero_singularCohomology_topCatSphere_of_ne ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) d q hq).of_iso
    ((TopCat.sphere.{0} d).singularCohomologyChainCoefficientIso ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) eL.toModuleIso (q + 1)).symm

/-- For `k ≥ 3`, the geometric realization `|(cycleCubeComplex k).barycentricSubdivision|` has
integral singular cohomological dimension at most `1`. -/
theorem cycleCubeComplex.barycentricSubdivision_hasCohomDimLE_one {k : ℕ} (hk : 3 ≤ k) :
    (TopCat.of (cycleCubeComplex k).barycentricSubdivision.Realization).HasCohomDimLE 1 := by
  obtain ⟨e⟩ := cycleCubeComplex_realization_homeo_sphere_one hk
  refine TopCat.HasCohomDimLE.of_homeomorph e ?_
  rw [TopCat.hasCohomDimLE_iff_isZero]
  intro i hi; obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = q + 1 := ⟨i - 1, by omega⟩
  exact isZero_sphere_ulift_int 1 q (by omega)

/-- For `k ≥ 3`, `H¹(|(cycleCubeComplex k).barycentricSubdivision|; ℤ)` is nonzero. -/
theorem cycleCubeComplex.not_isZero_singularCohomology_one_int {k : ℕ} (hk : 3 ≤ k) :
    ¬ Limits.IsZero
      ((TopCat.of (cycleCubeComplex k).barycentricSubdivision.Realization).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) := by
  obtain ⟨e⟩ := cycleCubeComplex_realization_homeo_sphere_one hk
  let iso := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ ℤ) 1).mapIso (TopCat.isoOfHomeo (X := TopCat.of _)
      (Y := TopCat.sphere.{0} 1) e).op
  intro h0
  have hsubSph : Subsingleton
      ((TopCat.sphere.{0} (0 + 1)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (0 + 1)) :=
    ModuleCat.subsingleton_of_isZero (h0.of_iso iso)
  let e := TauCeti.singularCohomologyTopCatSphereEquiv ℤ (ModuleCat.of ℤ ℤ) 0
  exact one_ne_zero (e.symm.injective (hsubSph.elim (e.symm (1 : ℤ)) (e.symm 0)))

private lemma cycleCubeComplex_vertexLink_eq_bot (k : ℕ) (v : ZMod k) :
    (cycleCubeComplex k).vertexLink v = ⊥ := by
  rw [_root_.AbstractSimplicialComplex.eq_bot_iff_surjective_singleton]
  rintro ⟨τ, hτ⟩
  have hno_edge : ∀ a b : { w : ZMod k // (cycleCubeComplex k).oneSkeleton.Adj v w },
      ¬ ((cycleCubeComplex k).vertexLink v).oneSkeleton.Adj a b := fun a b hadj ↦ by
    have hpair : ({a, b} : Finset _) ∈ (cycleCubeComplex k).vertexLink v :=
      (PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2
    rw [mem_vertexLink_iff] at hpair; obtain ⟨_, σ, hσ, hsub⟩ := hpair
    have hle2 : σ.card ≤ 2 := by
      rcases hσ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [simp; exact Finset.card_le_two]
    have hnv : v ∉ ({a, b} : Finset _).image Subtype.val := fun hv ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hv; exact w.property.ne hw.symm
    have hc : (insert v (({a, b} : Finset _).image Subtype.val)).card = 3 := by
      rw [Finset.card_insert_of_notMem hnv, Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_pair hadj.ne]
    have := hc ▸ (Finset.card_le_card hsub).trans hle2; omega
  obtain ⟨⟨a, ha⟩, _⟩ := mem_vertexLink_iff.mp hτ
  refine ⟨a, Subtype.ext (Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ ?_⟩).symm⟩
  by_contra hne_ab
  refine hno_edge a b (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨Ne.symm hne_ab, ?_⟩)
  exact (((cycleCubeComplex k).vertexLink v).isRelLowerSet_faces hτ).2
    (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
    (Finset.insert_nonempty _ _)

private noncomputable def sphereZeroEquivFinTwo : TopCat.sphere.{0} 0 ≃ Fin 2 := by
  let E := EuclideanSpace ℝ (Fin 1)
  let p : E := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hp_norm : ‖p‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [p]
  have hp_mem : p ∈ Metric.sphere (0 : E) 1 := by rw [mem_sphere_zero_iff_norm, hp_norm]
  have hp_ne : p ≠ -p := fun h ↦ by
    have h2 : (2 : ℝ) • p = 0 := by rw [two_smul]; nth_rw 2 [h]; simp
    have hn := congrArg norm h2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hp_norm, mul_one, norm_zero] at hn
    norm_num at hn
  have hsph_eq : Metric.sphere (0 : E) 1 = {p, -p} :=
    TauCeti.sphere_eq_pair_of_finrank_eq_one finrank_euclideanSpace_fin hp_mem
  exact
    { toFun := fun x ↦ by classical exact if x.down.val = p then 0 else 1
      invFun := fun i ↦ ⟨if i = 0 then ⟨p, hp_mem⟩ else ⟨-p, by simpa using hp_mem⟩⟩
      left_inv := fun ⟨⟨x, hx⟩⟩ ↦ by
        classical
        rcases (hsph_eq ▸ hx : x ∈ ({p, -p} : Set E)) with rfl | rfl
        · simp only [↓reduceIte]; rfl
        · simp only [hp_ne.symm, ↓reduceIte]; rfl
      right_inv := fun i ↦ by classical fin_cases i <;> simp [hp_ne.symm] }

/-- For `k ≥ 3` and `v : ZMod k`, the vertex link realization
`|(cycleCubeComplex k).vertexLink v|` has integral singular cohomological dimension at most `0`. -/
theorem cycleCubeComplex.hasCohomDimLE_vertexLink {k : ℕ} (hk : 3 ≤ k) (v : ZMod k) :
    (TopCat.of ((cycleCubeComplex k).vertexLink v).Realization).HasCohomDimLE 0 := by
  have : NeZero k := ⟨by omega⟩; let _ : DecidableEq (ZMod k) := ZMod.decidableEq k
  have h1ne : (1 : ZMod k) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega : k ≠ 1), ZMod.val_zero] at hv; omega
  have h2ne : (2 : ZMod k) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    have hv2 : (2 : ZMod k).val = 2 := by
      simpa using (ZMod.val_natCast_of_lt (by omega : 2 < k) : ((2 : ℕ) : ZMod k).val = 2)
    rw [hv2, ZMod.val_zero] at hv; omega
  let VLink := { w : ZMod k // (cycleCubeComplex k).oneSkeleton.Adj v w }
  let w_pos : VLink := ⟨v + 1,
    cycleCubeComplex_oneSkeleton_adj.mpr ⟨fun h ↦ h1ne (by linear_combination -h), .inl rfl⟩⟩
  let w_neg : VLink := ⟨v - 1,
    cycleCubeComplex_oneSkeleton_adj.mpr ⟨fun h ↦ h1ne (by linear_combination h), .inr (by ring)⟩⟩
  have hw_ne : w_pos ≠ w_neg := fun h ↦ h2ne (by
    have hval := congrArg Subtype.val h; change v + 1 = v - 1 at hval; linear_combination hval)
  have hw_all : ∀ w : VLink, w = w_pos ∨ w = w_neg := fun ⟨w, hw⟩ ↦ by
    rw [cycleCubeComplex_oneSkeleton_adj] at hw
    rcases hw.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (by linear_combination -h))
  let e_vlink_fin2 : VLink ≃ Fin 2 := by
    classical exact
      { toFun := fun w ↦ if w = w_pos then 0 else 1
        invFun := fun i ↦ if i = 0 then w_pos else w_neg
        left_inv := fun w ↦ by rcases hw_all w with rfl | rfl <;> simp [hw_ne.symm]
        right_inv := fun i ↦ by fin_cases i <;> simp [hw_ne.symm] }
  have : DiscreteTopology (TopCat.sphere.{0} 0) := by
    change DiscreteTopology (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))
    have : DiscreteTopology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
      TauCeti.discreteTopology_sphere_of_finrank_eq_one finrank_euclideanSpace_fin 0 1
    infer_instance
  rw [cycleCubeComplex_vertexLink_eq_bot k v]
  let : TopologicalSpace VLink := ⊥; have : DiscreteTopology VLink := ⟨rfl⟩
  let e : (⊥ : _root_.AbstractSimplicialComplex VLink).Realization ≃ₜ TopCat.sphere.{0} 0 :=
    _root_.AbstractSimplicialComplex.realizationBotHomeomorph.trans
      (Homeomorph.ofDiscrete (e_vlink_fin2.trans sphereZeroEquivFinTwo.symm))
  refine TopCat.HasCohomDimLE.of_homeomorph e ?_
  rw [TopCat.hasCohomDimLE_iff_isZero]
  intro i hi; obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = q + 1 := ⟨i - 1, by omega⟩
  exact isZero_sphere_ulift_int 0 q (by omega)

/-- For `v : ZMod k` and any nonempty vertex-link subset `τ`, the active link realization
`|((cycleCubeComplex k).vertexLink v).linkActive τ|` has integral singular cohomological dimension
at most `0`. -/
theorem cycleCubeComplex.hasCohomDimLE_linkActive_vertexLink {k : ℕ} (v : ZMod k)
    (τ : Finset { w : ZMod k // (cycleCubeComplex k).oneSkeleton.Adj v w })
    (hτne : τ.Nonempty) :
    (TopCat.of (((cycleCubeComplex k).vertexLink v).toPreAbstractSimplicialComplex.linkActive
      τ).Realization).HasCohomDimLE 0 := by
  classical
  have hbot := cycleCubeComplex_vertexLink_eq_bot k v
  have hempty_vert : IsEmpty { w // ({w} : Finset _) ∈
      ((cycleCubeComplex k).vertexLink v).toPreAbstractSimplicialComplex.link τ } := by
    refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩; rw [PreAbstractSimplicialComplex.mem_link] at hw
    have hmem : insert w τ ∈ (cycleCubeComplex k).vertexLink v := by simpa using hw.2.2
    rw [hbot, TauCeti.AbstractSimplicialComplex.mem_bot] at hmem; obtain ⟨u, hu⟩ := hmem
    have hcard : (insert w τ).card = 1 := by rw [hu, Finset.card_singleton]
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.disjoint_singleton_left.mp hw.2.1) h)]
      at hcard
    have := Finset.card_pos.mpr hτne; omega
  have hempty_real : IsEmpty
      (((cycleCubeComplex k).vertexLink v).toPreAbstractSimplicialComplex.linkActive
        τ).Realization := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨w, _⟩ := ((((cycleCubeComplex k).vertexLink v).toPreAbstractSimplicialComplex.linkActive
      τ).isRelLowerSet_faces (_root_.AbstractSimplicialComplex.support_mem _ y)).1
    exact hempty_vert.false w
  exact TopCat.hasCohomDimLE_of_isEmpty _

end CycleCohomDim

end AbstractCubeComplex

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

namespace SimpleGraph

private lemma cliqueComplex_cycleGraph_five_iff (S : Finset (Fin 5)) :
    S ∈ (cycleGraph 5).cliqueComplex ↔
      (∃ i : ZMod 5, S = {⟨i.val, ZMod.val_lt i⟩}) ∨
        (∃ i : ZMod 5, S = {⟨i.val, ZMod.val_lt i⟩, ⟨(i + 1).val, ZMod.val_lt (i + 1)⟩}) := by
  rw [SimpleGraph.mem_cliqueComplex_iff]
  change (S.Nonempty ∧ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a ≠ b → (cycleGraph 5).Adj a b) ↔ _
  revert S; decide

/-- Positive `[Nontrivial]` witness: on `cycleGraph 5` (`[Nontrivial (Fin 5)]`), there exists a
torsion-free finite-index normal subgroup `Λ ≤ (cycleGraph 5).racgParityHom.ker` avoiding
elements of length `≤ 2 * Nat.card (Fin 5)` such that
`H¹(|(cycleGraph 5).cliqueComplex|; ℤ) ≠ 0` and `H²(|D_{C₅} / Λ|; ℤ) ≠ 0`. -/
theorem witness_not_isZero_singularCohomology_davisQuotient_cycleGraph_five :
    ∃ (Λ : Subgroup (cycleGraph 5).RightAngledCoxeterGroup)
      (_ : Λ.Normal) (_ : Λ.FiniteIndex) (_ : IsMulTorsionFree Λ),
      Λ ≤ (cycleGraph 5).racgParityHom.ker ∧
      (∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card (Fin 5) < (cycleGraph 5).rightAngledCoxeterSystem.length g) ∧
      ¬ Limits.IsZero ((TopCat.of (cycleGraph 5).cliqueComplex.Realization).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) ∧
      ¬ Limits.IsZero ((TopCat.of ((cycleGraph 5).DavisQuotientSpace Λ)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) := by
  have : Nontrivial (Fin 5) := inferInstance
  let e5 : Fin 5 ≃ ZMod 5 :=
    { toFun := fun i ↦ (i.val : ZMod 5), invFun := fun i ↦ ⟨i.val, ZMod.val_lt i⟩,
      left_inv := fun i ↦ Fin.ext (by simp [ZMod.val_natCast_of_lt i.isLt]),
      right_inv := fun i ↦ by simp }
  let eqvOrder : { S : Finset (Fin 5) // S ∈ (cycleGraph 5).cliqueComplex } ≃o
      { σ : Finset (ZMod 5) // σ ∈ AbstractCubeComplex.cycleCubeComplex 5 } :=
    { toFun := fun S ↦ ⟨S.val.image e5, by
        rw [AbstractCubeComplex.mem_cycleCubeComplex_iff]
        rcases (cliqueComplex_cycleGraph_five_iff S.val).mp S.property with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact .inl ⟨i, by rw [hi, Finset.image_singleton]; simp [e5]⟩
        · exact .inr ⟨i, by rw [hi]; simp [e5]⟩⟩
      invFun := fun σ ↦ ⟨σ.val.image e5.symm, by
        rw [cliqueComplex_cycleGraph_five_iff]
        rcases (AbstractCubeComplex.mem_cycleCubeComplex_iff.mp σ.property) with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact .inl ⟨i, by rw [hi, Finset.image_singleton]; rfl⟩
        · exact .inr ⟨i, by rw [hi]; simp [e5]⟩⟩
      left_inv := fun S ↦ Subtype.ext (by simp [Finset.image_image])
      right_inv := fun σ ↦ Subtype.ext (by simp [Finset.image_image])
      map_rel_iff' := fun {S₁ S₂} ↦ by
        change S₁.val.image e5 ⊆ S₂.val.image e5 ↔ S₁.val ⊆ S₂.val
        exact ⟨fun h x hx ↦ by
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hx))
          exact (e5.injective hyx) ▸ hy, Finset.image_subset_image⟩ }
  let e_sd : ((cycleGraph 5).cliqueComplex).Realization ≃ₜ
      (AbstractCubeComplex.cycleCubeComplex 5).barycentricSubdivision.Realization :=
    (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
      (cycleGraph 5).cliqueComplex).symm.trans
      (realizationHomeomorphOfSimplicialEquiv (orderComplexSimplicialEquiv eqvOrder))
  have hCl : ¬ Limits.IsZero
      ((TopCat.of (cycleGraph 5).cliqueComplex.Realization).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) := by
    let iso := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) 1).mapIso (TopCat.isoOfHomeo (X := TopCat.of _)
        (Y := TopCat.of (AbstractCubeComplex.cycleCubeComplex 5).barycentricSubdivision.Realization)
        e_sd).op
    exact fun h0 ↦ (AbstractCubeComplex.cycleCubeComplex.not_isZero_singularCohomology_one_int
      (by decide : 3 ≤ 5)) (h0.of_iso iso)
  obtain ⟨Λ, hnorm, hfin, htf, hker, hr⟩ :=
    (cycleGraph 5).exists_torsionFree_quotient_subgroup_parity_length_gt (2 * Nat.card (Fin 5))
  exact ⟨Λ, hnorm, hfin, htf, hker, hr, hCl,
    (cycleGraph 5).not_isZero_singularCohomology_davisQuotient_int hnorm htf hker hr
      (by decide : 1 ≤ 1) hCl⟩

/-- Negative `[Nontrivial]` witnesses:
1. On the edgeless graph `⊥ : SimpleGraph (Fin 2)` (`[Nontrivial (Fin 2)]`),
   `H¹(|(⊥ : SimpleGraph (Fin 2)).cliqueComplex|; ℤ) = 0`.
2. On `cycleGraph 5` with the trivial (infinite-index) subgroup `Λ = ⊥`,
   `H²(|D_{C₅} / ⊥|; ℤ) = 0`, showing that `Λ.FiniteIndex` is essential. -/
theorem witness_isZero_singularCohomology_bot_and_infiniteIndex :
    Limits.IsZero
      ((TopCat.of ((⊥ : SimpleGraph (Fin 2)).cliqueComplex).Realization).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) ∧
    Limits.IsZero
      ((TopCat.of ((cycleGraph 5).DavisQuotientSpace (⊥ : Subgroup _))).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) := by
  have : Nontrivial (Fin 2) := inferInstance
  constructor
  · have hbot : (⊥ : SimpleGraph (Fin 2)).cliqueComplex = ⊥ := by
      rw [_root_.AbstractSimplicialComplex.eq_bot_iff_surjective_singleton]
      rintro ⟨S, hS⟩
      obtain ⟨hSne, hScl⟩ := SimpleGraph.mem_cliqueComplex_iff.mp hS
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        by_contra hne; exact hScl ha hb hne
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hSne))
      exact ⟨v, Subtype.ext hv.symm⟩
    have : DiscreteTopology (TopCat.sphere.{0} 0) := by
      change DiscreteTopology (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))
      have : DiscreteTopology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
        TauCeti.discreteTopology_sphere_of_finrank_eq_one finrank_euclideanSpace_fin 0 1
      infer_instance
    rw [hbot]; let : TopologicalSpace (Fin 2) := ⊥; have : DiscreteTopology (Fin 2) := ⟨rfl⟩
    let e : (⊥ : _root_.AbstractSimplicialComplex (Fin 2)).Realization ≃ₜ TopCat.sphere.{0} 0 :=
      _root_.AbstractSimplicialComplex.realizationBotHomeomorph.trans
        (Homeomorph.ofDiscrete AbstractCubeComplex.sphereZeroEquivFinTwo.symm)
    let iso := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) 1).mapIso (TopCat.isoOfHomeo (X := TopCat.of _)
        (Y := TopCat.sphere.{0} 0) e).op
    exact (TauCeti.isZero_singularCohomology_topCatSphere_of_ne ℤ (ModuleCat.of ℤ ℤ) 0 0
      (by decide)).of_iso iso.symm
  · have hcont : ContractibleSpace ((cycleGraph 5).DavisQuotientSpace (⊥ : Subgroup _)) := by
      have eqv : { σ : Finset (cycleGraph 5).RightAngledCoxeterGroup //
            σ ∈ (cycleGraph 5).davisCubes } ≃o
          { τ : Finset ((cycleGraph 5).DavisQuotientVertex (⊥ : Subgroup _)) //
            τ ∈ (cycleGraph 5).davisQuotientCubes (⊥ : Subgroup _) } := by
        classical
        have hinj : Function.Injective ((cycleGraph 5).davisQuotientProj (⊥ : Subgroup _)) := by
          intro a b hab
          obtain ⟨g, hg, hga⟩ := ((cycleGraph 5).davisQuotientProj_eq_iff _).mp hab
          rw [Subgroup.mem_bot.mp hg, one_mul] at hga; exact hga
        exact
          { toFun := fun σ ↦ ⟨σ.val.image _, ⟨σ.val, σ.property, rfl⟩⟩
            invFun := fun τ ↦ ⟨τ.property.choose, τ.property.choose_spec.1⟩
            left_inv := fun σ ↦ by
              have hmem : σ.val.image ((cycleGraph 5).davisQuotientProj (⊥ : Subgroup _)) ∈
                  (cycleGraph 5).davisQuotientCubes (⊥ : Subgroup _) := ⟨σ.val, σ.property, rfl⟩
              exact Subtype.ext (Finset.image_injective hinj hmem.choose_spec.2.symm)
            right_inv := fun τ ↦ Subtype.ext τ.property.choose_spec.2.symm
            map_rel_iff' := fun {σ₁ σ₂} ↦ by
              change σ₁.val.image _ ⊆ σ₂.val.image _ ↔ σ₁.val ⊆ σ₂.val
              exact ⟨fun h x hx ↦ by
                obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hx))
                exact (hinj hyx) ▸ hy, Finset.image_subset_image⟩ }
      let e : (cycleGraph 5).DavisComplexSpace ≃ₜ
          (cycleGraph 5).DavisQuotientSpace (⊥ : Subgroup _) :=
        realizationHomeomorphOfSimplicialEquiv (orderComplexSimplicialEquiv eqv)
      exact e.contractibleSpace_iff.mp (cycleGraph 5).contractibleSpace_realization_davisCubes
    exact TauCeti.isZero_singularCohomology_of_contractibleSpace (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) _ (by decide)

end SimpleGraph

namespace AbstractCubeComplex

/-- Positive and negative `[Nontrivial]` witness for `cycleCubeComplex`: for `k = 5`,
`|(cycleCubeComplex 5).barycentricSubdivision|` has `HasCohomDimLE 1` and `¬ HasCohomDimLE 0`,
and its vertex links and active links have `HasCohomDimLE 0`. -/
theorem witness_cycleCubeComplex_five_cohomDim :
    (TopCat.of (cycleCubeComplex 5).barycentricSubdivision.Realization).HasCohomDimLE 1 ∧
    ¬ (TopCat.of (cycleCubeComplex 5).barycentricSubdivision.Realization).HasCohomDimLE 0 ∧
    (TopCat.of ((cycleCubeComplex 5).vertexLink (0 : ZMod 5)).Realization).HasCohomDimLE 0 ∧
    (TopCat.of
      (((cycleCubeComplex 5).vertexLink
        (0 : ZMod 5)).toPreAbstractSimplicialComplex.linkActive
        {⟨1, by rw [cycleCubeComplex_oneSkeleton_adj]; exact ⟨by decide, .inl rfl⟩⟩}).Realization
      ).HasCohomDimLE 0 := by
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨cycleCubeComplex.barycentricSubdivision_hasCohomDimLE_one (by decide), ?_,
    cycleCubeComplex.hasCohomDimLE_vertexLink (by decide) 0,
    cycleCubeComplex.hasCohomDimLE_linkActive_vertexLink 0 _ (Finset.singleton_nonempty _)⟩
  obtain ⟨e⟩ := cycleCubeComplex_realization_homeo_sphere_one (by decide : 3 ≤ 5)
  rw [TopCat.HasCohomDimLE.homeomorph_iff e]
  exact AbstractSimplicialComplex.witness_hasCohomDimLE_punit_and_sphere_one.2

end AbstractCubeComplex

end Witnesses

end
