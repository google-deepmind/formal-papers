module

public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex

import PaperLib.AlgebraicTopology.Quasicategory.RelativeSlice
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.Analysis.Real.Cardinality
import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

/-!
# Stability of Categorical Fibrations and Completeness of Quasicategories

This module establishes retract stability, opposite duality over quasicategories, cartesian
fibration specialization, equivalence detection in fiber products along inner fibrations, and base
change stability for Joyal's categorical fibrations, and proves completeness and filtered-colimit
permanence of quasicategories alongside a topological singular-complex counterexample to naive
pullback closure.

## Main declarations

- `SSet.categoricalFibrations`, `SSet.CategoricalFibration.of_retract`,
  `SSet.categoricalFibration_op_iff`, `SSet.CartesianFibration.categoricalFibration`,
  `SSet.Edge.isEquivalence_iff_of_isPullback`, `SSet.CategoricalFibration.of_isPullback`:
  retract stability, opposite-duality invariance over quasicategories, cartesian-fibration
  specialization, equivalence detection in pullbacks along inner fibrations, and base-change
  stability of categorical fibrations.
- `SSet.instQuasicategoryTop`, `SSet.instQuasicategoryTensorUnit`, `SSet.Quasicategory.of_retract`,
  `SSet.instQuasicategoryTensor`, `SSet.instQuasicategoryProd`,
  `SSet.Quasicategory.of_isLimit_fan`, `SSet.instQuasicategoryPiObj`,
  `SSet.instQuasicategoryPullbackRight`, `SSet.instQuasicategoryPullbackLeft`,
  `SSet.Quasicategory.of_isColimit_filtered`, `SSet.instQuasicategoryColimitFiltered`:
  closure of quasicategories under terminal objects, retracts, binary and small indexed products,
  pullbacks along inner fibrations, and small filtered colimits.
- `SSet.singReal`, `SSet.singRealBump`, `SSet.singRealZero`, `SSet.boundaryTwoIsPullback`,
  `SSet.pullbackSingRealBumpIsoBoundary`, `SSet.not_quasicategory_boundary_two`,
  `SSet.not_quasicategory_pullback_singRealBump`: singular-complex pullback counterexample showing
  that `Δ[2] ×_{Sing(ℝ)} Δ[0] ≅ ∂Δ[2]` is not a quasicategory despite all three cospan vertices
  being quasicategories (`Sing(ℝ)` a Kan complex of continuum vertex cardinality).
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  Opposite Simplicial Convexity

universe u

namespace SSet

/-! ### Stability and duality of categorical fibrations -/

section CategoricalFibrationStability

/-- The `MorphismProperty` of categorical fibrations in `SSet`. -/
@[expose]
def categoricalFibrations : MorphismProperty SSet.{u} :=
  fun _ _ p ↦ CategoricalFibration p

/-- Propositional unfolding of `SSet.categoricalFibrations`. -/
lemma categoricalFibrations_def :
    categoricalFibrations.{u} = fun _ _ p ↦ CategoricalFibration p :=
  rfl

/-- Membership in `SSet.categoricalFibrations` coincides with the `CategoricalFibration` class. -/
@[simp, grind =]
lemma mem_categoricalFibrations_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    categoricalFibrations p ↔ CategoricalFibration p :=
  Iff.rfl

/-- Categorical fibrations are closed under retracts in `Arrow SSet` with no fibrancy assumptions on
their sources or targets. -/
theorem CategoricalFibration.of_retract {X Y X' Y' : SSet.{u}} {p' : X' ⟶ Y'} {p : X ⟶ Y}
    (h : Retract (CategoryTheory.Arrow.mk p') (CategoryTheory.Arrow.mk p))
    [CategoricalFibration p] :
    CategoricalFibration p' where
  mem := innerFibrations.of_retract h (mem_innerFibrations p)
  exists_isEquivalence_lift x₀' {y₁'} e' he' := by
    let iL : X' ⟶ X := h.i.left
    let iR : Y' ⟶ Y := h.i.right
    let rL : X ⟶ X' := h.r.left
    let rR : Y ⟶ Y' := h.r.right
    have hx : iR.app _ (p'.app _ x₀') = p.app _ (iL.app _ x₀') :=
      (NatTrans.comp_app_apply p' iR _ x₀').symm.trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app h.i.w.symm _) x₀').trans
          (NatTrans.comp_app_apply iL p _ x₀'))
    obtain ⟨x₁, e, he, hpe⟩ := CategoricalFibration.exists_isEquivalence_lift (p := p)
      (iL.app _ x₀') ((e'.map iR).ofEq hx rfl)
      ((Edge.isEquivalence_ofEq_iff _ _).2 (he'.map iR))
    have hx' : rL.app _ (iL.app _ x₀') = x₀' :=
      (NatTrans.comp_app_apply iL rL _ x₀').symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (Arrow.leftFunc.congr_map h.retract) _) x₀')
    refine ⟨rL.app _ x₁, (e.map rL).ofEq hx' rfl,
      (Edge.isEquivalence_ofEq_iff _ _).2 (he.map rL), ?_⟩
    have hre : p'.app _ (rL.app _ e.edge) = rR.app _ (p.app _ e.edge) :=
      (NatTrans.comp_app_apply rL p' _ e.edge).symm.trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app h.r.w _) e.edge).trans
          (NatTrans.comp_app_apply p rR _ e.edge))
    have hri : rR.app _ (iR.app _ e'.edge) = e'.edge :=
      (NatTrans.comp_app_apply iR rR _ e'.edge).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (Arrow.rightFunc.congr_map h.retract) _) e'.edge)
    exact hre.trans ((congrArg (rR.app _) hpe).trans hri)

/-- `categoricalFibrations` is stable under retracts in `SSet`. -/
instance instIsStableUnderRetractsCategoricalFibrations :
    categoricalFibrations.{u}.IsStableUnderRetracts where
  of_retract h hp := @CategoricalFibration.of_retract _ _ _ _ _ _ h hp

/-- `categoricalFibrations` contains identities and is closed under composition. -/
instance instIsMultiplicativeCategoricalFibrations :
    categoricalFibrations.{u}.IsMultiplicative where
  id_mem X := CategoricalFibration.of_isIso (𝟙 X)
  comp_mem _ _ hp hq := @CategoricalFibration.comp _ _ _ _ _ hp hq

/-- `categoricalFibrations` respects isomorphisms in `Arrow SSet`. -/
instance instRespectsIsoCategoricalFibrations : categoricalFibrations.{u}.RespectsIso where
  precomp {X Y Z} i hi f hf :=
    @CategoricalFibration.comp X Y Z i f (@CategoricalFibration.of_isIso _ _ i hi) hf
  postcomp {X Y Z} i hi f hf :=
    @CategoricalFibration.comp X Y Z f i hf (@CategoricalFibration.of_isIso _ _ i hi)

private lemma exists_isEquivalence_lift_target {X Y : SSet.{u}} [Quasicategory Y]
    (p : X ⟶ Y) [CategoricalFibration p] (x₁ : X _⦋0⦌) {y₀ : Y _⦋0⦌}
    (e : Y.Edge y₀ (p.app _ x₁)) (he : e.IsEquivalence) :
    ∃ (x₀ : X _⦋0⦌) (e' : X.Edge x₀ x₁), e'.IsEquivalence ∧ p.app _ e'.edge = e.edge := by
  have : Quasicategory X := quasicategory_of_innerFibration p
  let I := he.invStruct
  have hw : I.inv.IsEquivalence := Edge.InvStruct.isEquivalence
    { inv := e, homInvId := I.invHomId, invHomId := I.homInvId }
  obtain ⟨x₀, g, hg, hpg⟩ := CategoricalFibration.exists_isEquivalence_lift (p := p) x₁ I.inv hw
  let f : ∀ (j : Fin 3) (_ : j ≠ Fin.last 2), (Δ[1] : SSet.{u}) ⟶ X := fun j _ ↦
    ![yonedaEquiv.symm g.edge, yonedaEquiv.symm (Edge.id x₀).edge, yonedaEquiv.symm g.edge] j
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp [Fin.last] at hj hk hjk ⊢
    simp [f, stdSimplex.δ_comp_yonedaEquiv_symm, -Edge.id_edge]
  have hx₀_eq : p.app _ x₀ = y₀ := by rw [← g.tgt_eq, δ_naturality_apply, hpg, I.inv.tgt_eq]
  have hcomm : hf.desc ≫ p = Λ[2, Fin.last 2].ι ≫ yonedaEquiv.symm I.homInvId.simplex := by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [hf.ι_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases j
    · dsimp [f]; rw [yonedaEquiv_symm_comp, hpg, I.homInvId.d₀]
    · dsimp [f]; rw [yonedaEquiv_symm_comp, I.homInvId.d₁, ← hx₀_eq, ← Edge.map_id x₀ p,
        Edge.map_edge, Edge.id_edge]
    · exact absurd rfl hj
  have hedge : horn.edge.{u} 2 (Fin.last 2) (Fin.castSucc (Fin.last 1)) (Fin.last 2)
      (Fin.le_last _) (by simp) =
      (horn.ι (Fin.last 2) 0 (by decide)).app _ (yonedaEquiv (𝟙 Δ[1])) :=
    (horn.ι_app_edge (Fin.last 2) 0 (by decide) 0 1 (Fin.zero_le _)).symm.trans
      (congrArg _ (by ext i; fin_cases i <;> rfl))
  have hf_last : hf.desc.app _
      (horn.edge 2 (Fin.last 2) (Fin.castSucc (Fin.last 1)) (Fin.last 2)
        (Fin.le_last _) (by simp)) = g.edge := by
    rw [hedge, hf.desc_app_ι_app, ← yonedaEquiv_comp, Category.id_comp]
    exact yonedaEquiv.apply_symm_apply g.edge
  obtain ⟨σ, hσ₁, hσ₂⟩ := (Edge.isCartesian_iff_hornFilling_last g p).1
    (hg.isCartesian p) 0 hf.desc (yonedaEquiv.symm I.homInvId.simplex) hcomm hf_last
  let β : X _⦋2⦌ := yonedaEquiv σ
  have hd₀ : X.δ 0 β = g.edge := by
    simpa [f, β] using hf.δ_yonedaEquiv_of_desc_eq hσ₁.symm 0 (by decide)
  have hd₁ : X.δ 1 β = (Edge.id x₀).edge := by
    simpa [f, β, -Edge.id_edge] using hf.δ_yonedaEquiv_of_desc_eq hσ₁.symm 1 (by decide)
  have hsrc : X.δ 1 (X.δ 2 β) = x₀ := by
    rw [← (Edge.id x₀).src_eq, ← hd₁]; exact (X.δ_comp_δ_self_apply (n := 0) (i := 1) β).symm
  have htgt : X.δ 0 (X.δ 2 β) = x₁ := by
    rw [← g.src_eq, ← hd₀]; exact X.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by decide) β
  let e' : X.Edge x₀ x₁ := Edge.mk (X.δ 2 β) hsrc htgt
  have c : Edge.CompStruct e' g (Edge.id x₀) := Edge.CompStruct.mk β rfl hd₀ hd₁
  refine ⟨x₀, e', c.isEquivalence₀₁ hg (Edge.isEquivalence_id x₀), ?_⟩
  have hpβ : p.app _ β = I.homInvId.simplex := by
    dsimp [β]; rw [← yonedaEquiv_comp, hσ₂, Equiv.apply_symm_apply]
  change p.app _ (X.δ 2 β) = e.edge
  rw [δ_naturality_apply, hpβ, I.homInvId.d₂]

private lemma categoricalFibration_op_of_categoricalFibration {X Y : SSet.{u}}
    [Quasicategory Y] (p : X ⟶ Y) [CategoricalFibration p] :
    CategoricalFibration (opFunctor.map p) where
  mem := ((innerFibration_opFunctor_map_iff p).2 inferInstance).mem
  exists_isEquivalence_lift x₀' {y₁'} e' he' := by
    let x₁ : X _⦋0⦌ := X.opObjEquiv x₀'
    let y₀ : Y _⦋0⦌ := Y.opObjEquiv y₁'
    have hx₁ : (opFunctor.map p).app _ x₀' = Y.opObjEquiv.symm (p.app _ x₁) := by
      simp [x₁, opFunctor_map]
    let e : Y.Edge y₀ (p.app _ x₁) := Edge.mk (Y.opObjEquiv e'.edge)
      (Y.opObjEquiv.symm.injective ((Y.op_δ 0 e'.edge).symm.trans
        (e'.tgt_eq.trans (Equiv.symm_apply_apply _ _).symm)))
      (Y.opObjEquiv.symm.injective ((Y.op_δ 1 e'.edge).symm.trans (e'.src_eq.trans hx₁)))
    have he : e.IsEquivalence := (Edge.isEquivalence_opEquiv_iff e).1
      ((Edge.isEquivalence_iff_of_edge_eq (e := e') (by simp [e, Edge.opEquiv_edge])).1 he')
    obtain ⟨x₀, f, hf, hpf⟩ := exists_isEquivalence_lift_target p x₁ e he
    have hx₀' : X.opObjEquiv.symm x₁ = x₀' := Equiv.symm_apply_apply _ _
    refine ⟨X.opObjEquiv.symm x₀, (Edge.opEquiv f).ofEq hx₀' rfl,
      (Edge.isEquivalence_ofEq_iff _ _).2 ((Edge.isEquivalence_opEquiv_iff f).2 hf), ?_⟩
    change (opFunctor.map p).app _ (Edge.opEquiv f).edge = e'.edge
    rw [Edge.opEquiv_edge, opFunctor_map, Equiv.apply_symm_apply, hpf]
    exact Y.opObjEquiv.symm_apply_apply e'.edge

/-- **Opposite Duality for Categorical Fibrations**: for a quasicategory `Y` and any morphism
`p : X ⟶ Y` of simplicial sets, `opFunctor.map p : X.op ⟶ Y.op` is a categorical fibration if and
only if `p` is a categorical fibration. -/
@[simp, grind =]
theorem categoricalFibration_op_iff {X Y : SSet.{u}} [Quasicategory Y] (p : X ⟶ Y) :
    CategoricalFibration (opFunctor.map p) ↔ CategoricalFibration p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ @categoricalFibration_op_of_categoricalFibration _ _ _ p hp⟩
  have hpp : CategoricalFibration (opFunctor.map (opFunctor.map p)) :=
    @categoricalFibration_op_of_categoricalFibration _ _ inferInstance (opFunctor.map p) hp
  exact (categoricalFibrations.arrow_mk_iso_iff
    (Arrow.isoMk (opFunctorCompOpFunctorIso.app X) (opFunctorCompOpFunctorIso.app Y)
      (opFunctorCompOpFunctorIso.hom.naturality p).symm)).1 hpp

namespace CategoricalFibration

/-- The opposite of a categorical fibration over a quasicategory is a categorical fibration. -/
instance op {X Y : SSet.{u}} [Quasicategory Y] (p : X ⟶ Y)
    [CategoricalFibration p] : CategoricalFibration (opFunctor.map p) :=
  (categoricalFibration_op_iff p).2 inferInstance

end CategoricalFibration

namespace CartesianFibration

/-- Every cartesian fibration over a quasicategory `S` is a categorical fibration. -/
instance categoricalFibration {X S : SSet.{u}} [Quasicategory S]
    (p : X ⟶ S) [CartesianFibration p] : CategoricalFibration p :=
  (categoricalFibration_op_iff p).1 inferInstance

end CartesianFibration

namespace InnerFibration

/-- Second projection of a pullback along an inner fibration is an inner fibration. -/
instance pullback_snd {X S S' : SSet.{u}} (p : X ⟶ S) (b : S' ⟶ S)
    [InnerFibration p] : InnerFibration (Limits.pullback.snd p b) :=
  InnerFibration.of_isPullback (IsPullback.of_hasPullback p b)

/-- First projection of a pullback along an inner fibration is an inner fibration. -/
instance pullback_fst {S' X S : SSet.{u}} (b : S' ⟶ S) (p : X ⟶ S)
    [InnerFibration p] : InnerFibration (Limits.pullback.fst b p) :=
  InnerFibration.of_isPullback (IsPullback.of_hasPullback b p).flip

end InnerFibration

/-- In any pullback square `IsPullback t p' p b` in `SSet` with `[InnerFibration p]` and
`[Quasicategory S']`, the fiber product `X'` is a quasicategory. -/
theorem Quasicategory.of_isPullback_innerFibration {X S X' S' : SSet.{u}}
    {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
    (sq : IsPullback t p' p b) [InnerFibration p] [Quasicategory S'] :
    Quasicategory X' := by
  have := InnerFibration.of_isPullback sq
  exact quasicategory_of_innerFibration p'

/-- **Equivalences in Pullbacks along Inner Fibrations**: given a pullback square
`IsPullback t p' p b` in `SSet` with `[InnerFibration p]`, `[Quasicategory S]`, and
`[Quasicategory S']`, an edge `f` of `X'` is an equivalence in `X'` if and only if `f.map t` is an
equivalence in `X` and `f.map p'` is an equivalence in `S'`. -/
theorem Edge.isEquivalence_iff_of_isPullback {X S X' S' : SSet.{u}}
    {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
    (sq : IsPullback t p' p b) [InnerFibration p] [Quasicategory S] [Quasicategory S']
    {x' y' : X' _⦋0⦌} (f : X'.Edge x' y') :
    f.IsEquivalence ↔ (f.map t).IsEquivalence ∧ (f.map p').IsEquivalence := by
  have : Quasicategory X' := Quasicategory.of_isPullback_innerFibration sq
  refine ⟨fun hf ↦ ⟨hf.map t, hf.map p'⟩, fun ⟨hft, hfp'⟩ ↦ ?_⟩
  rw [Edge.isEquivalence_iff_hornFilling_zero]
  intro n σ₀' hσ₀'
  obtain ⟨τ', hτ'⟩ := Quasicategory.hornFilling_zero (σ₀' ≫ p')
    ((Edge.isEquivalence_iff_of_edge_eq (e' := f.map p')
      (by rw [Edge.mk'_edge, NatTrans.comp_app_apply, hσ₀', Edge.map_edge])).2 hfp')
  have hsq : CommSq (σ₀' ≫ t) Λ[n + 2, 0].ι p (τ' ≫ b) :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hτ', Category.assoc]⟩
  have : hsq.HasLift := InnerFibration.hasLift_horn_zero p hsq
    ((Edge.isEquivalence_iff_of_edge_eq (e' := f.map t)
      (by rw [Edge.mk'_edge, NatTrans.comp_app_apply, hσ₀', Edge.map_edge])).2 hft)
  refine ⟨sq.lift hsq.lift τ' hsq.fac_right, sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sq.lift_fst, hsq.fac_left]
  · rw [Category.assoc, sq.lift_snd, hτ'.symm]

/-- **Base-Change Stability of Categorical Fibrations**: given a pullback square
`IsPullback t p' p b` in `SSet` with `[CategoricalFibration p]`, `[Quasicategory S]`, and
`[Quasicategory S']`, the pulled-back morphism `p' : X' ⟶ S'` is a categorical fibration. -/
theorem CategoricalFibration.of_isPullback {X S X' S' : SSet.{u}}
    {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
    (sq : IsPullback t p' p b) [CategoricalFibration p] [Quasicategory S] [Quasicategory S'] :
    CategoricalFibration p' where
  mem := (InnerFibration.of_isPullback sq).mem
  exists_isEquivalence_lift x₀' {s₁'} e' he' := by
    have hx : b.app _ (p'.app _ x₀') = p.app _ (t.app _ x₀') :=
      (NatTrans.comp_app_apply p' b _ x₀').symm.trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app sq.w.symm _) x₀').trans
          (NatTrans.comp_app_apply t p _ x₀'))
    obtain ⟨x₁, e, he, hpe⟩ := CategoricalFibration.exists_isEquivalence_lift (p := p)
      (t.app _ x₀') ((e'.map b).ofEq hx rfl)
      ((Edge.isEquivalence_ofEq_iff _ _).2 (he'.map b))
    let φ : Δ[1] ⟶ X' := sq.lift (yonedaEquiv.symm e.edge) (yonedaEquiv.symm e'.edge)
      (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hpe]; rfl)
    have hsrc : X'.δ 1 (yonedaEquiv φ) = x₀' := yonedaEquiv.symm.injective (by
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
      exact sq.hom_ext
        (by rw [Category.assoc, sq.lift_fst, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
          yonedaEquiv_symm_comp])
        (by rw [Category.assoc, sq.lift_snd, stdSimplex.δ_comp_yonedaEquiv_symm, e'.src_eq,
          yonedaEquiv_symm_comp]))
    let f : X'.Edge x₀' (X'.δ 0 (yonedaEquiv φ)) := Edge.mk (yonedaEquiv φ) hsrc rfl
    have hft : (f.map t).edge = e.edge := by
      dsimp [f, φ]; rw [← yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
    have hfp' : (f.map p').edge = e'.edge := by
      dsimp [f, φ]; rw [← yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]
    exact ⟨_, f, (Edge.isEquivalence_iff_of_isPullback sq f).2
      ⟨(Edge.isEquivalence_iff_of_edge_eq hft).2 he,
       (Edge.isEquivalence_iff_of_edge_eq hfp').2 he'⟩, hfp'⟩

namespace CategoricalFibration

/-- Base change of a categorical fibration `p : X ⟶ S` along `b : S' ⟶ S` between quasicategories
is a categorical fibration on `Limits.pullback.snd p b`. -/
instance pullback_snd {X S S' : SSet.{u}} (p : X ⟶ S) (b : S' ⟶ S)
    [CategoricalFibration p] [Quasicategory S] [Quasicategory S'] :
    CategoricalFibration (Limits.pullback.snd p b) :=
  CategoricalFibration.of_isPullback (IsPullback.of_hasPullback p b)

/-- Base change of a categorical fibration `p : X ⟶ S` along `b : S' ⟶ S` between quasicategories
is a categorical fibration on `Limits.pullback.fst b p`. -/
instance pullback_fst {S' X S : SSet.{u}} (b : S' ⟶ S) (p : X ⟶ S)
    [CategoricalFibration p] [Quasicategory S] [Quasicategory S'] :
    CategoricalFibration (Limits.pullback.fst b p) :=
  CategoricalFibration.of_isPullback (IsPullback.of_hasPullback b p).flip

end CategoricalFibration

end CategoricalFibrationStability

/-! ### Completeness, filtered colimits, and pullback counterexample -/

section CompletenessPermanence

/-- The chosen terminal simplicial set `⊤_ SSet` is a quasicategory. -/
instance instQuasicategoryTop : Quasicategory (⊤_ SSet.{u}) :=
  quasicategory_of_isTerminal terminalIsTerminal

/-- The Cartesian monoidal unit `𝟙_ SSet` is a quasicategory. -/
instance instQuasicategoryTensorUnit : Quasicategory (𝟙_ SSet.{u}) :=
  quasicategory_of_isTerminal isTerminalTensorUnit

/-- Any retract of a quasicategory is a quasicategory. -/
theorem Quasicategory.of_retract {X Y : SSet.{u}} (h : Retract Y X) [Quasicategory X] :
    Quasicategory Y := by
  rw [quasicategory_iff_innerFibration, innerFibration_iff]
  refine innerFibrations.of_retract ?_ (mem_innerFibrations (terminal.from X))
  exact
    { i := Arrow.homMk h.i (𝟙 (⊤_ SSet.{u})) (terminalIsTerminal.hom_ext _ _)
      r := Arrow.homMk h.r (𝟙 (⊤_ SSet.{u})) (terminalIsTerminal.hom_ext _ _)
      retract := by ext <;> simp [h.retract] }

/-- The Cartesian monoidal product `X ⊗ Y` of two quasicategories is a quasicategory. -/
instance instQuasicategoryTensor (X Y : SSet.{u}) [Quasicategory X] [Quasicategory Y] :
    Quasicategory (X ⊗ Y) :=
  quasicategory_of_innerFibration (CartesianMonoidalCategory.fst X Y)

/-- The categorical binary product `Limits.prod X Y` of two quasicategories is a quasicategory. -/
instance instQuasicategoryProd (X Y : SSet.{u}) [Quasicategory X] [Quasicategory Y] :
    Quasicategory (Limits.prod X Y) := by
  have : InnerFibration (terminalIsTerminal.from Y) :=
    (quasicategory_iff_of_isTerminal _ terminalIsTerminal).1 inferInstance
  exact Quasicategory.of_isPullback_innerFibration
    (IsPullback.of_is_product' (prodIsProd X Y) terminalIsTerminal).flip

/-- The limit of any product fan of quasicategories is a quasicategory. -/
theorem Quasicategory.of_isLimit_fan {I : Type*} {X : I → SSet.{u}} [hX : ∀ i, Quasicategory (X i)]
    {c : Fan X} (hc : IsLimit c) : Quasicategory c.pt where
  hornFilling' n k σ₀ h0 hn := by
    have hex (i : I) : ∃ σ : Δ[n + 2] ⟶ X i, σ₀ ≫ c.π.app ⟨i⟩ = Λ[n + 2, k].ι ≫ σ :=
      @Quasicategory.hornFilling' (X i) (hX i) n k (σ₀ ≫ c.π.app ⟨i⟩) h0 hn
    choose σ hσ using hex
    exact ⟨hc.lift (Fan.mk _ σ), hc.hom_ext fun ⟨i⟩ ↦ by rw [Category.assoc, hc.fac]; exact hσ i⟩

/-- Small indexed products `∏ᶜ X` of quasicategories are quasicategories. -/
instance instQuasicategoryPiObj {I : Type u} (X : I → SSet.{u}) [∀ i, Quasicategory (X i)] :
    Quasicategory (∏ᶜ X) :=
  Quasicategory.of_isLimit_fan (productIsProduct X)

/-- Pullback `Limits.pullback p b` of a quasicategory `S'` along an inner fibration `p : X ⟶ S` is
a quasicategory. -/
instance instQuasicategoryPullbackRight {X S S' : SSet.{u}} (p : X ⟶ S) (b : S' ⟶ S)
    [InnerFibration p] [Quasicategory S'] : Quasicategory (Limits.pullback p b) :=
  quasicategory_of_innerFibration (Limits.pullback.snd p b)

/-- Pullback `Limits.pullback b p` of a quasicategory `S'` along an inner fibration `p : X ⟶ S` is
a quasicategory. -/
instance instQuasicategoryPullbackLeft {S' X S : SSet.{u}} (b : S' ⟶ S) (p : X ⟶ S)
    [InnerFibration p] [Quasicategory S'] : Quasicategory (Limits.pullback b p) :=
  quasicategory_of_innerFibration (Limits.pullback.fst b p)

/-- The colimit of any diagram of quasicategories indexed by a small filtered category is a
quasicategory, via finite presentability of inner horns `Λ[n + 2, i]`. -/
theorem Quasicategory.of_isColimit_filtered {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ SSet.{u}} [∀ j, Quasicategory (F.obj j)] {c : Cocone F} (hc : IsColimit c) :
    Quasicategory c.pt where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨j, σ₀', rfl⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc σ₀
    obtain ⟨σ', hσ'⟩ := Quasicategory.hornFilling' σ₀' h0 hn
    exact ⟨σ' ≫ c.ι.app j, by rw [← Category.assoc, ← hσ']⟩

/-- Small filtered colimits `Limits.colimit F` of quasicategories are quasicategories. -/
instance instQuasicategoryColimitFiltered {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ SSet.{u}) [∀ j, Quasicategory (F.obj j)] :
    Quasicategory (Limits.colimit F) :=
  Quasicategory.of_isColimit_filtered (Limits.colimit.isColimit F)

/-- Singular simplicial set `Sing(ULift ℝ)` of the universe-lifted Euclidean line, used as the Kan
base of the naive-pullback counterexample. -/
@[expose]
noncomputable def singReal : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of (ULift.{u} ℝ))

/-- Propositional unfolding of `SSet.singReal`. -/
lemma singReal_def : singReal.{u} = TopCat.toSSet.obj (TopCat.of (ULift.{u} ℝ)) :=
  rfl

/-- `singReal` is a Kan complex (and hence a quasicategory). -/
instance instKanComplexSingReal : KanComplex singReal.{u} :=
  TopCat.kanComplex_toSSet_obj (TopCat.of (ULift.{u} ℝ))

/-- Bijection between the `0`-simplices of `singReal` and `ULift ℝ`. -/
@[expose]
noncomputable def singRealObjZeroEquiv : singReal.{u} _⦋0⦌ ≃ ULift.{u} ℝ :=
  TopCat.toSSetObj₀Equiv (X := TopCat.of (ULift.{u} ℝ))

/-- Propositional unfolding of `SSet.singRealObjZeroEquiv`. -/
lemma singRealObjZeroEquiv_def :
    singRealObjZeroEquiv.{u} = TopCat.toSSetObj₀Equiv (X := TopCat.of (ULift.{u} ℝ)) :=
  rfl

/-- `singReal` has at least two distinct vertices. -/
instance instNontrivialSingRealObjZero : Nontrivial (singReal.{u} _⦋0⦌) :=
  ⟨singRealObjZeroEquiv.symm ⟨0⟩, singRealObjZeroEquiv.symm ⟨1⟩, fun h ↦
    zero_ne_one (congrArg ULift.down (singRealObjZeroEquiv.symm.injective h))⟩

/-- `singReal` has infinitely many vertices. -/
instance instInfiniteSingRealObjZero : Infinite (singReal.{u} _⦋0⦌) :=
  Infinite.of_injective (fun r : ℝ ↦ singRealObjZeroEquiv.{u}.symm (ULift.up r)) fun _ _ h ↦
    ULift.up_injective (singRealObjZeroEquiv.{u}.symm.injective h)

/-- The set of `0`-simplices of `singReal` has continuum cardinality `𝔠`. -/
theorem singReal_cardinal_obj_zero :
    Cardinal.mk (singReal.{u} _⦋0⦌) = Cardinal.continuum.{u} := by
  rw [Cardinal.mk_congr singRealObjZeroEquiv, Cardinal.mk_uLift, Cardinal.mk_real,
    Cardinal.lift_continuum]

/-- The vertex morphism `Δ[0] ⟶ singReal` selecting `0 ∈ ℝ`. -/
@[expose]
noncomputable def singRealZero : (Δ[0] : SSet.{u}) ⟶ singReal.{u} :=
  SSet.const (singRealObjZeroEquiv.symm (ULift.up (0 : ℝ)))

/-- Propositional unfolding of `SSet.singRealZero`. -/
lemma singRealZero_def :
    singRealZero.{u} = SSet.const (singRealObjZeroEquiv.symm (ULift.up (0 : ℝ))) :=
  rfl

/-- Continuous interior bump map `StdSimplex ℝ (Fin 3) → ULift ℝ` sending barycentric coordinates
`(t₀, t₁, t₂)` to `t₀ * t₁ * t₂`, vanishing precisely on the topological boundary of `Δ[2]`. -/
@[expose]
noncomputable def singRealBumpCont : C(StdSimplex ℝ (Fin 3), TopCat.of (ULift.{u} ℝ)) :=
  ⟨fun w ↦ ULift.up (w.weights 0 * w.weights 1 * w.weights 2), by fun_prop⟩

/-- Propositional unfolding of `SSet.singRealBumpCont`. -/
lemma singRealBumpCont_def :
    singRealBumpCont.{u} =
      ⟨fun w ↦ ULift.up (w.weights 0 * w.weights 1 * w.weights 2), by fun_prop⟩ :=
  rfl

/-- Pointwise formula for `SSet.singRealBumpCont` on a barycentric point `w`. -/
@[simp, grind =]
lemma singRealBumpCont_apply (w : StdSimplex ℝ (Fin 3)) :
    (singRealBumpCont.{u} w).down = w.weights 0 * w.weights 1 * w.weights 2 :=
  rfl

/-- Simplicial morphism `Δ[2] ⟶ singReal` corresponding to the singular `2`-simplex
`singRealBumpCont` (`(t₀, t₁, t₂) ↦ t₀ * t₁ * t₂`). -/
@[expose]
noncomputable def singRealBump : (Δ[2] : SSet.{u}) ⟶ singReal.{u} :=
  yonedaEquiv.symm (((TopCat.of (ULift.{u} ℝ)).toSSetObjEquiv (op ⦋2⦌)).symm singRealBumpCont)

/-- Propositional unfolding of `SSet.singRealBump`. -/
lemma singRealBump_def :
    singRealBump.{u} =
      yonedaEquiv.symm
        (((TopCat.of (ULift.{u} ℝ)).toSSetObjEquiv (op ⦋2⦌)).symm singRealBumpCont) :=
  rfl

private noncomputable def uniformStdSimplex (m : ℕ) : StdSimplex ℝ (Fin (m + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ (1 : ℝ) / ((m : ℝ) + 1))
  nonneg _ := by change 0 ≤ (1 : ℝ) / ((m : ℝ) + 1); positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have happ (k : Fin (m + 1)) :
        (Finsupp.equivFunOnFinite.symm (fun _ : Fin (m + 1) ↦ (1 : ℝ) / ((m : ℝ) + 1))) k =
          (1 : ℝ) / ((m : ℝ) + 1) := rfl
    simp only [happ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; exact mul_one_div_cancel hm

private lemma singRealBump_app_eq_iff {m : ℕ} (x : (Δ[2] : SSet.{u}) _⦋m⦌) :
    singRealBump.{u}.app (op ⦋m⦌) x =
      (stdSimplex.isTerminalObj₀.from Δ[2] ≫ singRealZero.{u}).app (op ⦋m⦌) x ↔
      x ∈ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) := by
  obtain ⟨α, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
  rw [show (stdSimplex.isTerminalObj₀.from Δ[2] ≫ singRealZero.{u}).app (op ⦋m⦌)
      (stdSimplex.objEquiv.symm α) =
      (SSet.const (singRealObjZeroEquiv.symm (ULift.up (0 : ℝ))) :
        Δ[2] ⟶ singReal.{u}).app (op ⦋m⦌) (stdSimplex.objEquiv.symm α) by
    rw [singRealZero_def, comp_const]]
  let XR : TopCat.{u} := TopCat.of (ULift.{u} ℝ)
  let equivM := XR.toSSetObjEquiv (op ⦋m⦌)
  have hiff : singRealBump.{u}.app (op ⦋m⦌) (stdSimplex.objEquiv.symm α) =
      (SSet.const (singRealObjZeroEquiv.symm (ULift.up (0 : ℝ))) :
        Δ[2] ⟶ singReal.{u}).app (op ⦋m⦌) (stdSimplex.objEquiv.symm α) ↔
      equivM (singRealBump.{u}.app (op ⦋m⦌) (stdSimplex.objEquiv.symm α)) =
        equivM ((SSet.const (singRealObjZeroEquiv.symm (ULift.up (0 : ℝ))) :
          Δ[2] ⟶ singReal.{u}).app (op ⦋m⦌) (stdSimplex.objEquiv.symm α)) :=
    equivM.injective.eq_iff.symm
  rw [hiff, mem_boundary_iff_notMem_range]
  have heval (w : StdSimplex ℝ (Fin (m + 1))) :
      (equivM (singRealBump.{u}.app (op ⦋m⦌) (stdSimplex.objEquiv.symm α)) w).down =
        (w.map α).weights 0 * (w.map α).weights 1 * (w.map α).weights 2 := by
    have h1 : singRealBump.{u}.app (op ⦋m⦌) (stdSimplex.objEquiv.symm α) =
        (TopCat.toSSet.obj XR).map α.op
          ((XR.toSSetObjEquiv (op ⦋2⦌)).symm singRealBumpCont) :=
      yonedaEquiv_symm_app_objEquiv_symm
        ((XR.toSSetObjEquiv (op ⦋2⦌)).symm singRealBumpCont) α
    dsimp [equivM]
    rw [h1, TopCat.toSSetObjEquiv_naturality_apply (X := XR), Equiv.apply_symm_apply]
    rfl
  have hzero (w : StdSimplex ℝ (Fin (m + 1))) :
      (equivM ((SSet.const (singRealObjZeroEquiv.symm (ULift.up (0 : ℝ))) :
        Δ[2] ⟶ singReal.{u}).app (op ⦋m⦌) (stdSimplex.objEquiv.symm α)) w).down = 0 := rfl
  constructor
  · intro h
    by_contra hsurj
    push Not at hsurj
    have hw := congrArg (fun g ↦ (g (uniformStdSimplex m)).down) h
    rw [heval, hzero] at hw
    have hpos (j : Fin 3) : 0 < ((uniformStdSimplex m).map α).weights j := by
      obtain ⟨k, hk⟩ := hsurj j
      have hk' : α k = j := hk
      have hsub : k ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ α i = j) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ k, hk'⟩
      have hsum : ((uniformStdSimplex m).map α).weights j =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ α i = j),
            (uniformStdSimplex m).weights i := by
        rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, FunLike.coe_sum,
          Finset.sum_apply, ← Finset.sum_eq_of_subset (s₁ := Finset.univ.filter (fun i ↦ α i = j))
            (by simp) _ (fun i _ hi ↦ Finsupp.single_eq_of_ne' (by simpa using hi))]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain rfl : α i = j := by simpa using hi
        simp
      rw [hsum]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun i _ ↦ (uniformStdSimplex m).weights_nonneg i) hsub)
      change 0 < (1 : ℝ) / ((m : ℝ) + 1); positivity
    exact (mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)).ne' hw
  · rintro ⟨j, hj⟩
    ext w : 1
    apply ULift.ext
    rw [heval, hzero]
    have hwj : (w.map α).weights j = 0 := by
      rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, FunLike.coe_sum,
        Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦
        Finsupp.single_eq_of_ne' fun hi ↦ hj ⟨i, hi⟩
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hwj <;>
      simp only [hwj, zero_mul, mul_zero]

/-- The boundary `∂Δ[2]` is the pullback of `singRealBump : Δ[2] ⟶ singReal` along
`singRealZero : Δ[0] ⟶ singReal`. -/
theorem boundaryTwoIsPullback :
    IsPullback (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι
      (stdSimplex.isTerminalObj₀.from _) singRealBump.{u} singRealZero := by
  have hw : (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ singRealBump.{u} =
      stdSimplex.isTerminalObj₀.from _ ≫ singRealZero := by
    apply NatTrans.ext; ext n ⟨x, hx⟩
    induction n using Opposite.rec with | op d =>
    induction d using SimplexCategory.rec with | _ m =>
    have h := (singRealBump_app_eq_iff x).2 hx
    rwa [stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u}))
      ((∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ stdSimplex.isTerminalObj₀.from Δ[2]),
      Category.assoc]
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk hw
    (fun s ↦ Subcomplex.lift s.fst ?_) (fun s ↦ Subcomplex.lift_ι _ _)
    (fun _ ↦ stdSimplex.ext₀)
    (fun s m hm _ ↦ (cancel_mono (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι).1
      (hm.trans (Subcomplex.lift_ι _ _).symm)))
  intro n y hy
  induction n using Opposite.rec with | op d =>
  induction d using SimplexCategory.rec with | _ m =>
  obtain ⟨z, rfl⟩ := hy
  rw [← singRealBump_app_eq_iff]
  have hs := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op ⦋m⦌)) z
  rwa [stdSimplex.isTerminalObj₀.hom_ext s.snd (s.fst ≫ stdSimplex.isTerminalObj₀.from Δ[2]),
    Category.assoc] at hs

/-- Explicit isomorphism identifying `Limits.pullback singRealBump singRealZero` with `∂Δ[2]`. -/
@[expose]
noncomputable def pullbackSingRealBumpIsoBoundary :
    Limits.pullback singRealBump.{u} singRealZero.{u} ≅ (∂Δ[2] : SSet.{u}) :=
  IsPullback.isoIsPullback _ _ (IsPullback.of_hasPullback singRealBump.{u} singRealZero.{u})
    boundaryTwoIsPullback

/-- Propositional unfolding of `SSet.pullbackSingRealBumpIsoBoundary`. -/
lemma pullbackSingRealBumpIsoBoundary_def :
    pullbackSingRealBumpIsoBoundary.{u} =
      IsPullback.isoIsPullback _ _ (IsPullback.of_hasPullback singRealBump.{u} singRealZero.{u})
        boundaryTwoIsPullback :=
  rfl

/-- Composing `pullbackSingRealBumpIsoBoundary.hom` with `(∂Δ[2]).ι` recovers the first pullback
projection. -/
@[reassoc (attr := simp)]
lemma pullbackSingRealBumpIsoBoundary_hom_ι :
    pullbackSingRealBumpIsoBoundary.{u}.hom ≫ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι =
      Limits.pullback.fst singRealBump.{u} singRealZero.{u} :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- Composing `pullbackSingRealBumpIsoBoundary.inv` with the first pullback projection recovers
`(∂Δ[2]).ι`. -/
@[reassoc (attr := simp)]
lemma pullbackSingRealBumpIsoBoundary_inv_fst :
    pullbackSingRealBumpIsoBoundary.{u}.inv ≫
      Limits.pullback.fst singRealBump.{u} singRealZero.{u} =
      (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι :=
  IsPullback.isoIsPullback_inv_fst _ _ _ _

/-- Equivalence between the `0`-simplices of `∂Δ[2]` and `Fin 3`. -/
@[expose]
def boundaryTwoObjZeroEquiv : ((∂Δ[2] : SSet.{u}) _⦋0⦌) ≃ Fin 3 :=
  (Equiv.subtypeUnivEquiv fun x ↦ by
    rw [boundary_obj_eq_univ 0 2 (by omega)]; exact Set.mem_univ x).trans
    stdSimplex.obj₀Equiv

/-- Propositional unfolding of `SSet.boundaryTwoObjZeroEquiv`. -/
lemma boundaryTwoObjZeroEquiv_def :
    boundaryTwoObjZeroEquiv.{u} =
      (Equiv.subtypeUnivEquiv fun x ↦ by
        rw [boundary_obj_eq_univ 0 2 (by omega)]; exact Set.mem_univ x).trans
        stdSimplex.obj₀Equiv :=
  rfl

/-- Evaluation of `SSet.boundaryTwoObjZeroEquiv` on a `0`-simplex of `∂Δ[2]`. -/
lemma boundaryTwoObjZeroEquiv_apply (v : (∂Δ[2] : SSet.{u}) _⦋0⦌) :
    boundaryTwoObjZeroEquiv v = stdSimplex.obj₀Equiv v.val :=
  rfl

/-- Finite vertex type of `∂Δ[2]`. -/
instance instFintypeBoundaryTwoObjZero : Fintype ((∂Δ[2] : SSet.{u}) _⦋0⦌) :=
  Fintype.ofEquiv (Fin 3) boundaryTwoObjZeroEquiv.symm

/-- `∂Δ[2]` has at least two distinct vertices. -/
instance instNontrivialBoundaryTwoObjZero : Nontrivial ((∂Δ[2] : SSet.{u}) _⦋0⦌) :=
  ⟨boundaryTwoObjZeroEquiv.symm 0, boundaryTwoObjZeroEquiv.symm 1, fun h ↦
    absurd (boundaryTwoObjZeroEquiv.symm.injective h) (by decide)⟩

/-- `∂Δ[2]` has exactly `3` vertices. -/
theorem boundaryTwo_card_obj_zero : Fintype.card ((∂Δ[2] : SSet.{u}) _⦋0⦌) = 3 :=
  Fintype.card_congr boundaryTwoObjZeroEquiv

/-- The boundary `∂Δ[2]` of the standard `2`-simplex is not a quasicategory: the inner horn
inclusion `Λ[2, 1] ↪ ∂Δ[2]` admits no extension to `Δ[2]`. -/
theorem not_quasicategory_boundary_two : ¬ Quasicategory (∂Δ[2] : SSet.{u}) := by
  intro _
  have hne : (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex) ≠ ⊤ := fun htop ↦
    objEquiv_symm_notMem_horn_of_isIso (n := 2) 1 (𝟙 ⦋2⦌) (by rw [htop]; trivial)
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (S := (∂Δ[2] : SSet.{u})) (n := 2) (i := 1)
    (by decide) (by decide) (Subcomplex.homOfLE ((stdSimplex.le_boundary_iff Λ[2, 1]).2 hne))
  let φ : (Δ[2] : SSet.{u}) ⟶ Δ[2] := σ ≫ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι
  have hface (j : Fin 3) (hj : j ≠ 1) :
      stdSimplex.δ j ≫ φ = (stdSimplex.δ j : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
    dsimp [φ]
    rw [← horn.ι_ι 1 j hj, Category.assoc,
      show horn.ι 1 j hj ≫ Λ[2, 1].ι ≫ σ ≫ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι =
        horn.ι 1 j hj ≫ (Λ[2, 1].ι ≫ σ) ≫ ∂Δ[2].ι by simp only [Category.assoc],
      ← hσ, Subcomplex.homOfLE_ι]
  have hφ : yonedaEquiv φ = stdSimplex.objMk .id := stdSimplex.ext _ _ fun k ↦ by
    fin_cases k
    · have h2 := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ Δ[2] ↦ (yonedaEquiv g : Δ[2] _⦋1⦌) 0)
        (hface 2 (by decide))
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply] at h2
      exact h2
    · have h2 := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ Δ[2] ↦ (yonedaEquiv g : Δ[2] _⦋1⦌) 1)
        (hface 2 (by decide))
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply] at h2
      exact h2
    · have h0 := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ Δ[2] ↦ (yonedaEquiv g : Δ[2] _⦋1⦌) 1)
        (hface 0 (by decide))
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply] at h0
      exact h0
  have hmem : yonedaEquiv φ ∈ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋2⦌) := by
    dsimp [φ]; rw [yonedaEquiv_comp]; exact (σ.app (op ⦋2⦌) (yonedaEquiv (𝟙 Δ[2]))).property
  rw [hφ] at hmem
  exact stdSimplex.notMem_boundary 2 hmem

/-- **Failure of Arbitrary Pullback Closure for Quasicategories**: although `Δ[2]`, `Δ[0]`, and
`singReal` are quasicategories (with `singReal` a Kan complex of continuum vertex cardinality),
their pullback `Limits.pullback singRealBump singRealZero` in `SSet` is not a quasicategory. -/
theorem not_quasicategory_pullback_singRealBump :
    ¬ Quasicategory (Limits.pullback singRealBump.{u} singRealZero.{u}) := by
  intro _
  have e := pullbackSingRealBumpIsoBoundary.{u}
  exact not_quasicategory_boundary_two
    (Quasicategory.of_retract { i := e.inv, r := e.hom, retract := e.inv_hom_id })

/-- The interior bump morphism `singRealBump : Δ[2] ⟶ singReal` is not an inner fibration. -/
theorem not_innerFibration_singRealBump : ¬ InnerFibration singRealBump.{u} :=
  fun _ ↦ not_quasicategory_pullback_singRealBump inferInstance

/-- The interior bump morphism `singRealBump : Δ[2] ⟶ singReal` is not a categorical fibration. -/
theorem not_categoricalFibration_singRealBump : ¬ categoricalFibrations singRealBump.{u} :=
  fun h ↦ not_innerFibration_singRealBump (@CategoricalFibration.toInnerFibration _ _ _ h)

end CompletenessPermanence

end SSet
