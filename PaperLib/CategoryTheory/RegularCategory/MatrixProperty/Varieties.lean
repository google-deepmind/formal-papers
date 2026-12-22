module

public import PaperLib.Algebra.Universal.FactorCongruence
public import PaperLib.CategoryTheory.RegularCategory.MatrixProperty.Basic
public import PaperLib.CategoryTheory.RegularCategory.MatrixProperty.Taxonomy
public import PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis
public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import Mathlib.Algebra.Category.BoolRing
public import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# Equational Varieties, Majority Algebras, and Boolean Algebras in the Matrix Taxonomy

This module connects categorical matrix properties of internal relations to model categories of
finitary quasivarieties and equational varieties (`Quasivariety.ModelCat`, `Variety.ModelCat`),
constructing concrete regular and Barr-exact models and separation countermodels for the Mal'tsev,
majority, and arithmetical matrix classes.

We first characterize monomorphisms in `Quasivariety.ModelCat Q` as injective homomorphisms across
all carrier universes, establish the three-way equivalence between categorical thinness of
`Variety.ModelCat V`, subsingleton carriers of all models, and membership of the trivial equation
$x_0 \approx x_1$ (`PaperLib.FirstOrder.Language.trivialFinEquation`) in the equational theory
of `V`, and prove a general term-witness criterion
(`PaperLib.FirstOrder.Language.Quasivariety.ModelCat.holdsIn_of_term`) deducing strict
$M$-closedness from an $m$-ary term satisfying the row identities of $M$.

Applying these tools, we prove that the variety
`PaperLib.FirstOrder.Language.majorityVarietyObj` of ternary majority algebras is a non-thin
regular (and Barr-exact) majority category that fails the Mal'tsev property, separating
$\mathsf{Maj}$ from $\mathsf{Mal}$ among regular categories. Finally, we establish Stone's
categorical equivalence between `BoolAlg.{u}`, `BoolRing.{u}`, and the equational variety
`PaperLib.FirstOrder.Language.booleanRingVariety`, deducing that `BoolAlg.{u}` and
`BoolRing.{u}` are regular, Barr-exact, non-thin, and arithmetical (via the Pixley polynomial
$p(a, b, c) = a + b + c + (a + b)(b + c)$).

## Main declarations

- `PaperLib.CategoryTheory.isThin_iff_of_equivalence`,
  `PaperLib.CategoryTheory.IsBarrExact.of_equivalence`: equivalence invariance of
  `Quiver.IsThin` and `CategoryTheory.IsBarrExact`.
- `PaperLib.FirstOrder.Language.Quasivariety.ModelCat.mono_iff_injective`: monomorphisms in
  `Quasivariety.ModelCat Q` coincide with injective `L`-homomorphisms in every universe `w`.
- `PaperLib.FirstOrder.Language.trivialFinEquation`,
  `PaperLib.FirstOrder.Language.Quasivariety.isThin_modelCat_iff_forall_subsingleton`,
  `PaperLib.FirstOrder.Language.Variety.isThin_modelCat_iff_forall_subsingleton`,
  `PaperLib.FirstOrder.Language.Variety.forall_subsingleton_modelCat_iff_trivialFinEquation_mem`,
  `PaperLib.FirstOrder.Language.Variety.isThin_modelCat_iff_trivialFinEquation_mem`,
  `PaperLib.FirstOrder.Language.Variety.isThin_modelCat_tfae`: thinness criteria for
  quasivarieties and equational varieties via subsingleton models and the trivial identity
  $x_0 \approx x_1$.
- `PaperLib.FirstOrder.Language.Quasivariety.ModelCat.holdsIn_of_term`,
  `PaperLib.FirstOrder.Language.Variety.ModelCat.holdsIn_of_term`: sufficient algebraic term
  criterion for `PaperLib.CategoryTheory.ExtendedMatrix.HoldsIn` in quasivariety and variety
  model categories.
- `PaperLib.FirstOrder.Language.majorityVarietyObj`,
  `PaperLib.FirstOrder.Language.isBarrExact_majorityVarietyModelCat`,
  `PaperLib.FirstOrder.Language.isMajorityCategory_majorityVarietyModelCat`,
  `PaperLib.FirstOrder.Language.not_isMaltsevCategory_majorityVarietyModelCat`,
  `PaperLib.FirstOrder.Language.not_isThin_majorityVarietyModelCat`,
  `PaperLib.CategoryTheory.exists_regular_isMajorityCategory_not_isMaltsevCategory`,
  `PaperLib.CategoryTheory.ExtendedMatrix.not_impliesLex_maltsev_iff_forall_twoRow_isAntiTrivial`,
  `PaperLib.CategoryTheory.RelMatrix.not_impliesLex_maltsev_iff_forall_twoRow_isAntiTrivial`:
  the variety of ternary majority algebras as a non-thin Barr-exact majority category failing
  the Mal'tsev property, and the characterization of matrices not lex-implying `Mal`.
- `PaperLib.FirstOrder.Language.booleanRingVariety`,
  `PaperLib.FirstOrder.Language.booleanRingVariety_models_iff`,
  `PaperLib.FirstOrder.Language.pixleyRingTerm`,
  `PaperLib.FirstOrder.Language.isArithmeticalCategory_booleanRingVarietyModelCat`,
  `PaperLib.FirstOrder.Language.not_isThin_booleanRingVarietyModelCat`: the equational variety
  of Boolean rings and its Pixley arithmeticality.
- `PaperLib.BoolRing.toBooleanRingVariety`, `PaperLib.BoolRing.fromBooleanRingVariety`,
  `PaperLib.BoolRing.equivBooleanRingVariety`, `PaperLib.BoolRing.instRegular`,
  `PaperLib.BoolRing.isBarrExact`, `PaperLib.BoolRing.not_isThin`,
  `PaperLib.BoolRing.isArithmeticalCategory`, `PaperLib.BoolRing.isMaltsevCategory`,
  `PaperLib.BoolRing.isMajorityCategory`: equivalence of `BoolRing.{u}` with
  `PaperLib.FirstOrder.Language.booleanRingVariety` and resulting exactness and matrix
  properties.
- `PaperLib.BoolAlg.equivBooleanRingVariety`, `PaperLib.BoolAlg.instRegular`,
  `PaperLib.BoolAlg.isBarrExact`, `PaperLib.BoolAlg.not_isThin`,
  `PaperLib.BoolAlg.isArithmeticalCategory`, `PaperLib.BoolAlg.isMaltsevCategory`,
  `PaperLib.BoolAlg.isMajorityCategory`: Stone's Boolean ring equivalence for `BoolAlg.{u}`
  and its regularity, Barr-exactness, non-thinness, and arithmeticality.

## References

* Michael Hoefnagel, Pierre-Alain Jacqmin, *A note on the atomicity of arithmeticity*,
  arXiv:2401.06414 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w u₁ u₂ v₁ v₂

namespace PaperLib

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.FirstOrder
open PaperLib.CategoryTheory

/-! ### Equivalence invariance of thinness and Barr-exactness -/

namespace CategoryTheory

/-- Equivalent categories are simultaneously thin (`Quiver.IsThin`). -/
theorem isThin_iff_of_equivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) :
    Quiver.IsThin C ↔ Quiver.IsThin D :=
  ⟨fun hC _ _ ↦ ⟨fun _ _ ↦ e.inverse.map_injective (@Subsingleton.elim _ (hC _ _) _ _)⟩,
   fun hD _ _ ↦ ⟨fun _ _ ↦ e.functor.map_injective (@Subsingleton.elim _ (hD _ _) _ _)⟩⟩

/-- Barr-exactness (`CategoryTheory.IsBarrExact`) transfers along any categorical equivalence. -/
theorem IsBarrExact.of_equivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (hC : IsBarrExact C) (e : C ≌ D) :
    IsBarrExact D := by
  let _ : _root_.CategoryTheory.Regular C := hC.regular
  have hRegD : _root_.CategoryTheory.Regular D := Regular.ofEquivalence e
  refine isBarrExact_iff.mpr ⟨⟨hRegD⟩, fun {R X} r₁ r₂ hr ↦ ?_⟩
  have hRelC : IsInternalEqRel (e.inverse.map r₁) (e.inverse.map r₂) := by
    rw [isInternalEqRel_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro W u v h₁ h₂
      let isoW : e.inverse.obj (e.functor.obj W) ≅ W := e.unitIso.symm.app W
      let u' : e.functor.obj W ⟶ R := e.inverse.preimage (isoW.hom ≫ u)
      let v' : e.functor.obj W ⟶ R := e.inverse.preimage (isoW.hom ≫ v)
      have hu' : e.inverse.map u' = isoW.hom ≫ u := e.inverse.map_preimage _
      have hv' : e.inverse.map v' = isoW.hom ≫ v := e.inverse.map_preimage _
      have huv' : u' = v' := hr.hom_ext
        (e.inverse.map_injective (by rw [Functor.map_comp, Functor.map_comp, hu', hv',
          Category.assoc, Category.assoc, h₁]))
        (e.inverse.map_injective (by rw [Functor.map_comp, Functor.map_comp, hu', hv',
          Category.assoc, Category.assoc, h₂]))
      exact (cancel_epi isoW.hom).mp (hu'.symm.trans ((congrArg e.inverse.map huv').trans hv'))
    · obtain ⟨δ, hδ₁, hδ₂⟩ := hr.refl
      exact ⟨e.inverse.map δ,
        by rw [← e.inverse.map_comp, hδ₁, e.inverse.map_id],
        by rw [← e.inverse.map_comp, hδ₂, e.inverse.map_id]⟩
    · obtain ⟨σ, hσ₁, hσ₂⟩ := hr.symm
      exact ⟨e.inverse.map σ,
        by rw [← e.inverse.map_comp, hσ₁],
        by rw [← e.inverse.map_comp, hσ₂]⟩
    · intro W a b hab
      let isoW : e.inverse.obj (e.functor.obj W) ≅ W := e.unitIso.symm.app W
      let a' : e.functor.obj W ⟶ R := e.inverse.preimage (isoW.hom ≫ a)
      let b' : e.functor.obj W ⟶ R := e.inverse.preimage (isoW.hom ≫ b)
      have ha' : e.inverse.map a' = isoW.hom ≫ a := e.inverse.map_preimage _
      have hb' : e.inverse.map b' = isoW.hom ≫ b := e.inverse.map_preimage _
      have hab' : a' ≫ r₂ = b' ≫ r₁ := e.inverse.map_injective <| by
        rw [Functor.map_comp, Functor.map_comp, ha', hb', Category.assoc, Category.assoc, hab]
      obtain ⟨c', hc'₁, hc'₂⟩ := hr.trans a' b' hab'
      refine ⟨isoW.inv ≫ e.inverse.map c', ?_, ?_⟩
      · rw [Category.assoc, ← e.inverse.map_comp, hc'₁, e.inverse.map_comp, ha',
          Category.assoc, Iso.inv_hom_id_assoc]
      · rw [Category.assoc, ← e.inverse.map_comp, hc'₂, e.inverse.map_comp, hb',
          Category.assoc, Iso.inv_hom_id_assoc]
  obtain ⟨Y, f, hkp⟩ := hC.exists_isKernelPair hRelC
  refine ⟨e.functor.obj Y, e.counitIso.inv.app X ≫ e.functor.map f, ?_⟩
  exact (hkp.map e.functor).of_iso (e.counitIso.app R) (e.counitIso.app X) (e.counitIso.app X)
    (Iso.refl (e.functor.obj Y)) (e.counitIso.hom.naturality r₁) (e.counitIso.hom.naturality r₂)
    (by simp) (by simp)

end CategoryTheory

/-! ### Monomorphisms, thinness, and algebraic term witnesses in `ModelCat` -/

namespace FirstOrder.Language

open _root_.FirstOrder.Language

namespace Quasivariety.ModelCat

open _root_.FirstOrder.Language.Quasivariety
open _root_.FirstOrder.Language.Quasivariety.ModelCat

/-- A morphism in `Quasivariety.ModelCat Q` is a monomorphism if and only if its underlying
`L`-homomorphism is injective (in any carrier universe `w`). -/
theorem mono_iff_injective {L : Language.{u, v}} {Q : L.Quasivariety}
    {A B : ModelCat.{u, v, w} Q} (f : A ⟶ B) :
    Mono f ↔ Function.Injective f.hom := by
  refine ⟨fun _ x y hxy ↦ ?_, fun hf ↦ ⟨fun g h hgh ↦ hom_ext fun x ↦ hf ?_⟩⟩
  · let S := Hom.pullbackSub f.hom f.hom
    let W : ModelCat.{u, v, w} Q := of Q S ((A.models.prod A.models).substructure S)
    let u : W ⟶ A := ofHom ((Language.Hom.fst L A A).comp S.subtype.toHom)
    let v : W ⟶ A := ofHom ((Language.Hom.snd L A A).comp S.subtype.toHom)
    have huv : u = v := (cancel_mono f).mp (hom_ext fun p ↦ p.property)
    exact congr_hom huv ⟨(x, y), hxy⟩
  · exact congr_hom hgh x

private theorem pi_elem_ext {L : Language.{u, v}} {Q : L.Quasivariety} {n : ℕ}
    {X : Fin n → ModelCat.{u, v, w} Q} {z₁ z₂ : (∏ᶜ X : ModelCat.{u, v, w} Q)}
    (h : ∀ i : Fin n, (Pi.π X i).hom z₁ = (Pi.π X i).hom z₂) : z₁ = z₂ := by
  let P : ModelCat.{u, v, w} Q := of Q (∀ i : Fin n, X i) (Models.pi fun i ↦ (X i).models)
  let proj : ∀ i : Fin n, P ⟶ X i := fun i ↦ ofHom (Language.Hom.proj L (fun i ↦ (X i : Type w)) i)
  let c : Fan X := Fan.mk P proj
  have hc : IsLimit c := Fan.IsLimit.mk c
    (fun s ↦ ofHom (Language.Hom.pi fun i ↦ (s.proj i).hom))
    (fun _ _ ↦ hom_ext fun _ ↦ rfl)
    (fun _ _ hm ↦ hom_ext fun a ↦ funext fun i ↦ congr_hom (hm i) a)
  let iso : ∏ᶜ X ≅ P := (limit.isLimit (Discrete.functor X)).conePointUniqueUpToIso hc
  have hiso_π (i : Fin n) : iso.hom ≫ proj i = Pi.π X i :=
    (limit.isLimit (Discrete.functor X)).conePointUniqueUpToIso_hom_comp hc ⟨i⟩
  have heq : iso.hom.hom z₁ = iso.hom.hom z₂ := funext fun i ↦ by
    have h₁ := congr_hom (hiso_π i) z₁
    have h₂ := congr_hom (hiso_π i) z₂
    exact h₁.trans ((h i).trans h₂.symm)
  exact (congr_hom iso.hom_inv_id z₁).symm.trans
    ((congrArg iso.inv.hom heq).trans (congr_hom iso.hom_inv_id z₂))

/-- Algebraic term-witness criterion for strict matrix closedness in `Quasivariety.ModelCat Q`:
over an algebraic language `L`, if an `m`-ary term `t : L.Term (Fin m)` evaluates the `i`-th left
row of `M` to `M.right i` on every model in `ModelCat.{u, v, w} Q`, then `M` holds in
`ModelCat.{u, v, w} Q`. -/
theorem holdsIn_of_term {L : Language.{u, v}} [L.IsAlgebraic] {Q : L.Quasivariety}
    {n m k : ℕ} (M : ExtendedMatrix n m k) (t : L.Term (Fin m))
    (ht : ∀ (A : ModelCat.{u, v, w} Q) (i : Fin n) (val : Fin k → A),
      t.realize (fun j ↦ val (M.left i j)) = val (M.right i)) :
    M.HoldsIn (ModelCat.{u, v, w} Q) := by
  rw [ExtendedMatrix.holdsIn_iff]
  intro X R r _ S f hr
  have hinj : Function.Injective r.hom := (mono_iff_injective r).mp inferInstance
  choose h hh using fun j : Fin m ↦ (factorsThrough_iff _ _).mp (hr j)
  let uFun : S → R := fun s ↦ t.realize fun j ↦ (h j).hom s
  have hru (s : S) : r.hom (uFun s) = (M.interpRightCol f).hom s := by
    refine pi_elem_ext fun i ↦ ?_
    have hproj : (Pi.π X i).hom (r.hom (uFun s)) =
        t.realize (fun j ↦ (f i (M.left i j)).hom s) := by
      change (r ≫ Pi.π X i).hom (t.realize fun j ↦ (h j).hom s) = _
      rw [← HomClass.realize_term (r ≫ Pi.π X i).hom]
      refine congrArg (t.realize ·) (funext fun j ↦ ?_)
      have hcol := congr_hom (hh j =≫ Pi.π X i) s
      rw [Category.assoc, ExtendedMatrix.interpLeftCol_π, comp_hom] at hcol
      exact hcol
    have hright : (Pi.π X i).hom ((M.interpRightCol f).hom s) = (f i (M.right i)).hom s :=
      congr_hom (M.interpRightCol_π f i) s
    rw [hproj, hright]
    exact ht (X i) i fun v ↦ (f i v).hom s
  let uHom : S →[L] R :=
    { toFun := uFun
      map_fun' := fun {_} op x ↦ hinj <| by
        rw [hru, (M.interpRightCol f).hom.map_fun, r.hom.map_fun]
        exact congrArg (Structure.funMap op) (funext fun l ↦ (hru (x l)).symm)
      map_rel' := fun {_} rel _ _ ↦ isEmptyElim rel }
  exact (factorsThrough_iff _ _).mpr ⟨ofHom uHom, hom_ext hru⟩

end Quasivariety.ModelCat

/-- Algebraic term-witness criterion for strict matrix closedness in `Variety.ModelCat V`. -/
theorem Variety.ModelCat.holdsIn_of_term {L : Language.{u, v}} [L.IsAlgebraic] {V : L.Variety}
    {n m k : ℕ} (M : ExtendedMatrix n m k) (t : L.Term (Fin m))
    (ht : ∀ (A : Variety.ModelCat.{u, v, w} V) (i : Fin n) (val : Fin k → A),
      t.realize (fun j ↦ val (M.left i j)) = val (M.right i)) :
    M.HoldsIn (Variety.ModelCat.{u, v, w} V) :=
  Quasivariety.ModelCat.holdsIn_of_term M t ht

/-- The trivial two-variable finitary equation `x₀ ≈ x₁` over a first-order language `L`. -/
@[expose]
def trivialFinEquation (L : Language.{u, v}) : L.FinEquation :=
  ⟨2, Term.var 0, Term.var 1⟩

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.trivialFinEquation`. -/
theorem trivialFinEquation_def (L : Language.{u, v}) :
    trivialFinEquation L = ⟨2, Term.var 0, Term.var 1⟩ := rfl

/-- Arity component of `trivialFinEquation L`. -/
@[simp, grind =]
theorem trivialFinEquation_arity (L : Language.{u, v}) :
    (trivialFinEquation L).1 = 2 := rfl

/-- An `L`-structure `M` satisfies `trivialFinEquation L` if and only if `M` is a `Subsingleton`. -/
@[grind =]
theorem satisfiesEquation_trivialFinEquation_iff {L : Language.{u, v}} (M : Type w)
    [L.Structure M] :
    SatisfiesEquation M (trivialFinEquation L).2.1 (trivialFinEquation L).2.2 ↔ Subsingleton M := by
  rw [trivialFinEquation_def]
  exact ⟨fun h ↦ ⟨fun x y ↦ satisfiesEquation_iff.mp h ![x, y]⟩,
    fun h ↦ satisfiesEquation_iff.mpr fun _ ↦ h.elim _ _⟩

/-- `Quasivariety.ModelCat.{u, v, w} Q` is a thin category if and only if every model `A` in
`Quasivariety.ModelCat.{u, v, w} Q` has a `Subsingleton` carrier. -/
theorem Quasivariety.isThin_modelCat_iff_forall_subsingleton {L : Language.{u, v}}
    (Q : L.Quasivariety) :
    Quiver.IsThin (_root_.FirstOrder.Language.Quasivariety.ModelCat.{u, v, w} Q) ↔
      ∀ A : _root_.FirstOrder.Language.Quasivariety.ModelCat.{u, v, w} Q, Subsingleton A := by
  refine ⟨fun hThin A ↦ ⟨fun x y ↦ ?_⟩, fun hSub A B ↦ ⟨fun f g ↦ ?_⟩⟩
  · let P : _root_.FirstOrder.Language.Quasivariety.ModelCat.{u, v, w} Q :=
      _root_.FirstOrder.Language.Quasivariety.ModelCat.of Q (A × A) (A.models.prod A.models)
    let p₁ : P ⟶ A :=
      _root_.FirstOrder.Language.Quasivariety.ModelCat.ofHom (Language.Hom.fst L A A)
    let p₂ : P ⟶ A :=
      _root_.FirstOrder.Language.Quasivariety.ModelCat.ofHom (Language.Hom.snd L A A)
    have hp : p₁ = p₂ := @Subsingleton.elim _ (hThin P A) p₁ p₂
    exact _root_.FirstOrder.Language.Quasivariety.ModelCat.congr_hom hp (x, y)
  · exact _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext fun x ↦
      (hSub B).elim (f.hom x) (g.hom x)

namespace Variety

open _root_.FirstOrder.Language.Variety

/-- `Variety.ModelCat.{u, v, w} V` is a thin category if and only if every model `A` in
`Variety.ModelCat.{u, v, w} V` has a `Subsingleton` carrier. -/
theorem isThin_modelCat_iff_forall_subsingleton {L : Language.{u, v}} (V : L.Variety) :
    Quiver.IsThin (_root_.FirstOrder.Language.Variety.ModelCat.{u, v, w} V) ↔
      ∀ A : _root_.FirstOrder.Language.Variety.ModelCat.{u, v, w} V, Subsingleton A :=
  Quasivariety.isThin_modelCat_iff_forall_subsingleton V.toQuasivariety

/-- Every model in `Variety.ModelCat.{u, v, w} V` is a `Subsingleton` if and only if
`trivialFinEquation L` belongs to the equational theory of `Mod(V.equations)` in universe `w`. -/
theorem forall_subsingleton_modelCat_iff_trivialFinEquation_mem {L : Language.{u, v}}
    (V : L.Variety) :
    (∀ A : _root_.FirstOrder.Language.Variety.ModelCat.{u, v, w} V, Subsingleton A) ↔
      trivialFinEquation L ∈ finEquationalTheory (modelsFinEquations.{u, v, w} V.equations) := by
  rw [mem_finEquationalTheory_iff]
  refine ⟨fun hSub B hB ↦ ?_, fun htriv A ↦ ?_⟩
  · rcases B with ⟨M, str⟩
    have hM : @_root_.FirstOrder.Language.Variety.Models L V M str :=
      (@models_iff_mem_modelsFinEquations L V M str).mpr hB
    exact (@satisfiesEquation_trivialFinEquation_iff L M str).mpr
      (hSub (@_root_.FirstOrder.Language.Variety.ModelCat.of L V M str hM))
  · have hmem : Bundled.mk A.carrier A.str ∈ modelsFinEquations.{u, v, w} V.equations :=
      (V.models_iff_mem_modelsFinEquations A).mp A.models_variety
    exact (satisfiesEquation_trivialFinEquation_iff A).mp (htriv _ hmem)

/-- `Variety.ModelCat.{u, v, w} V` is a thin category if and only if `trivialFinEquation L` belongs
to the equational theory of `Mod(V.equations)` in universe `w`. -/
theorem isThin_modelCat_iff_trivialFinEquation_mem {L : Language.{u, v}} (V : L.Variety) :
    Quiver.IsThin (_root_.FirstOrder.Language.Variety.ModelCat.{u, v, w} V) ↔
      trivialFinEquation L ∈ finEquationalTheory (modelsFinEquations.{u, v, w} V.equations) :=
  (isThin_modelCat_iff_forall_subsingleton V).trans
    (forall_subsingleton_modelCat_iff_trivialFinEquation_mem V)

/-- **Thinness Criterion for Equational Varieties (`TFAE` form)**: for a finitary equational
variety `V` over a first-order language `L`, the following are equivalent:
(1) `Variety.ModelCat.{u, v, w} V` is thin;
(2) every model `A : Variety.ModelCat.{u, v, w} V` is a `Subsingleton`;
(3) the trivial equation `x₀ ≈ x₁` (`trivialFinEquation L`) lies in the equational theory of `V`. -/
theorem isThin_modelCat_tfae {L : Language.{u, v}} (V : L.Variety) :
    List.TFAE [
      Quiver.IsThin (_root_.FirstOrder.Language.Variety.ModelCat.{u, v, w} V),
      ∀ A : _root_.FirstOrder.Language.Variety.ModelCat.{u, v, w} V, Subsingleton A,
      trivialFinEquation L ∈ finEquationalTheory (modelsFinEquations.{u, v, w} V.equations)
    ] := by
  tfae_have 1 ↔ 2 := isThin_modelCat_iff_forall_subsingleton V
  tfae_have 2 ↔ 3 := forall_subsingleton_modelCat_iff_trivialFinEquation_mem V
  tfae_finish

end Variety

/-! ### Variety of ternary majority algebras (`majorityVarietyObj`) -/

/-- The equational variety of ternary majority algebras over `majorityLanguage`, axiomatized by
`m(x, x, y) ≈ x`, `m(x, y, x) ≈ x`, and `m(y, x, x) ≈ x`. -/
@[expose]
def majorityVarietyObj : majorityLanguage.Variety := ⟨majorityEquations⟩

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.majorityVarietyObj`. -/
theorem majorityVarietyObj_def : majorityVarietyObj = ⟨majorityEquations⟩ := rfl

/-- Defining equation set of `majorityVarietyObj`. -/
@[simp, grind =]
theorem majorityVarietyObj_equations : majorityVarietyObj.equations = majorityEquations := rfl

/-- `Variety.ModelCat.{0, 0, u} majorityVarietyObj` is Barr-exact (and in particular regular). -/
theorem isBarrExact_majorityVarietyModelCat :
    IsBarrExact (_root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} majorityVarietyObj) :=
  _root_.FirstOrder.Language.Variety.ModelCat.isBarrExact majorityVarietyObj

/-- The model category `Variety.ModelCat.{0, 0, u} majorityVarietyObj` of ternary majority algebras
is a majority category (`IsMajorityCategory`). -/
theorem isMajorityCategory_majorityVarietyModelCat :
    IsMajorityCategory
      (_root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} majorityVarietyObj) := by
  rw [isMajorityCategory_iff]
  refine Variety.ModelCat.holdsIn_of_term ExtendedMatrix.majority
    (Term.func majOp ![Term.var 0, Term.var 1, Term.var 2]) fun A i val ↦ ?_
  have hA := A.models_variety
  rw [_root_.FirstOrder.Language.Variety.models_iff, majorityVarietyObj_equations,
    majorityEquations_def] at hA
  fin_cases i
  · have h₀ := satisfiesEquation_iff.mp (hA _ (.inl rfl)) val
    exact (congrArg (Structure.funMap majOp) (funext fun j ↦ by fin_cases j <;> rfl)).trans h₀
  · have h₁ := satisfiesEquation_iff.mp (hA _ (.inr (.inl rfl))) val
    exact (congrArg (Structure.funMap majOp) (funext fun j ↦ by fin_cases j <;> rfl)).trans h₁
  · have h₂ := satisfiesEquation_iff.mp (hA _ (.inr (.inr rfl))) val
    exact (congrArg (Structure.funMap majOp) (funext fun j ↦ by fin_cases j <;> rfl)).trans h₂

private lemma uliftBoolMaj_models_majorityVarietyObj :
    majorityVarietyObj.Models (ULift.{u} BoolMaj) := by
  rw [_root_.FirstOrder.Language.Variety.models_iff_mem_modelsFinEquations,
    majorityVarietyObj_equations, ← majorityVariety_def]
  exact uliftBoolMaj_mem_majorityVariety.{u}

private lemma bool_maj_or_true :
    ∀ a₀ b₀ a₁ b₁ a₂ b₂ : Bool,
      (a₀ = true ∨ b₀ = true) →
      (a₁ = true ∨ b₁ = true) →
      (a₂ = true ∨ b₂ = true) →
      (((a₀ && a₁) || (a₁ && a₂) || (a₂ && a₀)) = true ∨
        ((b₀ && b₁) || (b₁ && b₂) || (b₂ && b₀)) = true) := by
  decide

private def constBoolMajHom (b : Bool) :
    PUnit.{u + 1} →[majorityLanguage] ULift.{u} BoolMaj where
  toFun _ := ULift.up ⟨b⟩
  map_fun' {n} op _ := match n, op with
    | 3, PUnit.unit => ULift.ext (BoolMaj.ext (by cases b <;> rfl))
  map_rel' {_} rel _ _ := Empty.elim rel

/-- The model category `Variety.ModelCat.{0, 0, u} majorityVarietyObj` is not a Mal'tsev category:
on the two-element majority algebra `ULift.{u} BoolMaj`, the binary subalgebra
`{(false, true), (true, true), (true, false)}` is closed under Boolean majority yet omits
`(false, false)`. -/
theorem not_isMaltsevCategory_majorityVarietyModelCat :
    ¬ IsMaltsevCategory
      (_root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} majorityVarietyObj) := by
  rw [isMaltsevCategory_iff]
  intro hMal
  let V := majorityVarietyObj
  let B : _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} V :=
    _root_.FirstOrder.Language.Variety.ModelCat.of V (ULift.{u} BoolMaj)
      uliftBoolMaj_models_majorityVarietyObj.{u}
  let P : _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} V :=
    _root_.FirstOrder.Language.Quasivariety.ModelCat.of V.toQuasivariety (B × B)
      (B.models.prod B.models)
  let X : Fin 2 → _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} V := fun _ ↦ B
  let proj : ∀ i : Fin 2, P ⟶ X i := fun i ↦ match i with
    | 0 => _root_.FirstOrder.Language.Quasivariety.ModelCat.ofHom
      (Language.Hom.fst majorityLanguage B B)
    | 1 => _root_.FirstOrder.Language.Quasivariety.ModelCat.ofHom
      (Language.Hom.snd majorityLanguage B B)
  let c : Fan X := Fan.mk P proj
  have hc : IsLimit c := Fan.IsLimit.mk c
    (fun s ↦ _root_.FirstOrder.Language.Quasivariety.ModelCat.ofHom
      ((s.proj 0).hom.prod (s.proj 1).hom))
    (fun s i ↦ by
      fin_cases i <;> exact _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
    (fun _ _ hm ↦ _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext fun a ↦
      Prod.ext (_root_.FirstOrder.Language.Quasivariety.ModelCat.congr_hom (hm 0) a)
        (_root_.FirstOrder.Language.Quasivariety.ModelCat.congr_hom (hm 1) a))
  let RSub : majorityLanguage.Substructure (B × B) :=
    { carrier := {p : B × B | p.1.down.toBool = true ∨ p.2.down.toBool = true}
      fun_mem := fun {n} op x hx ↦ match n, op with
        | 3, PUnit.unit => bool_maj_or_true _ _ _ _ _ _ (hx 0) (hx 1) (hx 2) }
  let R : _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} V :=
    _root_.FirstOrder.Language.Quasivariety.ModelCat.of V.toQuasivariety RSub
      (P.models.substructure RSub)
  let r : R ⟶ P := _root_.FirstOrder.Language.Quasivariety.ModelCat.ofHom RSub.subtype.toHom
  have hr_mono : Mono r :=
    (Quasivariety.ModelCat.mono_iff_injective r).mpr RSub.subtype.injective
  let S : _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} V :=
    _root_.FirstOrder.Language.Quasivariety.ModelCat.punitObj V.toQuasivariety
  let c₀ : S ⟶ B := _root_.FirstOrder.Language.Quasivariety.ModelCat.ofHom (constBoolMajHom false)
  let c₁ : S ⟶ B := _root_.FirstOrder.Language.Quasivariety.ModelCat.ofHom (constBoolMajHom true)
  let f : ∀ i : Fin 2, Fin 2 → (S ⟶ X i) := fun _ v ↦ match v with | 0 => c₀ | 1 => c₁
  let mkPair (b₁ b₂ : Bool) : S ⟶ P :=
    _root_.FirstOrder.Language.Quasivariety.ModelCat.ofHom
      ((constBoolMajHom b₁).prod (constBoolMajHom b₂))
  let mkLift (b₁ b₂ : Bool) (hb : b₁ = true ∨ b₂ = true) : S ⟶ R :=
    _root_.FirstOrder.Language.Quasivariety.ModelCat.ofHom
      (((constBoolMajHom b₁).prod (constBoolMajHom b₂)).codRestrict RSub fun _ ↦ hb)
  let leftHom : Fin 3 → (S ⟶ P) := ![mkPair false true, mkPair true true, mkPair true false]
  have hleft (j : Fin 3) : FactorsThrough (leftHom j) r := by
    fin_cases j
    · exact ⟨mkLift false true (.inr rfl),
        _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext fun _ ↦ rfl⟩
    · exact ⟨mkLift true true (.inl rfl),
        _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext fun _ ↦ rfl⟩
    · exact ⟨mkLift true false (.inl rfl),
        _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext fun _ ↦ rfl⟩
  have hout := hMal.factorsThrough_of_isLimit hc r f (leftHom := leftHom)
    (rightHom := mkPair false false)
    (fun j i ↦ by
      fin_cases i <;> fin_cases j <;>
        exact _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
    (fun i ↦ by
      fin_cases i <;>
        exact _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
    hleft
  obtain ⟨u, hu⟩ := (factorsThrough_iff _ _).mp hout
  have hunit : (u.hom PUnit.unit).val = (ULift.up ⟨false⟩, ULift.up ⟨false⟩) :=
    _root_.FirstOrder.Language.Quasivariety.ModelCat.congr_hom hu PUnit.unit
  have hmem : (u.hom PUnit.unit).val.1.down.toBool = true ∨
      (u.hom PUnit.unit).val.2.down.toBool = true := (u.hom PUnit.unit).property
  rw [hunit] at hmem
  rcases hmem with h | h <;> cases h

/-- The model category `Variety.ModelCat.{0, 0, u} majorityVarietyObj` is not thin. -/
theorem not_isThin_majorityVarietyModelCat :
    ¬ Quiver.IsThin (_root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} majorityVarietyObj) := by
  rw [Variety.isThin_modelCat_iff_forall_subsingleton]
  intro hSub
  let B : _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} majorityVarietyObj :=
    _root_.FirstOrder.Language.Variety.ModelCat.of majorityVarietyObj (ULift.{u} BoolMaj)
      uliftBoolMaj_models_majorityVarietyObj.{u}
  have heq := (hSub B).elim (ULift.up ⟨false⟩) (ULift.up ⟨true⟩)
  exact Bool.false_ne_true (congrArg (fun x : ULift.{u} BoolMaj ↦ x.down.toBool) heq)

end FirstOrder.Language

namespace CategoryTheory

/-- Separation witness in `Mcreg`: there exists a non-thin regular majority category in universe
`u` that is not a Mal'tsev category (`Maj ⇏_reg Mal`). -/
theorem exists_regular_isMajorityCategory_not_isMaltsevCategory :
    ∃ (C : Type (u + 1)) (_ : LargeCategory.{u} C) (_ : _root_.CategoryTheory.Regular C),
      IsMajorityCategory C ∧ ¬ IsMaltsevCategory C ∧ ¬ Quiver.IsThin C :=
  ⟨_root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u}
      FirstOrder.Language.majorityVarietyObj,
    inferInstance, inferInstance,
    FirstOrder.Language.isMajorityCategory_majorityVarietyModelCat,
    FirstOrder.Language.not_isMaltsevCategory_majorityVarietyModelCat,
    FirstOrder.Language.not_isThin_majorityVarietyModelCat⟩

private lemma holdsIn_majorityVarietyModelCat_of_forall_twoRow_isAntiTrivial
    {n m k : ℕ} (M : ExtendedMatrix n m k) (hn : 0 < n)
    (hanti : ∀ i j : Fin n, (M.twoRow i j).IsAntiTrivial.{u}) :
    M.HoldsIn (_root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u}
      FirstOrder.Language.majorityVarietyObj) := by
  classical
  rw [ExtendedMatrix.holdsIn_iff]
  intro X R r _ S f hr
  have hcol : ∀ (s : S) (l : Fin m), ∃ a : R, r.hom a = (M.interpLeftCol f l).hom s := fun s l ↦ by
    obtain ⟨g, hg⟩ := hr l
    exact ⟨g.hom s, _root_.FirstOrder.Language.Quasivariety.ModelCat.congr_hom hg s⟩
  have hcoord : ∀ (s : S) (p : ℕ) (J : Finset (Fin n)),
      J.card = p → 2 ≤ p → ∃ a : R, ∀ i ∈ J,
        (Pi.π X i).hom (r.hom a) = (M.interpRightCol f ≫ Pi.π X i).hom s := by
    intro s p
    induction p with
    | zero => intro _ _ hp; omega
    | succ p ih =>
      intro J hcard hp2
      rcases Nat.eq_or_lt_of_le hp2 with h2 | hgt
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (hcard.trans h2.symm)
        obtain ⟨l, hl⟩ :=
          (ExtendedMatrix.isAntiTrivial_iff_hasRightColInLeft.{u} (M.twoRow i j)).mp (hanti i j)
        obtain ⟨a, ha⟩ := hcol s l
        refine ⟨a, fun t ht ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · have hl0 := hl 0
          simp only [ExtendedMatrix.twoRow_left_zero, ExtendedMatrix.twoRow_right_zero] at hl0
          rw [ha]
          have hπ := _root_.FirstOrder.Language.Quasivariety.ModelCat.congr_hom
            (M.interpLeftCol_π f l t) s
          have hπR := _root_.FirstOrder.Language.Quasivariety.ModelCat.congr_hom
            (M.interpRightCol_π f t) s
          change (Pi.π X t).hom ((M.interpLeftCol f l).hom s) =
            (f t (M.left t l)).hom s at hπ
          change (Pi.π X t).hom ((M.interpRightCol f).hom s) =
            (f t (M.right t)).hom s at hπR
          change (Pi.π X t).hom ((M.interpLeftCol f l).hom s) =
            (Pi.π X t).hom ((M.interpRightCol f).hom s)
          rw [hπ, hπR, hl0]
        · rw [Finset.mem_singleton] at ht'; subst ht'
          have hl1 := hl 1
          simp only [ExtendedMatrix.twoRow_left_one, ExtendedMatrix.twoRow_right_one] at hl1
          rw [ha]
          have hπ := _root_.FirstOrder.Language.Quasivariety.ModelCat.congr_hom
            (M.interpLeftCol_π f l t) s
          have hπR := _root_.FirstOrder.Language.Quasivariety.ModelCat.congr_hom
            (M.interpRightCol_π f t) s
          change (Pi.π X t).hom ((M.interpLeftCol f l).hom s) =
            (f t (M.left t l)).hom s at hπ
          change (Pi.π X t).hom ((M.interpRightCol f).hom s) =
            (f t (M.right t)).hom s at hπR
          change (Pi.π X t).hom ((M.interpLeftCol f l).hom s) =
            (Pi.π X t).hom ((M.interpRightCol f).hom s)
          rw [hπ, hπR, hl1]
      · obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h₁₂, h₁₃, h₂₃⟩ :
            ∃ i₁ ∈ J, ∃ i₂ ∈ J, ∃ i₃ ∈ J, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
          have hJ0 : 0 < J.card := by omega
          obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hJ0
          have hJ1 : 2 ≤ (J.erase i₁).card := by
            rw [Finset.card_erase_of_mem hi₁]; omega
          have hJ1pos : 0 < (J.erase i₁).card := by omega
          obtain ⟨i₂, hi₂'⟩ := Finset.card_pos.mp hJ1pos
          have hJ12 : 1 ≤ ((J.erase i₁).erase i₂).card := by
            rw [Finset.card_erase_of_mem hi₂']; omega
          have hJ12pos : 0 < ((J.erase i₁).erase i₂).card := by omega
          obtain ⟨i₃, hi₃'⟩ := Finset.card_pos.mp hJ12pos
          refine ⟨i₁, hi₁, i₂, (Finset.mem_erase.mp hi₂').2, i₃,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hi₃').2).2,
            (Finset.mem_erase.mp hi₂').1.symm,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hi₃').2).1.symm,
            (Finset.mem_erase.mp hi₃').1.symm⟩
        have hp_ge2 : 2 ≤ p := by omega
        obtain ⟨a₁, ha₁⟩ := ih (J.erase i₁) (by rw [Finset.card_erase_of_mem hi₁, hcard]; omega)
          hp_ge2
        obtain ⟨a₂, ha₂⟩ := ih (J.erase i₂) (by rw [Finset.card_erase_of_mem hi₂, hcard]; omega)
          hp_ge2
        obtain ⟨a₃, ha₃⟩ := ih (J.erase i₃) (by rw [Finset.card_erase_of_mem hi₃, hcard]; omega)
          hp_ge2
        refine ⟨FirstOrder.Language.Structure.funMap FirstOrder.Language.majOp ![a₁, a₂, a₃],
          fun t ht ↦ ?_⟩
        let πr := (r ≫ Pi.π X t).hom
        have hπr : πr (FirstOrder.Language.Structure.funMap FirstOrder.Language.majOp
            ![a₁, a₂, a₃]) =
            FirstOrder.Language.Structure.funMap FirstOrder.Language.majOp
              ![πr a₁, πr a₂, πr a₃] := by
          rw [πr.map_fun]
          exact congrArg (FirstOrder.Language.Structure.funMap FirstOrder.Language.majOp)
            (funext fun k ↦ by fin_cases k <;> rfl)
        change πr (FirstOrder.Language.Structure.funMap FirstOrder.Language.majOp ![a₁, a₂, a₃]) =
          (M.interpRightCol f ≫ Pi.π X t).hom s
        rw [hπr]
        have hA := (X t).models_variety
        rw [_root_.FirstOrder.Language.Variety.models_iff,
          FirstOrder.Language.majorityVarietyObj_equations,
          FirstOrder.Language.majorityEquations_def] at hA
        let tgt := (M.interpRightCol f ≫ Pi.π X t).hom s
        by_cases ht1 : t = i₁
        · subst ht1
          have hb₂ : πr a₂ = tgt := ha₂ t (Finset.mem_erase.mpr ⟨h₁₂, ht⟩)
          have hb₃ : πr a₃ = tgt := ha₃ t (Finset.mem_erase.mpr ⟨h₁₃, ht⟩)
          rw [hb₂, hb₃]
          have heq := FirstOrder.Language.satisfiesEquation_iff.mp (hA _ (.inr (.inr rfl)))
            ![tgt, πr a₁]
          exact (congrArg (FirstOrder.Language.Structure.funMap FirstOrder.Language.majOp)
            (funext fun k ↦ by fin_cases k <;> rfl)).trans heq
        · by_cases ht2 : t = i₂
          · subst ht2
            have hb₁ : πr a₁ = tgt := ha₁ t (Finset.mem_erase.mpr ⟨h₁₂.symm, ht⟩)
            have hb₃ : πr a₃ = tgt := ha₃ t (Finset.mem_erase.mpr ⟨h₂₃, ht⟩)
            rw [hb₁, hb₃]
            have heq := FirstOrder.Language.satisfiesEquation_iff.mp (hA _ (.inr (.inl rfl)))
              ![tgt, πr a₂]
            exact (congrArg (FirstOrder.Language.Structure.funMap FirstOrder.Language.majOp)
              (funext fun k ↦ by fin_cases k <;> rfl)).trans heq
          · have hb₁ : πr a₁ = tgt := ha₁ t (Finset.mem_erase.mpr ⟨ht1, ht⟩)
            have hb₂ : πr a₂ = tgt := ha₂ t (Finset.mem_erase.mpr ⟨ht2, ht⟩)
            rw [hb₁, hb₂]
            have heq := FirstOrder.Language.satisfiesEquation_iff.mp (hA _ (.inl rfl))
              ![tgt, πr a₃]
            exact (congrArg (FirstOrder.Language.Structure.funMap FirstOrder.Language.majOp)
              (funext fun k ↦ by fin_cases k <;> rfl)).trans heq
  have hex : ∀ s : S, ∃ a : R, r.hom a = (M.interpRightCol f).hom s := fun s ↦ by
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · omega
    · obtain ⟨l, hl⟩ :=
        (ExtendedMatrix.isAntiTrivial_iff_hasRightColInLeft.{u} (M.twoRow 0 0)).mp (hanti 0 0)
      obtain ⟨a, ha⟩ := hcol s l
      refine ⟨a, FirstOrder.Language.Quasivariety.ModelCat.pi_elem_ext fun i ↦ ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hl0 := hl 0
      simp only [ExtendedMatrix.twoRow_left_zero, ExtendedMatrix.twoRow_right_zero] at hl0
      rw [ha]
      have hπ := _root_.FirstOrder.Language.Quasivariety.ModelCat.congr_hom
        (M.interpLeftCol_π f l 0) s
      have hπR := _root_.FirstOrder.Language.Quasivariety.ModelCat.congr_hom
        (M.interpRightCol_π f 0) s
      change (Pi.π X 0).hom ((M.interpLeftCol f l).hom s) = (f 0 (M.left 0 l)).hom s at hπ
      change (Pi.π X 0).hom ((M.interpRightCol f).hom s) = (f 0 (M.right 0)).hom s at hπR
      change (Pi.π X 0).hom ((M.interpLeftCol f l).hom s) =
        (Pi.π X 0).hom ((M.interpRightCol f).hom s)
      rw [hπ, hπR, hl0]
    · obtain ⟨a, ha⟩ := hcoord s n Finset.univ (by simp) hn2
      refine ⟨a, FirstOrder.Language.Quasivariety.ModelCat.pi_elem_ext fun i ↦ ?_⟩
      have hπ := ha i (Finset.mem_univ i)
      exact hπ
  choose uFun hru using hex
  have hinj : Function.Injective r.hom :=
    (FirstOrder.Language.Quasivariety.ModelCat.mono_iff_injective r).mp inferInstance
  let uHom : S →[FirstOrder.Language.majorityLanguage] R :=
    { toFun := uFun
      map_fun' := fun {_} op x ↦ hinj <| by
        rw [hru, (M.interpRightCol f).hom.map_fun, r.hom.map_fun]
        exact congrArg (FirstOrder.Language.Structure.funMap op)
          (funext fun l ↦ (hru (x l)).symm)
      map_rel' := fun {_} rel _ _ ↦ isEmptyElim rel }
  exact (factorsThrough_iff _ _).mpr
    ⟨_root_.FirstOrder.Language.Quasivariety.ModelCat.ofHom uHom,
      _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext hru⟩

/-- Hoefnagel–Jacqmin characterization of `¬ M.ImpliesLex.{u} ExtendedMatrix.maltsev`:
a matrix `M : ExtendedMatrix n m k` with `0 < n` fails to `lex`-imply the Mal'tsev matrix
`ExtendedMatrix.maltsev` if and only if every two-row selection `M.twoRow i j` is anti-trivial. -/
theorem ExtendedMatrix.not_impliesLex_maltsev_iff_forall_twoRow_isAntiTrivial
    {n m k : ℕ} (hn : 0 < n) (M : ExtendedMatrix n m k) :
    ¬ M.ImpliesLex.{u} ExtendedMatrix.maltsev ↔
      ∀ i j : Fin n, (M.twoRow i j).IsAntiTrivial.{u} := by
  refine ⟨fun hnot i j ↦ ?_, fun hanti hImp ↦ ?_⟩
  · have hM_nontriv : ¬ M.IsTrivial.{u} := fun hTriv ↦
      hnot fun C _ _ hC ↦
        let _ : Quiver.IsThin C := hTriv.isThin C hC
        ExtendedMatrix.holdsIn_of_isThin ExtendedMatrix.maltsev (by decide) C
    have htwo_nontriv : ¬ (M.twoRow i j).IsTrivial.{u} :=
      ExtendedMatrix.not_isTrivial_twoRow hM_nontriv i j
    rcases (M.twoRow i j).twoRow_trichotomy.{u} with hTriv | hAnti | hEquiv
    · exact False.elim (htwo_nontriv hTriv)
    · exact hAnti
    · exact False.elim <| hnot fun C _ _ hC ↦ hEquiv.1 C (hC.twoRow i j)
  · exact FirstOrder.Language.not_isMaltsevCategory_majorityVarietyModelCat.{u}
      ((isMaltsevCategory_iff _).mpr
        (hImp (_root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u}
          FirstOrder.Language.majorityVarietyObj)
          (holdsIn_majorityVarietyModelCat_of_forall_twoRow_isAntiTrivial M hn hanti)))

/-- Bundled `RelMatrix` version of
`ExtendedMatrix.not_impliesLex_maltsev_iff_forall_twoRow_isAntiTrivial`. -/
theorem RelMatrix.not_impliesLex_maltsev_iff_forall_twoRow_isAntiTrivial (M : RelMatrix) :
    ¬ M.ImpliesLex.{u} RelMatrix.maltsev ↔
      ∀ i j : Fin M.rows, (M.twoRow i j).IsAntiTrivial.{u} :=
  M.matrix.not_impliesLex_maltsev_iff_forall_twoRow_isAntiTrivial.{u} M.rows_pos

end CategoryTheory

/-! ### Equational variety of Boolean rings (`booleanRingVariety`) and Pixley arithmeticality -/

namespace FirstOrder.Language

open _root_.FirstOrder.Language

/-- The finitary equational variety of Boolean rings (`x * x ≈ x`) over `Language.ring`. -/
@[expose]
def booleanRingVariety : Language.ring.Variety := ⟨booleanRingFinEquations⟩

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.booleanRingVariety`. -/
theorem booleanRingVariety_def : booleanRingVariety = ⟨booleanRingFinEquations⟩ := rfl

/-- Defining equation set of `booleanRingVariety`. -/
@[simp, grind =]
theorem booleanRingVariety_equations :
    booleanRingVariety.equations = booleanRingFinEquations := rfl

/-- A `Language.ring`-structure `R` models `booleanRingVariety` if and only if `R` carries a
`BooleanRing` instance whose induced `compatibleRingOfRing` structure coincides with `R`'s
`Language.ring.Structure`. -/
theorem booleanRingVariety_models_iff {R : Type w} [str : Language.ring.Structure R] :
    booleanRingVariety.Models R ↔
      ∃ inst : BooleanRing R,
        (@_root_.FirstOrder.Ring.compatibleRingOfRing R
          inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = str := by
  refine ⟨fun hR ↦ ?_, fun ⟨inst, hstr⟩ ↦ ?_⟩
  · have hmem : Bundled.mk R str ∈ booleanRingClass.{w} := by
      rw [booleanRingClass_def, ← booleanRingVariety_equations]
      exact (booleanRingVariety.models_iff_mem_modelsFinEquations R).mp hR
    obtain ⟨instR, hstr⟩ := mem_ringClass_iff.mp (booleanRingClass_subset_ringClass hmem)
    change Ring R at instR
    change (@_root_.FirstOrder.Ring.compatibleRingOfRing R
      instR.toAdd instR.toMul instR.toNeg instR.toOne instR.toZero).toStructure = str at hstr
    subst hstr
    let _ : Ring R := instR
    let _ : _root_.FirstOrder.Ring.CompatibleRing R := _root_.FirstOrder.Ring.compatibleRingOfRing R
    have hid : ∀ x : R, IsIdempotentElem x := fun x ↦ by
      rw [_root_.FirstOrder.Language.Variety.models_iff, booleanRingVariety_equations,
        booleanRingFinEquations_def] at hR
      have hsat := hR ringIdempotentFinEquation (Set.mem_insert _ _)
      change x * x = x
      simpa [ringIdempotentFinEquation_def] using satisfiesEquation_iff.mp hsat ![x]
    exact ⟨{ instR with isIdempotentElem := hid }, rfl⟩
  · subst hstr
    let _ : BooleanRing R := inst
    let _ : _root_.FirstOrder.Ring.CompatibleRing R := _root_.FirstOrder.Ring.compatibleRingOfRing R
    rw [_root_.FirstOrder.Language.Variety.models_iff, booleanRingVariety_equations,
      booleanRingFinEquations_def]
    rintro e (rfl | he)
    · rw [ringIdempotentFinEquation_def, satisfiesEquation_iff]
      intro v
      simpa using BooleanRing.mul_self (v 0)
    · have hring : Bundled.mk R (_root_.FirstOrder.Ring.compatibleRingOfRing R).toStructure ∈
          ringClass.{w} := mem_ringClass_iff.mpr ⟨inst.toRing, rfl⟩
      rw [ringClass_def, mem_modelsFinEquations_iff] at hring
      exact hring e he

/-- The ternary Pixley ring term $p(x_0, x_1, x_2) = x_0 + x_1 + x_2 + (x_0 + x_1)(x_1 + x_2)$
in `Language.ring`. -/
@[expose]
def pixleyRingTerm : Language.ring.Term (Fin 3) :=
  Term.var 0 + Term.var 1 + Term.var 2 + (Term.var 0 + Term.var 1) * (Term.var 1 + Term.var 2)

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.pixleyRingTerm`. -/
theorem pixleyRingTerm_def :
    pixleyRingTerm =
      Term.var 0 + Term.var 1 + Term.var 2 +
        (Term.var 0 + Term.var 1) * (Term.var 1 + Term.var 2) := rfl

private lemma booleanRing_pixley_fst {R : Type w} [BooleanRing R] (a b : R) :
    a + b + b + (a + b) * (b + b) = a := by
  rw [add_assoc a b b, BooleanRing.add_self b, add_zero, mul_zero, add_zero]

private lemma booleanRing_pixley_trd {R : Type w} [BooleanRing R] (b c : R) :
    b + b + c + (b + b) * (b + c) = c := by
  rw [BooleanRing.add_self b, zero_add, zero_mul, add_zero]

private lemma booleanRing_pixley_mid {R : Type w} [BooleanRing R] (a b : R) :
    a + b + a + (a + b) * (b + a) = a := by
  rw [add_comm b a, BooleanRing.mul_self (a + b)]
  have hring : a + b + a + (a + b) = a + (a + a) + (b + b) := by ring
  rw [hring, BooleanRing.add_self a, BooleanRing.add_self b, add_zero, add_zero]

/-- The model category `Variety.ModelCat.{0, 0, u} booleanRingVariety` of Boolean rings is an
arithmetical category, witnessed by `pixleyRingTerm`. -/
theorem isArithmeticalCategory_booleanRingVarietyModelCat :
    IsArithmeticalCategory
      (_root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} booleanRingVariety) := by
  rw [isArithmeticalCategory_iff_holdsIn]
  refine Variety.ModelCat.holdsIn_of_term ExtendedMatrix.arithmetical pixleyRingTerm
    fun A i val ↦ ?_
  rcases A with ⟨R, hmod⟩
  rename_i str
  have hV : @_root_.FirstOrder.Language.Variety.Models Language.ring booleanRingVariety R str :=
    (booleanRingVariety.toQuasivariety_models_iff R).mp hmod
  obtain ⟨instB, hstr⟩ := (@booleanRingVariety_models_iff R str).mp hV
  subst hstr
  let _ : BooleanRing R := instB
  let _ : _root_.FirstOrder.Ring.CompatibleRing R := _root_.FirstOrder.Ring.compatibleRingOfRing R
  fin_cases i
  · simpa [pixleyRingTerm_def] using booleanRing_pixley_fst (val 0) (val 1)
  · simpa [pixleyRingTerm_def] using booleanRing_pixley_trd (val 1) (val 0)
  · simpa [pixleyRingTerm_def] using booleanRing_pixley_mid (val 0) (val 1)

/-- The model category `Variety.ModelCat.{0, 0, u} booleanRingVariety` is not thin. -/
theorem not_isThin_booleanRingVarietyModelCat :
    ¬ Quiver.IsThin (_root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} booleanRingVariety) := by
  rw [Variety.isThin_modelCat_iff_forall_subsingleton]
  intro hSub
  have hmem := uliftZMod2Bundled_mem_booleanRingClass.{u}
  rw [booleanRingClass_def, ← booleanRingVariety_equations] at hmem
  let Z : _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} booleanRingVariety :=
    @_root_.FirstOrder.Language.Variety.ModelCat.of Language.ring booleanRingVariety
      uliftZMod2Bundled.{u}.α uliftZMod2Bundled.{u}.str
      ((@_root_.FirstOrder.Language.Variety.models_iff_mem_modelsFinEquations Language.ring
        booleanRingVariety uliftZMod2Bundled.{u}.α uliftZMod2Bundled.{u}.str).mpr hmem)
  obtain ⟨x, y, hxy⟩ := uliftZMod2Bundled_nontrivial.{u}
  exact hxy ((hSub Z).elim x y)

end FirstOrder.Language

/-! ### Equivalences of `BoolRing.{u}` and `BoolAlg.{u}` with `booleanRingVariety` -/

namespace FirstOrder.Ring

open _root_.FirstOrder.Ring

/-- Bijection between `Language.ring`-homomorphisms and ring homomorphisms `R →+* S` on compatible
ring structures. -/
@[expose]
def languageHomEquivRingHom {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] :
    (R →[Language.ring] S) ≃ (R →+* S) where
  toFun f :=
    { toFun := f
      map_one' := by simpa using f.map_fun oneFunc ![]
      map_mul' := fun x y ↦ by simpa using f.map_fun mulFunc ![x, y]
      map_zero' := by simpa using f.map_fun zeroFunc ![]
      map_add' := fun x y ↦ by simpa using f.map_fun addFunc ![x, y] }
  invFun f :=
    { toFun := f
      map_fun' := fun {_} op x ↦ by cases op <;> simp
      map_rel' := fun {_} r ↦ by cases r }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Evaluation of `PaperLib.FirstOrder.Ring.languageHomEquivRingHom` on elements. -/
@[simp, grind =]
theorem languageHomEquivRingHom_apply {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] (f : R →[Language.ring] S) (x : R) :
    languageHomEquivRingHom f x = f x := rfl

/-- Evaluation of `PaperLib.FirstOrder.Ring.languageHomEquivRingHom.symm` on elements. -/
@[simp, grind =]
theorem languageHomEquivRingHom_symm_apply {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] (f : R →+* S) (x : R) :
    languageHomEquivRingHom.symm f x = f x := rfl

end FirstOrder.Ring

namespace BoolRing

open _root_.FirstOrder.Language FirstOrder.Language

/-- Every `BooleanRing` equipped with `ringStructureOfRing` models `booleanRingVariety`. -/
theorem models_booleanRingVariety (R : Type u) [BooleanRing R] :
    @_root_.FirstOrder.Language.Variety.Models Language.ring booleanRingVariety R
      (ringStructureOfRing R) := by
  rw [@booleanRingVariety_models_iff R (ringStructureOfRing R), ringStructureOfRing_def]
  exact ⟨inferInstance, rfl⟩

/-- Canonical functor sending a bundled `BoolRing` to `Variety.ModelCat.{0, 0, u}
booleanRingVariety` with the same underlying carrier and underlying maps. -/
@[expose]
def toBooleanRingVariety :
    BoolRing.{u} ⥤ _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} booleanRingVariety where
  obj R := @_root_.FirstOrder.Language.Variety.ModelCat.of Language.ring booleanRingVariety R
    (ringStructureOfRing R) (models_booleanRingVariety R)
  map {R S} f :=
    let _ : _root_.FirstOrder.Ring.CompatibleRing R := _root_.FirstOrder.Ring.compatibleRingOfRing R
    let _ : _root_.FirstOrder.Ring.CompatibleRing S := _root_.FirstOrder.Ring.compatibleRingOfRing S
    _root_.FirstOrder.Language.Quasivariety.ModelCat.ofHom
      (FirstOrder.Ring.languageHomEquivRingHom.symm f.hom)
  map_id _ := _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
  map_comp _ _ := _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext fun _ ↦ rfl

/-- Underlying carrier of `PaperLib.BoolRing.toBooleanRingVariety.obj R`. -/
@[grind =]
theorem toBooleanRingVariety_obj_carrier (R : BoolRing.{u}) :
    (toBooleanRingVariety.obj R : Type u) = R := rfl

/-- Underlying action of `PaperLib.BoolRing.toBooleanRingVariety.map f` on elements. -/
@[simp, grind =]
theorem toBooleanRingVariety_map_apply {R S : BoolRing.{u}} (f : R ⟶ S) (x : R) :
    (toBooleanRingVariety.map f).hom x = f.hom x := rfl

section InverseFunctor

attribute [local instance] _root_.FirstOrder.Ring.addOfRingStructure
  _root_.FirstOrder.Ring.mulOfRingStructure _root_.FirstOrder.Ring.negOfRingStructure
  _root_.FirstOrder.Ring.zeroOfRingStructure _root_.FirstOrder.Ring.oneOfRingStructure
  _root_.FirstOrder.Ring.compatibleRingOfRingStructure

/-- Every model in `Variety.ModelCat.{0, 0, u} booleanRingVariety` satisfies all eight minimal
associative unital ring axioms (`RingEquationalAxiom`). -/
theorem satisfies_ringEquationalAxiom_of_model
    (A : _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} booleanRingVariety)
    (ax : RingEquationalAxiom) :
    SatisfiesEquation A (ax.toFinEquation).2.1 (ax.toFinEquation).2.2 := by
  have hA := A.models_variety
  rw [_root_.FirstOrder.Language.Variety.models_iff, booleanRingVariety_equations,
    booleanRingFinEquations_def] at hA
  refine hA ax.toFinEquation (Set.mem_insert_of_mem _ ?_)
  rw [ringFinEquations_def]
  exact ⟨ax, rfl⟩

/-- Canonical `BooleanRing` instance induced on a model `A` of `booleanRingVariety` by its
`Language.ring`-operations. -/
@[expose, instance_reducible]
def booleanRingOfModel
    (A : _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} booleanRingVariety) :
    BooleanRing A :=
  { Ring.ofMinimalAxioms
      (fun a b c ↦ by
        have h := satisfiesEquation_iff.mp
          (satisfies_ringEquationalAxiom_of_model A .addAssoc) ![a, b, c]
        change ((Term.var 0 + Term.var 1) + Term.var 2 :
            Language.ring.Term (Fin 3)).realize ![a, b, c] =
          (Term.var 0 + (Term.var 1 + Term.var 2) :
            Language.ring.Term (Fin 3)).realize ![a, b, c] at h
        simpa using h)
      (fun a ↦ by
        have h := satisfiesEquation_iff.mp
          (satisfies_ringEquationalAxiom_of_model A .zeroAdd) ![a]
        change (0 + Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] =
          (Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] at h
        simpa using h)
      (fun a ↦ by
        have h := satisfiesEquation_iff.mp
          (satisfies_ringEquationalAxiom_of_model A .negAddCancel) ![a]
        change (-Term.var 0 + Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] =
          (0 : Language.ring.Term (Fin 1)).realize ![a] at h
        simpa using h)
      (fun a b c ↦ by
        have h := satisfiesEquation_iff.mp
          (satisfies_ringEquationalAxiom_of_model A .mulAssoc) ![a, b, c]
        change ((Term.var 0 * Term.var 1) * Term.var 2 :
            Language.ring.Term (Fin 3)).realize ![a, b, c] =
          (Term.var 0 * (Term.var 1 * Term.var 2) :
            Language.ring.Term (Fin 3)).realize ![a, b, c] at h
        simpa using h)
      (fun a ↦ by
        have h := satisfiesEquation_iff.mp
          (satisfies_ringEquationalAxiom_of_model A .oneMul) ![a]
        change (1 * Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] =
          (Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] at h
        simpa using h)
      (fun a ↦ by
        have h := satisfiesEquation_iff.mp
          (satisfies_ringEquationalAxiom_of_model A .mulOne) ![a]
        change (Term.var 0 * 1 : Language.ring.Term (Fin 1)).realize ![a] =
          (Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] at h
        simpa using h)
      (fun a b c ↦ by
        have h := satisfiesEquation_iff.mp
          (satisfies_ringEquationalAxiom_of_model A .leftDistrib) ![a, b, c]
        change (Term.var 0 * (Term.var 1 + Term.var 2) :
            Language.ring.Term (Fin 3)).realize ![a, b, c] =
          (Term.var 0 * Term.var 1 + Term.var 0 * Term.var 2 :
            Language.ring.Term (Fin 3)).realize ![a, b, c] at h
        simpa using h)
      (fun a b c ↦ by
        have h := satisfiesEquation_iff.mp
          (satisfies_ringEquationalAxiom_of_model A .rightDistrib) ![a, b, c]
        change ((Term.var 0 + Term.var 1) * Term.var 2 :
            Language.ring.Term (Fin 3)).realize ![a, b, c] =
          (Term.var 0 * Term.var 2 + Term.var 1 * Term.var 2 :
            Language.ring.Term (Fin 3)).realize ![a, b, c] at h
        simpa using h)
    with
    isIdempotentElem := fun a ↦ by
      have hA := A.models_variety
      rw [_root_.FirstOrder.Language.Variety.models_iff, booleanRingVariety_equations,
        booleanRingFinEquations_def] at hA
      have hid := satisfiesEquation_iff.mp (hA ringIdempotentFinEquation (Set.mem_insert _ _)) ![a]
      change a * a = a
      simpa [ringIdempotentFinEquation_def] using hid }

/-- Canonical functor sending a model in `Variety.ModelCat.{0, 0, u} booleanRingVariety` to
`BoolRing.{u}` with the same underlying carrier and underlying maps. -/
@[expose]
def fromBooleanRingVariety :
    _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} booleanRingVariety ⥤ BoolRing.{u} where
  obj A := @BoolRing.of A (booleanRingOfModel A)
  map {A B} f :=
    let instA : BooleanRing A := booleanRingOfModel A
    let instB : BooleanRing B := booleanRingOfModel B
    @BoolRing.ofHom A B instA instB (@FirstOrder.Ring.languageHomEquivRingHom A B
      instA.toNonAssocRing instB.toNonAssocRing
      (_root_.FirstOrder.Ring.compatibleRingOfRingStructure A)
      (_root_.FirstOrder.Ring.compatibleRingOfRingStructure B) f.hom)
  map_id _ := BoolRing.hom_ext (RingHom.ext fun _ ↦ rfl)
  map_comp _ _ := BoolRing.hom_ext (RingHom.ext fun _ ↦ rfl)

end InverseFunctor

/-- Underlying carrier of `PaperLib.BoolRing.fromBooleanRingVariety.obj A`. -/
@[grind =]
theorem fromBooleanRingVariety_obj_carrier
    (A : _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} booleanRingVariety) :
    (fromBooleanRingVariety.obj A : Type u) = A := rfl

/-- Underlying action of `PaperLib.BoolRing.fromBooleanRingVariety.map f` on elements. -/
@[simp, grind =]
theorem fromBooleanRingVariety_map_apply
    {A B : _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} booleanRingVariety}
    (f : A ⟶ B) (x : A) :
    (fromBooleanRingVariety.map f).hom x = f.hom x := rfl

/-- Categorical equivalence (in fact an isomorphism of categories preserving underlying carriers and
maps) between `BoolRing.{u}` and `Variety.ModelCat.{0, 0, u} booleanRingVariety`. -/
@[expose]
def equivBooleanRingVariety :
    BoolRing.{u} ≌ _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} booleanRingVariety where
  functor := toBooleanRingVariety
  inverse := fromBooleanRingVariety
  unitIso := NatIso.ofComponents
    (fun R ↦ BoolRing.Iso.mk
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl })
    (fun _ ↦ BoolRing.hom_ext (RingHom.ext fun _ ↦ rfl))
  counitIso := NatIso.ofComponents
    (fun A ↦ _root_.FirstOrder.Language.Quasivariety.ModelCat.isoOfEquiv
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_fun' := fun {n} op x ↦ by
          cases op
          · exact congrArg (@Structure.funMap Language.ring A.carrier A.str 2
              _root_.FirstOrder.Ring.addFunc) (funext fun i ↦ by fin_cases i <;> rfl)
          · exact congrArg (@Structure.funMap Language.ring A.carrier A.str 2
              _root_.FirstOrder.Ring.mulFunc) (funext fun i ↦ by fin_cases i <;> rfl)
          · exact congrArg (@Structure.funMap Language.ring A.carrier A.str 1
              _root_.FirstOrder.Ring.negFunc) (funext fun i ↦ by fin_cases i; rfl)
          · exact congrArg (@Structure.funMap Language.ring A.carrier A.str 0
              _root_.FirstOrder.Ring.zeroFunc) (funext fun i ↦ Fin.elim0 i)
          · exact congrArg (@Structure.funMap Language.ring A.carrier A.str 0
              _root_.FirstOrder.Ring.oneFunc) (funext fun i ↦ Fin.elim0 i)
        map_rel' := fun {_} r _ ↦ isEmptyElim r })
    (fun _ ↦ _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
  functor_unitIso_comp _ :=
    _root_.FirstOrder.Language.Quasivariety.ModelCat.hom_ext fun _ ↦ rfl

/-- Forward functor of `PaperLib.BoolRing.equivBooleanRingVariety`. -/
@[simp, grind =]
theorem equivBooleanRingVariety_functor :
    equivBooleanRingVariety.{u}.functor = toBooleanRingVariety.{u} := rfl

/-- Inverse functor of `PaperLib.BoolRing.equivBooleanRingVariety`. -/
@[simp, grind =]
theorem equivBooleanRingVariety_inverse :
    equivBooleanRingVariety.{u}.inverse = fromBooleanRingVariety.{u} := rfl

/-- The category `BoolRing.{u}` of Boolean rings is a regular category. -/
scoped instance instRegular : _root_.CategoryTheory.Regular BoolRing.{u} :=
  Regular.ofEquivalence equivBooleanRingVariety.symm

/-- The category `BoolRing.{u}` of Boolean rings is Barr-exact. -/
theorem isBarrExact : IsBarrExact BoolRing.{u} :=
  PaperLib.CategoryTheory.IsBarrExact.of_equivalence
    (_root_.FirstOrder.Language.Variety.ModelCat.isBarrExact booleanRingVariety)
    equivBooleanRingVariety.symm

/-- The category `BoolRing.{u}` of Boolean rings is not thin. -/
theorem not_isThin : ¬ Quiver.IsThin BoolRing.{u} :=
  fun h ↦ not_isThin_booleanRingVarietyModelCat
    ((PaperLib.CategoryTheory.isThin_iff_of_equivalence equivBooleanRingVariety).mp h)

/-- The category `BoolRing.{u}` of Boolean rings is an arithmetical category. -/
theorem isArithmeticalCategory : IsArithmeticalCategory BoolRing.{u} := by
  rw [isArithmeticalCategory_iff_holdsIn]
  exact ExtendedMatrix.HoldsIn.of_equivalence equivBooleanRingVariety.symm
    ((isArithmeticalCategory_iff_holdsIn _).mp isArithmeticalCategory_booleanRingVarietyModelCat)

/-- The category `BoolRing.{u}` of Boolean rings is a Mal'tsev category. -/
theorem isMaltsevCategory : IsMaltsevCategory BoolRing.{u} :=
  ((isArithmeticalCategory_iff BoolRing.{u}).mp isArithmeticalCategory).1

/-- The category `BoolRing.{u}` of Boolean rings is a majority category. -/
theorem isMajorityCategory : IsMajorityCategory BoolRing.{u} :=
  ((isArithmeticalCategory_iff BoolRing.{u}).mp isArithmeticalCategory).2

end BoolRing

namespace BoolAlg

open _root_.FirstOrder.Language FirstOrder.Language

/-- Stone's categorical equivalence between `BoolAlg.{u}` and the equational variety
`Variety.ModelCat.{0, 0, u} booleanRingVariety` of Boolean rings. -/
@[expose]
def equivBooleanRingVariety :
    BoolAlg.{u} ≌ _root_.FirstOrder.Language.Variety.ModelCat.{0, 0, u} booleanRingVariety :=
  boolRingCatEquivBoolAlg.symm.trans BoolRing.equivBooleanRingVariety

/-- Definitional unfolding of `PaperLib.BoolAlg.equivBooleanRingVariety`. -/
theorem equivBooleanRingVariety_def :
    equivBooleanRingVariety.{u} =
      boolRingCatEquivBoolAlg.symm.trans BoolRing.equivBooleanRingVariety := rfl

/-- The category `BoolAlg.{u}` of Boolean algebras is a regular category (and in particular has all
finite limits). -/
scoped instance instRegular : _root_.CategoryTheory.Regular BoolAlg.{u} :=
  Regular.ofEquivalence equivBooleanRingVariety.symm

/-- The category `BoolAlg.{u}` of Boolean algebras is Barr-exact. -/
theorem isBarrExact : IsBarrExact BoolAlg.{u} :=
  PaperLib.CategoryTheory.IsBarrExact.of_equivalence
    (_root_.FirstOrder.Language.Variety.ModelCat.isBarrExact booleanRingVariety)
    equivBooleanRingVariety.symm

/-- The category `BoolAlg.{u}` of Boolean algebras is not thin. -/
theorem not_isThin : ¬ Quiver.IsThin BoolAlg.{u} :=
  fun h ↦ not_isThin_booleanRingVarietyModelCat
    ((PaperLib.CategoryTheory.isThin_iff_of_equivalence equivBooleanRingVariety).mp h)

/-- The category `BoolAlg.{u}` of Boolean algebras is an arithmetical category. -/
theorem isArithmeticalCategory : IsArithmeticalCategory BoolAlg.{u} := by
  rw [isArithmeticalCategory_iff_holdsIn]
  exact ExtendedMatrix.HoldsIn.of_equivalence equivBooleanRingVariety.symm
    ((isArithmeticalCategory_iff_holdsIn _).mp isArithmeticalCategory_booleanRingVarietyModelCat)

/-- The category `BoolAlg.{u}` of Boolean algebras is a Mal'tsev category. -/
theorem isMaltsevCategory : IsMaltsevCategory BoolAlg.{u} :=
  ((isArithmeticalCategory_iff BoolAlg.{u}).mp isArithmeticalCategory).1

/-- The category `BoolAlg.{u}` of Boolean algebras is a majority category. -/
theorem isMajorityCategory : IsMajorityCategory BoolAlg.{u} :=
  ((isArithmeticalCategory_iff BoolAlg.{u}).mp isArithmeticalCategory).2

end BoolAlg

end PaperLib
