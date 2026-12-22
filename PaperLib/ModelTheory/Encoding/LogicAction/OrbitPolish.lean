module

public import Mathlib.MeasureTheory.Group.Defs
public import PaperLib.ModelTheory.Encoding.LogicAction.AlgebraicClosure
public import PaperLib.ModelTheory.Encoding.LogicAction.StructureSpace

import Mathlib.Topology.Separation.GDelta
import TauCeti.Dynamics.Ergodic.Action.Map
import TauCeti.MeasureTheory.Constructions.Polish.GDelta
import TauCeti.ModelTheory.BackAndForth.Countable

/-!
# Polish Isomorphism Orbits of $R$-Ultrahomogeneous Structures and Orbit-Completion Bridges

This module establishes the descriptive set-theoretic regularity of $R$-ultrahomogeneous
isomorphism orbits in `PaperLib.FirstOrder.Language.StructureSpace` and constructs the canonical
`Equiv.Perm V`-equivariant Borel isomorphism between the isomorphism orbit of any countable
first-order structure and that of its $R$-ultrahomogeneous orbit-completion expansion:

1. **Quantifier-free realization (`QuantifierFreeContinuity`).** Over discrete `V`, term evaluation
   `S ↦ t.realize v` on `StructureSpace L V` is locally constant (`continuous_term_realize`), and
   every quantifier-free formula has clopen satisfaction locus (`isClopen_setOf_realize_of_isQF`).
2. **$G_\delta$ Polish $R$-ultrahomogeneous orbits (`RUltrahomogeneousGDelta`).** On countable
   discrete Polish `V` in a countable vocabulary `L`, every $R$-ultrahomogeneous `S` has $G_\delta$
   (`isGδ_isoClass_of_isRUltrahomogeneous`), Polish, and standard Borel isomorphism orbit.
3. **Orbit-completion Borel bridges (`OrbitCompletionBridge`).** Automorphism-preserving language
   reducts induce continuous `Equiv.Perm V`-equivariant bijections (`reductIsoClassEquiv`) and
   Lusin–Souslin Borel isomorphisms (`reductIsoClassMeasurableEquiv`) between isomorphism orbits,
   yielding `orbitReductIsoClassEquiv` and `orbitReductIsoClassMeasurableEquiv` on
   `S.orbitCompletion` while preserving `autAcl`, `tupleAutAcl`, `HasNoAlgebraicity`, and
   `SMulInvariantMeasure`, witnessed on `ℕ` over `unaryFuncLanguage`.

## Main declarations

- `PaperLib.FirstOrder.Language.StructureSpace.continuous_term_realize`,
  `PaperLib.FirstOrder.Language.StructureSpace.isClopen_setOf_realize_boundedFormula_of_isQF`,
  `PaperLib.FirstOrder.Language.StructureSpace.isClopen_setOf_realize_of_isQF`
- `PaperLib.FirstOrder.Language.StructureSpace.isGδ_isoClass_of_isRUltrahomogeneous`,
  `PaperLib.FirstOrder.Language.StructureSpace.polishSpace_isoClass_of_isRUltrahomogeneous`
- `PaperLib.FirstOrder.Language.StructureSpace.instSMulPermIsoClass`,
  `PaperLib.FirstOrder.Language.StructureSpace.instMulActionPermIsoClass`,
  `PaperLib.FirstOrder.Language.StructureSpace.smul_eq_self_iff_exists_aut`,
  `PaperLib.FirstOrder.Language.StructureSpace.reductIsoClassEquiv`,
  `PaperLib.FirstOrder.Language.StructureSpace.reductIsoClassMeasurableEquiv`
- `PaperLib.FirstOrder.Language.StructureSpace.orbitCompletion`,
  `PaperLib.FirstOrder.Language.StructureSpace.reductStructureSpace_orbitCompletion`,
  `PaperLib.FirstOrder.Language.StructureSpace.isRUltrahomogeneous_orbitCompletion`,
  `PaperLib.FirstOrder.Language.StructureSpace.isGδ_isoClass_orbitCompletion`,
  `PaperLib.FirstOrder.Language.StructureSpace.instPolishSpaceIsoClassOrbitCompletion`,
  `PaperLib.FirstOrder.Language.StructureSpace.instStandardBorelSpaceIsoClassOrbitCompletion`,
  `PaperLib.FirstOrder.Language.StructureSpace.autAcl_orbitCompletion`,
  `PaperLib.FirstOrder.Language.StructureSpace.tupleAutAcl_orbitCompletion`,
  `PaperLib.FirstOrder.Language.StructureSpace.orbitReductIsoClassEquiv`,
  `PaperLib.FirstOrder.Language.StructureSpace.orbitReductIsoClassMeasurableEquiv`,
  `StructureSpace.smulInvariantMeasure_map_orbitReductIsoClassMeasurableEquiv`,
  `PaperLib.FirstOrder.Language.unarySuccSpace_orbitCompletion_polish_and_measurableEquiv`

## References

* Clinton Conley, Colin Jahel, Aristotelis Panagiotopoulos, *Quasi-invariant measures
  concentrating on countable structures*, arXiv:2408.07454 (2024) (source licensed under CC BY
  4.0).
-/

public section

universe u v u' v' w

open MeasureTheory Set Topology TauCeti
open scoped Pointwise

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language Structure

namespace StructureSpace

/-! ### Section 1: Continuity and clopenness of quantifier-free realization -/

section QuantifierFreeContinuity

variable {L : Language.{u, v}} {V : Type w} [TopologicalSpace V] [DiscreteTopology V]

/-- Over a discrete topological carrier `V`, term realization `S ↦ t.realize v` on
`StructureSpace L V` is continuous (locally constant). -/
@[fun_prop] theorem continuous_term_realize {α : Type*} (t : L.Term α) (v : α → V) :
    Continuous (fun S : StructureSpace L V ↦ @Term.realize L V S.toStructure α v t) := by
  induction t with
  | var _ => exact continuous_const
  | @func n f ts ih =>
    simp only [Term.realize, toStructure_funMap]
    have hfev : Continuous (fun p : StructureSpace L V × (Fin n → V) ↦ p.1.funEval f p.2) :=
      continuous_prod_of_discrete_right.mpr fun x ↦ continuous_funEval f x
    exact hfev.comp (continuous_id.prodMk (continuous_pi ih))

/-- Over a discrete topological carrier `V`, the satisfaction locus of any quantifier-free bounded
formula `φ` on `StructureSpace L V` is clopen. -/
theorem isClopen_setOf_realize_boundedFormula_of_isQF {α : Type*} {k : ℕ}
    {φ : L.BoundedFormula α k} (hφ : φ.IsQF) (v : α → V) (xs : Fin k → V) :
    IsClopen {S : StructureSpace L V | @BoundedFormula.Realize L V S.toStructure α k φ v xs} := by
  induction hφ with
  | falsum => exact isClopen_empty
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ =>
      simp only [BoundedFormula.realize_bdEqual]
      exact (isClopen_discrete {p : V × V | p.1 = p.2}).preimage
        ((continuous_term_realize t₁ (Sum.elim v xs)).prodMk
          (continuous_term_realize t₂ (Sum.elim v xs)))
    | rel R ts =>
      simp only [BoundedFormula.realize_rel, toStructure_relMap]
      have hrev : Continuous (fun p : StructureSpace L V × (Fin _ → V) ↦ p.1.relEval R p.2) :=
        continuous_prod_of_discrete_right.mpr fun x ↦ continuous_relEval R x
      exact (isClopen_discrete ({true} : Set Bool)).preimage
        (hrev.comp (continuous_id.prodMk (continuous_pi fun i ↦
          continuous_term_realize (ts i) (Sum.elim v xs))))
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    have heq :
        {S : StructureSpace L V | @BoundedFormula.Realize L V S.toStructure α k (φ₁ ⟹ φ₂) v xs} =
          {S | @BoundedFormula.Realize L V S.toStructure α k φ₁ v xs}ᶜ ∪
            {S | @BoundedFormula.Realize L V S.toStructure α k φ₂ v xs} := by
      ext S; simp [BoundedFormula.realize_imp, imp_iff_not_or]
    exact heq ▸ ih₁.compl.union ih₂

/-- Over a discrete topological carrier `V`, the satisfaction locus of any quantifier-free formula
`φ : L.Formula α` on `StructureSpace L V` is clopen. -/
theorem isClopen_setOf_realize_of_isQF {α : Type*} {φ : L.Formula α} (hφ : φ.IsQF) (v : α → V) :
    IsClopen {S : StructureSpace L V | @Formula.Realize L V S.toStructure α φ v} :=
  isClopen_setOf_realize_boundedFormula_of_isQF hφ v default

end QuantifierFreeContinuity

/-! ### Section 2: $G_\delta$ and Polish structure of $R$-ultrahomogeneous orbits -/

section RUltrahomogeneousGDelta

private theorem exists_term_realize_of_mem_closure {L : Language.{u, v}} {M : Type*}
    [L.Structure M] {n : ℕ} (x : Fin n → M) {m : M}
    (hm : m ∈ Substructure.closure L (Set.range x)) : ∃ t : L.Term (Fin n), t.realize x = m :=
  Substructure.closure_induction (p := fun y ↦ ∃ t : L.Term (Fin n), t.realize x = y) hm
    (fun _ hy ↦ by obtain ⟨i, rfl⟩ := hy; exact ⟨Term.var i, rfl⟩)
    (fun {_} F xs hxs ↦ ⟨Term.func F (fun j ↦ (hxs j).choose),
      by simp [Term.realize, fun j ↦ (hxs j).choose_spec]⟩)

private theorem term_realize_mem_closure {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {n : ℕ} (x : Fin n → M) (t : L.Term (Fin n)) :
    t.realize x ∈ Substructure.closure L (Set.range x) := by
  induction t with
  | var i => exact Substructure.subset_closure ⟨i, rfl⟩
  | func F ts ih =>
    exact (Substructure.closure L (Set.range x)).fun_mem F (fun j ↦ (ts j).realize x) ih

private noncomputable def fgEquivOfSameQFType {L : Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] {n : ℕ} (x : Fin n → M) (u : Fin n → N)
    (hqf : ∀ φ : L.Formula (Fin n), φ.IsQF → (φ.Realize x ↔ φ.Realize u)) : L.FGEquiv M N := by
  classical
  have hterm_eq (t₁ t₂ : L.Term (Fin n)) :
      t₁.realize x = t₂.realize x ↔ t₁.realize u = t₂.realize u := by
    let φ : L.Formula (Fin n) := (t₁.relabel Sum.inl).bdEqual (t₂.relabel Sum.inl)
    simpa [φ, Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_relabel] using
      hqf φ (BoundedFormula.IsAtomic.equal _ _).isQF
  have hterm_rel {k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (Fin n)) :
      Structure.RelMap R (fun j ↦ (ts j).realize x) ↔
        Structure.RelMap R (fun j ↦ (ts j).realize u) := by
    let φ : L.Formula (Fin n) := R.boundedFormula (fun j ↦ (ts j).relabel Sum.inl)
    simpa [φ, Formula.Realize, BoundedFormula.realize_rel, Term.realize_relabel] using
      hqf φ (BoundedFormula.IsAtomic.rel R _).isQF
  let A := Substructure.closure L (Set.range x)
  let B := Substructure.closure L (Set.range u)
  let tA : A → L.Term (Fin n) := fun a ↦ (exists_term_realize_of_mem_closure x a.property).choose
  have htA (a : A) : (tA a).realize x = a.val :=
    (exists_term_realize_of_mem_closure x a.property).choose_spec
  let tB : B → L.Term (Fin n) := fun b ↦ (exists_term_realize_of_mem_closure u b.property).choose
  have htB (b : B) : (tB b).realize u = b.val :=
    (exists_term_realize_of_mem_closure u b.property).choose_spec
  let toFun : A → B := fun a ↦ ⟨(tA a).realize u, term_realize_mem_closure u (tA a)⟩
  let invFun : B → A := fun b ↦ ⟨(tB b).realize x, term_realize_mem_closure x (tB b)⟩
  refine ⟨{ dom := A, cod := B, toEquiv := ?_ }, Substructure.fg_closure (Set.finite_range x)⟩
  exact
    { toFun := toFun, invFun := invFun
      left_inv := fun a ↦ Subtype.ext
        (((hterm_eq (tB (toFun a)) (tA a)).mpr (htB (toFun a))).trans (htA a))
      right_inv := fun b ↦ Subtype.ext
        (((hterm_eq (tA (invFun b)) (tB b)).mp (htA (invFun b))).trans (htB b))
      map_fun' := fun {k} F xs ↦ Subtype.ext <| by
        let t : L.Term (Fin n) := Term.func F (fun j ↦ tA (xs j))
        have hsub : (⟨t.realize x, term_realize_mem_closure x t⟩ : A) = Structure.funMap F xs :=
          Subtype.ext (congrArg (Structure.funMap F) (funext fun j ↦ htA (xs j)))
        rw [← hsub]
        exact (hterm_eq (tA ⟨t.realize x, term_realize_mem_closure x t⟩) t).mp
          (htA ⟨t.realize x, term_realize_mem_closure x t⟩)
      map_rel' := fun {k} R xs ↦ by
        have hxs_x : (fun j ↦ (tA (xs j)).realize x) = (fun j ↦ (xs j).val) :=
          funext fun j ↦ htA (xs j)
        change Structure.RelMap R (fun j ↦ (tA (xs j)).realize u) ↔
          Structure.RelMap R (fun j ↦ (xs j).val)
        rw [← hxs_x]; exact (hterm_rel R (fun j ↦ tA (xs j))).symm }

private theorem fgEquivOfSameQFType_apply_var {L : Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] {n : ℕ} (x : Fin n → M) (u : Fin n → N)
    (hqf : ∀ φ : L.Formula (Fin n), φ.IsQF → (φ.Realize x ↔ φ.Realize u)) (i : Fin n) :
    ((fgEquivOfSameQFType x u hqf).val.toEquiv
      ⟨x i, Substructure.subset_closure ⟨i, rfl⟩⟩ : N) = u i := by
  dsimp [fgEquivOfSameQFType]
  let hm : x i ∈ Substructure.closure L (Set.range x) := Substructure.subset_closure ⟨i, rfl⟩
  let t₀ := (exists_term_realize_of_mem_closure x hm).choose
  have ht₀ : t₀.realize x = x i := (exists_term_realize_of_mem_closure x hm).choose_spec
  let φ : L.Formula (Fin n) :=
    (t₀.relabel Sum.inl).bdEqual ((Term.var i : L.Term (Fin n)).relabel Sum.inl)
  have hφ : t₀.realize x = x i ↔ t₀.realize u = u i := by
    simpa [φ, Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_relabel] using
      hqf φ (BoundedFormula.IsAtomic.equal _ _).isQF
  exact hφ.mp ht₀

private theorem fgEquivOfSameQFType_le_snoc {L : Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] {n : ℕ} (x : Fin n → M) (u : Fin n → N)
    (hqf : ∀ φ : L.Formula (Fin n), φ.IsQF → (φ.Realize x ↔ φ.Realize u)) (y : M) (b : N)
    (hqf' : ∀ φ : L.Formula (Fin (n + 1)), φ.IsQF →
      (φ.Realize (Fin.snoc x y) ↔ φ.Realize (Fin.snoc u b))) :
    fgEquivOfSameQFType x u hqf ≤ fgEquivOfSameQFType (Fin.snoc x y) (Fin.snoc u b) hqf' := by
  have hdom : (fgEquivOfSameQFType x u hqf).val.dom ≤
      (fgEquivOfSameQFType (Fin.snoc x y) (Fin.snoc u b) hqf').val.dom := by
    refine Substructure.closure_mono ?_
    rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, by simp⟩
  refine (PartialEquiv.le_def _ _).mpr ⟨hdom, Language.Embedding.ext fun z ↦ ?_⟩
  let f₁ : (fgEquivOfSameQFType x u hqf).val.dom ↪[L] N :=
    (Substructure.subtype _).comp
      ((fgEquivOfSameQFType (Fin.snoc x y) (Fin.snoc u b) hqf').val.toEquiv.toEmbedding.comp
        (Substructure.inclusion hdom))
  let f₂ : (fgEquivOfSameQFType x u hqf).val.dom ↪[L] N :=
    (Substructure.subtype _).comp (fgEquivOfSameQFType x u hqf).val.toEquiv.toEmbedding
  change f₁ z = f₂ z
  have hp : ∀ m ∈ Substructure.closure L (Set.range x),
      ∃ hm : m ∈ (fgEquivOfSameQFType x u hqf).val.dom, f₁ ⟨m, hm⟩ = f₂ ⟨m, hm⟩ := fun m hm ↦
    Substructure.closure_induction hm
      (fun _ hw ↦ by
        obtain ⟨i, rfl⟩ := hw
        have hm₀ : x i ∈ (fgEquivOfSameQFType x u hqf).val.dom :=
          Substructure.subset_closure ⟨i, rfl⟩
        refine ⟨hm₀, ?_⟩
        have hinc : Substructure.inclusion hdom ⟨x i, hm₀⟩ =
            ⟨(Fin.snoc x y : Fin (n + 1) → M) i.castSucc,
              Substructure.subset_closure ⟨i.castSucc, rfl⟩⟩ := Subtype.ext (by simp)
        have h₁ : f₁ ⟨x i, hm₀⟩ = (Fin.snoc u b : Fin (n + 1) → N) i.castSucc := by
          change ((fgEquivOfSameQFType (Fin.snoc x y) (Fin.snoc u b) hqf').val.toEquiv
            (Substructure.inclusion hdom ⟨x i, hm₀⟩) : N) =
              (Fin.snoc u b : Fin (n + 1) → N) i.castSucc
          rw [hinc]
          exact fgEquivOfSameQFType_apply_var (Fin.snoc x y) (Fin.snoc u b) hqf' i.castSucc
        have h₂ : f₂ ⟨x i, hm₀⟩ = u i := fgEquivOfSameQFType_apply_var x u hqf i
        rw [h₁, h₂, Fin.snoc_castSucc])
      (fun {k} F xs ih ↦ by
        let xsA : Fin k → (fgEquivOfSameQFType x u hqf).val.dom := fun j ↦ ⟨xs j, (ih j).choose⟩
        have hmem : Structure.funMap F xs ∈ (fgEquivOfSameQFType x u hqf).val.dom :=
          (fgEquivOfSameQFType x u hqf).val.dom.fun_mem F xs fun j ↦ (ih j).choose
        refine ⟨hmem, ?_⟩
        have hval : (⟨Structure.funMap F xs, hmem⟩ : (fgEquivOfSameQFType x u hqf).val.dom) =
            Structure.funMap F xsA := rfl
        rw [hval, f₁.map_fun F xsA, f₂.map_fun F xsA]
        exact congrArg (Structure.funMap F) (funext fun j ↦ (ih j).choose_spec))
  exact (hp z.val z.property).choose_spec

private theorem sameQFType_quotientOut {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {n : ℕ} (u : Fin n → M) :
    SameQFType L (Quotient.out (Quotient.mk (tupleOrbitSetoid L M n) u)) u := by
  let q := Quotient.mk (tupleOrbitSetoid L M n) u
  change SameQFType L (Quotient.out q) u
  obtain ⟨g, hg⟩ := (tupleOrbitSetoid_rel_iff (L := L) (M := M)).mp
    (@Quotient.exact _ (tupleOrbitSetoid L M n) _ _ (Quotient.out_eq q))
  rw [← hg]; exact (PaperLib.FirstOrder.Language.Equiv.sameQFType_comp_self g (Quotient.out q)).symm

private theorem isClosed_setOf_qfCoherence {L : Language.{u, v}} {V : Type w}
    [TopologicalSpace V] [DiscreteTopology V] {S : StructureSpace L V}
    (rCap : ∀ {n : ℕ}, Quotient (@tupleOrbitSetoid L V S.toStructure n) → L.Relations n) :
    IsClosed {T : StructureSpace L V |
      ∀ (n : ℕ) (q : Quotient (@tupleOrbitSetoid L V S.toStructure n)) (x : Fin n → V)
        (φ : L.Formula (Fin n)), φ.IsQF → T.relEval (rCap q) x = true →
          (@Formula.Realize L V T.toStructure _ φ x ↔
            @Formula.Realize L V S.toStructure _ φ (Quotient.out q))} := by
  classical
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun n ↦ isClosed_iInter fun q ↦ isClosed_iInter fun x ↦
    isClosed_iInter fun φ ↦ isClosed_iInter fun hφ ↦ ?_
  have hEq :
      {T : StructureSpace L V | T.relEval (rCap q) x = true →
        (@Formula.Realize L V T.toStructure _ φ x ↔
          @Formula.Realize L V S.toStructure _ φ (Quotient.out q))} =
      {T | T.relEval (rCap q) x = false} ∪
        if @Formula.Realize L V S.toStructure _ φ (Quotient.out q) then
          {T | @Formula.Realize L V T.toStructure _ φ x}
        else {T | @Formula.Realize L V T.toStructure _ φ x}ᶜ := by
    ext T; simp only [mem_ofPred_eq, mem_union]
    cases T.relEval (rCap q) x <;> split_ifs with hSφ <;> simp [hSφ]
  rw [hEq]
  refine (isClopen_setOf_relEval (rCap q) x false).isClosed.union ?_
  split_ifs
  · exact (isClopen_setOf_realize_of_isQF hφ x).isClosed
  · exact (isClopen_setOf_realize_of_isQF hφ x).compl.isClosed

private theorem iso_of_orbitCoherence {L : Language.{u, v}} {V : Type w} [Countable V]
    {S T : StructureSpace L V} (hUH : @IsUltrahomogeneous L V S.toStructure)
    (rCap : ∀ {n : ℕ}, Quotient (@tupleOrbitSetoid L V S.toStructure n) → L.Relations n)
    (hT1 : ∀ (n : ℕ) (x : Fin n → V),
      ∃ q : Quotient (@tupleOrbitSetoid L V S.toStructure n), T.relEval (rCap q) x = true)
    (hT2 : ∀ (n : ℕ) (q : Quotient (@tupleOrbitSetoid L V S.toStructure n)) (x : Fin n → V)
      (φ : L.Formula (Fin n)), φ.IsQF → T.relEval (rCap q) x = true →
        (@Formula.Realize L V T.toStructure _ φ x ↔
          @Formula.Realize L V S.toStructure _ φ (Quotient.out q)))
    (hT3 : ∀ (n : ℕ) (q : Quotient (@tupleOrbitSetoid L V S.toStructure n)) (x : Fin n → V)
      (b : V), T.relEval (rCap q) x = false ∨
        ∃ y : V, T.relEval (rCap (Quotient.mk (@tupleOrbitSetoid L V S.toStructure (n + 1))
          (Fin.snoc (Quotient.out q) b))) (Fin.snoc x y) = true) :
    Nonempty (@Language.Equiv L V V T.toStructure S.toStructure) := by
  let QEq {n : ℕ} (x u : Fin n → V) : Prop :=
    ∀ φ : L.Formula (Fin n), φ.IsQF →
      (@Formula.Realize L V T.toStructure _ φ x ↔ @Formula.Realize L V S.toStructure _ φ u)
  have hrelEval_of_QEq {n : ℕ} (x u : Fin n → V) (hxu : QEq x u) :
      T.relEval (rCap (Quotient.mk (@tupleOrbitSetoid L V S.toStructure n) u)) x = true := by
    obtain ⟨q, hq⟩ := hT1 n x
    let _ : L.Structure V := S.toStructure
    have hua : SameQFType L u (Quotient.out q) := fun φ hφ ↦
      (hxu φ hφ).symm.trans (hT2 n q x φ hφ hq)
    obtain ⟨g, hg⟩ := (isUltrahomogeneous_iff_sameQFType.mp hUH u (Quotient.out q)).mp hua
    have hqeq : Quotient.mk (tupleOrbitSetoid L V n) u = q := by
      rw [← Quotient.out_eq q]
      exact Quotient.sound ((tupleOrbitSetoid_rel_iff (L := L) (M := V)).mpr ⟨g, hg⟩)
    rwa [hqeq]
  let Fam : Set (@FGEquiv L V V T.toStructure S.toStructure) :=
    {f | ∃ (n : ℕ) (x u : Fin n → V) (hxu : QEq x u),
      f = @fgEquivOfSameQFType L V V T.toStructure S.toStructure n x u hxu}
  have hFam_ne : Fam.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hT1 0 Fin.elim0
    exact ⟨_, 0, Fin.elim0, Quotient.out q₀, fun φ hφ ↦ hT2 0 q₀ Fin.elim0 φ hφ hq₀, rfl⟩
  have hForth : ∀ f ∈ Fam, ∀ y : V,
      ∃ g ∈ Fam, y ∈ (@PartialEquiv.dom L V V T.toStructure S.toStructure g.val) ∧ f ≤ g := by
    rintro _ ⟨n, x, u, hxu, rfl⟩ y
    obtain ⟨q₁, hq₁⟩ := hT1 (n + 1) (Fin.snoc x y)
    have hxu' : ∃ b : V, QEq (Fin.snoc x y) (Fin.snoc u b) := by
      let _ : L.Structure V := S.toStructure
      have hu_init : SameQFType L (Quotient.out q₁ ∘ Fin.castSucc) u := fun φ hφ ↦ by
        let φ' : L.Formula (Fin (n + 1)) := Formula.relabel Fin.castSucc φ
        have hφ' : φ'.IsQF := hφ.relabel (Sum.inl ∘ Fin.castSucc)
        have hTφ : @Formula.Realize L V T.toStructure _ φ' (Fin.snoc x y) ↔
            @Formula.Realize L V T.toStructure _ φ x := by
          let _ : L.Structure V := T.toStructure
          have hcomp : ((Fin.snoc x y : Fin (n + 1) → V) ∘ Fin.castSucc) = x :=
            funext fun _ ↦ by simp
          simp only [φ', Formula.realize_relabel, hcomp]
        exact Formula.realize_relabel.symm.trans
          ((hT2 (n + 1) q₁ (Fin.snoc x y) φ' hφ' hq₁).symm.trans (hTφ.trans (hxu φ hφ)))
      obtain ⟨g₀, hg₀⟩ := (isUltrahomogeneous_iff_sameQFType.mp hUH _ u).mp hu_init
      let b : V := g₀ (Quotient.out q₁ (Fin.last n))
      have hsnoc_eq : (g₀ : V → V) ∘ Quotient.out q₁ = Fin.snoc u b := by
        funext i; refine Fin.lastCases (by simp [b]) (fun j ↦ ?_) i
        simp only [Function.comp_apply, Fin.snoc_castSucc]; exact congr_fun hg₀ j
      refine ⟨b, fun φ hφ ↦ (hT2 (n + 1) q₁ (Fin.snoc x y) φ hφ hq₁).trans ?_⟩
      rw [← hsnoc_eq]
      exact (PaperLib.FirstOrder.Language.Equiv.sameQFType_comp_self g₀
        (Quotient.out q₁) φ hφ).symm
    obtain ⟨b, hxu_b⟩ := hxu'
    refine ⟨@fgEquivOfSameQFType L V V T.toStructure S.toStructure (n + 1)
      (Fin.snoc x y) (Fin.snoc u b) hxu_b, ⟨n + 1, Fin.snoc x y, Fin.snoc u b, hxu_b, rfl⟩,
      @Substructure.subset_closure L V T.toStructure
        (Set.range (Fin.snoc x y : Fin (n + 1) → V)) y ⟨Fin.last n, by simp⟩,
      @fgEquivOfSameQFType_le_snoc L V V T.toStructure S.toStructure n x u hxu y b hxu_b⟩
  have hBack : ∀ f ∈ Fam, ∀ b : V,
      ∃ g ∈ Fam, b ∈ (@PartialEquiv.cod L V V T.toStructure S.toStructure g.val) ∧ f ≤ g := by
    rintro _ ⟨n, x, u, hxu, rfl⟩ b
    let q := Quotient.mk (@tupleOrbitSetoid L V S.toStructure n) u
    have hrel : T.relEval (rCap q) x = true := hrelEval_of_QEq x u hxu
    have hex_y : ∃ y : V, QEq (Fin.snoc x y) (Fin.snoc u b) := by
      let _ : L.Structure V := S.toStructure
      obtain ⟨g₀, hg₀⟩ :=
        (isUltrahomogeneous_iff_sameQFType.mp hUH (Quotient.out q) u).mp (sameQFType_quotientOut u)
      let b₀ : V := g₀.symm b
      rcases hT3 n q x b₀ with hfalse | ⟨y, hy⟩
      · rw [hrel] at hfalse; cases hfalse
      · let q' := Quotient.mk (tupleOrbitSetoid L V (n + 1)) (Fin.snoc (Quotient.out q) b₀)
        have hsnoc_g₀ : (g₀ : V → V) ∘ (Fin.snoc (Quotient.out q) b₀ : Fin (n + 1) → V) =
            Fin.snoc u b := by
          funext i; refine Fin.lastCases (by simp [b₀]) (fun j ↦ ?_) i
          simp only [Function.comp_apply, Fin.snoc_castSucc]; exact congr_fun hg₀ j
        have h₁ : SameQFType L (Quotient.out q') (Fin.snoc (Quotient.out q) b₀) :=
          sameQFType_quotientOut (Fin.snoc (Quotient.out q) b₀)
        have h₂ : SameQFType L (Fin.snoc (Quotient.out q) b₀) (Fin.snoc u b) := by
          rw [← hsnoc_g₀]
          exact (PaperLib.FirstOrder.Language.Equiv.sameQFType_comp_self g₀ _).symm
        exact ⟨y, fun φ hφ ↦
          (hT2 (n + 1) q' (Fin.snoc x y) φ hφ hy).trans ((h₁.trans h₂) φ hφ)⟩
    obtain ⟨y, hxu_y⟩ := hex_y
    refine ⟨@fgEquivOfSameQFType L V V T.toStructure S.toStructure (n + 1)
      (Fin.snoc x y) (Fin.snoc u b) hxu_y, ⟨n + 1, Fin.snoc x y, Fin.snoc u b, hxu_y, rfl⟩,
      @Substructure.subset_closure L V S.toStructure
        (Set.range (Fin.snoc u b : Fin (n + 1) → V)) b ⟨Fin.last n, by simp⟩,
      @fgEquivOfSameQFType_le_snoc L V V T.toStructure S.toStructure n x u hxu y b hxu_y⟩
  exact (@countable_potentialIso_iff_iso L V V T.toStructure S.toStructure _ _).mp
    ((@potentialIso_def L V V T.toStructure S.toStructure).mpr ⟨Fam, hFam_ne, hForth, hBack⟩)

/-- **$G_\delta$ isomorphism orbits of $R$-ultrahomogeneous structures.** Over a countable discrete
Polish carrier `V` in a countable first-order vocabulary `L`, if `S : StructureSpace L V` is
$R$-ultrahomogeneous, then its isomorphism class `S.isoClass` is a $G_\delta$ subset of
`StructureSpace L V`. -/
theorem isGδ_isoClass_of_isRUltrahomogeneous
    {L : Language.{u, v}} {V : Type w}
    [TopologicalSpace V] [DiscreteTopology V] [PolishSpace V] [Countable V]
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    {S : StructureSpace L V} (hS : @IsRUltrahomogeneous L V S.toStructure) :
    IsGδ S.isoClass := by
  classical
  obtain ⟨hUH, hCap⟩ := @isRUltrahomogeneous_iff L V S.toStructure |>.mp hS
  have _ (n : ℕ) : Countable (Quotient (@tupleOrbitSetoid L V S.toStructure n)) :=
    Quotient.mk_surjective.countable
  let rCap {n : ℕ} (q : Quotient (@tupleOrbitSetoid L V S.toStructure n)) : L.Relations n :=
    (hCap (Quotient.out q)).choose
  have hrCap {n : ℕ} (q : Quotient (@tupleOrbitSetoid L V S.toStructure n)) :
      @CapturesQFType L V S.toStructure n (rCap q) (Quotient.out q) :=
    (hCap (Quotient.out q)).choose_spec
  let C1 : Set (StructureSpace L V) :=
    ⋂ (n : ℕ) (x : Fin n → V), ⋃ q : Quotient (@tupleOrbitSetoid L V S.toStructure n),
      {T | T.relEval (rCap q) x = true}
  let C2 : Set (StructureSpace L V) :=
    {T | ∀ (n : ℕ) (q : Quotient (@tupleOrbitSetoid L V S.toStructure n)) (x : Fin n → V)
      (φ : L.Formula (Fin n)), φ.IsQF → T.relEval (rCap q) x = true →
        (@Formula.Realize L V T.toStructure _ φ x ↔
          @Formula.Realize L V S.toStructure _ φ (Quotient.out q))}
  let C3 : Set (StructureSpace L V) :=
    ⋂ (n : ℕ) (q : Quotient (@tupleOrbitSetoid L V S.toStructure n)) (x : Fin n → V) (b : V),
      ({T | T.relEval (rCap q) x = false} ∪
        ⋃ y : V,
          {T | T.relEval (rCap (Quotient.mk (@tupleOrbitSetoid L V S.toStructure (n + 1))
            (Fin.snoc (Quotient.out q) b))) (Fin.snoc x y) = true})
  have hGδ_C1 : IsGδ C1 :=
    .iInter fun n ↦ .iInter_of_isOpen fun x ↦
      isOpen_iUnion fun q ↦ (isClopen_setOf_relEval (rCap q) x true).isOpen
  have hGδ_C2 : IsGδ C2 := (isClosed_setOf_qfCoherence @rCap).isGδ
  have hGδ_C3 : IsGδ C3 :=
    .iInter fun n ↦ .iInter fun q ↦ .iInter fun x ↦ .iInter_of_isOpen fun b ↦
      (isClopen_setOf_relEval (rCap q) x false).isOpen.union
        (isOpen_iUnion fun y ↦ (isClopen_setOf_relEval _ (Fin.snoc x y) true).isOpen)
  have hS_mem : S ∈ (C1 ∩ C2) ∩ C3 := by
    let _ : L.Structure V := S.toStructure
    refine ⟨⟨?_, fun n q x φ hφ hrel ↦ ?_⟩, ?_⟩
    · simp only [C1, mem_iInter, mem_iUnion, mem_ofPred_eq]
      exact fun n x ↦ ⟨Quotient.mk (tupleOrbitSetoid L V n) x, by
        rw [← toStructure_relMap, hrCap _ x]; exact sameQFType_quotientOut x⟩
    · rw [← toStructure_relMap, hrCap q x] at hrel; exact (hrel φ hφ).symm
    · simp only [C3, mem_iInter, mem_union, mem_iUnion, mem_ofPred_eq]
      intro n q x b
      cases htr : S.relEval (rCap q) x
      · exact Or.inl rfl
      · right
        obtain ⟨g, hg⟩ := (isUltrahomogeneous_iff_sameQFType.mp hUH (Quotient.out q) x).mp
          ((hrCap q x).mp ((toStructure_relMap S _ x).mpr htr))
        refine ⟨g b, ?_⟩
        rw [← toStructure_relMap, hrCap _ (Fin.snoc x (g b))]
        have hsnoc :
            (g : V → V) ∘ (Fin.snoc (Quotient.out q) b : Fin (n + 1) → V) = Fin.snoc x (g b) := by
          funext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
          simp only [Function.comp_apply, Fin.snoc_castSucc]; exact congr_fun hg j
        exact (sameQFType_quotientOut (Fin.snoc (Quotient.out q) b)).trans
          (by rw [← hsnoc]
              exact (PaperLib.FirstOrder.Language.Equiv.sameQFType_comp_self g _).symm)
  have hiso_eq : S.isoClass = (C1 ∩ C2) ∩ C3 := by
    refine Subset.antisymm ?_ fun T ⟨⟨hT1, hT2⟩, hT3⟩ ↦ ?_
    · rw [isoClass_eq_orbit]
      rintro _ ⟨σ, rfl⟩
      obtain ⟨⟨hS1, hS2⟩, hS3⟩ := hS_mem
      refine ⟨⟨?_, fun n q x φ hφ hrel ↦ ?_⟩, ?_⟩
      · simp only [C1, mem_iInter, mem_iUnion, mem_ofPred_eq] at hS1 ⊢
        intro n x; obtain ⟨q, hq⟩ := hS1 n (σ.symm ∘ x); exact ⟨q, by rwa [relEval_smul]⟩
      · rw [relEval_smul] at hrel
        have hreal : @Formula.Realize L V (σ • S).toStructure _ φ x ↔
            @Formula.Realize L V S.toStructure _ φ (σ.symm ∘ x) := by
          rw [toStructure_smul]
          let e := @_root_.Equiv.inducedStructureEquiv L V V S.toStructure σ
          have hcx : (e : V → V) ∘ (σ.symm ∘ x) = x := funext fun i ↦ σ.apply_symm_apply (x i)
          have hemb :=
            @PaperLib.FirstOrder.Language.Embedding.realize_formula_of_isQF L V V S.toStructure
              (@_root_.Equiv.inducedStructure L V V S.toStructure σ)
              (@Language.Equiv.toEmbedding L V V S.toStructure
                (@_root_.Equiv.inducedStructure L V V S.toStructure σ) e) _ φ hφ (σ.symm ∘ x)
          have hcoe : (⇑(@Language.Equiv.toEmbedding L V V S.toStructure
              (@_root_.Equiv.inducedStructure L V V S.toStructure σ) e) : V → V) = ⇑e := rfl
          rwa [hcoe, hcx] at hemb
        exact hreal.trans (hS2 n q (σ.symm ∘ x) φ hφ hrel)
      · simp only [C3, mem_iInter, mem_union, mem_iUnion, mem_ofPred_eq] at hS3 ⊢
        intro n q x b; rw [relEval_smul]
        rcases hS3 n q (σ.symm ∘ x) b with hf | ⟨y, hy⟩
        · exact Or.inl hf
        · right; refine ⟨σ y, ?_⟩
          rw [relEval_smul]
          have hsnoc : σ.symm ∘ (Fin.snoc x (σ y) : Fin (n + 1) → V) = Fin.snoc (σ.symm ∘ x) y :=
            funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
          rwa [hsnoc]
    · simp only [C1, mem_iInter, mem_iUnion, mem_ofPred_eq] at hT1
      simp only [C3, mem_iInter, mem_union, mem_iUnion, mem_ofPred_eq] at hT3
      exact iso_of_orbitCoherence hUH @rCap hT1 hT2 hT3
  exact hiso_eq ▸ (hGδ_C1.inter hGδ_C2).inter hGδ_C3

/-- **Polish subspace topology on $R$-ultrahomogeneous isomorphism orbits.** Over a countable
discrete Polish carrier `V` in a countable first-order vocabulary `L`, if `S : StructureSpace L V`
is $R$-ultrahomogeneous, then `S.isoClass` is a Polish space in the subspace topology. -/
theorem polishSpace_isoClass_of_isRUltrahomogeneous
    {L : Language.{u, v}} {V : Type w}
    [TopologicalSpace V] [DiscreteTopology V] [PolishSpace V] [Countable V]
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    {S : StructureSpace L V} (hS : @IsRUltrahomogeneous L V S.toStructure) :
    PolishSpace S.isoClass :=
  (isGδ_isoClass_of_isRUltrahomogeneous hS).polishSpace

end RUltrahomogeneousGDelta

/-! ### Section 3: Orbit-completion `StructureSpace` bridge and equivariant Borel isomorphism -/

section OrbitCompletionBridge

section SMulIsoClass

variable {L : Language.{u, v}} {V : Type w}

/-- Restricted logic action of `Equiv.Perm V` on an isomorphism class `S.isoClass`. -/
instance instSMulPermIsoClass (S : StructureSpace L V) :
    SMul (Equiv.Perm V) S.isoClass where
  smul g T := ⟨g • T.val, (smul_mem_isoClass_iff g).mpr T.property⟩

/-- Coercing `g • T` in `S.isoClass` back to `StructureSpace L V` gives `g • T.1`. -/
@[simp, grind =] theorem coe_smul_isoClass (S : StructureSpace L V) (g : Equiv.Perm V)
    (T : S.isoClass) : ((g • T : S.isoClass) : StructureSpace L V) = g • (T : StructureSpace L V) :=
  rfl

/-- Restricted `MulAction` of `Equiv.Perm V` on `S.isoClass`. -/
instance instMulActionPermIsoClass (S : StructureSpace L V) :
    MulAction (Equiv.Perm V) S.isoClass where
  one_smul T := Subtype.ext (one_smul _ T.val)
  mul_smul g h T := Subtype.ext (mul_smul g h T.val)

/-- Joint continuity of the restricted logic action of `Equiv.Perm V` on `S.isoClass` over a
discrete topological carrier `V`. -/
instance instContinuousSMulPermIsoClass [TopologicalSpace V] [DiscreteTopology V]
    (S : StructureSpace L V) : ContinuousSMul (Equiv.Perm V) S.isoClass where
  continuous_smul :=
    (continuous_smul.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

/-- Each permutation acts measurably on `S.isoClass` over a discrete measurable carrier `V`. -/
instance instMeasurableConstSMulPermIsoClass [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (S : StructureSpace L V) : MeasurableConstSMul (Equiv.Perm V) S.isoClass where
  measurable_const_smul g := ((measurable_const_smul g).comp measurable_subtypeVal).subtype_mk

end SMulIsoClass

section GeneralReductIsoClass

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {V : Type w}

/-- Permutations stabilizing `S : StructureSpace L V` are precisely underlying bijections of
`L`-automorphisms of `S.toStructure`. -/
theorem smul_eq_self_iff_exists_aut {g : Equiv.Perm V} {S : StructureSpace L V} :
    g • S = S ↔ ∃ e : @Language.Equiv L V V S.toStructure S.toStructure,
      @Language.Equiv.toEquiv L V V S.toStructure S.toStructure e = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · let _ : L.Structure V := S.toStructure
    refine ⟨{ toEquiv := g, map_fun' := fun {n} f x ↦ ?_, map_rel' := fun {n} R x ↦ ?_ }, rfl⟩
    · change g (S.funEval f x) = S.funEval f (g ∘ x)
      have hfun := congrArg (fun T : StructureSpace L V ↦ T.funEval f (g ∘ x)) hg
      have hgx : g.symm ∘ (g ∘ x) = x := funext fun i ↦ g.symm_apply_apply (x i)
      rwa [funEval_smul, hgx] at hfun
    · change S.relEval R (g ∘ x) = true ↔ S.relEval R x = true
      have hrel := congrArg (fun T : StructureSpace L V ↦ T.relEval R (g ∘ x)) hg
      have hgx : g.symm ∘ (g ∘ x) = x := funext fun i ↦ g.symm_apply_apply (x i)
      rw [relEval_smul, hgx] at hrel; rw [← hrel]
  · let g₀ : Equiv.Perm V := @Language.Equiv.toEquiv L V V S.toStructure S.toStructure e
    have hg₀ : g₀ = g := he; rw [← hg₀]; ext n s x
    · rw [relEval_smul, Bool.eq_iff_iff, ← toStructure_relMap, ← toStructure_relMap]
      exact @Language.Equiv.map_rel L V V S.toStructure S.toStructure
        (@Language.Equiv.symm L V V S.toStructure S.toStructure e) n s x
    · rw [funEval_smul, ← toStructure_funMap, ← toStructure_funMap]
      have h := @Language.Equiv.map_fun L V V S.toStructure S.toStructure e n s (g₀.symm ∘ x)
      exact h.trans (congrArg _ (funext fun i ↦ g₀.apply_symm_apply (x i)))

/-- Language reducts send isomorphism classes into isomorphism classes. -/
theorem reductStructureSpace_mem_isoClass (φ : L →ᴸ L') {S' T' : StructureSpace L' V}
    (hT' : T' ∈ S'.isoClass) :
    LHom.reductStructureSpace φ T' ∈ (LHom.reductStructureSpace φ S').isoClass := by
  have horb : T' ∈ MulAction.orbit (Equiv.Perm V) S' := by rwa [← isoClass_eq_orbit]
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp horb
  rw [isoClass_eq_orbit, MulAction.mem_orbit_iff]
  exact ⟨g, (LHom.reductStructureSpace_smul φ g S').symm⟩

private theorem measurable_symm_of_standardBorelEquiv {α β : Type*}
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [MeasurableSpace.CountablySeparated β]
    (e : α ≃ β) (hm : Measurable e) : Measurable e.symm := fun s hs ↦ by
  have himg : e.symm ⁻¹' s = e '' s := by
    ext y; refine ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩; change e.symm (e x) ∈ s; rwa [e.symm_apply_apply]
  rw [himg]; exact (hm.measurableEmbedding e.injective).measurableSet_image' hs

section WithAutPreservingReduct

variable (φ : L →ᴸ L') (S' : StructureSpace L' V)
  (haut : ∀ σ : Equiv.Perm V,
    (∃ e' : @Language.Equiv L' V V S'.toStructure S'.toStructure,
      @Language.Equiv.toEquiv L' V V S'.toStructure S'.toStructure e' = σ) ↔
    (∃ e : @Language.Equiv L V V (LHom.reductStructureSpace φ S').toStructure
        (LHom.reductStructureSpace φ S').toStructure,
      @Language.Equiv.toEquiv L V V (LHom.reductStructureSpace φ S').toStructure
        (LHom.reductStructureSpace φ S').toStructure e = σ))

/-- If `S' : StructureSpace L' V` and its `φ`-reduct `LHom.reductStructureSpace φ S'` have the
same permutation automorphisms, then `LHom.reductStructureSpace φ` maps `S'.isoClass` bijectively
onto `(LHom.reductStructureSpace φ S').isoClass`. -/
noncomputable def reductIsoClassEquiv :
    S'.isoClass ≃ (LHom.reductStructureSpace φ S').isoClass :=
  _root_.Equiv.ofBijective
    (fun T' : S'.isoClass ↦
      ⟨LHom.reductStructureSpace φ T'.val, reductStructureSpace_mem_isoClass φ T'.property⟩)
    (by
      refine ⟨fun T₁ T₂ h ↦ ?_, fun T ↦ ?_⟩
      · have hval : LHom.reductStructureSpace φ T₁.val = LHom.reductStructureSpace φ T₂.val :=
          congrArg Subtype.val h
        have h₁ : T₁.val ∈ MulAction.orbit (Equiv.Perm V) S' := by
          rw [← isoClass_eq_orbit]; exact T₁.property
        have h₂ : T₂.val ∈ MulAction.orbit (Equiv.Perm V) S' := by
          rw [← isoClass_eq_orbit]; exact T₂.property
        obtain ⟨g₁, hg₁⟩ := MulAction.mem_orbit_iff.mp h₁
        obtain ⟨g₂, hg₂⟩ := MulAction.mem_orbit_iff.mp h₂
        rw [← hg₁, ← hg₂, LHom.reductStructureSpace_smul, LHom.reductStructureSpace_smul] at hval
        have hstab :
            (g₂⁻¹ * g₁) • LHom.reductStructureSpace φ S' = LHom.reductStructureSpace φ S' := by
          rw [mul_smul, inv_smul_eq_iff, hval]
        have hstab' : (g₂⁻¹ * g₁) • S' = S' :=
          smul_eq_self_iff_exists_aut.mpr
            ((haut (g₂⁻¹ * g₁)).mpr (smul_eq_self_iff_exists_aut.mp hstab))
        rw [mul_smul, inv_smul_eq_iff] at hstab'
        exact Subtype.ext (hg₁ ▸ hg₂ ▸ hstab')
      · have hT : T.val ∈ MulAction.orbit (Equiv.Perm V) (LHom.reductStructureSpace φ S') := by
          rw [← isoClass_eq_orbit]; exact T.property
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hT
        have hgS' : g • S' ∈ S'.isoClass := by
          rw [isoClass_eq_orbit, MulAction.mem_orbit_iff]; exact ⟨g, rfl⟩
        exact ⟨⟨g • S', hgS'⟩, Subtype.ext ((LHom.reductStructureSpace_smul φ g S').trans hg)⟩)

/-- Forward evaluation of `reductIsoClassEquiv` applies `LHom.reductStructureSpace φ`. -/
@[simp, grind =] theorem coe_reductIsoClassEquiv_apply (T' : S'.isoClass) :
    (reductIsoClassEquiv φ S' haut T' : StructureSpace L V) =
        LHom.reductStructureSpace φ T'.val := by
  rfl

/-- `reductIsoClassEquiv` is continuous on every topological carrier `V`. -/
@[fun_prop] theorem continuous_reductIsoClassEquiv [TopologicalSpace V] :
    Continuous (reductIsoClassEquiv φ S' haut) :=
  ((LHom.continuous_reductStructureSpace φ).comp continuous_subtypeVal).subtype_mk _

/-- `reductIsoClassEquiv` is forward `Equiv.Perm V`-equivariant. -/
@[simp, grind =] theorem reductIsoClassEquiv_smul (g : Equiv.Perm V) (T' : S'.isoClass) :
    reductIsoClassEquiv φ S' haut (g • T') = g • reductIsoClassEquiv φ S' haut T' :=
  Subtype.ext (LHom.reductStructureSpace_smul φ g T'.val)

/-- `(reductIsoClassEquiv φ S' haut).symm` is `Equiv.Perm V`-equivariant. -/
@[simp, grind =] theorem reductIsoClassEquiv_symm_smul (g : Equiv.Perm V)
    (T : (LHom.reductStructureSpace φ S').isoClass) :
    (reductIsoClassEquiv φ S' haut).symm (g • T) =
      g • (reductIsoClassEquiv φ S' haut).symm T := by
  apply (reductIsoClassEquiv φ S' haut).injective; simp

section Measurable

variable [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
  [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
  [∀ n, Countable (L'.Functions n)] [∀ n, Countable (L'.Relations n)]

/-- Lusin–Souslin Borel isomorphism upgrade of `reductIsoClassEquiv` over countable discrete
measurable carriers in countable vocabularies. -/
noncomputable def reductIsoClassMeasurableEquiv :
    S'.isoClass ≃ᵐ (LHom.reductStructureSpace φ S').isoClass where
  toEquiv := reductIsoClassEquiv φ S' haut
  measurable_toFun :=
    ((LHom.measurable_reductStructureSpace φ).comp measurable_subtypeVal).subtype_mk
  measurable_invFun := by
    let _ : TopologicalSpace V := ⊥; have _ : DiscreteTopology V := ⟨rfl⟩
    have _ : PolishSpace V := inferInstance
    have _ : BorelSpace V := DiscreteMeasurableSpace.toBorelSpace
    have _ : StandardBorelSpace S'.isoClass := (measurableSet_isoClass S').standardBorel
    exact measurable_symm_of_standardBorelEquiv (reductIsoClassEquiv φ S' haut)
      (((LHom.measurable_reductStructureSpace φ).comp measurable_subtypeVal).subtype_mk)

/-- Underlying bijection of `reductIsoClassMeasurableEquiv` is `reductIsoClassEquiv`. -/
@[simp] theorem reductIsoClassMeasurableEquiv_toEquiv :
    (reductIsoClassMeasurableEquiv φ S' haut).toEquiv = reductIsoClassEquiv φ S' haut := by rfl

/-- Coercing `reductIsoClassMeasurableEquiv` applies `LHom.reductStructureSpace φ`. -/
@[simp, grind =] theorem coe_reductIsoClassMeasurableEquiv_apply (T' : S'.isoClass) :
    (reductIsoClassMeasurableEquiv φ S' haut T' : StructureSpace L V) =
      LHom.reductStructureSpace φ T'.val := by rfl

/-- `reductIsoClassMeasurableEquiv` is forward `Equiv.Perm V`-equivariant. -/
@[simp, grind =] theorem reductIsoClassMeasurableEquiv_smul (g : Equiv.Perm V) (T' : S'.isoClass) :
    reductIsoClassMeasurableEquiv φ S' haut (g • T') =
      g • reductIsoClassMeasurableEquiv φ S' haut T' :=
  reductIsoClassEquiv_smul φ S' haut g T'

/-- `(reductIsoClassMeasurableEquiv φ S' haut).symm` is `Equiv.Perm V`-equivariant. -/
@[simp, grind =] theorem reductIsoClassMeasurableEquiv_symm_smul (g : Equiv.Perm V)
    (T : (LHom.reductStructureSpace φ S').isoClass) :
    (reductIsoClassMeasurableEquiv φ S' haut).symm (g • T) =
      g • (reductIsoClassMeasurableEquiv φ S' haut).symm T :=
  reductIsoClassEquiv_symm_smul φ S' haut g T

end Measurable
end WithAutPreservingReduct
end GeneralReductIsoClass

section OrbitCompletion

variable {L : Language.{u, v}} {V : Type w}

/-- Canonical orbit-completion point in `StructureSpace (@orbitLanguage L V S.toStructure) V`
encoding `@orbitStructure L V S.toStructure`. -/
noncomputable def orbitCompletion (S : StructureSpace L V) :
    StructureSpace (@orbitLanguage L V S.toStructure) V :=
  @ofStructure (@orbitLanguage L V S.toStructure) V (@orbitStructure L V S.toStructure)

/-- Unfolding identity for `StructureSpace.orbitCompletion`. -/
theorem orbitCompletion_def (S : StructureSpace L V) :
    S.orbitCompletion =
      @ofStructure (@orbitLanguage L V S.toStructure) V (@orbitStructure L V S.toStructure) := by
  rfl

/-- Decoding `S.orbitCompletion` recovers `@orbitStructure L V S.toStructure`. -/
@[simp] theorem toStructure_orbitCompletion (S : StructureSpace L V) :
    S.orbitCompletion.toStructure = @orbitStructure L V S.toStructure :=
  toStructure_ofStructure (@orbitStructure L V S.toStructure)

/-- Function evaluation of `S.orbitCompletion` agrees with `S.funEval`. -/
@[simp, grind =] theorem funEval_orbitCompletion (S : StructureSpace L V) {n : ℕ}
    (f : L.Functions n) (x : Fin n → V) :
    S.orbitCompletion.funEval (f : (@orbitLanguage L V S.toStructure).Functions n) x =
      S.funEval f x := by rfl

/-- Base-relation evaluation of `S.orbitCompletion` agrees with `S.relEval`. -/
@[simp, grind =] theorem relEval_orbitCompletion_inl (S : StructureSpace L V) {n : ℕ}
    (R : L.Relations n) (x : Fin n → V) :
    S.orbitCompletion.relEval (Sum.inl R : (@orbitLanguage L V S.toStructure).Relations n) x =
      S.relEval R x := by
  classical
  exact (@relEval_ofStructure (@orbitLanguage L V S.toStructure) V
    (@orbitStructure L V S.toStructure) n
    (Sum.inl R : (@orbitLanguage L V S.toStructure).Relations n) x).trans Bool.decide_eq_true

/-- Adjoined orbit-relation evaluation of `S.orbitCompletion` decides membership in orbit `q`. -/
@[simp, grind =] theorem relEval_orbitCompletion_inr (S : StructureSpace L V) {n : ℕ}
    (q : Quotient (@tupleOrbitSetoid L V S.toStructure n)) (x : Fin n → V) :
    S.orbitCompletion.relEval (Sum.inr q : (@orbitLanguage L V S.toStructure).Relations n) x =
      @decide (Quotient.mk (@tupleOrbitSetoid L V S.toStructure n) x = q)
        (Classical.propDecidable _) := by
  classical
  exact @relEval_ofStructure (@orbitLanguage L V S.toStructure) V
    (@orbitStructure L V S.toStructure) n
    (Sum.inr q : (@orbitLanguage L V S.toStructure).Relations n) x

/-- Pulling `S.orbitCompletion` back along `orbitInclusion` recovers `S`. -/
@[simp, grind =] theorem reductStructureSpace_orbitCompletion (S : StructureSpace L V) :
    LHom.reductStructureSpace (@orbitInclusion L V S.toStructure) S.orbitCompletion = S := by
  ext n s x
  · rw [LHom.relEval_reductStructureSpace]; exact relEval_orbitCompletion_inl S s x
  · rfl

/-- `S.orbitCompletion.toStructure` is unconditionally $R$-ultrahomogeneous. -/
theorem isRUltrahomogeneous_orbitCompletion (S : StructureSpace L V) :
    @IsRUltrahomogeneous (@orbitLanguage L V S.toStructure) V S.orbitCompletion.toStructure := by
  rw [toStructure_orbitCompletion]
  exact @isRUltrahomogeneous_orbitExpanded L V S.toStructure

section OrbitPolishInstances

variable [TopologicalSpace V] [DiscreteTopology V] [PolishSpace V] [Countable V]
  [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]

/-- Over a countable discrete Polish carrier `V` in a countable vocabulary `L`, the isomorphism
class `S.orbitCompletion.isoClass` is a $G_\delta$ set. -/
theorem isGδ_isoClass_orbitCompletion (S : StructureSpace L V) :
    IsGδ S.orbitCompletion.isoClass := by
  have _ : ∀ n, Countable ((@orbitLanguage L V S.toStructure).Relations n) :=
    @instCountableOrbitLanguageRelations L V S.toStructure _ _
  have _ : ∀ n, Countable ((@orbitLanguage L V S.toStructure).Functions n) :=
    ‹∀ n, Countable (L.Functions n)›
  exact isGδ_isoClass_of_isRUltrahomogeneous (isRUltrahomogeneous_orbitCompletion S)

/-- Over a countable discrete Polish carrier `V` in a countable vocabulary `L`,
`S.orbitCompletion.isoClass` is a Polish space in the subspace topology. -/
instance instPolishSpaceIsoClassOrbitCompletion (S : StructureSpace L V) :
    PolishSpace S.orbitCompletion.isoClass :=
  have _ : ∀ n, Countable ((@orbitLanguage L V S.toStructure).Relations n) :=
    @instCountableOrbitLanguageRelations L V S.toStructure _ _
  have _ : ∀ n, Countable ((@orbitLanguage L V S.toStructure).Functions n) :=
    ‹∀ n, Countable (L.Functions n)›
  (isGδ_isoClass_orbitCompletion S).polishSpace

/-- Over a countable discrete Polish Borel carrier `V` in a countable vocabulary `L`,
`S.orbitCompletion.isoClass` is a standard Borel space. -/
instance instStandardBorelSpaceIsoClassOrbitCompletion [MeasurableSpace V] [BorelSpace V]
    (S : StructureSpace L V) : StandardBorelSpace S.orbitCompletion.isoClass :=
  have _ : ∀ n, Countable ((@orbitLanguage L V S.toStructure).Relations n) :=
    @instCountableOrbitLanguageRelations L V S.toStructure _ _
  have _ : ∀ n, Countable ((@orbitLanguage L V S.toStructure).Functions n) :=
    ‹∀ n, Countable (L.Functions n)›
  (isGδ_isoClass_orbitCompletion S).standardBorelSpace

end OrbitPolishInstances

/-- Automorphism algebraic closure on `S.orbitCompletion.toStructure` coincides identically with
`autAcl` on `S.toStructure`. -/
@[simp] theorem autAcl_orbitCompletion (S : StructureSpace L V) (A : Set V) :
    @autAcl (@orbitLanguage L V S.toStructure) V S.orbitCompletion.toStructure A =
      @autAcl L V S.toStructure A := by
  rw [toStructure_orbitCompletion]; exact @autAcl_orbitExpanded L V S.toStructure A

/-- Tuple automorphism algebraic closure on `S.orbitCompletion.toStructure` coincides identically
with `tupleAutAcl` on `S.toStructure`. -/
@[simp] theorem tupleAutAcl_orbitCompletion (S : StructureSpace L V) {n : ℕ} (a : Fin n → V) :
    @tupleAutAcl (@orbitLanguage L V S.toStructure) V S.orbitCompletion.toStructure n a =
      @tupleAutAcl L V S.toStructure n a := by
  rw [toStructure_orbitCompletion]; exact @tupleAutAcl_orbitExpanded L V S.toStructure n a

/-- `S.orbitCompletion.toStructure` has no algebraicity if and only if `S.toStructure` does. -/
theorem hasNoAlgebraicity_orbitCompletion_iff (S : StructureSpace L V) :
    @HasNoAlgebraicity (@orbitLanguage L V S.toStructure) V S.orbitCompletion.toStructure ↔
      @HasNoAlgebraicity L V S.toStructure := by
  rw [toStructure_orbitCompletion]; exact @hasNoAlgebraicity_orbitExpanded_iff L V S.toStructure

/-- Restricting `LHom.reductStructureSpace (@orbitInclusion L V S.toStructure)` maps
`S.orbitCompletion.isoClass` into `S.isoClass`. -/
theorem orbitReduct_mem_isoClass (S : StructureSpace L V) (T' : S.orbitCompletion.isoClass) :
    LHom.reductStructureSpace (@orbitInclusion L V S.toStructure) T'.val ∈ S.isoClass := by
  have h := reductStructureSpace_mem_isoClass (@orbitInclusion L V S.toStructure) T'.property
  rwa [reductStructureSpace_orbitCompletion] at h

/-- Canonical `Equiv.Perm V`-equivariant bijection from `S.orbitCompletion.isoClass` onto
`S.isoClass` given by restricting
`LHom.reductStructureSpace (@orbitInclusion L V S.toStructure)`. -/
noncomputable def orbitReductIsoClassEquiv (S : StructureSpace L V) :
    S.orbitCompletion.isoClass ≃ S.isoClass :=
  _root_.Equiv.ofBijective
    (fun T' : S.orbitCompletion.isoClass ↦
      ⟨LHom.reductStructureSpace (@orbitInclusion L V S.toStructure) T'.val,
        orbitReduct_mem_isoClass S T'⟩)
    (by
      have h₁ :
          LHom.reductStructureSpace (@orbitInclusion L V S.toStructure) S.orbitCompletion = S :=
        reductStructureSpace_orbitCompletion S
      have haut (σ : Equiv.Perm V) :
          (∃ e' : @Language.Equiv (@orbitLanguage L V S.toStructure) V V
              S.orbitCompletion.toStructure S.orbitCompletion.toStructure,
            @Language.Equiv.toEquiv (@orbitLanguage L V S.toStructure) V V
              S.orbitCompletion.toStructure S.orbitCompletion.toStructure e' = σ) ↔
          (∃ e : @Language.Equiv L V V
              (LHom.reductStructureSpace (@orbitInclusion L V S.toStructure)
                S.orbitCompletion).toStructure
              (LHom.reductStructureSpace (@orbitInclusion L V S.toStructure)
                S.orbitCompletion).toStructure,
            @Language.Equiv.toEquiv L V V
              (LHom.reductStructureSpace (@orbitInclusion L V S.toStructure)
                S.orbitCompletion).toStructure
              (LHom.reductStructureSpace (@orbitInclusion L V S.toStructure)
                S.orbitCompletion).toStructure e = σ) := by
        rw [h₁, toStructure_orbitCompletion]
        exact (@aut_eq_orbitExpanded L V S.toStructure σ).symm
      let e₀ := reductIsoClassEquiv (@orbitInclusion L V S.toStructure) S.orbitCompletion haut
      refine ⟨fun T₁ T₂ h ↦ ?_, fun T ↦ ?_⟩
      · have hval :
            LHom.reductStructureSpace (@orbitInclusion L V S.toStructure) T₁.val =
              LHom.reductStructureSpace (@orbitInclusion L V S.toStructure) T₂.val :=
          congrArg Subtype.val h
        exact e₀.injective (Subtype.ext hval)
      · have hT : T.val ∈ (LHom.reductStructureSpace (@orbitInclusion L V S.toStructure)
            S.orbitCompletion).isoClass := h₁.symm ▸ T.property
        refine ⟨e₀.symm ⟨T.val, hT⟩, Subtype.ext ?_⟩
        change (e₀ (e₀.symm ⟨T.val, hT⟩) : StructureSpace L V) = T.val
        rw [e₀.apply_symm_apply])

/-- Forward evaluation of `orbitReductIsoClassEquiv S` takes the `orbitInclusion` reduct. -/
@[simp, grind =] theorem coe_orbitReductIsoClassEquiv_apply (S : StructureSpace L V)
    (T' : S.orbitCompletion.isoClass) :
    (orbitReductIsoClassEquiv S T' : StructureSpace L V) =
      LHom.reductStructureSpace (@orbitInclusion L V S.toStructure) T'.val := by rfl

/-- `orbitReductIsoClassEquiv S` is continuous on every topological carrier `V`. -/
@[fun_prop] theorem continuous_orbitReductIsoClassEquiv [TopologicalSpace V]
    (S : StructureSpace L V) : Continuous (orbitReductIsoClassEquiv S) :=
  ((LHom.continuous_reductStructureSpace (@orbitInclusion L V S.toStructure)).comp
    continuous_subtypeVal).subtype_mk _

/-- `orbitReductIsoClassEquiv S` is forward `Equiv.Perm V`-equivariant. -/
@[simp, grind =] theorem orbitReductIsoClassEquiv_smul (S : StructureSpace L V)
    (g : Equiv.Perm V) (T' : S.orbitCompletion.isoClass) :
    orbitReductIsoClassEquiv S (g • T') = g • orbitReductIsoClassEquiv S T' :=
  Subtype.ext (LHom.reductStructureSpace_smul (@orbitInclusion L V S.toStructure) g T'.val)

/-- `(orbitReductIsoClassEquiv S).symm` is `Equiv.Perm V`-equivariant. -/
@[simp, grind =] theorem orbitReductIsoClassEquiv_symm_smul (S : StructureSpace L V)
    (g : Equiv.Perm V) (T : S.isoClass) :
    (orbitReductIsoClassEquiv S).symm (g • T) = g • (orbitReductIsoClassEquiv S).symm T := by
  apply (orbitReductIsoClassEquiv S).injective; simp

/-- `orbitReductIsoClassEquiv S` maps `S.orbitCompletion` to `S`. -/
@[simp] theorem orbitReductIsoClassEquiv_self (S : StructureSpace L V) :
    orbitReductIsoClassEquiv S ⟨S.orbitCompletion, self_mem_isoClass S.orbitCompletion⟩ =
      ⟨S, self_mem_isoClass S⟩ := Subtype.ext (reductStructureSpace_orbitCompletion S)

/-- `(orbitReductIsoClassEquiv S).symm` maps `S` to `S.orbitCompletion`. -/
@[simp] theorem orbitReductIsoClassEquiv_symm_self (S : StructureSpace L V) :
    (orbitReductIsoClassEquiv S).symm ⟨S, self_mem_isoClass S⟩ =
      ⟨S.orbitCompletion, self_mem_isoClass S.orbitCompletion⟩ := by
  apply (orbitReductIsoClassEquiv S).injective; simp

section OrbitMeasurable

variable [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
  [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]

/-- **Equivariant Borel isomorphism between `S.orbitCompletion.isoClass` and `S.isoClass`.**
Over a countable discrete measurable carrier `V` in a countable first-order vocabulary `L`,
restricting `LHom.reductStructureSpace (@orbitInclusion L V S.toStructure)` upgrades via
Lusin–Souslin to an `Equiv.Perm V`-equivariant measurable equivalence
`S.orbitCompletion.isoClass ≃ᵐ S.isoClass`. -/
noncomputable def orbitReductIsoClassMeasurableEquiv (S : StructureSpace L V) :
    S.orbitCompletion.isoClass ≃ᵐ S.isoClass where
  toEquiv := orbitReductIsoClassEquiv S
  measurable_toFun :=
    ((LHom.measurable_reductStructureSpace (@orbitInclusion L V S.toStructure)).comp
      measurable_subtypeVal).subtype_mk
  measurable_invFun := by
    let _ : TopologicalSpace V := ⊥; have _ : DiscreteTopology V := ⟨rfl⟩
    have _ : PolishSpace V := inferInstance
    have _ : BorelSpace V := DiscreteMeasurableSpace.toBorelSpace
    exact measurable_symm_of_standardBorelEquiv (orbitReductIsoClassEquiv S)
      (((LHom.measurable_reductStructureSpace (@orbitInclusion L V S.toStructure)).comp
        measurable_subtypeVal).subtype_mk)

/-- `toEquiv` of `orbitReductIsoClassMeasurableEquiv S` is `orbitReductIsoClassEquiv S`. -/
@[simp] theorem orbitReductIsoClassMeasurableEquiv_toEquiv (S : StructureSpace L V) :
    (orbitReductIsoClassMeasurableEquiv S).toEquiv = orbitReductIsoClassEquiv S := by rfl

/-- Coercing `orbitReductIsoClassMeasurableEquiv S T'` gives the `orbitInclusion` reduct of `T'`. -/
@[simp, grind =] theorem coe_orbitReductIsoClassMeasurableEquiv_apply
    (S : StructureSpace L V) (T' : S.orbitCompletion.isoClass) :
    (orbitReductIsoClassMeasurableEquiv S T' : StructureSpace L V) =
      LHom.reductStructureSpace (@orbitInclusion L V S.toStructure) T'.val := by rfl

/-- `orbitReductIsoClassMeasurableEquiv S` is forward `Equiv.Perm V`-equivariant. -/
@[simp, grind =] theorem orbitReductIsoClassMeasurableEquiv_smul
    (S : StructureSpace L V) (g : Equiv.Perm V) (T' : S.orbitCompletion.isoClass) :
    orbitReductIsoClassMeasurableEquiv S (g • T') =
      g • orbitReductIsoClassMeasurableEquiv S T' := orbitReductIsoClassEquiv_smul S g T'

/-- `(orbitReductIsoClassMeasurableEquiv S).symm` is `Equiv.Perm V`-equivariant. -/
@[simp, grind =] theorem orbitReductIsoClassMeasurableEquiv_symm_smul
    (S : StructureSpace L V) (g : Equiv.Perm V) (T : S.isoClass) :
    (orbitReductIsoClassMeasurableEquiv S).symm (g • T) =
      g • (orbitReductIsoClassMeasurableEquiv S).symm T :=
  orbitReductIsoClassEquiv_symm_smul S g T

/-- Pushforward along `orbitReductIsoClassMeasurableEquiv S` preserves and reflects
`Equiv.Perm V`-invariance of Borel measures on `S.orbitCompletion.isoClass`. -/
theorem smulInvariantMeasure_map_orbitReductIsoClassMeasurableEquiv
    (S : StructureSpace L V) (μ : Measure S.orbitCompletion.isoClass) :
    SMulInvariantMeasure (Equiv.Perm V) S.isoClass
      (μ.map (orbitReductIsoClassMeasurableEquiv S)) ↔
      SMulInvariantMeasure (Equiv.Perm V) S.orbitCompletion.isoClass μ :=
  (orbitReductIsoClassMeasurableEquiv S).measurableEmbedding.smulInvariantMeasure_map_iff
    (orbitReductIsoClassMeasurableEquiv_smul S)

end OrbitMeasurable
end OrbitCompletion
end OrbitCompletionBridge
end StructureSpace

/-! ### Section 4: Concrete non-vacuity check on `ℕ` -/

/-- Concrete non-vacuity check on `ℕ` over `unaryFuncLanguage`: the orbit completion of
`unarySuccSpace` has $G_\delta$, Polish, standard Borel isomorphism orbit, preserves `autAcl`, and
admits an `Equiv.Perm ℕ`-equivariant Borel isomorphism onto `unarySuccSpace.isoClass`. -/
theorem unarySuccSpace_orbitCompletion_polish_and_measurableEquiv :
    IsGδ unarySuccSpace.orbitCompletion.isoClass ∧
      PolishSpace unarySuccSpace.orbitCompletion.isoClass ∧
      StandardBorelSpace unarySuccSpace.orbitCompletion.isoClass ∧
      (@autAcl (@orbitLanguage unaryFuncLanguage ℕ unarySuccSpace.toStructure) ℕ
        unarySuccSpace.orbitCompletion.toStructure {0} =
        @autAcl unaryFuncLanguage ℕ unarySuccSpace.toStructure {0}) ∧
      ∀ g : Equiv.Perm ℕ, ∀ T' : unarySuccSpace.orbitCompletion.isoClass,
        StructureSpace.orbitReductIsoClassMeasurableEquiv unarySuccSpace (g • T') =
          g • StructureSpace.orbitReductIsoClassMeasurableEquiv unarySuccSpace T' :=
  ⟨StructureSpace.isGδ_isoClass_orbitCompletion unarySuccSpace, inferInstance, inferInstance,
    StructureSpace.autAcl_orbitCompletion unarySuccSpace {0},
    StructureSpace.orbitReductIsoClassMeasurableEquiv_smul unarySuccSpace⟩

end PaperLib.FirstOrder.Language
