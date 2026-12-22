/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis

import TauCeti.Order.CompactlyGenerated

/-!
# The Complete Algebraic Lattice of Equational Theories

Syntactically closed finitary equational theories (`FirstOrder.Language.EqTheory L`) over an
arbitrary first-order language `L : Language.{u, v}`, their Galois insertion with
`Set L.FinEquation`, their complete algebraic lattice structure with compact top element, and the
interval lattice of equational extensions `FirstOrder.Language.EqTheoryExt T` above a fixed
equational theory `T`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `FirstOrder.Language.EqTheory`: syntactically closed finitary equational theories over `L`.
* `FirstOrder.Language.EqTheory.closure`: equational closure operator on `Set L.FinEquation`.
* `FirstOrder.Language.EqTheory.gi`: Galois insertion between `EqTheory.closure` and coercion
  `EqTheory L → Set L.FinEquation`.
* `FirstOrder.Language.EqTheory.collapseEquation`: canonical two-variable collapsing equation
  `x₀ ≈ x₁`.
* `FirstOrder.Language.EqTheoryExt`: lattice of equational extensions `Θ ≥ T` above a fixed
  equational theory `T`, together with its order isomorphism `EqTheoryExt.orderIsoIci` onto
  `Set.Ici T`.

## Main results

* `FirstOrder.Language.EqTheory.derives_iff_mem`, `FirstOrder.Language.EqTheory.closure_le`,
  `FirstOrder.Language.EqTheory.instCompleteLattice`,
  `FirstOrder.Language.EqTheory.sSup_eq_closure_biUnion`,
  `FirstOrder.Language.EqTheory.iSup_eq_closure_iUnion`,
  `FirstOrder.Language.EqTheory.sup_eq_closure_union`: complete lattice structure on `EqTheory L`
  with intersection meets and closure-of-union joins.
* `FirstOrder.Language.EqTheory.derives_compact`,
  `FirstOrder.Language.EqTheory.isCompactElement_closure_of_finite`,
  `FirstOrder.Language.EqTheory.top_eq_closure_collapseEquation`,
  `FirstOrder.Language.EqTheory.isCompactElement_top`,
  `FirstOrder.Language.EqTheory.instIsCompactlyGenerated`: finitary compactness of derivability,
  compactness of finitely generated theories and of `⊤`, and compactly generated (algebraic)
  complete lattice structure.
* `FirstOrder.Language.EqTheoryExt.instCompleteLattice`,
  `FirstOrder.Language.EqTheoryExt.val_sSup_of_nonempty`,
  `FirstOrder.Language.EqTheoryExt.isCompactElement_sup_left`,
  `FirstOrder.Language.EqTheoryExt.isCompactElement_top`,
  `FirstOrder.Language.EqTheoryExt.instIsCompactlyGenerated`: complete algebraic lattice structure
  and compactness of `⊤` in every extension lattice `EqTheoryExt T`.
* `FirstOrder.Language.exists_eqTheoryExt_iso_punit`,
  `FirstOrder.Language.exists_eqTheoryExt_iso_bool`,
  `FirstOrder.Language.not_isCompactElement_top_set_nat`,
  `FirstOrder.Language.not_exists_eqTheoryExt_iso_set_nat`: base-case realizations over the empty
  algebraic language and compactness sharpness via `Set ℕ`.

## References

* A. Tarski, *Equational Logic and Equational Theories of Algebras*, in: Contributions to
  Mathematical Logic (Studies in Logic and the Foundations of Mathematics), North-Holland, 1968,
  275--288, `doi:10.1016/s0049-237x(08)70531-7`.
* S. N. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics 78, Springer-Verlag, 1981, `doi:10.1007/978-1-4613-8130-3`.
* G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`.
* R. N. McKenzie, G. F. McNulty, and W. F. Taylor, *Algebras, Lattices, Varieties*, Vol. I,
  AMS Chelsea Publishing, 2018, `doi:10.1090/chel/383.h`.
* Juan P. Aguilera, Nick Bezhanishvili, Tenyo Takahashi, *The Cardinalities of Intervals of
  Equational Theories and Logics*, arXiv:2603.27203 (2026) (source licensed under CC BY 4.0).

## Tags

universal algebra, equational theory, algebraic lattice, compactly generated lattice, Birkhoff
-/

public section

universe u v w

open FirstOrder

namespace FirstOrder.Language

/-! ### Equational Theories and Complete Lattice Structure -/

/-- A syntactically closed finitary equational theory over a first-order language `L`: a set of
finitary equations closed under Birkhoff's equational derivability relation `Derives`. -/
structure EqTheory (L : Language.{u, v}) : Type u where
  /-- The underlying set of finitary equations belonging to the theory. -/
  carrier : Set L.FinEquation
  /-- Closure under Birkhoff's equational derivability calculus. -/
  closed' : ∀ ⦃e : L.FinEquation⦄, Derives carrier e.2.1 e.2.2 → e ∈ carrier

namespace EqTheory

section Basic

variable {L : Language.{u, v}}

/-- `SetLike` instance viewing an `EqTheory L` as a subset of `L.FinEquation`. -/
instance instSetLike : SetLike (EqTheory L) L.FinEquation where
  coe T := T.carrier
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr

/-- Partial order on `EqTheory L` by set inclusion of underlying equation sets. -/
instance instPartialOrder : PartialOrder (EqTheory L) := .ofSetLike (EqTheory L)

@[ext] lemma ext {T₁ T₂ : EqTheory L} (h : ∀ e, e ∈ T₁ ↔ e ∈ T₂) : T₁ = T₂ := SetLike.ext h

lemma coe_inj {T₁ T₂ : EqTheory L} : (T₁ : Set L.FinEquation) = T₂ ↔ T₁ = T₂ := SetLike.coe_set_eq

lemma derives_mem {T : EqTheory L} {e : L.FinEquation}
    (h : Derives (T : Set L.FinEquation) e.2.1 e.2.2) : e ∈ T := T.closed' h

/-- Birkhoff derivability from an equational theory `T` coincides with membership in `T`. -/
@[simp, grind =] theorem derives_iff_mem {T : EqTheory L} {e : L.FinEquation} :
    Derives (T : Set L.FinEquation) e.2.1 e.2.2 ↔ e ∈ T :=
  ⟨T.derives_mem, Derives.of_mem_self⟩

/-- The equational theory generated by a set of finitary equations `Φ`, consisting of all finitary
equations derivable from `Φ`. -/
@[expose] def closure (Φ : Set L.FinEquation) : EqTheory L where
  carrier := {e : L.FinEquation | Derives Φ e.2.1 e.2.2}
  closed' _ h := h.cut fun _ he ↦ he

lemma closure_def (Φ : Set L.FinEquation) :
    (closure Φ : Set L.FinEquation) = {e : L.FinEquation | Derives Φ e.2.1 e.2.2} := by rfl

@[simp, grind =] lemma mem_closure_iff {Φ : Set L.FinEquation} {e : L.FinEquation} :
    e ∈ closure Φ ↔ Derives Φ e.2.1 e.2.2 := by rfl

/-- Every set of finitary equations is contained in its equational closure. -/
theorem subset_closure (Φ : Set L.FinEquation) : Φ ⊆ closure Φ := fun _ he ↦ Derives.of_mem_self he

/-- Equational closure is monotone with respect to inclusion. -/
theorem closure_mono {Φ Ψ : Set L.FinEquation} (h : Φ ⊆ Ψ) : closure Φ ≤ closure Ψ :=
  fun _ he ↦ he.mono h

/-- Universal property of equational closure: `closure Φ ≤ T` iff `Φ ⊆ T`. -/
@[simp, grind =] theorem closure_le {Φ : Set L.FinEquation} {T : EqTheory L} :
    closure Φ ≤ T ↔ Φ ⊆ T :=
  ⟨(subset_closure Φ).trans, fun h _ he ↦ T.derives_mem (he.mono h)⟩

/-- Equational closure is idempotent on already closed equational theories. -/
@[simp, grind =] theorem closure_coe (T : EqTheory L) :
    closure (T : Set L.FinEquation) = T :=
  le_antisymm (closure_le.mpr Set.Subset.rfl)
    (SetLike.coe_subset_coe.mp (subset_closure (T : Set L.FinEquation)))

/-- Galois insertion between `EqTheory.closure` and coercion `EqTheory L → Set L.FinEquation`. -/
@[expose] def gi : GaloisInsertion (closure (L := L)) (↑) where
  choice Φ hΦ := ⟨Φ, fun _ he ↦ hΦ he⟩
  gc _ _ := closure_le
  le_l_u T := subset_closure (T : Set L.FinEquation)
  choice_eq Φ hΦ :=
    SetLike.coe_injective (Set.Subset.antisymm hΦ (subset_closure Φ)).symm

lemma gi_choice_coe {Φ : Set L.FinEquation} (hΦ : (closure Φ : Set L.FinEquation) ⊆ Φ) :
    (gi.choice Φ hΦ : Set L.FinEquation) = Φ := by rfl

end Basic

section Lattice

variable {L : Language.{u, v}}

/-- The inconsistent (trivial) equational theory containing all finitary `L`-equations. -/
instance instTop : Top (EqTheory L) := ⟨⟨Set.univ, fun _ _ ↦ trivial⟩⟩

/-- The smallest equational theory `closure ∅`, consisting of all equations derivable from no
axioms. -/
instance instBot : Bot (EqTheory L) := ⟨closure ∅⟩

/-- Binary meet (intersection) of equational theories. -/
instance instMin : Min (EqTheory L) where
  min T₁ T₂ :=
    ⟨(T₁ : Set L.FinEquation) ∩ T₂, fun _ h ↦
      ⟨T₁.derives_mem (h.mono Set.inter_subset_left),
       T₂.derives_mem (h.mono Set.inter_subset_right)⟩⟩

/-- Arbitrary meet (intersection) of a set of equational theories. -/
instance instInfSet : InfSet (EqTheory L) where
  sInf S :=
    ⟨⋂ T ∈ S, (T : Set L.FinEquation), fun _ h ↦
      Set.mem_iInter₂.mpr fun T hT ↦
        T.derives_mem (h.mono (Set.biInter_subset_of_mem hT))⟩

/-- Inhabited instance on `EqTheory L` via `⊥`. -/
instance instInhabited : Inhabited (EqTheory L) := ⟨⊥⟩

@[simp, norm_cast, grind =] lemma coe_top :
    ((⊤ : EqTheory L) : Set L.FinEquation) = Set.univ := by rfl

@[simp] lemma mem_top (e : L.FinEquation) : e ∈ (⊤ : EqTheory L) := by trivial

lemma bot_eq_closure_empty : (⊥ : EqTheory L) = closure ∅ := by rfl

@[simp, grind =] lemma mem_bot_iff {e : L.FinEquation} :
    e ∈ (⊥ : EqTheory L) ↔ Derives (∅ : Set L.FinEquation) e.2.1 e.2.2 := by rfl

@[simp, norm_cast, grind =] lemma coe_inf (T₁ T₂ : EqTheory L) :
    ((T₁ ⊓ T₂ : EqTheory L) : Set L.FinEquation) = (T₁ : Set L.FinEquation) ∩ T₂ := by rfl

@[simp, grind =] lemma mem_inf {T₁ T₂ : EqTheory L} {e : L.FinEquation} :
    e ∈ T₁ ⊓ T₂ ↔ e ∈ T₁ ∧ e ∈ T₂ := by rfl

@[simp, norm_cast, grind =] lemma coe_sInf (S : Set (EqTheory L)) :
    ((sInf S : EqTheory L) : Set L.FinEquation) = ⋂ T ∈ S, (T : Set L.FinEquation) := by rfl

@[simp, grind =] lemma mem_sInf {S : Set (EqTheory L)} {e : L.FinEquation} :
    e ∈ sInf S ↔ ∀ T ∈ S, e ∈ T := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

/-- Complete lattice structure on `EqTheory L`, preserving the definitional top, bottom, binary
meet, and arbitrary meet operations and computing joins via `EqTheory.closure`. -/
instance instCompleteLattice : CompleteLattice (EqTheory L) :=
  { (gi (L := L)).liftCompleteLattice with
    top := ⊤
    le_top := fun _ _ _ ↦ trivial
    bot := ⊥
    bot_le := fun _ ↦ closure_le.mpr (Set.empty_subset _)
    inf := (· ⊓ ·)
    inf_le_left := fun _ _ _ h ↦ h.1
    inf_le_right := fun _ _ _ h ↦ h.2
    le_inf := fun _ _ _ h₁ h₂ _ h ↦ ⟨h₁ h, h₂ h⟩
    sInf := sInf
    isGLB_sInf := fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf }

/-- The supremum `sSup S` in `EqTheory L` is the equational closure of `⋃ T ∈ S, T`. -/
theorem sSup_eq_closure_biUnion (S : Set (EqTheory L)) :
    sSup S = closure (⋃ T ∈ S, (T : Set L.FinEquation)) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le fun T hT ↦ ?_
    rw [← closure_coe T]
    exact closure_mono (Set.subset_biUnion_of_mem hT)
  · exact closure_le.mpr (Set.iUnion₂_subset fun T hT ↦ SetLike.coe_subset_coe.mpr (le_sSup hT))

/-- The indexed supremum `⨆ i, T i` in `EqTheory L` is the equational closure of `⋃ i, T i`. -/
theorem iSup_eq_closure_iUnion {ι : Sort*} (T : ι → EqTheory L) :
    (⨆ i, T i) = closure (⋃ i, (T i : Set L.FinEquation)) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i ↦ ?_
    rw [← closure_coe (T i)]
    exact closure_mono (Set.subset_iUnion (fun j ↦ (T j : Set L.FinEquation)) i)
  · exact closure_le.mpr (Set.iUnion_subset fun i ↦ SetLike.coe_subset_coe.mpr (le_iSup T i))

/-- The join `T₁ ⊔ T₂` in `EqTheory L` is the equational closure of `T₁ ∪ T₂`. -/
theorem sup_eq_closure_union (T₁ T₂ : EqTheory L) :
    T₁ ⊔ T₂ = closure ((T₁ : Set L.FinEquation) ∪ T₂) := by
  refine le_antisymm ?_ ?_
  · refine sup_le ?_ ?_
    · exact SetLike.coe_subset_coe.mp (Set.subset_union_left.trans (subset_closure _))
    · exact SetLike.coe_subset_coe.mp (Set.subset_union_right.trans (subset_closure _))
  · exact closure_le.mpr (Set.union_subset
      (SetLike.coe_subset_coe.mpr le_sup_left) (SetLike.coe_subset_coe.mpr le_sup_right))

end Lattice

/-! ### Finitary Compactness, Compact Top, and Algebraic Lattice Structure -/

section Compactness

variable {L : Language.{u, v}}

/-- **Finitary compactness of Birkhoff derivability**: any equational derivation from an indexed
union `⋃ i, Φ i` already takes place within a finite subunion `⋃ i ∈ F, Φ i`. -/
theorem derives_compact {ι : Type*} {Φ : ι → Set L.FinEquation} {α : Type w}
    {s t : L.Term α} (h : Derives (⋃ i, Φ i) s t) :
    ∃ F : Finset ι, Derives (⋃ i ∈ F, Φ i) s t := by
  classical
  induction h with
  | of_mem he σ =>
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
    exact ⟨{i}, Derives.of_mem (Set.mem_biUnion (Finset.mem_singleton_self i) hi) σ⟩
  | refl t => exact ⟨∅, Derives.refl t⟩
  | symm _ ih => obtain ⟨F, hF⟩ := ih; exact ⟨F, hF.symm⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁⟩ := ih₁
    obtain ⟨F₂, hF₂⟩ := ih₂
    exact ⟨F₁ ∪ F₂,
      (hF₁.mono (Set.biUnion_subset_biUnion_left (Finset.subset_union_left (s₂ := F₂)))).trans
        (hF₂.mono (Set.biUnion_subset_biUnion_left (Finset.subset_union_right (s₁ := F₁))))⟩
  | func f _ ih =>
    choose F hF using ih
    refine ⟨Finset.univ.biUnion F, Derives.func f fun j ↦ (hF j).mono ?_⟩
    exact Set.biUnion_subset_biUnion_left (Finset.subset_biUnion_of_mem F (Finset.mem_univ j))

/-- Every finitely generated equational theory `closure Φ` (`Φ.Finite`) is a compact element of
`EqTheory L`. -/
theorem isCompactElement_closure_of_finite {Φ : Set L.FinEquation} (hΦ : Φ.Finite) :
    IsCompactElement (closure Φ) := by
  classical
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  intro S hle
  have hmem : ∀ e ∈ Φ, ∃ F : Finset (EqTheory L),
      (F : Set (EqTheory L)) ⊆ S ∧ Derives (⋃ T ∈ F, (T : Set L.FinEquation)) e.2.1 e.2.2 := by
    intro e he
    have hder : Derives (⋃ T : S, (T.val : Set L.FinEquation)) e.2.1 e.2.2 := by
      have h1 : e ∈ sSup S := hle (subset_closure Φ he)
      rw [sSup_eq_closure_biUnion, mem_closure_iff] at h1
      simpa only [Set.iUnion_coe_set] using h1
    obtain ⟨G, hG⟩ := derives_compact hder
    refine ⟨G.map (.subtype _), ?_, hG.mono ?_⟩
    · intro T hT
      obtain ⟨⟨T', hT'⟩, _, rfl⟩ := Finset.mem_map.mp hT
      exact hT'
    · intro x hx
      obtain ⟨T, hTG, hxT⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_biUnion (Finset.mem_map_of_mem (.subtype _) hTG) hxT
  choose F hFS hFder using hmem
  let U : Finset (EqTheory L) := hΦ.toFinset.biUnion fun e ↦ if he : e ∈ Φ then F e he else ∅
  refine ⟨U, ?_, ?_⟩
  · intro T hT
    obtain ⟨e, _, hTe⟩ := Finset.mem_biUnion.mp hT
    split_ifs at hTe with he
    · exact hFS e he hTe
    · exact (Finset.notMem_empty T hTe).elim
  · rw [closure_le]
    intro e he
    have hFsub : F e he ⊆ U := fun T hT ↦
      Finset.mem_biUnion.mpr ⟨e, hΦ.mem_toFinset.mpr he, by simpa only [he, ↓reduceDIte] using hT⟩
    have hsub : (⋃ T ∈ F e he, (T : Set L.FinEquation)) ⊆ ((U.sup id : EqTheory L) :
        Set L.FinEquation) :=
      Set.iUnion₂_subset fun _ hT ↦ SetLike.coe_subset_coe.mpr (Finset.le_sup (f := id) (hFsub hT))
    exact (U.sup id).derives_mem ((hFder e he).mono hsub)

/-- The canonical two-variable collapsing equation `x₀ ≈ x₁` over `L`. -/
@[expose] def collapseEquation (L : Language.{u, v}) : L.FinEquation := ⟨2, Term.var 0, Term.var 1⟩

lemma collapseEquation_def (L : Language.{u, v}) :
    collapseEquation L = ⟨2, Term.var 0, Term.var 1⟩ := by rfl

/-- The inconsistent theory `⊤ : EqTheory L` is generated by the single equation `x₀ ≈ x₁`. -/
theorem top_eq_closure_collapseEquation :
    (⊤ : EqTheory L) = closure {collapseEquation L} := by
  refine le_antisymm ?_ le_top
  rintro ⟨n, s, t⟩ _
  rw [mem_closure_iff]
  have h := Derives.of_mem (E := {collapseEquation L}) (Set.mem_singleton _)
    (![s, t] : Fin 2 → L.Term (Fin n))
  simpa only [collapseEquation_def, Term.subst, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

/-- The top element `⊤ : EqTheory L` is compact in `EqTheory L` for every first-order language
`L`. -/
theorem isCompactElement_top : IsCompactElement (⊤ : EqTheory L) := by
  rw [top_eq_closure_collapseEquation]
  exact isCompactElement_closure_of_finite (Set.finite_singleton _)

/-- `EqTheory L` is a compactly generated (algebraic) complete lattice. -/
instance instIsCompactlyGenerated : IsCompactlyGenerated (EqTheory L) where
  exists_isLUB T := by
    refine ⟨{K | ∃ e ∈ T, K = closure {e}}, ?_, ?_⟩
    · rintro _ ⟨e, _, rfl⟩
      exact isCompactElement_closure_of_finite (Set.finite_singleton e)
    · rw [isLUB_iff_sSup_eq]
      refine le_antisymm (sSup_le ?_) fun e he ↦ ?_
      · rintro _ ⟨e, he, rfl⟩
        exact closure_le.mpr (Set.singleton_subset_iff.mpr he)
      · exact le_sSup (show closure {e} ∈ {K : EqTheory L | ∃ d ∈ T, K = closure {d}} from
          ⟨e, he, rfl⟩) (subset_closure {e} (Set.mem_singleton e))

end Compactness

end EqTheory

/-! ### Lattice of Equational Extensions `Ext(T)` -/

/-- The lattice of equational extensions of a fixed equational theory `T : EqTheory L`, consisting
of all equational theories `Θ : EqTheory L` satisfying `T ≤ Θ`. -/
structure EqTheoryExt {L : Language.{u, v}} (T : EqTheory L) : Type u where
  /-- The underlying equational theory extending `T`. -/
  val : EqTheory L
  /-- Inclusion witness `T ≤ val`. -/
  le_val : T ≤ val

namespace EqTheoryExt

section Lattice

variable {L : Language.{u, v}} {T : EqTheory L}

/-- Coercion from `EqTheoryExt T` to `EqTheory L`. -/
instance instCoeOut : CoeOut (EqTheoryExt T) (EqTheory L) := ⟨EqTheoryExt.val⟩

@[ext] lemma ext {Θ₁ Θ₂ : EqTheoryExt T} (h : Θ₁.val = Θ₂.val) : Θ₁ = Θ₂ := by
  cases Θ₁; cases Θ₂; congr

/-- Complete lattice structure on `EqTheoryExt T` inherited from the principal filter `Set.Ici T`
in `EqTheory L`. -/
instance instCompleteLattice : CompleteLattice (EqTheoryExt T) where
  le Θ₁ Θ₂ := Θ₁.val ≤ Θ₂.val
  le_refl Θ := le_rfl (a := Θ.val)
  le_trans _ _ _ h₁ h₂ := le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
  top := ⟨⊤, le_top⟩
  le_top _ := le_top
  bot := ⟨T, le_rfl⟩
  bot_le Θ := Θ.le_val
  sup Θ₁ Θ₂ := ⟨Θ₁.val ⊔ Θ₂.val, Θ₁.le_val.trans le_sup_left⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf Θ₁ Θ₂ := ⟨Θ₁.val ⊓ Θ₂.val, le_inf Θ₁.le_val Θ₂.le_val⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  sSup S := ⟨T ⊔ sSup (EqTheoryExt.val '' S), le_sup_left⟩
  isLUB_sSup S :=
    ⟨fun Θ hΘ ↦ le_sup_of_le_right (le_sSup (Set.mem_image_of_mem EqTheoryExt.val hΘ)),
     fun U hU ↦ sup_le U.le_val (sSup_le fun _ ⟨Θ, hΘ, hEq⟩ ↦ hEq ▸ hU hΘ)⟩
  sInf S := ⟨sInf (EqTheoryExt.val '' S), le_sInf fun _ ⟨Θ, _, hEq⟩ ↦ hEq ▸ Θ.le_val⟩
  isGLB_sInf S :=
    ⟨fun Θ hΘ ↦ sInf_le (Set.mem_image_of_mem EqTheoryExt.val hΘ),
     fun B hB ↦ by
       change B.val ≤ sInf (EqTheoryExt.val '' S)
       exact le_sInf fun _ ⟨Θ, hΘ, hEq⟩ ↦ hEq ▸ hB hΘ⟩

/-- Inhabited instance on `EqTheoryExt T` via `⊥`. -/
instance instInhabited : Inhabited (EqTheoryExt T) := ⟨⊥⟩

@[simp, grind =] lemma le_iff {Θ₁ Θ₂ : EqTheoryExt T} : Θ₁ ≤ Θ₂ ↔ Θ₁.val ≤ Θ₂.val := by rfl

@[simp, grind =] lemma lt_iff {Θ₁ Θ₂ : EqTheoryExt T} : Θ₁ < Θ₂ ↔ Θ₁.val < Θ₂.val := by rfl

@[simp, grind =] lemma val_top : (⊤ : EqTheoryExt T).val = ⊤ := by rfl

@[simp, grind =] lemma val_bot : (⊥ : EqTheoryExt T).val = T := by rfl

@[simp, grind =] lemma val_sup (Θ₁ Θ₂ : EqTheoryExt T) :
    (Θ₁ ⊔ Θ₂).val = Θ₁.val ⊔ Θ₂.val := by rfl

@[simp, grind =] lemma val_inf (Θ₁ Θ₂ : EqTheoryExt T) :
    (Θ₁ ⊓ Θ₂).val = Θ₁.val ⊓ Θ₂.val := by rfl

@[simp, grind =] lemma val_sSup (S : Set (EqTheoryExt T)) :
    (sSup S).val = T ⊔ sSup (EqTheoryExt.val '' S) := by rfl

@[simp, grind =] lemma val_sInf (S : Set (EqTheoryExt T)) :
    (sInf S).val = sInf (EqTheoryExt.val '' S) := by rfl

/-- Canonical order isomorphism identifying `EqTheoryExt T` with the principal upper interval
`Set.Ici T`. -/
@[expose] def orderIsoIci (T : EqTheory L) : EqTheoryExt T ≃o Set.Ici T where
  toFun Θ := ⟨Θ.val, Θ.le_val⟩
  invFun Θ := ⟨Θ.val, Θ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma orderIsoIci_apply (Θ : EqTheoryExt T) :
    (orderIsoIci T Θ : EqTheory L) = Θ.val := by rfl

@[simp, grind =] lemma orderIsoIci_symm_apply (Θ : Set.Ici T) :
    ((orderIsoIci T).symm Θ).val = Θ.val := by rfl

/-- Underlying theory of `sSup S` for a nonempty family `S` in `EqTheoryExt T` equals
`sSup (val '' S)` directly in `EqTheory L`. -/
lemma val_sSup_of_nonempty {S : Set (EqTheoryExt T)} (hS : S.Nonempty) :
    (sSup S).val = sSup (EqTheoryExt.val '' S) := by
  obtain ⟨Θ, hΘ⟩ := hS
  rw [val_sSup, sup_eq_right]
  exact Θ.le_val.trans (le_sSup (Set.mem_image_of_mem EqTheoryExt.val hΘ))

/-- If `K : EqTheory L` is compact in `EqTheory L`, then `⟨T ⊔ K, le_sup_left⟩` is compact in
`EqTheoryExt T`. -/
theorem isCompactElement_sup_left {K : EqTheory L} (hK : IsCompactElement K) :
    IsCompactElement (⟨T ⊔ K, le_sup_left⟩ : EqTheoryExt T) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro S hne hdir hle
  have hle' : K ≤ sSup (EqTheoryExt.val '' S) := by
    have h1 : T ⊔ K ≤ (sSup S).val := le_iff.mp hle
    rw [val_sSup_of_nonempty hne] at h1
    exact le_sup_right.trans h1
  have hdir' : DirectedOn (· ≤ ·) (EqTheoryExt.val '' S) := by
    rintro _ ⟨Θ₁, h₁, rfl⟩ _ ⟨Θ₂, h₂, rfl⟩
    obtain ⟨Θ₃, h₃, h13, h23⟩ := hdir Θ₁ h₁ Θ₂ h₂
    exact ⟨Θ₃.val, Set.mem_image_of_mem _ h₃, le_iff.mp h13, le_iff.mp h23⟩
  obtain ⟨_, ⟨Θ, hΘ, rfl⟩, hKΘ⟩ :=
    (isCompactElement_iff_le_of_directed_sSup_le K).mp hK _ (hne.image _) hdir' hle'
  exact ⟨Θ, hΘ, le_iff.mpr (sup_le Θ.le_val hKΘ)⟩

/-- The top element `⊤ : EqTheoryExt T` is compact for every language `L` and every equational
theory `T : EqTheory L`. -/
theorem isCompactElement_top (T : EqTheory L) : IsCompactElement (⊤ : EqTheoryExt T) := by
  have hEq : (⊤ : EqTheoryExt T) = ⟨T ⊔ ⊤, le_sup_left⟩ := by ext; simp
  rw [hEq]
  exact isCompactElement_sup_left EqTheory.isCompactElement_top

/-- `EqTheoryExt T` is a compactly generated (algebraic) complete lattice for every equational
theory `T : EqTheory L`. -/
instance instIsCompactlyGenerated (T : EqTheory L) : IsCompactlyGenerated (EqTheoryExt T) where
  exists_isLUB Θ := by
    let S : Set (EqTheoryExt T) :=
      {Ψ | ∃ e ∈ Θ.val, Ψ = ⟨T ⊔ EqTheory.closure {e}, le_sup_left⟩}
    refine ⟨S, ?_, ?_⟩
    · rintro _ ⟨e, _, rfl⟩
      exact isCompactElement_sup_left
        (EqTheory.isCompactElement_closure_of_finite (Set.finite_singleton e))
    · rw [isLUB_iff_sSup_eq]
      refine le_antisymm ?_ ?_
      · refine sSup_le ?_
        rintro _ ⟨e, he, rfl⟩
        exact le_iff.mpr (sup_le Θ.le_val
          (EqTheory.closure_le.mpr (Set.singleton_subset_iff.mpr he)))
      · rw [le_iff]
        intro e he
        have hle : T ⊔ EqTheory.closure {e} ≤ (sSup S).val :=
          le_iff.mp (le_sSup (show ⟨T ⊔ EqTheory.closure {e}, le_sup_left⟩ ∈ S from ⟨e, he, rfl⟩))
        have hsub : (EqTheory.closure {e} : Set L.FinEquation) ⊆
            (T ⊔ EqTheory.closure {e} : EqTheory L) :=
          SetLike.coe_subset_coe.mpr le_sup_right
        exact hle (hsub (EqTheory.subset_closure {e} (Set.mem_singleton e)))

end Lattice

end EqTheoryExt

/-! ### Base-Case Realizations and Sharpness of Compact Top -/

section Witnesses

private def emptyLanguageU : Language.{u, v} where
  Functions _ := PEmpty
  Relations _ := PEmpty

private instance instIsAlgebraicEmptyLanguageU : emptyLanguageU.{u, v}.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

private lemma derives_empty_var_eq {n : ℕ} {i j : Fin n}
    (h : Derives (∅ : Set emptyLanguageU.{u, v}.FinEquation) (Term.var i) (Term.var j)) :
    i = j := by
  let _ : emptyLanguageU.{u, v}.Structure Bool := ⟨fun f _ ↦ f.elim, fun r _ ↦ r.elim⟩
  have hsat : SatisfiesEquation Bool
      (Term.var i : emptyLanguageU.{u, v}.Term (Fin n)) (Term.var j) :=
    h.sound fun _ he ↦ False.elim he
  simpa only [Term.realize_var, decide_true, decide_eq_true_eq] using
    satisfiesEquation_iff.mp hsat (fun a ↦ decide (a = j))

private lemma eqTheory_empty_eq_bot_or_top (T : EqTheory emptyLanguageU.{u, v}) :
    T = ⊥ ∨ T = ⊤ := by
  by_cases h : ∀ e ∈ T, e.2.1 = e.2.2
  · left
    refine le_antisymm (fun e he ↦ ?_) bot_le
    rw [EqTheory.mem_bot_iff, h e he]
    exact Derives.refl _
  · right
    push Not at h
    obtain ⟨⟨n, s, t⟩, hmem, hne⟩ := h
    cases s with
    | func f _ => exact f.elim
    | var i =>
      cases t with
      | func f _ => exact f.elim
      | var j =>
        have hij : i ≠ j := fun hij ↦ hne (congrArg Term.var hij)
        refine le_antisymm le_top ?_
        rw [EqTheory.top_eq_closure_collapseEquation, EqTheory.closure_le,
          Set.singleton_subset_iff]
        classical
        let σ : Fin n → emptyLanguageU.{u, v}.Term (Fin 2) :=
          fun a ↦ if a = i then Term.var 0 else Term.var 1
        have hder := Derives.of_mem hmem σ
        rw [EqTheory.collapseEquation_def]
        exact T.derives_mem (by simpa only [Term.subst, σ, ↓reduceIte, hij.symm] using hder)

private lemma bot_lt_top_eqTheory_empty : (⊥ : EqTheory emptyLanguageU.{u, v}) < ⊤ := by
  refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
  have hmem :
      EqTheory.collapseEquation emptyLanguageU.{u, v} ∈ (⊥ : EqTheory emptyLanguageU.{u, v}) :=
    hEq ▸ EqTheory.mem_top _
  exact Fin.zero_ne_one (derives_empty_var_eq (EqTheory.mem_bot_iff.mp hmem))

private lemma countable_emptyLanguageU_functions :
    Countable (Σ n, emptyLanguageU.{u, v}.Functions n) := by
  have : IsEmpty (Σ n, emptyLanguageU.{u, v}.Functions n) := ⟨fun x ↦ x.2.elim⟩
  infer_instance

/-- **Base-case witness (1-element lattice)**: there exists a countable algebraic language
`L : Language.{u, v}` and an equational theory `T : EqTheory L` whose extension lattice
`EqTheoryExt T` is order-isomorphic to `PUnit.{u + 1}`. -/
theorem exists_eqTheoryExt_iso_punit :
    ∃ (L : Language.{u, v}), L.IsAlgebraic ∧ Countable (Σ n, L.Functions n) ∧
      ∃ T : EqTheory L, Nonempty (EqTheoryExt T ≃o PUnit.{u + 1}) := by
  refine ⟨emptyLanguageU.{u, v}, instIsAlgebraicEmptyLanguageU.{u, v},
    countable_emptyLanguageU_functions.{u, v}, ⊤, ⟨?_⟩⟩
  refine
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ ⊤
      left_inv := fun Θ ↦ EqTheoryExt.ext (le_antisymm le_top Θ.le_val).symm
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {Θ₁ Θ₂} ↦ ?_ }
  have h1 : Θ₁ = ⊤ := EqTheoryExt.ext (le_antisymm le_top Θ₁.le_val)
  have h2 : Θ₂ = ⊤ := EqTheoryExt.ext (le_antisymm le_top Θ₂.le_val)
  subst h1; subst h2; simp

/-- **Base-case witness (2-element chain)**: over the empty algebraic language of signature
universe `(u, v)`, the extension lattice `EqTheoryExt ⊥` is order-isomorphic to `Bool`. -/
theorem exists_eqTheoryExt_iso_bool :
    ∃ (L : Language.{u, v}), L.IsAlgebraic ∧ Countable (Σ n, L.Functions n) ∧
      ∃ T : EqTheory L, Nonempty (EqTheoryExt T ≃o Bool) := by
  classical
  refine ⟨emptyLanguageU.{u, v}, instIsAlgebraicEmptyLanguageU.{u, v},
    countable_emptyLanguageU_functions.{u, v}, ⊥, ⟨?_⟩⟩
  have hlt : (⊥ : EqTheory emptyLanguageU.{u, v}) < ⊤ := bot_lt_top_eqTheory_empty.{u, v}
  have hne : (⊥ : EqTheory emptyLanguageU.{u, v}) ≠ ⊤ := hlt.ne
  refine
    { toFun := fun Θ ↦ decide (Θ.val = ⊤)
      invFun := fun b ↦ if b then ⊤ else ⊥
      left_inv := fun Θ ↦ by
        rcases eqTheory_empty_eq_bot_or_top Θ.val with h | h
        · ext; simp [h, hne]
        · ext; simp [h]
      right_inv := fun b ↦ by cases b <;> simp [hne]
      map_rel_iff' := fun {Θ₁ Θ₂} ↦ ?_ }
  rcases eqTheory_empty_eq_bot_or_top Θ₁.val with h1 | h1 <;>
    rcases eqTheory_empty_eq_bot_or_top Θ₂.val with h2 | h2
  · simp [EqTheoryExt.le_iff, h1, h2]
  · simp [EqTheoryExt.le_iff, h1, h2, hne]
  · simp [EqTheoryExt.le_iff, h1, h2, hne, hlt.not_ge]
  · simp [EqTheoryExt.le_iff, h1, h2]

/-- In the powerset lattice `Set ℕ`, the top element `Set.univ` is not compact. -/
theorem not_isCompactElement_top_set_nat : ¬ IsCompactElement (⊤ : Set ℕ) := by
  intro hcomp
  have hle : (⊤ : Set ℕ) ≤ ⨆ n : ℕ, ({n} : Set ℕ) :=
    fun n _ ↦ Set.mem_iUnion.mpr ⟨n, Set.mem_singleton n⟩
  obtain ⟨F, hF⟩ := hcomp.exists_finset_of_le_iSup (fun n : ℕ ↦ ({n} : Set ℕ)) hle
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset F
  exact hm (by simpa [Set.iSup_eq_iUnion] using hF (Set.mem_univ m))

/-- **Compactness-sharpness theorem**: `Set ℕ` is a completely distributive, compactly generated
complete lattice, yet it is not order-isomorphic to `EqTheoryExt T` for any first-order language
`L` and any equational theory `T : EqTheory L`. -/
theorem not_exists_eqTheoryExt_iso_set_nat :
    ¬ ∃ (L : Language.{u, v}) (T : EqTheory L), Nonempty (EqTheoryExt T ≃o Set ℕ) := by
  rintro ⟨L, T, ⟨e⟩⟩
  have hcomp : IsCompactElement (e ⊤) := e.isCompactElement (EqTheoryExt.isCompactElement_top T)
  rw [e.map_top] at hcomp
  exact not_isCompactElement_top_set_nat hcomp

end Witnesses

end FirstOrder.Language
