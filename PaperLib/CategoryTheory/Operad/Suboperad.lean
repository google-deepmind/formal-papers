/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Operad.PartialComposition

/-!
# Suboperads and Partial-Composition Closure

This module develops coordinate-free suboperads `CategoryTheory.Operad.Suboperad O` of a symmetric
operad `O : Operad.{v}`, their underlying operads `S.toOperad` and faithful monomorphic inclusions
`S.subtype : S.toOperad ⟶ O`, and Markl's suboperad generation criterion `Suboperad.ofPartialComp`
(together with its positive-arity specialization `Suboperad.ofPosPartialComp`), showing by
finite-set grafting induction that closure under `O.unit`, bijection reindexing `O.reindex`, and
slotwise partial composition `O.partialComp` implies closure under full simultaneous composition
`O.comp` without any nonemptiness assumptions on input sets. Concrete universe-polymorphic and
arithmetic examples establish nontriviality and exact hypothesis sharpness. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `CategoryTheory.Operad.Suboperad`: coordinate-free suboperad of a symmetric operad
  `O : Operad.{v}`.
* `CategoryTheory.Operad.topSuboperad`: full suboperad of `O` containing every operation.
* `CategoryTheory.Operad.Suboperad.arity`: standard `n`-ary operation subset
  `S.carrier (Fin n)`.
* `CategoryTheory.Operad.Suboperad.toOperad`, `CategoryTheory.Operad.Suboperad.subtype`:
  restricted symmetric operad structure on a suboperad and its canonical inclusion operad morphism
  `S.toOperad ⟶ O`.
* `CategoryTheory.Operad.Suboperad.ofPartialComp`,
  `CategoryTheory.Operad.Suboperad.ofPosPartialComp`: suboperad and positive-arity suboperad
  constructors from closure under `unit`, `reindex`, and `partialComp`.
* `CategoryTheory.Operad.commPosSuboperad`, `CategoryTheory.Operad.commPosSuboperadIso`,
  `CategoryTheory.Operad.monotoneSuboperad`, `CategoryTheory.Operad.natBoundedPosCarrier`:
  positive commutative and monotone endomorphism suboperads together with the `[0, 1] → [0, 2]`
  sharpness carrier on `ℕ`.

## Main results

* `CategoryTheory.Operad.Suboperad.ext`, `CategoryTheory.Operad.Suboperad.ext_arity`,
  `CategoryTheory.Operad.Suboperad.reindex_mem_iff`,
  `CategoryTheory.Operad.Suboperad.partialComp_mem`: extensionality across finite input sets or
  standard arities `Fin n`, equivariance of membership, and closure under Markl's partial
  composition.
* `CategoryTheory.Operad.Suboperad.subtype_app_injective`,
  `CategoryTheory.Operad.Suboperad.instMonoSubtype`,
  `CategoryTheory.Operad.Suboperad.isIso_subtype_iff`: faithfulness, monomorphicity, and the
  full-suboperad isomorphism criterion for `S.subtype`.
* `CategoryTheory.Operad.Suboperad.ofPartialComp_carrier`,
  `CategoryTheory.Operad.Suboperad.ofPosPartialComp_carrier_empty`,
  `CategoryTheory.Operad.Suboperad.ofPosPartialComp_carrier_of_nonempty`: carrier recovery for
  partial-composition and positive-arity suboperad generation.
* `CategoryTheory.Operad.not_isIso_subtype_commPosSuboperad`,
  `CategoryTheory.Operad.add_mem_monotoneSuboperad_nat`,
  `CategoryTheory.Operad.not_isIso_subtype_monotoneSuboperad_nat`,
  `CategoryTheory.Operad.not_exists_suboperad_natBoundedPosCarrier`,
  `CategoryTheory.Operad.exists_unit_reindex_closed_not_partialComp_closed`: properness witnesses
  and hypothesis sharpness for partial-composition closure.

## References

* J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften
  346, Springer-Verlag, Berlin, Heidelberg, 2012, Ch. 5, §§5.1–5.3,
  `doi:10.1007/978-3-642-30362-3`.
* M. Markl, S. Shnider, and J. Stasheff, *Operads in Algebra, Topology and Physics*, Mathematical
  Surveys and Monographs 96, American Mathematical Society, Providence, RI, 2002, Ch. I, §§1.1–1.3,
  `doi:10.1090/surv/096`.
* T. Leinster, *Higher Operads, Higher Categories*, London Mathematical Society Lecture Note Series
  298, Cambridge University Press, 2004, Chapters 1–2, ISBN 978-0-521-53215-0.
* M. Markl, *Operads and PROPs*, in *Handbook of Algebra*, Vol. 5 (ed. M. Hazewinkel),
  Elsevier/North-Holland, Amsterdam, 2008, pp. 87–140, §2.
* J. P. May, *The Geometry of Iterated Loop Spaces*, Lecture Notes in Mathematics 271,
  Springer-Verlag, Berlin, 1972, Ch. 1, §1.
* Markus Linckelmann, *The operad of Latin hypercubes*, arXiv:2402.19077 (2024) (source licensed
  under CC BY 4.0).

## Tags

operad, suboperad, partial composition, Markl operad, endomorphism operad
-/

public section

namespace CategoryTheory

universe v

namespace Operad

/-- A suboperad of a coordinate-free symmetric operad `O : Operad.{v}`, consisting of a subset
`carrier I ⊆ O.Op I` for every finite input set `I` containing `O.unit` and closed under bijection
reindexing and simultaneous operadic composition. -/
structure Suboperad (O : Operad.{v}) : Type (max 1 v) where
  /-- Subset of `I`-ary operations belonging to the suboperad on each finite input set `I`. -/
  carrier : (I : Type) → [Finite I] → Set (O.Op I)
  /-- The unary identity operation `O.unit` belongs to `carrier PUnit`. -/
  unit_mem' : O.unit ∈ carrier PUnit
  /-- Contravariant reindexing along any bijection of finite sets preserves membership. -/
  reindex_mem' : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) {θ : O.Op I},
    θ ∈ carrier I → O.reindex e θ ∈ carrier I'
  /-- Simultaneous operadic composition preserves membership. -/
  comp_mem' : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {θ : O.Op I} {φ : ∀ i, O.Op (J i)},
    θ ∈ carrier I → (∀ i, φ i ∈ carrier (J i)) → O.comp θ φ ∈ carrier (Σ i, J i)

/-- The full (top) suboperad of `O`, containing every `I`-ary operation on every finite input set
`I`. -/
@[expose] def topSuboperad (O : Operad.{v}) : Suboperad O where
  carrier _ := Set.univ
  unit_mem' := trivial
  reindex_mem' {_ _} _ _ _ {_} _ := trivial
  comp_mem' _ _ := trivial

/-- Unfolding definition of `Operad.topSuboperad`. -/
lemma topSuboperad_def (O : Operad.{v}) :
    topSuboperad O =
      ⟨fun _ _ ↦ Set.univ, trivial, fun {_ _} _ _ _ {_} _ ↦ trivial, fun _ _ ↦ trivial⟩ := rfl

/-- Every component subset of `topSuboperad O` is `Set.univ`. -/
@[simp, grind =]
lemma topSuboperad_carrier (O : Operad.{v}) (I : Type) [Finite I] :
    (topSuboperad O).carrier I = Set.univ := rfl

namespace Suboperad

section BasicAPI

variable {O : Operad.{v}}

/-- Two suboperads of `O` are equal if and only if they contain the same `I`-ary operations on
every finite input set `I`. -/
@[ext]
theorem ext {S₁ S₂ : Suboperad O}
    (h : ∀ {I : Type} [Finite I] (θ : O.Op I), θ ∈ S₁.carrier I ↔ θ ∈ S₂.carrier I) :
    S₁ = S₂ := by
  cases S₁; cases S₂; congr
  funext I _; exact Set.ext h

/-- The operadic unit `O.unit` belongs to every suboperad `S`. -/
@[simp, grind ←]
theorem unit_mem (S : Suboperad O) : O.unit ∈ S.carrier PUnit :=
  S.unit_mem'

/-- Reindexing an operation in `S` along a bijection `e : I' ≃ I` remains in `S`. -/
theorem reindex_mem (S : Suboperad O) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) {θ : O.Op I} (hθ : θ ∈ S.carrier I) :
    O.reindex e θ ∈ S.carrier I' :=
  S.reindex_mem' e hθ

/-- Simultaneous composition of an outer operation in `S` with an inner family in `S` remains in
`S`. -/
theorem comp_mem (S : Suboperad O) {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)] {θ : O.Op I} {φ : ∀ i, O.Op (J i)}
    (hθ : θ ∈ S.carrier I) (hφ : ∀ i, φ i ∈ S.carrier (J i)) :
    O.comp θ φ ∈ S.carrier (Σ i, J i) :=
  S.comp_mem' hθ hφ

/-- Markl's partial composition `O.partialComp θ i₀ φ` preserves membership in any suboperad `S`. -/
theorem partialComp_mem (S : Suboperad O) {I J : Type} [Finite I] [Finite J]
    {θ : O.Op I} (hθ : θ ∈ S.carrier I) (i₀ : I) {φ : O.Op J} (hφ : φ ∈ S.carrier J) :
    O.partialComp θ i₀ φ ∈ S.carrier (GraftIndex I i₀ J) := by
  rw [O.partialComp_def]
  refine S.reindex_mem (graftSigmaEquiv I i₀ J) (S.comp_mem hθ fun i ↦ ?_)
  classical
  by_cases h : i = i₀
  · rw [partialCompFamily_of_eq O h]
    exact S.reindex_mem _ hφ
  · rw [partialCompFamily_of_ne O h]
    exact S.reindex_mem _ S.unit_mem

/-- If `O.reindex e θ` belongs to `S`, then `θ` itself belongs to `S`. -/
theorem mem_of_reindex (S : Suboperad O) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) {θ : O.Op I} (h : O.reindex e θ ∈ S.carrier I') :
    θ ∈ S.carrier I := by
  have h' := S.reindex_mem e.symm h
  rwa [O.reindex_symm_reindex] at h'

/-- Reindexing along a bijection `e : I' ≃ I` preserves and reflects membership in `S`. -/
@[simp, grind =]
theorem reindex_mem_iff (S : Suboperad O) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) {θ : O.Op I} :
    O.reindex e θ ∈ S.carrier I' ↔ θ ∈ S.carrier I :=
  ⟨S.mem_of_reindex e, S.reindex_mem e⟩

/-- Standard `n`-ary operation subset `S.carrier (Fin n) ⊆ O.arity n` of a suboperad `S`. -/
abbrev arity (S : Suboperad O) (n : ℕ) : Set (O.arity n) :=
  S.carrier (Fin n)

/-- Unfolding definition of `Suboperad.arity`. -/
lemma arity_def (S : Suboperad O) (n : ℕ) : S.arity n = S.carrier (Fin n) := rfl

/-- Two suboperads of `O` coincide as soon as their standard `n`-ary subsets `S.arity n` agree for
all `n : ℕ`. -/
theorem ext_arity {S₁ S₂ : Suboperad O} (h : ∀ n : ℕ, S₁.arity n = S₂.arity n) :
    S₁ = S₂ := by
  ext I _ θ
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  rw [← S₁.reindex_mem_iff e.symm, ← S₂.reindex_mem_iff e.symm, ← arity_def, ← arity_def, h n]

/-- Underlying symmetric operad of a suboperad `S : Suboperad O`, with `I`-ary operations
`S.carrier I` and restricted operadic unit, reindexing, and simultaneous composition. -/
@[expose] def toOperad (S : Suboperad O) : Operad.{v} where
  Op I := S.carrier I
  unit := ⟨O.unit, S.unit_mem⟩
  reindex e θ := ⟨O.reindex e θ.val, S.reindex_mem e θ.property⟩
  comp θ φ := ⟨O.comp θ.val (fun i ↦ (φ i).val), S.comp_mem θ.property (fun i ↦ (φ i).property)⟩
  reindex_refl θ := Subtype.ext (O.reindex_refl θ.val)
  reindex_trans e₁ e₂ θ := Subtype.ext (O.reindex_trans e₁ e₂ θ.val)
  comp_assoc θ φ ψ := Subtype.ext
    (O.comp_assoc θ.val (fun i ↦ (φ i).val) (fun i j ↦ (ψ i j).val))
  unit_comp φ := Subtype.ext (O.unit_comp φ.val)
  comp_unit θ := Subtype.ext (O.comp_unit θ.val)
  reindex_comp := fun {_ _ _ _} σ {_ _} θ φ ↦ Subtype.ext
    (O.reindex_comp σ θ.val (fun i ↦ (φ i).val))
  comp_reindex τ θ φ := Subtype.ext
    (O.comp_reindex τ θ.val (fun i ↦ (φ i).val))

/-- Unfolding of the operation types of `S.toOperad`. -/
lemma toOperad_op (S : Suboperad O) (I : Type) [Finite I] :
    S.toOperad.Op I = S.carrier I := rfl

/-- The unit operation of `S.toOperad` is `⟨O.unit, S.unit_mem⟩`. -/
@[simp, grind =]
lemma toOperad_unit (S : Suboperad O) :
    S.toOperad.unit = ⟨O.unit, S.unit_mem⟩ := rfl

/-- Reindexing in `S.toOperad` restricts `O.reindex` to `S.carrier`. -/
@[simp, grind =]
lemma toOperad_reindex (S : Suboperad O) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : S.toOperad.Op I) :
    S.toOperad.reindex e θ = ⟨O.reindex e θ.val, S.reindex_mem e θ.property⟩ := rfl

/-- Simultaneous composition in `S.toOperad` restricts `O.comp` to `S.carrier`. -/
@[simp, grind =]
lemma toOperad_comp (S : Suboperad O) {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)] (θ : S.toOperad.Op I)
    (φ : ∀ i, S.toOperad.Op (J i)) :
    S.toOperad.comp θ φ =
      ⟨O.comp θ.val (fun i ↦ (φ i).val), S.comp_mem θ.property (fun i ↦ (φ i).property)⟩ := rfl

/-- Canonical faithful inclusion operad morphism `S.toOperad ⟶ O` projecting subtypes to
`O.Op I`. -/
@[expose] def subtype (S : Suboperad O) : S.toOperad ⟶ O where
  app θ := θ.val
  map_unit := rfl
  map_reindex _ _ := rfl
  map_comp _ _ := rfl

/-- Unfolding definition of `Suboperad.subtype`. -/
lemma subtype_def (S : Suboperad O) :
    S.subtype = ⟨fun θ ↦ θ.val, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

/-- Component evaluation of `S.subtype` sends an operation in `S.toOperad` to its underlying
element of `O.Op I`. -/
@[simp, grind =]
lemma subtype_app (S : Suboperad O) {I : Type} [Finite I] (θ : S.toOperad.Op I) :
    S.subtype.app θ = θ.val := rfl

/-- Partial composition in `S.toOperad` restricts `O.partialComp` to `S.carrier`. -/
@[simp, grind =]
theorem toOperad_partialComp (S : Suboperad O) {I J : Type} [Finite I] [Finite J]
    (θ : S.toOperad.Op I) (i₀ : I) (φ : S.toOperad.Op J) :
    S.toOperad.partialComp θ i₀ φ =
      ⟨O.partialComp θ.val i₀ φ.val, S.partialComp_mem θ.property i₀ φ.property⟩ :=
  Subtype.ext (S.subtype.map_partialComp θ i₀ φ)

/-- Every component of `S.subtype` on a finite input set `I` is injective. -/
theorem subtype_app_injective (S : Suboperad O) (I : Type) [Finite I] :
    Function.Injective (S.subtype.app (I := I)) :=
  Subtype.val_injective

/-- The canonical inclusion morphism `S.subtype : S.toOperad ⟶ O` of any suboperad is a
monomorphism in `Operad.{v}`. -/
instance instMonoSubtype (S : Suboperad O) : Mono S.subtype :=
  mono_of_injective_arity S.subtype fun n ↦ S.subtype_app_injective (Fin n)

/-- The canonical inclusion `S.subtype : S.toOperad ⟶ O` is an isomorphism in `Operad.{v}` if and
only if `S` is the full suboperad `topSuboperad O`. -/
theorem isIso_subtype_iff (S : Suboperad O) :
    IsIso S.subtype ↔ S = topSuboperad O := by
  rw [isIso_iff_bijective_app]
  constructor
  · intro h
    ext I _ θ
    simp only [topSuboperad_carrier, Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := (h I).2 θ
    exact x.property
  · rintro rfl I _
    exact ⟨(topSuboperad O).subtype_app_injective I, fun θ ↦ ⟨⟨θ, trivial⟩, rfl⟩⟩

end BasicAPI

section OfPartialComp

private inductive GraftedSlot {I : Type} (J : I → Type) (s : Finset I) (i : I) : Type
  | active : i ∈ s → J i → GraftedSlot J s i
  | idle : i ∉ s → GraftedSlot J s i

private def graftedSlotActiveEquiv {I : Type} {J : I → Type} {s : Finset I} {i : I}
    (hi : i ∈ s) : GraftedSlot J s i ≃ J i where
  toFun
    | .active _ j => j
    | .idle hni => False.elim (hni hi)
  invFun := .active hi
  left_inv
    | .active _ _ => rfl
    | .idle hni => False.elim (hni hi)
  right_inv _ := rfl

private def graftedSlotIdleEquiv {I : Type} {J : I → Type} {s : Finset I} {i : I}
    (hni : i ∉ s) : GraftedSlot J s i ≃ PUnit where
  toFun
    | .active hi _ => False.elim (hni hi)
    | .idle _ => PUnit.unit
  invFun _ := .idle hni
  left_inv
    | .active hi _ => False.elim (hni hi)
    | .idle _ => rfl
  right_inv _ := rfl

private instance instFiniteGraftedSlot {I : Type} (J : I → Type) [∀ i, Finite (J i)]
    (s : Finset I) (i : I) : Finite (GraftedSlot J s i) := by
  classical
  by_cases hi : i ∈ s
  · exact Finite.of_equiv (J i) (graftedSlotActiveEquiv hi).symm
  · exact Finite.of_equiv PUnit (graftedSlotIdleEquiv hi).symm

private noncomputable def graftedOp (O : Operad.{v}) {I : Type} (J : I → Type)
    [∀ i, Finite (J i)] (φ : ∀ i, O.Op (J i)) (s : Finset I) (i : I) :
    O.Op (GraftedSlot J s i) := by
  classical
  exact if hi : i ∈ s then O.reindex (graftedSlotActiveEquiv hi) (φ i)
  else O.reindex (graftedSlotIdleEquiv hi) O.unit

private lemma graftedOp_of_mem (O : Operad.{v}) {I : Type} (J : I → Type) [∀ i, Finite (J i)]
    (φ : ∀ i, O.Op (J i)) {s : Finset I} {i : I} (hi : i ∈ s) :
    graftedOp O J φ s i = O.reindex (graftedSlotActiveEquiv hi) (φ i) := by
  classical
  change (if h : i ∈ s then _ else _) = _
  simp only [hi, ↓reduceDIte]

private lemma graftedOp_of_notMem (O : Operad.{v}) {I : Type} (J : I → Type) [∀ i, Finite (J i)]
    (φ : ∀ i, O.Op (J i)) {s : Finset I} {i : I} (hni : i ∉ s) :
    graftedOp O J φ s i = O.reindex (graftedSlotIdleEquiv hni) O.unit := by
  classical
  change (if h : i ∈ s then _ else _) = _
  simp only [hni, ↓reduceDIte]

private lemma mem_of_reindex_closed {O : Operad.{v}}
    (carrier : (I : Type) → [Finite I] → Set (O.Op I))
    (hreindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) {θ : O.Op I},
      θ ∈ carrier I → O.reindex e θ ∈ carrier I')
    {A B : Type} [Finite A] [Finite B] (e : A ≃ B) {x : O.Op B}
    (hx : O.reindex e x ∈ carrier A) : x ∈ carrier B := by
  have h' := hreindex e.symm hx
  rwa [O.reindex_symm_reindex] at h'

private lemma graftedOp_eq_reindex_insert_of_ne (O : Operad.{v}) {I : Type} [DecidableEq I]
    (J : I → Type) [∀ i, Finite (J i)] (φ : ∀ i, O.Op (J i)) {s : Finset I} {i₀ i : I}
    (hne : i ≠ i₀) :
    ∃ σ : GraftedSlot J s i ≃ GraftedSlot J (insert i₀ s) i,
      graftedOp O J φ s i = O.reindex σ (graftedOp O J φ (insert i₀ s) i) := by
  classical
  by_cases his : i ∈ s
  · have hins : i ∈ insert i₀ s := Finset.mem_insert_of_mem his
    refine ⟨(graftedSlotActiveEquiv his).trans (graftedSlotActiveEquiv hins).symm, ?_⟩
    rw [graftedOp_of_mem O J φ his, graftedOp_of_mem O J φ hins, O.reindex_trans,
      O.reindex_symm_reindex]
  · have hnins : i ∉ insert i₀ s := fun hm ↦ (Finset.mem_insert.mp hm).elim hne his
    refine ⟨(graftedSlotIdleEquiv his).trans (graftedSlotIdleEquiv hnins).symm, ?_⟩
    rw [graftedOp_of_notMem O J φ his, graftedOp_of_notMem O J φ hnins, O.reindex_trans,
      O.reindex_symm_reindex]

private lemma graftedOp_insert_comp_self (O : Operad.{v}) {I : Type} [DecidableEq I]
    (J : I → Type) [∀ i, Finite (J i)] (φ : ∀ i, O.Op (J i)) {s : Finset I} {i₀ : I}
    (hi₀ : i₀ ∉ s) :
    ∃ τ : (Σ x : GraftedSlot J s i₀,
        partialCompSlot (Σ i', GraftedSlot J s i') ⟨i₀, .idle hi₀⟩ (J i₀) ⟨i₀, x⟩) ≃
      GraftedSlot J (insert i₀ s) i₀,
      O.comp (graftedOp O J φ s i₀)
          (fun x ↦ partialCompFamily O (⟨i₀, .idle hi₀⟩ : Σ i', GraftedSlot J s i')
            (φ i₀) ⟨i₀, x⟩) =
        O.reindex τ (graftedOp O J φ (insert i₀ s) i₀) := by
  let p₀ : Σ i', GraftedSlot J s i' := ⟨i₀, .idle hi₀⟩
  have hp : ∀ x : GraftedSlot J s i₀, (⟨i₀, x⟩ : Σ i', GraftedSlot J s i') = p₀ := fun x ↦ by
    cases x with
    | active his _ => exact False.elim (hi₀ his)
    | idle _ => rfl
  have hfam : (fun x : GraftedSlot J s i₀ ↦ partialCompFamily O p₀ (φ i₀) ⟨i₀, x⟩) =
      fun x ↦ O.reindex (partialCompSlotEquivOfEq (hp x) (J i₀)) (φ i₀) :=
    funext fun x ↦ partialCompFamily_of_eq O (hp x) (φ i₀)
  have hins : i₀ ∈ insert i₀ s := Finset.mem_insert_self i₀ s
  have hφ_eq : φ i₀ = O.reindex (graftedSlotActiveEquiv hins).symm
      (graftedOp O J φ (insert i₀ s) i₀) := by
    rw [graftedOp_of_mem O J φ hins, O.reindex_symm_reindex]
  refine ⟨(((Equiv.sigmaCongrRight fun x ↦ partialCompSlotEquivOfEq (hp x) (J i₀)).trans
      (@Equiv.sigmaCongrLeft _ _ (fun _ : PUnit.{1} ↦ J i₀)
        (graftedSlotIdleEquiv hi₀))).trans
      (Equiv.uniqueSigma (α := PUnit.{1}) (fun _ ↦ J i₀))).trans
      (graftedSlotActiveEquiv hins).symm, ?_⟩
  rw [hfam, O.comp_reindex, graftedOp_of_notMem O J φ hi₀,
    O.reindex_comp (graftedSlotIdleEquiv hi₀) O.unit (fun _ : PUnit.{1} ↦ φ i₀),
    O.comp_unit_left, hφ_eq, ← O.reindex_trans, ← O.reindex_trans, ← O.reindex_trans]

private lemma graftedOp_insert_comp_ne (O : Operad.{v}) {I : Type} [DecidableEq I]
    (J : I → Type) [∀ i, Finite (J i)] (φ : ∀ i, O.Op (J i)) {s : Finset I} {i₀ i : I}
    (hi₀ : i₀ ∉ s) (hne : i ≠ i₀) :
    ∃ τ : (Σ x : GraftedSlot J s i,
        partialCompSlot (Σ i', GraftedSlot J s i') ⟨i₀, .idle hi₀⟩ (J i₀) ⟨i, x⟩) ≃
      GraftedSlot J (insert i₀ s) i,
      O.comp (graftedOp O J φ s i)
          (fun x ↦ partialCompFamily O (⟨i₀, .idle hi₀⟩ : Σ i', GraftedSlot J s i')
            (φ i₀) ⟨i, x⟩) =
        O.reindex τ (graftedOp O J φ (insert i₀ s) i) := by
  let p₀ : Σ i', GraftedSlot J s i' := ⟨i₀, .idle hi₀⟩
  have hp_ne : ∀ x : GraftedSlot J s i, (⟨i, x⟩ : Σ i', GraftedSlot J s i') ≠ p₀ :=
    fun _ heq ↦ hne (Sigma.mk.inj heq).1
  have hfam : (fun x : GraftedSlot J s i ↦ partialCompFamily O p₀ (φ i₀) ⟨i, x⟩) =
      fun x ↦ O.reindex (partialCompSlotEquivOfNe (hp_ne x) (J i₀)) O.unit :=
    funext fun x ↦ partialCompFamily_of_ne O (hp_ne x) (φ i₀)
  obtain ⟨σ, hslot⟩ := graftedOp_eq_reindex_insert_of_ne O J φ hne
  refine ⟨((Equiv.sigmaCongrRight fun x ↦ partialCompSlotEquivOfNe (hp_ne x) (J i₀)).trans
      (Equiv.sigmaPUnit (GraftedSlot J s i))).trans σ, ?_⟩
  rw [hfam, O.comp_reindex, O.comp_unit_right, hslot, ← O.reindex_trans, ← O.reindex_trans]

private lemma grafted_comp_mem {O : Operad.{v}}
    (carrier : (I : Type) → [Finite I] → Set (O.Op I))
    (hreindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) {θ : O.Op I},
      θ ∈ carrier I → O.reindex e θ ∈ carrier I')
    (hpartial : ∀ {I J : Type} [Finite I] [Finite J] {θ : O.Op I} {φ : O.Op J},
      θ ∈ carrier I → φ ∈ carrier J → ∀ i₀ : I,
        O.partialComp θ i₀ φ ∈ carrier (GraftIndex I i₀ J))
    {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {θ : O.Op I} {φ : ∀ i, O.Op (J i)}
    (hθ : θ ∈ carrier I) (hφ : ∀ i, φ i ∈ carrier (J i)) (s : Finset I) :
    O.comp θ (graftedOp O J φ s) ∈ carrier (Σ i, GraftedSlot J s i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    -- Step 1: On `∅`, every slot holds `O.unit`, so right unitality reduces `O.comp` to `θ`.
    have hfam : graftedOp O J φ ∅ =
        fun i ↦ O.reindex (graftedSlotIdleEquiv (Finset.notMem_empty i)) O.unit :=
      funext fun i ↦ graftedOp_of_notMem O J φ (Finset.notMem_empty i)
    rw [hfam, O.comp_reindex, O.comp_unit_right]
    exact hreindex _ (hreindex _ hθ)
  | insert i₀ s hi₀ ih =>
    -- Step 2: Match each inner slot `(i, x)` after partial grafting at `p₀ = ⟨i₀, .idle hi₀⟩`.
    let p₀ : Σ i', GraftedSlot J s i' := ⟨i₀, .idle hi₀⟩
    have hinner : ∀ i : I,
        ∃ τ : (Σ x : GraftedSlot J s i,
            partialCompSlot (Σ i', GraftedSlot J s i') p₀ (J i₀) ⟨i, x⟩) ≃
          GraftedSlot J (insert i₀ s) i,
          O.comp (graftedOp O J φ s i) (fun x ↦ partialCompFamily O p₀ (φ i₀) ⟨i, x⟩) =
            O.reindex τ (graftedOp O J φ (insert i₀ s) i) := by
      intro i
      by_cases h : i = i₀
      · subst h; exact graftedOp_insert_comp_self O J φ hi₀
      · exact graftedOp_insert_comp_ne O J φ hi₀ h
    choose τ hτ using hinner
    -- Step 3: Apply `hpartial` at `p₀`, reassociate `O.comp`, and strip reindexing equivalences.
    have hstep1 : O.comp (O.comp θ (graftedOp O J φ s))
        (partialCompFamily O p₀ (φ i₀)) ∈ carrier _ := by
      have hstep := hpartial ih (hφ i₀) p₀
      rw [O.partialComp_def] at hstep
      exact mem_of_reindex_closed carrier hreindex _ hstep
    rw [O.comp_assoc θ (graftedOp O J φ s)
      (fun i x ↦ partialCompFamily O p₀ (φ i₀) ⟨i, x⟩)] at hstep1
    have hstep2 := mem_of_reindex_closed carrier hreindex _ hstep1
    rw [funext hτ, O.comp_reindex] at hstep2
    exact mem_of_reindex_closed carrier hreindex _ hstep2

/-- Construct a suboperad `Suboperad O` from a family of subsets closed under `O.unit`, bijection
reindexing `O.reindex`, and Markl's slotwise partial composition `O.partialComp`. -/
@[expose] def ofPartialComp {O : Operad.{v}}
    (carrier : (I : Type) → [Finite I] → Set (O.Op I))
    (hunit : O.unit ∈ carrier PUnit)
    (hreindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) {θ : O.Op I},
      θ ∈ carrier I → O.reindex e θ ∈ carrier I')
    (hpartial : ∀ {I J : Type} [Finite I] [Finite J] {θ : O.Op I} {φ : O.Op J},
      θ ∈ carrier I → φ ∈ carrier J → ∀ i₀ : I,
        O.partialComp θ i₀ φ ∈ carrier (GraftIndex I i₀ J)) : Suboperad O where
  carrier := carrier
  unit_mem' := hunit
  reindex_mem' := hreindex
  comp_mem' := fun {I} _ {J} _ {_ φ} hθ hφ ↦ by
    cases nonempty_fintype I
    have huniv := grafted_comp_mem carrier hreindex hpartial hθ hφ Finset.univ
    have hfam : graftedOp O J φ Finset.univ =
        fun i ↦ O.reindex (graftedSlotActiveEquiv (Finset.mem_univ i)) (φ i) :=
      funext fun i ↦ graftedOp_of_mem O J φ (Finset.mem_univ i)
    rw [hfam, O.comp_reindex] at huniv
    have hback := hreindex
      (Equiv.sigmaCongrRight fun i ↦ graftedSlotActiveEquiv (Finset.mem_univ i)).symm huniv
    rwa [O.reindex_symm_reindex] at hback

/-- Unfolding of the carrier subsets of `Suboperad.ofPartialComp`. -/
@[simp, grind =]
lemma ofPartialComp_carrier {O : Operad.{v}}
    (carrier : (I : Type) → [Finite I] → Set (O.Op I))
    (hunit : O.unit ∈ carrier PUnit)
    (hreindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) {θ : O.Op I},
      θ ∈ carrier I → O.reindex e θ ∈ carrier I')
    (hpartial : ∀ {I J : Type} [Finite I] [Finite J] {θ : O.Op I} {φ : O.Op J},
      θ ∈ carrier I → φ ∈ carrier J → ∀ i₀ : I,
        O.partialComp θ i₀ φ ∈ carrier (GraftIndex I i₀ J))
    (I : Type) [Finite I] :
    (ofPartialComp carrier hunit hreindex hpartial).carrier I = carrier I := rfl

/-- Construct a positive-arity suboperad `Suboperad O` (with empty nullary component) from subsets
`posCarrier I ⊆ O.Op I` defined on nonempty finite sets `[Finite I] [Nonempty I]` that contain
`O.unit` and are closed under bijection reindexing and partial composition of nonempty arities. -/
@[expose] def ofPosPartialComp {O : Operad.{v}}
    (posCarrier : (I : Type) → [Finite I] → [Nonempty I] → Set (O.Op I))
    (hunit : O.unit ∈ posCarrier PUnit)
    (hreindex : ∀ {I I' : Type} [Finite I] [Finite I'] [Nonempty I] [Nonempty I']
      (e : I' ≃ I) {θ : O.Op I}, θ ∈ posCarrier I → O.reindex e θ ∈ posCarrier I')
    (hpartial : ∀ {I J : Type} [Finite I] [Finite J] [Nonempty I] [Nonempty J]
      {θ : O.Op I} {φ : O.Op J}, θ ∈ posCarrier I → φ ∈ posCarrier J → ∀ i₀ : I,
        O.partialComp θ i₀ φ ∈ posCarrier (GraftIndex I i₀ J)) : Suboperad O :=
  ofPartialComp
    (fun I _ ↦ {θ | ∃ h : Nonempty I, have := h; θ ∈ posCarrier I})
    ⟨inferInstance, hunit⟩
    (fun {_ _} _ _ e {_} ⟨hI, hθ⟩ ↦
      have := hI
      have hI' : Nonempty _ := hI.map e.symm
      ⟨hI', hreindex e hθ⟩)
    (fun ⟨hI, hθ⟩ ⟨hJ, hφ⟩ i₀ ↦
      have := hI
      have := hJ
      ⟨hJ.map Sum.inr, hpartial hθ hφ i₀⟩)

/-- On any empty input set `I`, `Suboperad.ofPosPartialComp` has empty operation set `∅`. -/
@[simp, grind =]
theorem ofPosPartialComp_carrier_empty {O : Operad.{v}}
    (posCarrier : (I : Type) → [Finite I] → [Nonempty I] → Set (O.Op I))
    (hunit : O.unit ∈ posCarrier PUnit)
    (hreindex : ∀ {I I' : Type} [Finite I] [Finite I'] [Nonempty I] [Nonempty I']
      (e : I' ≃ I) {θ : O.Op I}, θ ∈ posCarrier I → O.reindex e θ ∈ posCarrier I')
    (hpartial : ∀ {I J : Type} [Finite I] [Finite J] [Nonempty I] [Nonempty J]
      {θ : O.Op I} {φ : O.Op J}, θ ∈ posCarrier I → φ ∈ posCarrier J → ∀ i₀ : I,
        O.partialComp θ i₀ φ ∈ posCarrier (GraftIndex I i₀ J))
    (I : Type) [Finite I] [IsEmpty I] :
    (ofPosPartialComp posCarrier hunit hreindex hpartial).carrier I = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨i⟩, _⟩ ↦ IsEmpty.false i

/-- On any nonempty finite input set `I`, `Suboperad.ofPosPartialComp` recovers `posCarrier I`. -/
@[simp, grind =]
theorem ofPosPartialComp_carrier_of_nonempty {O : Operad.{v}}
    (posCarrier : (I : Type) → [Finite I] → [Nonempty I] → Set (O.Op I))
    (hunit : O.unit ∈ posCarrier PUnit)
    (hreindex : ∀ {I I' : Type} [Finite I] [Finite I'] [Nonempty I] [Nonempty I']
      (e : I' ≃ I) {θ : O.Op I}, θ ∈ posCarrier I → O.reindex e θ ∈ posCarrier I')
    (hpartial : ∀ {I J : Type} [Finite I] [Finite J] [Nonempty I] [Nonempty J]
      {θ : O.Op I} {φ : O.Op J}, θ ∈ posCarrier I → φ ∈ posCarrier J → ∀ i₀ : I,
        O.partialComp θ i₀ φ ∈ posCarrier (GraftIndex I i₀ J))
    (I : Type) [Finite I] [Nonempty I] :
    (ofPosPartialComp posCarrier hunit hreindex hpartial).carrier I = posCarrier I :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hθ⟩ ↦ hθ, fun hθ ↦ ⟨‹Nonempty I›, hθ⟩⟩

end OfPartialComp

end Suboperad

section WitnessesAndSharpness

/-- Positive-arity commutative suboperad `commPosSuboperad : Suboperad comm.{v}`, supported on
nonempty finite input sets. -/
@[expose] def commPosSuboperad : Suboperad comm.{v} :=
  Suboperad.ofPosPartialComp (fun _ _ _ ↦ Set.univ) trivial
    (fun {_ _} _ _ _ _ _ {_} _ ↦ trivial) (fun _ _ _ ↦ trivial)

/-- Membership in `commPosSuboperad.carrier I` is equivalent to `Nonempty I`. -/
@[simp, grind =]
lemma mem_commPosSuboperad_iff {I : Type} [Finite I] (θ : comm.{v}.Op I) :
    θ ∈ commPosSuboperad.{v}.carrier I ↔ Nonempty I :=
  ⟨fun ⟨hI, _⟩ ↦ hI, fun hI ↦ ⟨hI, trivial⟩⟩

/-- Canonical isomorphism `commPosSuboperad.toOperad ≅ commPos` in `Operad.{v}`. -/
@[expose] def commPosSuboperadIso : commPosSuboperad.{v}.toOperad ≅ commPos.{v} :=
  isoMk
    (fun {_} [_] ↦
      { toFun := fun x ↦ ULift.up (PLift.up ((mem_commPosSuboperad_iff x.val).mp x.property))
        invFun := fun y ↦ ⟨PUnit.unit, (mem_commPosSuboperad_iff PUnit.unit).mpr y.down.down⟩
        left_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
        right_inv := fun _ ↦ Subsingleton.elim _ _ })
    (Subsingleton.elim _ _)
    (fun _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ ↦ Subsingleton.elim _ _)

/-- The isomorphism `commPosSuboperadIso` commutes with the canonical inclusions into `comm`. -/
@[simp, grind =]
lemma commPosSuboperadIso_hom_comp_inclusion :
    commPosSuboperadIso.{v}.hom ≫ commPosInclusion.{v} = commPosSuboperad.{v}.subtype := by
  ext; exact Subsingleton.elim _ _

/-- The suboperad inclusion `commPosSuboperad.subtype : commPosSuboperad.toOperad ⟶ comm` is not an
isomorphism in `Operad.{v}` because arity `0` is empty in `commPosSuboperad` and inhabited in
`comm`. -/
theorem not_isIso_subtype_commPosSuboperad : ¬ IsIso commPosSuboperad.{v}.subtype := by
  rw [Suboperad.isIso_subtype_iff]
  intro h
  have hmem : (PUnit.unit : comm.{v}.Op (Fin 0)) ∈ commPosSuboperad.{v}.carrier (Fin 0) := by
    rw [h]; trivial
  obtain ⟨i⟩ := (mem_commPosSuboperad_iff PUnit.unit).mp hmem
  exact Fin.elim0 i

/-- Suboperad of monotone operations inside `typeEnd X` for any preordered carrier `X`, constructed
via `Suboperad.ofPartialComp`. -/
@[expose] def monotoneSuboperad (X : Type v) [Preorder X] : Suboperad (typeEnd X) :=
  Suboperad.ofPartialComp
    (fun _ _ ↦ {θ | Monotone θ})
    (fun _ _ hxy ↦ hxy PUnit.unit)
    (fun {_ _} _ _ e {_} hθ _ _ hxy ↦ hθ fun i ↦ hxy (e.symm i))
    (fun hθ hφ i₀ x y hxy ↦ by
      rw [typeEnd_partialComp_apply, typeEnd_partialComp_apply]
      refine hθ fun i ↦ ?_
      classical
      by_cases h : i = i₀
      · simp only [h, ↓reduceDIte]
        exact hφ fun j ↦ hxy (.inr j)
      · simp only [h, ↓reduceDIte]
        exact hxy (.inl ⟨i, h⟩))

/-- Membership in `(monotoneSuboperad X).carrier I` is `Monotone θ`. -/
@[simp, grind =]
lemma mem_monotoneSuboperad_iff (X : Type v) [Preorder X] {I : Type} [Finite I]
    (θ : (typeEnd X).Op I) :
    θ ∈ (monotoneSuboperad X).carrier I ↔ Monotone θ := Iff.rfl

/-- Binary addition on `ℕ` belongs to `(monotoneSuboperad ℕ).arity 2`. -/
theorem add_mem_monotoneSuboperad_nat :
    (fun x : Fin 2 → ℕ ↦ x 0 + x 1) ∈ (monotoneSuboperad ℕ).arity 2 :=
  fun _ _ hxy ↦ Nat.add_le_add (hxy 0) (hxy 1)

/-- The suboperad inclusion `(monotoneSuboperad ℕ).subtype` into `typeEnd ℕ` is not an isomorphism,
because truncated complement `fun x : Fin 1 → ℕ ↦ 1 - x 0` is not monotone. -/
theorem not_isIso_subtype_monotoneSuboperad_nat :
    ¬ IsIso (monotoneSuboperad ℕ).subtype := by
  rw [Suboperad.isIso_subtype_iff]
  intro h
  have hmem : (fun x : Fin 1 → ℕ ↦ 1 - x 0) ∈ (monotoneSuboperad ℕ).carrier (Fin 1) := by
    rw [h]; trivial
  have hle : (1 : ℕ) ≤ 0 := hmem (a := fun _ ↦ 0) (b := fun _ ↦ 1) (fun _ ↦ Nat.zero_le 1)
  exact Nat.not_succ_le_zero 0 hle

/-- Subset of positive-arity operations in `typeEnd ℕ` sending `[0, 1]`-valued inputs into
`[0, 2]`, used to witness sharpness of partial-composition closure in `Suboperad.ofPartialComp`. -/
@[expose] def natBoundedPosCarrier (I : Type) [Finite I] : Set ((typeEnd ℕ).Op I) :=
  {θ | Nonempty I ∧ ∀ x : I → ℕ, (∀ i, x i ≤ 1) → θ x ≤ 2}

/-- Unfolding definition of `natBoundedPosCarrier`. -/
lemma natBoundedPosCarrier_def (I : Type) [Finite I] :
    natBoundedPosCarrier I = {θ | Nonempty I ∧ ∀ x : I → ℕ, (∀ i, x i ≤ 1) → θ x ≤ 2} := rfl

/-- Membership characterization for `natBoundedPosCarrier I`. -/
lemma mem_natBoundedPosCarrier_iff {I : Type} [Finite I] (θ : (typeEnd ℕ).Op I) :
    θ ∈ natBoundedPosCarrier I ↔ Nonempty I ∧ ∀ x : I → ℕ, (∀ i, x i ≤ 1) → θ x ≤ 2 := Iff.rfl

/-- The unit operation of `typeEnd ℕ` belongs to `natBoundedPosCarrier PUnit`. -/
theorem unit_mem_natBoundedPosCarrier :
    (typeEnd ℕ).unit ∈ natBoundedPosCarrier PUnit :=
  ⟨⟨PUnit.unit⟩, fun _ hx ↦ Nat.le_trans (hx PUnit.unit) (Nat.le_succ 1)⟩

/-- `natBoundedPosCarrier` is closed under contravariant bijection reindexing in `typeEnd ℕ`. -/
theorem reindex_mem_natBoundedPosCarrier {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) {θ : (typeEnd ℕ).Op I} (hθ : θ ∈ natBoundedPosCarrier I) :
    (typeEnd ℕ).reindex e θ ∈ natBoundedPosCarrier I' :=
  ⟨hθ.1.map e.symm, fun x hx ↦ hθ.2 (x ∘ e.symm) fun i ↦ hx (e.symm i)⟩

/-- Binary addition `fun x : Fin 2 → ℕ ↦ x 0 + x 1` belongs to `natBoundedPosCarrier (Fin 2)`. -/
theorem add_mem_natBoundedPosCarrier :
    (fun x : Fin 2 → ℕ ↦ x 0 + x 1) ∈ natBoundedPosCarrier (Fin 2) :=
  ⟨⟨0⟩, fun _ hx ↦ Nat.add_le_add (hx 0) (hx 1)⟩

/-- Partial composition of binary addition with itself at slot `0` in `typeEnd ℕ` escapes
`natBoundedPosCarrier`, evaluating to `3` on the constant-`1` input tuple. -/
theorem partialComp_add_notMem_natBoundedPosCarrier :
    (typeEnd ℕ).partialComp (fun x : Fin 2 → ℕ ↦ x 0 + x 1) 0
      (fun x : Fin 2 → ℕ ↦ x 0 + x 1) ∉
        natBoundedPosCarrier (GraftIndex (Fin 2) 0 (Fin 2)) := by
  intro hmem
  have hval := hmem.2 (fun _ ↦ 1) (fun _ ↦ le_rfl)
  have heval := typeEnd_partialComp_apply ℕ (fun x : Fin 2 → ℕ ↦ x 0 + x 1) 0
    (fun x : Fin 2 → ℕ ↦ x 0 + x 1) (fun _ ↦ 1)
  rw [heval] at hval
  have hne : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [Function.comp_def] at hval
  simp only [hne, ↓reduceDIte] at hval
  exact Nat.not_succ_le_self 2 hval

/-- No suboperad of `typeEnd ℕ` has `natBoundedPosCarrier` as its carrier family. -/
theorem not_exists_suboperad_natBoundedPosCarrier :
    ¬ ∃ S : Suboperad (typeEnd ℕ), ∀ (I : Type) [Finite I], S.carrier I = natBoundedPosCarrier I :=
  fun ⟨S, hS⟩ ↦ by
    have hadd : (fun x : Fin 2 → ℕ ↦ x 0 + x 1) ∈ S.carrier (Fin 2) := by
      rw [hS]; exact add_mem_natBoundedPosCarrier
    have hpc := S.partialComp_mem hadd 0 hadd
    rw [hS] at hpc
    exact partialComp_add_notMem_natBoundedPosCarrier hpc

/-- Sharpness of partial-composition closure in `Suboperad.ofPartialComp`: on `typeEnd ℕ`, there
exists a family of operation subsets containing `unit` and closed under `reindex` that is not
closed under `partialComp`. -/
theorem exists_unit_reindex_closed_not_partialComp_closed :
    ∃ C : (I : Type) → [Finite I] → Set ((typeEnd ℕ).Op I),
      (typeEnd ℕ).unit ∈ C PUnit ∧
      (∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) {θ : (typeEnd ℕ).Op I},
        θ ∈ C I → (typeEnd ℕ).reindex e θ ∈ C I') ∧
      ¬ (∀ {I J : Type} [Finite I] [Finite J] {θ : (typeEnd ℕ).Op I} {φ : (typeEnd ℕ).Op J},
          θ ∈ C I → φ ∈ C J → ∀ i₀ : I,
            (typeEnd ℕ).partialComp θ i₀ φ ∈ C (GraftIndex I i₀ J)) :=
  ⟨natBoundedPosCarrier, unit_mem_natBoundedPosCarrier,
    fun {_ _} _ _ e {_} hθ ↦ reindex_mem_natBoundedPosCarrier e hθ,
    fun hpc ↦ partialComp_add_notMem_natBoundedPosCarrier
      (hpc add_mem_natBoundedPosCarrier add_mem_natBoundedPosCarrier 0)⟩

end WitnessesAndSharpness

end Operad

end CategoryTheory
