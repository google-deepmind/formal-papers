module

public import PaperLib.Logic.AlgebraicLogic.TermFilters
public import PaperLib.Algebra.Universal.PrincipalCongruence

import TauCeti.ModelTheory.Term.Substitution

/-!
# The Blok–Pigozzi Bridge Theorem: Deduction–Detachment and EDPC

This module establishes the Blok–Pigozzi bridge theorem characterizing when a finitary, finitely
algebraizable sentential logic `S` over an arbitrary first-order language `L` possesses the
deduction–detachment theorem (`HasDDT` / `HasFiniteDDT`) in terms of whether its algebraizing
equational variety `V` possesses equationally definable principal congruences (`HasEDPC`).

## Main declarations

- `FirstOrder.Language.IsDeductionDetachmentSet`, `FirstOrder.Language.HasDDT`,
  `FirstOrder.Language.HasFiniteDDT`: parameterless deduction–detachment sets `I(x₀, x₁)` and the
  deduction–detachment properties `HasDDT` and `HasFiniteDDT`.
- `FirstOrder.Language.SententialLogic.IsFinitary.exists_finite_subset_isDeductionDetachmentSet`,
  `FirstOrder.Language.SententialLogic.IsFinitary.hasFiniteDDT_of_hasDDT`,
  `FirstOrder.Language.SententialLogic.IsFinitary.hasDDT_iff_hasFiniteDDT`: finitarization of any
  deduction–detachment set for a finitary sentential logic.
- `FirstOrder.Language.IsEquationalVariety.hasDDT_of_hasEDPC`,
  `FirstOrder.Language.IsEquationalVariety.hasFiniteDDT_of_hasEDPC`: construction of a
  deduction–detachment set `Δ(Θ_DDT)` from EDPC on an algebraizing variety `V` via iterated dual
  Brouwerian differences `dualDiff` on `CompactCongruence L`.
- `FirstOrder.Language.IsEquationalVariety.hasEDPC_of_hasFiniteDDT`,
  `FirstOrder.Language.IsEquationalVariety.hasEDPC_of_hasDDT`: extraction of principal-congruence
  defining equations `(p, q)` from a finite deduction–detachment set using Mal'cev chains and
  unary polynomial term representations.
- `FirstOrder.Language.IsFinitelyAlgebraizableWrt.hasFiniteDDT_iff_hasEDPC`,
  `FirstOrder.Language.IsFinitelyAlgebraizableWrt.hasDDT_iff_hasEDPC`,
  `FirstOrder.Language.IsFinitelyAlgebraizableWrt.hasDDT_iff_hasEDPC_zero`,
  `FirstOrder.Language.IsEquivAlgSemantics.hasFiniteDDT_iff_hasEDPC`,
  `FirstOrder.Language.IsEquivAlgSemantics.hasDDT_iff_hasEDPC`,
  `FirstOrder.Language.IsEquivAlgSemantics.hasDDT_iff_hasEDPC_zero`: the full Blok–Pigozzi
  `DDT ↔ EDPC` equivalences and their zero-universe specializations.

## References

* Jonte Deakin, Ian Shillito, *Bi-intuitionistic logics through the abstract algebraic logic
  lens*, arXiv:2503.17159 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w w'

open CategoryTheory (Bundled)
open PaperLib (IsDuallyBrouwerian dualDiff dualDiff_le_iff dualDiff_sup dualDiff_eq_bot_iff)
open PaperLib.FirstOrder.Language (CompactCongruence)

namespace FirstOrder.Language

/-! ### 1. Deduction–Detachment Sets and Finitary Reduction -/

section DeductionDetachment

variable {L : Language.{u, v}}

/-- A set `I ⊆ L.Term (Fin 2)` of binary formulas is a *deduction–detachment set* for `S` if
`insert φ Γ ⊢_S ψ ↔ Γ ⊢_S I(φ, ψ)` for all premise sets `Γ` and formulas `φ, ψ`. -/
@[expose] def IsDeductionDetachmentSet (S : SententialLogic L)
    (I : Set (L.Term (Fin 2))) : Prop :=
  ∀ (Γ : Set (L.Term ℕ)) (φ ψ : L.Term ℕ),
    S.entails (insert φ Γ) ψ ↔ S.EntailsSet Γ (applyFormTrans I φ ψ)

/-- Definitional equality for `IsDeductionDetachmentSet`. -/
theorem isDeductionDetachmentSet_def (S : SententialLogic L) (I : Set (L.Term (Fin 2))) :
    IsDeductionDetachmentSet S I =
      ∀ (Γ : Set (L.Term ℕ)) (φ ψ : L.Term ℕ),
        S.entails (insert φ Γ) ψ ↔ S.EntailsSet Γ (applyFormTrans I φ ψ) := rfl

@[simp, grind =] theorem isDeductionDetachmentSet_iff {S : SententialLogic L}
    {I : Set (L.Term (Fin 2))} :
    IsDeductionDetachmentSet S I ↔
      ∀ (Γ : Set (L.Term ℕ)) (φ ψ : L.Term ℕ),
        S.entails (insert φ Γ) ψ ↔ S.EntailsSet Γ (applyFormTrans I φ ψ) := Iff.rfl

/-- Unfolding `IsDeductionDetachmentSet S I` at a fixed context `Γ` and formulas `φ, ψ`. -/
theorem IsDeductionDetachmentSet.entails_insert_iff {S : SententialLogic L}
    {I : Set (L.Term (Fin 2))} (hI : IsDeductionDetachmentSet S I)
    (Γ : Set (L.Term ℕ)) (φ ψ : L.Term ℕ) :
    S.entails (insert φ Γ) ψ ↔ S.EntailsSet Γ (applyFormTrans I φ ψ) :=
  hI Γ φ ψ

/-- Deduction direction: `insert φ Γ ⊢_S ψ` implies `Γ ⊢_S I(φ, ψ)`. -/
theorem IsDeductionDetachmentSet.deduction {S : SententialLogic L} {I : Set (L.Term (Fin 2))}
    (hI : IsDeductionDetachmentSet S I) {Γ : Set (L.Term ℕ)} {φ ψ : L.Term ℕ}
    (h : S.entails (insert φ Γ) ψ) : S.EntailsSet Γ (applyFormTrans I φ ψ) :=
  (hI Γ φ ψ).mp h

/-- Detachment direction: `Γ ⊢_S I(φ, ψ)` implies `insert φ Γ ⊢_S ψ`. -/
theorem IsDeductionDetachmentSet.detachment {S : SententialLogic L} {I : Set (L.Term (Fin 2))}
    (hI : IsDeductionDetachmentSet S I) {Γ : Set (L.Term ℕ)} {φ ψ : L.Term ℕ}
    (h : S.EntailsSet Γ (applyFormTrans I φ ψ)) : S.entails (insert φ Γ) ψ :=
  (hI Γ φ ψ).mpr h

/-- Universal modus ponens `{φ} ∪ I(φ, ψ) ⊢_S ψ` for any deduction–detachment set `I`. -/
theorem IsDeductionDetachmentSet.mp {S : SententialLogic L} {I : Set (L.Term (Fin 2))}
    (hI : IsDeductionDetachmentSet S I) (φ ψ : L.Term ℕ) :
    S.entails (insert φ (applyFormTrans I φ ψ)) ψ :=
  hI.detachment (SententialLogic.EntailsSet.refl S (applyFormTrans I φ ψ))

/-- Any two deduction–detachment sets for `S` are pointwise interderivable. -/
theorem IsDeductionDetachmentSet.interderivable {S : SententialLogic L}
    {I₁ I₂ : Set (L.Term (Fin 2))} (h₁ : IsDeductionDetachmentSet S I₁)
    (h₂ : IsDeductionDetachmentSet S I₂) (φ ψ : L.Term ℕ) :
    S.Interderivable (applyFormTrans I₁ φ ψ) (applyFormTrans I₂ φ ψ) :=
  ⟨h₂.deduction (h₁.mp φ ψ), h₁.deduction (h₂.mp φ ψ)⟩

/-- Deduction–detachment sets are invariant under pointwise interderivability. -/
theorem IsDeductionDetachmentSet.of_interderivable {S : SententialLogic L}
    {I₁ I₂ : Set (L.Term (Fin 2))} (h₁ : IsDeductionDetachmentSet S I₁)
    (hinter : ∀ φ ψ : L.Term ℕ,
      S.Interderivable (applyFormTrans I₁ φ ψ) (applyFormTrans I₂ φ ψ)) :
    IsDeductionDetachmentSet S I₂ := by
  intro Γ φ ψ
  rw [h₁ Γ φ ψ]
  exact ⟨fun h ↦ h.trans (hinter φ ψ).1, fun h ↦ h.trans (hinter φ ψ).2⟩

/-- `S` has the *deduction–detachment theorem* (`HasDDT`) if it admits a deduction–detachment
set `I ⊆ L.Term (Fin 2)`. -/
@[expose] def HasDDT (S : SententialLogic L) : Prop :=
  ∃ I : Set (L.Term (Fin 2)), IsDeductionDetachmentSet S I

/-- Definitional equality for `HasDDT`. -/
theorem hasDDT_def (S : SententialLogic L) :
    HasDDT S = ∃ I : Set (L.Term (Fin 2)), IsDeductionDetachmentSet S I := rfl

@[simp, grind =] theorem hasDDT_iff {S : SententialLogic L} :
    HasDDT S ↔ ∃ I : Set (L.Term (Fin 2)), IsDeductionDetachmentSet S I := Iff.rfl

/-- `S` has the *finite deduction–detachment theorem* (`HasFiniteDDT`) if it admits a finite
deduction–detachment set `I ⊆ L.Term (Fin 2)`. -/
@[expose] def HasFiniteDDT (S : SententialLogic L) : Prop :=
  ∃ I : Set (L.Term (Fin 2)), I.Finite ∧ IsDeductionDetachmentSet S I

/-- Definitional equality for `HasFiniteDDT`. -/
theorem hasFiniteDDT_def (S : SententialLogic L) :
    HasFiniteDDT S = ∃ I : Set (L.Term (Fin 2)), I.Finite ∧ IsDeductionDetachmentSet S I := rfl

@[simp, grind =] theorem hasFiniteDDT_iff {S : SententialLogic L} :
    HasFiniteDDT S ↔ ∃ I : Set (L.Term (Fin 2)), I.Finite ∧ IsDeductionDetachmentSet S I :=
  Iff.rfl

/-- Every logic with `HasFiniteDDT` satisfies `HasDDT`. -/
theorem HasFiniteDDT.hasDDT {S : SententialLogic L} (h : HasFiniteDDT S) : HasDDT S :=
  let ⟨I, _, hI⟩ := h; ⟨I, hI⟩

/-- For a finitary sentential logic `S`, every deduction–detachment set `I` contains a finite
subset `I₀ ⊆ I` that is already a deduction–detachment set for `S`. -/
theorem SententialLogic.IsFinitary.exists_finite_subset_isDeductionDetachmentSet
    {S : SententialLogic L} (hfin : S.IsFinitary) {I : Set (L.Term (Fin 2))}
    (hI : IsDeductionDetachmentSet S I) :
    ∃ I₀ ⊆ I, I₀.Finite ∧ IsDeductionDetachmentSet S I₀ := by
  classical
  have hmp : S.entails (insert (.var 0) (applyFormTrans I (.var 0) (.var 1))) (.var 1) :=
    hI.mp (.var 0) (.var 1)
  obtain ⟨F, hFsub, hFent⟩ := hfin hmp
  let U : Finset (L.Term ℕ) := F.filter (· ∈ applyFormTrans I (.var 0) (.var 1))
  have hUsub : (U : Set (L.Term ℕ)) ⊆ applyFormTrans I (.var 0) (.var 1) := by
    intro χ hχ; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hχ)).2
  choose g hg_mem hg_eq using fun χ : U ↦ mem_applyFormTrans_iff.mp (hUsub χ.property)
  let I₀ : Set (L.Term (Fin 2)) := Set.range g
  have hI₀sub : I₀ ⊆ I := by rintro _ ⟨χ, rfl⟩; exact hg_mem χ
  have hU_to_I₀ : (U : Set (L.Term ℕ)) ⊆ applyFormTrans I₀ (.var 0) (.var 1) :=
    fun χ hχ ↦ ⟨g ⟨χ, hχ⟩, ⟨⟨χ, hχ⟩, rfl⟩, hg_eq ⟨χ, hχ⟩⟩
  have hFsub' : (F : Set (L.Term ℕ)) ⊆ insert (.var 0) (applyFormTrans I₀ (.var 0) (.var 1)) := by
    intro χ hχ
    rcases hFsub hχ with rfl | hχI
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _
        (hU_to_I₀ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hχ, hχI⟩)))
  have hmp₀ : S.entails (insert (.var 0) (applyFormTrans I₀ (.var 0) (.var 1))) (.var 1) :=
    S.mono hFent hFsub'
  refine ⟨I₀, hI₀sub, Set.finite_range g, fun Γ φ ψ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · exact (hI.deduction h).mono_right (applyFormTrans_mono hI₀sub φ ψ)
  · let σ : ℕ → L.Term ℕ := fun n ↦ if n = 0 then φ else ψ
    have hsub_mp := S.subst σ hmp₀
    rw [Set.image_insert_eq, subst_image_applyFormTrans] at hsub_mp
    refine S.cut hsub_mp fun χ hχ ↦ ?_
    rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
    · exact S.id (Set.mem_insert _ _)
    · exact S.mono (h χ hχ') (Set.subset_insert _ _)

/-- A finitary sentential logic with `HasDDT` satisfies `HasFiniteDDT`. -/
theorem SententialLogic.IsFinitary.hasFiniteDDT_of_hasDDT {S : SententialLogic L}
    (hfin : S.IsFinitary) (hDDT : HasDDT S) : HasFiniteDDT S :=
  let ⟨_, hI⟩ := hDDT
  let ⟨I₀, _, hI₀fin, hI₀⟩ := hfin.exists_finite_subset_isDeductionDetachmentSet hI
  ⟨I₀, hI₀fin, hI₀⟩

/-- For any finitary sentential logic `S`, `HasDDT S ↔ HasFiniteDDT S`. -/
theorem SententialLogic.IsFinitary.hasDDT_iff_hasFiniteDDT {S : SententialLogic L}
    (hfin : S.IsFinitary) : HasDDT S ↔ HasFiniteDDT S :=
  ⟨hfin.hasFiniteDDT_of_hasDDT, HasFiniteDDT.hasDDT⟩

end DeductionDetachment

/-! ### 2. Shared Translation Helpers for Algebraizing Pairs -/

section AlgebraicPairHelpers

variable {L : Language.{u, v}}

private lemma hasAlgebraizingPair_interderivable_set {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (hpair : HasAlgebraizingPair S K τ Δ) (Γ : Set (L.Term ℕ)) :
    S.Interderivable Γ (applyFormTransSet Δ (applyEqTransSet τ Γ)) := by
  refine ⟨fun χ hχ ↦ ?_, fun φ hφ ↦ ?_⟩
  · rcases mem_applyFormTransSet_iff.mp hχ with ⟨e, he, hχe⟩
    rcases mem_applyEqTransSet_iff.mp he with ⟨γ, hγ, heγ⟩
    exact S.mono ((hpair.alg3 γ).1 χ (mem_applyFormTransSet_iff.mpr ⟨e, heγ, hχe⟩))
      (Set.singleton_subset_iff.mpr hγ)
  · refine S.mono ((hpair.alg3 φ).2 φ (Set.mem_singleton φ)) fun χ hχ ↦ ?_
    rcases mem_applyFormTransSet_iff.mp hχ with ⟨e, he, hχe⟩
    exact mem_applyFormTransSet_iff.mpr ⟨e, mem_applyEqTransSet_iff.mpr ⟨φ, hφ, he⟩, hχe⟩

private lemma hasAlgebraizingPair_eqInterderivable_set {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (hpair : HasAlgebraizingPair S K τ Δ)
    (Θ : Set (L.Term ℕ × L.Term ℕ)) :
    EqInterderivable K Θ (applyEqTransSet τ (applyFormTransSet Δ Θ)) := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rcases mem_applyEqTransSet_iff.mp hp with ⟨χ, hχ, hpχ⟩
    rcases mem_applyFormTransSet_iff.mp hχ with ⟨q, hq, hχq⟩
    exact ((hpair.alg4 q).1 p (mem_applyEqTransSet_iff.mpr ⟨χ, hχq, hpχ⟩)).mono
      (Set.singleton_subset_iff.mpr hq)
  · exact ((hpair.alg4 p).2 p (Set.mem_singleton p)).mono
      (applyEqTransSet_mono_right τ fun _ hχ ↦ mem_applyFormTransSet_iff.mpr ⟨p, hp, hχ⟩)

end AlgebraicPairHelpers

/-! ### 3. EDPC Implies DDT via Iterated Dual Brouwerian Differences -/

section EDPCToDDT

variable {L : Language.{u, v}}

private def edpcStepEqSet {n : ℕ} (p q : Fin n → L.Term (Fin 4)) (a b : L.Term (Fin 2))
    (Ξ : Set (L.Term (Fin 2) × L.Term (Fin 2))) : Set (L.Term (Fin 2) × L.Term (Fin 2)) :=
  ⋃ r ∈ Ξ,
    Set.range fun i : Fin n ↦ ((p i).subst ![a, b, r.1, r.2], (q i).subst ![a, b, r.1, r.2])

private lemma mem_edpcStepEqSet_iff {n : ℕ} {p q : Fin n → L.Term (Fin 4)} {a b : L.Term (Fin 2)}
    {Ξ : Set (L.Term (Fin 2) × L.Term (Fin 2))} {e : L.Term (Fin 2) × L.Term (Fin 2)} :
    e ∈ edpcStepEqSet p q a b Ξ ↔
      ∃ r ∈ Ξ, ∃ i : Fin n,
        ((p i).subst ![a, b, r.1, r.2], (q i).subst ![a, b, r.1, r.2]) = e := by
  simp [edpcStepEqSet]

private lemma edpcStepEqSet_finite {n : ℕ} (p q : Fin n → L.Term (Fin 4)) (a b : L.Term (Fin 2))
    {Ξ : Set (L.Term (Fin 2) × L.Term (Fin 2))} (hΞ : Ξ.Finite) :
    (edpcStepEqSet p q a b Ξ).Finite :=
  hΞ.biUnion fun _ _ ↦ Set.finite_range _

private def edpcFold {n : ℕ} (p q : Fin n → L.Term (Fin 4)) :
    List (L.Term (Fin 1) × L.Term (Fin 1)) → Set (L.Term (Fin 2) × L.Term (Fin 2)) →
      Set (L.Term (Fin 2) × L.Term (Fin 2))
  | [], Ξ => Ξ
  | e :: es, Ξ =>
      edpcStepEqSet p q (e.1.relabel fun _ ↦ 0) (e.2.relabel fun _ ↦ 0) (edpcFold p q es Ξ)

private lemma edpcFold_finite {n : ℕ} (p q : Fin n → L.Term (Fin 4))
    (l : List (L.Term (Fin 1) × L.Term (Fin 1))) {Ξ : Set (L.Term (Fin 2) × L.Term (Fin 2))}
    (hΞ : Ξ.Finite) : (edpcFold p q l Ξ).Finite := by
  induction l with
  | nil => exact hΞ
  | cons _ _ ih => exact edpcStepEqSet_finite p q _ _ ih

private noncomputable def compactOfSet (M : Type w) [L.Structure M] (v : Fin 2 → M)
    {Ξ : Set (L.Term (Fin 2) × L.Term (Fin 2))} (hΞ : Ξ.Finite) : CompactCongruence L M :=
  hΞ.toFinset.sup fun r ↦ CompactCongruence.principal (r.1.realize v) (r.2.realize v)

private lemma compactOfSet_le_iff {M : Type w} [L.Structure M] (v : Fin 2 → M)
    {Ξ : Set (L.Term (Fin 2) × L.Term (Fin 2))} (hΞ : Ξ.Finite)
    (θ : CompactCongruence L M) :
    compactOfSet M v hΞ ≤ θ ↔
      ∀ r ∈ Ξ, (θ : L.Congruence M) (r.1.realize v) (r.2.realize v) := by
  simp [compactOfSet, Finset.sup_le_iff]

private def compactOfList (M : Type w) [L.Structure M] (v : Fin 2 → M) :
    List (L.Term (Fin 1) × L.Term (Fin 1)) → CompactCongruence L M
  | [] => ⊥
  | e :: es =>
      CompactCongruence.principal (e.1.realize fun _ ↦ v 0) (e.2.realize fun _ ↦ v 0) ⊔
        compactOfList M v es

private lemma compactOfList_le_iff {M : Type w} [L.Structure M] (v : Fin 2 → M)
    (l : List (L.Term (Fin 1) × L.Term (Fin 1))) (θ : CompactCongruence L M) :
    compactOfList M v l ≤ θ ↔
      ∀ e ∈ l, (θ : L.Congruence M) (e.1.realize fun _ ↦ v 0) (e.2.realize fun _ ↦ v 0) := by
  induction l with
  | nil => simp [compactOfList]
  | cons e es ih => simp [compactOfList, ih]

private lemma realize_subst_fin4_aux {M : Type w} [L.Structure M] (v : Fin 2 → M)
    (a b c d : L.Term (Fin 2)) (t : L.Term (Fin 4)) :
    (t.subst ![a, b, c, d]).realize v =
      t.realize ![a.realize v, b.realize v, c.realize v, d.realize v] := by
  rw [Term.realize_subst]
  refine congrArg t.realize (funext fun i ↦ ?_)
  fin_cases i <;> rfl

private lemma compactOfSet_edpcStepEqSet_eq_dualDiff
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    {n : ℕ} {p q : Fin n → L.Term (Fin 4)} (hpq : DefinesPrincipalCongruences V p q)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V)
    [IsDuallyBrouwerian (CompactCongruence L M)] (v : Fin 2 → M)
    (e : L.Term (Fin 1) × L.Term (Fin 1))
    {Ξ : Set (L.Term (Fin 2) × L.Term (Fin 2))} (hΞ : Ξ.Finite) :
    compactOfSet M v
        (edpcStepEqSet_finite p q (e.1.relabel fun _ ↦ 0) (e.2.relabel fun _ ↦ 0) hΞ) =
      dualDiff (compactOfSet M v hΞ)
        (CompactCongruence.principal (e.1.realize fun _ ↦ v 0) (e.2.realize fun _ ↦ v 0)) := by
  let a₀ : L.Term (Fin 2) := e.1.relabel fun _ ↦ 0
  let b₀ : L.Term (Fin 2) := e.2.relabel fun _ ↦ 0
  let aM : M := e.1.realize fun _ ↦ v 0
  let bM : M := e.2.realize fun _ ↦ v 0
  have haM : a₀.realize v = aM := by simp [a₀, aM, Term.realize_relabel, Function.comp_def]
  have hbM : b₀.realize v = bM := by simp [b₀, bM, Term.realize_relabel, Function.comp_def]
  refine eq_of_forall_ge_iff fun θ ↦ ?_
  rw [compactOfSet_le_iff, dualDiff_le_iff, compactOfSet_le_iff]
  constructor
  · intro h r hr
    rw [← CompactCongruence.principal_le_iff, ← dualDiff_le_iff,
      ← CompactCongruence.coe_le_coe, hV.coe_dualDiff_principal hpq hM, iSup_le_iff]
    intro i
    rw [Congruence.principal_le_iff]
    have hstep := h _ (mem_edpcStepEqSet_iff.mpr ⟨r, hr, i, rfl⟩)
    dsimp only at hstep
    rwa [realize_subst_fin4_aux, realize_subst_fin4_aux, haM, hbM] at hstep
  · intro h _ hstep
    rcases mem_edpcStepEqSet_iff.mp hstep with ⟨r, hr, i, rfl⟩
    dsimp only
    rw [realize_subst_fin4_aux, realize_subst_fin4_aux, haM, hbM]
    have hle := h r hr
    rw [← CompactCongruence.principal_le_iff, ← dualDiff_le_iff,
      ← CompactCongruence.coe_le_coe, hV.coe_dualDiff_principal hpq hM, iSup_le_iff] at hle
    exact Congruence.principal_le_iff.mp (hle i)

private lemma compactOfSet_edpcFold_eq_dualDiff
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    {n : ℕ} {p q : Fin n → L.Term (Fin 4)} (hpq : DefinesPrincipalCongruences V p q)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V)
    [IsDuallyBrouwerian (CompactCongruence L M)] (v : Fin 2 → M)
    (l : List (L.Term (Fin 1) × L.Term (Fin 1)))
    {Ξ : Set (L.Term (Fin 2) × L.Term (Fin 2))} (hΞ : Ξ.Finite) :
    compactOfSet M v (edpcFold_finite p q l hΞ) =
      dualDiff (compactOfSet M v hΞ) (compactOfList M v l) := by
  induction l with
  | nil => simp [compactOfList, edpcFold]
  | cons e es ih =>
      calc
        compactOfSet M v (edpcFold_finite p q (e :: es) hΞ) =
            dualDiff (compactOfSet M v (edpcFold_finite p q es hΞ))
              (CompactCongruence.principal
                (e.1.realize fun _ ↦ v 0) (e.2.realize fun _ ↦ v 0)) :=
          compactOfSet_edpcStepEqSet_eq_dualDiff hV hpq hM v e (edpcFold_finite p q es hΞ)
        _ = dualDiff (dualDiff (compactOfSet M v hΞ) (compactOfList M v es))
              (CompactCongruence.principal
                (e.1.realize fun _ ↦ v 0) (e.2.realize fun _ ↦ v 0)) := by
          rw [ih]
        _ = dualDiff (compactOfSet M v hΞ) (compactOfList M v (e :: es)) := by
          rw [← dualDiff_sup, sup_comm]; rfl

private lemma applyFormTrans_applyFormTransTerm (Δ : Set (L.Term (Fin 2)))
    (Θ : Set (L.Term (Fin 2) × L.Term (Fin 2))) (φ ψ : L.Term ℕ) :
    applyFormTrans (applyFormTransTerm Δ Θ) φ ψ =
      applyFormTransSet Δ
        ((fun q : L.Term (Fin 2) × L.Term (Fin 2) ↦
          (q.1.subst (pairSubst φ ψ), q.2.subst (pairSubst φ ψ))) '' Θ) := by
  ext χ
  simp only [mem_applyFormTrans_iff, mem_applyFormTransTerm_iff, mem_applyFormTransSet_iff,
    Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨_, ⟨q, hq, δ, hδ, rfl⟩, rfl⟩
    refine ⟨q, hq, δ, hδ, ?_⟩
    rw [Term.subst_subst]
    congr 1; funext i; fin_cases i <;> rfl
  · rintro ⟨q, hq, δ, hδ, rfl⟩
    refine ⟨_, ⟨q, hq, δ, hδ, rfl⟩, ?_⟩
    rw [Term.subst_subst]
    congr 1; funext i; fin_cases i <;> rfl

private lemma edpcStepEqSet_nonempty {n : ℕ} (hn : 0 < n) (p q : Fin n → L.Term (Fin 4))
    (a b : L.Term (Fin 2)) {Ξ : Set (L.Term (Fin 2) × L.Term (Fin 2))} (hΞ : Ξ.Nonempty) :
    (edpcStepEqSet p q a b Ξ).Nonempty :=
  let ⟨r, hr⟩ := hΞ
  ⟨_, mem_edpcStepEqSet_iff.mpr ⟨r, hr, ⟨0, hn⟩, rfl⟩⟩

private lemma edpcFold_nonempty {n : ℕ} (hn : 0 < n) (p q : Fin n → L.Term (Fin 4))
    (l : List (L.Term (Fin 1) × L.Term (Fin 1))) {Ξ : Set (L.Term (Fin 2) × L.Term (Fin 2))}
    (hΞ : Ξ.Nonempty) : (edpcFold p q l Ξ).Nonempty := by
  induction l with
  | nil => exact hΞ
  | cons _ _ ih => exact edpcStepEqSet_nonempty hn p q _ _ ih

/-- Given an equational variety `V` with `HasEDPC` and a finite set `τ` of unary defining
equations, there exists a finite set `Θ_DDT` of binary equations (nonempty whenever `τ` is)
such that for any variable type `P` and context `Θ_Γ`, `τ(φ) ∪ Θ_Γ ⊨_V τ(ψ)` holds if and
only if `Θ_Γ ⊨_V Θ_DDT(φ, ψ)`. -/
theorem IsEquationalVariety.exists_edpc_ddt_equations_on
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} (hτ : τ.Finite) (hEDPC : HasEDPC V) :
    ∃ Θ_DDT : Set (L.Term (Fin 2) × L.Term (Fin 2)), Θ_DDT.Finite ∧
      (τ.Nonempty → Θ_DDT.Nonempty) ∧
      ∀ {P : Type w'} (Θ_Γ : Set (L.Term P × L.Term P)) (φ ψ : L.Term P),
        (∀ (M : Bundled.{w} L.Structure), M ∈ V → ∀ (wval : P → M),
          (∀ r ∈ Θ_Γ, r.1.realize wval = r.2.realize wval) →
          (∀ e ∈ τ, e.1.realize (fun _ ↦ φ.realize wval) =
            e.2.realize (fun _ ↦ φ.realize wval)) →
          ∀ e ∈ τ, e.1.realize (fun _ ↦ ψ.realize wval) =
            e.2.realize (fun _ ↦ ψ.realize wval)) ↔
        (∀ (M : Bundled.{w} L.Structure), M ∈ V → ∀ (wval : P → M),
          (∀ r ∈ Θ_Γ, r.1.realize wval = r.2.realize wval) →
          ∀ q' ∈ Θ_DDT,
            (q'.1.subst (fun i : Fin 2 ↦ if i.val = 0 then φ else ψ)).realize wval =
              (q'.2.subst (fun i : Fin 2 ↦ if i.val = 0 then φ else ψ)).realize wval) := by
  classical
  obtain ⟨n, hn, p, q, hpq⟩ := hEDPC
  let l : List (L.Term (Fin 1) × L.Term (Fin 1)) := hτ.toFinset.toList
  have hl_mem : ∀ e, e ∈ l ↔ e ∈ τ := fun e ↦ by
    simp [l, Finset.mem_toList, hτ.mem_toFinset]
  let rhs2 : Set (L.Term (Fin 2) × L.Term (Fin 2)) :=
    (fun e : L.Term (Fin 1) × L.Term (Fin 1) ↦
      (e.1.relabel fun _ ↦ 1, e.2.relabel fun _ ↦ 1)) '' τ
  have hrhs2_fin : rhs2.Finite := hτ.image _
  let Θ_DDT : Set (L.Term (Fin 2) × L.Term (Fin 2)) := edpcFold p q l rhs2
  have hΘ_DDT_fin : Θ_DDT.Finite := edpcFold_finite p q l hrhs2_fin
  refine ⟨Θ_DDT, hΘ_DDT_fin, fun hτ_ne ↦ edpcFold_nonempty hn p q l (hτ_ne.image _), ?_⟩
  intro P Θ_Γ φ ψ
  let σ : Fin 2 → L.Term P := fun i ↦ if i.val = 0 then φ else ψ
  have hreal_fold : ∀ (M : Bundled.{w} L.Structure) (hM : M ∈ V) (wval : P → M),
      let v : Fin 2 → M := ![φ.realize wval, ψ.realize wval]
      (∀ q' ∈ Θ_DDT, (q'.1.subst σ).realize wval = (q'.2.subst σ).realize wval) ↔
        ∀ e ∈ τ, (compactOfList M v l : L.Congruence M)
          (e.1.realize fun _ ↦ v 1) (e.2.realize fun _ ↦ v 1) := by
    intro M hM wval v
    have : IsDuallyBrouwerian (CompactCongruence L M) :=
      hV.isDuallyBrouwerian_of_definesPrincipalCongruences hpq hM
    have hfold := compactOfSet_edpcFold_eq_dualDiff hV hpq hM v l hrhs2_fin
    have hcomp : (fun i : Fin 2 ↦ (σ i).realize wval) = v := by
      funext i; fin_cases i <;> rfl
    have h1 : (∀ q' ∈ Θ_DDT, (q'.1.subst σ).realize wval = (q'.2.subst σ).realize wval) ↔
        compactOfSet M v hΘ_DDT_fin ≤ ⊥ := by
      rw [compactOfSet_le_iff]
      refine forall₂_congr fun q' _ ↦ ?_
      rw [CompactCongruence.coe_bot, Congruence.bot_rel, Term.realize_subst,
        Term.realize_subst, hcomp]
    rw [h1, hfold, le_bot_iff, dualDiff_eq_bot_iff, compactOfSet_le_iff]
    simp only [rhs2, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun e _ ↦ ?_
    simp [Term.realize_relabel, Function.comp_def]
  constructor
  · intro h M hM wval hw q' hq'
    let χ : L.Congruence M :=
      (compactOfList M ![φ.realize wval, ψ.realize wval] l : L.Congruence M)
    have hQ : Bundled.of (c := L.Structure) χ.Quotient ∈ V := hV.quotient_mem hM _
    let wbar : P → χ.Quotient := χ.quotMk ∘ wval
    have hwbar_Γ : ∀ r ∈ Θ_Γ, r.1.realize wbar = r.2.realize wbar := fun r hr ↦ by
      simp only [wbar, HomClass.realize_term χ.quotMk]
      exact congrArg χ.quotMk (hw r hr)
    have hwbar_φ : ∀ e' ∈ τ, e'.1.realize (fun _ ↦ φ.realize wbar) =
        e'.2.realize (fun _ ↦ φ.realize wbar) := fun e' he' ↦ by
      have hsub : (fun _ : Fin 1 ↦ φ.realize wbar) = χ.quotMk ∘ fun _ ↦ φ.realize wval :=
        funext fun _ ↦ HomClass.realize_term χ.quotMk
      rw [hsub, HomClass.realize_term χ.quotMk, HomClass.realize_term χ.quotMk, χ.quotMk_eq_iff]
      have hle : compactOfList M ![φ.realize wval, ψ.realize wval] l ≤
          compactOfList M ![φ.realize wval, ψ.realize wval] l := le_rfl
      exact (compactOfList_le_iff _ l _).mp hle e' ((hl_mem e').mpr he')
    have hconcl : ∀ e ∈ τ, χ (e.1.realize fun _ ↦ ψ.realize wval)
        (e.2.realize fun _ ↦ ψ.realize wval) := fun e he ↦ by
      have hsub : (fun _ : Fin 1 ↦ ψ.realize wbar) = χ.quotMk ∘ fun _ ↦ ψ.realize wval :=
        funext fun _ ↦ HomClass.realize_term χ.quotMk
      have heq := h _ hQ wbar hwbar_Γ hwbar_φ e he
      rw [hsub, HomClass.realize_term χ.quotMk, HomClass.realize_term χ.quotMk, χ.quotMk_eq_iff]
        at heq
      exact heq
    exact (hreal_fold M hM wval).mpr hconcl q' hq'
  · intro h M hM wval hwΓ hwφ e he
    have hq' := (hreal_fold M hM wval).mp (fun q' hq' ↦ h M hM wval hwΓ q' hq') e he
    have hbot : compactOfList M ![φ.realize wval, ψ.realize wval] l = ⊥ := by
      rw [← le_bot_iff, compactOfList_le_iff]
      intro e' he'
      rw [CompactCongruence.coe_bot, Congruence.bot_rel]
      exact hwφ e' ((hl_mem e').mp he')
    rw [hbot, CompactCongruence.coe_bot, Congruence.bot_rel] at hq'
    exact hq'

private lemma exists_edpc_ddt_equations {S : SententialLogic L}
    {V : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (hV : IsEquationalVariety V) (hτ : τ.Finite)
    (hpair : HasAlgebraizingPair S V τ Δ) (hEDPC : HasEDPC V) :
    ∃ Θ_DDT : Set (L.Term (Fin 2) × L.Term (Fin 2)),
      Θ_DDT.Finite ∧ IsDeductionDetachmentSet S (applyFormTransTerm Δ Θ_DDT) := by
  obtain ⟨Θ_DDT, hΘ_DDT_fin, _, hOn⟩ := hV.exists_edpc_ddt_equations_on hτ hEDPC
  have hEq : ∀ (Θ_Γ : Set (L.Term ℕ × L.Term ℕ)) (φ ψ : L.Term ℕ),
      EqConseqSet V (applyEqTrans τ φ ∪ Θ_Γ) (applyEqTrans τ ψ) ↔
        EqConseqSet V Θ_Γ
          ((fun q' : L.Term (Fin 2) × L.Term (Fin 2) ↦
            (q'.1.subst (pairSubst φ ψ), q'.2.subst (pairSubst φ ψ))) '' Θ_DDT) := by
    intro Θ_Γ φ ψ
    have hL : EqConseqSet V (applyEqTrans τ φ ∪ Θ_Γ) (applyEqTrans τ ψ) ↔
        (∀ (M : Bundled.{w} L.Structure), M ∈ V → ∀ (wval : ℕ → M),
          (∀ r ∈ Θ_Γ, r.1.realize wval = r.2.realize wval) →
          (∀ e ∈ τ, e.1.realize (fun _ ↦ φ.realize wval) =
            e.2.realize (fun _ ↦ φ.realize wval)) →
          ∀ e ∈ τ, e.1.realize (fun _ ↦ ψ.realize wval) =
            e.2.realize (fun _ ↦ ψ.realize wval)) := by
      simp only [EqConseqSet, EqConseq, mem_applyEqTrans_iff, Set.mem_union,
        forall_exists_index, and_imp]
      constructor
      · intro h M hM wval hwΓ hwφ e he
        have heq := h (substEq1 e ψ) e he rfl M hM wval ?_
        · simpa only [substEq1_fst, substEq1_snd, Term.realize_subst] using heq
        · rintro r (⟨e', he', rfl⟩ | hrΓ)
          · simpa only [substEq1_fst, substEq1_snd, Term.realize_subst] using hwφ e' he'
          · exact hwΓ r hrΓ
      · intro h _ e he rfl M hM wval hw
        have heq := h M hM wval (fun r hr ↦ hw r (Or.inr hr)) (fun e' he' ↦ by
          simpa only [substEq1_fst, substEq1_snd, Term.realize_subst] using
            hw (substEq1 e' φ) (Or.inl ⟨e', he', rfl⟩)) e he
        simpa only [substEq1_fst, substEq1_snd, Term.realize_subst] using heq
    have hR : EqConseqSet V Θ_Γ
          ((fun q' : L.Term (Fin 2) × L.Term (Fin 2) ↦
            (q'.1.subst (pairSubst φ ψ), q'.2.subst (pairSubst φ ψ))) '' Θ_DDT) ↔
        (∀ (M : Bundled.{w} L.Structure), M ∈ V → ∀ (wval : ℕ → M),
          (∀ r ∈ Θ_Γ, r.1.realize wval = r.2.realize wval) →
          ∀ q' ∈ Θ_DDT,
            (q'.1.subst (fun i : Fin 2 ↦ if i.val = 0 then φ else ψ)).realize wval =
              (q'.2.subst (fun i : Fin 2 ↦ if i.val = 0 then φ else ψ)).realize wval) := by
      simp only [EqConseqSet, EqConseq, Set.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      exact ⟨fun h M hM wval hwΓ q' hq' ↦ h q' hq' M hM wval hwΓ,
        fun h q' hq' M hM wval hwΓ ↦ h M hM wval hwΓ q' hq'⟩
    exact hL.trans ((hOn Θ_Γ φ ψ).trans hR.symm)
  refine ⟨Θ_DDT, hΘ_DDT_fin, fun Γ φ ψ ↦ ?_⟩
  rw [hpair.alg1, applyEqTransSet_insert, hEq, hpair.alg2_set,
    ← applyFormTrans_applyFormTransTerm]
  have hΓ := hasAlgebraizingPair_interderivable_set hpair Γ
  exact ⟨fun h' ↦ hΓ.1.trans h', fun h' ↦ hΓ.2.trans h'⟩

/-- **EDPC implies DDT (`HasDDT`)**: if an equational variety `V` algebraizes `S` via `(τ, Δ)`
with `τ` finite and `V` has EDPC, then `S` has the deduction–detachment theorem. -/
theorem IsEquationalVariety.hasDDT_of_hasEDPC {S : SententialLogic L}
    {V : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (hV : IsEquationalVariety V) (hτ : τ.Finite)
    (hpair : HasAlgebraizingPair S V τ Δ) (hEDPC : HasEDPC V) : HasDDT S :=
  let ⟨Θ_DDT, _, hI⟩ := exists_edpc_ddt_equations hV hτ hpair hEDPC
  ⟨applyFormTransTerm Δ Θ_DDT, hI⟩

/-- **EDPC implies Finite DDT (`HasFiniteDDT`)**: if an equational variety `V` algebraizes `S` via
finite `(τ, Δ)` and `V` has EDPC, then `S` has the finite deduction–detachment theorem. -/
theorem IsEquationalVariety.hasFiniteDDT_of_hasEDPC {S : SententialLogic L}
    {V : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (hV : IsEquationalVariety V) (hτ : τ.Finite)
    (hΔ : Δ.Finite) (hpair : HasAlgebraizingPair S V τ Δ) (hEDPC : HasEDPC V) :
    HasFiniteDDT S :=
  let ⟨Θ_DDT, hΘ_fin, hI⟩ := exists_edpc_ddt_equations hV hτ hpair hEDPC
  ⟨applyFormTransTerm Δ Θ_DDT, applyFormTransTerm_finite hΔ hΘ_fin, hI⟩

end EDPCToDDT

/-! ### 4. DDT Implies EDPC via Iterated Detachment and Mal'cev Chains -/

section DDTToEDPC

variable {L : Language.{u, v}}

private def pairSubst4 (α ψ : L.Term (Fin 4)) : Fin 2 → L.Term (Fin 4) :=
  fun i ↦ if i.val = 0 then α else ψ

private def quadSubst (u₀ u₁ v₀ v₁ : L.Term ℕ) : Fin 4 → L.Term ℕ :=
  ![u₀, u₁, v₀, v₁]

private def ddtStep4 (I₀ : Set (L.Term (Fin 2))) (α : L.Term (Fin 4))
    (Ψ : Set (L.Term (Fin 4))) : Set (L.Term (Fin 4)) :=
  ⋃ ψ ∈ Ψ, (fun ι : L.Term (Fin 2) ↦ ι.subst (pairSubst4 α ψ)) '' I₀

private lemma ddtStep4_finite {I₀ : Set (L.Term (Fin 2))} (hI₀ : I₀.Finite) (α : L.Term (Fin 4))
    {Ψ : Set (L.Term (Fin 4))} (hΨ : Ψ.Finite) : (ddtStep4 I₀ α Ψ).Finite :=
  hΨ.biUnion fun _ _ ↦ hI₀.image _

private def ddtFold4 (I₀ : Set (L.Term (Fin 2))) :
    List (L.Term (Fin 4)) → Set (L.Term (Fin 4)) → Set (L.Term (Fin 4))
  | [], Ψ => Ψ
  | α :: αs, Ψ => ddtStep4 I₀ α (ddtFold4 I₀ αs Ψ)

private lemma ddtFold4_finite {I₀ : Set (L.Term (Fin 2))} (hI₀ : I₀.Finite)
    (l : List (L.Term (Fin 4))) {Ψ : Set (L.Term (Fin 4))} (hΨ : Ψ.Finite) :
    (ddtFold4 I₀ l Ψ).Finite := by
  induction l with
  | nil => exact hΨ
  | cons α _ ih => exact ddtStep4_finite hI₀ α ih

private lemma subst_pairSubst4_quadSubst (ι : L.Term (Fin 2)) (α ψ : L.Term (Fin 4))
    (u₀ u₁ v₀ v₁ : L.Term ℕ) :
    (ι.subst (pairSubst4 α ψ)).subst (quadSubst u₀ u₁ v₀ v₁) =
      ι.subst
        (pairSubst (α.subst (quadSubst u₀ u₁ v₀ v₁)) (ψ.subst (quadSubst u₀ u₁ v₀ v₁))) := by
  rw [Term.subst_subst]
  congr 1; funext i; fin_cases i <;> rfl

private lemma entailsSet_ddtStep4_iff {S : SententialLogic L} {I₀ : Set (L.Term (Fin 2))}
    (hI₀ : IsDeductionDetachmentSet S I₀) (Γ : Set (L.Term ℕ))
    (α : L.Term (Fin 4)) (Ψ : Set (L.Term (Fin 4))) (u₀ u₁ v₀ v₁ : L.Term ℕ) :
    let σ := quadSubst u₀ u₁ v₀ v₁
    S.EntailsSet (insert (α.subst σ) Γ) ((fun t ↦ t.subst σ) '' Ψ) ↔
      S.EntailsSet Γ ((fun t ↦ t.subst σ) '' ddtStep4 I₀ α Ψ) := by
  intro σ
  simp only [SententialLogic.entailsSet_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h χ hχ
    rcases Set.mem_iUnion₂.mp hχ with ⟨ψ, hψ, ι, hι, rfl⟩
    rw [subst_pairSubst4_quadSubst]
    exact hI₀.deduction (h ψ hψ) _ ⟨ι, hι, rfl⟩
  · intro h ψ hψ
    refine hI₀.detachment fun ξ hξ ↦ ?_
    rcases mem_applyFormTrans_iff.mp hξ with ⟨ι, hι, rfl⟩
    rw [← subst_pairSubst4_quadSubst]
    exact h _ (Set.mem_iUnion₂.mpr ⟨ψ, hψ, ι, hι, rfl⟩)

private def listSubst4Set (l : List (L.Term (Fin 4))) (u₀ u₁ v₀ v₁ : L.Term ℕ) : Set (L.Term ℕ) :=
  (fun t : L.Term (Fin 4) ↦ t.subst (quadSubst u₀ u₁ v₀ v₁)) '' {t | t ∈ l}

private lemma listSubst4Set_nil (u₀ u₁ v₀ v₁ : L.Term ℕ) :
    listSubst4Set (L := L) [] u₀ u₁ v₀ v₁ = ∅ := by simp [listSubst4Set]

private lemma listSubst4Set_cons (α : L.Term (Fin 4)) (l : List (L.Term (Fin 4)))
    (u₀ u₁ v₀ v₁ : L.Term ℕ) :
    listSubst4Set (α :: l) u₀ u₁ v₀ v₁ =
      insert (α.subst (quadSubst u₀ u₁ v₀ v₁)) (listSubst4Set l u₀ u₁ v₀ v₁) := by
  ext χ
  simp only [listSubst4Set, Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
  constructor
  · rintro ⟨t, rfl | ht, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨α, Or.inl rfl, rfl⟩
    · exact ⟨t, Or.inr ht, rfl⟩

private lemma entailsSet_ddtFold4_iff {S : SententialLogic L} {I₀ : Set (L.Term (Fin 2))}
    (hI₀ : IsDeductionDetachmentSet S I₀) (Γ : Set (L.Term ℕ))
    (l : List (L.Term (Fin 4))) (Ψ : Set (L.Term (Fin 4))) (u₀ u₁ v₀ v₁ : L.Term ℕ) :
    let σ := quadSubst u₀ u₁ v₀ v₁
    S.EntailsSet (Γ ∪ listSubst4Set l u₀ u₁ v₀ v₁) ((fun t ↦ t.subst σ) '' Ψ) ↔
      S.EntailsSet Γ ((fun t ↦ t.subst σ) '' ddtFold4 I₀ l Ψ) := by
  induction l generalizing Γ with
  | nil => simp [listSubst4Set_nil, ddtFold4]
  | cons α αs ih =>
      intro σ
      have h_ih := ih (insert (α.subst σ) Γ)
      dsimp only [ddtFold4] at h_ih ⊢
      rw [listSubst4Set_cons, Set.union_insert, ← Set.insert_union, h_ih]
      exact entailsSet_ddtStep4_iff hI₀ Γ α (ddtFold4 I₀ αs Ψ) u₀ u₁ v₀ v₁

private def TermVarsLt (N : ℕ) : L.Term ℕ → Prop
  | .var k => k < N
  | .func _ ts => ∀ i, TermVarsLt N (ts i)

private lemma TermVarsLt.mono {N N' : ℕ} (h : N ≤ N') {t : L.Term ℕ} (ht : TermVarsLt N t) :
    TermVarsLt N' t := by
  induction t with
  | var k => exact lt_of_lt_of_le ht h
  | func _ _ ih => exact fun i ↦ ih i (ht i)

private lemma TermVarsLt.relabel {α : Type*} {N : ℕ} {g : α → ℕ} (hg : ∀ a, g a < N)
    (t : L.Term α) : TermVarsLt N (t.relabel g) := by
  induction t with
  | var a => exact hg a
  | func _ _ ih => exact fun i ↦ ih i

private lemma TermVarsLt.realize_eq_of_eq_on {M : Type w} [L.Structure M] {N : ℕ}
    {t : L.Term ℕ} (ht : TermVarsLt N t) {v₁ v₂ : ℕ → M} (hv : ∀ k < N, v₁ k = v₂ k) :
    t.realize v₁ = t.realize v₂ := by
  induction t with
  | var k => exact hv k ht
  | func f _ ih => exact congrArg (Structure.funMap f) (funext fun i ↦ ih i (ht i))

private lemma exists_malcev_eqConseq {V : Set (Bundled.{w} L.Structure)}
    {M : Type w} [L.Structure M] (a b c d : M) (hcd : Congruence.principal (L := L) a b c d) :
    ∃ (Θ_M : Set (L.Term ℕ × L.Term ℕ)) (w_M : ℕ → M),
      (∀ k : Fin 4, w_M k.val = (![a, b, c, d] : Fin 4 → M) k) ∧
      (∀ p' ∈ Θ_M, p'.1.realize w_M = p'.2.realize w_M) ∧
      EqConseq V (insert (.var 0, .var 1) Θ_M) (.var 2, .var 3) := by
  classical
  have hrt := Congruence.principal_iff_reflTransGen_malcevStep.mp hcd
  have hchain : ∀ v : M,
      Relation.ReflTransGen (Congruence.MalcevStep L fun x y ↦ x = a ∧ y = b) c v →
      ∃ (N : ℕ) (t_v : L.Term ℕ) (Θ_M : Set (L.Term ℕ × L.Term ℕ)) (w_M : ℕ → M),
        4 ≤ N ∧
        (∀ k : Fin 4, w_M k.val = (![a, b, c, d] : Fin 4 → M) k) ∧
        TermVarsLt N t_v ∧
        (∀ p' ∈ Θ_M, TermVarsLt N p'.1 ∧ TermVarsLt N p'.2) ∧
        (∀ p' ∈ Θ_M, p'.1.realize w_M = p'.2.realize w_M) ∧
        t_v.realize w_M = v ∧
        EqConseq V (insert (.var 0, .var 1) Θ_M) (.var 2, t_v) := by
    intro v hv
    induction hv with
    | refl =>
        refine ⟨4, .var 2, ∅, fun k ↦ match k with | 0 => a | 1 => b | 2 => c | _ => d,
          le_rfl, fun k ↦ ?_, by simp [TermVarsLt], fun _ h ↦ False.elim h,
          fun _ h ↦ False.elim h, rfl, EqConseq.refl_eq V _ _⟩
        fin_cases k <;> rfl
    | @tail u v _ hstep ih =>
        obtain ⟨N, t_u, Θ_M, w_M, hN4, hw4, htu_lt, hΘ_lt, hΘ_val, htu_val, hEq_u⟩ := ih
        rcases hstep with ⟨fM, x', y', hfM, hxy, rfl, rfl⟩
        obtain ⟨r, s, uM, hsu⟩ := isUnaryPolyOp_iff_exists_term.mp hfM
        obtain ⟨b₀, rfl, rfl⟩ :
            ∃ b₀ : Bool, x' = (if b₀ then b else a) ∧ y' = (if b₀ then a else b) := by
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩]
        let sx : L.Term ℕ :=
          s.relabel (Sum.elim (fun _ ↦ if b₀ then 1 else 0) (fun j ↦ N + j.val))
        let sy : L.Term ℕ :=
          s.relabel (Sum.elim (fun _ ↦ if b₀ then 0 else 1) (fun j ↦ N + j.val))
        let N' : ℕ := N + r
        let w_M' : ℕ → M := fun k ↦
          if k < N then w_M k else if hk : k - N < r then uM ⟨k - N, hk⟩ else a
        have hw_agree : ∀ k < N, w_M' k = w_M k := fun k hk ↦ by simp [w_M', hk]
        have hsx_lt : TermVarsLt N' sx := TermVarsLt.relabel (fun z ↦ by
          cases z with
          | inl _ => cases b₀ <;> simp <;> omega
          | inr j => simp; omega) s
        have hsy_lt : TermVarsLt N' sy := TermVarsLt.relabel (fun z ↦ by
          cases z with
          | inl _ => cases b₀ <;> simp <;> omega
          | inr j => simp; omega) s
        have htu_lt' : TermVarsLt N' t_u := htu_lt.mono (Nat.le_add_right N r)
        have htu_val' : t_u.realize w_M' = t_u.realize w_M :=
          htu_lt.realize_eq_of_eq_on hw_agree
        have hsx_val : sx.realize w_M' = fM (if b₀ then b else a) := by
          rw [hsu, Term.realize_relabel]
          refine congrArg s.realize (funext fun z ↦ ?_)
          cases z with
          | inl _ =>
              cases b₀ <;> simp [w_M']
              · have h0 : 0 < N := by omega
                simpa [h0] using hw4 0
              · have h1 : 1 < N := by omega
                simpa [h1] using hw4 1
          | inr j =>
              have hnot : ¬ N + j.val < N := by omega
              have hsub : N + j.val - N = j.val := by omega
              simp [w_M', hnot, hsub, j.isLt]
        have hsy_val : sy.realize w_M' = fM (if b₀ then a else b) := by
          rw [hsu, Term.realize_relabel]
          refine congrArg s.realize (funext fun z ↦ ?_)
          cases z with
          | inl _ =>
              cases b₀ <;> simp [w_M']
              · have h1 : 1 < N := by omega
                simpa [h1] using hw4 1
              · have h0 : 0 < N := by omega
                simpa [h0] using hw4 0
          | inr j =>
              have hnot : ¬ N + j.val < N := by omega
              have hsub : N + j.val - N = j.val := by omega
              simp [w_M', hnot, hsub, j.isLt]
        refine ⟨N', sy, insert (t_u, sx) Θ_M, w_M', Nat.le_trans hN4 (Nat.le_add_right N r),
          fun k ↦ by rw [hw_agree k.val (lt_of_lt_of_le k.isLt hN4), hw4 k], hsy_lt, ?_, ?_,
          hsy_val, ?_⟩
        · rintro p' (rfl | hp')
          · exact ⟨htu_lt', hsx_lt⟩
          · exact ⟨(hΘ_lt p' hp').1.mono (Nat.le_add_right N r),
              (hΘ_lt p' hp').2.mono (Nat.le_add_right N r)⟩
        · rintro p' (rfl | hp')
          · exact htu_val'.trans (htu_val.trans hsx_val.symm)
          · rw [(hΘ_lt p' hp').1.realize_eq_of_eq_on hw_agree,
              (hΘ_lt p' hp').2.realize_eq_of_eq_on hw_agree]
            exact hΘ_val p' hp'
        · intro A hA val hval
          have hv01 : val 0 = val 1 := hval (.var 0, .var 1) (Set.mem_insert _ _)
          have h2tu : val 2 = t_u.realize val := hEq_u A hA val fun p' hp' ↦ by
            rcases Set.mem_insert_iff.mp hp' with rfl | hp''
            · exact hv01
            · exact hval p' (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hp''))
          have htusx : t_u.realize val = sx.realize val :=
            hval (t_u, sx) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          have hsxsy : sx.realize val = sy.realize val := by
            simp only [sx, sy, Term.realize_relabel]
            refine congrArg s.realize (funext fun z ↦ ?_)
            cases z with
            | inl _ => cases b₀ <;> simp [hv01]
            | inr j => rfl
          exact h2tu.trans (htusx.trans hsxsy)
  obtain ⟨_, t_d, Θ_M, w_M, _, hw4, _, _, hΘ_val, htd_val, hEq_d⟩ := hchain d hrt
  refine ⟨insert (t_d, .var 3) Θ_M, w_M, hw4, ?_, ?_⟩
  · rintro p' (rfl | hp')
    · simpa [htd_val] using (hw4 3).symm
    · exact hΘ_val p' hp'
  · intro A hA val hval
    have h2td : val 2 = t_d.realize val := hEq_d A hA val fun p' hp' ↦ by
      rcases Set.mem_insert_iff.mp hp' with rfl | hp''
      · exact hval (.var 0, .var 1) (Set.mem_insert _ _)
      · exact hval p' (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hp''))
    have htd3 : t_d.realize val = val 3 :=
      hval (t_d, .var 3) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    exact h2td.trans htd3

/-- **Finite DDT implies EDPC**: if an equational variety `V` algebraizes `S` via finite `(τ, Δ)`
and `S` has a finite deduction–detachment set (`HasFiniteDDT S`), then `V` has EDPC. -/
theorem IsEquationalVariety.hasEDPC_of_hasFiniteDDT {S : SententialLogic L}
    {V : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (hV : IsEquationalVariety V) (hτ : τ.Finite) (hΔ : Δ.Finite)
    (hpair : HasAlgebraizingPair S V τ Δ) (hDDT : HasFiniteDDT S) : HasEDPC V := by
  classical
  obtain ⟨I₀, hI₀fin, hI₀⟩ := hDDT
  let var01 : Fin 2 → Fin 4 := fun i ↦ if i.val = 0 then 0 else 1
  let var23 : Fin 2 → Fin 4 := fun i ↦ if i.val = 0 then 2 else 3
  let l_Δ : List (L.Term (Fin 4)) := hΔ.toFinset.toList.map (Term.relabel var01)
  let Ψ_Δ : Set (L.Term (Fin 4)) := Term.relabel var23 '' Δ
  have hΨ_Δ_fin : Ψ_Δ.Finite := hΔ.image _
  let Φ_EDPC : Set (L.Term (Fin 4)) := ddtFold4 I₀ l_Δ Ψ_Δ
  have hΦ_fin : Φ_EDPC.Finite := ddtFold4_finite hI₀fin l_Δ hΨ_Δ_fin
  let Θ_EDPC : Set (L.Term (Fin 4) × L.Term (Fin 4)) := applyEqTransTerm τ Φ_EDPC
  have hΘ_fin : Θ_EDPC.Finite := applyEqTransTerm_finite hτ hΦ_fin
  let F_EDPC : Finset (L.Term (Fin 4) × L.Term (Fin 4)) := hΘ_fin.toFinset
  let n : ℕ := F_EDPC.card
  let eF : Fin n ≃ F_EDPC := F_EDPC.equivFin.symm
  let p : Fin n → L.Term (Fin 4) := fun i ↦ (eF i).val.1
  let q : Fin n → L.Term (Fin 4) := fun i ↦ (eF i).val.2
  have hpq_mem : ∀ r ∈ Θ_EDPC, ∃ i : Fin n, p i = r.1 ∧ q i = r.2 := fun r hr ↦ by
    let hrF : r ∈ F_EDPC := hΘ_fin.mem_toFinset.mpr hr
    refine ⟨eF.symm ⟨r, hrF⟩, ?_, ?_⟩
    · exact congrArg (fun x : F_EDPC ↦ x.val.1) (eF.apply_symm_apply ⟨r, hrF⟩)
    · exact congrArg (fun x : F_EDPC ↦ x.val.2) (eF.apply_symm_apply ⟨r, hrF⟩)
  have hmem_Θ : ∀ i : Fin n, (p i, q i) ∈ Θ_EDPC := fun i ↦
    hΘ_fin.mem_toFinset.mp (eF i).property
  have hl_subst : ∀ u₀ u₁ v₀ v₁ : L.Term ℕ,
      listSubst4Set l_Δ u₀ u₁ v₀ v₁ = applyFormTrans Δ u₀ u₁ := fun u₀ u₁ v₀ v₁ ↦ by
    ext χ
    simp only [listSubst4Set, l_Δ, Set.mem_image, Set.mem_ofPred_eq, List.mem_map,
      Finset.mem_toList, hΔ.mem_toFinset, mem_applyFormTrans_iff]
    constructor
    · rintro ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩
      refine ⟨δ, hδ, ?_⟩
      rw [Term.subst_relabel]
      congr 1; funext i; fin_cases i <;> rfl
    · rintro ⟨δ, hδ, rfl⟩
      refine ⟨δ.relabel var01, ⟨δ, hδ, rfl⟩, ?_⟩
      rw [Term.subst_relabel]
      congr 1; funext i; fin_cases i <;> rfl
  have hΨ_subst : ∀ u₀ u₁ v₀ v₁ : L.Term ℕ,
      (fun t : L.Term (Fin 4) ↦ t.subst (quadSubst u₀ u₁ v₀ v₁)) '' Ψ_Δ =
        applyFormTrans Δ v₀ v₁ := fun u₀ u₁ v₀ v₁ ↦ by
    ext χ
    simp only [Ψ_Δ, Set.mem_image, exists_exists_and_eq_and, mem_applyFormTrans_iff]
    refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
    rw [Term.subst_relabel]
    have hcomp : (quadSubst u₀ u₁ v₀ v₁) ∘ var23 = pairSubst v₀ v₁ := by
      funext i; fin_cases i <;> rfl
    rw [hcomp]
  have hddt_edpc : ∀ (Γ : Set (L.Term ℕ)) (u₀ u₁ v₀ v₁ : L.Term ℕ),
      S.EntailsSet (Γ ∪ applyFormTrans Δ u₀ u₁) (applyFormTrans Δ v₀ v₁) ↔
        S.EntailsSet Γ ((fun t : L.Term (Fin 4) ↦ t.subst (quadSubst u₀ u₁ v₀ v₁)) '' Φ_EDPC) :=
    fun Γ u₀ u₁ v₀ v₁ ↦ by
      rw [← hl_subst u₀ u₁ v₀ v₁, ← hΨ_subst u₀ u₁ v₀ v₁]
      exact entailsSet_ddtFold4_iff hI₀ Γ l_Δ Ψ_Δ u₀ u₁ v₀ v₁
  let σ₀ : Fin 4 → L.Term ℕ := quadSubst (.var 0) (.var 1) (.var 2) (.var 3)
  have hχ_eq : ∀ χ : L.Term (Fin 4), χ.subst σ₀ = χ.relabel Fin.val := fun χ ↦ by
    induction χ with
    | var i => fin_cases i <;> rfl
    | func f ts ih => simp [Term.subst, Term.relabel, ih]
  let Γ₀ : Set (L.Term ℕ) := (fun t : L.Term (Fin 4) ↦ t.subst σ₀) '' Φ_EDPC
  have hΘ_eq : relabelEq Fin.val '' Θ_EDPC = applyEqTransSet τ Γ₀ := by
    ext r
    simp only [Θ_EDPC, Γ₀, Set.mem_image, mem_applyEqTransTerm_iff, mem_applyEqTransSet_iff,
      mem_applyEqTrans_iff]
    constructor
    · rintro ⟨_, ⟨χ, hχ, e', he', rfl⟩, rfl⟩
      refine ⟨χ.subst σ₀, ⟨χ, hχ, rfl⟩, e', he', ?_⟩
      ext <;> simp [relabelEq_def, substEq1_def, Term.relabel_subst, hχ_eq]
    · rintro ⟨_, ⟨χ, hχ, rfl⟩, e', he', rfl⟩
      refine ⟨_, ⟨χ, hχ, e', he', rfl⟩, ?_⟩
      ext <;> simp [relabelEq_def, substEq1_def, Term.relabel_subst, hχ_eq]
  have hreal_fin4 : ∀ {N : Type w} [L.Structure N] {v : ℕ → N} {a b c d : N}
      (hv : ∀ k : Fin 4, v k.val = (![a, b, c, d] : Fin 4 → N) k) (t : L.Term (Fin 4)),
      (t.relabel Fin.val).realize v = t.realize ![a, b, c, d] := fun {N} _ {v} {a b c d} hv t ↦ by
    rw [Term.realize_relabel]
    exact congrArg t.realize (funext hv)
  refine hasEDPC_iff_exists.mpr ⟨n, p, q, fun M hM ↦ definesPrincipalCongruencesOn_iff.mpr ?_⟩
  intro a b c d
  constructor
  · intro hcd i
    obtain ⟨Θ_M, w_M, hw4, hΘ_val, hEqM⟩ := exists_malcev_eqConseq (V := V) (L := L) a b c d hcd
    have hS_step1 : S.EntailsSet (applyFormTransSet Δ Θ_M ∪ applyFormTrans Δ (.var 0) (.var 1))
        (applyFormTrans Δ (.var 2) (.var 3)) := by
      rw [Set.union_comm, ← applyFormTransSet_insert Δ (.var 0, .var 1) Θ_M]
      exact (hpair.alg2 (insert (.var 0, .var 1) Θ_M) (.var 2, .var 3)).mp hEqM
    have hS_step2 : S.EntailsSet (applyFormTransSet Δ Θ_M) Γ₀ :=
      (hddt_edpc (applyFormTransSet Δ Θ_M) (.var 0) (.var 1) (.var 2) (.var 3)).mp hS_step1
    have hEq_step3 : EqConseqSet V (applyEqTransSet τ (applyFormTransSet Δ Θ_M))
        (applyEqTransSet τ Γ₀) :=
      (hpair.hasAlgSemantics.entailsSet_iff).mp hS_step2
    have hEq_final : EqConseqSet V Θ_M (applyEqTransSet τ Γ₀) :=
      (hasAlgebraizingPair_eqInterderivable_set hpair Θ_M).1.trans hEq_step3
    have hi_rel : relabelEq Fin.val (p i, q i) ∈ applyEqTransSet τ Γ₀ :=
      hΘ_eq ▸ ⟨(p i, q i), hmem_Θ i, rfl⟩
    have hi_concl := hEq_final _ hi_rel M hM w_M hΘ_val
    simpa only [relabelEq_fst, relabelEq_snd, hreal_fin4 hw4 (p i), hreal_fin4 hw4 (q i)]
      using hi_concl
  · intro heq
    let θ := Congruence.principal (L := L) a b
    let Q := Bundled.of (c := L.Structure) θ.Quotient
    have hQ : Q ∈ V := hV.quotient_mem hM θ
    let wbar : ℕ → Q := fun k ↦ match k with
      | 0 => θ.quotMk a | 1 => θ.quotMk b | 2 => θ.quotMk c | _ => θ.quotMk d
    have hwbar4 : ∀ k : Fin 4, wbar k.val = (![θ.quotMk a, θ.quotMk b, θ.quotMk c, θ.quotMk d] :
        Fin 4 → Q) k := fun k ↦ by fin_cases k <;> rfl
    have hS_Γ₀ : S.EntailsSet (Γ₀ ∪ applyFormTrans Δ (.var 0) (.var 1))
        (applyFormTrans Δ (.var 2) (.var 3)) :=
      (hddt_edpc Γ₀ (.var 0) (.var 1) (.var 2) (.var 3)).mpr
        (SententialLogic.EntailsSet.refl S Γ₀)
    have hEq_Γ₀ : EqConseqSet V (applyEqTransSet τ (Γ₀ ∪ applyFormTrans Δ (.var 0) (.var 1)))
        (applyEqTransSet τ (applyFormTrans Δ (.var 2) (.var 3))) :=
      (hpair.hasAlgSemantics.entailsSet_iff).mp hS_Γ₀
    have hEq_ctx : EqConseq V (applyEqTransSet τ Γ₀ ∪ {(.var 0, .var 1)}) (.var 2, .var 3) := by
      have hsub1 : EqConseqSet V (applyEqTransSet τ Γ₀ ∪ {(.var 0, .var 1)})
          (applyEqTransSet τ (Γ₀ ∪ applyFormTrans Δ (.var 0) (.var 1))) := by
        rw [applyEqTransSet_union]
        intro e' he'
        rcases he' with he' | he'
        · exact EqConseq.id (Or.inl he')
        · exact ((hpair.alg4 (.var 0, .var 1)).1 e' he').mono Set.subset_union_right
      exact ((hsub1.trans hEq_Γ₀).trans (hpair.alg4 (.var 2, .var 3)).2) (.var 2, .var 3)
        (Set.mem_singleton _)
    have hwbar_sat : ∀ r ∈ applyEqTransSet τ Γ₀ ∪ {(.var 0, .var 1)},
        r.1.realize wbar = r.2.realize wbar := by
      rintro r (hr | hr)
      · rw [← hΘ_eq] at hr
        rcases hr with ⟨r₀, hr₀, rfl⟩
        obtain ⟨i, hpi, hqi⟩ := hpq_mem r₀ hr₀
        have heqi := congrArg θ.quotMk (heq i)
        rw [← HomClass.realize_term_fin4 θ.quotMk, ← HomClass.realize_term_fin4 θ.quotMk,
          ← hreal_fin4 hwbar4 (p i), ← hreal_fin4 hwbar4 (q i), hpi, hqi] at heqi
        exact heqi
      · rw [Set.mem_singleton_iff.mp hr]
        exact θ.quotMk_eq_iff.mpr (Congruence.self_principal a b)
    have hcdQ : wbar 2 = wbar 3 := hEq_ctx Q hQ wbar hwbar_sat
    exact θ.quotMk_eq_iff.mp hcdQ

/-- **DDT implies EDPC**: if `S` is finitary, `V` is an equational variety algebraizing `S` via
finite `(τ, Δ)`, and `S` has `HasDDT`, then `V` has `HasEDPC`. -/
theorem IsEquationalVariety.hasEDPC_of_hasDDT {S : SententialLogic L}
    {V : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (hV : IsEquationalVariety V) (hfin : S.IsFinitary)
    (hτ : τ.Finite) (hΔ : Δ.Finite) (hpair : HasAlgebraizingPair S V τ Δ) (hDDT : HasDDT S) :
    HasEDPC V :=
  hV.hasEDPC_of_hasFiniteDDT hτ hΔ hpair (hfin.hasFiniteDDT_of_hasDDT hDDT)

end DDTToEDPC

/-! ### 5. Blok–Pigozzi Bridge Equivalences (`DDT ↔ EDPC`) -/

section BridgeEquivalences

variable {L : Language.{u, v}}

/-- **Blok–Pigozzi Bridge (`HasFiniteDDT ↔ HasEDPC`)**: if `S` is finitely algebraizable with
respect to an equational variety `V`, then `S` has the finite deduction–detachment theorem iff
`V` has EDPC. -/
theorem IsFinitelyAlgebraizableWrt.hasFiniteDDT_iff_hasEDPC {S : SententialLogic L}
    {V : Set (Bundled.{w} L.Structure)} (hS : IsFinitelyAlgebraizableWrt S V)
    (hV : IsEquationalVariety V) : HasFiniteDDT S ↔ HasEDPC V :=
  let ⟨_, _, hτ, hΔ, hpair⟩ := hS
  ⟨fun hDDT ↦ hV.hasEDPC_of_hasFiniteDDT hτ hΔ hpair hDDT,
   fun hEDPC ↦ hV.hasFiniteDDT_of_hasEDPC hτ hΔ hpair hEDPC⟩

/-- **Blok–Pigozzi Bridge (`HasDDT ↔ HasEDPC`)**: if `S` is finitary and finitely algebraizable
with respect to an equational variety `V`, then `S` has the deduction–detachment theorem iff `V`
has EDPC. -/
theorem IsFinitelyAlgebraizableWrt.hasDDT_iff_hasEDPC {S : SententialLogic L}
    {V : Set (Bundled.{w} L.Structure)} (hS : IsFinitelyAlgebraizableWrt S V)
    (hfin : S.IsFinitary) (hV : IsEquationalVariety V) : HasDDT S ↔ HasEDPC V :=
  (hfin.hasDDT_iff_hasFiniteDDT).trans (hS.hasFiniteDDT_iff_hasEDPC hV)

/-- Zero-universe specialization of `IsFinitelyAlgebraizableWrt.hasDDT_iff_hasEDPC` over
`L₀ : Language.{0, v}`. -/
theorem IsFinitelyAlgebraizableWrt.hasDDT_iff_hasEDPC_zero {L₀ : Language.{0, v}}
    {S : SententialLogic L₀} {V : Set (Bundled.{w} L₀.Structure)}
    (hS : IsFinitelyAlgebraizableWrt S V) (hfin : S.IsFinitary) (hV : IsEquationalVariety V) :
    HasDDT S ↔ HasEDPC V :=
  hS.hasDDT_iff_hasEDPC hfin hV

/-- If `K` is the equivalent algebraic semantics of a finitely algebraizable logic `S`, then `S`
is finitely algebraizable with respect to `K`. -/
theorem IsEquivAlgSemantics.isFinitelyAlgebraizableWrt {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsEquivAlgSemantics S K)
    (hfa : IsFinitelyAlgebraizable.{u, v, w'} S) :
    IsFinitelyAlgebraizableWrt S K :=
  let ⟨_, τ, Δ, hτ, hΔ, hpair'⟩ := hfa
  let ⟨_, _, hpairK⟩ := hK.1
  ⟨τ, Δ, hτ, hΔ, hpair'.transfer hpairK⟩

/-- **Blok–Pigozzi Bridge for Equivalent Algebraic Semantics (`HasFiniteDDT ↔ HasEDPC`)**:
if `V` is an equational variety serving as the equivalent algebraic semantics of a finitely
algebraizable logic `S`, then `HasFiniteDDT S ↔ HasEDPC V`. -/
theorem IsEquivAlgSemantics.hasFiniteDDT_iff_hasEDPC {S : SententialLogic L}
    {V : Set (Bundled.{w} L.Structure)} (hEAS : IsEquivAlgSemantics S V)
    (hfa : IsFinitelyAlgebraizable.{u, v, w'} S) (hV : IsEquationalVariety V) :
    HasFiniteDDT S ↔ HasEDPC V :=
  (hEAS.isFinitelyAlgebraizableWrt hfa).hasFiniteDDT_iff_hasEDPC hV

/-- **Blok–Pigozzi Bridge for Equivalent Algebraic Semantics (`HasDDT ↔ HasEDPC`)**:
if `S` is finitary and finitely algebraizable with equivalent algebraic semantics an equational
variety `V`, then `HasDDT S ↔ HasEDPC V`. -/
theorem IsEquivAlgSemantics.hasDDT_iff_hasEDPC {S : SententialLogic L}
    {V : Set (Bundled.{w} L.Structure)} (hEAS : IsEquivAlgSemantics S V)
    (hfin : S.IsFinitary) (hfa : IsFinitelyAlgebraizable.{u, v, w'} S)
    (hV : IsEquationalVariety V) : HasDDT S ↔ HasEDPC V :=
  (hEAS.isFinitelyAlgebraizableWrt hfa).hasDDT_iff_hasEDPC hfin hV

/-- Zero-universe specialization of `IsEquivAlgSemantics.hasDDT_iff_hasEDPC` over
`L₀ : Language.{0, v}`. -/
theorem IsEquivAlgSemantics.hasDDT_iff_hasEDPC_zero {L₀ : Language.{0, v}}
    {S : SententialLogic L₀} {V : Set (Bundled.{w} L₀.Structure)}
    (hEAS : IsEquivAlgSemantics S V) (hfin : S.IsFinitary)
    (hfa : IsFinitelyAlgebraizable.{0, v, w'} S) (hV : IsEquationalVariety V) :
    HasDDT S ↔ HasEDPC V :=
  hEAS.hasDDT_iff_hasEDPC hfin hfa hV

end BridgeEquivalences

end FirstOrder.Language
