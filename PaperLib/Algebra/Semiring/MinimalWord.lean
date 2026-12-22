/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Semiring.Flat
public import PaperLib.Algebra.Semiring.TwoElementIdempotent

/-!
# Minimal Words, Isoterms, and Flat Word Semirings in AI-Semiring Varieties

This module develops minimal words (`PaperLib.AddIdempSemiring.IsMinimalWord`) and isoterms
(`PaperLib.AddIdempSemiring.IsIsoterm`) for constant-free additively idempotent semirings, proves
their equivalence via distributive word-support normal forms, establishes invariance of word
minimality under injective alphabet relabellings
(`PaperLib.AddIdempSemiring.IsMinimalWord.relabel_of_injective`,
`PaperLib.AddIdempSemiring.IsMinimalWord.map_option`), proves the Ren–Jackson–Zhao–Lei
characterization (`PaperLib.AddIdempSemiring.isMinimalWord_iff_mem_variety` and its universe-general
form `PaperLib.AddIdempSemiring.isMinimalWord_iff_ulift_mem_variety`) identifying minimal words `w`
of `S` with singleton flat word semirings `S(w)` belonging to the variety `V(S)`, and proves
variable-inclusion lemmas (`PaperLib.AddIdempSemiring.vars_subset_of_absorb_of_exists_id_non_le`)
together with positive and negative witnesses on `FlatWordSemiring` and `AddIdempSemiring.D2`. All
definitions and theorems in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AddIdempSemiring.IsMinimalWord`: predicate asserting that `w : FreeSemigroup α`
  admits no nontrivial absorption `w ≈ w + u` in `S`.
* `PaperLib.AddIdempSemiring.IsIsoterm`: predicate asserting that every term equivalent to
  `w.toTerm` in `S` has distributive word support `{w}`.

## Main results

* `PaperLib.AddIdempSemiring.isMinimalWord_def`, `PaperLib.AddIdempSemiring.isMinimalWord_iff`,
  `PaperLib.AddIdempSemiring.isMinimalWord_iff_absorbEq`: definitional and absorption-equation
  characterizations of `IsMinimalWord`.
* `PaperLib.AddIdempSemiring.isIsoterm_def`, `PaperLib.AddIdempSemiring.isIsoterm_iff`,
  `PaperLib.AddIdempSemiring.isMinimalWord_iff_isIsoterm`: equivalence between minimal words and
  isoterms.
* `PaperLib.AddIdempSemiring.isMinimalWord_iff_of_equiv`,
  `PaperLib.AddIdempSemiring.isMinimalWord_ulift_iff`: isomorphism and `ULift` invariance of word
  minimality.
* `PaperLib.AddIdempSemiring.IsMinimalWord.relabel_of_injective`,
  `PaperLib.AddIdempSemiring.isMinimalWord_map_iff_of_injective`,
  `PaperLib.AddIdempSemiring.IsMinimalWord.map_option`: preservation and reflection of word
  minimality under injective alphabet relabellings and `Option.some`.
* `PaperLib.AddIdempSemiring.isMinimalWord_iff_forall_finEquation`,
  `PaperLib.AddIdempSemiring.isMinimalWord_iff_mem_variety`,
  `PaperLib.AddIdempSemiring.isMinimalWord_iff_ulift_mem_variety`: Ren–Jackson–Zhao–Lei variety
  membership characterization of minimal words via `FlatWordSemiring {w}`.
* `PaperLib.AddIdempSemiring.vars_subset_of_absorb_of_id_non_le`,
  `PaperLib.AddIdempSemiring.vars_subset_of_absorb_of_exists_id_non_le`: variable containment
  `u.vars ⊆ w.vars` from `w ≈ w + u` via a local identity-absorber pair `(o, z)`.
* `PaperLib.AddIdempSemiring.isMinimalWord_flatWordSemiring_of_mem_wordSubwords`,
  `PaperLib.AddIdempSemiring.isMinimalWord_flatWordSemiring_self`,
  `PaperLib.AddIdempSemiring.isMinimalWord_flatWordSemiring_mul_fin2`,
  `PaperLib.AddIdempSemiring.not_isMinimalWord_D2_mul_self`,
  `PaperLib.AddIdempSemiring.not_isMinimalWord_D2_sq`: positive and negative witnesses on
  `FlatWordSemiring` and `AddIdempSemiring.D2`.

## References

* M. Jackson, M. Ren, and X. Zhao, *Nonfinitely based ai-semirings with finitely based semigroup
  reducts*, J. Algebra **611** (2022), 211–245, doi:10.1016/j.jalgebra.2022.07.042.
* M. Kuřil and L. Polák, *On varieties of semilattice-ordered semigroups*, Semigroup Forum **71**
  (2005), no. 1, 27–48, doi:10.1007/s00233-004-0176-3.
* J. S. Golan, *Semirings and their Applications*, Kluwer Academic Publishers, 1999,
  doi:10.1007/978-94-015-9333-5, ISBN 978-0-7923-5786-5.
* J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  doi:10.1093/oso/9780198511946.001.0001, ISBN 0-19-851194-9.
* Jun Jiao, Miaomiao Ren, *The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$*,
  arXiv:2607.09677 (2026) (source licensed under CC BY 4.0).

## Tags

additively idempotent semiring, minimal word, isoterm, flat word semiring, variety
-/

public section

universe u v

open FirstOrder FirstOrder.Language _root_.AddIdempSemiring

namespace PaperLib.AddIdempSemiring

/-! ### Minimal Words and Isoterms -/

section MinimalAndIsoterm

/-- A nonempty word `w : FreeSemigroup α` is *minimal* for an additively idempotent semiring `S`
if whenever `S` satisfies `w ≈ w + u` for a word `u : FreeSemigroup α`, one has `u = w`. -/
@[expose] def IsMinimalWord (S : Type*) [AddIdempSemiring S] {α : Type*}
    (w : FreeSemigroup α) : Prop :=
  ∀ u : FreeSemigroup α, SatisfiesEquation S w.toTerm (addTerm w.toTerm u.toTerm) → u = w

/-- Definitional equality for `PaperLib.AddIdempSemiring.IsMinimalWord`. -/
theorem isMinimalWord_def (S : Type*) [AddIdempSemiring S] {α : Type*} (w : FreeSemigroup α) :
    IsMinimalWord S w =
      ∀ u : FreeSemigroup α, SatisfiesEquation S w.toTerm (addTerm w.toTerm u.toTerm) → u = w :=
  rfl

/-- Characterization of `PaperLib.AddIdempSemiring.IsMinimalWord`. -/
@[grind =]
theorem isMinimalWord_iff {S : Type*} [AddIdempSemiring S] {α : Type*} {w : FreeSemigroup α} :
    IsMinimalWord S w ↔
      ∀ u : FreeSemigroup α, SatisfiesEquation S w.toTerm (addTerm w.toTerm u.toTerm) → u = w :=
  Iff.rfl

private lemma satisfiesEquation_self_addTerm_iff {S α : Type*} [AddIdempSemiring S]
    (t₁ t₂ : addIdempSemiring.Term α) :
    SatisfiesEquation S t₁ (addTerm t₁ t₂) ↔ SatisfiesEquation S (addTerm t₂ t₁) t₁ := by
  simp only [satisfiesEquation_iff, realize_addTerm]
  refine forall_congr' fun v ↦ ?_
  rw [add_comm (t₂.realize v) (t₁.realize v)]
  exact eq_comm

/-- Equivalent absorption-equation characterization of `PaperLib.AddIdempSemiring.IsMinimalWord`:
`w` is minimal for `S` iff every word `u` satisfying `u + w ≈ w` in `S` equals `w`. -/
theorem isMinimalWord_iff_absorbEq {S : Type*} [AddIdempSemiring S] {α : Type*}
    {w : FreeSemigroup α} :
    IsMinimalWord S w ↔
      ∀ u : FreeSemigroup α, SatisfiesEquation S (addTerm u.toTerm w.toTerm) w.toTerm → u = w := by
  rw [isMinimalWord_iff]
  exact forall_congr' fun u ↦ imp_congr (satisfiesEquation_self_addTerm_iff w.toTerm u.toTerm)
    Iff.rfl

/-- A nonempty word `w : FreeSemigroup α` is an *isoterm* for an additively idempotent semiring `S`
if every `addIdempSemiring`-term `t` with `S ⊨ w.toTerm ≈ t` has distributive word support `{w}`. -/
@[expose] def IsIsoterm (S : Type*) [AddIdempSemiring S] {α : Type*} [DecidableEq α]
    (w : FreeSemigroup α) : Prop :=
  ∀ t : addIdempSemiring.Term α, SatisfiesEquation S w.toTerm t → t.wordSupport = {w}

/-- Definitional equality for `PaperLib.AddIdempSemiring.IsIsoterm`. -/
theorem isIsoterm_def (S : Type*) [AddIdempSemiring S] {α : Type*} [DecidableEq α]
    (w : FreeSemigroup α) :
    IsIsoterm S w =
      ∀ t : addIdempSemiring.Term α, SatisfiesEquation S w.toTerm t → t.wordSupport = {w} :=
  rfl

/-- Characterization of `PaperLib.AddIdempSemiring.IsIsoterm`. -/
@[grind =]
theorem isIsoterm_iff {S : Type*} [AddIdempSemiring S] {α : Type*} [DecidableEq α]
    {w : FreeSemigroup α} :
    IsIsoterm S w ↔
      ∀ t : addIdempSemiring.Term α, SatisfiesEquation S w.toTerm t → t.wordSupport = {w} :=
  Iff.rfl

/-- A word `w` is minimal for `S` if and only if `w` is an isoterm for `S`. -/
theorem isMinimalWord_iff_isIsoterm {S : Type*} [AddIdempSemiring S] {α : Type*} [DecidableEq α]
    {w : FreeSemigroup α} :
    IsMinimalWord S w ↔ IsIsoterm S w := by
  rw [isMinimalWord_iff_absorbEq, isIsoterm_iff]
  constructor
  · intro hw t ht
    have habs := ((satisfiesEquation_iff_forall_wordSupport_absorb w.toTerm t).mp ht).2
    refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨t.wordSupport_nonempty, ?_⟩
    intro u hu
    exact hw u (habs u hu)
  · intro hiso u hu
    have hsup := hiso (addTerm w.toTerm u.toTerm)
      ((satisfiesEquation_self_addTerm_iff w.toTerm u.toTerm).mpr hu)
    rw [Term.wordSupport_addTerm, Term.wordSupport_toTerm, Term.wordSupport_toTerm] at hsup
    have hmem : u ∈ ({w} : Finset (FreeSemigroup α)) := by
      rw [← hsup]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self u)
    exact Finset.mem_singleton.mp hmem

/-- Word minimality is invariant under `addIdempSemiring`-isomorphism. -/
theorem isMinimalWord_iff_of_equiv {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    (e : S ≃[addIdempSemiring] T) {α : Type*} {w : FreeSemigroup α} :
    IsMinimalWord S w ↔ IsMinimalWord T w := by
  simp only [isMinimalWord_iff]
  exact forall_congr' fun _ ↦ imp_congr e.satisfiesEquation_iff Iff.rfl

/-- Word minimality is invariant under universe lifting `ULift` of the carrier semiring. -/
theorem isMinimalWord_ulift_iff {S : Type u} [AddIdempSemiring S] {α : Type*}
    {w : FreeSemigroup α} :
    IsMinimalWord (ULift.{v} S) w ↔ IsMinimalWord S w := by
  simp only [isMinimalWord_iff]
  refine forall_congr' fun u ↦ imp_congr ?_ Iff.rfl
  change @SatisfiesEquation addIdempSemiring (ULift.{v} S) toStructure _
      w.toTerm (addTerm w.toTerm u.toTerm) ↔
    SatisfiesEquation S w.toTerm (addTerm w.toTerm u.toTerm)
  rw [toStructure_ulift_eq_uliftStructure]
  exact (FirstOrder.Language.Equiv.ulift addIdempSemiring S).satisfiesEquation_iff

end MinimalAndIsoterm

/-! ### Alphabet Lifting of Word Minimality -/

section AlphabetLifting

private lemma toList_map_eq {α β : Type*} (f : α → β) (w : FreeSemigroup α) :
    (w.map f).toList = w.toList.map f := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 a y _ ihy =>
    rw [map_mul, FreeSemigroup.map_of, FreeSemigroup.toList_mul, FreeSemigroup.toList_mul,
      FreeSemigroup.toList_of, FreeSemigroup.toList_of, List.map_append, List.map_singleton, ihy]

private lemma freeSemigroup_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (FreeSemigroup.map f) := fun u v h ↦ by
  apply FreeSemigroup.toList_injective
  apply List.map_injective_iff.mpr hf
  rw [← toList_map_eq, ← toList_map_eq, h]

private lemma lift_comp_lift {α β γ : Type*} [Semigroup γ] (v : β → γ) (ψ : α → FreeSemigroup β)
    (u : FreeSemigroup α) :
    FreeSemigroup.lift (fun a ↦ FreeSemigroup.lift v (ψ a)) u =
      FreeSemigroup.lift v (FreeSemigroup.lift ψ u) := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 _ => rw [FreeSemigroup.lift_of, FreeSemigroup.lift_of]
  | ih2 _ _ ihx ihy => rw [map_mul, map_mul, map_mul, ihx, ihy]

private lemma realize_subst_toTerm {S α β : Type*} [AddIdempSemiring S]
    (u : FreeSemigroup α) (ψ : α → FreeSemigroup β) (v : β → S) :
    (u.toTerm.subst (fun a ↦ (ψ a).toTerm)).realize v =
      (FreeSemigroup.lift ψ u).toTerm.realize v := by
  rw [Term.realize_subst, FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm]
  simpa only [FreeSemigroup.realize_toTerm] using lift_comp_lift v ψ u

private lemma lift_map_eq {α β γ : Type*} [Semigroup γ] (f : α → β) (ψ : β → γ)
    (w : FreeSemigroup α) :
    FreeSemigroup.lift ψ (w.map f) = FreeSemigroup.lift (ψ ∘ f) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rw [FreeSemigroup.map_of, FreeSemigroup.lift_of, FreeSemigroup.lift_of]; rfl
  | ih2 _ _ ihx ihy => rw [map_mul, map_mul, map_mul, ihx, ihy]

private lemma lift_of_self {α : Type*} (w : FreeSemigroup α) :
    FreeSemigroup.lift FreeSemigroup.of w = w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ ihx ihy => rw [map_mul, ihx, ihy]

private lemma length_lift_le_and_eq_iff {α β : Type*} {ψ₁ ψ₂ : β → FreeSemigroup α}
    (hle : ∀ b : β, (ψ₁ b).length ≤ (ψ₂ b).length) (u : FreeSemigroup β) :
    (FreeSemigroup.lift ψ₁ u).length ≤ (FreeSemigroup.lift ψ₂ u).length ∧
      ((FreeSemigroup.lift ψ₁ u).length = (FreeSemigroup.lift ψ₂ u).length →
        ∀ b ∈ u.toList, (ψ₁ b).length = (ψ₂ b).length) := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 b =>
    simp only [FreeSemigroup.lift_of, FreeSemigroup.toList_of, List.mem_singleton]
    exact ⟨hle b, fun h _ hb ↦ hb ▸ h⟩
  | ih2 x y ihx ihy =>
    simp only [map_mul, FreeSemigroup.length_mul, FreeSemigroup.toList_mul, List.mem_append]
    refine ⟨Nat.add_le_add ihx.1 ihy.1, fun heq b hb ↦ ?_⟩
    have hxeq :
        (FreeSemigroup.lift ψ₁ (FreeSemigroup.of x)).length =
          (FreeSemigroup.lift ψ₂ (FreeSemigroup.of x)).length := by
      have _ := ihx.1
      have _ := ihy.1
      omega
    have hyeq : (FreeSemigroup.lift ψ₁ y).length = (FreeSemigroup.lift ψ₂ y).length := by
      have _ := ihx.1
      have _ := ihy.1
      omega
    rcases hb with hb | hb
    · exact ihx.2 hxeq b hb
    · exact ihy.2 hyeq b hb

/-- If `w : FreeSemigroup α` is minimal for `S` and `g : α → β` is injective, then `w.map g` is
minimal for `S` over the enlarged alphabet `β`. -/
theorem IsMinimalWord.relabel_of_injective {S : Type*} [AddIdempSemiring S] {α β : Type*}
    {w : FreeSemigroup α} (hw : IsMinimalWord S w) {g : α → β} (hg : Function.Injective g) :
    IsMinimalWord S (w.map g) := by
  classical
  rw [isMinimalWord_iff]
  intro u' hu'
  -- Step 1: Build a left-inverse retraction `f₁ : β → α` for `g` and two length-separating
  -- substitutions `ψ₁, ψ₂ : β → FreeSemigroup α`.
  let f₁ : β → α := fun b ↦ if h : ∃ a : α, g a = b then h.choose else w.head
  have hf₁_comp : f₁ ∘ g = id := by
    funext a
    have hex : ∃ a' : α, g a' = g a := ⟨a, rfl⟩
    dsimp only [Function.comp_apply, f₁, id]
    simp only [hex, ↓reduceDIte]
    exact hg hex.choose_spec
  let ψ₁ : β → FreeSemigroup α := fun b ↦ FreeSemigroup.of (f₁ b)
  let ψ₂ : β → FreeSemigroup α := fun b ↦
    if ∃ a : α, g a = b then FreeSemigroup.of (f₁ b)
    else FreeSemigroup.of w.head * FreeSemigroup.of w.head
  -- Step 2: Any substitution `ψ` retracting `g` maps `u'` back to `w` by minimality of `w`.
  have hψ_absorb : ∀ ψ : β → FreeSemigroup α, (∀ a : α, ψ (g a) = FreeSemigroup.of a) →
      FreeSemigroup.lift ψ u' = w := by
    intro ψ hψ
    have hwψ : FreeSemigroup.lift ψ (w.map g) = w := by
      rw [lift_map_eq, show ψ ∘ g = FreeSemigroup.of from funext hψ, lift_of_self]
    refine isMinimalWord_iff.mp hw (FreeSemigroup.lift ψ u') ?_
    rw [satisfiesEquation_iff]
    intro v
    have hsub := satisfiesEquation_iff.mp (hu'.subst (fun b ↦ (ψ b).toTerm)) v
    rw [subst_addTerm, realize_addTerm, realize_subst_toTerm, realize_subst_toTerm, hwψ] at hsub
    rwa [realize_addTerm]
  have hu₁ : FreeSemigroup.lift ψ₁ u' = w :=
    hψ_absorb ψ₁ fun a ↦ congrArg FreeSemigroup.of (congrFun hf₁_comp a)
  have hu₂ : FreeSemigroup.lift ψ₂ u' = w :=
    hψ_absorb ψ₂ fun a ↦ by
      have hex : ∃ a' : α, g a' = g a := ⟨a, rfl⟩
      dsimp only [ψ₂]
      simp only [hex, ↓reduceIte]
      exact congrArg FreeSemigroup.of (congrFun hf₁_comp a)
  -- Step 3: Length comparison between `lift ψ₁ u'` and `lift ψ₂ u'` forces every letter of `u'`
  -- into `Set.range g`, so `u' = (u'.map f₁).map g = w.map g`.
  have hle : ∀ b : β, (ψ₁ b).length ≤ (ψ₂ b).length := by
    intro b
    dsimp only [ψ₁, ψ₂]
    split_ifs
    · exact le_rfl
    · simp only [FreeSemigroup.length_mul, FreeSemigroup.length_of]
      omega
  have hlen_eq : (FreeSemigroup.lift ψ₁ u').length = (FreeSemigroup.lift ψ₂ u').length := by
    rw [hu₁, hu₂]
  have hall_range : ∀ b ∈ u'.toList, ∃ a : α, g a = b := by
    intro b hb
    have hblen := (length_lift_le_and_eq_iff hle u').2 hlen_eq b hb
    by_contra hnot
    change (FreeSemigroup.of (f₁ b)).length =
      (if ∃ a : α, g a = b then FreeSemigroup.of (f₁ b)
        else FreeSemigroup.of w.head * FreeSemigroup.of w.head).length at hblen
    simp only [hnot, ↓reduceIte, FreeSemigroup.length_mul, FreeSemigroup.length_of] at hblen
    omega
  have hmap_f₁ : u'.map f₁ = w := hu₁
  have hgf₁_mem : ∀ b ∈ u'.toList, g (f₁ b) = b := by
    intro b hb
    have hex := hall_range b hb
    dsimp only [f₁]
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec
  have hmap_gf₁ : (u'.map f₁).map g = u' := by
    apply FreeSemigroup.toList_injective
    rw [toList_map_eq, toList_map_eq, List.map_map]
    calc
      List.map (g ∘ f₁) u'.toList = List.map id u'.toList :=
        List.map_congr_left fun b hb ↦ hgf₁_mem b hb
      _ = u'.toList := List.map_id _
  rw [← hmap_f₁, hmap_gf₁]

/-- Along any injective map `g : α → β`, `w.map g` is minimal for `S` iff `w` is minimal for `S`. -/
theorem isMinimalWord_map_iff_of_injective {S : Type*} [AddIdempSemiring S] {α β : Type*}
    {w : FreeSemigroup α} {g : α → β} (hg : Function.Injective g) :
    IsMinimalWord S (w.map g) ↔ IsMinimalWord S w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.relabel_of_injective hg⟩
  rw [isMinimalWord_iff]
  intro u hu
  refine freeSemigroup_map_injective hg (isMinimalWord_iff.mp h (u.map g) ?_)
  rw [satisfiesEquation_iff]
  intro v
  have hv := satisfiesEquation_iff.mp hu (v ∘ g)
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm] at hv ⊢
  rwa [lift_map_eq, lift_map_eq]

/-- If `w : FreeSemigroup α` is minimal for `S`, then `w.map Option.some` is minimal for `S` over
`Option α`. -/
theorem IsMinimalWord.map_option {S : Type*} [AddIdempSemiring S] {α : Type*}
    {w : FreeSemigroup α} (hw : IsMinimalWord S w) :
    IsMinimalWord S (w.map Option.some) :=
  hw.relabel_of_injective (Option.some_injective α)

end AlphabetLifting

/-! ### Ren–Jackson–Zhao–Lei Characterization of Minimal Words via `FlatWordSemiring` -/

section VarietyCharacterization

private def prependTerm {β : Type*} : List β → addIdempSemiring.Term β → addIdempSemiring.Term β
  | [], t => t
  | b :: bs, t => mulTerm (FreeSemigroup.ofList (b :: bs) (List.cons_ne_nil b bs)).toTerm t

private def appendTerm {β : Type*} (t : addIdempSemiring.Term β) :
    List β → addIdempSemiring.Term β
  | [] => t
  | b :: bs => mulTerm t (FreeSemigroup.ofList (b :: bs) (List.cons_ne_nil b bs)).toTerm

private def wrapTerm {β : Type*} (l : List β) (t : addIdempSemiring.Term β) (r : List β) :
    addIdempSemiring.Term β :=
  appendTerm (prependTerm l t) r

private lemma satisfiesEquation_wrapTerm {S β : Type*} [AddIdempSemiring S]
    {t₁ t₂ : addIdempSemiring.Term β} (h : SatisfiesEquation S t₁ t₂) (l r : List β) :
    SatisfiesEquation S (wrapTerm l t₁ r) (wrapTerm l t₂ r) := by
  have hp : SatisfiesEquation S (prependTerm l t₁) (prependTerm l t₂) := by
    cases l with
    | nil => exact h
    | cons b bs =>
      rw [satisfiesEquation_iff]
      intro v
      dsimp only [prependTerm]
      rw [realize_mulTerm, realize_mulTerm, satisfiesEquation_iff.mp h v]
  cases r with
  | nil => exact hp
  | cons b bs =>
    rw [satisfiesEquation_iff]
    intro v
    dsimp only [wrapTerm, appendTerm]
    rw [realize_mulTerm, realize_mulTerm, satisfiesEquation_iff.mp hp v]

private lemma wordSupport_prependTerm {β : Type*} [DecidableEq β] (l : List β)
    (t : addIdempSemiring.Term β) :
    (prependTerm l t).wordSupport = t.wordSupport.image (FreeSemigroup.prependList l) := by
  cases l with
  | nil =>
    have hid : FreeSemigroup.prependList ([] : List β) = id := funext fun _ ↦ rfl
    rw [hid, Finset.image_id]
    rfl
  | cons b bs =>
    ext x
    dsimp only [prependTerm]
    rw [Term.wordSupport_mulTerm, Term.wordSupport_toTerm, mem_mulFinset, Finset.mem_image]
    simp only [Finset.mem_singleton, exists_eq_left]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    have heq : FreeSemigroup.ofList (b :: bs) (List.cons_ne_nil b bs) * u =
        FreeSemigroup.prependList (b :: bs) u := by
      apply FreeSemigroup.toList_injective
      rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_ofList, FreeSemigroup.toList_prependList]
    rw [heq]

private lemma wordSupport_wrapTerm {β : Type*} [DecidableEq β] (l : List β)
    (t : addIdempSemiring.Term β) (r : List β) :
    (wrapTerm l t r).wordSupport =
      t.wordSupport.image (fun x ↦ FreeSemigroup.wrapList l x r) := by
  have ha : ∀ s : addIdempSemiring.Term β,
      (appendTerm s r).wordSupport =
        s.wordSupport.image (fun x ↦ FreeSemigroup.appendList x r) := by
    intro s
    cases r with
    | nil =>
      have hid : (fun x : FreeSemigroup β ↦ FreeSemigroup.appendList x []) = id := by
        funext x
        apply FreeSemigroup.toList_injective
        rw [FreeSemigroup.toList_appendList, List.append_nil]
        rfl
      rw [hid, Finset.image_id]
      rfl
    | cons b bs =>
      ext x
      dsimp only [appendTerm]
      rw [Term.wordSupport_mulTerm, Term.wordSupport_toTerm, mem_mulFinset, Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu, _, hv, rfl⟩
        rw [Finset.mem_singleton.mp hv]
        refine ⟨u, hu, FreeSemigroup.toList_injective ?_⟩
        rw [FreeSemigroup.toList_appendList, FreeSemigroup.toList_mul, FreeSemigroup.toList_ofList]
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u, hu, FreeSemigroup.ofList (b :: bs) (List.cons_ne_nil b bs),
          Finset.mem_singleton_self _, FreeSemigroup.toList_injective ?_⟩
        rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_ofList, FreeSemigroup.toList_appendList]
  dsimp only [wrapTerm]
  rw [ha, wordSupport_prependTerm, Finset.image_image]
  rfl

private lemma wordSupport_subst_toTerm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (t : addIdempSemiring.Term α) (ψ : α → FreeSemigroup β) :
    (t.subst (fun a ↦ (ψ a).toTerm)).wordSupport =
      t.wordSupport.image (FreeSemigroup.lift ψ) := by
  induction t using term_ind with
  | var a =>
    change (ψ a).toTerm.wordSupport = (Term.var a : addIdempSemiring.Term α).wordSupport.image _
    rw [Term.wordSupport_toTerm, Term.wordSupport_var, Finset.image_singleton,
      FreeSemigroup.lift_of]
  | add t₁ t₂ ih₁ ih₂ =>
    rw [subst_addTerm, Term.wordSupport_addTerm, Term.wordSupport_addTerm, Finset.image_union,
      ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    ext x
    rw [subst_mulTerm, Term.wordSupport_mulTerm, Term.wordSupport_mulTerm, ih₁, ih₂]
    simp only [mem_mulFinset, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨u₁ * u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, map_mul (FreeSemigroup.lift ψ) u₁ u₂⟩
    · rintro ⟨_, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
      exact ⟨FreeSemigroup.lift ψ u₁, ⟨u₁, hu₁, rfl⟩, FreeSemigroup.lift ψ u₂, ⟨u₂, hu₂, rfl⟩,
        (map_mul (FreeSemigroup.lift ψ) u₁ u₂).symm⟩

private def optionWordVal {α : Type v} {W : Set (FreeSemigroup α)} {n : ℕ}
    (v : Fin n → FlatWordSemiring W) (i : Fin n) : FreeSemigroup (Option α) :=
  match v i with
  | .zero => FreeSemigroup.of none
  | .word s _ => s.map Option.some

private lemma lift_optionWordVal_of_eq_word {α : Type v} {W : Set (FreeSemigroup α)} {n : ℕ}
    (v : Fin n → FlatWordSemiring W) (m : FreeSemigroup (Fin n)) {s : FreeSemigroup α}
    {hs : s ∈ wordSubwords W} (hm : FreeSemigroup.lift v m = FlatWordSemiring.word s hs) :
    FreeSemigroup.lift (optionWordVal v) m = s.map Option.some := by
  induction m using FreeSemigroup.recOnMul generalizing s with
  | ih1 i =>
    rw [FreeSemigroup.lift_of] at hm ⊢
    dsimp only [optionWordVal]
    rw [hm]
  | ih2 i m₂ ih₁ ih₂ =>
    rw [map_mul] at hm ⊢
    cases h₁ : FreeSemigroup.lift v (FreeSemigroup.of i) with
    | zero =>
      rw [h₁, FlatWordSemiring.zero_eq, zero_mul] at hm
      exact False.elim (FlatWordSemiring.word_ne_zero s hs hm.symm)
    | word s₁ hs₁ =>
      cases h₂ : FreeSemigroup.lift v m₂ with
      | zero =>
        rw [h₂, FlatWordSemiring.zero_eq, mul_zero] at hm
        exact False.elim (FlatWordSemiring.word_ne_zero s hs hm.symm)
      | word s₂ hs₂ =>
        rw [h₁, h₂] at hm
        by_cases hmem : s₁ * s₂ ∈ wordSubwords W
        · rw [FlatWordSemiring.mul_word_word_of_mem hs₁ hs₂ hmem] at hm
          have hs_eq : s₁ * s₂ = s := FlatWordSemiring.word_inj.mp hm
          rw [ih₁ h₁, ih₂ h₂, ← map_mul, hs_eq]
        · rw [FlatWordSemiring.mul_word_word_of_notMem hs₁ hs₂ hmem] at hm
          exact False.elim (FlatWordSemiring.word_ne_zero s hs hm.symm)

private lemma exists_word_of_none_notMem_lift_optionWordVal {α : Type v}
    {W : Set (FreeSemigroup α)} {n : ℕ} (v : Fin n → FlatWordSemiring W)
    (m : FreeSemigroup (Fin n))
    (hnone : none ∉ (FreeSemigroup.lift (optionWordVal v) m).toList) :
    ∃ s : FreeSemigroup α,
      FreeSemigroup.lift (optionWordVal v) m = s.map Option.some ∧
        ∀ hs : s ∈ wordSubwords W, FreeSemigroup.lift v m = FlatWordSemiring.word s hs := by
  induction m using FreeSemigroup.recOnMul with
  | ih1 i =>
    rw [FreeSemigroup.lift_of] at hnone
    dsimp only [optionWordVal] at hnone ⊢
    cases hvi : v i with
    | zero =>
      rw [hvi, FreeSemigroup.toList_of] at hnone
      exact False.elim (hnone (List.mem_singleton_self none))
    | word s hs₀ =>
      exact ⟨s, by rw [FreeSemigroup.lift_of]; dsimp only [optionWordVal]; rw [hvi],
        fun _ ↦ by rw [FreeSemigroup.lift_of, hvi]⟩
  | ih2 i m₂ ih₁ ih₂ =>
    rw [map_mul, FreeSemigroup.toList_mul, List.mem_append, not_or] at hnone
    obtain ⟨s₁, heq₁, hv₁⟩ := ih₁ hnone.1
    obtain ⟨s₂, heq₂, hv₂⟩ := ih₂ hnone.2
    refine ⟨s₁ * s₂, by rw [map_mul, heq₁, heq₂, map_mul], fun hs ↦ ?_⟩
    obtain ⟨w, hwW, hsub⟩ := mem_wordSubwords_iff.mp hs
    have hs₁ : s₁ ∈ wordSubwords W :=
      mem_wordSubwords_iff.mpr ⟨w, hwW, (FreeSemigroup.IsSubword.left_of_mul s₁ s₂).trans hsub⟩
    have hs₂ : s₂ ∈ wordSubwords W :=
      mem_wordSubwords_iff.mpr ⟨w, hwW, (FreeSemigroup.IsSubword.right_of_mul s₁ s₂).trans hsub⟩
    rw [map_mul, hv₁ hs₁, hv₂ hs₂, FlatWordSemiring.mul_word_word_of_mem hs₁ hs₂ hs]

private lemma realize_flatWordSemiring_eq_word_imp {S : Type u} [AddIdempSemiring S]
    {α : Type v} {w : FreeSemigroup α} (hw : IsMinimalWord S w) {n : ℕ}
    {p q : addIdempSemiring.Term (Fin n)} (hpq : SatisfiesEquation S p q)
    (v : Fin n → FlatWordSemiring ({w} : Set (FreeSemigroup α)))
    {u : FreeSemigroup α} {hu : u ∈ wordSubwords ({w} : Set (FreeSemigroup α))}
    (hp : p.realize v = FlatWordSemiring.word u hu) :
    q.realize v = FlatWordSemiring.word u hu := by
  classical
  -- Step 1: Decompose `w = l ++ u ++ r` and lift to `Option α` via `optionWordVal v`, wrapping
  -- substituted terms `p.subst σ` and `q.subst σ` with `L = l.map some` and `R = r.map some`.
  obtain ⟨w', hw', huw⟩ := mem_wordSubwords_iff.mp hu
  rw [Set.mem_singleton_iff.mp hw'] at huw
  obtain ⟨l, r, hlr⟩ := FreeSemigroup.isSubword_iff u w |>.mp huw
  let L : List (Option α) := l.map Option.some
  let R : List (Option α) := r.map Option.some
  have hwrap_u : FreeSemigroup.wrapList L (u.map Option.some) R = w.map Option.some := by
    apply FreeSemigroup.toList_injective
    rw [FreeSemigroup.toList_wrapList, toList_map_eq, toList_map_eq]
    dsimp only [L, R]
    rw [← List.map_append, ← List.map_append, hlr]
  let ψ := optionWordVal v
  let σ : Fin n → addIdempSemiring.Term (Option α) := fun i ↦ (ψ i).toTerm
  let P' := wrapTerm L (p.subst σ) R
  let Q' := wrapTerm L (q.subst σ) R
  -- Step 2: Flatness forces every monomial in `p.wordSupport` to evaluate to `word u hu`, so
  -- `P'.wordSupport = {w.map Option.some}` and hence `S ⊨ w.map some ≈ Q'`.
  have hP'_sup : P'.wordSupport = {w.map Option.some} := by
    refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨P'.wordSupport_nonempty, ?_⟩
    intro z hz
    dsimp only [P'] at hz
    rw [wordSupport_wrapTerm, wordSupport_subst_toTerm, Finset.mem_image] at hz
    obtain ⟨_, hz', rfl⟩ := hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz'
    have hm_val : FreeSemigroup.lift v m = FlatWordSemiring.word u hu := by
      have hle : natLE (FreeSemigroup.lift v m) (FlatWordSemiring.word u hu) := by
        rw [← hp, realize_eq_finsetSum_wordSupport]
        exact natLE_finsetSum p.wordSupport_nonempty (FreeSemigroup.lift v) hm
      rw [natLE_iff] at hle
      by_contra hne
      rw [FlatWordSemiring.add_eq_of_ne hne] at hle
      exact FlatWordSemiring.word_ne_zero u hu hle.symm
    rw [lift_optionWordVal_of_eq_word v m hm_val, hwrap_u]
  have hSat_w_P' : SatisfiesEquation S (w.map Option.some).toTerm P' := by
    rw [satisfiesEquation_iff]
    intro val
    refine realize_eq_of_wordSupport_eq ?_ val
    rw [Term.wordSupport_toTerm, hP'_sup]
  have hSat_w_Q' : SatisfiesEquation S (w.map Option.some).toTerm Q' :=
    hSat_w_P'.trans (satisfiesEquation_wrapTerm (hpq.subst σ) L R)
  -- Step 3: Since `w.map some` is an isoterm for `S`, `Q'.wordSupport = {w.map some}`, which
  -- cancels `L, R` and rules out `none`, forcing every monomial of `q` to evaluate to `word u hu`.
  have hQ'_sup : Q'.wordSupport = {w.map Option.some} :=
    (isMinimalWord_iff_isIsoterm.mp hw.map_option) Q' hSat_w_Q'
  have hq_all : ∀ m ∈ q.wordSupport, FreeSemigroup.lift v m = FlatWordSemiring.word u hu := by
    intro m hm
    have hmem : FreeSemigroup.wrapList L (FreeSemigroup.lift ψ m) R ∈ Q'.wordSupport := by
      dsimp only [Q']
      rw [wordSupport_wrapTerm, wordSupport_subst_toTerm]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hm)
    rw [hQ'_sup, Finset.mem_singleton, ← hwrap_u] at hmem
    have hlist := congrArg FreeSemigroup.toList hmem
    rw [FreeSemigroup.toList_wrapList, FreeSemigroup.toList_wrapList] at hlist
    have hψm : FreeSemigroup.lift ψ m = u.map Option.some :=
      FreeSemigroup.toList_injective (List.append_cancel_left (List.append_cancel_right hlist))
    have hnone : none ∉ (FreeSemigroup.lift ψ m).toList := by
      rw [hψm, toList_map_eq, List.mem_map]
      rintro ⟨_, _, h⟩
      cases h
    obtain ⟨s, hs_eq, hsv⟩ := exists_word_of_none_notMem_lift_optionWordVal v m hnone
    have hsu : s = u :=
      freeSemigroup_map_injective (Option.some_injective α) (hs_eq.symm.trans hψm)
    subst hsu
    exact hsv hu
  rw [realize_eq_finsetSum_wordSupport]
  refine natLE_antisymm ?_ ?_
  · rw [finsetSum_natLE_iff]
    intro m hm
    rw [hq_all m hm]
  · obtain ⟨m₀, hm₀⟩ := q.wordSupport_nonempty
    rw [← hq_all m₀ hm₀]
    exact natLE_finsetSum q.wordSupport_nonempty (FreeSemigroup.lift v) hm₀

private noncomputable def canonicalFlatVal {α : Type v} (W : Set (FreeSemigroup α)) (a : α) :
    FlatWordSemiring W :=
  @dite _ (FreeSemigroup.of a ∈ wordSubwords W) (Classical.propDecidable _)
    (fun h ↦ FlatWordSemiring.word (FreeSemigroup.of a) h) (fun _ ↦ 0)

private lemma lift_canonicalFlatVal {α : Type v} (W : Set (FreeSemigroup α))
    (x : FreeSemigroup α) :
    FreeSemigroup.lift (canonicalFlatVal W) x =
      @dite _ (x ∈ wordSubwords W) (Classical.propDecidable _)
        (fun hx ↦ FlatWordSemiring.word x hx) (fun _ ↦ 0) := by
  classical
  induction x using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 a x₂ ih₁ ih₂ =>
    rw [map_mul, ih₁, ih₂]
    by_cases hx : FreeSemigroup.of a * x₂ ∈ wordSubwords W
    · obtain ⟨w, hwW, hsub⟩ := mem_wordSubwords_iff.mp hx
      have hx₁ : FreeSemigroup.of a ∈ wordSubwords W :=
        mem_wordSubwords_iff.mpr
          ⟨w, hwW, (FreeSemigroup.IsSubword.left_of_mul (FreeSemigroup.of a) x₂).trans hsub⟩
      have hx₂ : x₂ ∈ wordSubwords W :=
        mem_wordSubwords_iff.mpr
          ⟨w, hwW, (FreeSemigroup.IsSubword.right_of_mul (FreeSemigroup.of a) x₂).trans hsub⟩
      simp only [hx, hx₁, hx₂, ↓reduceDIte]
      exact FlatWordSemiring.mul_word_word_of_mem hx₁ hx₂ hx
    · simp only [hx, ↓reduceDIte]
      split_ifs with hx₁ hx₂
      · exact FlatWordSemiring.mul_word_word_of_notMem hx₁ hx₂ hx
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _

/-- Universe-polymorphic equational form of Ren–Jackson–Zhao–Lei's characterization: `w` is minimal
for `S` if and only if `FlatWordSemiring {w}` satisfies every finitary equation satisfied by `S`. -/
theorem isMinimalWord_iff_forall_finEquation {S : Type u} [AddIdempSemiring S] {α : Type v}
    (w : FreeSemigroup α) :
    IsMinimalWord S w ↔
      ∀ e : addIdempSemiring.FinEquation,
        SatisfiesEquation S e.2.1 e.2.2 →
          SatisfiesEquation (FlatWordSemiring ({w} : Set (FreeSemigroup α))) e.2.1 e.2.2 := by
  constructor
  · intro hw ⟨n, p, q⟩ hpq
    rw [satisfiesEquation_iff]
    intro v
    cases hp : p.realize v with
    | word u hu => exact (realize_flatWordSemiring_eq_word_imp hw hpq v hp).symm
    | zero =>
      cases hq : q.realize v with
      | zero => rfl
      | word u hu =>
        have hp' := realize_flatWordSemiring_eq_word_imp hw hpq.symm v hq
        exact False.elim (FlatWordSemiring.word_ne_zero u hu (hp'.symm.trans hp))
  · intro hfin
    have hfin' : ∀ e ∈ finEquationalTheory ({bundled S} : Set _),
        SatisfiesEquation (FlatWordSemiring ({w} : Set (FreeSemigroup α))) e.2.1 e.2.2 := by
      intro e he
      exact hfin e (mem_finEquationalTheory_iff.mp he (bundled S) (Set.mem_singleton _))
    have hall := (forall_finEquationalTheory_iff_forall_equationalCongruence.{0, 0, u, v, v}
      ({bundled S} : Set _) (FlatWordSemiring ({w} : Set (FreeSemigroup α)))).mp hfin'
    rw [isMinimalWord_iff]
    intro u hu
    have hsat : SatisfiesEquation (FlatWordSemiring ({w} : Set (FreeSemigroup α)))
        w.toTerm (addTerm w.toTerm u.toTerm) := by
      refine hall α w.toTerm (addTerm w.toTerm u.toTerm) ?_
      rw [equationalCongruence_rel]
      intro A hA
      rw [Set.mem_singleton_iff.mp hA]
      exact hu
    have hev := satisfiesEquation_iff.mp hsat (canonicalFlatVal ({w} : Set (FreeSemigroup α)))
    rw [realize_addTerm, FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm,
      lift_canonicalFlatVal, lift_canonicalFlatVal] at hev
    have hw_mem : w ∈ wordSubwords ({w} : Set (FreeSemigroup α)) :=
      subset_wordSubwords _ (Set.mem_singleton w)
    simp only [hw_mem, ↓reduceDIte] at hev
    have heq_rhs : FlatWordSemiring.word w hw_mem =
        @dite _ (u ∈ wordSubwords ({w} : Set (FreeSemigroup α))) (Classical.propDecidable _)
          (fun hx ↦ FlatWordSemiring.word u hx) (fun _ ↦ 0) := by
      by_contra hne
      rw [FlatWordSemiring.add_eq_of_ne hne] at hev
      exact FlatWordSemiring.word_ne_zero w hw_mem hev
    by_cases hu_mem : u ∈ wordSubwords ({w} : Set (FreeSemigroup α))
    · simp only [hu_mem, ↓reduceDIte] at heq_rhs
      exact (FlatWordSemiring.word_inj.mp heq_rhs).symm
    · simp only [hu_mem, ↓reduceDIte] at heq_rhs
      exact False.elim (FlatWordSemiring.word_ne_zero w hw_mem heq_rhs)

/-- **Ren–Jackson–Zhao–Lei characterization**: for any additively idempotent semiring `S : Type u`
and word `w : FreeSemigroup α` (`α : Type u`), `w` is minimal for `S` if and only if the flat word
semiring `FlatWordSemiring {w}` belongs to `variety S`. -/
theorem isMinimalWord_iff_mem_variety {S : Type u} [AddIdempSemiring S] {α : Type u}
    (w : FreeSemigroup α) :
    IsMinimalWord S w ↔
      _root_.AddIdempSemiring.bundled (FlatWordSemiring ({w} : Set (FreeSemigroup α))) ∈
        _root_.AddIdempSemiring.variety S := by
  rw [isMinimalWord_iff_forall_finEquation, mem_variety_iff]
  rfl

/-- Universe-general form of the Ren–Jackson–Zhao–Lei characterization for `S : Type u` and
`w : FreeSemigroup α` (`α : Type v`): `w` is minimal for `S` iff `ULift.{u} (FlatWordSemiring {w})`
belongs to `variety (ULift.{v} S)`. -/
theorem isMinimalWord_iff_ulift_mem_variety {S : Type u} [AddIdempSemiring S] {α : Type v}
    (w : FreeSemigroup α) :
    IsMinimalWord S w ↔
      _root_.AddIdempSemiring.bundled
          (ULift.{u} (FlatWordSemiring ({w} : Set (FreeSemigroup α)))) ∈
        _root_.AddIdempSemiring.variety (ULift.{v} S) := by
  rw [isMinimalWord_iff_forall_finEquation, mem_variety_iff]
  refine forall_congr' fun eq ↦ imp_congr ?_ ?_
  · change SatisfiesEquation S eq.2.1 eq.2.2 ↔
      @SatisfiesEquation addIdempSemiring (ULift.{v} S) toStructure _ eq.2.1 eq.2.2
    rw [toStructure_ulift_eq_uliftStructure]
    exact (FirstOrder.Language.Equiv.ulift addIdempSemiring S).satisfiesEquation_iff.symm
  · change SatisfiesEquation (FlatWordSemiring ({w} : Set (FreeSemigroup α))) eq.2.1 eq.2.2 ↔
      @SatisfiesEquation addIdempSemiring
        (ULift.{u} (FlatWordSemiring ({w} : Set (FreeSemigroup α))))
        toStructure _ eq.2.1 eq.2.2
    rw [toStructure_ulift_eq_uliftStructure]
    exact (FirstOrder.Language.Equiv.ulift addIdempSemiring
      (FlatWordSemiring ({w} : Set (FreeSemigroup α)))).satisfiesEquation_iff.symm

end VarietyCharacterization

/-! ### Variable Containment and Witnesses -/

section VariableContainmentAndWitnesses

private lemma lift_eq_of_forall_mem_toList {S α : Type*} [Semigroup S] {o : S} (hoo : o * o = o)
    {w : FreeSemigroup α} {v : α → S} (hv : ∀ b ∈ w.toList, v b = o) :
    FreeSemigroup.lift v w = o := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 b =>
    rw [FreeSemigroup.lift_of]
    exact hv b (List.mem_singleton_self b)
  | ih2 x y ihx ihy =>
    rw [FreeSemigroup.toList_mul] at hv
    rw [map_mul, ihx (fun b hb ↦ hv b (List.mem_append_left _ hb)),
      ihy (fun b hb ↦ hv b (List.mem_append_right _ hb)), hoo]

private lemma lift_mem_pair_and_eq_z_of_exists {S α : Type*} [Semigroup S] {o z : S}
    (hoo : o * o = o) (hoz : o * z = z) (hzo : z * o = z) (hzz : z * z = z)
    {u : FreeSemigroup α} {v : α → S} (hv : ∀ b ∈ u.toList, v b = o ∨ v b = z) :
    (FreeSemigroup.lift v u = o ∨ FreeSemigroup.lift v u = z) ∧
      ((∃ b ∈ u.toList, v b = z) → FreeSemigroup.lift v u = z) := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 b =>
    rw [FreeSemigroup.lift_of, FreeSemigroup.toList_of]
    refine ⟨hv b (List.mem_singleton_self b), ?_⟩
    rintro ⟨b', hb', hzb'⟩
    rw [List.mem_singleton.mp hb'] at hzb'
    exact hzb'
  | ih2 x y ihx ihy =>
    have hv' : ∀ b ∈ (FreeSemigroup.of x).toList ++ y.toList, v b = o ∨ v b = z := by
      rwa [← FreeSemigroup.toList_mul]
    have hx := ihx (fun b hb ↦ hv' b (List.mem_append_left _ hb))
    have hy := ihy (fun b hb ↦ hv' b (List.mem_append_right _ hb))
    rw [map_mul]
    refine ⟨?_, ?_⟩
    · rcases hx.1 with hxo | hxz <;> rcases hy.1 with hyo | hyz
      · left; rw [hxo, hyo, hoo]
      · right; rw [hxo, hyz, hoz]
      · right; rw [hxz, hyo, hzo]
      · right; rw [hxz, hyz, hzz]
    · rintro ⟨b, hb, hzb⟩
      rw [FreeSemigroup.toList_mul, List.mem_append] at hb
      rcases hb with hbx | hby
      · rw [hx.2 ⟨b, hbx, hzb⟩]
        rcases hy.1 with hyo | hyz
        · rw [hyo, hzo]
        · rw [hyz, hzz]
      · rw [hy.2 ⟨b, hby, hzb⟩]
        rcases hx.1 with hxo | hxz
        · rw [hxo, hoz]
        · rw [hxz, hzz]

/-- If `o, z : S` satisfy `o * o = o`, `o * z = z`, `z * o = z`, `z * z = z`, and `¬ natLE z o`,
then every absorption identity `w ≈ w + u` holding in `S` forces `u.vars ⊆ w.vars`. -/
theorem vars_subset_of_absorb_of_id_non_le {S : Type*} [AddIdempSemiring S]
    {α : Type*} [DecidableEq α] {o z : S}
    (hoo : o * o = o) (hoz : o * z = z) (hzo : z * o = z) (hzz : z * z = z)
    (hnle : ¬ natLE z o) {u w : FreeSemigroup α}
    (habsorb : SatisfiesEquation S w.toTerm (addTerm w.toTerm u.toTerm)) :
    u.vars ⊆ w.vars := by
  intro a ha
  by_contra hnot
  rw [FreeSemigroup.mem_vars] at ha hnot
  let v : α → S := fun b ↦ if b = a then z else o
  have hw_val : FreeSemigroup.lift v w = o := by
    refine lift_eq_of_forall_mem_toList hoo fun b hb ↦ ?_
    have hba : b ≠ a := fun h ↦ hnot (h ▸ hb)
    dsimp only [v]
    simp only [hba, ↓reduceIte]
  have hu_val : FreeSemigroup.lift v u = z := by
    refine (lift_mem_pair_and_eq_z_of_exists hoo hoz hzo hzz ?_).2 ⟨a, ha, by simp [v]⟩
    intro b _
    dsimp only [v]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hev := satisfiesEquation_iff.mp habsorb v
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm, hw_val,
    hu_val] at hev
  apply hnle
  rw [natLE_iff, add_comm]
  exact hev.symm

/-- Existential form of variable containment: if `S` possesses elements `o, z : S` with `o * o = o`,
`o * z = z`, `z * o = z`, `z * z = z`, and `¬ natLE z o`, then `S ⊨ w ≈ w + u` implies
`u.vars ⊆ w.vars`. -/
theorem vars_subset_of_absorb_of_exists_id_non_le {S : Type*} [AddIdempSemiring S]
    {α : Type*} [DecidableEq α]
    (h : ∃ o z : S, o * o = o ∧ o * z = z ∧ z * o = z ∧ z * z = z ∧ ¬ natLE z o)
    {u w : FreeSemigroup α}
    (habsorb : SatisfiesEquation S w.toTerm (addTerm w.toTerm u.toTerm)) :
    u.vars ⊆ w.vars := by
  obtain ⟨o, z, hoo, hoz, hzo, hzz, hnle⟩ := h
  exact vars_subset_of_absorb_of_id_non_le hoo hoz hzo hzz hnle habsorb

/-- Every contiguous subword `u ∈ wordSubwords W` is minimal for `FlatWordSemiring W`. -/
theorem isMinimalWord_flatWordSemiring_of_mem_wordSubwords {α : Type u}
    {W : Set (FreeSemigroup α)} {u : FreeSemigroup α} (hu : u ∈ wordSubwords W) :
    IsMinimalWord (FlatWordSemiring W) u := by
  rw [isMinimalWord_iff_mem_variety]
  refine FlatWordSemiring.variety_singleton_subset_of_mem_wordSubwords hu ?_
  rw [variety_def (FlatWordSemiring ({u} : Set (FreeSemigroup α)))]
  exact subset_classHSP _ (Set.mem_singleton _)

/-- Every word `w : FreeSemigroup α` is minimal for its own singleton flat word semiring
`FlatWordSemiring {w}`. -/
theorem isMinimalWord_flatWordSemiring_self {α : Type u} (w : FreeSemigroup α) :
    IsMinimalWord (FlatWordSemiring ({w} : Set (FreeSemigroup α))) w :=
  isMinimalWord_flatWordSemiring_of_mem_wordSubwords (subset_wordSubwords _ (Set.mem_singleton w))

/-- Positive witness: `x₀ * x₁` is minimal for
`FlatWordSemiring {FreeSemigroup.of (0 : Fin 2) * FreeSemigroup.of 1}`. -/
theorem isMinimalWord_flatWordSemiring_mul_fin2 :
    IsMinimalWord
      (FlatWordSemiring
        ({FreeSemigroup.of (0 : Fin 2) * FreeSemigroup.of 1} : Set (FreeSemigroup (Fin 2))))
      (FreeSemigroup.of (0 : Fin 2) * FreeSemigroup.of 1) :=
  isMinimalWord_flatWordSemiring_self _

/-- For any letter `a : α`, the square word `a * a` is not minimal for `AddIdempSemiring.D2`
(since `D2` satisfies `x² ≈ x² + x` while `x ≠ x²`). -/
theorem not_isMinimalWord_D2_mul_self {α : Type*} (a : α) :
    ¬ IsMinimalWord D2 (FreeSemigroup.of a * FreeSemigroup.of a) := by
  rw [isMinimalWord_iff]
  intro h
  have hsat : SatisfiesEquation D2
      (FreeSemigroup.of a * FreeSemigroup.of a).toTerm
      (addTerm (FreeSemigroup.of a * FreeSemigroup.of a).toTerm (FreeSemigroup.of a).toTerm) := by
    rw [satisfiesEquation_iff]
    intro v
    rw [realize_addTerm, FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm, map_mul,
      FreeSemigroup.lift_of]
    cases v a <;> rfl
  have heq := congrArg FreeSemigroup.length (h (FreeSemigroup.of a) hsat)
  rw [FreeSemigroup.length_mul, FreeSemigroup.length_of] at heq
  omega

/-- Negative witness: `x₀ * x₀` over `Fin 2` is not minimal for `AddIdempSemiring.D2`. -/
theorem not_isMinimalWord_D2_sq :
    ¬ IsMinimalWord D2 (FreeSemigroup.of (0 : Fin 2) * FreeSemigroup.of 0) :=
  not_isMinimalWord_D2_mul_self 0

end VariableContainmentAndWitnesses

end PaperLib.AddIdempSemiring

end
