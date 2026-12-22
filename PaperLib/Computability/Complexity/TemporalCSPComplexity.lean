module

public import PaperLib.Computability.Complexity.RatOrderCSP
public import PaperLib.ModelTheory.Fraisse.GenericCombinationExistence
import PaperLib.Logic.Temporal.NormalForms
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# `NP` Membership for Temporal CSPs and Their Disjoint Combinations

This module proves unconditionally under standard Lean axioms (with no megatheorems) that for any
two finite-signature temporal structures `(L₁, ℚ)` and `(L₂, ℚ)`, the constraint satisfaction
problem of the disjoint union of their complete theories lies in `Computability.InNP`, witnessed
by a pair of total preorders on the instance variables with matching equivalence kernels. As a
corollary, every finite-signature temporal CSP lies in `Computability.InNP`.

## Main results

* `PaperLib.CSP.theoryCSP_union_temporal_mem_NP`: `TheoryCSP` of the disjoint union of two
  finite-signature temporal complete theories lies in `Computability.InNP`.
* `PaperLib.CSP.structureCSP_temporal_mem_NP`: every finite-signature temporal CSP lies in
  `Computability.InNP`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058).
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language _root_.Computability
open PaperLib.Computability PaperLib.Computability.PolyCombinators
open PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal

private theorem ptBitsEq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x => decide (f x = g x)) := by
  have hbit : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ => (f q.1).getD q.2 false == (g q.1).getD q.2 false) :=
    (pget_d (pfst.comp hf) psnd).beq_bool (pget_d (pfst.comp hg) psnd)
  exact ((peq (plen hf) (plen hg)).and ((plen hf).forall_lt hbit)).of_eq fun x => by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨hlen, hb⟩
      refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
      have h := hb i hi₁
      rwa [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at h
    · intro h; rw [h]; exact ⟨rfl, fun _ _ => rfl⟩

private theorem idxOf_le_of_getElem_eq (l : List ℕ) (v : ℕ) :
    ∀ j (hj : j < l.length), l[j] = v → l.idxOf v ≤ j := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a as ih =>
    intro j hj heq
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at heq
      subst heq; simp [List.idxOf_cons_self]
    | succ j =>
      simp only [List.getElem_cons_succ] at heq
      by_cases hav : a = v
      · subst hav; simp [List.idxOf_cons_self]
      · rw [List.idxOf_cons_ne _ hav]
        exact Nat.succ_le_succ (ih j (Nat.lt_of_succ_lt_succ hj) heq)

private theorem idxOf_eq_length_of_not_mem (l : List ℕ) (v : ℕ) (hv : v ∉ l) :
    l.idxOf v = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have hne : a ≠ v := fun h => hv (h ▸ List.mem_cons_self)
    have hmem : v ∉ as := fun h => hv (List.mem_cons_of_mem a h)
    rw [List.idxOf_cons_ne _ hne, List.length_cons, ih hmem]

private theorem idxOf_eq_count_range (l : List ℕ) (v : ℕ) :
    ((List.range l.length).filter fun i =>
      (List.range (i + 1)).all fun j => !decide (l.getD j 0 = v)).length = l.idxOf v := by
  by_cases hv : v ∈ l
  · have hk : l.idxOf v < l.length := List.idxOf_lt_length_iff.mpr hv
    have hfilt : (List.range l.length).filter
        (fun i => (List.range (i + 1)).all fun j => !decide (l.getD j 0 = v)) =
        (List.range l.length).filter (fun i => decide (i < l.idxOf v)) := by
      refine List.filter_congr fun i hi => ?_
      have hi_lt : i < l.length := List.mem_range.mp hi
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      constructor
      · intro hall
        by_contra hge
        have hle : l.idxOf v ≤ i := Nat.le_of_not_lt hge
        have hne := hall (l.idxOf v) (by omega)
        rw [List.getD_eq_getElem _ _ hk, List.getElem_idxOf hk] at hne
        exact hne rfl
      · intro hilt j hj
        have hj_lt : j < l.length := by omega
        rw [List.getD_eq_getElem _ _ hj_lt]
        intro heq
        have hle := idxOf_le_of_getElem_eq l v j hj_lt heq
        omega
    rw [hfilt, length_filter_range_lt l.length (l.idxOf v) (le_of_lt hk)]
  · have hfilt : (List.range l.length).filter
        (fun i => (List.range (i + 1)).all fun j => !decide (l.getD j 0 = v)) =
        List.range l.length := by
      refine List.filter_eq_self.mpr fun i hi => ?_
      have hi_lt : i < l.length := List.mem_range.mp hi
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
      intro j hj
      have hj_lt : j < l.length := by omega
      rw [List.getD_eq_getElem _ _ hj_lt]
      intro heq
      exact hv (heq ▸ List.getElem_mem hj_lt)
    rw [hfilt, List.length_range, idxOf_eq_length_of_not_mem l v hv]

private theorem computableInPolyTime_idxOf_binNatList :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNat) unaryUnit
      (fun p : List ℕ × ℕ => p.1.idxOf p.2) := by
  let encLV := encodeProdList encodeBinaryNatList encodeBinaryNat
  let encLVI := encodeProdList encLV unaryUnit
  have hLen : ComputableInPolyTime encLV unaryUnit (fun p : List ℕ × ℕ => p.1.length) :=
    pfst.comp computableInPolyTime_binaryNatList_length
  have hPred : ComputableInPolyTime encLVI encodeBool
      (fun q : (List ℕ × ℕ) × ℕ =>
        (List.range (q.2 + 1)).all fun j => !decide (q.1.1.getD j 0 = q.1.2)) := by
    have hBound : ComputableInPolyTime encLVI unaryUnit (fun q : (List ℕ × ℕ) × ℕ => q.2 + 1) :=
      psnd.comp computableInPolyTime_succ_unary
    have hBody : ComputableInPolyTime (encodeProdList encLVI unaryUnit) encodeBool
        (fun r : ((List ℕ × ℕ) × ℕ) × ℕ => !decide (r.1.1.1.getD r.2 0 = r.1.1.2)) :=
      ((((((pfst.comp pfst).comp pfst).prodMk psnd).comp
        computableInPolyTime_binaryNatList_getD).prodMk
        ((pfst.comp pfst).comp psnd)).comp computableInPolyTime_binaryNat_eq).not
    exact hBound.forall_lt hBody
  exact (hLen.count_lt hPred).of_eq fun ⟨l, v⟩ => idxOf_eq_count_range l v

private theorem computableInPolyTime_anyConst {γ αΓ : Type} [Finite αΓ] {ι : Type*}
    {ea : γ → List αΓ} (l : List ι) {f : γ → ι → Bool}
    (hf : ∀ i ∈ l, ComputableInPolyTime ea encodeBool (fun x => f x i)) :
    ComputableInPolyTime ea encodeBool (fun x => l.any (f x)) := by
  induction l with
  | nil => exact pconst false
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := ih fun i hi => hf i (List.mem_cons_of_mem a hi)
    exact (ha.or hl).of_eq fun _ => rfl

private theorem computableInPolyTime_mapConstBool {γ αΓ : Type} [Finite αΓ] {ι : Type*}
    {ea : γ → List αΓ} (l : List ι) {f : γ → ι → Bool}
    (hf : ∀ i ∈ l, ComputableInPolyTime ea encodeBool (fun x => f x i)) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x => l.map (f x)) := by
  induction l with
  | nil => exact pconst ([] : List Bool)
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := ih fun i hi => hf i (List.mem_cons_of_mem a hi)
    exact (polyTime_list_cons ha hl).of_eq fun _ => rfl

private theorem computableInPolyTime_flatMapConstBool {γ αΓ : Type} [Finite αΓ] {ι : Type*}
    {ea : γ → List αΓ} (l : List ι) {f : γ → ι → List Bool}
    (hf : ∀ i ∈ l, ComputableInPolyTime ea (id : List Bool → List Bool) (fun x => f x i)) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x => l.flatMap (f x)) := by
  induction l with
  | nil => exact pconst ([] : List Bool)
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := ih fun i hi => hf i (List.mem_cons_of_mem a hi)
    exact (papp ha hl).of_eq fun _ => rfl

private theorem computableInPolyTime_finiteCases {α β ι αΓ βΓ : Type} [Finite ι]
    [Finite αΓ] [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ} {eI : ι ↪ List Bool}
    {tag : α → ι} (htag : ComputableInPolyTime ea eI tag)
    (branch : ι → α → β) (dOut : β)
    (hbr : ∀ s : ι, ComputableInPolyTime ea eb (branch s)) :
    ComputableInPolyTime ea eb (fun x => branch (tag x) x) := by
  classical
  let _ := Fintype.ofFinite ι
  have htagRaw : ComputableInPolyTime ea (id : List Bool → List Bool) (fun x => eI (tag x)) :=
    computableInPolyTime_of_encode_eq htag fun _ => rfl
  have hAux : ∀ l : List ι, ∃ g : α → β, ComputableInPolyTime ea eb g ∧
      ∀ x, tag x ∈ l → g x = branch (tag x) x := fun l => by
    induction l with
    | nil => exact ⟨fun _ => dOut, pconst dOut, fun _ h => nomatch h⟩
    | cons s ss ih =>
      obtain ⟨g, hg, hspec⟩ := ih
      have hEq : ComputableInPolyTime ea encodeBool (fun x => decide (tag x = s)) :=
        (ptBitsEq htagRaw (pconst (eI s))).of_eq fun x => by simp [eI.injective.eq_iff]
      refine ⟨fun x => if decide (tag x = s) then branch s x else g x,
        ComputableInPolyTime.ite hEq (hbr s) hg, fun x hx => ?_⟩
      by_cases h : tag x = s
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hspec x ((List.mem_cons.mp hx).resolve_left h)
  obtain ⟨g, hg, hspec⟩ := hAux (Finset.univ : Finset ι).toList
  exact hg.of_eq fun x => hspec x (Finset.mem_toList.mpr (Finset.mem_univ _))

private def cspValidArity {Rel V : Type*} (arity : Rel → ℕ) (F : CSP Rel V) : Bool :=
  F.all fun c => decide (c.scope.length = arity c.rel)

private theorem cspValidArity_eq_true_iff {Rel V : Type*} (arity : Rel → ℕ) (F : CSP Rel V) :
    cspValidArity arity F = true ↔ F.WellFormed arity := by
  simp [cspValidArity, CSP.WellFormed]

private theorem temporal_relation_of_order_equiv {k : ℕ} {R : Set (Fin k → ℚ)}
    (hR : IsTemporalRelation R) {x y : Fin k → ℚ}
    (hord : ∀ a b : Fin k, x a ≤ x b ↔ y a ≤ y b) (hx : x ∈ R) : y ∈ R :=
  (isTemporalRelation_iff_orderInvariant R).mp hR hord hx

private theorem preorder_rank_le_iff {m : ℕ} (le : Fin m → Fin m → Bool)
    (htot : ∀ i j, le i j = true ∨ le j i = true)
    (htrans : ∀ i j k, le i j = true → le j k = true → le i k = true)
    (i j : Fin m) :
    ((Finset.univ.filter fun k : Fin m => le k i = true ∧ le i k = false).card : ℚ) ≤
      ((Finset.univ.filter fun k : Fin m => le k j = true ∧ le j k = false).card : ℚ) ↔
      le i j = true := by
  rw [Nat.cast_le]
  let S (a : Fin m) : Finset (Fin m) :=
    Finset.univ.filter fun k : Fin m => le k a = true ∧ le a k = false
  change (S i).card ≤ (S j).card ↔ le i j = true
  constructor
  · intro hcard
    by_contra hnot
    have hf : le i j = false := Bool.eq_false_iff.mpr hnot
    have hji : le j i = true := (htot i j).resolve_left hnot
    have hss : S j ⊂ S i := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k hk => ?_, fun heq => ?_⟩
      · obtain ⟨_, hkj, hjk⟩ := Finset.mem_filter.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, htrans k j i hkj hji, ?_⟩
        by_contra hik
        have hik_t : le i k = true := Bool.eq_true_of_not_eq_false hik
        exact Bool.false_ne_true (hjk.symm.trans (htrans j i k hji hik_t))
      · have hj_in : j ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hf⟩
        rw [← heq] at hj_in
        have hj_in_j := Finset.mem_filter.mp hj_in
        exact Bool.false_ne_true (hj_in_j.2.2.symm.trans ((htot j j).elim id id))
    exact not_lt_of_ge hcard (Finset.card_lt_card hss)
  · intro hij
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨_, hki, hik⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, htrans k i j hki hij, ?_⟩
    by_contra hjk
    have hjk_t : le j k = true := Bool.eq_true_of_not_eq_false hjk
    exact Bool.false_ne_true (hik.symm.trans (htrans i j k hij hjk_t))

@[instance_reducible]
private def permTransportStructure (L : Language.{0, 0}) {M : Type} [L.Structure M]
    (π : Equiv.Perm M) : L.Structure M where
  funMap fn xs := π.symm (Structure.funMap fn (π ∘ xs))
  RelMap r xs := Structure.RelMap r (π ∘ xs)

private def permTransportEquiv (L : Language.{0, 0}) {M : Type} [st : L.Structure M]
    (π : Equiv.Perm M) : @FirstOrder.Language.Equiv L M M (permTransportStructure L π) st :=
  @FirstOrder.Language.Equiv.mk L M M (permTransportStructure L π) st π
    (fun fn xs => by change π (π.symm (Structure.funMap fn (π ∘ xs))) = _; simp)
    (fun _ _ => Iff.rfl)

private theorem model_completeTheory_of_equiv {L : Language.{0, 0}} {M : Type}
    (stA stB : L.Structure M) (e : @FirstOrder.Language.Equiv L M M stA stB) :
    @Theory.Model L M stA (@Language.completeTheory L M stB) := by
  refine (@Theory.model_iff L M stA _).mpr fun φ hφ => ?_
  have heq := @FirstOrder.Language.ElementaryEmbedding.elementarilyEquivalent L M M stA stB
    (@FirstOrder.Language.Equiv.toElementaryEmbedding L M M stA stB e)
  exact (@FirstOrder.Language.ElementarilyEquivalent.realize_sentence L M M stA stB heq φ).mpr hφ

private theorem model_union_permTransport {L₁ L₂ : Language.{0, 0}} {M : Type}
    [st₁ : Language.Structure L₁ M] [st₂ : Language.Structure L₂ M] (π : Equiv.Perm M) :
    @Theory.Model (L₁.sum L₂) M
      (@PaperLib.ModelTheory.sumStructure L₁ L₂ M st₁ (permTransportStructure L₂ π))
      (unionOfTheories (@Language.completeTheory L₁ M st₁)
        (@Language.completeTheory L₂ M st₂)) := by
  let stSum : (L₁.sum L₂).Structure M :=
    @PaperLib.ModelTheory.sumStructure L₁ L₂ M st₁ (permTransportStructure L₂ π)
  have hM1 : @Theory.Model (L₁.sum L₂) M stSum
      ((LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onTheory (@Language.completeTheory L₁ M st₁)) := by
    have hExp : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M st₁ stSum :=
      @LHom.IsExpansionOn.mk L₁ (L₁.sum L₂) LHom.sumInl M st₁ stSum
        (fun _ _ => rfl) (fun _ _ => rfl)
    have hMod1 : @Theory.Model L₁ M st₁ (@Language.completeTheory L₁ M st₁) :=
      @Theory.model_iff L₁ M st₁ _ |>.mpr fun _ h => h
    exact (@LHom.onTheory_model L₁ (L₁.sum L₂) M st₁ stSum LHom.sumInl hExp _).mpr hMod1
  have hM2 : @Theory.Model (L₁.sum L₂) M stSum
      ((LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onTheory (@Language.completeTheory L₂ M st₂)) := by
    have hExp : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M
        (permTransportStructure L₂ π) stSum :=
      @LHom.IsExpansionOn.mk L₂ (L₁.sum L₂) LHom.sumInr M (permTransportStructure L₂ π) stSum
        (fun _ _ => rfl) (fun _ _ => rfl)
    have hMod2 := model_completeTheory_of_equiv (permTransportStructure L₂ π) st₂
      (permTransportEquiv L₂ π)
    exact (@LHom.onTheory_model L₂ (L₁.sum L₂) M (permTransportStructure L₂ π) stSum
      LHom.sumInr hExp _).mpr hMod2
  exact model_unionOfTheories_iff.mpr ⟨hM1, hM2⟩

/-- **Unconditional `NP` membership for disjoint combinations of temporal CSPs.** If `(L₁, ℚ)`
and `(L₂, ℚ)` are finite-signature temporal structures, then the CSP of their disjoint union theory
lies in `Computability.InNP`, proved on standard Lean axioms. -/
theorem theoryCSP_union_temporal_mem_NP (L₁ L₂ : Language.{0, 0})
    [L₁.IsRelational] [L₂.IsRelational]
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [htemp₁ : IsTemporalStructure L₁] [htemp₂ : IsTemporalStructure L₂]
    (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool) :
    InNP (encCSP enc₁₂ encNat)
      (TheoryCSP (L₁.sum L₂)
        (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))) := by
  classical
  let _ : Finite (AtomSym (L₁.sum L₂)) := by
    let f : AtomSym (L₁.sum L₂) → AtomSym L₁ ⊕ AtomSym L₂ := fun s =>
      match s with
      | .falsum => Sum.inl .falsum
      | .eq => Sum.inl .eq
      | .rel k (Sum.inl r) => Sum.inl (.rel k r)
      | .rel k (Sum.inr r) => Sum.inr (.rel k r)
    refine Finite.of_injective f fun a b hab => ?_
    cases a with
    | falsum =>
      cases b with
      | falsum => rfl | eq => simp [f] at hab
      | rel _ r => rcases r with r | r <;> simp [f] at hab
    | eq =>
      cases b with
      | falsum => simp [f] at hab | eq => rfl
      | rel _ r => rcases r with r | r <;> simp [f] at hab
    | rel _ r1 =>
      cases r1 with
      | inl r1 =>
        cases b with
        | falsum => simp [f] at hab | eq => simp [f] at hab
        | rel _ r2 =>
          cases r2 with
          | inl r2 =>
            simp only [f, Sum.inl.injEq, AtomSym.rel.injEq] at hab
            rcases hab with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
          | inr _ => simp [f] at hab
      | inr r1 =>
        cases b with
        | falsum => simp [f] at hab | eq => simp [f] at hab
        | rel _ r2 =>
          cases r2 with
          | inl _ => simp [f] at hab
          | inr r2 =>
            simp only [f, Sum.inr.injEq, AtomSym.rel.injEq] at hab
            rcases hab with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
  let _ : Countable (Σ l, L₁.Relations l) := by
    have : Finite (Σ l, L₁.Relations l) :=
      Finite.of_injective (fun p : Σ l, L₁.Relations l => AtomSym.rel p.1 p.2) fun a b h => by
        cases a; cases b; simp only [AtomSym.rel.injEq] at h
        rcases h with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
    infer_instance
  let _ : Countable (Σ l, L₂.Relations l) := by
    have : Finite (Σ l, L₂.Relations l) :=
      Finite.of_injective (fun p : Σ l, L₂.Relations l => AtomSym.rel p.1 p.2) fun a b h => by
        cases a; cases b; simp only [AtomSym.rel.injEq] at h
        rcases h with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
    infer_instance
  let matToBits {k : ℕ} (mat : Fin k → Fin k → Bool) : List Bool :=
    (List.finRange k).flatMap fun a => (List.finRange k).map fun b => mat a b
  let validMats₁ (k : ℕ) (r : L₁.Relations k) : List (List Bool) :=
    ((Finset.univ : Finset (Fin k → Fin k → Bool)).filter fun mat =>
      ∃ x : Fin k → ℚ, Structure.RelMap r x ∧
        ∀ a b : Fin k, decide (x a ≤ x b) = mat a b).val.toList.map matToBits
  let validMats₂ (k : ℕ) (r : L₂.Relations k) : List (List Bool) :=
    ((Finset.univ : Finset (Fin k → Fin k → Bool)).filter fun mat =>
      ∃ x : Fin k → ℚ, Structure.RelMap r x ∧
        ∀ a b : Fin k, decide (x a ≤ x b) = mat a b).val.toList.map matToBits
  let le1 (m : ℕ) (w : List Bool) (i j : ℕ) : Bool := w.getD (i * m + j) false
  let le2 (m : ℕ) (w : List Bool) (i j : ℕ) : Bool := w.getD (m * m + i * m + j) false
  let checkOrder (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (w : List Bool) : Bool :=
    let vs := F.vars
    let m := vs.length
    let is := List.range m
    (is.all fun i => is.all fun j =>
      (le1 m w i j || le1 m w j i) &&
      (le2 m w i j || le2 m w j i) &&
      ((le1 m w i j && le1 m w j i) == (le2 m w i j && le2 m w j i))) &&
    (is.all fun i => is.all fun j => is.all fun k =>
      (!(le1 m w i j && le1 m w j k) || le1 m w i k) &&
      (!(le2 m w i j && le2 m w j k) || le2 m w i k)) &&
    (is.all fun i => is.all fun j =>
      !(vs.getD i 0 == vs.getD j 0) || (le1 m w i j && le1 m w j i))
  let checkConstraint (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (w : List Bool)
      (c : Constraint (AtomSym (L₁.sum L₂)) ℕ) : Bool :=
    let vs := F.vars
    let m := vs.length
    match c.rel with
    | .falsum => false
    | .eq =>
      let i := vs.idxOf (c.scope.getD 0 0)
      let j := vs.idxOf (c.scope.getD 1 0)
      le1 m w i j && le1 m w j i
    | .rel k (Sum.inl r) =>
      let bits := (List.finRange k).flatMap fun a => (List.finRange k).map fun b =>
        le1 m w (vs.idxOf (c.scope.getD a.val 0)) (vs.idxOf (c.scope.getD b.val 0))
      (validMats₁ k r).any fun target => bits == target
    | .rel k (Sum.inr r) =>
      let bits := (List.finRange k).flatMap fun a => (List.finRange k).map fun b =>
        le2 m w (vs.idxOf (c.scope.getD a.val 0)) (vs.idxOf (c.scope.getD b.val 0))
      (validMats₂ k r).any fun target => bits == target
  let V (pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) : Bool :=
    cspValidArity atomArity pw.1 && checkOrder pw.1 pw.2 &&
      pw.1.all (checkConstraint pw.1 pw.2)
  let p : Polynomial ℕ := Polynomial.C 2 * Polynomial.X ^ 2
  have hV_poly : ComputableInPolyTime (encodeProdList (encCSP enc₁₂ encNat) id) encodeBool V := by
    let encF := encCSP enc₁₂ encNat
    let encC := encConstraint enc₁₂ encNat
    let encIn := encodeProdList encF (id : List Bool → List Bool)
    let c₀ : Constraint (AtomSym (L₁.sum L₂)) ℕ := ⟨.falsum, []⟩
    have hbrNatList : HasCslibEncoding encodeBinaryNatList (encList encNat) :=
      HasCslibEncoding.of_framedList fun xs => by
        simpa only [encNat_apply] using encodeBinaryNatList_def xs
    have hbrC : HasCslibEncoding (fun xs : CSP (AtomSym (L₁.sum L₂)) ℕ =>
        encodeFramedBoolLists (xs.map encC)) encF :=
      HasCslibEncoding.of_framedList fun xs => by
        rw [encodeFramedBoolLists_def, List.flatMap_map]
    have hF_framed : ComputableInPolyTime encF encodeFramedBoolLists
        (fun F : CSP (AtomSym (L₁.sum L₂)) ℕ => F.map encC) :=
      computableInPolyTime_of_encode_eq hbrC.of_cslib fun _ => rfl
    have hF_len : ComputableInPolyTime encF unaryUnit
        (List.length : CSP (AtomSym (L₁.sum L₂)) ℕ → ℕ) :=
      (hF_framed.comp computableInPolyTime_framedBoolLists_length).of_eq fun F => by simp
    have hF_getD : ComputableInPolyTime (encodeProdList encF unaryUnit) encC
        (fun q : CSP (AtomSym (L₁.sum L₂)) ℕ × ℕ => q.1.getD q.2 c₀) :=
      computableInPolyTime_of_encode_eq
        (ComputableInPolyTime.ite (plt psnd (pfst.comp hF_len))
          (((pfst.comp hF_framed).prodMk psnd).comp computableInPolyTime_framedBoolLists_getD)
          (pconst (encC c₀))) fun ⟨F, i⟩ => by
        dsimp only [Function.comp_apply, id_eq]
        by_cases h : i < F.length <;> simp [h, List.getD_eq_getElem?_getD]
    have hC_rel : ComputableInPolyTime encC enc₁₂
        (fun c : Constraint (AtomSym (L₁.sum L₂)) ℕ => c.rel) :=
      computableInPolyTime_reencode_along
        ((instHasCslibEncodingProd (ea := fun a => enc₁₂ a)
          (eb := fun b => encList encNat b)).of_cslib.comp pfst)
        (fun c : Constraint (AtomSym (L₁.sum L₂)) ℕ => (c.rel, c.scope))
        (fun c => encConstraint_apply enc₁₂ encNat c) (fun _ => rfl)
    have hC_scope : ComputableInPolyTime encC encodeBinaryNatList
        (fun c : Constraint (AtomSym (L₁.sum L₂)) ℕ => c.scope) :=
      (computableInPolyTime_reencode_along
        ((instHasCslibEncodingProd (ea := fun a => enc₁₂ a)
          (eb := fun b => encList encNat b)).of_cslib.comp psnd)
        (fun c : Constraint (AtomSym (L₁.sum L₂)) ℕ => (c.rel, c.scope))
        (fun c => encConstraint_apply enc₁₂ encNat c)
        (fun _ => rfl)).comp hbrNatList.of_cslib
    have hF_all : ∀ {γ αΓ : Type} [Finite αΓ] {ea : γ → List αΓ}
        {f : γ → CSP (AtomSym (L₁.sum L₂)) ℕ}
        {q : γ × Constraint (AtomSym (L₁.sum L₂)) ℕ → Bool},
        ComputableInPolyTime ea encF f →
        ComputableInPolyTime (encodeProdList ea encC) encodeBool q →
        ComputableInPolyTime ea encodeBool (fun x => (f x).all fun c => q (x, c)) := by
      intro γ αΓ _ ea f q hf hq
      have hBody : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
          (fun r : γ × ℕ => q (r.1, (f r.1).getD r.2 c₀)) :=
        (pfst.prodMk (((pfst.comp hf).prodMk psnd).comp hF_getD)).comp hq
      exact ((hf.comp hF_len).forall_lt hBody).of_eq fun x => by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_range]
        constructor
        · intro h c hc
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          have hi' := h i hi; rwa [List.getD_eq_getElem _ _ hi] at hi'
        · intro h i hi; rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
    have hF_in : ComputableInPolyTime encIn encF Prod.fst := pfst
    have hw_in : ComputableInPolyTime encIn (id : List Bool → List Bool) Prod.snd := psnd
    have hvars : ComputableInPolyTime encF encodeBinaryNatList
        (CSP.vars : CSP (AtomSym (L₁.sum L₂)) ℕ → List ℕ) :=
      (computableInPolyTime_cspVars enc₁₂).comp hbrNatList.of_cslib
    have hvs_in : ComputableInPolyTime encIn encodeBinaryNatList
        (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool => pw.1.vars) := hF_in.comp hvars
    have hm_in : ComputableInPolyTime encIn unaryUnit
        (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool => pw.1.vars.length) :=
      hvs_in.comp computableInPolyTime_binaryNatList_length
    have hle1_gen : ∀ {γ αΓ : Type} {ea : γ → List αΓ}
        {m : γ → ℕ} {w : γ → List Bool} {i j : γ → ℕ},
        ComputableInPolyTime ea unaryUnit m → ComputableInPolyTime ea id w →
        ComputableInPolyTime ea unaryUnit i → ComputableInPolyTime ea unaryUnit j →
        ComputableInPolyTime ea encodeBool (fun x => le1 (m x) (w x) (i x) (j x)) :=
      fun hm hw hi hj => pget_d hw (padd (pmul hi hm) hj)
    have hle2_gen : ∀ {γ αΓ : Type} {ea : γ → List αΓ}
        {m : γ → ℕ} {w : γ → List Bool} {i j : γ → ℕ},
        ComputableInPolyTime ea unaryUnit m → ComputableInPolyTime ea id w →
        ComputableInPolyTime ea unaryUnit i → ComputableInPolyTime ea unaryUnit j →
        ComputableInPolyTime ea encodeBool (fun x => le2 (m x) (w x) (i x) (j x)) :=
      fun hm hw hi hj => pget_d hw (padd (padd (pmul hm hm) (pmul hi hm)) hj)
    have hord1 : ComputableInPolyTime encIn encodeBool
        (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool =>
          (List.range pw.1.vars.length).all fun i =>
            (List.range pw.1.vars.length).all fun j =>
              (le1 pw.1.vars.length pw.2 i j || le1 pw.1.vars.length pw.2 j i) &&
              (le2 pw.1.vars.length pw.2 i j || le2 pw.1.vars.length pw.2 j i) &&
              ((le1 pw.1.vars.length pw.2 i j && le1 pw.1.vars.length pw.2 j i) ==
                (le2 pw.1.vars.length pw.2 i j && le2 pw.1.vars.length pw.2 j i))) := by
      let enc1 := encodeProdList encIn unaryUnit
      let enc2 := encodeProdList enc1 unaryUnit
      have hm1 : ComputableInPolyTime enc1 unaryUnit (fun q => q.1.1.vars.length) :=
        pfst.comp hm_in
      have hbase : ComputableInPolyTime enc2 encIn (fun r => r.1.1) := pfst.comp pfst
      have hm : ComputableInPolyTime enc2 unaryUnit (fun r => r.1.1.1.vars.length) :=
        hbase.comp hm_in
      have hw : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun r => r.1.1.2) :=
        hbase.comp hw_in
      have hi : ComputableInPolyTime enc2 unaryUnit (fun r => r.1.2) := pfst.comp psnd
      have hj : ComputableInPolyTime enc2 unaryUnit (fun r => r.2) := psnd
      have h1ij := hle1_gen hm hw hi hj
      have h1ji := hle1_gen hm hw hj hi
      have h2ij := hle2_gen hm hw hi hj
      have h2ji := hle2_gen hm hw hj hi
      have hbody := ((h1ij.or h1ji).and (h2ij.or h2ji)).and
        ((h1ij.and h1ji).beq_bool (h2ij.and h2ji))
      exact (hm_in.forall_lt (hm1.forall_lt hbody)).of_eq fun _ => rfl
    have hord2 : ComputableInPolyTime encIn encodeBool
        (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool =>
          (List.range pw.1.vars.length).all fun i =>
            (List.range pw.1.vars.length).all fun j =>
              (List.range pw.1.vars.length).all fun k =>
                (!(le1 pw.1.vars.length pw.2 i j && le1 pw.1.vars.length pw.2 j k) ||
                  le1 pw.1.vars.length pw.2 i k) &&
                (!(le2 pw.1.vars.length pw.2 i j && le2 pw.1.vars.length pw.2 j k) ||
                  le2 pw.1.vars.length pw.2 i k)) := by
      let enc1 := encodeProdList encIn unaryUnit
      let enc2 := encodeProdList enc1 unaryUnit
      let enc3 := encodeProdList enc2 unaryUnit
      have hm1 : ComputableInPolyTime enc1 unaryUnit (fun q => q.1.1.vars.length) :=
        pfst.comp hm_in
      have hm2 : ComputableInPolyTime enc2 unaryUnit (fun q => q.1.1.1.vars.length) :=
        pfst.comp hm1
      have hbase : ComputableInPolyTime enc3 encIn (fun r => r.1.1.1) :=
        (pfst.comp pfst).comp pfst
      have hm : ComputableInPolyTime enc3 unaryUnit (fun r => r.1.1.1.1.vars.length) :=
        hbase.comp hm_in
      have hw : ComputableInPolyTime enc3 (id : List Bool → List Bool) (fun r => r.1.1.1.2) :=
        hbase.comp hw_in
      have hi : ComputableInPolyTime enc3 unaryUnit (fun r => r.1.1.2) :=
        (pfst.comp pfst).comp psnd
      have hj : ComputableInPolyTime enc3 unaryUnit (fun r => r.1.2) := pfst.comp psnd
      have hk : ComputableInPolyTime enc3 unaryUnit (fun r => r.2) := psnd
      have hbody := (((hle1_gen hm hw hi hj).and (hle1_gen hm hw hj hk)).not.or
        (hle1_gen hm hw hi hk)).and
        (((hle2_gen hm hw hi hj).and (hle2_gen hm hw hj hk)).not.or (hle2_gen hm hw hi hk))
      exact (hm_in.forall_lt (hm1.forall_lt (hm2.forall_lt hbody))).of_eq fun _ => rfl
    have hord3 : ComputableInPolyTime encIn encodeBool
        (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool =>
          (List.range pw.1.vars.length).all fun i =>
            (List.range pw.1.vars.length).all fun j =>
              !(pw.1.vars.getD i 0 == pw.1.vars.getD j 0) ||
                (le1 pw.1.vars.length pw.2 i j && le1 pw.1.vars.length pw.2 j i)) := by
      let enc1 := encodeProdList encIn unaryUnit
      let enc2 := encodeProdList enc1 unaryUnit
      have hm1 : ComputableInPolyTime enc1 unaryUnit (fun q => q.1.1.vars.length) :=
        pfst.comp hm_in
      have hbase : ComputableInPolyTime enc2 encIn (fun r => r.1.1) := pfst.comp pfst
      have hvs : ComputableInPolyTime enc2 encodeBinaryNatList (fun r => r.1.1.1.vars) :=
        hbase.comp hvs_in
      have hm : ComputableInPolyTime enc2 unaryUnit (fun r => r.1.1.1.vars.length) :=
        hbase.comp hm_in
      have hw : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun r => r.1.1.2) :=
        hbase.comp hw_in
      have hi : ComputableInPolyTime enc2 unaryUnit (fun r => r.1.2) := pfst.comp psnd
      have hj : ComputableInPolyTime enc2 unaryUnit (fun r => r.2) := psnd
      have hvi := (hvs.prodMk hi).comp computableInPolyTime_binaryNatList_getD
      have hvj := (hvs.prodMk hj).comp computableInPolyTime_binaryNatList_getD
      have heq : ComputableInPolyTime enc2 encodeBool
          (fun r => r.1.1.1.vars.getD r.1.2 0 == r.1.1.1.vars.getD r.2 0) :=
        ((hvi.prodMk hvj).comp computableInPolyTime_binaryNat_eq).of_eq fun _ => by
          apply Bool.eq_iff_iff.mpr; simp
      have hbody := heq.not.or ((hle1_gen hm hw hi hj).and (hle1_gen hm hw hj hi))
      exact (hm_in.forall_lt (hm1.forall_lt hbody)).of_eq fun _ => rfl
    have hvalid : ComputableInPolyTime encIn encodeBool
        (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool => cspValidArity atomArity pw.1) := by
      have hp : ComputableInPolyTime (encodeProdList encIn encC) encodeBool
          (fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
              Constraint (AtomSym (L₁.sum L₂)) ℕ =>
            decide (q.2.scope.length = atomArity q.2.rel)) := by
        have hscLen : ComputableInPolyTime (encodeProdList encIn encC) unaryUnit
            (fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
                Constraint (AtomSym (L₁.sum L₂)) ℕ => q.2.scope.length) :=
          (psnd.comp hC_scope).comp computableInPolyTime_binaryNatList_length
        have harity : ComputableInPolyTime (encodeProdList encIn encC) unaryUnit
            (fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
                Constraint (AtomSym (L₁.sum L₂)) ℕ => atomArity q.2.rel) :=
          computableInPolyTime_finiteCases (psnd (ea := encIn).comp hC_rel)
            (fun (s : AtomSym (L₁.sum L₂)) _ => atomArity s) 0 fun s => pconst (atomArity s)
        exact peq hscLen harity
      exact (hF_all hF_in hp).of_eq fun _ => rfl
    have hcheckAll : ComputableInPolyTime encIn encodeBool
        (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool =>
          pw.1.all (checkConstraint pw.1 pw.2)) := by
      refine hF_all hF_in (q := fun q => checkConstraint q.1.1 q.1.2 q.2) ?_
      let encP := encodeProdList encIn encC
      have hbase_p : ComputableInPolyTime encP encIn Prod.fst := pfst
      have hc_p : ComputableInPolyTime encP encC Prod.snd := psnd
      have htag : ComputableInPolyTime encP enc₁₂ (fun q => q.2.rel) := hc_p.comp hC_rel
      have hsc : ComputableInPolyTime encP encodeBinaryNatList (fun q => q.2.scope) :=
        hc_p.comp hC_scope
      have hvs_p : ComputableInPolyTime encP encodeBinaryNatList (fun q => q.1.1.vars) :=
        hbase_p.comp hvs_in
      have hm_p : ComputableInPolyTime encP unaryUnit (fun q => q.1.1.vars.length) :=
        hbase_p.comp hm_in
      have hw_p : ComputableInPolyTime encP (id : List Bool → List Bool) (fun q => q.1.2) :=
        hbase_p.comp hw_in
      have hidxAt : ∀ idx : ℕ, ComputableInPolyTime encP unaryUnit
          (fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
              Constraint (AtomSym (L₁.sum L₂)) ℕ =>
            q.1.1.vars.idxOf (q.2.scope.getD idx 0)) := fun idx =>
        (hvs_p.prodMk ((hsc.prodMk (pconst idx)).comp
          computableInPolyTime_binaryNatList_getD)).comp computableInPolyTime_idxOf_binNatList
      have hfin := computableInPolyTime_finiteCases (eb := encodeBool) htag
        (fun (s : AtomSym (L₁.sum L₂))
          (q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
            Constraint (AtomSym (L₁.sum L₂)) ℕ) =>
          match s with
          | .falsum => false
          | .eq =>
            let i := q.1.1.vars.idxOf (q.2.scope.getD 0 0)
            let j := q.1.1.vars.idxOf (q.2.scope.getD 1 0)
            le1 q.1.1.vars.length q.1.2 i j && le1 q.1.1.vars.length q.1.2 j i
          | .rel k (Sum.inl r) =>
            let bits := (List.finRange k).flatMap fun a => (List.finRange k).map fun b =>
              le1 q.1.1.vars.length q.1.2 (q.1.1.vars.idxOf (q.2.scope.getD a.val 0))
                (q.1.1.vars.idxOf (q.2.scope.getD b.val 0))
            (validMats₁ k r).any fun target => bits == target
          | .rel k (Sum.inr r) =>
            let bits := (List.finRange k).flatMap fun a => (List.finRange k).map fun b =>
              le2 q.1.1.vars.length q.1.2 (q.1.1.vars.idxOf (q.2.scope.getD a.val 0))
                (q.1.1.vars.idxOf (q.2.scope.getD b.val 0))
            (validMats₂ k r).any fun target => bits == target) false
        (fun s => by
          cases s with
          | falsum => exact pconst false
          | eq =>
            exact (hle1_gen hm_p hw_p (hidxAt 0) (hidxAt 1)).and
              (hle1_gen hm_p hw_p (hidxAt 1) (hidxAt 0))
          | rel k r =>
            rcases r with r | r
            · have hbits : ComputableInPolyTime encP (id : List Bool → List Bool)
                  (fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
                      Constraint (AtomSym (L₁.sum L₂)) ℕ =>
                    (List.finRange k).flatMap fun a => (List.finRange k).map fun b =>
                      le1 q.1.1.vars.length q.1.2 (q.1.1.vars.idxOf (q.2.scope.getD a.val 0))
                        (q.1.1.vars.idxOf (q.2.scope.getD b.val 0))) :=
                computableInPolyTime_flatMapConstBool (List.finRange k) fun a _ =>
                  computableInPolyTime_mapConstBool (List.finRange k) fun b _ =>
                    hle1_gen hm_p hw_p (hidxAt a.val) (hidxAt b.val)
              exact computableInPolyTime_anyConst (validMats₁ k r) fun target _ =>
                (ptBitsEq hbits (pconst target)).of_eq fun _ => by
                  apply Bool.eq_iff_iff.mpr; simp
            · have hbits : ComputableInPolyTime encP (id : List Bool → List Bool)
                  (fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
                      Constraint (AtomSym (L₁.sum L₂)) ℕ =>
                    (List.finRange k).flatMap fun a => (List.finRange k).map fun b =>
                      le2 q.1.1.vars.length q.1.2 (q.1.1.vars.idxOf (q.2.scope.getD a.val 0))
                        (q.1.1.vars.idxOf (q.2.scope.getD b.val 0))) :=
                computableInPolyTime_flatMapConstBool (List.finRange k) fun a _ =>
                  computableInPolyTime_mapConstBool (List.finRange k) fun b _ =>
                    hle2_gen hm_p hw_p (hidxAt a.val) (hidxAt b.val)
              exact computableInPolyTime_anyConst (validMats₂ k r) fun target _ =>
                (ptBitsEq hbits (pconst target)).of_eq fun _ => by
                  apply Bool.eq_iff_iff.mpr; simp)
      exact hfin.of_eq fun _ => rfl
    exact (hvalid.and ((hord1.and hord2).and hord3)).and hcheckAll
  refine inNP_iff.mpr ⟨p, V, hV_poly, fun F => ⟨?_, ?_⟩⟩
  swap
  · rintro ⟨w, _, hV⟩
    simp only [V, Bool.and_eq_true, cspValidArity_eq_true_iff, List.all_eq_true] at hV
    obtain ⟨⟨hWF, hord⟩, hck⟩ := hV
    simp only [checkOrder, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq] at hord
    obtain ⟨⟨hord1, hord2⟩, _⟩ := hord
    let vs := F.vars
    let m := vs.length
    have hmem_is : ∀ i : Fin m, i.val ∈ List.range m := fun i => List.mem_range.mpr i.isLt
    let f1 (i j : Fin m) : Bool := le1 m w i.val j.val
    let f2 (i j : Fin m) : Bool := le2 m w i.val j.val
    have htot1 : ∀ i j : Fin m, f1 i j = true ∨ f1 j i = true := fun i j =>
      (hord1 i.val (hmem_is i) j.val (hmem_is j)).1.1
    have htot2 : ∀ i j : Fin m, f2 i j = true ∨ f2 j i = true := fun i j =>
      (hord1 i.val (hmem_is i) j.val (hmem_is j)).1.2
    have hker12 : ∀ i j : Fin m, (f1 i j && f1 j i) = (f2 i j && f2 j i) := fun i j =>
      (hord1 i.val (hmem_is i) j.val (hmem_is j)).2
    have htrans1 : ∀ i j k : Fin m, f1 i j = true → f1 j k = true → f1 i k = true := by
      intro i j k hij hjk
      have h := (hord2 i.val (hmem_is i) j.val (hmem_is j) k.val (hmem_is k)).1
      dsimp only [f1] at hij hjk ⊢
      rcases h with hno | hyes
      · rw [hij, hjk] at hno; cases hno
      · exact hyes
    have htrans2 : ∀ i j k : Fin m, f2 i j = true → f2 j k = true → f2 i k = true := by
      intro i j k hij hjk
      have h := (hord2 i.val (hmem_is i) j.val (hmem_is j) k.val (hmem_is k)).2
      dsimp only [f2] at hij hjk ⊢
      rcases h with hno | hyes
      · rw [hij, hjk] at hno; cases hno
      · exact hyes
    let rank1 (i : Fin m) : ℚ :=
      ((Finset.univ.filter fun k : Fin m => f1 k i = true ∧ f1 i k = false).card : ℚ)
    let rank2 (i : Fin m) : ℚ :=
      ((Finset.univ.filter fun k : Fin m => f2 k i = true ∧ f2 i k = false).card : ℚ)
    have hr1_iff : ∀ i j : Fin m, rank1 i ≤ rank1 j ↔ f1 i j = true :=
      preorder_rank_le_iff f1 htot1 htrans1
    have hr2_iff : ∀ i j : Fin m, rank2 i ≤ rank2 j ↔ f2 i j = true :=
      preorder_rank_le_iff f2 htot2 htrans2
    let σ₁ : ℕ → ℚ := fun v =>
      if h : v ∈ vs then rank1 ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else 0
    let σ₂ : ℕ → ℚ := fun v =>
      if h : v ∈ vs then rank2 ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else 0
    have hσ_ker : ∀ u ∈ vs, ∀ v ∈ vs, σ₁ u = σ₁ v ↔ σ₂ u = σ₂ v := by
      intro u hu v hv
      simp only [σ₁, σ₂, hu, hv, ↓reduceDIte]
      have h1 : rank1 ⟨vs.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩ =
          rank1 ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ ↔
          (f1 ⟨vs.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩
            ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ &&
           f1 ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩
            ⟨vs.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩) = true := by
        rw [le_antisymm_iff, hr1_iff, hr1_iff, Bool.and_eq_true]
      have h2 : rank2 ⟨vs.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩ =
          rank2 ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ ↔
          (f2 ⟨vs.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩
            ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ &&
           f2 ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩
            ⟨vs.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩) = true := by
        rw [le_antisymm_iff, hr2_iff, hr2_iff, Bool.and_eq_true]
      rw [h1, h2, hker12]
    have hmat_inj : ∀ {k : ℕ} (m1 m2 : Fin k → Fin k → Bool),
        matToBits m1 = matToBits m2 → m1 = m2 := by
      intro k m1 m2 heq
      ext a b
      have hrow : ∀ (l : List (Fin k)),
          (l.flatMap fun u => (List.finRange k).map fun v => m1 u v) =
          (l.flatMap fun u => (List.finRange k).map fun v => m2 u v) →
          ∀ u ∈ l, ∀ v : Fin k, m1 u v = m2 u v := by
        intro l
        induction l with
        | nil => intro _ _ h; exact nomatch h
        | cons u l ih =>
          intro hfl
          simp only [List.flatMap_cons] at hfl
          have hlen_r : ((List.finRange k).map fun v => m1 u v).length =
              ((List.finRange k).map fun v => m2 u v).length := by simp
          obtain ⟨hhead, htail⟩ := List.append_inj hfl hlen_r
          intro u' hu' v
          rcases List.mem_cons.mp hu' with rfl | hu''
          · have hv := congrArg (·[v.val]?) hhead
            have hv_lt : v.val < (List.finRange k).length := by simp [v.isLt]
            rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hv_lt,
              List.getElem_finRange] at hv
            exact Option.some.inj hv
          · exact ih htail u' hu'' v
      exact hrow (List.finRange k) heq a (List.mem_finRange a) b
    have hsat1 : InstanceSatisfied σ₁ (projectLeft F) := by
      intro c hc
      obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
      have hcc := hck c' hc'
      have hlen' := hWF c' hc'
      cases hr : c'.rel with
      | falsum => simp [checkConstraint, hr] at hcc
      | eq =>
        simp only [hr, Option.some.injEq] at heq; subst heq
        have hlen2 : c'.scope.length = 2 := by simpa [hr] using hlen'
        have h0 : 0 < c'.scope.length := by omega
        have h1 : 1 < c'.scope.length := by omega
        have hu : c'.scope[0]'h0 ∈ vs := List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem h0⟩
        have hv : c'.scope[1]'h1 ∈ vs := List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem h1⟩
        simp only [checkConstraint, hr, Bool.and_eq_true, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1, Option.getD_some] at hcc
        rw [constraintHolds_eq_iff]
        refine ⟨hlen2, ?_⟩
        simp only [σ₁, hu, hv, ↓reduceDIte]
        exact le_antisymm ((hr1_iff _ _).mpr hcc.1) ((hr1_iff _ _).mpr hcc.2)
      | rel k r =>
        rcases r with r | r
        · simp only [hr, Option.some.injEq] at heq; subst heq
          have hlenk : c'.scope.length = k := by rw [hr] at hlen'; exact hlen'
          simp only [checkConstraint, hr, List.any_eq_true, beq_iff_eq] at hcc
          obtain ⟨target, ht_mem, hbits_eq⟩ := hcc
          obtain ⟨mat, hmat_mem, rfl⟩ := List.mem_map.mp ht_mem
          obtain ⟨_, x, hx_rel, hx_mat⟩ := Finset.mem_filter.mp (Multiset.mem_toList.mp hmat_mem)
          have hmat_eq : (fun a b : Fin k => le1 m w (vs.idxOf (c'.scope.getD a.val 0))
              (vs.idxOf (c'.scope.getD b.val 0))) = mat :=
            hmat_inj _ mat hbits_eq
          rw [constraintHolds_rel_iff]
          refine ⟨hlenk, ?_⟩
          refine temporal_relation_of_order_equiv (htemp₁.definable_rel r) ?_ hx_rel
          intro a b
          have ha_lt : a.val < c'.scope.length := hlenk ▸ a.isLt
          have hb_lt : b.val < c'.scope.length := hlenk ▸ b.isLt
          have ha_mem : c'.scope[a.val]'ha_lt ∈ vs :=
            List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem ha_lt⟩
          have hb_mem : c'.scope[b.val]'hb_lt ∈ vs :=
            List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem hb_lt⟩
          have hle_ab :
              σ₁ (c'.scope[a.val]'ha_lt) ≤ σ₁ (c'.scope[b.val]'hb_lt) ↔ mat a b = true := by
            simp only [σ₁, ha_mem, hb_mem, ↓reduceDIte, hr1_iff]
            have hm_ab := congrFun (congrFun hmat_eq a) b
            simpa [f1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
              List.getElem?_eq_getElem hb_lt] using congrArg (· = true) hm_ab
          rw [hle_ab, ← hx_mat a b, decide_eq_true_eq]
        · simp [hr] at heq
    have hsat2 : InstanceSatisfied σ₂ (projectRight F) := by
      intro c hc
      obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
      have hcc := hck c' hc'
      have hlen' := hWF c' hc'
      cases hr : c'.rel with
      | falsum => simp [checkConstraint, hr] at hcc
      | eq =>
        simp only [hr, Option.some.injEq] at heq; subst heq
        have hlen2 : c'.scope.length = 2 := by simpa [hr] using hlen'
        have h0 : 0 < c'.scope.length := by omega
        have h1 : 1 < c'.scope.length := by omega
        have hu : c'.scope[0]'h0 ∈ vs := List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem h0⟩
        have hv : c'.scope[1]'h1 ∈ vs := List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem h1⟩
        simp only [checkConstraint, hr, Bool.and_eq_true, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1, Option.getD_some] at hcc
        rw [constraintHolds_eq_iff]
        refine ⟨hlen2, ?_⟩
        rw [← hσ_ker _ hu _ hv]
        simp only [σ₁, hu, hv, ↓reduceDIte]
        exact le_antisymm ((hr1_iff _ _).mpr hcc.1) ((hr1_iff _ _).mpr hcc.2)
      | rel k r =>
        rcases r with r | r
        · simp [hr] at heq
        · simp only [hr, Option.some.injEq] at heq; subst heq
          have hlenk : c'.scope.length = k := by rw [hr] at hlen'; exact hlen'
          simp only [checkConstraint, hr, List.any_eq_true, beq_iff_eq] at hcc
          obtain ⟨target, ht_mem, hbits_eq⟩ := hcc
          obtain ⟨mat, hmat_mem, rfl⟩ := List.mem_map.mp ht_mem
          obtain ⟨_, x, hx_rel, hx_mat⟩ := Finset.mem_filter.mp (Multiset.mem_toList.mp hmat_mem)
          have hmat_eq : (fun a b : Fin k => le2 m w (vs.idxOf (c'.scope.getD a.val 0))
              (vs.idxOf (c'.scope.getD b.val 0))) = mat :=
            hmat_inj _ mat hbits_eq
          rw [constraintHolds_rel_iff]
          refine ⟨hlenk, ?_⟩
          refine temporal_relation_of_order_equiv (htemp₂.definable_rel r) ?_ hx_rel
          intro a b
          have ha_lt : a.val < c'.scope.length := hlenk ▸ a.isLt
          have hb_lt : b.val < c'.scope.length := hlenk ▸ b.isLt
          have ha_mem : c'.scope[a.val]'ha_lt ∈ vs :=
            List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem ha_lt⟩
          have hb_mem : c'.scope[b.val]'hb_lt ∈ vs :=
            List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem hb_lt⟩
          have hle_ab :
              σ₂ (c'.scope[a.val]'ha_lt) ≤ σ₂ (c'.scope[b.val]'hb_lt) ↔ mat a b = true := by
            simp only [σ₂, ha_mem, hb_mem, ↓reduceDIte, hr2_iff]
            have hm_ab := congrFun (congrFun hmat_eq a) b
            simpa [f2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
              List.getElem?_eq_getElem hb_lt] using congrArg (· = true) hm_ab
          rw [hle_ab, ← hx_mat a b, decide_eq_true_eq]
    let Vset : Finset ℕ := vs.toFinset
    let reps : Finset ℕ := (Vset.image σ₁).image fun q =>
      if h : ∃ v ∈ Vset, σ₁ v = q then h.choose else 0
    have hreps_sub : reps ⊆ Vset := by
      intro v hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      have hex : ∃ x ∈ Vset, σ₁ x = σ₁ w := ⟨w, hw, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact hex.choose_spec.1
    have hreps_inj1 : Set.InjOn σ₁ reps := by
      intro a ha b hb hab
      obtain ⟨qa, hqa, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨qb, hqb, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨wa, hwa, rfl⟩ := Finset.mem_image.mp hqa
      obtain ⟨wb, hwb, rfl⟩ := Finset.mem_image.mp hqb
      have hexa : ∃ x ∈ Vset, σ₁ x = σ₁ wa := ⟨wa, hwa, rfl⟩
      have hexb : ∃ x ∈ Vset, σ₁ x = σ₁ wb := ⟨wb, hwb, rfl⟩
      simp only [hexa, hexb, ↓reduceDIte] at hab ⊢
      have hqeq : σ₁ wa = σ₁ wb :=
        hexa.choose_spec.2.symm.trans (hab.trans hexb.choose_spec.2)
      congr 1; simp [hqeq]
    have hreps_inj2 : Set.InjOn σ₂ reps := fun a ha b hb hab =>
      hreps_inj1 ha hb ((hσ_ker a (List.mem_toFinset.mp (hreps_sub ha))
        b (List.mem_toFinset.mp (hreps_sub hb))).mpr hab)
    obtain ⟨π, hπ⟩ := exists_perm_agree_on_finset reps σ₁ σ₂ hreps_inj1 hreps_inj2
    have hπ_all : ∀ v ∈ vs, π (σ₁ v) = σ₂ v := by
      intro v hv
      have hvV : v ∈ Vset := List.mem_toFinset.mpr hv
      have hex : ∃ x ∈ Vset, σ₁ x = σ₁ v := ⟨v, hvV, rfl⟩
      let r := hex.choose
      have hr_in : r ∈ reps := by
        refine Finset.mem_image.mpr ⟨σ₁ v, Finset.mem_image_of_mem σ₁ hvV, ?_⟩
        simp [hex, r]
      have hr_eq1 : σ₁ r = σ₁ v := hex.choose_spec.2
      have hr_eq2 : σ₂ r = σ₂ v :=
        (hσ_ker r (List.mem_toFinset.mp hex.choose_spec.1) v hv).mp hr_eq1
      rw [← hr_eq1, hπ r hr_in, hr_eq2]
    let stSum : (L₁.sum L₂).Structure ℚ :=
      @PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ (permTransportStructure L₂ π)
    have hMun := model_union_permTransport (L₁ := L₁) (L₂ := L₂) (st₁ := st₁) (st₂ := st₂) π
    refine @mem_theoryCSP_of_model (L₁.sum L₂) _ ℚ inferInstance stSum hMun F hWF σ₁ ?_
    rw [instanceSatisfied_sum_iff]
    refine ⟨hsat1, ?_⟩
    change @InstanceSatisfied L₂ ℚ (permTransportStructure L₂ π) σ₁ (projectRight F)
    rw [← @InstanceSatisfied.map_equiv L₂ ℚ ℚ (permTransportStructure L₂ π) st₂
      (permTransportEquiv L₂ π) σ₁ (projectRight F)]
    exact (InstanceSatisfied.congr fun v hv => hπ_all v (mem_vars_of_mem_projectRight hv)).mpr hsat2
  · intro hFmem
    have hWF := hFmem.1
    have hcat₁ := IsTemporalStructure.isOmegaCategorical L₁
    have hcat₂ := IsTemporalStructure.isOmegaCategorical L₂
    have hna₁ := IsTemporalStructure.hasNoAlgebraicity L₁
    have hna₂ := IsTemporalStructure.hasNoAlgebraicity L₂
    obtain ⟨stB, hgc⟩ :=
      exists_isGenericCombination_of_hasNoAlgebraicity (L₁ := L₁) (L₂ := L₂) (M₁ := ℚ) (M₂ := ℚ)
        hcat₁ hcat₂ hna₁ hna₂
    rw [← @structureCSP_genericCombination_eq_union L₁ L₂ ℚ ℚ ℚ st₁ st₂ stB
      inferInstance inferInstance inferInstance hcat₁ hcat₂ hgc] at hFmem
    obtain ⟨_, σ, hσ⟩ := hFmem
    obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := @IsGenericCombination.reduct_equivs L₁ L₂ ℚ st₁ ℚ st₂ ℚ stB hgc
      hcat₁ hcat₂
    let stB1 : L₁.Structure ℚ := @leftReduct L₁ L₂ ℚ stB
    let stB2 : L₂.Structure ℚ := @rightReduct L₁ L₂ ℚ stB
    rcases (@instanceSatisfied_sum_iff L₁ L₂ ℚ stB σ F).mp hσ with ⟨hB1, hB2⟩
    let σ₁ : ℕ → ℚ := e₁ ∘ σ
    let σ₂ : ℕ → ℚ := e₂ ∘ σ
    have hsat1 : @InstanceSatisfied L₁ ℚ st₁ σ₁ (projectLeft F) :=
      (@InstanceSatisfied.map_equiv L₁ ℚ ℚ stB1 st₁ e₁ σ (projectLeft F)).mpr hB1
    have hsat2 : @InstanceSatisfied L₂ ℚ st₂ σ₂ (projectRight F) :=
      (@InstanceSatisfied.map_equiv L₂ ℚ ℚ stB2 st₂ e₂ σ (projectRight F)).mpr hB2
    let vs := F.vars
    let m := vs.length
    let u1 : List Bool := (List.finRange m).flatMap fun i => (List.finRange m).map fun j =>
      decide (σ₁ vs[i.val] ≤ σ₁ vs[j.val])
    let u2 : List Bool := (List.finRange m).flatMap fun i => (List.finRange m).map fun j =>
      decide (σ₂ vs[i.val] ≤ σ₂ vs[j.val])
    have hu1_len : u1.length = m * m := by
      simp [u1, List.length_flatMap, List.map_const', List.sum_replicate]
    have hu2_len : u2.length = m * m := by
      simp [u2, List.length_flatMap, List.map_const', List.sum_replicate]
    have hu_len : (u1 ++ u2).length ≤ p.eval (encCSP enc₁₂ encNat F).length := by
      have hm_le := length_cspVars_le_length_encCSP enc₁₂ F
      simp only [List.length_append, hu1_len, hu2_len, p, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, sq]
      nlinarith
    have hget_flat : ∀ (g : Fin m → Fin m → Bool) (i j : Fin m),
        ((List.finRange m).flatMap fun a => (List.finRange m).map fun b =>
          g a b)[i.val * m + j.val]? = some (g i j) := by
      intro g i j
      have hgen : ∀ (l : List (Fin m)) (k : ℕ) (hk : k < l.length),
          (l.flatMap fun a => (List.finRange m).map fun b => g a b)[k * m + j.val]? =
            some (g l[k] j) := by
        intro l
        induction l with
        | nil => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
        | cons a l ih =>
          intro k hk
          cases k with
          | zero =>
            simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
            have hlt : j.val < ((List.finRange m).map fun b => g a b).length := by simp [j.isLt]
            rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
            simp
          | succ k =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hlen_a : ((List.finRange m).map fun b => g a b).length = m := by simp
            have hge : ((List.finRange m).map fun b => g a b).length ≤ (k + 1) * m + j.val := by
              rw [hlen_a]; nlinarith
            rw [List.getElem?_append_right hge, hlen_a]
            have hsub : (k + 1) * m + j.val - m = k * m + j.val := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [hsub]
            exact ih k (Nat.lt_of_succ_lt_succ hk)
      simpa using hgen (List.finRange m) i.val (by simp [i.isLt])
    refine ⟨u1 ++ u2, hu_len, ?_⟩
    let w := u1 ++ u2
    have hle1_val : ∀ i j : Fin m, le1 m w i.val j.val = decide (σ₁ vs[i.val] ≤ σ₁ vs[j.val]) := by
      intro i j
      have hlt : i.val * m + j.val < u1.length := by rw [hu1_len]; nlinarith [i.isLt, j.isLt]
      dsimp only [le1, w]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, hget_flat _ i j]
      rfl
    have hle2_val : ∀ i j : Fin m, le2 m w i.val j.val = decide (σ₂ vs[i.val] ≤ σ₂ vs[j.val]) := by
      intro i j
      have hge : u1.length ≤ m * m + i.val * m + j.val := by rw [hu1_len]; omega
      dsimp only [le2, w]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hu1_len]
      have hsub : m * m + i.val * m + j.val - m * m = i.val * m + j.val := by omega
      rw [hsub, hget_flat _ i j]
      rfl
    simp only [V, Bool.and_eq_true, cspValidArity_eq_true_iff, List.all_eq_true]
    refine ⟨⟨hWF, ?_⟩, ?_⟩
    · simp only [checkOrder, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq, List.mem_range]
      refine ⟨⟨fun i hi j hj => ?_, fun i hi j hj k hk => ?_⟩, fun i hi j hj => ?_⟩
      · let ii : Fin m := ⟨i, hi⟩
        let jj : Fin m := ⟨j, hj⟩
        rw [hle1_val ii jj, hle1_val jj ii, hle2_val ii jj, hle2_val jj ii]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rcases le_total (σ₁ (vs[ii.val]'ii.isLt)) (σ₁ (vs[jj.val]'jj.isLt)) with h | h <;>
            simp [h]
        · rcases le_total (σ₂ (vs[ii.val]'ii.isLt)) (σ₂ (vs[jj.val]'jj.isLt)) with h | h <;>
            simp [h]
        · rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, ← le_antisymm_iff, σ₁, σ₂,
            Function.comp_apply]
          let f₁ : ℚ ≃ ℚ := @FirstOrder.Language.Equiv.toEquiv L₁ ℚ ℚ stB1 st₁ e₁
          let f₂ : ℚ ≃ ℚ := @FirstOrder.Language.Equiv.toEquiv L₂ ℚ ℚ stB2 st₂ e₂
          exact f₁.injective.eq_iff.trans f₂.injective.eq_iff.symm
      · let ii : Fin m := ⟨i, hi⟩
        let jj : Fin m := ⟨j, hj⟩
        let kk : Fin m := ⟨k, hk⟩
        rw [hle1_val ii jj, hle1_val jj kk, hle1_val ii kk,
          hle2_val ii jj, hle2_val jj kk, hle2_val ii kk]
        constructor
        · by_cases h : σ₁ (vs[ii.val]'ii.isLt) ≤ σ₁ (vs[jj.val]'jj.isLt) ∧
              σ₁ (vs[jj.val]'jj.isLt) ≤ σ₁ (vs[kk.val]'kk.isLt)
          · right; exact decide_eq_true (h.1.trans h.2)
          · left
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact not_and_or.mp h
        · by_cases h : σ₂ (vs[ii.val]'ii.isLt) ≤ σ₂ (vs[jj.val]'jj.isLt) ∧
              σ₂ (vs[jj.val]'jj.isLt) ≤ σ₂ (vs[kk.val]'kk.isLt)
          · right; exact decide_eq_true (h.1.trans h.2)
          · left
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact not_and_or.mp h
      · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
        by_cases h1 : vs[i]'hi = vs[j]'hj
        · right
          rw [hle1_val ⟨i, hi⟩ ⟨j, hj⟩, hle1_val ⟨j, hj⟩ ⟨i, hi⟩]
          simp [h1]
        · left; exact beq_false_of_ne h1
    · intro c hcF
      have hlen_c := hWF c hcF
      cases hr : c.rel with
      | falsum =>
        have hmem : ⟨.falsum, c.scope⟩ ∈ projectLeft F :=
          List.mem_filterMap.mpr ⟨c, hcF, by simp [hr]⟩
        exact False.elim (hsat1 _ hmem)
      | eq =>
        have hmem : ⟨.eq, c.scope⟩ ∈ projectLeft F :=
          List.mem_filterMap.mpr ⟨c, hcF, by simp [hr]⟩
        have hsat := hsat1 _ hmem
        rw [@constraintHolds_eq_iff _ _ st₁] at hsat
        obtain ⟨hlen2, heq⟩ := hsat
        have h0 : 0 < c.scope.length := by omega
        have h1 : 1 < c.scope.length := by omega
        have hu : c.scope[0]'h0 ∈ vs := List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h0⟩
        have hv : c.scope[1]'h1 ∈ vs := List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h1⟩
        let iu : Fin m := ⟨vs.idxOf (c.scope[0]'h0), List.idxOf_lt_length_iff.mpr hu⟩
        let iv : Fin m := ⟨vs.idxOf (c.scope[1]'h1), List.idxOf_lt_length_iff.mpr hv⟩
        simp only [checkConstraint, hr, Bool.and_eq_true, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1, Option.getD_some]
        rw [hle1_val iu iv, hle1_val iv iu]
        simp [iu, iv, List.getElem_idxOf, heq]
      | rel k r =>
        rcases r with r | r
        · have hmem : ⟨.rel k r, c.scope⟩ ∈ projectLeft F :=
            List.mem_filterMap.mpr ⟨c, hcF, by simp [hr]⟩
          have hsat := hsat1 _ hmem
          rw [@constraintHolds_rel_iff _ _ st₁] at hsat
          obtain ⟨hlenk, hrel⟩ := hsat
          simp only [checkConstraint, hr, List.any_eq_true, beq_iff_eq]
          let mat : Fin k → Fin k → Bool := fun a b =>
            decide (σ₁ (c.scope[a.val]'(hlenk ▸ a.isLt)) ≤ σ₁ (c.scope[b.val]'(hlenk ▸ b.isLt)))
          refine ⟨matToBits mat, List.mem_map.mpr ⟨mat, Multiset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hrel, fun _ _ => rfl⟩), rfl⟩, ?_⟩
          congr 1; funext a; congr 1; funext b
          have ha_lt : a.val < c.scope.length := hlenk ▸ a.isLt
          have hb_lt : b.val < c.scope.length := hlenk ▸ b.isLt
          have ha : c.scope[a.val]'ha_lt ∈ vs :=
            List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem ha_lt⟩
          have hb : c.scope[b.val]'hb_lt ∈ vs :=
            List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem hb_lt⟩
          let ia : Fin m := ⟨vs.idxOf (c.scope[a.val]'ha_lt), List.idxOf_lt_length_iff.mpr ha⟩
          let ib : Fin m := ⟨vs.idxOf (c.scope[b.val]'hb_lt), List.idxOf_lt_length_iff.mpr hb⟩
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
            List.getElem?_eq_getElem hb_lt, Option.getD_some]
          rw [hle1_val ia ib]
          simp [ia, ib, List.getElem_idxOf, mat]
        · have hmem : ⟨.rel k r, c.scope⟩ ∈ projectRight F :=
            List.mem_filterMap.mpr ⟨c, hcF, by simp [hr]⟩
          have hsat := hsat2 _ hmem
          rw [@constraintHolds_rel_iff _ _ st₂] at hsat
          obtain ⟨hlenk, hrel⟩ := hsat
          simp only [checkConstraint, hr, List.any_eq_true, beq_iff_eq]
          let mat : Fin k → Fin k → Bool := fun a b =>
            decide (σ₂ (c.scope[a.val]'(hlenk ▸ a.isLt)) ≤ σ₂ (c.scope[b.val]'(hlenk ▸ b.isLt)))
          refine ⟨matToBits mat, List.mem_map.mpr ⟨mat, Multiset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hrel, fun _ _ => rfl⟩), rfl⟩, ?_⟩
          congr 1; funext a; congr 1; funext b
          have ha_lt : a.val < c.scope.length := hlenk ▸ a.isLt
          have hb_lt : b.val < c.scope.length := hlenk ▸ b.isLt
          have ha : c.scope[a.val]'ha_lt ∈ vs :=
            List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem ha_lt⟩
          have hb : c.scope[b.val]'hb_lt ∈ vs :=
            List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem hb_lt⟩
          let ia : Fin m := ⟨vs.idxOf (c.scope[a.val]'ha_lt), List.idxOf_lt_length_iff.mpr ha⟩
          let ib : Fin m := ⟨vs.idxOf (c.scope[b.val]'hb_lt), List.idxOf_lt_length_iff.mpr hb⟩
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
            List.getElem?_eq_getElem hb_lt, Option.getD_some]
          rw [hle2_val ia ib]
          simp [ia, ib, List.getElem_idxOf, mat]

/-- Every finite-signature temporal CSP lies in `Computability.InNP`, proved on standard Lean
axioms by reducing to the disjoint union with the empty language. -/
theorem structureCSP_temporal_mem_NP (L : Language.{0, 0}) [L.IsRelational] [Finite (AtomSym L)]
    [L.Structure ℚ] [IsTemporalStructure L] (enc : AtomSym L ↪ List Bool) :
    InNP (encCSP enc encNat) (StructureCSP L ℚ) := by
  let _ : Language.empty.IsRelational := fun _ => Empty.instIsEmpty
  let _ : Language.empty.Structure ℚ :=
    { funMap := fun f => isEmptyElim f, RelMap := fun r => isEmptyElim r }
  let _ : IsTemporalStructure Language.empty := ⟨fun r => isEmptyElim r⟩
  let _ : Finite (AtomSym Language.empty) := by
    let f : AtomSym Language.empty → Bool
      | .falsum => false
      | .eq => true
      | .rel _ r => isEmptyElim r
    refine Finite.of_injective f fun a b hab => ?_
    cases a with
    | falsum =>
      cases b with
      | falsum => rfl
      | eq => simp [f] at hab
      | rel _ r => exact isEmptyElim r
    | eq =>
      cases b with
      | falsum => simp [f] at hab
      | eq => rfl
      | rel _ r => exact isEmptyElim r
    | rel _ r => exact isEmptyElim r
  let toL : AtomSym (L.sum Language.empty) → AtomSym L
    | .falsum => .falsum
    | .eq => .eq
    | .rel k (Sum.inl r) => .rel k r
    | .rel _ (Sum.inr r) => isEmptyElim r
  let fromL : AtomSym L → AtomSym (L.sum Language.empty)
    | .falsum => .falsum
    | .eq => .eq
    | .rel k r => .rel k (Sum.inl r)
  let eqv : AtomSym (L.sum Language.empty) ≃ AtomSym L :=
    { toFun := toL
      invFun := fromL
      left_inv := fun s => by
        cases s with
        | falsum => rfl | eq => rfl
        | rel _ r => cases r with | inl _ => rfl | inr r => exact isEmptyElim r
      right_inv := fun s => by cases s <;> rfl }
  let encSum : AtomSym (L.sum Language.empty) ↪ List Bool := eqv.toEmbedding.trans enc
  have hNP_sum := theoryCSP_union_temporal_mem_NP L Language.empty encSum
  refine InNP.of_manyOneReducible ?_ hNP_sum
  refine polyTimeManyOneReducible_iff.mpr ⟨embedLeft (L₁ := L) (L₂ := Language.empty), ?_, ?_⟩
  · refine computableInPolyTime_of_encode_eq (computableInPolyTime_id (encCSP enc encNat))
      fun F => ?_
    simp only [id_eq]
    induction F with
    | nil => simp [embedLeft, encCSP]
    | cons c F ih =>
      rcases c with ⟨rel, sc⟩
      cases rel with
      | falsum =>
        change encList (encConstraint encSum encNat) (⟨.falsum, sc⟩ :: embedLeft F) =
          encList (encConstraint enc encNat) (⟨.falsum, sc⟩ :: F)
        rw [encList_cons, encList_cons]
        exact congrArg₂ (· ++ ·) (by simp only [encConstraint_apply, encPair_apply]; rfl) ih
      | eq =>
        change encList (encConstraint encSum encNat) (⟨.eq, sc⟩ :: embedLeft F) =
          encList (encConstraint enc encNat) (⟨.eq, sc⟩ :: F)
        rw [encList_cons, encList_cons]
        exact congrArg₂ (· ++ ·) (by simp only [encConstraint_apply, encPair_apply]; rfl) ih
      | rel k r =>
        change encList (encConstraint encSum encNat)
            (⟨.rel k (Sum.inl r : (L.sum Language.empty).Relations k), sc⟩ :: embedLeft F) =
          encList (encConstraint enc encNat) (⟨.rel k r, sc⟩ :: F)
        rw [encList_cons, encList_cons]
        exact congrArg₂ (· ++ ·) (by simp only [encConstraint_apply, encPair_apply]; rfl) ih
  · intro F
    have hproj : projectLeft (embedLeft (L₂ := Language.empty) F) = F := by
      induction F with
      | nil => rfl
      | cons c F ih =>
        rcases c with ⟨rel, sc⟩
        cases rel <;> exact congrArg (_ :: ·) ih
    have hWF_iff : F.WellFormed (atomArity (L := L)) ↔
        (embedLeft (L₂ := Language.empty) F).WellFormed
          (atomArity (L := L.sum Language.empty)) := by
      constructor
      · intro h c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have h0 := h c₀ hc₀
        rcases c₀ with ⟨rel, sc⟩
        cases rel <;> exact h0
      · intro h c hc
        have h' := h _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
        rcases c with ⟨rel, sc⟩
        cases rel <;> exact h'
    constructor
    · rintro ⟨hWF, σ, hσ⟩
      let stSum : (L.sum Language.empty).Structure ℚ :=
        @PaperLib.ModelTheory.sumStructure L Language.empty ℚ inferInstance inferInstance
      have hM1 : @Theory.Model (L.sum Language.empty) ℚ stSum
          ((LHom.sumInl : L →ᴸ L.sum Language.empty).onTheory (L.completeTheory ℚ)) := by
        have : @LHom.IsExpansionOn L (L.sum Language.empty) LHom.sumInl ℚ inferInstance stSum :=
          { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
        exact (@LHom.onTheory_model L (L.sum Language.empty) ℚ inferInstance stSum
          LHom.sumInl this _).mpr inferInstance
      have hM2 : @Theory.Model (L.sum Language.empty) ℚ stSum
          ((LHom.sumInr : Language.empty →ᴸ L.sum Language.empty).onTheory
            (Language.empty.completeTheory ℚ)) := by
        have : @LHom.IsExpansionOn Language.empty (L.sum Language.empty) LHom.sumInr ℚ
            inferInstance stSum :=
          { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
        exact (@LHom.onTheory_model Language.empty (L.sum Language.empty) ℚ inferInstance stSum
          LHom.sumInr this _).mpr inferInstance
      have hMun : @Theory.Model (L.sum Language.empty) ℚ stSum
          (unionOfTheories (L.completeTheory ℚ) (Language.empty.completeTheory ℚ)) :=
        model_unionOfTheories_iff.mpr ⟨hM1, hM2⟩
      refine @mem_theoryCSP_of_model (L.sum Language.empty) _ ℚ inferInstance stSum hMun
        (embedLeft F) (hWF_iff.mp hWF) σ ?_
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have h0 := hσ c₀ hc₀
      rcases c₀ with ⟨rel, sc⟩
      cases rel with
      | falsum => exact h0
      | eq => exact h0
      | rel k r => exact h0
    · intro hmem
      obtain ⟨N, hne, hst, hNT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hmem
      have hN1 : @Theory.Model L N (leftReduct L Language.empty N) (L.completeTheory ℚ) := by
        have : @LHom.IsExpansionOn L (L.sum Language.empty) LHom.sumInl N
            (leftReduct L Language.empty N) _ :=
          LHom.isExpansionOn_reduct LHom.sumInl N
        exact (@LHom.onTheory_model L (L.sum Language.empty) N (leftReduct L Language.empty N)
          _ LHom.sumInl _ _).mp (Theory.model_union_iff.mp hNT).1
      have hF1 : @InstanceSatisfied L N (leftReduct L Language.empty N) σ F := by
        rw [← hproj]; exact ((instanceSatisfied_sum_iff σ _).mp hσ).1
      rw [structureCSP_eq_theoryCSP_completeTheory]
      exact @mem_theoryCSP_of_model L (L.completeTheory ℚ) N hne
        (leftReduct L Language.empty N) hN1 F (hWF_iff.mpr hmem.1) σ hF1

end PaperLib.CSP
