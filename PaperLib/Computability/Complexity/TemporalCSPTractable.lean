module

public import PaperLib.Computability.Complexity.RatOrderCSP
public import PaperLib.Logic.Temporal.NormalForms
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Tractability of `min`-Preserved Temporal CSPs and Mask Utilities

This module proves unconditionally under standard Lean axioms that any finite-signature temporal
structure `(L, ℚ)` preserved by `opMin` has its constraint satisfaction problem in
`Computability.InP`, establishes invariance of `StructureCSP` under order-reversal of `(L, ℚ)`,
and provides reusable fixed-length Boolean mask fixed-point and peeling utilities shared by
polynomial-time temporal CSP algorithms.

## Main definitions

* `PaperLib.CSP.dualRatStruct`: order-reversal of a relational structure on `ℚ`.
* `PaperLib.CSP.maskIn`, `PaperLib.CSP.maskSet`: Boolean-mask membership over a variable list.

## Main results

* `PaperLib.CSP.structureCSP_dualRatStruct_eq`: order-reversal preserves `StructureCSP L ℚ`.
* `PaperLib.CSP.mask_fixed_of_decreasing`, `PaperLib.CSP.mask_fixed_of_increasing`,
  `PaperLib.CSP.exists_peel_rank`: fixed-point and peeling rank lemmas for Boolean masks.
* `PaperLib.CSP.structureCSP_mem_P_of_opMin`: `StructureCSP L ℚ` lies in `Computability.InP` when
  `opMin` is a polymorphism.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058).
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021, Chapter 12.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language _root_.Computability
open PaperLib.Computability PaperLib.Computability.PolyCombinators
open PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal

section DualTransport

/-- The order-reversal of a structure on `ℚ`, obtained by negating all coordinates. -/
@[instance_reducible]
def dualRatStruct (L : Language.{0, 0}) [L.Structure ℚ] : L.Structure ℚ where
  funMap fn xs := -Structure.funMap fn (fun i => -xs i)
  RelMap r xs := Structure.RelMap r (fun i => -xs i)

theorem dualRatStruct_isTemporal (L : Language.{0, 0}) [L.IsRelational]
    [st : L.Structure ℚ] [htemp : IsTemporalStructure L] :
    @IsTemporalStructure L _ (dualRatStruct L) := by
  let _ : L.Structure ℚ := dualRatStruct L
  refine ⟨fun {k} r => ?_⟩
  have h1 := (isTemporalRelation_iff_orderInvariant
    {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x}).mp (htemp.definable_rel r)
  rw [isTemporalRelation_iff_orderInvariant]
  intro a b hab ha
  change @Structure.RelMap L ℚ st k r (fun i => -b i)
  refine h1 (fun i j => ?_) ha
  simp only [neg_le_neg_iff]; exact hab j i

theorem dualRatStruct_isStructurePolymorphism_iff {L : Language.{0, 0}} [L.IsRelational]
    [st : L.Structure ℚ] {m : ℕ} (f : (Fin m → ℚ) → ℚ) :
    @IsStructurePolymorphism L ℚ (dualRatStruct L) m f ↔
      @IsStructurePolymorphism L ℚ st m (dualOp f) := by
  rw [@isStructurePolymorphism_iff_forall_rel L _ ℚ (dualRatStruct L),
    @isStructurePolymorphism_iff_forall_rel L _ ℚ st]
  constructor <;> intro h k r
  · have h' := isPolymorphism_dualOp_dualRel_iff (dualOp f)
      {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x}
    rw [dualOp_dualOp] at h'; exact h'.mp (h r)
  · have h' := isPolymorphism_dualOp_dualRel_iff (dualOp f)
      {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x}
    rw [dualOp_dualOp] at h'; exact h'.mpr (h r)

/-- Order-reversal of a relational structure on `ℚ` leaves `StructureCSP L ℚ` literally equal. -/
theorem structureCSP_dualRatStruct_eq (L : Language.{0, 0}) [st : L.Structure ℚ] :
    @StructureCSP L ℚ (dualRatStruct L) = @StructureCSP L ℚ st := by
  ext F
  simp only [mem_structureCSP_iff]
  constructor <;> rintro ⟨hWF, σ, hσ⟩ <;> refine ⟨hWF, fun v => -σ v, fun c hc => ?_⟩
  · have hs := hσ c hc
    cases hr : c.rel with
    | falsum =>
      exact False.elim ((@constraintHolds_of_rel_falsum L ℚ (dualRatStruct L) _ _ hr).mp hs)
    | eq =>
      obtain ⟨hl, he⟩ := (@constraintHolds_of_rel_eq L ℚ (dualRatStruct L) _ _ hr).mp hs
      rw [@constraintHolds_of_rel_eq L ℚ st _ _ hr]
      exact ⟨hl, by simp [he]⟩
    | rel k r =>
      obtain ⟨hl, hrel⟩ := (@constraintHolds_of_rel_rel L ℚ (dualRatStruct L) _ _ _ _ hr).mp hs
      rw [@constraintHolds_of_rel_rel L ℚ st _ _ _ _ hr]
      exact ⟨hl, hrel⟩
  · have hs := hσ c hc
    cases hr : c.rel with
    | falsum => exact False.elim ((@constraintHolds_of_rel_falsum L ℚ st _ _ hr).mp hs)
    | eq =>
      obtain ⟨hl, he⟩ := (@constraintHolds_of_rel_eq L ℚ st _ _ hr).mp hs
      rw [@constraintHolds_of_rel_eq L ℚ (dualRatStruct L) _ _ hr]
      exact ⟨hl, by simp [he]⟩
    | rel k r =>
      obtain ⟨hl, hrel⟩ := (@constraintHolds_of_rel_rel L ℚ st _ _ _ _ hr).mp hs
      rw [@constraintHolds_of_rel_rel L ℚ (dualRatStruct L) _ _ _ _ hr]
      refine ⟨hl, ?_⟩
      change @Structure.RelMap L ℚ st k r (fun i : Fin k => -(-σ (c.scope[i.val]'(hl ▸ i.isLt))))
      simpa using hrel

end DualTransport

section MaskHelpers

/-- Look up variable `v` in a Boolean mask `M` indexed by `vs.idxOf v`. -/
@[expose] def maskIn (vs : List ℕ) (M : List Bool) (v : ℕ) : Bool :=
  M.getD (vs.idxOf v) false

@[simp] theorem maskIn_map {vs : List ℕ} (P : ℕ → Bool) {v : ℕ} (hv : v ∈ vs) :
    maskIn vs (vs.map P) v = P v := by
  have hlt : vs.idxOf v < vs.length := List.idxOf_lt_length_iff.mpr hv
  have hlen : vs.idxOf v < (vs.map P).length := by simpa using hlt
  simp only [maskIn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_map, List.getElem_idxOf hlt]

@[simp] theorem maskIn_map_of_not_mem {vs : List ℕ} (P : ℕ → Bool) {v : ℕ} (hv : v ∉ vs) :
    maskIn vs (vs.map P) v = false := by
  have hge : (vs.map P).length ≤ vs.idxOf v := by
    rw [List.length_map]
    exact Nat.le_of_not_lt (mt List.idxOf_lt_length_iff.mp hv)
  simp only [maskIn, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]

theorem maskIn_eq_getElem {vs : List ℕ} {M : List Bool} {v : ℕ}
    (h : vs.idxOf v < M.length) : maskIn vs M v = M[vs.idxOf v] := by
  simp only [maskIn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem map_eq_of_maskIn_eq {vs : List ℕ} {P Q : ℕ → Bool}
    (h : ∀ v ∈ vs, P v = Q v) : vs.map P = vs.map Q :=
  List.map_congr_left h

/-- The finite set of variables in `vs` whose bit in `M` is `true`. -/
@[expose] def maskSet (vs : List ℕ) (M : List Bool) : Finset ℕ :=
  vs.toFinset.filter fun v => maskIn vs M v = true

theorem mem_maskSet_iff {vs : List ℕ} {M : List Bool} {v : ℕ} :
    v ∈ maskSet vs M ↔ v ∈ vs ∧ maskIn vs M v = true := by
  simp [maskSet]

theorem maskSet_card_le (vs : List ℕ) (M : List Bool) :
    (maskSet vs M).card ≤ vs.length :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le vs)

theorem any_id_eq_true_iff_maskSet_nonempty {vs : List ℕ} {P : ℕ → Bool} :
    (vs.map P).any id = true ↔ (maskSet vs (vs.map P)).Nonempty := by
  simp only [List.any_eq_true, List.mem_map, id_eq, Finset.Nonempty, mem_maskSet_iff]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hp⟩
    exact ⟨v, hv, by rwa [maskIn_map P hv]⟩
  · rintro ⟨v, hv, hm⟩
    rw [maskIn_map P hv] at hm
    exact ⟨true, ⟨v, hv, hm⟩, rfl⟩

/-- Any monotone decreasing map on aligned Boolean masks reaches a fixed point in `vs.length`
iterations. -/
theorem mask_fixed_of_decreasing {vs : List ℕ} (step : List Bool → List Bool)
    (init : List Bool)
    (hinit : ∃ P, init = vs.map P)
    (hmap : ∀ M, ∃ P, step M = vs.map P)
    (hdec : ∀ M, (∃ P, M = vs.map P) → maskSet vs (step M) ⊆ maskSet vs M) :
    step (step^[vs.length] init) = step^[vs.length] init := by
  have hall_map : ∀ j, ∃ P, step^[j] init = vs.map P := fun j => by
    cases j with
    | zero => exact hinit
    | succ j => rw [Function.iterate_succ_apply']; exact hmap _
  by_contra hne
  have hstep_ne : ∀ j ≤ vs.length, step^[j + 1] init ≠ step^[j] init := by
    intro j hj heq
    apply hne
    have hfix : ∀ k, step^[j + k] init = step^[j] init := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
          show step (step^[j] init) = step^[j + 1] init from
            (Function.iterate_succ_apply' step j init).symm]
        exact heq
    have hm := hfix (vs.length - j)
    have hm1 := hfix (vs.length - j + 1)
    rw [Nat.add_sub_of_le hj] at hm
    rw [show j + (vs.length - j + 1) = vs.length + 1 by omega, Function.iterate_succ_apply'] at hm1
    exact hm1.trans hm.symm
  have hcard : ∀ j ≤ vs.length + 1,
      (maskSet vs (step^[j] init)).card + j ≤ (maskSet vs init).card := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j ≤ vs.length := by omega
      have hsub : maskSet vs (step^[j + 1] init) ⊆ maskSet vs (step^[j] init) := by
        rw [Function.iterate_succ_apply']
        exact hdec _ (hall_map j)
      have hne_set : maskSet vs (step^[j + 1] init) ≠ maskSet vs (step^[j] init) := by
        intro heq
        apply hstep_ne j hj'
        obtain ⟨P1, hP1⟩ := hall_map (j + 1)
        obtain ⟨P2, hP2⟩ := hall_map j
        rw [hP1, hP2]
        refine map_eq_of_maskIn_eq fun v hv => ?_
        have hiff : v ∈ maskSet vs (step^[j + 1] init) ↔ v ∈ maskSet vs (step^[j] init) := by
          rw [heq]
        simp only [mem_maskSet_iff, hv, true_and, hP1, hP2, maskIn_map P1 hv,
          maskIn_map P2 hv] at hiff
        exact Bool.eq_iff_iff.mpr hiff
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_set⟩)
      have ihj := ih (by omega)
      omega
  have hbot := hcard (vs.length + 1) le_rfl
  have htop := maskSet_card_le vs init
  omega

/-- Any monotone increasing map on aligned Boolean masks reaches a fixed point in `vs.length`
iterations. -/
theorem mask_fixed_of_increasing {vs : List ℕ} (step : List Bool → List Bool)
    (init : List Bool)
    (hinit : ∃ P, init = vs.map P)
    (hmap : ∀ M, ∃ P, step M = vs.map P)
    (hinc : ∀ M, (∃ P, M = vs.map P) → maskSet vs M ⊆ maskSet vs (step M)) :
    step (step^[vs.length] init) = step^[vs.length] init := by
  have hall_map : ∀ j, ∃ P, step^[j] init = vs.map P := fun j => by
    cases j with
    | zero => exact hinit
    | succ j => rw [Function.iterate_succ_apply']; exact hmap _
  by_contra hne
  have hstep_ne : ∀ j ≤ vs.length, step^[j + 1] init ≠ step^[j] init := by
    intro j hj heq
    apply hne
    have hfix : ∀ k, step^[j + k] init = step^[j] init := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
          show step (step^[j] init) = step^[j + 1] init from
            (Function.iterate_succ_apply' step j init).symm]
        exact heq
    have hm := hfix (vs.length - j)
    have hm1 := hfix (vs.length - j + 1)
    rw [Nat.add_sub_of_le hj] at hm
    rw [show j + (vs.length - j + 1) = vs.length + 1 by omega, Function.iterate_succ_apply'] at hm1
    exact hm1.trans hm.symm
  have hcard : ∀ j ≤ vs.length + 1,
      (maskSet vs init).card + j ≤ (maskSet vs (step^[j] init)).card := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j ≤ vs.length := by omega
      have hsub : maskSet vs (step^[j] init) ⊆ maskSet vs (step^[j + 1] init) := by
        rw [Function.iterate_succ_apply']
        exact hinc _ (hall_map j)
      have hne_set : maskSet vs (step^[j] init) ≠ maskSet vs (step^[j + 1] init) := by
        intro heq
        apply hstep_ne j hj'
        obtain ⟨P1, hP1⟩ := hall_map (j + 1)
        obtain ⟨P2, hP2⟩ := hall_map j
        rw [hP1, hP2]
        refine map_eq_of_maskIn_eq fun v hv => ?_
        have hiff : v ∈ maskSet vs (step^[j] init) ↔ v ∈ maskSet vs (step^[j + 1] init) := by
          rw [heq]
        simp only [mem_maskSet_iff, hv, true_and, hP1, hP2, maskIn_map P1 hv,
          maskIn_map P2 hv] at hiff
        exact (Bool.eq_iff_iff.mpr hiff).symm
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_set⟩)
      have ihj := ih (by omega)
      omega
  have hbot := hcard (vs.length + 1) le_rfl
  have htop := maskSet_card_le vs (step^[vs.length + 1] init)
  omega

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

private theorem computableInPolyTime_allConst {γ αΓ : Type} [Finite αΓ] {ι : Type*}
    {ea : γ → List αΓ} (l : List ι) {f : γ → ι → Bool}
    (hf : ∀ i ∈ l, ComputableInPolyTime ea encodeBool (fun x => f x i)) :
    ComputableInPolyTime ea encodeBool (fun x => l.all (f x)) := by
  induction l with
  | nil => exact pconst true
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := ih fun i hi => hf i (List.mem_cons_of_mem a hi)
    exact (ha.and hl).of_eq fun _ => rfl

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

private theorem computableInPolyTime_maskIn {γ αΓ : Type} {ea : γ → List αΓ}
    {vs : γ → List ℕ} {M : γ → List Bool} {v : γ → ℕ}
    (hvs : ComputableInPolyTime ea encodeBinaryNatList vs)
    (hM : ComputableInPolyTime ea (id : List Bool → List Bool) M)
    (hv : ComputableInPolyTime ea encodeBinaryNat v) :
    ComputableInPolyTime ea encodeBool (fun x => maskIn (vs x) (M x) (v x)) :=
  pget_d hM ((hvs.prodMk hv).comp computableInPolyTime_idxOf_binNatList)

private theorem computableInPolyTime_bitsMapBinNat {γ αΓ : Type} [Finite αΓ]
    {ea : γ → List αΓ} {vs : γ → List ℕ} {f : γ → ℕ → Bool}
    (hvs : ComputableInPolyTime ea encodeBinaryNatList vs)
    (hf : ComputableInPolyTime (encodeProdList ea encodeBinaryNat) encodeBool
      (fun p : γ × ℕ => f p.1 p.2)) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x => (vs x).map (f x)) := by
  have hLen := hvs.comp computableInPolyTime_binaryNatList_length
  have hBody : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : γ × ℕ => f q.1 ((vs q.1).getD q.2 0)) :=
    (pfst.prodMk (((pfst.comp hvs).prodMk psnd).comp computableInPolyTime_binaryNatList_getD)).comp
      hf
  exact (hLen.build_bool_list hBody).of_eq fun x => by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_range, Function.comp_apply] at hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]

private theorem computableInPolyTime_bitsAnyId {γ αΓ : Type} [Finite αΓ] {ea : γ → List αΓ}
    {M : γ → List Bool} (hM : ComputableInPolyTime ea (id : List Bool → List Bool) M) :
    ComputableInPolyTime ea encodeBool (fun x => (M x).any id) := by
  exact ((plen hM).exists_lt (pget_d (pfst.comp hM) psnd)).of_eq fun x => by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, id_eq, Function.comp_apply]
    constructor
    · rintro ⟨i, hi, hget⟩
      rw [List.getD_eq_getElem _ _ hi] at hget
      exact ⟨(M x)[i]'hi, List.getElem_mem hi, hget⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hb
      exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, heq]⟩

private def cspValidArity {Rel V : Type*} (arity : Rel → ℕ) (F : CSP Rel V) : Bool :=
  F.all fun c => decide (c.scope.length = arity c.rel)

private theorem cspValidArity_eq_true_iff {Rel V : Type*} (arity : Rel → ℕ) (F : CSP Rel V) :
    cspValidArity arity F = true ↔ F.WellFormed arity := by
  simp [cspValidArity, CSP.WellFormed]

/-- Given a peeling sequence `A_0 ⊇ A_1 ⊇ ... ⊇ A_m = ∅`, assign each variable `v ∈ vs` the
unique round `t < m` at which `v` leaves `A_t`. -/
theorem exists_peel_rank {vs : List ℕ} (A : ℕ → List Bool)
    (h0 : ∀ v ∈ vs, maskIn vs (A 0) v = true)
    (hdec : ∀ t v, v ∈ vs → maskIn vs (A (t + 1)) v = true → maskIn vs (A t) v = true)
    (hm : ∀ v ∈ vs, maskIn vs (A vs.length) v = false) :
    ∃ rk : ℕ → ℕ,
      (∀ v ∈ vs, rk v < vs.length ∧ maskIn vs (A (rk v)) v = true ∧
        maskIn vs (A (rk v + 1)) v = false) ∧
      (∀ t v, v ∈ vs → (rk v < t ↔ maskIn vs (A t) v = false)) := by
  classical
  have hmono : ∀ {s t v}, v ∈ vs → s ≤ t →
      maskIn vs (A t) v = true → maskIn vs (A s) v = true := by
    intro s t v hv hst
    induction hst with
    | refl => exact id
    | step _ ih => intro h; exact ih (hdec _ v hv h)
  have hex : ∀ v ∈ vs, ∃ t < vs.length,
      maskIn vs (A t) v = true ∧ maskIn vs (A (t + 1)) v = false := by
    intro v hv
    have hP : ∃ n, maskIn vs (A n) v = false := ⟨vs.length, hm v hv⟩
    let k := Nat.find hP
    have hk_false : maskIn vs (A k) v = false := Nat.find_spec hP
    have hk_le : k ≤ vs.length := Nat.find_min' hP (hm v hv)
    have hk_pos : 0 < k := by
      by_contra h0k
      have heq : k = 0 := by omega
      rw [heq] at hk_false
      exact Bool.false_ne_true (hk_false.symm.trans (h0 v hv))
    refine ⟨k - 1, by omega, ?_, by rwa [Nat.sub_add_cancel hk_pos]⟩
    have hnot : maskIn vs (A (k - 1)) v ≠ false := Nat.find_min hP (by omega)
    exact Bool.eq_true_of_not_eq_false hnot
  let rk (v : ℕ) : ℕ := if hv : v ∈ vs then (hex v hv).choose else 0
  refine ⟨rk, fun v hv => by simp only [rk, hv, ↓reduceDIte]; exact (hex v hv).choose_spec,
    fun t v hv => ?_⟩
  have hrk : rk v < vs.length ∧ maskIn vs (A (rk v)) v = true ∧
      maskIn vs (A (rk v + 1)) v = false := by
    simp only [rk, hv, ↓reduceDIte]; exact (hex v hv).choose_spec
  constructor
  · intro hlt
    by_contra hne
    have ht : maskIn vs (A t) v = true := Bool.eq_true_of_not_eq_false hne
    have h1 := hmono hv (Nat.succ_le_of_lt hlt) ht
    exact Bool.false_ne_true (hrk.2.2.symm.trans h1)
  · intro hfalse
    by_contra hge
    have hle : t ≤ rk v := not_lt.mp hge
    have ht := hmono hv hle hrk.2.1
    exact Bool.false_ne_true (hfalse.symm.trans ht)

end MaskHelpers

section OpMinTractable

/-- **Polynomial-time tractability for `opMin`-preserved temporal CSPs.**
If `(L, ℚ)` is a finite-signature temporal structure preserved by `opMin`, then
`StructureCSP L ℚ` lies in `Computability.InP (encCSP enc encNat)`. -/
theorem structureCSP_mem_P_of_opMin (L : Language.{0, 0}) [L.IsRelational] [Finite (AtomSym L)]
    [L.Structure ℚ] [htemp : IsTemporalStructure L] (enc : AtomSym L ↪ List Bool)
    (hmin : IsStructurePolymorphism L opMin) :
    InP (encCSP enc encNat) (StructureCSP L ℚ) := by
  classical
  have hcl_ex : ∀ (k : ℕ) (r : L.Relations (k + 1)),
      ∃ cs : List (MinClause (k + 1)),
        {x : Fin (k + 1) → ℚ | Structure.RelMap r x} = {x | ∀ c ∈ cs, c.Eval x} := fun k r =>
    (isPolymorphism_opMin_iff_minClauses _).mp
      ⟨htemp.definable_rel r, (isStructurePolymorphism_iff_forall_rel.mp hmin) r⟩
  choose minClausesOf hminClausesOf using hcl_ex
  let checkStatic (c : Constraint (AtomSym L) ℕ) : Bool :=
    match c.rel with
    | .falsum => false
    | .eq => true
    | .rel 0 r => decide (Structure.RelMap r (Fin.elim0 : Fin 0 → ℚ))
    | .rel (_ + 1) _ => true
  let allows (vs : List ℕ) (active S : List Bool) (v : ℕ)
      (c : Constraint (AtomSym L) ℕ) : Bool :=
    match c.rel with
    | .falsum => false
    | .eq =>
      let a := c.scope.getD 0 0
      let b := c.scope.getD 1 0
      (!(a == v) || (!maskIn vs active b || maskIn vs S b)) &&
      (!(b == v) || (!maskIn vs active a || maskIn vs S a))
    | .rel 0 _ => true
    | .rel (k + 1) r =>
      (minClausesOf k r).all fun cl =>
        !(c.scope.getD cl.head.val 0 == v) ||
        (cl.geVars.any fun y =>
          !maskIn vs active (c.scope.getD y.val 0) || maskIn vs S (c.scope.getD y.val 0)) ||
        (cl.gtVars.any fun z => !maskIn vs active (c.scope.getD z.val 0))
  let refineStep (p : CSP (AtomSym L) ℕ × List Bool) (S : List Bool) : List Bool :=
    p.1.vars.map fun v => maskIn p.1.vars S v && p.1.all (allows p.1.vars p.2 S v)
  let freeSet (F : CSP (AtomSym L) ℕ) (active : List Bool) : List Bool :=
    (refineStep (F, active))^[F.vars.length] active
  let peelStep (F : CSP (AtomSym L) ℕ) (active : List Bool) : List Bool :=
    let S := freeSet F active
    F.vars.map fun v => maskIn F.vars active v && !maskIn F.vars S v
  let initActive (F : CSP (AtomSym L) ℕ) : List Bool := F.vars.map fun _ => true
  let dec (F : CSP (AtomSym L) ℕ) : Bool :=
    cspValidArity atomArity F && F.all checkStatic &&
      !((peelStep F)^[F.vars.length] (initActive F)).any id
  -- Polynomial-time computability of `dec`.
  have hdec_poly : ComputableInPolyTime (encCSP enc encNat) encodeBool dec := by
    let encF := encCSP enc encNat
    let encC := encConstraint enc encNat
    let c₀ : Constraint (AtomSym L) ℕ := ⟨.falsum, []⟩
    have hbrNatList : HasCslibEncoding encodeBinaryNatList (encList encNat) :=
      HasCslibEncoding.of_framedList fun xs => by
        simpa only [encNat_apply] using encodeBinaryNatList_def xs
    have hbrC : HasCslibEncoding (fun xs : CSP (AtomSym L) ℕ =>
        encodeFramedBoolLists (xs.map encC)) encF :=
      HasCslibEncoding.of_framedList fun xs => by
        rw [encodeFramedBoolLists_def, List.flatMap_map]
    have hF_framed : ComputableInPolyTime encF encodeFramedBoolLists
        (fun F : CSP (AtomSym L) ℕ => F.map encC) :=
      computableInPolyTime_of_encode_eq hbrC.of_cslib fun _ => rfl
    have hF_len : ComputableInPolyTime encF unaryUnit
        (List.length : CSP (AtomSym L) ℕ → ℕ) :=
      (hF_framed.comp computableInPolyTime_framedBoolLists_length).of_eq fun F => by simp
    have hF_getD : ComputableInPolyTime (encodeProdList encF unaryUnit) encC
        (fun p : CSP (AtomSym L) ℕ × ℕ => p.1.getD p.2 c₀) :=
      computableInPolyTime_of_encode_eq
        (ComputableInPolyTime.ite (plt psnd (pfst.comp hF_len))
          (((pfst.comp hF_framed).prodMk psnd).comp computableInPolyTime_framedBoolLists_getD)
          (pconst (encC c₀))) fun ⟨F, i⟩ => by
        dsimp only [Function.comp_apply, id_eq]
        by_cases h : i < F.length <;> simp [h, List.getD_eq_getElem?_getD]
    have hC_rel : ComputableInPolyTime encC enc (fun c : Constraint (AtomSym L) ℕ => c.rel) :=
      computableInPolyTime_reencode_along
        ((instHasCslibEncodingProd (ea := fun a => enc a)
          (eb := fun b => encList encNat b)).of_cslib.comp pfst)
        (fun c : Constraint (AtomSym L) ℕ => (c.rel, c.scope))
        (fun c => encConstraint_apply enc encNat c) (fun _ => rfl)
    have hC_scope : ComputableInPolyTime encC encodeBinaryNatList
        (fun c : Constraint (AtomSym L) ℕ => c.scope) :=
      (computableInPolyTime_reencode_along
        ((instHasCslibEncodingProd (ea := fun a => enc a)
          (eb := fun b => encList encNat b)).of_cslib.comp psnd)
        (fun c : Constraint (AtomSym L) ℕ => (c.rel, c.scope))
        (fun c => encConstraint_apply enc encNat c)
        (fun _ => rfl)).comp hbrNatList.of_cslib
    have hF_all : ∀ {γ αΓ : Type} [Finite αΓ] {ea : γ → List αΓ}
        {f : γ → CSP (AtomSym L) ℕ} {p : γ × Constraint (AtomSym L) ℕ → Bool},
        ComputableInPolyTime ea encF f →
        ComputableInPolyTime (encodeProdList ea encC) encodeBool p →
        ComputableInPolyTime ea encodeBool (fun x => (f x).all fun c => p (x, c)) := by
      intro γ αΓ _ ea f p hf hp
      have hBody : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
          (fun q : γ × ℕ => p (q.1, (f q.1).getD q.2 c₀)) :=
        (pfst.prodMk (((pfst.comp hf).prodMk psnd).comp hF_getD)).comp hp
      exact ((hf.comp hF_len).forall_lt hBody).of_eq fun x => by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_range]
        constructor
        · intro h c hc
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          have hi' := h i hi; rwa [List.getD_eq_getElem _ _ hi] at hi'
        · intro h i hi; rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
    have hvars : ComputableInPolyTime encF encodeBinaryNatList
        (CSP.vars : CSP (AtomSym L) ℕ → List ℕ) :=
      (computableInPolyTime_cspVars enc).comp hbrNatList.of_cslib
    have hlen : ComputableInPolyTime encF unaryUnit
        (fun F : CSP (AtomSym L) ℕ => F.vars.length) :=
      hvars.comp computableInPolyTime_binaryNatList_length
    have hvalid : ComputableInPolyTime encF encodeBool (cspValidArity atomArity) := by
      have hp : ComputableInPolyTime (encodeProdList encF encC) encodeBool
          (fun q : CSP (AtomSym L) ℕ × Constraint (AtomSym L) ℕ =>
            decide (q.2.scope.length = atomArity q.2.rel)) := by
        have hscLen : ComputableInPolyTime (encodeProdList encF encC) unaryUnit
            (fun q : CSP (AtomSym L) ℕ × Constraint (AtomSym L) ℕ => q.2.scope.length) :=
          (psnd.comp hC_scope).comp computableInPolyTime_binaryNatList_length
        have harity : ComputableInPolyTime (encodeProdList encF encC) unaryUnit
            (fun q : CSP (AtomSym L) ℕ × Constraint (AtomSym L) ℕ => atomArity q.2.rel) :=
          computableInPolyTime_finiteCases (psnd (ea := encF).comp hC_rel)
            (fun (s : AtomSym L) (_ : CSP (AtomSym L) ℕ × Constraint (AtomSym L) ℕ) => atomArity s)
            0 fun s => pconst (atomArity s)
        exact peq hscLen harity
      exact (hF_all (computableInPolyTime_id encF) hp).of_eq fun _ => rfl
    have hcheckStatic : ComputableInPolyTime encF encodeBool
        (fun F : CSP (AtomSym L) ℕ => F.all checkStatic) := by
      have hp : ComputableInPolyTime (encodeProdList encF encC) encodeBool
          (fun q : CSP (AtomSym L) ℕ × Constraint (AtomSym L) ℕ => checkStatic q.2) :=
        (computableInPolyTime_finiteCases (psnd (ea := encF).comp hC_rel)
          (fun (s : AtomSym L) (_ : CSP (AtomSym L) ℕ × Constraint (AtomSym L) ℕ) =>
            match s with
            | .falsum => false
            | .eq => true
            | .rel 0 r => decide (Structure.RelMap r (Fin.elim0 : Fin 0 → ℚ))
            | .rel (_ + 1) _ => true) false
          (fun s => by
            cases s with
            | falsum => exact pconst false
            | eq => exact pconst true
            | rel k r =>
              cases k with
              | zero => exact pconst _
              | succ k => exact pconst true)).of_eq fun _ => rfl
      exact (hF_all (computableInPolyTime_id encF) hp).of_eq fun _ => rfl
    let encFA := encodeProdList encF (id : List Bool → List Bool)
    let encFAS := encodeProdList encFA (id : List Bool → List Bool)
    let encFASV := encodeProdList encFAS encodeBinaryNat
    have hrefine_poly : ComputableInPolyTime encFAS (id : List Bool → List Bool)
        (fun q : (CSP (AtomSym L) ℕ × List Bool) × List Bool => refineStep q.1 q.2) := by
      have hF_fas : ComputableInPolyTime encFAS encF (fun q => q.1.1) := pfst.comp pfst
      have hA_fas : ComputableInPolyTime encFAS (id : List Bool → List Bool) (fun q => q.1.2) :=
        pfst.comp psnd
      have hS_fas : ComputableInPolyTime encFAS (id : List Bool → List Bool) (fun q => q.2) := psnd
      have hvs_fas : ComputableInPolyTime encFAS encodeBinaryNatList (fun q => q.1.1.vars) :=
        hF_fas.comp hvars
      refine computableInPolyTime_bitsMapBinNat hvs_fas ?_
      have hbase_v : ComputableInPolyTime encFASV encFAS Prod.fst := pfst
      have hF_v : ComputableInPolyTime encFASV encF (fun p => p.1.1.1) := hbase_v.comp hF_fas
      have hA_v : ComputableInPolyTime encFASV (id : List Bool → List Bool) (fun p => p.1.1.2) :=
        hbase_v.comp hA_fas
      have hS_v : ComputableInPolyTime encFASV (id : List Bool → List Bool) (fun p => p.1.2) :=
        hbase_v.comp hS_fas
      have hv_v : ComputableInPolyTime encFASV encodeBinaryNat (fun p => p.2) := psnd
      have hvs_v : ComputableInPolyTime encFASV encodeBinaryNatList (fun p => p.1.1.1.vars) :=
        hF_v.comp hvars
      have hinS := computableInPolyTime_maskIn hvs_v hS_v hv_v
      have hallC : ComputableInPolyTime encFASV encodeBool
          (fun p : ((CSP (AtomSym L) ℕ × List Bool) × List Bool) × ℕ =>
            p.1.1.1.all (allows p.1.1.1.vars p.1.1.2 p.1.2 p.2)) := by
        refine hF_all hF_v (p := fun q => allows q.1.1.1.1.vars q.1.1.1.2 q.1.1.2 q.1.2 q.2) ?_
        have hbase_c : ComputableInPolyTime (encodeProdList encFASV encC) encFASV Prod.fst := pfst
        have hc_c : ComputableInPolyTime (encodeProdList encFASV encC) encC Prod.snd := psnd
        have hvs_c : ComputableInPolyTime (encodeProdList encFASV encC) encodeBinaryNatList
            (fun q => q.1.1.1.1.vars) := hbase_c.comp hvs_v
        have hA_c : ComputableInPolyTime (encodeProdList encFASV encC) (id : List Bool → List Bool)
            (fun q => q.1.1.1.2) := hbase_c.comp hA_v
        have hS_c : ComputableInPolyTime (encodeProdList encFASV encC) (id : List Bool → List Bool)
            (fun q => q.1.1.2) := hbase_c.comp hS_v
        have hv_c : ComputableInPolyTime (encodeProdList encFASV encC) encodeBinaryNat
            (fun q => q.1.2) := hbase_c.comp hv_v
        have htag : ComputableInPolyTime (encodeProdList encFASV encC) enc
            (fun q => q.2.rel) := hc_c.comp hC_rel
        have hsc : ComputableInPolyTime (encodeProdList encFASV encC) encodeBinaryNatList
            (fun q => q.2.scope) := hc_c.comp hC_scope
        have hget (i : ℕ) := (hsc.prodMk (pconst i)).comp computableInPolyTime_binaryNatList_getD
        have hinA (i : ℕ) := computableInPolyTime_maskIn hvs_c hA_c (hget i)
        have hinSc (i : ℕ) := computableInPolyTime_maskIn hvs_c hS_c (hget i)
        have hbeq (i : ℕ) : ComputableInPolyTime (encodeProdList encFASV encC) encodeBool
            (fun q => q.2.scope.getD i 0 == q.1.2) :=
          (((hget i).prodMk hv_c).comp computableInPolyTime_binaryNat_eq).of_eq fun q => by
            apply Bool.eq_iff_iff.mpr; simp
        refine (computableInPolyTime_finiteCases htag
          (fun (s : AtomSym L)
            (q : (((CSP (AtomSym L) ℕ × List Bool) × List Bool) × ℕ) ×
              Constraint (AtomSym L) ℕ) =>
            match s with
            | .falsum => false
            | .eq =>
              let a := q.2.scope.getD 0 0
              let b := q.2.scope.getD 1 0
              (!(a == q.1.2) || (!maskIn q.1.1.1.1.vars q.1.1.1.2 b ||
                  maskIn q.1.1.1.1.vars q.1.1.2 b)) &&
              (!(b == q.1.2) || (!maskIn q.1.1.1.1.vars q.1.1.1.2 a ||
                  maskIn q.1.1.1.1.vars q.1.1.2 a))
            | .rel 0 _ => true
            | .rel (k + 1) r =>
              (minClausesOf k r).all fun cl =>
                !(q.2.scope.getD cl.head.val 0 == q.1.2) ||
                (cl.geVars.any fun y =>
                  !maskIn q.1.1.1.1.vars q.1.1.1.2 (q.2.scope.getD y.val 0) ||
                    maskIn q.1.1.1.1.vars q.1.1.2 (q.2.scope.getD y.val 0)) ||
                (cl.gtVars.any fun z =>
                  !maskIn q.1.1.1.1.vars q.1.1.1.2 (q.2.scope.getD z.val 0))) false
          (fun s => by
            cases s with
            | falsum => exact pconst false
            | eq =>
              have h1 := (hbeq 0).not.or ((hinA 1).not.or (hinSc 1))
              have h2 := (hbeq 1).not.or ((hinA 0).not.or (hinSc 0))
              exact h1.and h2
            | rel k r =>
              cases k with
              | zero => exact pconst true
              | succ k =>
                refine computableInPolyTime_allConst (minClausesOf k r) fun cl _ => ?_
                have hhd := (hbeq cl.head.val).not
                have hge := computableInPolyTime_anyConst cl.geVars fun y _ =>
                  (hinA y.val).not.or (hinSc y.val)
                have hgt := computableInPolyTime_anyConst cl.gtVars fun z _ => (hinA z.val).not
                exact (hhd.or hge).or hgt)).of_eq fun _ => rfl
      exact hinS.and hallC
    have hfree_poly : ComputableInPolyTime encFA (id : List Bool → List Bool)
        (fun p : CSP (AtomSym L) ℕ × List Bool => freeSet p.1 p.2) := by
      let stepRaw : ((CSP (AtomSym L) ℕ × List Bool) × ℕ) × List Bool → List Bool :=
        fun q => refineStep q.1.1 q.2
      have hinv : ∀ p j, iterUnary stepRaw Prod.snd p j = (refineStep p)^[j] p.2 := fun p j => by
        induction j with
        | zero => simp [iterUnary_zero]
        | succ j ih => rw [iterUnary_succ, Function.iterate_succ_apply', ih]
      have hstep : ComputableInPolyTime
          (encodeProdList (encodeProdList encFA unaryUnit) (id : List Bool → List Bool))
          (id : List Bool → List Bool) stepRaw :=
        ((pfst.comp pfst).prodMk psnd).comp hrefine_poly
      have hiter := (pfst.comp hlen).iterate_unary psnd hstep Polynomial.X fun p j _ => by
        rw [hinv p j, Polynomial.eval_X]
        have hlenFA : (encodeProdList (⇑encF) (id : List Bool → List Bool) p).length =
            (encF p.1).length + p.2.length := by simp
        cases j with
        | zero => simp
        | succ j =>
          rw [Function.iterate_succ_apply']
          have h1 : (refineStep p ((refineStep p)^[j] p.2)).length = p.1.vars.length := by
            simp [refineStep]
          have h2 : p.1.vars.length ≤ (encF p.1).length := length_cspVars_le_length_encCSP enc p.1
          omega
      exact hiter.of_eq fun p => hinv p p.1.vars.length
    have hpeel_poly : ComputableInPolyTime encFA (id : List Bool → List Bool)
        (fun p : CSP (AtomSym L) ℕ × List Bool => peelStep p.1 p.2) := by
      have hF_fa : ComputableInPolyTime encFA encF Prod.fst := pfst
      have hA_fa : ComputableInPolyTime encFA (id : List Bool → List Bool) Prod.snd := psnd
      have hvs_fa : ComputableInPolyTime encFA encodeBinaryNatList (fun p => p.1.vars) :=
        hF_fa.comp hvars
      refine computableInPolyTime_bitsMapBinNat hvs_fa ?_
      have hbase : ComputableInPolyTime (encodeProdList encFA encodeBinaryNat) encFA Prod.fst :=
        pfst
      have hv : ComputableInPolyTime (encodeProdList encFA encodeBinaryNat) encodeBinaryNat
          Prod.snd := psnd
      have hvs : ComputableInPolyTime (encodeProdList encFA encodeBinaryNat) encodeBinaryNatList
          (fun q => q.1.1.vars) := hbase.comp hvs_fa
      have hA : ComputableInPolyTime (encodeProdList encFA encodeBinaryNat)
          (id : List Bool → List Bool) (fun q => q.1.2) := hbase.comp hA_fa
      have hS : ComputableInPolyTime (encodeProdList encFA encodeBinaryNat)
          (id : List Bool → List Bool) (fun q => freeSet q.1.1 q.1.2) := hbase.comp hfree_poly
      have hinA := computableInPolyTime_maskIn hvs hA hv
      have hinS := computableInPolyTime_maskIn hvs hS hv
      exact hinA.and hinS.not
    have hinit_poly : ComputableInPolyTime encF (id : List Bool → List Bool) initActive :=
      computableInPolyTime_bitsMapBinNat hvars (pconst true)
    have hfinal_poly : ComputableInPolyTime encF (id : List Bool → List Bool)
        (fun F : CSP (AtomSym L) ℕ => (peelStep F)^[F.vars.length] (initActive F)) := by
      let stepRaw : (CSP (AtomSym L) ℕ × ℕ) × List Bool → List Bool :=
        fun q => peelStep q.1.1 q.2
      have hinv : ∀ F j, iterUnary stepRaw initActive F j =
          (peelStep F)^[j] (initActive F) := fun F j => by
        induction j with
        | zero => simp [iterUnary_zero]
        | succ j ih => rw [iterUnary_succ, Function.iterate_succ_apply', ih]
      have hstep : ComputableInPolyTime
          (encodeProdList (encodeProdList encF unaryUnit) (id : List Bool → List Bool))
          (id : List Bool → List Bool) stepRaw :=
        ((pfst.comp pfst).prodMk psnd).comp hpeel_poly
      have hiter := hlen.iterate_unary hinit_poly hstep Polynomial.X fun F j _ => by
        rw [hinv F j, Polynomial.eval_X]
        have hlen_j : ((peelStep F)^[j] (initActive F)).length = F.vars.length := by
          cases j with
          | zero => simp [initActive]
          | succ j => rw [Function.iterate_succ_apply']; simp [peelStep]
        rw [hlen_j]
        exact length_cspVars_le_length_encCSP enc F
      exact hiter.of_eq fun F => hinv F F.vars.length
    exact (hvalid.and hcheckStatic).and (computableInPolyTime_bitsAnyId hfinal_poly).not
  -- Correctness of `dec`.
  refine inP_iff.mpr ⟨dec, fun F => Iff.symm ?_, hdec_poly⟩
  simp only [dec, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    cspValidArity_eq_true_iff]
  let A (t : ℕ) : List Bool := (peelStep F)^[t] (initActive F)
  have hA_map : ∀ t, ∃ P, A t = F.vars.map P := fun t => by
    cases t with
    | zero => exact ⟨fun _ => true, rfl⟩
    | succ t =>
      rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _]
      exact ⟨_, rfl⟩
  have hS_fixed : ∀ t, refineStep (F, A t) (freeSet F (A t)) = freeSet F (A t) := fun t => by
    refine mask_fixed_of_decreasing (refineStep (F, A t)) (A t) (hA_map t) (fun _ => ⟨_, rfl⟩) ?_
    intro M ⟨PM, hM⟩ v hv
    rw [mem_maskSet_iff] at hv ⊢
    rcases hv with ⟨hvF, hstep⟩
    rw [maskIn_map _ hvF, Bool.and_eq_true] at hstep
    exact ⟨hvF, hstep.1⟩
  have hS_sub : ∀ t v, v ∈ F.vars → maskIn F.vars (freeSet F (A t)) v = true →
      maskIn F.vars (A t) v = true := by
    intro t v hv
    suffices ∀ j, maskIn F.vars ((refineStep (F, A t))^[j] (A t)) v = true →
        maskIn F.vars (A t) v = true from this F.vars.length
    intro j
    induction j with
    | zero => exact id
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      intro h
      rw [maskIn_map _ hv, Bool.and_eq_true] at h
      exact ih h.1
  constructor
  · rintro ⟨⟨hWF, hstat⟩, hdone⟩
    refine ⟨hWF, ?_⟩
    have hm_false : ∀ v ∈ F.vars, maskIn F.vars (A F.vars.length) v = false := by
      intro v hv
      obtain ⟨P, hP⟩ := hA_map F.vars.length
      by_contra hne
      have htrue : maskIn F.vars (A F.vars.length) v = true := Bool.eq_true_of_not_eq_false hne
      have hany : (A F.vars.length).any id = true := by
        rw [hP, any_id_eq_true_iff_maskSet_nonempty]
        exact ⟨v, mem_maskSet_iff.mpr ⟨hv, hP ▸ htrue⟩⟩
      exact Bool.false_ne_true (hdone.symm.trans hany)
    obtain ⟨rk, hrk_spec, hrk_lt⟩ := exists_peel_rank A
      (fun v hv => maskIn_map (fun _ => true) hv)
      (fun t v hv h => by
        rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _,
          maskIn_map _ hv, Bool.and_eq_true] at h
        exact h.1)
      hm_false
    refine ⟨fun v => (rk v : ℚ), fun c hc => ?_⟩
    have hsc_mem : ∀ i (hi : i < c.scope.length), c.scope[i]'hi ∈ F.vars := fun i hi =>
      List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi⟩
    have hgetD : ∀ i (hi : i < c.scope.length), c.scope.getD i 0 = c.scope[i]'hi := fun i hi => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hmem_S : ∀ v ∈ F.vars, maskIn F.vars (freeSet F (A (rk v))) v = true := by
      intro v hv
      obtain ⟨_, hAt, hAt1⟩ := hrk_spec v hv
      rw [show A (rk v + 1) = peelStep F (A (rk v)) from Function.iterate_succ_apply' _ _ _,
        maskIn_map _ hv, hAt, Bool.true_and, Bool.not_eq_false'] at hAt1
      exact hAt1
    have hallows : ∀ v ∈ F.vars, allows F.vars (A (rk v)) (freeSet F (A (rk v))) v c = true := by
      intro v hv
      have hS := hmem_S v hv
      rw [← hS_fixed (rk v), maskIn_map _ hv, Bool.and_eq_true, List.all_eq_true] at hS
      exact hS.2 c hc
    have hle_of_allow : ∀ {u w : ℕ}, u ∈ F.vars → w ∈ F.vars →
        (!maskIn F.vars (A (rk u)) w || maskIn F.vars (freeSet F (A (rk u))) w) = true →
        (rk w : ℚ) ≤ (rk u : ℚ) := by
      intro u w _ hw h
      rw [Nat.cast_le]
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h with hnotA | hS
      · exact Nat.le_of_lt ((hrk_lt (rk u) w hw).mpr hnotA)
      · have hAw := hS_sub (rk u) w hw hS
        have hnotlt : ¬(rk w < rk u) := fun hlt =>
          Bool.false_ne_true (((hrk_lt (rk u) w hw).mp hlt).symm.trans hAw)
        have hAw1 : maskIn F.vars (A (rk u + 1)) w = false := by
          rw [show A (rk u + 1) = peelStep F (A (rk u)) from Function.iterate_succ_apply' _ _ _,
            maskIn_map _ hw, hS, Bool.not_true, Bool.and_false]
        have hlt1 : rk w < rk u + 1 := (hrk_lt (rk u + 1) w hw).mpr hAw1
        omega
    cases hr : c.rel with
    | falsum =>
      have hst := hstat c hc
      simp [checkStatic, hr] at hst
    | eq =>
      have hlen : c.scope.length = 2 := by simpa [hr] using hWF c hc
      have h0 : 0 < c.scope.length := by omega
      have h1 : 1 < c.scope.length := by omega
      have hv0 := hsc_mem 0 h0
      have hv1 := hsc_mem 1 h1
      rw [constraintHolds_of_rel_eq hr]
      refine ⟨hlen, le_antisymm ?_ ?_⟩
      · have ha1 := hallows _ hv1
        simp only [allows, hr, hgetD 0 h0, hgetD 1 h1, beq_self_eq_true, Bool.not_true,
          Bool.false_or, Bool.and_eq_true] at ha1
        exact hle_of_allow hv1 hv0 ha1.2
      · have ha0 := hallows _ hv0
        simp only [allows, hr, hgetD 0 h0, hgetD 1 h1, beq_self_eq_true, Bool.not_true,
          Bool.false_or, Bool.and_eq_true] at ha0
        exact hle_of_allow hv0 hv1 ha0.1
    | rel k r =>
      have hlen : c.scope.length = k := by simpa [hr] using hWF c hc
      rw [constraintHolds_of_rel_rel hr]
      refine ⟨hlen, ?_⟩
      cases k with
      | zero =>
        have hst := hstat c hc
        simp only [checkStatic, hr, decide_eq_true_eq] at hst
        have heq :
            (fun i : Fin 0 => (rk (c.scope[i.val]'(hlen.symm ▸ i.isLt)) : ℚ)) = Fin.elim0 := by
          ext i; exact Fin.elim0 i
        exact heq ▸ hst
      | succ k =>
        change (fun i : Fin (k + 1) => (rk (c.scope[i.val]'(hlen.symm ▸ i.isLt)) : ℚ)) ∈
          {x | Structure.RelMap r x}
        rw [hminClausesOf k r]
        intro cl hcl
        let x := c.scope[cl.head.val]'(hlen.symm ▸ cl.head.isLt)
        have hvx : x ∈ F.vars := hsc_mem cl.head.val (hlen.symm ▸ cl.head.isLt)
        have hax := hallows x hvx
        simp only [allows, hr, List.all_eq_true] at hax
        have hcl_ok := hax cl hcl
        rw [hgetD cl.head.val (hlen.symm ▸ cl.head.isLt)] at hcl_ok
        simp only [x, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
          List.any_eq_true] at hcl_ok
        rcases hcl_ok with ⟨y, hy, hyok⟩ | ⟨z, hz, hzok⟩
        · rw [hgetD y.val (hlen.symm ▸ y.isLt)] at hyok
          exact Or.inl ⟨y, hy,
            hle_of_allow hvx (hsc_mem y.val (hlen.symm ▸ y.isLt)) ((Bool.or_eq_true _ _).mpr hyok)⟩
        · rw [hgetD z.val (hlen.symm ▸ z.isLt), Bool.not_eq_true'] at hzok
          refine Or.inr ⟨z, hz, ?_⟩
          rw [Nat.cast_lt]
          exact (hrk_lt (rk x) _ (hsc_mem z.val (hlen.symm ▸ z.isLt))).mpr hzok
  · rintro ⟨hWF, σ, hσ⟩
    refine ⟨⟨hWF, fun c hc => ?_⟩, ?_⟩
    · have hsat := hσ c hc
      cases hr : c.rel with
      | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
      | eq => simp [checkStatic, hr]
      | rel k r =>
        cases k with
        | zero =>
          obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
          have heq : (fun i : Fin 0 => σ (c.scope[i.val]'(hlen.symm ▸ i.isLt))) = Fin.elim0 := by
            ext i; exact Fin.elim0 i
          simp only [checkStatic, hr, decide_eq_true_eq]
          exact heq ▸ hrel
        | succ k => simp [checkStatic, hr]
    · -- Completeness: on every active set `A t`, `argmin_{A t}(σ) ⊆ freeSet F (A t)`.
      have hargmin_sub : ∀ (t : ℕ) (v₀ : ℕ), v₀ ∈ maskSet F.vars (A t) →
          (∀ w ∈ maskSet F.vars (A t), σ v₀ ≤ σ w) →
          ∀ j, ∀ x ∈ maskSet F.vars (A t), σ x = σ v₀ →
            maskIn F.vars ((refineStep (F, A t))^[j] (A t)) x = true := by
        intro t v₀ hv₀ hmin_v₀ j
        induction j with
        | zero =>
          intro x hx _; exact (mem_maskSet_iff.mp hx).2
        | succ j ih =>
          intro x hx hσx
          rw [Function.iterate_succ_apply', maskIn_map _ (mem_maskSet_iff.mp hx).1,
            Bool.and_eq_true, List.all_eq_true]
          refine ⟨ih x hx hσx, fun c hc => ?_⟩
          have hsat := hσ c hc
          have hgetD : ∀ i (hi : i < c.scope.length), c.scope.getD i 0 = c.scope[i]'hi :=
            fun i hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          have hsc_mem : ∀ i (hi : i < c.scope.length), c.scope[i]'hi ∈ F.vars := fun i hi =>
            List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi⟩
          have hle_good : ∀ y ∈ F.vars, σ y ≤ σ x →
              (!maskIn F.vars (A t) y ||
                maskIn F.vars ((refineStep (F, A t))^[j] (A t)) y) = true := by
            intro y hy hle
            by_cases hAy : maskIn F.vars (A t) y = true
            · have hy_set : y ∈ maskSet F.vars (A t) := mem_maskSet_iff.mpr ⟨hy, hAy⟩
              have hge : σ v₀ ≤ σ y := hmin_v₀ y hy_set
              have heq : σ y = σ v₀ := le_antisymm (hle.trans hσx.le) hge
              simp [ih y hy_set heq]
            · simp [Bool.eq_false_iff.mpr hAy]
          have hlt_good : ∀ z ∈ F.vars, σ z < σ x → (!maskIn F.vars (A t) z) = true := by
            intro z hz hlt
            by_cases hAz : maskIn F.vars (A t) z = true
            · have hge : σ v₀ ≤ σ z := hmin_v₀ z (mem_maskSet_iff.mpr ⟨hz, hAz⟩)
              linarith
            · simp [Bool.eq_false_iff.mpr hAz]
          cases hr : c.rel with
          | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
          | eq =>
            obtain ⟨hlen, heq⟩ := (constraintHolds_of_rel_eq hr).mp hsat
            have h0 : 0 < c.scope.length := by omega
            have h1 : 1 < c.scope.length := by omega
            simp only [allows, hr, hgetD 0 h0, hgetD 1 h1, Bool.and_eq_true]
            constructor
            · by_cases hax : c.scope[0]'h0 = x
              · simp only [hax, beq_self_eq_true, Bool.not_true, Bool.false_or]
                exact hle_good _ (hsc_mem 1 h1) (by rw [← heq, hax])
              · simp [hax]
            · by_cases hbx : c.scope[1]'h1 = x
              · simp only [hbx, beq_self_eq_true, Bool.not_true, Bool.false_or]
                exact hle_good _ (hsc_mem 0 h0) (by rw [heq, hbx])
              · simp [hbx]
          | rel k r =>
            cases k with
            | zero => simp [allows, hr]
            | succ k =>
              obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
              have hrel' : (fun i : Fin (k + 1) => σ (c.scope[i.val]'(hlen.symm ▸ i.isLt))) ∈
                  {a | ∀ cl ∈ minClausesOf k r, cl.Eval a} := by
                rw [← hminClausesOf k r]; exact hrel
              simp only [allows, hr, List.all_eq_true]
              intro cl hcl
              rw [hgetD cl.head.val (hlen.symm ▸ cl.head.isLt)]
              by_cases hhd : c.scope[cl.head.val]'(hlen.symm ▸ cl.head.isLt) = x
              · simp only [hhd, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
                  List.any_eq_true]
                rcases hrel' cl hcl with ⟨y, hy, hle⟩ | ⟨z, hz, hlt⟩
                · left; refine ⟨y, hy, ?_⟩
                  rw [hgetD y.val (hlen.symm ▸ y.isLt)]
                  exact (Bool.or_eq_true _ _).mp (hle_good _ (hsc_mem y.val (hlen.symm ▸ y.isLt))
                    (hhd ▸ hle))
                · right; refine ⟨z, hz, ?_⟩
                  rw [hgetD z.val (hlen.symm ▸ z.isLt)]
                  exact hlt_good _ (hsc_mem z.val (hlen.symm ▸ z.isLt)) (hhd ▸ hlt)
              · simp [hhd]
      have hcard_dec : ∀ t, (maskSet F.vars (A t)).card + t ≤ F.vars.length ∨
          maskSet F.vars (A t) = ∅ := by
        intro t
        induction t with
        | zero => left; simpa using maskSet_card_le F.vars (A 0)
        | succ t ih =>
          have hsub : maskSet F.vars (A (t + 1)) ⊆ maskSet F.vars (A t) := fun v hv => by
            rw [mem_maskSet_iff] at hv ⊢
            rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _,
              maskIn_map _ hv.1, Bool.and_eq_true] at hv
            exact ⟨hv.1, hv.2.1⟩
          rcases ih with hle | hemp
          · by_cases hne : (maskSet F.vars (A t)).Nonempty
            · obtain ⟨v₀, hv₀, hmin_v₀⟩ := Finset.exists_min_image (maskSet F.vars (A t)) σ hne
              have hv₀_S : maskIn F.vars (freeSet F (A t)) v₀ = true :=
                hargmin_sub t v₀ hv₀ hmin_v₀ F.vars.length v₀ hv₀ rfl
              have hv₀_not : v₀ ∉ maskSet F.vars (A (t + 1)) := by
                intro hmem
                have h2 := (mem_maskSet_iff.mp hmem).2
                rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _,
                  maskIn_map _ (mem_maskSet_iff.mp hv₀).1, hv₀_S, Bool.not_true,
                  Bool.and_false] at h2
                exact Bool.false_ne_true h2
              have hlt : (maskSet F.vars (A (t + 1))).card < (maskSet F.vars (A t)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨hsub, fun heq => hv₀_not (heq ▸ hv₀)⟩)
              left; omega
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              right; exact Finset.subset_empty.mp (hne ▸ hsub)
          · right; exact Finset.subset_empty.mp (hemp ▸ hsub)
      have hemp_m : maskSet F.vars (A F.vars.length) = ∅ := by
        rcases hcard_dec F.vars.length with hle | hemp
        · exact Finset.card_eq_zero.mp (by omega)
        · exact hemp
      obtain ⟨P, hP⟩ := hA_map F.vars.length
      rw [Bool.eq_false_iff]
      intro hany
      change (A F.vars.length).any id = true at hany
      rw [hP, any_id_eq_true_iff_maskSet_nonempty, ← hP, hemp_m] at hany
      exact Finset.not_nonempty_empty hany

end OpMinTractable

end PaperLib.CSP
