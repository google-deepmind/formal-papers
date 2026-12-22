module

public import PaperLib.Computability.Complexity.InducedPathPacking.Defs
public import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# 3-Bounded Exact Cover by 3-Sets via Occurrence-Chain Splitting

Constructs the internal 3-bounded occurrence-slot X3C system (`coreM`, `coreN`, `degE`, `occJ`,
`occR`) from a canonical positive-universe X3C instance `I`, proves exact-cover equivalence
(`core_exactCover_iff`), and proves polynomial-time computability of the index and guard
functions (`computableInPolyTime_isCoreX3C`, `computableInPolyTime_coreM`,
`computableInPolyTime_coreN`, `computableInPolyTime_degE`, `computableInPolyTime_occJ`,
`computableInPolyTime_occR`).

## Main declarations

- `Computability.CoreX3C`, `Computability.isCoreX3C`, `Computability.isCoreX3C_eq_true_iff`
- `Computability.coreM`, `Computability.coreN`, `Computability.degE`,
  `Computability.occJ`, `Computability.occR`, `Computability.core_exactCover_iff`
- `Computability.computableInPolyTime_isCoreX3C`, `Computability.computableInPolyTime_coreM`,
  `Computability.computableInPolyTime_coreN`, `Computability.computableInPolyTime_degE`,
  `Computability.computableInPolyTime_occJ`, `Computability.computableInPolyTime_occR`

## References

* Paul Manuel, Boštjan Brešar, Sandi Klavžar, *Geodesic packing in graphs*, arXiv:2210.15325
  (2022) (source licensed under CC0 1.0).
-/

public section

namespace Computability

/-! ### Local `ArrayMachine` Combinators -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x ≤ g x)) := (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

/-! ### Occurrence-Slot Splitting and 3-Bounded X3C Equivalence -/

private def slotElem (I : ExactThreeCoverInstance) (s : ℕ) : ℕ :=
  if s % 3 = 0 then tripleA1 I (s / 3)
  else if s % 3 = 1 then tripleA2 I (s / 3) else tripleA3 I (s / 3)

private def allEltsCovered (I : ExactThreeCoverInstance) : Bool :=
  (List.range I.numElts).all fun x ↦ (List.range I.triples.length).any fun j ↦
    decide (x = tripleA1 I j) || decide (x = tripleA2 I j) || decide (x = tripleA3 I j)

/-- Boolean guard recognizing canonical positive-universe X3C instances in which every element
appears in at least one triple. -/
def isCoreX3C (I : ExactThreeCoverInstance) : Bool :=
  decide I.IsCanonical && !(decide (I.numElts = 0)) && allEltsCovered I

/-- Propositional specification of a canonical positive-universe X3C instance whose elements are
all covered by at least one triple. -/
def CoreX3C (I : ExactThreeCoverInstance) : Prop :=
  I.IsCanonical ∧ 0 < I.numElts ∧ allEltsCovered I = true

/-- `isCoreX3C I = true` holds if and only if `CoreX3C I`. -/
@[simp]
theorem isCoreX3C_eq_true_iff (I : ExactThreeCoverInstance) :
    isCoreX3C I = true ↔ CoreX3C I := by
  simp only [isCoreX3C, CoreX3C, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, Nat.pos_iff_ne_zero, and_assoc]

/-- Every `CoreX3C` instance is canonical. -/
theorem CoreX3C.isCanonical {I : ExactThreeCoverInstance} (hI : CoreX3C I) : I.IsCanonical :=
  hI.1

private lemma slotElem_lt {I : ExactThreeCoverInstance} (hI : I.IsCanonical)
    {s : ℕ} (hs : s < 3 * I.triples.length) : slotElem I s < I.numElts := by
  have hj : s / 3 < I.triples.length := by omega
  have hwf := hI.1.2 (I.triples[s / 3]'hj) (List.getElem_mem hj)
  dsimp only [slotElem]; split_ifs
  · exact tripleA1_of_lt hj ▸ hwf.a₁_lt
  · exact tripleA2_of_lt hj ▸ hwf.a₂_lt
  · exact tripleA3_of_lt hj ▸ hwf.a₃_lt

private lemma slotElem_triple (I : ExactThreeCoverInstance) (j : ℕ) :
    slotElem I (3 * j) = tripleA1 I j ∧
    slotElem I (3 * j + 1) = tripleA2 I j ∧ slotElem I (3 * j + 2) = tripleA3 I j :=
  ⟨by simp [slotElem, show (3 * j) / 3 = j by omega, show (3 * j) % 3 = 0 by omega],
   by simp [slotElem, show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega],
   by simp [slotElem, show (3 * j + 2) / 3 = j by omega, show (3 * j + 2) % 3 = 2 by omega]⟩

private lemma slotElem_inj_same_triple {I : ExactThreeCoverInstance} (hI : I.IsCanonical)
    {j r₁ r₂ : ℕ} (hj : j < I.triples.length) (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (heq : slotElem I (3 * j + r₁) = slotElem I (3 * j + r₂)) : r₁ = r₂ := by
  have hwf := hI.1.2 (I.triples[j]'hj) (List.getElem_mem hj)
  have := hwf.1; have := hwf.2.1; have ht := slotElem_triple I j
  rcases (by omega : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2) with rfl | rfl | rfl <;>
    rcases (by omega : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2) with rfl | rfl | rfl <;>
    simp only [Nat.add_zero, ht.1, ht.2.1, ht.2.2, tripleA1_of_lt hj, tripleA2_of_lt hj,
      tripleA3_of_lt hj] at heq <;> first | rfl | omega

private lemma mem_triple_iff_exists_slot {I : ExactThreeCoverInstance} {j : ℕ}
    (hj : j < I.triples.length) (x : Fin I.numElts) :
    x ∈ (I.triples[j]'hj).toFinset I.numElts ↔ ∃ r < 3, slotElem I (3 * j + r) = x.val := by
  rw [ExactThreeCoverTriple.mem_toFinset_iff]; have ht := slotElem_triple I j
  refine ⟨fun h ↦ ?_, fun ⟨r, hr, h⟩ ↦ ?_⟩
  · rcases h with h | h | h
    · exact ⟨0, by omega, by simp [ht.1, tripleA1_of_lt hj, h]⟩
    · exact ⟨1, by omega, by simp [ht.2.1, tripleA2_of_lt hj, h]⟩
    · exact ⟨2, by omega, by simp [ht.2.2, tripleA3_of_lt hj, h]⟩
  · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
      simp only [Nat.add_zero, ht.1, ht.2.1, ht.2.2,
        tripleA1_of_lt hj, tripleA2_of_lt hj, tripleA3_of_lt hj] at h <;> tauto

private lemma CoreX3C.exists_slot_of_lt {I : ExactThreeCoverInstance} (hI : CoreX3C I)
    {x : ℕ} (hx : x < I.numElts) : ∃ s < 3 * I.triples.length, slotElem I s = x := by
  have hall := hI.2.2
  simp only [allEltsCovered, List.all_eq_true, List.mem_range, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at hall
  obtain ⟨j, hj, (h | h) | h⟩ := hall x hx <;> have ht := slotElem_triple I j
  · exact ⟨3 * j, by omega, by simp [ht.1, h]⟩
  · exact ⟨3 * j + 1, by omega, by simp [ht.2.1, h]⟩
  · exact ⟨3 * j + 2, by omega, by simp [ht.2.2, h]⟩

/-- Every element-covered X3C instance satisfies `I.numElts ≤ 3 * I.triples.length`. -/
theorem CoreX3C.numElts_le_three_mul {I : ExactThreeCoverInstance} (hI : CoreX3C I) :
    I.numElts ≤ 3 * I.triples.length := by
  classical
  let pick (x : Fin I.numElts) : Fin (3 * I.triples.length) :=
    ⟨Classical.choose (hI.exists_slot_of_lt x.isLt),
      (Classical.choose_spec (hI.exists_slot_of_lt x.isLt)).1⟩
  have hinj : Function.Injective pick := fun x y hxy ↦ Fin.ext <| by
    rw [← (Classical.choose_spec (hI.exists_slot_of_lt x.isLt)).2,
      ← (Classical.choose_spec (hI.exists_slot_of_lt y.isLt)).2]
    exact congrArg (fun z : Fin (3 * I.triples.length) ↦ slotElem I z.val) hxy
  simpa using Fintype.card_le_of_injective pick hinj

private def hasNextSlot (I : ExactThreeCoverInstance) (s : ℕ) : Bool :=
  (List.range (3 * I.triples.length)).any fun s' ↦
    decide (s < s') && decide (slotElem I s' = slotElem I s)

private def hasPrevSlot (I : ExactThreeCoverInstance) (s : ℕ) : Bool :=
  (List.range s).any fun s' ↦ decide (slotElem I s' = slotElem I s)

private def pairIdx (I : ExactThreeCoverInstance) (s : ℕ) : ℕ :=
  ((List.range s).filter (hasNextSlot I)).length

private def prevSlot (I : ExactThreeCoverInstance) (s : ℕ) : ℕ :=
  ((List.range s).filter fun k ↦
    (List.range s).any fun w ↦ decide (k < w) && decide (slotElem I w = slotElem I s)).length

private lemma hasNextSlot_eq_true_iff (I : ExactThreeCoverInstance) (s : ℕ) :
    hasNextSlot I s = true ↔
      ∃ s' < 3 * I.triples.length, s < s' ∧ slotElem I s' = slotElem I s := by
  simp only [hasNextSlot, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]

private lemma hasPrevSlot_eq_true_iff (I : ExactThreeCoverInstance) (s : ℕ) :
    hasPrevSlot I s = true ↔ ∃ s' < s, slotElem I s' = slotElem I s := by
  simp only [hasPrevSlot, List.any_eq_true, List.mem_range, decide_eq_true_eq]

private noncomputable def nextSlot (I : ExactThreeCoverInstance) (s : ℕ) : ℕ :=
  let S : Finset ℕ := (Finset.range (3 * I.triples.length)).filter fun s' ↦
    s < s' ∧ slotElem I s' = slotElem I s
  if h : S.Nonempty then S.min' h else 0

private lemma nextSlot_spec {I : ExactThreeCoverInstance} {s : ℕ} (h : hasNextSlot I s = true) :
    s < nextSlot I s ∧ nextSlot I s < 3 * I.triples.length ∧
      slotElem I (nextSlot I s) = slotElem I s ∧
      ∀ w, s < w → w < nextSlot I s → slotElem I w ≠ slotElem I s := by
  classical
  let S := (Finset.range (3 * I.triples.length)).filter fun s' ↦
    s < s' ∧ slotElem I s' = slotElem I s
  have hne : S.Nonempty := let ⟨s', hs', hlt, heq⟩ := (hasNextSlot_eq_true_iff I s).mp h
    ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs', hlt, heq⟩⟩
  have hm := Finset.mem_filter.mp (S.min'_mem hne)
  have hv : nextSlot I s = S.min' hne := by dsimp only [nextSlot]; rw [dite_eq_left hne]
  refine ⟨hv ▸ hm.2.1, hv ▸ Finset.mem_range.mp hm.1, hv ▸ hm.2.2, fun w hsw hwn heqw ↦ ?_⟩
  have := S.min'_le w (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (hwn.trans (hv ▸ Finset.mem_range.mp hm.1)), hsw, heqw⟩); omega

private lemma prevSlot_spec {I : ExactThreeCoverInstance} {s : ℕ} (h : hasPrevSlot I s = true) :
    prevSlot I s < s ∧ slotElem I (prevSlot I s) = slotElem I s ∧
      ∀ w, prevSlot I s < w → w < s → slotElem I w ≠ slotElem I s := by
  classical
  let S := (Finset.range s).filter fun w ↦ slotElem I w = slotElem I s
  have hne : S.Nonempty := let ⟨w, hw, heq⟩ := (hasPrevSlot_eq_true_iff I s).mp h
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw, heq⟩⟩
  let p := S.max' hne; have hm := Finset.mem_filter.mp (S.max'_mem hne)
  have hps : p < s := Finset.mem_range.mp hm.1
  have hfilt : ((List.range s).filter fun k ↦ (List.range s).any fun w ↦
      decide (k < w) && decide (slotElem I w = slotElem I s)).toFinset = Finset.range p := by
    ext k; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Finset.mem_range]
    exact ⟨fun ⟨_, w, hws, hkw, heqw⟩ ↦ hkw.trans_le
        (S.le_max' w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hws, heqw⟩)),
      fun hkp ↦ ⟨hkp.trans hps, p, hps, hkp, hm.2⟩⟩
  have hp : prevSlot I s = p := by
    rw [prevSlot, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), hfilt,
      Finset.card_range]
  refine ⟨hp ▸ hps, hp ▸ hm.2, fun w hpw hws heqw ↦ ?_⟩
  have := S.le_max' w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hws, heqw⟩); omega

private lemma prevSlot_nextSlot {I : ExactThreeCoverInstance} {s : ℕ}
    (h : hasNextSlot I s = true) :
    hasPrevSlot I (nextSlot I s) = true ∧ prevSlot I (nextSlot I s) = s := by
  obtain ⟨hlt, _, heq, hgap⟩ := nextSlot_spec h
  have hp : hasPrevSlot I (nextSlot I s) = true :=
    (hasPrevSlot_eq_true_iff I _).mpr ⟨s, hlt, heq.symm⟩
  obtain ⟨hplt, hpeq, hpgap⟩ := prevSlot_spec hp; refine ⟨hp, ?_⟩
  rcases Nat.lt_trichotomy (prevSlot I (nextSlot I s)) s with h1 | h1 | h1
  · exact (hpgap s h1 hlt heq.symm).elim
  · exact h1
  · exact (hgap _ h1 hplt (hpeq.trans heq)).elim

private lemma nextSlot_prevSlot {I : ExactThreeCoverInstance} {s : ℕ}
    (hs : s < 3 * I.triples.length) (h : hasPrevSlot I s = true) :
    hasNextSlot I (prevSlot I s) = true ∧ nextSlot I (prevSlot I s) = s := by
  obtain ⟨hlt, heq, hgap⟩ := prevSlot_spec h
  have hn : hasNextSlot I (prevSlot I s) = true :=
    (hasNextSlot_eq_true_iff I _).mpr ⟨s, hs, hlt, heq.symm⟩
  obtain ⟨hnlt, _, hneq, hngap⟩ := nextSlot_spec hn; refine ⟨hn, ?_⟩
  rcases Nat.lt_trichotomy (nextSlot I (prevSlot I s)) s with h1 | h1 | h1
  · exact (hgap _ hnlt h1 (hneq.trans heq)).elim
  · exact h1
  · exact (hngap s hlt h1 heq.symm).elim

private def nextSlotSet (I : ExactThreeCoverInstance) : Finset ℕ :=
  (Finset.range (3 * I.triples.length)).filter fun s ↦ hasNextSlot I s = true

private lemma card_nextSlotSet {I : ExactThreeCoverInstance} (hI : CoreX3C I) :
    (nextSlotSet I).card = 3 * I.triples.length - I.numElts := by
  classical
  let occ (x : ℕ) := (Finset.range (3 * I.triples.length)).filter fun s ↦ slotElem I s = x
  have hne (x : Fin I.numElts) : (occ x.val).Nonempty :=
    let ⟨s, hs, h⟩ := hI.exists_slot_of_lt x.isLt
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, h⟩⟩
  let lastS (x : Fin I.numElts) := (occ x.val).max' (hne x)
  have him : Finset.univ.image lastS = Finset.range (3 * I.triples.length) \ nextSlotSet I := by
    ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
      nextSlotSet, Finset.mem_filter, Finset.mem_range, not_and]
    refine ⟨?_, fun ⟨hs, hno⟩ ↦ ?_⟩
    · rintro ⟨x, rfl⟩; have hm := Finset.mem_filter.mp ((occ x.val).max'_mem (hne x))
      refine ⟨Finset.mem_range.mp hm.1, fun _ hnext ↦ ?_⟩
      obtain ⟨s', hs', hlt, heq⟩ := (hasNextSlot_eq_true_iff I ((occ x.val).max' (hne x))).mp hnext
      have := (occ x.val).le_max' s' (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hs', heq.trans hm.2⟩); omega
    · let x : Fin I.numElts := ⟨slotElem I s, slotElem_lt hI.1 hs⟩
      have hm := Finset.mem_filter.mp ((occ x.val).max'_mem (hne x))
      refine ⟨x, le_antisymm ?_
        ((occ x.val).le_max' s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, rfl⟩))⟩
      by_contra hlt; rw [not_le] at hlt
      exact hno hs ((hasNextSlot_eq_true_iff I s).mpr ⟨_, Finset.mem_range.mp hm.1, hlt, hm.2⟩)
  have hinj : Function.Injective lastS := fun x y hxy ↦ Fin.ext <|
    (Finset.mem_filter.mp ((occ x.val).max'_mem (hne x))).2.symm.trans
      ((congrArg (slotElem I) hxy).trans (Finset.mem_filter.mp ((occ y.val).max'_mem (hne y))).2)
  have hsd := Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset (fun s ↦ hasNextSlot I s = true) (Finset.range (3 * I.triples.length)))
  change (Finset.range (3 * I.triples.length) \ nextSlotSet I).card + (nextSlotSet I).card =
    (Finset.range (3 * I.triples.length)).card at hsd
  rw [← him, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    Finset.card_range] at hsd; omega

private lemma pairIdx_eq_card_filter (I : ExactThreeCoverInstance) {s : ℕ}
    (hs : s ≤ 3 * I.triples.length) :
    pairIdx I s = ((nextSlotSet I).filter fun w ↦ w < s).card := by
  rw [pairIdx, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]; congr 1; ext w
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, nextSlotSet,
    Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.trans_le hs, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩

private lemma pairIdx_lt_and_inj {I : ExactThreeCoverInstance} (hI : CoreX3C I) :
    (∀ s < 3 * I.triples.length, hasNextSlot I s = true →
      pairIdx I s < 3 * I.triples.length - I.numElts) ∧
    (∀ s₁ < 3 * I.triples.length, ∀ s₂ < 3 * I.triples.length, hasNextSlot I s₁ = true →
      hasNextSlot I s₂ = true → pairIdx I s₁ = pairIdx I s₂ → s₁ = s₂) := by
  have hmono : ∀ {s₁ s₂}, s₁ < s₂ → s₂ ≤ 3 * I.triples.length → hasNextSlot I s₁ = true →
      pairIdx I s₁ < pairIdx I s₂ := fun {s₁ s₂} hlt hs₂ hs₁ ↦ by
    rw [pairIdx_eq_card_filter I (by omega), pairIdx_eq_card_filter I hs₂]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw ↦ by
      rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.trans hlt⟩).mpr
      ⟨s₁, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt.trans_le hs₂), hs₁⟩, hlt⟩, by simp⟩)
  refine ⟨fun s hs hsn ↦ ?_, fun s₁ hs₁ s₂ hs₂ hn₁ hn₂ heq ↦ ?_⟩
  · rw [pairIdx_eq_card_filter I hs.le, ← card_nextSlotSet hI]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hsn⟩, by simp⟩)
  · rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact (hmono hlt hs₂.le hn₁).ne heq |>.elim
    · rfl
    · exact (hmono hgt hs₁.le hn₂).ne heq.symm |>.elim

private noncomputable def slotOfPair (I : ExactThreeCoverInstance) (t : ℕ) : ℕ :=
  if h : ∃ s < 3 * I.triples.length, hasNextSlot I s = true ∧ pairIdx I s = t then
    Classical.choose h
  else 0

private lemma slotOfPair_spec {I : ExactThreeCoverInstance} (hI : CoreX3C I)
    {t : ℕ} (ht : t < 3 * I.triples.length - I.numElts) :
    slotOfPair I t < 3 * I.triples.length ∧
      hasNextSlot I (slotOfPair I t) = true ∧ pairIdx I (slotOfPair I t) = t := by
  classical
  let f : nextSlotSet I → Fin (3 * I.triples.length - I.numElts) := fun s ↦
    let h := Finset.mem_filter.mp s.property
    ⟨pairIdx I s.val, (pairIdx_lt_and_inj hI).1 s.val (Finset.mem_range.mp h.1) h.2⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun s₁ s₂ heq ↦ Subtype.ext ((pairIdx_lt_and_inj hI).2 s₁.val
        (Finset.mem_range.mp (Finset.mem_filter.mp s₁.property).1) s₂.val
        (Finset.mem_range.mp (Finset.mem_filter.mp s₂.property).1)
            (Finset.mem_filter.mp s₁.property).2
        (Finset.mem_filter.mp s₂.property).2 (congrArg Fin.val heq)),
      by rw [Fintype.card_coe, card_nextSlotSet hI, Fintype.card_fin]⟩
  obtain ⟨s, hs⟩ := hbij.2 ⟨t, ht⟩
  have hm := Finset.mem_filter.mp s.property
  have hex : ∃ s' < 3 * I.triples.length, hasNextSlot I s' = true ∧ pairIdx I s' = t :=
    ⟨s.val, Finset.mem_range.mp hm.1, hm.2, congrArg Fin.val hs⟩
  simp only [slotOfPair, hex, ↓reduceDIte]; exact Classical.choose_spec hex

private lemma slotOfPair_eq_iff {I : ExactThreeCoverInstance} (hI : CoreX3C I)
    {t : ℕ} (ht : t < 3 * I.triples.length - I.numElts) {s : ℕ}
    (hs : s < 3 * I.triples.length) :
    slotOfPair I t = s ↔ hasNextSlot I s = true ∧ pairIdx I s = t := by
  obtain ⟨hst, hnext, hpair⟩ := slotOfPair_spec hI ht
  exact ⟨fun h ↦ h ▸ ⟨hnext, hpair⟩, fun ⟨hn, hp⟩ ↦
    (pairIdx_lt_and_inj hI).2 (slotOfPair I t) hst s hs hnext hn (hpair.trans hp.symm)⟩


/-- Number of triples in the internal 3-bounded X3C instance associated with `I`. -/
def coreM (I : ExactThreeCoverInstance) : ℕ :=
  I.triples.length + 2 * (3 * I.triples.length - I.numElts)

/-- Number of elements in the internal 3-bounded X3C instance associated with `I`. -/
def coreN (I : ExactThreeCoverInstance) : ℕ :=
  3 * I.triples.length + 2 * (3 * I.triples.length - I.numElts)

/-- Under `CoreX3C I`, the internal element count `coreN I` is divisible by `3`. -/
theorem three_dvd_coreN {I : ExactThreeCoverInstance} (hI : CoreX3C I) : 3 ∣ coreN I := by
  have hle := hI.numElts_le_three_mul; obtain ⟨k, hk⟩ := hI.1.1.1
  rw [coreN, hk]; exact ⟨3 * I.triples.length - 2 * k, by omega⟩

/-- Multiplicity (in `{1, 2, 3}`) of internal element `e` in the 3-bounded X3C system. -/
def degE (I : ExactThreeCoverInstance) (e : ℕ) : ℕ :=
  if e < 3 * I.triples.length then
    1 + (if hasPrevSlot I e then 1 else 0) + (if hasNextSlot I e then 1 else 0)
  else 2

/-- Index of the triple containing the `t`-th occurrence of internal element `e`. -/
def occJ (I : ExactThreeCoverInstance) (e t : ℕ) : ℕ :=
  let m := I.triples.length
  if e < 3 * m then
    if t = 0 then e / 3
    else if t = 1 then
      if hasPrevSlot I e then m + 2 * pairIdx I (prevSlot I e) + 1 else m + 2 * pairIdx I e
    else m + 2 * pairIdx I e
  else m + 2 * ((e - 3 * m) / 2) + (if t = 0 then 0 else 1)

/-- Slot position within `{0, 1, 2}` of the `t`-th occurrence of internal element `e`. -/
def occR (I : ExactThreeCoverInstance) (e t : ℕ) : ℕ :=
  let m := I.triples.length
  if e < 3 * m then if t = 0 then e % 3 else 0 else 1 + (e - 3 * m) % 2

/-- Every internal element `e` has bounded occurrence multiplicity `1 ≤ degE I e ≤ 3`. -/
theorem degE_pos_le_three (I : ExactThreeCoverInstance) (e : ℕ) :
    1 ≤ degE I e ∧ degE I e ≤ 3 := by dsimp only [degE]; split_ifs <;> omega

private lemma occ_lt_cases {I : ExactThreeCoverInstance} {e t : ℕ}
    (he : e < 3 * I.triples.length) (ht : t < degE I e) :
    (t = 0 ∧ occJ I e t = e / 3 ∧ occR I e t = e % 3) ∨
    (t = 1 ∧ hasPrevSlot I e = true ∧
      occJ I e t = I.triples.length + 2 * pairIdx I (prevSlot I e) + 1 ∧ occR I e t = 0) ∨
    (hasNextSlot I e = true ∧ t = (if hasPrevSlot I e then 2 else 1) ∧
      occJ I e t = I.triples.length + 2 * pairIdx I e ∧ occR I e t = 0) := by
  dsimp only [degE, occJ, occR] at ht ⊢; simp only [he, ↓reduceIte] at ht ⊢
  rcases (by split_ifs at ht <;> omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · by_cases hp : hasPrevSlot I e = true
    · exact Or.inr (Or.inl ⟨rfl, hp, by simp [hp], rfl⟩)
    · have hn : hasNextSlot I e = true := by
        by_contra hnf; simp only [hp, hnf, Bool.false_eq_true, ↓reduceIte] at ht; omega
      exact Or.inr (Or.inr ⟨hn, by simp [hp], by simp [hp], rfl⟩)
  · have hp : hasPrevSlot I e = true := by
      by_contra hpf; simp only [hpf, ↓reduceIte] at ht; split_ifs at ht <;> omega
    have hn : hasNextSlot I e = true := by
      by_contra hnf; simp only [hp, hnf, ↓reduceIte] at ht; omega
    exact Or.inr (Or.inr ⟨hn, by simp [hp], rfl, rfl⟩)

private lemma occ_ge_cases {I : ExactThreeCoverInstance} {e t : ℕ}
    (he : 3 * I.triples.length ≤ e) (ht : t < degE I e) :
    degE I e = 2 ∧ (t = 0 ∨ t = 1) ∧
      occJ I e t = I.triples.length + 2 * ((e - 3 * I.triples.length) / 2) + t ∧
      occR I e t = 1 + (e - 3 * I.triples.length) % 2 := by
  have hn : ¬ e < 3 * I.triples.length := by omega
  dsimp only [degE] at ht; simp only [hn, ↓reduceIte] at ht
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [degE, occJ, occR, hn]

/-- Every occurrence `(e, t)` of `e < coreN I` maps to a valid triple index and slot `< 3`. -/
theorem occJ_lt_and_occR_lt {I : ExactThreeCoverInstance} (hI : CoreX3C I)
    {e : ℕ} (he : e < coreN I) {t : ℕ} (ht : t < degE I e) :
    occJ I e t < coreM I ∧ occR I e t < 3 := by
  have hle := hI.numElts_le_three_mul; dsimp only [coreM, coreN] at he ⊢
  by_cases hem : e < 3 * I.triples.length
  · rcases occ_lt_cases hem ht with ⟨_, hJ, hR⟩ | ⟨_, hp, hJ, hR⟩ | ⟨hn, _, hJ, hR⟩
    · rw [hJ, hR]; omega
    · have hprev := prevSlot_spec hp; have hnp := nextSlot_prevSlot hem hp
      have hk := (pairIdx_lt_and_inj hI).1 (prevSlot I e) (by omega) hnp.1
      rw [hJ, hR]; omega
    · have hk := (pairIdx_lt_and_inj hI).1 e hem hn; rw [hJ, hR]; omega
  · obtain ⟨_, _, hJ, hR⟩ := occ_ge_cases (by omega) ht; rw [hJ, hR]; omega

private lemma occJ_inj {I : ExactThreeCoverInstance} {e t₁ t₂ : ℕ}
    (ht₁ : t₁ < degE I e) (ht₂ : t₂ < degE I e) (heq : occJ I e t₁ = occJ I e t₂) : t₁ = t₂ := by
  by_cases hem : e < 3 * I.triples.length
  · rcases occ_lt_cases hem ht₁ with ⟨rfl, h1, _⟩ | ⟨rfl, _, h1, _⟩ | ⟨_, rfl, h1, _⟩ <;>
      rcases occ_lt_cases hem ht₂ with ⟨rfl, h2, _⟩ | ⟨rfl, _, h2, _⟩ | ⟨_, rfl, h2, _⟩ <;>
      first | rfl | (rw [h1, h2] at heq; omega)
  · obtain ⟨_, _, h1, _⟩ := occ_ge_cases (by omega) ht₁
    obtain ⟨_, _, h2, _⟩ := occ_ge_cases (by omega) ht₂; rw [h1, h2] at heq; omega

/-- Distinct internal occurrences `(e, t)` with `t < degE I e` map to distinct `(occJ, occR)`
pairs. -/
theorem occ_inj {I : ExactThreeCoverInstance} (hI : CoreX3C I)
    {e₁ e₂ : ℕ} (_he₁ : e₁ < coreN I) (_he₂ : e₂ < coreN I)
    {t₁ t₂ : ℕ} (ht₁ : t₁ < degE I e₁) (ht₂ : t₂ < degE I e₂)
    (heqJ : occJ I e₁ t₁ = occJ I e₂ t₂) (heqR : occR I e₁ t₁ = occR I e₂ t₂) :
    e₁ = e₂ ∧ t₁ = t₂ := by
  have heqJ0 := heqJ
  by_cases h1 : e₁ < 3 * I.triples.length <;> by_cases h2 : e₂ < 3 * I.triples.length
  · rcases occ_lt_cases h1 ht₁ with ⟨rfl, j1, r1⟩ | ⟨rfl, p1, j1, r1⟩ | ⟨n1, ht1, j1, r1⟩ <;>
      rcases occ_lt_cases h2 ht₂ with ⟨rfl, j2, r2⟩ | ⟨rfl, p2, j2, r2⟩ | ⟨n2, ht2, j2, r2⟩ <;>
      first
      | (rw [j1, j2] at heqJ; rw [r1, r2] at heqR; exact ⟨by omega, rfl⟩)
      | (rw [j1, j2] at heqJ; omega)
      | (rw [j1, j2] at heqJ; have hnp1 := nextSlot_prevSlot h1 p1
         have hnp2 := nextSlot_prevSlot h2 p2; have hp1 := prevSlot_spec p1
         have hp2 := prevSlot_spec p2
         have hpeq := (pairIdx_lt_and_inj hI).2 (prevSlot I e₁) (by omega) (prevSlot I e₂)
           (by omega) hnp1.1 hnp2.1 (by omega)
         exact ⟨hnp1.2.symm.trans ((congrArg (nextSlot I) hpeq).trans hnp2.2), rfl⟩)
      | (rw [j1, j2] at heqJ
         obtain rfl := (pairIdx_lt_and_inj hI).2 e₁ h1 e₂ h2 n1 n2 (by omega)
         exact ⟨rfl, occJ_inj ht₁ ht₂ heqJ0⟩)
  · obtain ⟨_, _, j2, r2⟩ := occ_ge_cases (by omega) ht₂
    rcases occ_lt_cases h1 ht₁ with ⟨_, j1, _⟩ | ⟨_, _, _, r1⟩ | ⟨_, _, _, r1⟩ <;>
      [rw [j1, j2] at heqJ; rw [r1, r2] at heqR; rw [r1, r2] at heqR] <;> omega
  · obtain ⟨_, _, j1, r1⟩ := occ_ge_cases (by omega) ht₁
    rcases occ_lt_cases h2 ht₂ with ⟨_, j2, _⟩ | ⟨_, _, _, r2⟩ | ⟨_, _, _, r2⟩ <;>
      [rw [j1, j2] at heqJ; rw [r1, r2] at heqR; rw [r1, r2] at heqR] <;> omega
  · obtain ⟨_, _, j1, r1⟩ := occ_ge_cases (by omega) ht₁
    obtain ⟨_, _, j2, r2⟩ := occ_ge_cases (by omega) ht₂
    rw [j1, j2] at heqJ; rw [r1, r2] at heqR; exact ⟨by omega, by omega⟩

private lemma orig_hasExactCover_iff_slots {I : ExactThreeCoverInstance} (hI : CoreX3C I) :
    I.HasExactCover ↔ ∃ C : Finset ℕ, (∀ j ∈ C, j < I.triples.length) ∧
      ∀ x < I.numElts, ∃! s, s < 3 * I.triples.length ∧ s / 3 ∈ C ∧ slotElem I s = x := by
  classical
  let m := I.triples.length
  have hinj : ∀ {j₁ j₂ : ℕ} (h₁ : j₁ < m) (h₂ : j₂ < m),
      (I.triples[j₁]'h₁).toFinset I.numElts = (I.triples[j₂]'h₂).toFinset I.numElts →
      j₁ = j₂ := fun h₁ h₂ h ↦ (List.Nodup.getElem_inj_iff hI.1.nodup_triples).mp
    (ExactThreeCoverTriple.toFinset_injOn_wellFormed I.numElts
      (hI.1.1.2 _ (List.getElem_mem h₁)) (hI.1.1.2 _ (List.getElem_mem h₂)) h)
  constructor
  · rintro ⟨C, hsub, huniq⟩
    refine ⟨(Finset.range m).filter fun j ↦ ∃ hj : j < m, (I.triples[j]'hj).toFinset I.numElts ∈ C,
      fun j hj ↦ Finset.mem_range.mp (Finset.mem_filter.mp hj).1, fun x hx ↦ ?_⟩
    obtain ⟨S, ⟨hSC, hxS⟩, hSu⟩ := huniq ⟨x, hx⟩
    obtain ⟨t, ht, rfl⟩ := ExactThreeCoverInstance.mem_collection_iff.mp (hsub hSC)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨r, hr, hsr⟩ := (mem_triple_iff_exists_slot hj ⟨x, hx⟩).mp hxS
    refine ⟨3 * j + r, ⟨by omega, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega,
          by simp only [show (3 * j + r) / 3 = j by omega]; exact hSC⟩, hsr⟩,
      fun s ⟨hs, hsC, hse⟩ ↦ ?_⟩
    obtain ⟨_, hj', hsC'⟩ := Finset.mem_filter.mp hsC
    have hxm : (⟨x, hx⟩ : Fin I.numElts) ∈ (I.triples[s / 3]'hj').toFinset I.numElts :=
      (mem_triple_iff_exists_slot hj' ⟨x, hx⟩).mpr ⟨s % 3, Nat.mod_lt s (by decide), by
        rw [show 3 * (s / 3) + s % 3 = s by omega, hse]⟩
    have hq := hinj hj' hj (hSu _ ⟨hsC', hxm⟩)
    have hsr' : slotElem I (3 * j + s % 3) = slotElem I (3 * j + r) := by
      rw [show 3 * j + s % 3 = s by rw [← hq]; omega, hse, hsr]
    have := slotElem_inj_same_triple hI.1 hj (Nat.mod_lt s (by decide)) hr hsr'; omega
  · rintro ⟨C, _, hcov⟩
    refine ⟨(Finset.univ.filter fun j : Fin m ↦ j.val ∈ C).image
        (fun j ↦ (I.triples[j.val]'j.isLt).toFinset I.numElts),
      Finset.image_subset_iff.mpr fun j _ ↦ ExactThreeCoverInstance.mem_collection_iff.mpr
        ⟨I.triples[j.val]'j.isLt, List.getElem_mem j.isLt, rfl⟩, fun x ↦ ?_⟩
    obtain ⟨s, ⟨hs, hsC, hse⟩, hsu⟩ := hcov x.val x.isLt; have hj : s / 3 < m := by omega
    refine ⟨(I.triples[s / 3]'hj).toFinset I.numElts, ⟨Finset.mem_image.mpr
        ⟨⟨s / 3, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsC⟩, rfl⟩,
        (mem_triple_iff_exists_slot hj x).mpr ⟨s % 3, Nat.mod_lt s (by decide), by
          rw [show 3 * (s / 3) + s % 3 = s by omega, hse]⟩⟩, fun S ⟨hSC, hxS⟩ ↦ ?_⟩
    obtain ⟨j', hj'C, rfl⟩ := Finset.mem_image.mp hSC
    obtain ⟨r, hr, hsr⟩ := (mem_triple_iff_exists_slot j'.isLt x).mp hxS
    have hq := hsu (3 * j'.val + r) ⟨by omega, by
      rw [show (3 * j'.val + r) / 3 = j'.val by omega]; exact (Finset.mem_filter.mp hj'C).2, hsr⟩
    have hsj : s / 3 = j'.val := by omega
    simp only [hsj]

/-- Exact-cover equivalence between `I` and the internal 3-bounded occurrence-slot system. -/
theorem core_exactCover_iff {I : ExactThreeCoverInstance} (hI : CoreX3C I) :
    I.HasExactCover ↔ ∃ C : Finset ℕ, (∀ j ∈ C, j < coreM I) ∧ ∀ e < coreN I,
        ∃! t, t < degE I e ∧ occJ I e t ∈ C := by
  classical
  rw [orig_hasExactCover_iff_slots hI]; let m := I.triples.length; constructor
  · rintro ⟨C_I, hCI, hcov⟩
    let covSlot (x : ℕ) := if hx : x < I.numElts then Classical.choose (hcov x hx) else 0
    have hcov_spec : ∀ {x}, x < I.numElts → covSlot x < 3 * m ∧ covSlot x / 3 ∈ C_I ∧
        slotElem I (covSlot x) = x ∧ ∀ s, s < 3 * m ∧ s / 3 ∈ C_I ∧ slotElem I s = x →
          s = covSlot x := fun {x} hx ↦ by
      dsimp only [covSlot]; rw [dite_eq_left hx]
      have h := Classical.choose_spec (hcov x hx); exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
    let C := (Finset.range (coreM I)).filter fun j ↦
      if j < m then j ∈ C_I else
        let k := (j - m) / 2; let s₀ := covSlot (slotElem I (slotOfPair I k))
        if (j - m) % 2 = 0 then slotOfPair I k < s₀ else s₀ ≤ slotOfPair I k
    have hC_pair {k} (hk : k < 3 * m - I.numElts) :
        let s₀ := covSlot (slotElem I (slotOfPair I k))
        (m + 2 * k ∈ C ↔ slotOfPair I k < s₀) ∧ (m + 2 * k + 1 ∈ C ↔ s₀ ≤ slotOfPair I k) := by
      have hm1 : m + 2 * k < coreM I := by dsimp only [coreM]; omega
      have hm2 : m + 2 * k + 1 < coreM I := by dsimp only [coreM]; omega
      simp [C, hm1, hm2, show ¬ m + 2 * k < m by omega, show ¬ m + 2 * k + 1 < m by omega,
        show (m + 2 * k + 1 - m) / 2 = k by omega, show (m + 2 * k + 1 - m) % 2 ≠ 0 by omega]
    refine ⟨C, fun j hj ↦ Finset.mem_range.mp (Finset.mem_filter.mp hj).1, fun e he ↦ ?_⟩
    by_cases hem : e < 3 * m
    · let s₀ := covSlot (slotElem I e); have hs₀ := hcov_spec (slotElem_lt hI.1 hem)
      have h0C : e / 3 ∈ C ↔ e = s₀ := by
        simp only [C, Finset.mem_filter, Finset.mem_range, show e / 3 < coreM I by
          dsimp [coreM]; omega, show e / 3 < m by omega, ↓reduceIte, true_and]
        exact ⟨fun h ↦ hs₀.2.2.2 e ⟨hem, h, rfl⟩, fun h ↦ h ▸ hs₀.2.1⟩
      have hpr_iff (hp : hasPrevSlot I e = true) :
          m + 2 * pairIdx I (prevSlot I e) + 1 ∈ C ↔ s₀ ≤ prevSlot I e := by
        have hnp := nextSlot_prevSlot hem hp; have hps := (prevSlot_spec hp).1
        have hk := (pairIdx_lt_and_inj hI).1 _ (by omega) hnp.1
        have hsop := (slotOfPair_eq_iff hI hk (by omega)).mpr ⟨hnp.1, rfl⟩
        rw [(hC_pair hk).2, hsop, (prevSlot_spec hp).2.1]
      have hnx_iff (hn : hasNextSlot I e = true) : m + 2 * pairIdx I e ∈ C ↔ e < s₀ := by
        have hk := (pairIdx_lt_and_inj hI).1 e hem hn
        rw [(hC_pair hk).1, (slotOfPair_eq_iff hI hk hem).mpr ⟨hn, rfl⟩]
      have ht_iff (t) : t < degE I e ∧ occJ I e t ∈ C ↔
          (t = 0 ∧ e = s₀) ∨ (hasPrevSlot I e = true ∧ t = 1 ∧ s₀ < e) ∨
          (hasNextSlot I e = true ∧ t = (if hasPrevSlot I e then 2 else 1) ∧ e < s₀) := by
        refine ⟨fun ⟨htd, htC⟩ ↦ ?_, ?_⟩
        · rcases occ_lt_cases hem htd with ⟨rfl, hj, _⟩ | ⟨rfl, hp, hj, _⟩ | ⟨hn, rfl, hj, _⟩
          · exact Or.inl ⟨rfl, h0C.mp (hj ▸ htC)⟩
          · exact Or.inr (Or.inl ⟨hp, rfl, lt_of_le_of_lt ((hpr_iff hp).mp (hj ▸ htC))
              (prevSlot_spec hp).1⟩)
          · exact Or.inr (Or.inr ⟨hn, rfl, (hnx_iff hn).mp (hj ▸ htC)⟩)
        · rintro (⟨rfl, he0⟩ | ⟨hp, rfl, hlt⟩ | ⟨hn, rfl, hlt⟩)
          · exact ⟨(degE_pos_le_three I _).1, by simpa [occJ, hem, m] using h0C.mpr he0⟩
          · have hle : s₀ ≤ prevSlot I e := by
              by_contra hlt2; rw [not_le] at hlt2
              exact (prevSlot_spec hp).2.2 s₀ hlt2 hlt hs₀.2.2.1
            exact ⟨by dsimp [degE]; simp only [hp, ↓reduceIte]; split_ifs <;> omega, by
              simp [occJ, show e < 3 * I.triples.length from hem, hp, m, (hpr_iff hp).mpr hle]⟩
          · have hJ : occJ I e (if hasPrevSlot I e then 2 else 1) = m + 2 * pairIdx I e := by
              by_cases hp : hasPrevSlot I e = true <;>
                simp [occJ, show e < 3 * I.triples.length from hem, hp, m]
            exact ⟨by dsimp [degE]; simp only [hn, ↓reduceIte]; split_ifs <;> omega,
              hJ.symm ▸ (hnx_iff hn).mpr hlt⟩
      rcases lt_trichotomy e s₀ with hlt | he0 | hgt
      · refine ⟨if hasPrevSlot I e then 2 else 1, (ht_iff _).mpr (Or.inr (Or.inr
            ⟨(hasNextSlot_eq_true_iff I e).mpr ⟨s₀, hs₀.1, hlt, hs₀.2.2.1⟩, rfl, hlt⟩)),
          fun t ht ↦ by rcases (ht_iff t).mp ht with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;>
            [omega; omega; exact h]⟩
      · refine ⟨0, (ht_iff 0).mpr (Or.inl ⟨rfl, he0⟩), fun t ht ↦ by
          rcases (ht_iff t).mp ht with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> [exact h; omega; omega]⟩
      · refine ⟨1, (ht_iff 1).mpr (Or.inr (Or.inl
            ⟨(hasPrevSlot_eq_true_iff I e).mpr ⟨s₀, hgt, hs₀.2.2.1⟩, rfl, hgt⟩)), fun t ht ↦ by
          rcases (ht_iff t).mp ht with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> [omega; exact h; omega]⟩
    · dsimp only [coreN] at he; let k := (e - 3 * m) / 2
      have hk : k < 3 * m - I.numElts := by omega
      have hg0 := occ_ge_cases (by omega : 3 * m ≤ e) (degE_pos_le_three I e).1
      have hg1 := occ_ge_cases (by omega : 3 * m ≤ e) (show 1 < degE I e by rw [hg0.1]; omega)
      by_cases hlt : slotOfPair I k < covSlot (slotElem I (slotOfPair I k))
      · refine ⟨0, ⟨(degE_pos_le_three I e).1, by
            rw [hg0.2.2.1, Nat.add_zero, (hC_pair hk).1]; exact hlt⟩, fun t ⟨htd, htC⟩ ↦ by
          rcases (occ_ge_cases (by omega) htd).2.1 with rfl | rfl
          · rfl
          · exfalso; rw [hg1.2.2.1, (hC_pair hk).2] at htC; omega⟩
      · refine ⟨1, ⟨by rw [hg0.1]; omega, by rw [hg1.2.2.1, (hC_pair hk).2]; omega⟩,
          fun t ⟨htd, htC⟩ ↦ by
          rcases (occ_ge_cases (by omega) htd).2.1 with rfl | rfl
          · exfalso; rw [hg0.2.2.1, Nat.add_zero, (hC_pair hk).1] at htC; omega
          · rfl⟩
  · rintro ⟨C, _, hcov⟩
    refine ⟨C.filter (· < m), fun j hj ↦ (Finset.mem_filter.mp hj).2, fun x hx ↦ ?_⟩
    let Occ := (Finset.range (3 * m)).filter fun s ↦ slotElem I s = x
    have hocc_ne : Occ.Nonempty := let ⟨s, hs, hse⟩ := hI.exists_slot_of_lt hx
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hse⟩⟩
    let Cov := Occ.filter fun s ↦ s / 3 ∈ C.filter (· < m)
    let Link := Occ.filter fun s ↦ hasNextSlot I s = true
    have hlast : Occ \ Link = {Occ.max' hocc_ne} := by
      ext s; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
        Occ, Link]
      have hm := Finset.mem_filter.mp (Occ.max'_mem hocc_ne)
      refine ⟨fun ⟨⟨hs, hsx⟩, hno⟩ ↦ le_antisymm
          (Occ.le_max' s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hsx⟩)) ?_,
        fun h ↦ h ▸ ⟨⟨Finset.mem_range.mp hm.1, hm.2⟩, fun hn ↦ ?_⟩⟩
      · by_contra hlt; rw [not_le] at hlt
        exact hno ⟨⟨hs, hsx⟩, (hasNextSlot_eq_true_iff I s).mpr
          ⟨_, Finset.mem_range.mp hm.1, hlt, hm.2.trans hsx.symm⟩⟩
      · obtain ⟨s', hs', hlt, heq⟩ := (hasNextSlot_eq_true_iff I _).mp hn.2
        have hmax := Occ.le_max' s'
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs', heq.trans hm.2⟩)
        dsimp only [Occ] at hmax; omega
    have hcard_link : Link.card + 1 = Occ.card := by
      have hsdiff := Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun s ↦ hasNextSlot I s = true) Occ)
      change (Occ \ Link).card + Link.card = Occ.card at hsdiff
      rw [hlast, Finset.card_singleton] at hsdiff; omega
    let linkTriple s := if m + 2 * pairIdx I s ∈ C then m + 2 * pairIdx I s
      else m + 2 * pairIdx I s + 1
    let linkTarget s := if m + 2 * pairIdx I s ∈ C then s else nextSlot I s
    have hp_dich {k} (hk : k < 3 * m - I.numElts) :
        (m + 2 * k ∈ C ∧ m + 2 * k + 1 ∉ C) ∨ (m + 2 * k ∉ C ∧ m + 2 * k + 1 ∈ C) := by
      let p := 3 * m + 2 * k
      have hg0 := occ_ge_cases (I := I) (e := p) (t := 0) (by dsimp [p]; omega)
        (degE_pos_le_three I _).1
      have hg1 := occ_ge_cases (I := I) (e := p) (t := 1) (by dsimp [p]; omega)
        (by rw [hg0.1]; omega)
      have h0eq : occJ I p 0 = m + 2 * k := by rw [hg0.2.2.1]; dsimp [p, m]; omega
      have h1eq : occJ I p 1 = m + 2 * k + 1 := by rw [hg1.2.2.1]; dsimp [p, m]; omega
      obtain ⟨t, ⟨htd, htC⟩, huniq⟩ := hcov p (by dsimp [p, coreN]; omega)
      rcases (occ_ge_cases (by dsimp [p]; omega) htd).2.1 with rfl | rfl
      · exact Or.inl ⟨h0eq ▸ htC, fun h1 ↦ absurd (huniq 1 ⟨by rw [hg0.1]; omega, h1eq ▸ h1⟩)
          (by omega)⟩
      · exact Or.inr ⟨fun h0 ↦ absurd (huniq 0 ⟨(degE_pos_le_three I p).1, h0eq ▸ h0⟩) (by omega),
          h1eq ▸ htC⟩
    have hlink_spec {s} (hs : s ∈ Link) : linkTarget s ∈ Occ ∧ linkTriple s ∈ C ∧ m ≤ linkTriple s ∧
        (linkTriple s - m) / 2 = pairIdx I s ∧
        ∃ t < degE I (linkTarget s), occJ I (linkTarget s) t = linkTriple s := by
      have hsOcc := (Finset.mem_filter.mp hs).1; have hsm := Finset.mem_range.mp
        (Finset.mem_filter.mp hsOcc).1; have hsx := (Finset.mem_filter.mp hsOcc).2
      have hsn : hasNextSlot I s = true := (Finset.mem_filter.mp hs).2
      have hk := (pairIdx_lt_and_inj hI).1 s hsm hsn
      by_cases hj1C : m + 2 * pairIdx I s ∈ C
      · simp only [linkTarget, linkTriple, hj1C, ↓reduceIte]
        refine ⟨hsOcc, trivial, by omega, by omega,
          if hasPrevSlot I s then 2 else 1,
          by dsimp [degE]; simp only [hsn, ↓reduceIte]; split_ifs <;> omega,
          by by_cases hp : hasPrevSlot I s = true <;> simp [occJ, hsm, hp, m]⟩
      · have hj2C := ((hp_dich hk).resolve_left fun h ↦ hj1C h.1).2
        have hpn := prevSlot_nextSlot hsn; have hns := (nextSlot_spec hsn).2.1
        simp only [linkTarget, linkTriple, hj1C, ↓reduceIte]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hns,
            (nextSlot_spec hsn).2.2.1.trans hsx⟩, hj2C, by omega, by omega, 1,
          by dsimp [degE]; simp only [hns, hpn.1, ↓reduceIte]; split_ifs <;> omega,
          by dsimp [occJ]; simp only [hns, hpn.1, hpn.2, ↓reduceIte]; rfl⟩
    have him_inj : Set.InjOn linkTarget Link := fun s₁ hs₁ s₂ hs₂ heq ↦ by
      have h1 := hlink_spec hs₁; have h2 := hlink_spec hs₂
      have hlt₁ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs₁).1).1
      have hlt₂ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs₂).1).1
      have hltT := Finset.mem_range.mp (Finset.mem_filter.mp h1.1).1
      obtain ⟨t₁, ht1d, ht1J⟩ := h1.2.2.2.2; obtain ⟨t₂, ht2d, ht2J⟩ := h2.2.2.2.2
      rw [← heq] at ht2d ht2J
      obtain ⟨_, _, huniq⟩ := hcov (linkTarget s₁) (by dsimp [coreN]; omega)
      have hj_eq : linkTriple s₁ = linkTriple s₂ := by
        rw [← ht1J, ← ht2J,
          (huniq t₁ ⟨ht1d, ht1J ▸ h1.2.1⟩).trans (huniq t₂ ⟨ht2d, ht2J ▸ h2.2.1⟩).symm]
      exact (pairIdx_lt_and_inj hI).2 s₁ hlt₁ s₂ hlt₂ (Finset.mem_filter.mp hs₁).2
        (Finset.mem_filter.mp hs₂).2 (by omega)
    have hunion : Occ = Cov ∪ Link.image linkTarget := by
      ext a; refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
      · by_cases haCov : a ∈ Cov; · exact Finset.mem_union_left _ haCov
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
        have ham := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hax := (Finset.mem_filter.mp ha).2
        obtain ⟨q, ⟨hqd, hqC⟩, _⟩ := hcov a (by dsimp [coreN]; omega)
        rcases occ_lt_cases ham hqd with ⟨rfl, hJ, _⟩ | ⟨rfl, hp, hJ, _⟩ | ⟨hn, _, hJ, _⟩
        · exact (haCov (Finset.mem_filter.mpr ⟨ha, Finset.mem_filter.mpr
            ⟨hJ ▸ hqC, by omega⟩⟩)).elim
        · have hnp := nextSlot_prevSlot ham hp; have hpr := prevSlot_spec hp
          have hnot : m + 2 * pairIdx I (prevSlot I a) ∉ C :=
            ((hp_dich ((pairIdx_lt_and_inj hI).1 _ (by omega) hnp.1)).resolve_left
              fun h ↦ h.2 (hJ ▸ hqC)).1
          exact ⟨prevSlot I a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hpr.2.1.trans hax⟩, hnp.1⟩,
            by simp [linkTarget, hnot, hnp.2]⟩
        · have hC : m + 2 * pairIdx I a ∈ C := by dsimp only [m]; rw [← hJ]; exact hqC
          exact ⟨a, Finset.mem_filter.mpr ⟨ha, hn⟩, by simp [linkTarget, hC]⟩
      · rcases Finset.mem_union.mp ha with haCov | haImg
        · exact (Finset.mem_filter.mp haCov).1
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp haImg; exact (hlink_spec hs).1
    have hdisj : Disjoint Cov (Link.image linkTarget) := by
      rw [Finset.disjoint_left]; intro y hyCov hyImg
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hyImg; have hspec := hlink_spec hs
      have hltT := Finset.mem_range.mp (Finset.mem_filter.mp hspec.1).1
      have hyC : linkTarget s / 3 ∈ C := (Finset.mem_filter.mp (Finset.mem_filter.mp hyCov).2).1
      have h0 : occJ I (linkTarget s) 0 = linkTarget s / 3 := by
        simp [occJ, show linkTarget s < 3 * I.triples.length from hltT]
      obtain ⟨t, htd, htJ⟩ := hspec.2.2.2.2
      obtain ⟨_, _, huniq⟩ := hcov (linkTarget s) (by dsimp [coreN]; omega)
      have heq := (huniq 0 ⟨(degE_pos_le_three I _).1, h0 ▸ hyC⟩).trans
        (huniq t ⟨htd, htJ ▸ hspec.2.1⟩).symm
      have : linkTarget s / 3 = linkTriple s := by rw [← h0, ← htJ, heq]
      omega
    have hcard_cov : Cov.card = 1 := by
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [← hunion, Finset.card_image_of_injOn him_inj] at hsum; omega
    obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hcard_cov
    have hm₀ := Finset.mem_filter.mp (hs₀ ▸ Finset.mem_singleton_self s₀)
    have hm₁ := Finset.mem_filter.mp hm₀.1
    exact ⟨s₀, ⟨Finset.mem_range.mp hm₁.1, hm₀.2, hm₁.2⟩, fun s ⟨hs, hsC, hsx⟩ ↦
      Finset.mem_singleton.mp (hs₀ ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hsx⟩, hsC⟩)⟩


/-- Every valid triple-slot pair `(j, r)` is realized by a unique internal occurrence `(e, t)`. -/
theorem exists_occ_eq {I : ExactThreeCoverInstance} (hI : CoreX3C I)
    {j r : ℕ} (hj : j < coreM I) (hr : r < 3) :
    ∃ e < coreN I, ∃ t < degE I e, occJ I e t = j ∧ occR I e t = r := by
  let m := I.triples.length; have hle := hI.numElts_le_three_mul
  dsimp only [coreM, coreN] at hj ⊢
  by_cases hjm : j < m
  · have hlt : 3 * j + r < 3 * I.triples.length := by omega
    exact ⟨3 * j + r, by omega, 0, (degE_pos_le_three I _).1,
      by simp [occJ, hlt, show (3 * j + r) / 3 = j by omega], by simp [occR, hlt]; omega⟩
  · let k := (j - m) / 2; have hk : k < 3 * m - I.numElts := by omega
    by_cases hr0 : r = 0
    · subst hr0; obtain ⟨hs, hn, hp⟩ := slotOfPair_spec hI hk
      by_cases hmod : (j - m) % 2 = 0
      · refine ⟨slotOfPair I k, by omega, if hasPrevSlot I (slotOfPair I k) then 2 else 1,
          by dsimp only [degE]; simp only [hs, hn, ↓reduceIte]; split_ifs <;> omega, ?_, ?_⟩
        · by_cases hpv : hasPrevSlot I (slotOfPair I k) = true <;>
            simp [occJ, hs, hpv, hp] <;> omega
        · by_cases hpv : hasPrevSlot I (slotOfPair I k) = true <;> simp [occR, hs, hpv]
      · have hpn := prevSlot_nextSlot hn; have hns := (nextSlot_spec hn).2.1
        refine ⟨nextSlot I (slotOfPair I k), by omega, 1,
          by dsimp only [degE]; simp only [hns, hpn.1, ↓reduceIte]; omega,
          by simp [occJ, hns, hpn.1, hpn.2, hp]; omega, by simp [occR, hns]⟩
    · let e := 3 * m + 2 * k + (r - 1); let t := (j - m) % 2
      have hne : ¬ e < 3 * I.triples.length := by dsimp only [e, m]; omega
      exact ⟨e, by dsimp only [e, m]; omega, t,
        by dsimp only [degE]; simp only [hne, ↓reduceIte]; omega,
        by simp only [occJ, hne, ↓reduceIte, e, t, m]; split_ifs <;> omega,
        by simp only [occR, hne, ↓reduceIte, e, m]; omega⟩


/-- If a canonical positive-universe X3C instance has an uncovered element, it has no exact cover.
-/
private lemma allEltsCovered_false_not_hasExactCover {I : ExactThreeCoverInstance}
    (_hcan : I.IsCanonical) (hcov : allEltsCovered I = false) : ¬ I.HasExactCover := by
  rintro ⟨C, hsub, huniq⟩
  simp only [allEltsCovered, List.all_eq_false, List.mem_range, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, not_exists, not_and] at hcov
  obtain ⟨x, hx, hno⟩ := hcov; obtain ⟨S, ⟨hSC, hxS⟩, _⟩ := huniq ⟨x, hx⟩
  obtain ⟨t, ht, rfl⟩ := ExactThreeCoverInstance.mem_collection_iff.mp (hsub hSC)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have hx' := ExactThreeCoverTriple.mem_toFinset_iff.mp hxS
  rw [← tripleA1_of_lt hj, ← tripleA2_of_lt hj, ← tripleA3_of_lt hj] at hx'
  rcases hx' with rfl | rfl | rfl <;> exact hno j hj (by simp)

/-- A canonical X3C instance with `I.numElts = 0` always has the empty exact cover. -/
theorem isCanonical_numElts_zero_hasExactCover {I : ExactThreeCoverInstance}
    (_hcan : I.IsCanonical) (h0 : I.numElts = 0) : I.HasExactCover :=
  ⟨∅, Finset.empty_subset _, fun x ↦ absurd x.isLt (by have := x.isLt; omega)⟩

/-- A canonical positive-universe X3C instance failing `isCoreX3C` has no exact cover. -/
theorem not_hasExactCover_of_isCanonical_of_not_isCoreX3C {I : ExactThreeCoverInstance}
    (hcan : I.IsCanonical) (hne : I.numElts ≠ 0) (hf : isCoreX3C I = false) :
    ¬ I.HasExactCover := by
  have hcov : allEltsCovered I = false := by
    by_contra hT; rw [Bool.not_eq_false] at hT
    have h := (isCoreX3C_eq_true_iff I).mpr ⟨hcan, Nat.pos_of_ne_zero hne, hT⟩
    rw [h] at hf; exact Bool.noConfusion hf
  exact allEltsCovered_false_not_hasExactCover hcan hcov

/-! ### Polynomial-Time Computability of Occurrence Indices -/

section PolyHelpers
variable {α αΓ : Type} {ea : α → List αΓ} {fI : α → ExactThreeCoverInstance}

private lemma c_numElts (hI : ComputableInPolyTime ea encodeExactThreeCover fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (fI x).numElts) :=
  hI.comp computableInPolyTime_numElts_exactThreeCover

private lemma c_numTriples (hI : ComputableInPolyTime ea encodeExactThreeCover fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (fI x).triples.length) :=
  hI.comp computableInPolyTime_numTriples_exactThreeCover

private lemma c_a1 (hI : ComputableInPolyTime ea encodeExactThreeCover fI) {fj : α → ℕ}
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ tripleA1 (fI x) (fj x)) :=
  (hI.prodMk hj).comp computableInPolyTime_tripleA1

private lemma c_a2 (hI : ComputableInPolyTime ea encodeExactThreeCover fI) {fj : α → ℕ}
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ tripleA2 (fI x) (fj x)) :=
  (hI.prodMk hj).comp computableInPolyTime_tripleA2

private lemma c_a3 (hI : ComputableInPolyTime ea encodeExactThreeCover fI) {fj : α → ℕ}
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ tripleA3 (fI x) (fj x)) :=
  (hI.prodMk hj).comp computableInPolyTime_tripleA3

private lemma c_slotElem [Finite αΓ] (hI : ComputableInPolyTime ea encodeExactThreeCover fI)
    {fs : α → ℕ} (hs : ComputableInPolyTime ea unaryUnit fs) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ slotElem (fI x) (fs x)) :=
  (ComputableInPolyTime.ite (peq (pmod hs (pconst 3)) (pconst 0)) (c_a1 hI (pdiv hs (pconst 3)))
    (ComputableInPolyTime.ite (peq (pmod hs (pconst 3)) (pconst 1))
      (c_a2 hI (pdiv hs (pconst 3))) (c_a3 hI (pdiv hs (pconst 3))))).of_eq fun _ ↦ by
    dsimp only [slotElem]; simp

private lemma c_hasNextSlot [Finite αΓ] (hI : ComputableInPolyTime ea encodeExactThreeCover fI)
    {fs : α → ℕ} (hs : ComputableInPolyTime ea unaryUnit fs) :
    ComputableInPolyTime ea encodeBool (fun x ↦ hasNextSlot (fI x) (fs x)) :=
  (pmul (pconst 3) (c_numTriples hI)).exists_lt
    ((plt (pfst.comp hs) psnd).and
      (peq (c_slotElem (pfst.comp hI) psnd) (c_slotElem (pfst.comp hI) (pfst.comp hs))))

private lemma c_hasPrevSlot [Finite αΓ] (hI : ComputableInPolyTime ea encodeExactThreeCover fI)
    {fs : α → ℕ} (hs : ComputableInPolyTime ea unaryUnit fs) :
    ComputableInPolyTime ea encodeBool (fun x ↦ hasPrevSlot (fI x) (fs x)) :=
  hs.exists_lt (peq (c_slotElem (pfst.comp hI) psnd) (c_slotElem (pfst.comp hI) (pfst.comp hs)))

private lemma c_pairIdx [Finite αΓ] (hI : ComputableInPolyTime ea encodeExactThreeCover fI)
    {fs : α → ℕ} (hs : ComputableInPolyTime ea unaryUnit fs) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ pairIdx (fI x) (fs x)) :=
  hs.count_lt (c_hasNextSlot (pfst.comp hI) psnd)

private lemma c_prevSlot [Finite αΓ] (hI : ComputableInPolyTime ea encodeExactThreeCover fI)
    {fs : α → ℕ} (hs : ComputableInPolyTime ea unaryUnit fs) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ prevSlot (fI x) (fs x)) :=
  hs.count_lt ((pfst.comp hs).exists_lt ((plt (pfst.comp psnd) psnd).and
    (peq (c_slotElem ((pfst.comp pfst).comp hI) psnd)
      (c_slotElem ((pfst.comp pfst).comp hI) ((pfst.comp pfst).comp hs)))))

/-- `coreM` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_coreM [Finite αΓ]
    (hI : ComputableInPolyTime ea encodeExactThreeCover fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ coreM (fI x)) :=
  padd (c_numTriples hI) (pmul (pconst 2) (psub (pmul (pconst 3) (c_numTriples hI)) (c_numElts hI)))

/-- `coreN` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_coreN [Finite αΓ]
    (hI : ComputableInPolyTime ea encodeExactThreeCover fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ coreN (fI x)) :=
  padd (pmul (pconst 3) (c_numTriples hI))
    (pmul (pconst 2) (psub (pmul (pconst 3) (c_numTriples hI)) (c_numElts hI)))

/-- `degE` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_degE [Finite αΓ]
    (hI : ComputableInPolyTime ea encodeExactThreeCover fI)
    {fe : α → ℕ} (he : ComputableInPolyTime ea unaryUnit fe) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ degE (fI x) (fe x)) :=
  (ComputableInPolyTime.ite (plt he (pmul (pconst 3) (c_numTriples hI)))
    (padd (padd (pconst 1) (ComputableInPolyTime.ite (c_hasPrevSlot hI he) (pconst 1) (pconst 0)))
      (ComputableInPolyTime.ite (c_hasNextSlot hI he) (pconst 1) (pconst 0)))
    (pconst 2)).of_eq fun _ ↦ by dsimp only [degE]; simp

/-- `occJ` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_occJ [Finite αΓ]
    (hI : ComputableInPolyTime ea encodeExactThreeCover fI)
    {fe ft : α → ℕ} (he : ComputableInPolyTime ea unaryUnit fe)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ occJ (fI x) (fe x) (ft x)) :=
  let hm := c_numTriples hI; let h3m := pmul (pconst 3) hm
  (ComputableInPolyTime.ite (plt he h3m)
    (ComputableInPolyTime.ite (peq ht (pconst 0)) (pdiv he (pconst 3))
      (ComputableInPolyTime.ite (peq ht (pconst 1))
        (ComputableInPolyTime.ite (c_hasPrevSlot hI he)
          (padd (padd hm (pmul (pconst 2) (c_pairIdx hI (c_prevSlot hI he)))) (pconst 1))
          (padd hm (pmul (pconst 2) (c_pairIdx hI he))))
        (padd hm (pmul (pconst 2) (c_pairIdx hI he)))))
    (padd (padd hm (pmul (pconst 2) (pdiv (psub he h3m) (pconst 2))))
      (ComputableInPolyTime.ite (peq ht (pconst 0)) (pconst 0) (pconst 1)))).of_eq fun _ ↦ by
    dsimp only [occJ]; simp

/-- `occR` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_occR [Finite αΓ]
    (hI : ComputableInPolyTime ea encodeExactThreeCover fI)
    {fe ft : α → ℕ} (he : ComputableInPolyTime ea unaryUnit fe)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ occR (fI x) (fe x) (ft x)) :=
  (ComputableInPolyTime.ite (plt he (pmul (pconst 3) (c_numTriples hI)))
    (ComputableInPolyTime.ite (peq ht (pconst 0)) (pmod he (pconst 3)) (pconst 0))
    (padd (pconst 1) (pmod (psub he (pmul (pconst 3) (c_numTriples hI))) (pconst 2)))).of_eq
    fun _ ↦ by dsimp only [occR]; simp

/-- `isCoreX3C` is computable in deterministic polynomial time under `encodeExactThreeCover`. -/
theorem computableInPolyTime_isCoreX3C :
    ComputableInPolyTime encodeExactThreeCover encodeBool isCoreX3C := by
  have hid := computableInPolyTime_id encodeExactThreeCover
  have hall : ComputableInPolyTime encodeExactThreeCover encodeBool allEltsCovered :=
    (c_numElts hid).forall_lt ((c_numTriples (pfst.comp hid)).exists_lt
      (((peq (pfst.comp psnd) (c_a1 ((pfst.comp pfst).comp hid) psnd)).or
        (peq (pfst.comp psnd) (c_a2 ((pfst.comp pfst).comp hid) psnd))).or
        (peq (pfst.comp psnd) (c_a3 ((pfst.comp pfst).comp hid) psnd))))
  exact ((computableInPolyTime_isCanonical_exactThreeCover.and
    (peq (c_numElts hid) (pconst 0)).not).and hall).of_eq fun _ ↦ rfl

end PolyHelpers

end Computability
