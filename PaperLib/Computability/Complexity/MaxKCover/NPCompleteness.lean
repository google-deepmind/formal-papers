module

public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.MaxKCover.Defs

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{NP}$-Completeness of the Max-$k$-Cover Decision Problem

Establishes $\mathrm{NP}$ membership
(`PaperLib.Computability.Complexity.MaxKCover.maxKCoverDecisionLanguage_inNP`),
Karp's polynomial-time reduction from Independent Set
(`PaperLib.Computability.Complexity.MaxKCover.independentSetToMaxKCover`), and unconditional
$\mathrm{NP}$-completeness of the Max-$k$-Cover decision language
(`PaperLib.Computability.Complexity.MaxKCover.maxKCoverDecisionLanguage_isNPHard`,
`PaperLib.Computability.Complexity.MaxKCover.maxKCoverDecisionLanguage_isNPComplete`) strictly
under standard Lean axioms.

## Main declarations

- **$\mathrm{NP}$ membership & Karp reduction**:
  `PaperLib.Computability.Complexity.MaxKCover.maxKCoverDecisionLanguage_inNP`,
  `PaperLib.Computability.Complexity.MaxKCover.independentSetToMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_independentSetToMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.independentSetToMaxKCover_mem_iff`,
  `MaxKCover.polyTimeManyOneReducible_independentSet_maxKCoverDecision`
  (in `PaperLib.Computability.Complexity`),
  `PaperLib.Computability.Complexity.MaxKCover.maxKCoverDecisionLanguage_isNPHard`,
  `PaperLib.Computability.Complexity.MaxKCover.maxKCoverDecisionLanguage_isNPComplete`,
  `PaperLib.Computability.Complexity.MaxKCover.inP_maxKCoverDecisionLanguage_iff_eq`,
  `PaperLib.Computability.Complexity.MaxKCover.independentSetToMaxKCover_yesWitness_mem`,
  `PaperLib.Computability.Complexity.MaxKCover.independentSetToMaxKCover_noWitness_not_mem`.

## References

* Marina Drygala, Silvio Lattanzi, Andreas Maggiori, Miltiadis Stouras, Ola Svensson, et al.,
  *Data-Driven Solution Portfolios*, arXiv:2412.00717 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability.Complexity.MaxKCover
open _root_.Computability

/-! ### Local Combinators and List/Finset Indexing Helpers -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

private lemma getElem?_flatMap_of_length_eq {α β : Type*} (xs : List α) (f : α → List β) (n : ℕ)
    (hlen : ∀ x ∈ xs, (f x).length = n) {i j : ℕ} (hi : i < xs.length) (hj : j < n) :
    (xs.flatMap f)[i * n + j]? = (f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : (f x).length = n := hlen x List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (hx ▸ hj)]
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show (i' + 1) * n + j = (f x).length + (i' * n + j) by rw [hx, Nat.succ_mul]; omega,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (fun y hy ↦ hlen y (List.mem_cons_of_mem x hy)) hi'

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_of_length_eq (List.finRange G.1) _ G.1 (by simp) (by simp) j.isLt]
  simp

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private lemma list_filter_range_length_eq_card (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ((Finset.range n).filter fun i ↦ p i = true).card := by
  have hnodup : ((List.range n).filter p).Nodup := (List.nodup_range).filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext i; simp

/-! ### Section 1: $\mathrm{NP}$ Membership of the Max-$k$-Cover Decision Language -/

/-- The Max-$k$-Cover decision language belongs to `InNP encodeMaxKCoverDecision`. -/
theorem maxKCoverDecisionLanguage_inNP :
    InNP encodeMaxKCoverDecision maxKCoverDecisionLanguage := by
  let enc := encodeProdList encodeMaxKCoverDecision (id : List Bool → List Bool)
  let encJ := encodeProdList enc unaryUnit
  let encJI := encodeProdList encJ unaryUnit
  have hI : ComputableInPolyTime enc encodeMaxKCover
      (fun q : (MaxKCoverInstance × ℕ) × List Bool ↦ q.1.1) :=
    pfst.comp computableInPolyTime_maxKCoverDecision_fst
  have ht : ComputableInPolyTime enc unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × List Bool ↦ q.1.2) :=
    pfst.comp computableInPolyTime_maxKCoverDecision_snd
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : (MaxKCoverInstance × ℕ) × List Bool ↦ q.2) := psnd
  have hn : ComputableInPolyTime enc unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × List Bool ↦ q.1.1.n) :=
    hI.comp computableInPolyTime_maxKCover_n
  have hm : ComputableInPolyTime enc unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × List Bool ↦ q.1.1.m) :=
    hI.comp computableInPolyTime_maxKCover_m
  have hk : ComputableInPolyTime enc unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × List Bool ↦ q.1.1.k) :=
    hI.comp computableInPolyTime_maxKCover_k
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : (MaxKCoverInstance × ℕ) × List Bool ↦ q.1.1.incidenceBits) :=
    hI.comp computableInPolyTime_maxKCover_incidenceBits
  have hchkLen := peq (hw.comp (computableInPolyTime_length (id : List Bool → List Bool))) hm
  have hcntJ : ComputableInPolyTime enc unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × List Bool ↦
        ((List.range q.1.1.m).filter (fun i ↦ q.2.getD i false)).length) :=
    hm.count_lt (pgetD (pfst.comp hw) psnd)
  have hchkK := ple hcntJ hk
  have hwJI : ComputableInPolyTime encJI (id : List Bool → List Bool)
      (fun r ↦ r.1.1.2) := (pfst.comp pfst).comp hw
  have hbitsJI : ComputableInPolyTime encJI (id : List Bool → List Bool)
      (fun r ↦ r.1.1.1.1.incidenceBits) := (pfst.comp pfst).comp hbits
  have hnJI : ComputableInPolyTime encJI unaryUnit (fun r ↦ r.1.1.1.1.n) :=
    (pfst.comp pfst).comp hn
  have hjJI : ComputableInPolyTime encJI unaryUnit
      (fun r : (((MaxKCoverInstance × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.2) := pfst.comp psnd
  have hiJI : ComputableInPolyTime encJI unaryUnit
      (fun r : (((MaxKCoverInstance × ℕ) × List Bool) × ℕ) × ℕ ↦ r.2) := psnd
  have hhit := (pgetD hwJI hiJI).and (pgetD hbitsJI (padd (pmul hiJI hnJI) hjJI))
  have hcovElem := (pfst.comp hm).exists_lt hhit
  have hcntCov : ComputableInPolyTime enc unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × List Bool ↦
        ((List.range q.1.1.n).filter fun j ↦
          (List.range q.1.1.m).any fun i ↦
            q.2.getD i false && q.1.1.incidenceBits.getD (i * q.1.1.n + j) false).length) :=
    hn.count_lt hcovElem
  have hchkCov := ple ht hcntCov
  refine inNP_iff.mpr ⟨Polynomial.X, _, (hchkLen.and hchkK).and hchkCov, fun ⟨I, t⟩ ↦ ?_⟩
  rw [mem_maxKCoverDecisionLanguage_iff_exists]
  simp only [Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨J, hJ, hcov⟩
    let w : List Bool := (List.range I.m).map fun i ↦ decide (i ∈ J)
    have hw_len : w.length = I.m := by simp [w]
    have hw_le : w.length ≤ (encodeMaxKCoverDecision (I, t)).length := by
      rw [hw_len, length_encodeMaxKCoverDecision]; dsimp only; omega
    have hw_getD : ∀ i, i < I.m → w.getD i false = decide (i ∈ J) := fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w, hi])]; simp [w]
    have hcard_eq :
        ((List.range I.m).filter fun i ↦ w.getD i false).length = J.card := by
      rw [list_filter_range_length_eq_card]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨hi, h⟩ ↦ ?_, fun hiJ ↦ ?_⟩
      · rw [hw_getD i hi, decide_eq_true_eq] at h; exact h
      · have him := ((I.isFeasible_iff J).mp hJ).1 i hiJ
        exact ⟨him, by rw [hw_getD i him]; simp [hiJ]⟩
    have hcov_eq :
        ((List.range I.n).filter fun j ↦
          (List.range I.m).any fun i ↦
            w.getD i false && I.incidenceBits.getD (i * I.n + j) false).length =
          I.coverCard J := by
      rw [list_filter_range_length_eq_card, I.coverCard_def,
        ← Finset.card_image_of_injective (I.coverSet J) Fin.val_injective]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_range, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, Finset.mem_image, I.mem_coverSet_iff]
      constructor
      · rintro ⟨hj, i, hi, hwi, hbit⟩
        rw [hw_getD i hi, decide_eq_true_eq] at hwi
        rw [I.getD_incidenceBits hi hj, decide_eq_true_eq] at hbit
        exact ⟨⟨j, hj⟩, ⟨⟨i, hi⟩, hwi, hbit⟩, rfl⟩
      · rintro ⟨⟨j', hj'⟩, ⟨⟨i, hi⟩, hiJ, hjmem⟩, rfl⟩
        exact ⟨hj', i, hi, by rw [hw_getD i hi]; simpa using hiJ,
          by rw [I.getD_incidenceBits hi hj']; simpa using hjmem⟩
    exact ⟨w, hw_le, ⟨hw_len, hcard_eq ▸ ((I.isFeasible_iff J).mp hJ).2⟩, hcov_eq ▸ hcov⟩
  · rintro ⟨w, _, ⟨_, hcard⟩, hcov⟩
    let J : Finset ℕ := (Finset.range I.m).filter fun i ↦ w.getD i false = true
    have hJ_feas : I.IsFeasible J := by
      refine (I.isFeasible_iff J).mpr ⟨fun i hi ↦ ?_, ?_⟩
      · exact Finset.mem_range.mp (Finset.mem_of_mem_filter _ hi)
      · rwa [list_filter_range_length_eq_card] at hcard
    have hcov_eq :
        ((List.range I.n).filter fun j ↦
          (List.range I.m).any fun i ↦
            w.getD i false && I.incidenceBits.getD (i * I.n + j) false).length =
          I.coverCard J := by
      rw [list_filter_range_length_eq_card, I.coverCard_def,
        ← Finset.card_image_of_injective (I.coverSet J) Fin.val_injective]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_range, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, Finset.mem_image, I.mem_coverSet_iff]
      constructor
      · rintro ⟨hj, i, hi, hwi, hbit⟩
        rw [I.getD_incidenceBits hi hj, decide_eq_true_eq] at hbit
        exact ⟨⟨j, hj⟩, ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hwi⟩, hbit⟩,
          rfl⟩
      · rintro ⟨⟨j', hj'⟩, ⟨⟨i, hi⟩, hiJ, hjmem⟩, rfl⟩
        exact ⟨hj', i, hi, (Finset.mem_filter.mp hiJ).2,
          by rw [I.getD_incidenceBits hi hj']; simpa using hjmem⟩
    exact ⟨J, hJ_feas, hcov_eq ▸ hcov⟩

/-! ### Section 2: Karp Reduction and $\mathrm{NP}$-Completeness -/

/-- Karp's polynomial-time reduction from `IndependentSetInstance` to `MaxKCoverInstance × ℕ`.
When `1 ≤ inst.2 ≤ inst.1.1` (with `V := inst.1.1`), sets `n := V * V`, `m := V`,
`k := V - inst.2`, target `t := #{p : Fin (V * V) | G.Adj (p / V) (p % V)}`, and covers
directed-edge slots incident to each vertex `v : Fin V`; handles `inst.2 = 0` and `V < inst.2`
by canonical trivial yes- and no-instances. -/
noncomputable def independentSetToMaxKCover (inst : IndependentSetInstance) :
    MaxKCoverInstance × ℕ :=
  let _ := Classical.decRel inst.1.2.Adj
  if inst.2 = 0 then
    (⟨0, 0, Fin.elim0, 0⟩, 0)
  else if inst.1.1 < inst.2 then
    (⟨1, 0, Fin.elim0, 0⟩, 1)
  else
    let V := inst.1.1
    (⟨V * V, V,
      fun v ↦ Finset.univ.filter fun p : Fin (V * V) ↦
        inst.1.2.Adj ⟨p.val / V, Nat.div_lt_of_lt_mul p.isLt⟩
          ⟨p.val % V, Nat.mod_lt p.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt))⟩ ∧
        (p.val / V = v.val ∨ p.val % V = v.val),
      V - inst.2⟩,
     (Finset.univ.filter fun p : Fin (V * V) ↦
        inst.1.2.Adj ⟨p.val / V, Nat.div_lt_of_lt_mul p.isLt⟩
          ⟨p.val % V, Nat.mod_lt p.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt))⟩).card)

lemma independentSetToMaxKCover_def (inst : IndependentSetInstance) :
    independentSetToMaxKCover inst =
      (let _ := Classical.decRel inst.1.2.Adj
      if inst.2 = 0 then
        (⟨0, 0, Fin.elim0, 0⟩, 0)
      else if inst.1.1 < inst.2 then
        (⟨1, 0, Fin.elim0, 0⟩, 1)
      else
        let V := inst.1.1
        (⟨V * V, V,
          fun v ↦ Finset.univ.filter fun p : Fin (V * V) ↦
            inst.1.2.Adj ⟨p.val / V, Nat.div_lt_of_lt_mul p.isLt⟩
              ⟨p.val % V,
                Nat.mod_lt p.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt))⟩ ∧
            (p.val / V = v.val ∨ p.val % V = v.val),
          V - inst.2⟩,
         (Finset.univ.filter fun p : Fin (V * V) ↦
            inst.1.2.Adj ⟨p.val / V, Nat.div_lt_of_lt_mul p.isLt⟩
              ⟨p.val % V, Nat.mod_lt p.val
                (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt))⟩).card)) := by
  rfl

@[simp, grind =]
lemma independentSetToMaxKCover_zero (G : SimpleGraph.FinGraph) :
    independentSetToMaxKCover (G, 0) = (⟨0, 0, Fin.elim0, 0⟩, 0) := by
  rw [independentSetToMaxKCover_def]; simp

@[simp, grind =]
lemma independentSetToMaxKCover_of_lt {inst : IndependentSetInstance}
    (hs0 : inst.2 ≠ 0) (hlt : inst.1.1 < inst.2) :
    independentSetToMaxKCover inst = (⟨1, 0, Fin.elim0, 0⟩, 1) := by
  rw [independentSetToMaxKCover_def]; simp [hs0, hlt]

private lemma encodeFinGraph_getD_div_mod (G : SimpleGraph.FinGraph) (p : Fin (G.1 * G.1)) :
    (SimpleGraph.encodeFinGraph G).getD p.val false =
      let _ := Classical.decRel G.2.Adj
      decide (G.2.Adj ⟨p.val / G.1, Nat.div_lt_of_lt_mul p.isLt⟩
        ⟨p.val % G.1, Nat.mod_lt p.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt))⟩) := by
  let i : Fin G.1 := ⟨p.val / G.1, Nat.div_lt_of_lt_mul p.isLt⟩
  let j : Fin G.1 :=
      ⟨p.val % G.1, Nat.mod_lt p.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt))⟩
  have hij : i.val * G.1 + j.val = p.val := by
    have hdiv := Nat.div_add_mod p.val G.1
    rw [Nat.mul_comm] at hdiv
    exact hdiv
  simpa [i, j, hij] using encodeFinGraph_getD_entry G i j

/-- Karp's reduction `independentSetToMaxKCover` is computable in deterministic polynomial time
from `encodeIndependentSet` to `encodeMaxKCoverDecision`. -/
theorem computableInPolyTime_independentSetToMaxKCover :
    ComputableInPolyTime encodeIndependentSet encodeMaxKCoverDecision
      independentSetToMaxKCover := by
  let hV := computableInPolyTime_numVertices_independentSet
  let hs := computableInPolyTime_target_independentSet
  let hG := computableInPolyTime_graph_independentSet
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun inst ↦ SimpleGraph.encodeFinGraph inst.1) := hG.comp hbits0
  let hs0 := peq hs (pconst 0)
  let hlt := plt hV hs
  let hV2 := pmul hV hV
  let fn : IndependentSetInstance → ℕ :=
    fun inst ↦ if decide (inst.2 = 0) then 0 else if decide (inst.1.1 < inst.2) then 1 else
      inst.1.1 * inst.1.1
  let fm : IndependentSetInstance → ℕ :=
    fun inst ↦ if decide (inst.2 = 0) then 0 else if decide (inst.1.1 < inst.2) then 0 else
      inst.1.1
  let fk : IndependentSetInstance → ℕ :=
    fun inst ↦ if decide (inst.2 = 0) then 0 else if decide (inst.1.1 < inst.2) then 0 else
      inst.1.1 - inst.2
  have hfn : ComputableInPolyTime encodeIndependentSet unaryUnit fn :=
    ComputableInPolyTime.ite hs0 (pconst 0) (ComputableInPolyTime.ite hlt (pconst 1) hV2)
  have hfm : ComputableInPolyTime encodeIndependentSet unaryUnit fm :=
    ComputableInPolyTime.ite hs0 (pconst 0) (ComputableInPolyTime.ite hlt (pconst 0) hV)
  have hfk : ComputableInPolyTime encodeIndependentSet unaryUnit fk :=
    ComputableInPolyTime.ite hs0 (pconst 0)
      (ComputableInPolyTime.ite hlt (pconst 0) (psub hV hs))
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    (pfst.comp pfst).comp hbits
  have hV_2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.1.1) := (pfst.comp pfst).comp hV
  have hv_2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hp_2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hcell := (pgetD hbits2 hp_2).and
    ((peq (pdiv hp_2 hV_2) hv_2).or (peq (pmod hp_2 hV_2) hv_2))
  have hrow := (pfst.comp hV2).build_bool_list hcell
  have hfb_main := hV.build_flatMap_bool hrow
  let fb : IndependentSetInstance → List Bool :=
    fun inst ↦ if decide (inst.2 = 0) then [] else if decide (inst.1.1 < inst.2) then [] else
      (List.range inst.1.1).flatMap fun v ↦
        (List.range (inst.1.1 * inst.1.1)).map fun p ↦
          (SimpleGraph.encodeFinGraph inst.1).getD p false &&
            (decide (p / inst.1.1 = v) || decide (p % inst.1.1 = v))
  have hfb : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool) fb :=
    ComputableInPolyTime.ite hs0 (pconst []) (ComputableInPolyTime.ite hlt (pconst []) hfb_main)
  have hfst : ComputableInPolyTime encodeIndependentSet encodeMaxKCover
      (fun inst ↦ (independentSetToMaxKCover inst).1) := by
    refine PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.mkMaxKCover
      hfn hfm hfb hfk ?_ ?_ ?_ ?_
    · intro inst; rw [independentSetToMaxKCover_def]
      dsimp only [fn]; by_cases h0 : inst.2 = 0 <;> [simp [h0]; skip]
      by_cases h1 : inst.1.1 < inst.2 <;> simp [h0, h1]
    · intro inst; rw [independentSetToMaxKCover_def]
      dsimp only [fm]; by_cases h0 : inst.2 = 0 <;> [simp [h0]; skip]
      by_cases h1 : inst.1.1 < inst.2 <;> simp [h0, h1]
    · intro inst; rw [independentSetToMaxKCover_def]
      dsimp only [fb]
      by_cases h0 : inst.2 = 0
      · simp [h0, MaxKCoverInstance.incidenceBits_def]
      · by_cases h1 : inst.1.1 < inst.2
        · simp [h0, h1, MaxKCoverInstance.incidenceBits_def]
        · simp only [h0, h1, ↓reduceIte, decide_false, Bool.false_eq_true]
          rw [MaxKCoverInstance.incidenceBits_def]
          refine flatMap_finRange_eq_range inst.1.1 _ _ fun v ↦ ?_
          refine map_finRange_eq_range (inst.1.1 * inst.1.1) _ _ fun p ↦ ?_
          rw [encodeFinGraph_getD_div_mod inst.1 p]
          classical
          apply Bool.eq_iff_iff.mpr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Bool.and_eq_true, Bool.or_eq_true]
    · intro inst; rw [independentSetToMaxKCover_def]
      dsimp only [fk]; by_cases h0 : inst.2 = 0 <;> [simp [h0]; skip]
      by_cases h1 : inst.1.1 < inst.2 <;> simp [h0, h1]
  have hcnt_edges : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun inst ↦ ((List.range (inst.1.1 * inst.1.1)).filter fun p ↦
        (SimpleGraph.encodeFinGraph inst.1).getD p false).length) :=
    hV2.count_lt (pgetD (pfst.comp hbits) psnd)
  let ft : IndependentSetInstance → ℕ :=
    fun inst ↦ if decide (inst.2 = 0) then 0 else if decide (inst.1.1 < inst.2) then 1 else
      ((List.range (inst.1.1 * inst.1.1)).filter fun p ↦
        (SimpleGraph.encodeFinGraph inst.1).getD p false).length
  have hft : ComputableInPolyTime encodeIndependentSet unaryUnit ft :=
    ComputableInPolyTime.ite hs0 (pconst 0) (ComputableInPolyTime.ite hlt (pconst 1) hcnt_edges)
  have hsnd : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun inst ↦ (independentSetToMaxKCover inst).2) := by
    refine hft.of_eq fun inst ↦ ?_
    rw [independentSetToMaxKCover_def]
    dsimp only [ft]
    by_cases h0 : inst.2 = 0
    · simp [h0]
    · by_cases h1 : inst.1.1 < inst.2
      · simp [h0, h1]
      · simp only [h0, h1, ↓reduceIte, decide_false, Bool.false_eq_true]
        rw [list_filter_range_length_eq_card]
        let _ := Classical.decRel inst.1.2.Adj
        let D : Finset (Fin (inst.1.1 * inst.1.1)) :=
          Finset.univ.filter fun p : Fin (inst.1.1 * inst.1.1) ↦
            inst.1.2.Adj ⟨p.val / inst.1.1, Nat.div_lt_of_lt_mul p.isLt⟩
              ⟨p.val % inst.1.1,
                Nat.mod_lt p.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt))⟩
        change _ = D.card
        rw [← Finset.card_image_of_injective D Fin.val_injective]
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
          true_and, D]
        constructor
        · rintro ⟨hp, hbit⟩
          refine ⟨⟨p, hp⟩, ?_, rfl⟩
          have hget := encodeFinGraph_getD_div_mod inst.1 ⟨p, hp⟩
          change (SimpleGraph.encodeFinGraph inst.1).getD p false = _ at hget
          rw [hget, decide_eq_true_eq] at hbit
          exact hbit
        · rintro ⟨⟨p', hp'⟩, hadj, rfl⟩
          refine ⟨hp', ?_⟩
          have hget := encodeFinGraph_getD_div_mod inst.1 ⟨p', hp'⟩
          change (SimpleGraph.encodeFinGraph inst.1).getD p' false = _ at hget
          rw [hget, decide_eq_true_eq]
          exact hadj
  have hid : ComputableInPolyTime (encodeProdList encodeMaxKCover unaryUnit)
      encodeMaxKCoverDecision (id : MaxKCoverInstance × ℕ → MaxKCoverInstance × ℕ) :=
    (computableInPolyTime_id
      (id : List MaxKCoverDecisionAlphabet → List MaxKCoverDecisionAlphabet)).reencode
        fun p ↦ by rw [encodeMaxKCoverDecision_def]; rfl
  exact ((hfst.prodMk hsnd).comp hid).of_eq fun _ ↦ rfl

/-- Exact soundness and completeness of Karp's Independent-Set-to-Max-$k$-Cover reduction:
`independentSetToMaxKCover inst ∈ maxKCoverDecisionLanguage` if and only if
`inst ∈ independentSetLanguage`. -/
theorem independentSetToMaxKCover_mem_iff (inst : IndependentSetInstance) :
    independentSetToMaxKCover inst ∈ maxKCoverDecisionLanguage ↔
      inst ∈ independentSetLanguage := by
  by_cases hs0 : inst.2 = 0
  · rcases inst with ⟨G, s⟩; dsimp only at hs0; subst hs0
    rw [independentSetToMaxKCover_zero, mem_maxKCoverDecisionLanguage_iff]
    exact ⟨fun _ ↦ zero_mem_independentSetLanguage G, fun _ ↦ Nat.zero_le _⟩
  · by_cases hlt : inst.1.1 < inst.2
    · rw [independentSetToMaxKCover_of_lt hs0 hlt, mem_maxKCoverDecisionLanguage_iff_exists]
      constructor
      · rintro ⟨J, hJ, hcov⟩
        have hJ_empty : J = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦ by
          have hlt0 := ((⟨1, 0, Fin.elim0, 0⟩ : MaxKCoverInstance).isFeasible_iff J).mp hJ |>.1
            i hi
          dsimp only at hlt0; omega
        subst hJ_empty
        simp at hcov
      · intro hmem
        rcases (mem_independentSetLanguage_iff).mp hmem with ⟨A, hA⟩
        have hle : A.card ≤ inst.1.1 := by simpa using A.card_le_univ
        have hcard := hA.card_eq
        omega
    · rw [independentSetToMaxKCover_def]
      simp only [hs0, hlt, ↓reduceIte]
      classical
      let V := inst.1.1
      let G := inst.1.2
      let s := inst.2
      let I : MaxKCoverInstance :=
        ⟨V * V, V,
          fun v ↦ Finset.univ.filter fun p : Fin (V * V) ↦
            G.Adj ⟨p.val / V, Nat.div_lt_of_lt_mul p.isLt⟩
              ⟨p.val % V, Nat.mod_lt p.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt))⟩ ∧
            (p.val / V = v.val ∨ p.val % V = v.val),
          V - s⟩
      let D : Finset (Fin (V * V)) :=
        Finset.univ.filter fun p : Fin (V * V) ↦
          G.Adj ⟨p.val / V, Nat.div_lt_of_lt_mul p.isLt⟩
            ⟨p.val % V, Nat.mod_lt p.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt))⟩
      have hcov_sub : ∀ J : Finset ℕ, I.coverSet J ⊆ D := by
        intro J p hp
        rcases (I.mem_coverSet_iff J p).mp hp with ⟨v, _, hpv⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hpv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpv.1⟩
      have hcard_ge_iff : ∀ J : Finset ℕ, D.card ≤ I.coverCard J ↔ D ⊆ I.coverSet J := by
        intro J
        refine ⟨fun hle ↦ ?_, fun hsub ↦ Finset.card_le_card hsub⟩
        have heq := Finset.eq_of_subset_of_card_le (hcov_sub J)
          (by simpa [I.coverCard_def] using hle)
        exact heq.symm.subset
      have hD_sub_iff : ∀ J : Finset ℕ,
          D ⊆ I.coverSet J ↔ ∀ u w : Fin V, G.Adj u w → u.val ∈ J ∨ w.val ∈ J := by
        intro J
        constructor
        · intro hsub u w hadj
          have hpos : 0 < V := Nat.zero_lt_of_lt u.isLt
          have hp_lt : u.val * V + w.val < V * V := by nlinarith [u.isLt, w.isLt]
          let p : Fin (V * V) := ⟨u.val * V + w.val, hp_lt⟩
          have hp_div : p.val / V = u.val := by
            dsimp only [p]
            rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt w.isLt, Nat.add_zero]
          have hp_mod : p.val % V = w.val := by
            dsimp only [p]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
          have hpD : p ∈ D := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
            have hu : (⟨p.val / V, Nat.div_lt_of_lt_mul p.isLt⟩ : Fin V) = u := Fin.ext hp_div
            have hw : (⟨p.val % V, Nat.mod_lt p.val
                (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt))⟩ : Fin V) = w := Fin.ext hp_mod
            rw [hu, hw]; exact hadj
          rcases (I.mem_coverSet_iff J p).mp (hsub hpD) with ⟨v, hvJ, hpv⟩
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hpv
          rcases hpv.2 with heq | heq
          · left; rw [← hp_div, heq]; exact hvJ
          · right; rw [← hp_mod, heq]; exact hvJ
        · intro hvc p hpD
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hpD
          let u : Fin V := ⟨p.val / V, Nat.div_lt_of_lt_mul p.isLt⟩
          let w : Fin V :=
            ⟨p.val % V, Nat.mod_lt p.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt))⟩
          rcases hvc u w hpD with huJ | hwJ
          · exact (I.mem_coverSet_iff J p).mpr
              ⟨u, huJ, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpD, Or.inl rfl⟩⟩
          · exact (I.mem_coverSet_iff J p).mpr
              ⟨w, hwJ, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpD, Or.inr rfl⟩⟩
      rw [mem_maxKCoverDecisionLanguage_iff_exists,
        mem_independentSetLanguage_iff_exists_isIndepSet_le]
      change (∃ J, I.IsFeasible J ∧ D.card ≤ I.coverCard J) ↔ _
      constructor
      · rintro ⟨J, hJ, hcov⟩
        obtain ⟨hJ_lt, hJ_card⟩ := (I.isFeasible_iff J).mp hJ
        have hvc := (hD_sub_iff J).mp ((hcard_ge_iff J).mp hcov)
        let Jfin : Finset (Fin V) := Finset.univ.filter fun v : Fin V ↦ v.val ∈ J
        have himg : Jfin.image Fin.val = J := by
          ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Jfin]
          exact ⟨fun ⟨v, hv, heq⟩ ↦ heq ▸ hv, fun hi ↦ ⟨⟨i, hJ_lt i hi⟩, hi, rfl⟩⟩
        have hJfin_card : Jfin.card = J.card := by
          rw [← himg, Finset.card_image_of_injective Jfin Fin.val_injective]
        let A : Finset (Fin V) := Jfinᶜ
        have hA_card : s ≤ A.card := by
          have hsum := Finset.card_add_card_compl Jfin
          simp only [Fintype.card_fin] at hsum
          change Jfin.card + A.card = V at hsum
          change J.card ≤ V - s at hJ_card
          omega
        refine ⟨A, ?_, hA_card⟩
        intro u hu v hv _ hadj
        simp only [Finset.mem_coe, A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and, Jfin] at hu hv
        rcases hvc u v hadj with huJ | hwJ
        · exact hu huJ
        · exact hv hwJ
      · rintro ⟨A, hA_indep, hsA⟩
        let J : Finset ℕ := (Aᶜ).image Fin.val
        have hJ_feas : I.IsFeasible J := by
          refine (I.isFeasible_iff J).mpr ⟨fun i hi ↦ ?_, ?_⟩
          · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi; exact v.isLt
          · rw [Finset.card_image_of_injective Aᶜ Fin.val_injective]
            have hsum := Finset.card_add_card_compl A
            simp only [Fintype.card_fin] at hsum
            change A.card + Aᶜ.card = V at hsum
            change s ≤ A.card at hsA
            change Aᶜ.card ≤ V - s
            omega
        have hvc : ∀ u w : Fin V, G.Adj u w → u.val ∈ J ∨ w.val ∈ J := fun u w hadj ↦ by
          by_contra hneither
          simp only [not_or, J, Finset.mem_image, Finset.mem_compl, not_exists, not_and]
            at hneither
          have huA : u ∈ (A : Set (Fin V)) := by
            by_contra hu
            exact hneither.1 u hu rfl
          have hwA : w ∈ (A : Set (Fin V)) := by
            by_contra hw
            exact hneither.2 w hw rfl
          exact hA_indep huA hwA (G.ne_of_adj hadj) hadj
        exact ⟨J, hJ_feas, (hcard_ge_iff J).mpr ((hD_sub_iff J).mpr hvc)⟩

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`maxKCoverDecisionLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_maxKCoverDecision :
    PolyTimeManyOneReducible encodeIndependentSet encodeMaxKCoverDecision
      independentSetLanguage maxKCoverDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToMaxKCover, computableInPolyTime_independentSetToMaxKCover,
      fun inst ↦ (independentSetToMaxKCover_mem_iff inst).symm⟩

/-- `maxKCoverDecisionLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeMaxKCoverDecision`. -/
theorem maxKCoverDecisionLanguage_isNPHard :
    IsNPHard encodeMaxKCoverDecision maxKCoverDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_maxKCoverDecision)

/-- **Karp's Theorem for Max-$k$-Cover**: `maxKCoverDecisionLanguage` is unconditionally
$\mathrm{NP}$-complete under `encodeMaxKCoverDecision`. -/
theorem maxKCoverDecisionLanguage_isNPComplete :
    IsNPComplete encodeMaxKCoverDecision maxKCoverDecisionLanguage :=
  isNPComplete_iff.mpr ⟨maxKCoverDecisionLanguage_inNP, maxKCoverDecisionLanguage_isNPHard⟩

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Max-$k$-Cover**:
`maxKCoverDecisionLanguage` belongs to `InP encodeMaxKCoverDecision` if and only if
`InP encodeMaxKCoverDecision` and `InNP encodeMaxKCoverDecision` coincide on all languages over
`MaxKCoverInstance × ℕ`. -/
theorem inP_maxKCoverDecisionLanguage_iff_eq :
    InP encodeMaxKCoverDecision maxKCoverDecisionLanguage ↔
      {S : Set (MaxKCoverInstance × ℕ) | InP encodeMaxKCoverDecision S} =
        {S : Set (MaxKCoverInstance × ℕ) | InNP encodeMaxKCoverDecision S} :=
  maxKCoverDecisionLanguage_isNPComplete.inP_iff_eq

/-- Concrete positive reduction witness: `independentSetToMaxKCover yesWitnessIndependentSet`
belongs to `maxKCoverDecisionLanguage`. -/
theorem independentSetToMaxKCover_yesWitness_mem :
    independentSetToMaxKCover yesWitnessIndependentSet ∈ maxKCoverDecisionLanguage :=
  (independentSetToMaxKCover_mem_iff yesWitnessIndependentSet).mpr yesWitnessIndependentSet_mem

/-- Concrete negative reduction witness: `independentSetToMaxKCover noWitnessIndependentSet`
does not belong to `maxKCoverDecisionLanguage`. -/
theorem independentSetToMaxKCover_noWitness_not_mem :
    independentSetToMaxKCover noWitnessIndependentSet ∉ maxKCoverDecisionLanguage :=
  fun h ↦
    noWitnessIndependentSet_not_mem
      ((independentSetToMaxKCover_mem_iff noWitnessIndependentSet).mp h)

end PaperLib.Computability.Complexity.MaxKCover
