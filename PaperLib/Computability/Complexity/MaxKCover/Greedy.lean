module

public import PaperLib.Computability.Complexity.MaxKCover.Defs
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Deterministic Lexicographic Greedy Algorithm for Maximum $k$-Coverage

Defines the marginal coverage gain
(`PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.marginalGain`), the
deterministic lexicographic marginal-gain greedy step
(`PaperLib.Computability.Complexity.MaxKCover.greedyMaxKCoverStep`), and the $k$-step greedy
algorithm (`PaperLib.Computability.Complexity.MaxKCover.greedyMaxKCover`), together with a
polynomial-time boolean-array implementation
(`PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_greedyMaxKCover`), feasibility
(`PaperLib.Computability.Complexity.MaxKCover.isFeasible_greedyMaxKCover`), and the unconditional
$(1 - e^{-1})$ worst-case approximation guarantee
(`PaperLib.Computability.Complexity.MaxKCover.isApprox_greedyMaxKCover`,
`PaperLib.Computability.Complexity.MaxKCover.exists_polyTime_maxKCover_one_sub_exp_neg_one_approx`).

## Main declarations

- **Marginal gain & greedy algorithm**:
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.marginalGain`,
  `MaxKCoverInstance.coverCard_insert_eq_add_marginalGain`
  (in `PaperLib.Computability.Complexity.MaxKCover`),
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.coverCard_le_add_sum_marginalGain`,
  `PaperLib.Computability.Complexity.MaxKCover.greedyMaxKCoverStep`,
  `PaperLib.Computability.Complexity.MaxKCover.greedyMaxKCover`.
- **Complexity & approximation guarantees**:
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_greedyMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.isFeasible_greedyMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.isApprox_greedyMaxKCover`,
  `MaxKCover.exists_polyTime_maxKCover_one_sub_exp_neg_one_approx`
  (in `PaperLib.Computability.Complexity`),
  `PaperLib.Computability.Complexity.MaxKCover.greedyMaxKCover_triangleCoverInstance`.

## References

* Marina Drygala, Silvio Lattanzi, Andreas Maggiori, Miltiadis Stouras, Ola Svensson, et al.,
  *Data-Driven Solution Portfolios*, arXiv:2412.00717 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability.Complexity.MaxKCover
open _root_.Computability

/-! ### Section 1: Marginal Coverage Gain and Submodular Coverage Bound -/

namespace MaxKCoverInstance

/-- Marginal coverage gain $|S_i \setminus \mathrm{Cov}_I(J)|$ of adjoining index `i : Fin I.m` to
the index selection `J : Finset ℕ`. -/
def marginalGain (I : MaxKCoverInstance) (J : Finset ℕ) (i : Fin I.m) : ℕ :=
  (I.sets i \ I.coverSet J).card

lemma marginalGain_def (I : MaxKCoverInstance) (J : Finset ℕ) (i : Fin I.m) :
    I.marginalGain J i = (I.sets i \ I.coverSet J).card := by rfl

@[simp, grind =] lemma marginalGain_empty (I : MaxKCoverInstance) (i : Fin I.m) :
    I.marginalGain ∅ i = (I.sets i).card := by
  simp [marginalGain_def]

@[simp, grind =] lemma marginalGain_eq_zero_of_mem (I : MaxKCoverInstance) {J : Finset ℕ}
    {i : Fin I.m} (hi : i.val ∈ J) : I.marginalGain J i = 0 := by
  rw [marginalGain_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  intro j hj
  exact (I.mem_coverSet_iff J j).mpr ⟨i, hi, hj⟩

/-- Inserting index `i : Fin I.m` into `J` increases `I.coverCard J` by `I.marginalGain J i`. -/
theorem coverCard_insert_eq_add_marginalGain (I : MaxKCoverInstance) (J : Finset ℕ)
    (i : Fin I.m) : I.coverCard (insert i.val J) = I.coverCard J + I.marginalGain J i := by
  rw [coverCard_def, coverCard_def, marginalGain_def, coverSet_insert_of_lt I J i.isLt,
    Finset.union_comm, ← Finset.union_sdiff_self_eq_union]
  exact Finset.card_union_of_disjoint disjoint_sdiff_self_right

/-- Submodular coverage upper bound: for any index sets `J, J' : Finset ℕ`, `I.coverCard J'` is
at most `I.coverCard J` plus the sum of marginal gains over indices in `J' \ J` within `Fin I.m`.
-/
theorem coverCard_le_add_sum_marginalGain (I : MaxKCoverInstance) (J J' : Finset ℕ) :
    I.coverCard J' ≤ I.coverCard J +
      ∑ i ∈ (Finset.univ : Finset (Fin I.m)).filter (fun i ↦ i.val ∈ J' \ J),
        I.marginalGain J i := by
  let S := (Finset.univ : Finset (Fin I.m)).filter fun i ↦ i.val ∈ J' \ J
  have hsub_cov : I.coverSet J' ⊆ I.coverSet J ∪ (I.coverSet J' \ I.coverSet J) :=
    fun j hj ↦ by by_cases hjJ : j ∈ I.coverSet J <;> simp [hj, hjJ]
  have hsub_sdiff : I.coverSet J' \ I.coverSet J ⊆ S.biUnion fun i ↦ I.sets i \ I.coverSet J := by
    intro j hj
    rw [Finset.mem_sdiff, mem_coverSet_iff] at hj
    rcases hj with ⟨⟨i, hiJ', hji⟩, hjnot⟩
    have hinot : i.val ∉ J := fun hiJ ↦ hjnot ((I.mem_coverSet_iff J j).mpr ⟨i, hiJ, hji⟩)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, Finset.mem_sdiff.mpr ⟨hiJ', hinot⟩⟩,
      Finset.mem_sdiff.mpr ⟨hji, hjnot⟩⟩
  have hcard1 : I.coverCard J' ≤ I.coverCard J + (I.coverSet J' \ I.coverSet J).card := by
    rw [coverCard_def, coverCard_def]
    exact (Finset.card_le_card hsub_cov).trans (Finset.card_union_le _ _)
  have hcard2 : (I.coverSet J' \ I.coverSet J).card ≤ ∑ i ∈ S, I.marginalGain J i := by
    refine (Finset.card_le_card hsub_sdiff).trans ?_
    simpa [marginalGain_def] using Finset.card_biUnion_le
  exact hcard1.trans (Nat.add_le_add_left hcard2 _)

end MaxKCoverInstance

/-! ### Section 2: Deterministic Lexicographic Greedy Step and Algorithm -/

/-- Single deterministic lexicographic greedy step for `I : MaxKCoverInstance` from index set
`J : Finset ℕ`: if there exists an unchosen index `i : Fin I.m` with `i.1 ∉ J`, inserts the
smallest such index maximizing `I.marginalGain J i`; otherwise returns `J`. -/
def greedyMaxKCoverStep (I : MaxKCoverInstance) (J : Finset ℕ) : Finset ℕ :=
  let U := (Finset.univ : Finset (Fin I.m)).filter fun i ↦ i.val ∉ J
  if hU : U.Nonempty then
    let bestGain := U.sup' hU (I.marginalGain J)
    let C := U.filter fun i ↦ I.marginalGain J i = bestGain
    let hC : C.Nonempty :=
      let ⟨i, hiU, hiEq⟩ := Finset.exists_mem_eq_sup' hU (I.marginalGain J)
      ⟨i, Finset.mem_filter.mpr ⟨hiU, hiEq.symm⟩⟩
    insert (C.min' hC).val J
  else J

lemma greedyMaxKCoverStep_def (I : MaxKCoverInstance) (J : Finset ℕ) :
    greedyMaxKCoverStep I J =
      let U := (Finset.univ : Finset (Fin I.m)).filter fun i ↦ i.val ∉ J
      if hU : U.Nonempty then
        let bestGain := U.sup' hU (I.marginalGain J)
        let C := U.filter fun i ↦ I.marginalGain J i = bestGain
        let hC : C.Nonempty :=
          let ⟨i, hiU, hiEq⟩ := Finset.exists_mem_eq_sup' hU (I.marginalGain J)
          ⟨i, Finset.mem_filter.mpr ⟨hiU, hiEq.symm⟩⟩
        insert (C.min' hC).val J
      else J := by rfl

/-- When every index in `Fin I.m` is already in `J`, `greedyMaxKCoverStep I J` returns `J`. -/
theorem greedyMaxKCoverStep_of_forall_mem (I : MaxKCoverInstance) {J : Finset ℕ}
    (h : ∀ i : Fin I.m, i.val ∈ J) : greedyMaxKCoverStep I J = J := by
  rw [greedyMaxKCoverStep_def]
  have hnot : ¬ ((Finset.univ : Finset (Fin I.m)).filter fun i ↦ i.val ∉ J).Nonempty := by
    rintro ⟨i, hi⟩
    exact (Finset.mem_filter.mp hi).2 (h i)
  dsimp only
  split_ifs
  rfl

/-- When an unchosen index `i : Fin I.m` exists, `greedyMaxKCoverStep I J` inserts the smallest
unchosen index maximizing `I.marginalGain J`. -/
theorem exists_greedyMaxKCoverStep_eq_insert (I : MaxKCoverInstance) (J : Finset ℕ)
    (h : ∃ i : Fin I.m, i.val ∉ J) :
    ∃ i : Fin I.m, i.val ∉ J ∧
      (∀ r : Fin I.m, r.val ∉ J → I.marginalGain J r ≤ I.marginalGain J i) ∧
      (∀ r : Fin I.m, r.val ∉ J → I.marginalGain J r = I.marginalGain J i → i ≤ r) ∧
      greedyMaxKCoverStep I J = insert i.val J := by
  let U := (Finset.univ : Finset (Fin I.m)).filter fun i ↦ i.val ∉ J
  have hU : U.Nonempty := by
    rcases h with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let bestGain := U.sup' hU (I.marginalGain J)
  let C := U.filter fun i ↦ I.marginalGain J i = bestGain
  let hC : C.Nonempty :=
    let ⟨i, hiU, hiEq⟩ := Finset.exists_mem_eq_sup' hU (I.marginalGain J)
    ⟨i, Finset.mem_filter.mpr ⟨hiU, hiEq.symm⟩⟩
  let iStar := C.min' hC
  have hiStar_mem : iStar ∈ C := C.min'_mem hC
  have hiStar_U : iStar ∈ U := (Finset.mem_filter.mp hiStar_mem).1
  have hiStar_eq : I.marginalGain J iStar = bestGain := (Finset.mem_filter.mp hiStar_mem).2
  refine ⟨iStar, (Finset.mem_filter.mp hiStar_U).2, fun r hr ↦ ?_, fun r hr hreq ↦ ?_, ?_⟩
  · rw [hiStar_eq]
    exact Finset.le_sup' (I.marginalGain J) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
  · exact C.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩,
      hreq.trans hiStar_eq⟩)
  · rw [greedyMaxKCoverStep_def]
    dsimp only
    split_ifs with hU'
    · rfl
    · exact (hU' hU).elim

/-- Every greedy step `greedyMaxKCoverStep I J` contains `J` as a subset. -/
lemma subset_greedyMaxKCoverStep (I : MaxKCoverInstance) (J : Finset ℕ) :
    J ⊆ greedyMaxKCoverStep I J := by
  by_cases h : ∃ i : Fin I.m, i.val ∉ J
  · rcases exists_greedyMaxKCoverStep_eq_insert I J h with ⟨i, _, _, _, heq⟩
    rw [heq]
    exact Finset.subset_insert _ _
  · push Not at h
    rw [greedyMaxKCoverStep_of_forall_mem I h]

/-- If every element of `J` is strictly less than `I.m`, then every element of
`greedyMaxKCoverStep I J` is strictly less than `I.m`. -/
lemma mem_greedyMaxKCoverStep_lt (I : MaxKCoverInstance) {J : Finset ℕ}
    (hJ : ∀ r ∈ J, r < I.m) {r : ℕ} (hr : r ∈ greedyMaxKCoverStep I J) : r < I.m := by
  by_cases h : ∃ i : Fin I.m, i.val ∉ J
  · rcases exists_greedyMaxKCoverStep_eq_insert I J h with ⟨i, _, _, _, heq⟩
    rw [heq, Finset.mem_insert] at hr
    rcases hr with rfl | hrJ
    · exact i.isLt
    · exact hJ r hrJ
  · push Not at h
    rw [greedyMaxKCoverStep_of_forall_mem I h] at hr
    exact hJ r hr

/-- A single greedy step increases index-set cardinality by at most `1`. -/
lemma card_greedyMaxKCoverStep_le (I : MaxKCoverInstance) (J : Finset ℕ) :
    (greedyMaxKCoverStep I J).card ≤ J.card + 1 := by
  by_cases h : ∃ i : Fin I.m, i.val ∉ J
  · rcases exists_greedyMaxKCoverStep_eq_insert I J h with ⟨i, hi, _, _, heq⟩
    rw [heq, Finset.card_insert_of_notMem hi]
  · push Not at h
    rw [greedyMaxKCoverStep_of_forall_mem I h]
    exact Nat.le_succ _

/-- When an unchosen index exists in `Fin I.m`, `greedyMaxKCoverStep I J` increases cardinality by
exactly `1`. -/
lemma card_greedyMaxKCoverStep_of_exists (I : MaxKCoverInstance) {J : Finset ℕ}
    (h : ∃ i : Fin I.m, i.val ∉ J) : (greedyMaxKCoverStep I J).card = J.card + 1 := by
  rcases exists_greedyMaxKCoverStep_eq_insert I J h with ⟨i, hi, _, _, heq⟩
  rw [heq, Finset.card_insert_of_notMem hi]

/-- Coverage cardinality is nondecreasing across `greedyMaxKCoverStep`. -/
lemma coverCard_le_coverCard_greedyMaxKCoverStep (I : MaxKCoverInstance) (J : Finset ℕ) :
    I.coverCard J ≤ I.coverCard (greedyMaxKCoverStep I J) :=
  I.coverCard_mono (subset_greedyMaxKCoverStep I J)

/-- For every unchosen index `i : Fin I.m` (`i.1 ∉ J`), `greedyMaxKCoverStep I J` achieves coverage
at least `I.coverCard J + I.marginalGain J i`. -/
lemma add_marginalGain_le_coverCard_greedyMaxKCoverStep (I : MaxKCoverInstance) (J : Finset ℕ)
    {i : Fin I.m} (hi : i.val ∉ J) :
    I.coverCard J + I.marginalGain J i ≤ I.coverCard (greedyMaxKCoverStep I J) := by
  rcases exists_greedyMaxKCoverStep_eq_insert I J ⟨i, hi⟩ with ⟨iStar, _, hmax, _, heq⟩
  rw [heq, I.coverCard_insert_eq_add_marginalGain J iStar]
  exact Nat.add_le_add_left (hmax i hi) _

/-- Deterministic lexicographic marginal-gain greedy algorithm for `MaxKCoverInstance`: iterates
`greedyMaxKCoverStep I` for `min I.k I.m` steps starting from `∅`. -/
def greedyMaxKCover (I : MaxKCoverInstance) : Finset ℕ :=
  (greedyMaxKCoverStep I)^[min I.k I.m] ∅

lemma greedyMaxKCover_def (I : MaxKCoverInstance) :
    greedyMaxKCover I = (greedyMaxKCoverStep I)^[min I.k I.m] ∅ := by rfl

/-! ### Section 3: Polynomial-Time Execution via Boolean-Array State Transition -/

private def greedyBitGain (I : MaxKCoverInstance) (state : List Bool) (i : ℕ) : ℕ :=
  ((List.range I.n).filter fun j ↦
    I.incidenceBits.getD (i * I.n + j) false && !(state.getD (I.m + j) false)).length

private def greedyIsBestBit (I : MaxKCoverInstance) (state : List Bool) (i : ℕ) : Bool :=
  decide (i < I.m) && !(state.getD i false) &&
    (List.range I.m).all fun i' ↦
      state.getD i' false ||
        if decide (i' < i) then
          decide (greedyBitGain I state i' < greedyBitGain I state i)
        else
          decide (greedyBitGain I state i' ≤ greedyBitGain I state i)

private def greedyStateStep (I : MaxKCoverInstance) (state : List Bool) : List Bool :=
  (List.range (I.m + I.n)).map fun idx ↦
    if decide (idx < I.m) then
      state.getD idx false || greedyIsBestBit I state idx
    else
      state.getD idx false ||
        (List.range I.m).any fun i ↦
          greedyIsBestBit I state i && I.incidenceBits.getD (i * I.n + (idx - I.m)) false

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

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

private lemma computableInPolyTime_greedyBitGain :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeMaxKCover (id : List Bool → List Bool)) unaryUnit)
      unaryUnit (fun q : (MaxKCoverInstance × List Bool) × ℕ ↦ greedyBitGain q.1.1 q.1.2 q.2) := by
  let idB := (id : List Bool → List Bool)
  let encS := encodeProdList encodeMaxKCover idB
  let enc1 := encodeProdList encS unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hBound : ComputableInPolyTime enc1 unaryUnit (fun q : (MaxKCoverInstance × List Bool) × ℕ ↦
      q.1.1.n) :=
    (pfst.comp pfst).comp computableInPolyTime_maxKCover_n
  have hI2 : ComputableInPolyTime enc2 encodeMaxKCover
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hSt2 : ComputableInPolyTime enc2 idB
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hi2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦ r.1.2) :=
    pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦ r.2) := psnd
  have hn2 := hI2.comp computableInPolyTime_maxKCover_n
  have hm2 := hI2.comp computableInPolyTime_maxKCover_m
  have hb2 := hI2.comp computableInPolyTime_maxKCover_incidenceBits
  have hPred : ComputableInPolyTime enc2 encodeBool
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦
        r.1.1.1.incidenceBits.getD (r.1.2 * r.1.1.1.n + r.2) false &&
          !(r.1.1.2.getD (r.1.1.1.m + r.2) false)) :=
    (pgetD hb2 (padd (pmul hi2 hn2) hj2)).and (pgetD hSt2 (padd hm2 hj2)).not
  exact hBound.count_lt hPred

private lemma computableInPolyTime_greedyIsBestBit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeMaxKCover (id : List Bool → List Bool)) unaryUnit)
      encodeBool
      (fun q : (MaxKCoverInstance × List Bool) × ℕ ↦ greedyIsBestBit q.1.1 q.1.2 q.2) := by
  let idB := (id : List Bool → List Bool)
  let encS := encodeProdList encodeMaxKCover idB
  let enc1 := encodeProdList encS unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hm1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (MaxKCoverInstance × List Bool) × ℕ ↦ q.1.1.m) :=
    (pfst.comp pfst).comp computableInPolyTime_maxKCover_m
  have hSt1 : ComputableInPolyTime enc1 idB
      (fun q : (MaxKCoverInstance × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hi1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (MaxKCoverInstance × List Bool) × ℕ ↦ q.2) := psnd
  have hSt2 : ComputableInPolyTime enc2 idB
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hi2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦ r.1.2) :=
    pfst.comp psnd
  have hi'2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦ r.2) := psnd
  have hGain_i : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦ greedyBitGain r.1.1.1 r.1.1.2 r.1.2) :=
    pfst.comp computableInPolyTime_greedyBitGain
  have hGain_i' : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦ greedyBitGain r.1.1.1 r.1.1.2 r.2) :=
    ((pfst.comp pfst).prodMk hi'2).comp computableInPolyTime_greedyBitGain
  have hAllPred : ComputableInPolyTime enc2 encodeBool
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦
        r.1.1.2.getD r.2 false ||
          if decide (r.2 < r.1.2) then
            decide (greedyBitGain r.1.1.1 r.1.1.2 r.2 < greedyBitGain r.1.1.1 r.1.1.2 r.1.2)
          else
            decide (greedyBitGain r.1.1.1 r.1.1.2 r.2 ≤ greedyBitGain r.1.1.1 r.1.1.2 r.1.2)) :=
    (pgetD hSt2 hi'2).or
      (ComputableInPolyTime.ite (plt hi'2 hi2) (plt hGain_i' hGain_i) (ple hGain_i' hGain_i))
  exact (((plt hi1 hm1).and (pgetD hSt1 hi1).not).and (hm1.forall_lt hAllPred)).of_eq
    fun _ ↦ rfl

private lemma computableInPolyTime_greedyStateStep :
    ComputableInPolyTime
      (encodeProdList encodeMaxKCover (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p : MaxKCoverInstance × List Bool ↦ greedyStateStep p.1 p.2) := by
  let idB := (id : List Bool → List Bool)
  let encS := encodeProdList encodeMaxKCover idB
  let enc1 := encodeProdList encS unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hBoundS : ComputableInPolyTime encS unaryUnit (fun p : MaxKCoverInstance × List Bool ↦
      p.1.m + p.1.n) :=
    padd (pfst.comp computableInPolyTime_maxKCover_m) (pfst.comp computableInPolyTime_maxKCover_n)
  have hm1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (MaxKCoverInstance × List Bool) × ℕ ↦ q.1.1.m) :=
    (pfst.comp pfst).comp computableInPolyTime_maxKCover_m
  have hSt1 : ComputableInPolyTime enc1 idB
      (fun q : (MaxKCoverInstance × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hidx1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (MaxKCoverInstance × List Bool) × ℕ ↦ q.2) := psnd
  have hThen : ComputableInPolyTime enc1 encodeBool
      (fun q : (MaxKCoverInstance × List Bool) × ℕ ↦
        q.1.2.getD q.2 false || greedyIsBestBit q.1.1 q.1.2 q.2) :=
    (pgetD hSt1 hidx1).or computableInPolyTime_greedyIsBestBit
  have hI2 : ComputableInPolyTime enc2 encodeMaxKCover
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hidx2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦ r.1.2) :=
    pfst.comp psnd
  have hi2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦ r.2) := psnd
  have hn2 := hI2.comp computableInPolyTime_maxKCover_n
  have hm2 := hI2.comp computableInPolyTime_maxKCover_m
  have hb2 := hI2.comp computableInPolyTime_maxKCover_incidenceBits
  have hBest2 : ComputableInPolyTime enc2 encodeBool
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦
        greedyIsBestBit r.1.1.1 r.1.1.2 r.2) :=
    ((pfst.comp pfst).prodMk hi2).comp computableInPolyTime_greedyIsBestBit
  have hInc2 : ComputableInPolyTime enc2 encodeBool
      (fun r : ((MaxKCoverInstance × List Bool) × ℕ) × ℕ ↦
        r.1.1.1.incidenceBits.getD (r.2 * r.1.1.1.n + (r.1.2 - r.1.1.1.m)) false) :=
    pgetD hb2 (padd (pmul hi2 hn2) (psub hidx2 hm2))
  have hElse : ComputableInPolyTime enc1 encodeBool
      (fun q : (MaxKCoverInstance × List Bool) × ℕ ↦
        q.1.2.getD q.2 false ||
          (List.range q.1.1.m).any fun i ↦
            greedyIsBestBit q.1.1 q.1.2 i &&
              q.1.1.incidenceBits.getD (i * q.1.1.n + (q.2 - q.1.1.m)) false) :=
    (pgetD hSt1 hidx1).or (hm1.exists_lt (hBest2.and hInc2))
  exact hBoundS.build_bool_list (ComputableInPolyTime.ite (plt hidx1 hm1) hThen hElse)

private lemma length_filter_range_eq_card_filter (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ((Finset.range n).filter fun j ↦ p j = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    cases hp : p n <;> simp [hp]

private lemma greedyBitGain_eq_marginalGain (I : MaxKCoverInstance) (state : List Bool)
    (J : Finset ℕ) (hU : ∀ j (hj : j < I.n), state.getD (I.m + j) false =
      decide (⟨j, hj⟩ ∈ I.coverSet J))
    {i : ℕ} (hi : i < I.m) :
    greedyBitGain I state i = I.marginalGain J ⟨i, hi⟩ := by
  rw [greedyBitGain, length_filter_range_eq_card_filter, MaxKCoverInstance.marginalGain_def]
  refine Finset.card_bij (fun j hj ↦ ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h) (fun x hx ↦ ?_)
  · have hmem := Finset.mem_filter.mp hj
    have hjlt : j < I.n := Finset.mem_range.mp hmem.1
    have hp := hmem.2
    rw [Bool.and_eq_true, I.getD_incidenceBits hi hjlt, Bool.not_eq_true', hU j hjlt,
      decide_eq_true_eq, decide_eq_false_iff_not] at hp
    exact Finset.mem_sdiff.mpr hp
  · refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.isLt, ?_⟩, rfl⟩
    rw [Finset.mem_sdiff] at hx
    rw [Bool.and_eq_true, I.getD_incidenceBits hi x.isLt, Bool.not_eq_true', hU x.val x.isLt,
      decide_eq_true_eq, decide_eq_false_iff_not]
    exact hx

private lemma greedyIsBestBit_eq_false_of_forall_mem (I : MaxKCoverInstance) (state : List Bool)
    (J : Finset ℕ) (hC : ∀ i < I.m, state.getD i false = decide (i ∈ J))
    (h : ∀ r : Fin I.m, r.val ∈ J) (i : ℕ) : greedyIsBestBit I state i = false := by
  rw [greedyIsBestBit]
  by_cases hi : i < I.m
  · rw [hC i hi, decide_eq_true (h ⟨i, hi⟩)]; simp
  · simp [hi]

private lemma greedyIsBestBit_eq_decide_of_exists (I : MaxKCoverInstance) (state : List Bool)
    (J : Finset ℕ) (hC : ∀ i < I.m, state.getD i false = decide (i ∈ J))
    (hU : ∀ j (hj : j < I.n), state.getD (I.m + j) false = decide (⟨j, hj⟩ ∈ I.coverSet J))
    (iStar : Fin I.m) (hiStar_not : iStar.val ∉ J)
    (hiStar_max : ∀ r : Fin I.m, r.val ∉ J → I.marginalGain J r ≤ I.marginalGain J iStar)
    (hiStar_min : ∀ r : Fin I.m, r.val ∉ J → I.marginalGain J r = I.marginalGain J iStar →
      iStar ≤ r)
    (i : ℕ) : greedyIsBestBit I state i = decide (i = iStar.val) := by
  by_cases heq : i = iStar.val
  · subst heq
    rw [decide_eq_true rfl, greedyIsBestBit, decide_eq_true iStar.isLt, hC iStar.val iStar.isLt,
      decide_eq_false hiStar_not]
    simp only [Bool.true_and, Bool.not_false, List.all_eq_true, List.mem_range]
    intro i' hi'
    rw [hC i' hi']
    by_cases hi'J : i' ∈ J
    · simp [hi'J]
    · simp only [hi'J, decide_false, Bool.false_or]
      rw [greedyBitGain_eq_marginalGain I state J hU hi',
        greedyBitGain_eq_marginalGain I state J hU iStar.isLt, Fin.eta]
      by_cases hlt : i' < iStar.val
      · simp only [hlt, decide_true, ↓reduceIte, decide_eq_true_eq]
        have hle := hiStar_max ⟨i', hi'⟩ hi'J
        have hne : I.marginalGain J ⟨i', hi'⟩ ≠ I.marginalGain J iStar := fun hmg ↦
          Nat.not_le_of_lt hlt (hiStar_min ⟨i', hi'⟩ hi'J hmg)
        omega
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        exact hiStar_max ⟨i', hi'⟩ hi'J
  · rw [decide_eq_false heq]
    by_contra htrue
    rw [Bool.not_eq_false] at htrue
    rw [greedyIsBestBit, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.all_eq_true] at htrue
    rcases htrue with ⟨⟨hi, hnotmem⟩, hall⟩
    rw [hC i hi, decide_eq_false_iff_not] at hnotmem
    have hspec := hall iStar.val (List.mem_range.mpr iStar.isLt)
    rw [hC iStar.val iStar.isLt, decide_eq_false hiStar_not, Bool.false_or] at hspec
    rw [greedyBitGain_eq_marginalGain I state J hU iStar.isLt, Fin.eta,
      greedyBitGain_eq_marginalGain I state J hU hi] at hspec
    have hle_iStar : I.marginalGain J ⟨i, hi⟩ ≤ I.marginalGain J iStar :=
      hiStar_max ⟨i, hi⟩ hnotmem
    have hle_i : I.marginalGain J iStar ≤ I.marginalGain J ⟨i, hi⟩ := by
      by_cases hlt : iStar.val < i
      · simp only [hlt, decide_true, ↓reduceIte, decide_eq_true_eq] at hspec; omega
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hspec
        exact hspec
    have heq_gain : I.marginalGain J ⟨i, hi⟩ = I.marginalGain J iStar := le_antisymm hle_iStar hle_i
    have hiStar_le : iStar.val ≤ i := hiStar_min ⟨i, hi⟩ hnotmem heq_gain
    have hlt_iStar : iStar.val < i := lt_of_le_of_ne hiStar_le (Ne.symm heq)
    simp only [hlt_iStar, decide_true, ↓reduceIte, decide_eq_true_eq] at hspec
    omega

private lemma greedyStateStep_spec (I : MaxKCoverInstance) (state : List Bool) (J : Finset ℕ)
    (hC : ∀ i < I.m, state.getD i false = decide (i ∈ J))
    (hU : ∀ j (hj : j < I.n), state.getD (I.m + j) false = decide (⟨j, hj⟩ ∈ I.coverSet J)) :
    (greedyStateStep I state).length = I.m + I.n ∧
      (∀ i < I.m, (greedyStateStep I state).getD i false =
        decide (i ∈ greedyMaxKCoverStep I J)) ∧
      (∀ j (hj : j < I.n), (greedyStateStep I state).getD (I.m + j) false =
        decide (⟨j, hj⟩ ∈ I.coverSet (greedyMaxKCoverStep I J))) := by
  have hlen : (greedyStateStep I state).length = I.m + I.n := by simp [greedyStateStep]
  refine ⟨hlen, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [greedyStateStep, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some, decide_eq_true hi,
      ↓reduceIte, hC i hi]
    by_cases h : ∃ r : Fin I.m, r.val ∉ J
    · rcases exists_greedyMaxKCoverStep_eq_insert I J h with ⟨iStar, hnot, hmax, hmin, heq⟩
      rw [greedyIsBestBit_eq_decide_of_exists I state J hC hU iStar hnot hmax hmin i, heq]
      by_cases hij : i ∈ J <;> by_cases his : i = iStar.val <;> simp [hij, his]
    · push Not at h
      rw [greedyIsBestBit_eq_false_of_forall_mem I state J hC h i,
        greedyMaxKCoverStep_of_forall_mem I h, Bool.or_false]
  · rw [greedyStateStep, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some,
      decide_eq_false (by omega : ¬ (I.m + j < I.m)), Bool.false_eq_true, ↓reduceIte,
      Nat.add_sub_cancel_left, hU j hj]
    by_cases h : ∃ r : Fin I.m, r.val ∉ J
    · rcases exists_greedyMaxKCoverStep_eq_insert I J h with ⟨iStar, hnot, hmax, hmin, heq⟩
      have hany : ((List.range I.m).any fun r ↦ greedyIsBestBit I state r &&
          I.incidenceBits.getD (r * I.n + j) false) = decide (⟨j, hj⟩ ∈ I.sets iStar) := by
        by_cases hmem : ⟨j, hj⟩ ∈ I.sets iStar
        · rw [decide_eq_true hmem, List.any_eq_true]
          refine ⟨iStar.val, List.mem_range.mpr iStar.isLt, ?_⟩
          rw [greedyIsBestBit_eq_decide_of_exists I state J hC hU iStar hnot hmax hmin iStar.val,
            decide_eq_true rfl, Bool.true_and, I.getD_incidenceBits iStar.isLt hj,
            decide_eq_true hmem]
        · rw [decide_eq_false hmem, ← Bool.not_eq_true]
          intro htrue
          rw [List.any_eq_true] at htrue
          rcases htrue with ⟨r, hr, hpair⟩
          have hrlt : r < I.m := List.mem_range.mp hr
          rw [Bool.and_eq_true,
            greedyIsBestBit_eq_decide_of_exists I state J hC hU iStar hnot hmax hmin r,
            decide_eq_true_eq] at hpair
          rcases hpair with ⟨hreq, hinc⟩
          have hr_eq : (⟨r, hrlt⟩ : Fin I.m) = iStar := Fin.ext hreq
          rw [I.getD_incidenceBits hrlt hj, hr_eq, decide_eq_true_eq] at hinc
          exact hmem hinc
      rw [hany, heq, I.coverSet_insert_of_lt J iStar.isLt]
      by_cases hjs : ⟨j, hj⟩ ∈ I.sets iStar <;> by_cases hjc : ⟨j, hj⟩ ∈ I.coverSet J <;>
        simp [hjs, hjc]
    · push Not at h
      have hany : ((List.range I.m).any fun r ↦ greedyIsBestBit I state r &&
          I.incidenceBits.getD (r * I.n + j) false) = false := by
        rw [List.any_eq_false]
        intro r _
        rw [greedyIsBestBit_eq_false_of_forall_mem I state J hC h r, Bool.false_and]
        exact Bool.false_ne_true
      rw [hany, greedyMaxKCoverStep_of_forall_mem I h, Bool.or_false]

private lemma iterUnary_greedyStateStep_spec (I : MaxKCoverInstance) (t : ℕ) :
    let step : (MaxKCoverInstance × ℕ) × List Bool → List Bool := fun q ↦ greedyStateStep q.1.1 q.2
    let init : MaxKCoverInstance → List Bool := fun I ↦ List.replicate (I.m + I.n) false
    let state := iterUnary step init I t
    let J := (greedyMaxKCoverStep I)^[t] ∅
    state.length = I.m + I.n ∧
      (∀ i < I.m, state.getD i false = decide (i ∈ J)) ∧
      (∀ j (hj : j < I.n), state.getD (I.m + j) false = decide (⟨j, hj⟩ ∈ I.coverSet J)) := by
  dsimp only
  induction t with
  | zero =>
    rw [iterUnary_zero, Function.iterate_zero, id_eq]
    refine ⟨List.length_replicate, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · simp [List.getD_eq_getElem?_getD, show i < I.m + I.n by omega]
    · simp [List.getD_eq_getElem?_getD, show I.m + j < I.m + I.n by omega]
  | succ t ih =>
    rcases ih with ⟨_, hC, hU⟩
    rw [iterUnary_succ, Function.iterate_succ_apply']
    exact greedyStateStep_spec I _ _ hC hU

private lemma iterate_greedyMaxKCoverStep_mem_lt (I : MaxKCoverInstance) (t : ℕ) :
    ∀ r ∈ (greedyMaxKCoverStep I)^[t] ∅, r < I.m := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact fun r hr ↦ mem_greedyMaxKCoverStep_lt I ih hr

private lemma iterate_greedyMaxKCoverStep_card_le (I : MaxKCoverInstance) (t : ℕ) :
    ((greedyMaxKCoverStep I)^[t] ∅).card ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (card_greedyMaxKCoverStep_le I _).trans (Nat.add_le_add_right ih 1)

private lemma iterate_greedyMaxKCoverStep_card_eq_of_le (I : MaxKCoverInstance) {t : ℕ}
    (ht : t ≤ I.m) : ((greedyMaxKCoverStep I)^[t] ∅).card = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hlt : t < I.m := ht
    have hcard : ((greedyMaxKCoverStep I)^[t] ∅).card = t := ih (Nat.le_of_lt hlt)
    have hex : ∃ i : Fin I.m, i.val ∉ (greedyMaxKCoverStep I)^[t] ∅ := by
      by_contra hnone
      push Not at hnone
      have hsub : Finset.range I.m ⊆ (greedyMaxKCoverStep I)^[t] ∅ := fun r hr ↦
        hnone ⟨r, Finset.mem_range.mp hr⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range, hcard] at hle
      omega
    rw [card_greedyMaxKCoverStep_of_exists I hex, hcard]

/-- The greedy algorithm `PaperLib.Computability.Complexity.MaxKCover.greedyMaxKCover` is computable
in deterministic polynomial time from `encodeMaxKCover` to `encodeFinsetNat`. -/
theorem computableInPolyTime_greedyMaxKCover :
    ComputableInPolyTime encodeMaxKCover encodeFinsetNat greedyMaxKCover := by
  let idB := (id : List Bool → List Bool)
  let bound : MaxKCoverInstance → ℕ := fun I ↦ min I.k I.m
  let init : MaxKCoverInstance → List Bool := fun I ↦ List.replicate (I.m + I.n) false
  let step : (MaxKCoverInstance × ℕ) × List Bool → List Bool :=
    fun q ↦ greedyStateStep q.1.1 q.2
  have hbound : ComputableInPolyTime encodeMaxKCover unaryUnit bound :=
    (ComputableInPolyTime.ite
      (ple computableInPolyTime_maxKCover_k computableInPolyTime_maxKCover_m)
      computableInPolyTime_maxKCover_k computableInPolyTime_maxKCover_m).of_eq fun I ↦ by
        by_cases h : I.k ≤ I.m
        · simp [bound, h]
        · simp [bound, h, Nat.le_of_not_ge h]
  have hinit : ComputableInPolyTime encodeMaxKCover idB init :=
    ((padd computableInPolyTime_maxKCover_m computableInPolyTime_maxKCover_n).prodMk
      (pconst false)).comp computableInPolyTime_list_replicate
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeMaxKCover unaryUnit) idB) idB step :=
    ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_greedyStateStep
  have hS : ∀ I j, j ≤ bound I →
      (iterUnary step init I j).length ≤ Polynomial.X.eval (encodeMaxKCover I).length := by
    intro I j _
    rw [Polynomial.eval_X, length_encodeMaxKCover, (iterUnary_greedyStateStep_spec I j).1]
    omega
  have hIter : ComputableInPolyTime encodeMaxKCover idB
      (fun I ↦ iterUnary step init I (bound I)) :=
    hbound.iterate_unary hinit hstep Polynomial.X hS
  let maskFn : MaxKCoverInstance → List Bool := fun I ↦
    (List.range I.m).map fun i ↦ (iterUnary step init I (bound I)).getD i false
  have hMask : ComputableInPolyTime encodeMaxKCover idB maskFn :=
    computableInPolyTime_maxKCover_m.build_bool_list (pgetD (pfst.comp hIter) psnd)
  refine
    PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.encodeFinsetNat_of_boolList
      hMask fun I ↦ ?_
  have hspec := iterUnary_greedyStateStep_spec I (min I.k I.m)
  dsimp only at hspec
  ext i
  rw [mem_decodeBoolListToFinsetNat_iff, greedyMaxKCover_def]
  by_cases hi : i < I.m
  · dsimp only [maskFn, bound]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hi)]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some]
    rw [hspec.2.1 i hi, decide_eq_true_eq]
  · dsimp only [maskFn, bound]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    simp only [Bool.false_eq_true]
    exact ⟨fun him ↦ absurd him (fun him ↦ hi (iterate_greedyMaxKCoverStep_mem_lt I
      (min I.k I.m) i him)), False.elim⟩

/-! ### Section 4: Feasibility, Unconditional $(1 - e^{-1})$ Approximation, and Non-Vacuity -/

/-- The greedy algorithm `PaperLib.Computability.Complexity.MaxKCover.greedyMaxKCover` always
returns a feasible index selection for `I : MaxKCoverInstance`. -/
theorem isFeasible_greedyMaxKCover (I : MaxKCoverInstance) :
    I.IsFeasible (greedyMaxKCover I) := by
  rw [MaxKCoverInstance.isFeasible_iff, greedyMaxKCover_def]
  exact ⟨fun r hr ↦ iterate_greedyMaxKCoverStep_mem_lt I (min I.k I.m) r hr,
    (iterate_greedyMaxKCoverStep_card_le I (min I.k I.m)).trans (min_le_left I.k I.m)⟩

/-- Unconditional worst-case approximation guarantee: for every `I : MaxKCoverInstance`,
`greedyMaxKCover I` is a $(1 - e^{-1})$-approximate solution for `I`. -/
theorem isApprox_greedyMaxKCover (I : MaxKCoverInstance) :
    I.IsApprox (1 - Real.exp (-1)) (greedyMaxKCover I) := by
  rw [MaxKCoverInstance.isApprox_iff]
  refine ⟨isFeasible_greedyMaxKCover I, ?_⟩
  by_cases hk0 : I.k = 0
  · have hopt0 : I.opt = 0 := Nat.eq_zero_of_le_zero ((I.opt_le_iff 0).mpr fun J hJ ↦ by
      rw [MaxKCoverInstance.isFeasible_iff, hk0] at hJ
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ.2), I.coverCard_empty])
    simp [hopt0]
  have hkpos : 1 ≤ I.k := Nat.pos_of_ne_zero hk0
  by_cases hmk : I.m ≤ I.k
  · have hmin : min I.k I.m = I.m := min_eq_right hmk
    have hcard : (greedyMaxKCover I).card = I.m := by
      rw [greedyMaxKCover_def, hmin]
      exact iterate_greedyMaxKCoverStep_card_eq_of_le I le_rfl
    have hsub : greedyMaxKCover I ⊆ Finset.range I.m := fun r hr ↦ by
      rw [Finset.mem_range]
      rw [greedyMaxKCover_def] at hr
      exact iterate_greedyMaxKCoverStep_mem_lt I (min I.k I.m) r hr
    have heq_rng : greedyMaxKCover I = Finset.range I.m :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hcard])
    have hopt_le : I.opt ≤ I.coverCard (greedyMaxKCover I) := by
      rw [I.opt_le_iff]
      intro J hJ
      rw [MaxKCoverInstance.isFeasible_iff] at hJ
      refine I.coverCard_mono fun r hr ↦ ?_
      rw [heq_rng, Finset.mem_range]
      exact hJ.1 r hr
    have hexp_nonneg : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
    have hopt_nonneg : (0 : ℝ) ≤ (I.opt : ℝ) := Nat.cast_nonneg I.opt
    have hle_opt : (1 - Real.exp (-1)) * (I.opt : ℝ) ≤ (I.opt : ℝ) := by nlinarith
    exact hle_opt.trans (Nat.cast_le.mpr hopt_le)
  · have hkm : I.k < I.m := Nat.lt_of_not_ge hmk
    have hmin : min I.k I.m = I.k := min_eq_left hkm.le
    obtain ⟨Jstar, hJstar_feas, hJstar_opt⟩ := I.exists_isFeasible_coverCard_eq_opt
    rw [MaxKCoverInstance.isFeasible_iff] at hJstar_feas
    let Jseq : ℕ → Finset ℕ := fun t ↦ (greedyMaxKCoverStep I)^[t] ∅
    have hstep_ineq : ∀ t < I.k,
        (I.opt : ℝ) - (I.coverCard (Jseq (t + 1)) : ℝ) ≤
          (1 - 1 / (I.k : ℝ)) * ((I.opt : ℝ) - (I.coverCard (Jseq t) : ℝ)) := by
      intro t _
      let Jt := Jseq t
      let St := (Finset.univ : Finset (Fin I.m)).filter fun i ↦ i.val ∈ Jstar \ Jt
      have hcov := I.coverCard_le_add_sum_marginalGain Jt Jstar
      rw [hJstar_opt] at hcov
      have hJt1 : Jseq (t + 1) = greedyMaxKCoverStep I Jt := Function.iterate_succ_apply' _ t ∅
      have hcov_mono : I.coverCard Jt ≤ I.coverCard (Jseq (t + 1)) := by
        rw [hJt1]
        exact coverCard_le_coverCard_greedyMaxKCoverStep I Jt
      have hgain_le : ∀ i ∈ St,
          I.marginalGain Jt i ≤ I.coverCard (Jseq (t + 1)) - I.coverCard Jt := by
        intro i hi
        have hinot : i.val ∉ Jt := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).2).2
        have hle := add_marginalGain_le_coverCard_greedyMaxKCoverStep I Jt hinot
        rw [← hJt1] at hle
        omega
      have hsum_le : ∑ i ∈ St, I.marginalGain Jt i ≤
          St.card * (I.coverCard (Jseq (t + 1)) - I.coverCard Jt) := by
        calc ∑ i ∈ St, I.marginalGain Jt i
            ≤ ∑ _i ∈ St, (I.coverCard (Jseq (t + 1)) - I.coverCard Jt) :=
              Finset.sum_le_sum hgain_le
          _ = St.card * (I.coverCard (Jseq (t + 1)) - I.coverCard Jt) := by simp
      have hSt_card : St.card ≤ I.k := by
        have hsub_inj : St.card ≤ (Jstar \ Jt).card :=
          Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ (Finset.mem_filter.mp hi).2)
            fun a _ b _ h ↦ Fin.ext h
        exact hsub_inj.trans ((Finset.card_le_card Finset.sdiff_subset).trans hJstar_feas.2)
      have hmul_le : St.card * (I.coverCard (Jseq (t + 1)) - I.coverCard Jt) ≤
          I.k * (I.coverCard (Jseq (t + 1)) - I.coverCard Jt) :=
        Nat.mul_le_mul_right _ hSt_card
      have hnat_bound : I.opt ≤
          I.coverCard Jt + I.k * (I.coverCard (Jseq (t + 1)) - I.coverCard Jt) :=
        hcov.trans (Nat.add_le_add_left (hsum_le.trans hmul_le) _)
      have hreal_bound : (I.opt : ℝ) ≤ (I.coverCard Jt : ℝ) +
          (I.k : ℝ) * ((I.coverCard (Jseq (t + 1)) : ℝ) - (I.coverCard Jt : ℝ)) := by
        have hcast : (I.opt : ℝ) ≤ ((I.coverCard Jt +
            I.k * (I.coverCard (Jseq (t + 1)) - I.coverCard Jt) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat_bound
        push_cast [Nat.cast_sub hcov_mono] at hcast
        exact hcast
      have hk_pos_real : (0 : ℝ) < (I.k : ℝ) := by exact_mod_cast hkpos
      have hdiv : (1 - 1 / (I.k : ℝ)) * ((I.opt : ℝ) - (I.coverCard Jt : ℝ)) =
          ((I.k : ℝ) - 1) / (I.k : ℝ) * ((I.opt : ℝ) - (I.coverCard Jt : ℝ)) := by
        field_simp
      rw [hdiv, div_mul_eq_mul_div, le_div_iff₀ hk_pos_real]
      linarith
    have hrem : ∀ t ≤ I.k,
        (I.opt : ℝ) - (I.coverCard (Jseq t) : ℝ) ≤ (1 - 1 / (I.k : ℝ)) ^ t * (I.opt : ℝ) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp [Jseq]
      | succ t ih =>
        intro hts
        have hstep := hstep_ineq t hts
        have ih' := ih (Nat.le_of_lt hts)
        have hnonneg : 0 ≤ 1 - 1 / (I.k : ℝ) := by
          have hk1 : (1 : ℝ) ≤ (I.k : ℝ) := by exact_mod_cast hkpos
          have hdiv1 : 1 / (I.k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
          linarith
        calc (I.opt : ℝ) - (I.coverCard (Jseq (t + 1)) : ℝ)
            ≤ (1 - 1 / (I.k : ℝ)) * ((I.opt : ℝ) - (I.coverCard (Jseq t) : ℝ)) := hstep
          _ ≤ (1 - 1 / (I.k : ℝ)) * ((1 - 1 / (I.k : ℝ)) ^ t * (I.opt : ℝ)) :=
              mul_le_mul_of_nonneg_left ih' hnonneg
          _ = (1 - 1 / (I.k : ℝ)) ^ (t + 1) * (I.opt : ℝ) := by ring
    have hrem_k := hrem I.k le_rfl
    have hexp_bound : (1 - 1 / (I.k : ℝ)) ^ I.k ≤ Real.exp (-1) :=
      Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hkpos)
    have hmul_opt : (1 - 1 / (I.k : ℝ)) ^ I.k * (I.opt : ℝ) ≤ Real.exp (-1) * (I.opt : ℝ) :=
      mul_le_mul_of_nonneg_right hexp_bound (Nat.cast_nonneg I.opt)
    have hgreedy_eq : greedyMaxKCover I = Jseq I.k := by rw [greedyMaxKCover_def, hmin]
    rw [hgreedy_eq]
    linarith

/-- Unconditional existence of a deterministic polynomial-time $(1 - e^{-1})$-approximation
algorithm for Maximum $k$-Coverage. -/
theorem exists_polyTime_maxKCover_one_sub_exp_neg_one_approx :
    ∃ alg : MaxKCoverInstance → Finset ℕ,
      ComputableInPolyTime encodeMaxKCover encodeFinsetNat alg ∧
        ∀ I : MaxKCoverInstance, I.IsApprox (1 - Real.exp (-1)) (alg I) :=
  ⟨greedyMaxKCover, computableInPolyTime_greedyMaxKCover, isApprox_greedyMaxKCover⟩

/-- Benchmark non-vacuity witness: on `triangleCoverInstance` (a distinct-set instance with
`opt = 3`), `greedyMaxKCover` selects `{0, 1}`, covers all `3` ground elements, and satisfies
`IsApprox (1 - Real.exp (-1))` non-trivially. -/
theorem greedyMaxKCover_triangleCoverInstance :
    greedyMaxKCover triangleCoverInstance = {0, 1} ∧
      triangleCoverInstance.coverCard (greedyMaxKCover triangleCoverInstance) = 3 ∧
      triangleCoverInstance.IsApprox (1 - Real.exp (-1))
        (greedyMaxKCover triangleCoverInstance) := by
  have heq : greedyMaxKCover triangleCoverInstance = {0, 1} := by decide
  have hcard : triangleCoverInstance.coverCard (greedyMaxKCover triangleCoverInstance) = 3 := by
    rw [heq]; decide
  exact ⟨heq, hcard, isApprox_greedyMaxKCover triangleCoverInstance⟩

end PaperLib.Computability.Complexity.MaxKCover
