module

public import PaperLib.Computability.Complexity.MaxKCover.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Distinct-Subset Deduplication for Max-$k$-Cover

Establishes deterministic polynomial-time deduplication of
`PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance` inputs to distinct-subset instances
(`PaperLib.Computability.Complexity.MaxKCover.dedupMaxKCover`,
`PaperLib.Computability.Complexity.MaxKCover.liftMaxKCover`), preserving
optimal coverage values and approximation ratios strictly under standard Lean axioms.

## Main declarations

- **Deduplication & index lifting**:
  `PaperLib.Computability.Complexity.MaxKCover.dedupMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.liftMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.dedupMaxKCover_n`,
  `PaperLib.Computability.Complexity.MaxKCover.dedupMaxKCover_k`,
  `PaperLib.Computability.Complexity.MaxKCover.dedupMaxKCover_m_le`,
  `PaperLib.Computability.Complexity.MaxKCover.liftMaxKCover_empty`.
- **Polynomial-time computability**:
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_dedupMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_liftMaxKCover`.
- **Distinctness, optimum preservation, & approximation lifting**:
  `PaperLib.Computability.Complexity.MaxKCover.hasDistinctSets_dedupMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.isFeasible_liftMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.coverCard_liftMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.opt_dedupMaxKCover_eq`,
  `PaperLib.Computability.Complexity.MaxKCover.isApprox_liftMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.dupWitnessMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.dupWitnessMaxKCover_spec`.

## References

* Marina Drygala, Silvio Lattanzi, Andreas Maggiori, Miltiadis Stouras, Ola Svensson, et al.,
  *Data-Driven Solution Portfolios*, arXiv:2412.00717 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability.Complexity.MaxKCover

open _root_.Computability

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

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

/-- Deduplication of a `MaxKCoverInstance` preserving `n` and `k` while retaining only the
first occurrence of each distinct subset `I.sets i` in index order. -/
@[expose] def dedupMaxKCover (I : MaxKCoverInstance) : MaxKCoverInstance :=
  let firsts : List (Fin I.m) :=
    (List.finRange I.m).filter fun i ↦
      (List.finRange I.m).all fun i₀ ↦ decide (i₀.val < i.val → I.sets i₀ ≠ I.sets i)
  { n := I.n
    m := firsts.length
    sets := fun u ↦ I.sets (firsts[u.val]'u.isLt)
    k := I.k }

lemma dedupMaxKCover_def (I : MaxKCoverInstance) :
    dedupMaxKCover I =
      (let firsts : List (Fin I.m) :=
        (List.finRange I.m).filter fun i ↦
          (List.finRange I.m).all fun i₀ ↦ decide (i₀.val < i.val → I.sets i₀ ≠ I.sets i)
      { n := I.n
        m := firsts.length
        sets := fun u ↦ I.sets (firsts[u.val]'u.isLt)
        k := I.k }) := by rfl

@[simp, grind =]
lemma dedupMaxKCover_n (I : MaxKCoverInstance) : (dedupMaxKCover I).n = I.n := by rfl

@[simp, grind =]
lemma dedupMaxKCover_k (I : MaxKCoverInstance) : (dedupMaxKCover I).k = I.k := by rfl

/-- Lifts an index selection `J'` for `dedupMaxKCover I` back to an index selection for `I` by
mapping each `u ∈ J'` with `u < (dedupMaxKCover I).m` to the `u`-th first-occurring index `r_u`
in `I`. -/
def liftMaxKCover (p : MaxKCoverInstance × Finset ℕ) : Finset ℕ :=
  let firsts : List (Fin p.1.m) :=
    (List.finRange p.1.m).filter fun i ↦
      (List.finRange p.1.m).all fun i₀ ↦ decide (i₀.val < i.val → p.1.sets i₀ ≠ p.1.sets i)
  (Finset.univ.filter fun u : Fin (dedupMaxKCover p.1).m ↦ u.val ∈ p.2).image
    fun u ↦ (firsts[u.val]'u.isLt).val

lemma liftMaxKCover_def (p : MaxKCoverInstance × Finset ℕ) :
    liftMaxKCover p =
      (let firsts : List (Fin p.1.m) :=
        (List.finRange p.1.m).filter fun i ↦
          (List.finRange p.1.m).all fun i₀ ↦ decide (i₀.val < i.val → p.1.sets i₀ ≠ p.1.sets i)
      (Finset.univ.filter fun u : Fin (dedupMaxKCover p.1).m ↦ u.val ∈ p.2).image
        fun u ↦ (firsts[u.val]'u.isLt).val) := by rfl

@[simp, grind =]
lemma liftMaxKCover_empty (I : MaxKCoverInstance) : liftMaxKCover (I, ∅) = ∅ := by
  simp [liftMaxKCover_def]

private def eqRowBits (I : MaxKCoverInstance) (i₀ i : ℕ) : Bool :=
  (List.range I.n).all fun j ↦
    I.incidenceBits.getD (i₀ * I.n + j) false == I.incidenceBits.getD (i * I.n + j) false

private def isFirstOccurNat (I : MaxKCoverInstance) (i : ℕ) : Bool :=
  (List.range i).all fun i₀ ↦ !(eqRowBits I i₀ i)

private def firstOccurList (I : MaxKCoverInstance) : List ℕ :=
  (List.range I.m).filter (isFirstOccurNat I)

private def firstOccurFinList (I : MaxKCoverInstance) : List (Fin I.m) :=
  (List.finRange I.m).filter fun i ↦
    (List.finRange I.m).all fun i₀ ↦ decide (i₀.val < i.val → I.sets i₀ ≠ I.sets i)

private lemma eqRowBits_iff (I : MaxKCoverInstance) {i₀ i : ℕ} (hi₀ : i₀ < I.m) (hi : i < I.m) :
    eqRowBits I i₀ i = true ↔ I.sets ⟨i₀, hi₀⟩ = I.sets ⟨i, hi⟩ := by
  rw [eqRowBits, List.all_eq_true]
  simp only [List.mem_range, beq_iff_eq, Finset.ext_iff]
  constructor
  · intro h ⟨j, hj⟩
    have hbit := h j hj
    rwa [I.getD_incidenceBits hi₀ hj, I.getD_incidenceBits hi hj, decide_eq_decide] at hbit
  · intro h j hj
    rw [I.getD_incidenceBits hi₀ hj, I.getD_incidenceBits hi hj, decide_eq_decide]
    exact h ⟨j, hj⟩

private lemma isFirstOccurNat_iff (I : MaxKCoverInstance) {i : ℕ} (hi : i < I.m) :
    isFirstOccurNat I i = true ↔
      ∀ (i₀ : ℕ) (hi₀ : i₀ < I.m), i₀ < i → I.sets ⟨i₀, hi₀⟩ ≠ I.sets ⟨i, hi⟩ := by
  rw [isFirstOccurNat, List.all_eq_true]
  simp only [List.mem_range, Bool.not_eq_true']
  refine ⟨fun h i₀ hi₀ hlt heq ↦ ?_, fun h i₀ hlt ↦ ?_⟩
  · exact Bool.false_ne_true ((h i₀ hlt).symm.trans ((eqRowBits_iff I hi₀ hi).mpr heq))
  · exact Bool.eq_false_iff.mpr fun heq ↦
      h i₀ (hlt.trans hi) hlt ((eqRowBits_iff I (hlt.trans hi) hi).mp heq)

private lemma firstOccurFinList_map_val (I : MaxKCoverInstance) :
    (firstOccurFinList I).map Fin.val = firstOccurList I := by
  dsimp only [firstOccurFinList, firstOccurList]
  have hfin : (List.finRange I.m).map Fin.val = List.range I.m :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.filter_map]
  congr 1
  refine List.filter_congr fun i _ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  dsimp only [Function.comp_apply]
  rw [isFirstOccurNat_iff I i.isLt, List.all_eq_true]
  simp only [List.mem_finRange, true_implies, decide_eq_true_eq]
  exact ⟨fun h i₀ hi₀ hlt ↦ h ⟨i₀, hi₀⟩ hlt, fun h ⟨i₀, hi₀⟩ hlt ↦ h i₀ hi₀ hlt⟩

private lemma dedupMaxKCover_m_eq (I : MaxKCoverInstance) :
    (dedupMaxKCover I).m = (firstOccurList I).length := by
  rw [← firstOccurFinList_map_val I, List.length_map]; rfl

private lemma mem_firstOccurList_iff (I : MaxKCoverInstance) (i : ℕ) :
    i ∈ firstOccurList I ↔ i < I.m ∧ isFirstOccurNat I i = true := by
  simp [firstOccurList]

private lemma getElem_firstOccurList_lt (I : MaxKCoverInstance) {u : ℕ}
    (hu : u < (firstOccurList I).length) : (firstOccurList I)[u] < I.m :=
  ((mem_firstOccurList_iff I _).mp (List.getElem_mem hu)).1

private lemma pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j _ hj hij ↦ by simp [hij]

private lemma pairwise_lt_firstOccurList (I : MaxKCoverInstance) :
    (firstOccurList I).Pairwise (· < ·) :=
  (pairwise_lt_range I.m).filter (isFirstOccurNat I)

private lemma nodup_firstOccurList (I : MaxKCoverInstance) : (firstOccurList I).Nodup :=
  (List.nodup_range).filter (isFirstOccurNat I)

private lemma getElem_firstOccurList_strictMono (I : MaxKCoverInstance) {u v : ℕ}
    (hu : u < (firstOccurList I).length) (hv : v < (firstOccurList I).length) (huv : u < v) :
    (firstOccurList I)[u]'hu < (firstOccurList I)[v]'hv :=
  (List.pairwise_iff_getElem.mp (pairwise_lt_firstOccurList I)) u v hu hv huv

private lemma getElem_firstOccurFinList_val (I : MaxKCoverInstance)
    {u : ℕ} (hu : u < (dedupMaxKCover I).m) :
    ((firstOccurFinList I)[u]'hu).val =
      (firstOccurList I)[u]'(dedupMaxKCover_m_eq I ▸ hu) := by
  refine Option.some.inj ?_
  have hu1 : u < (firstOccurFinList I).length := hu
  rw [← List.getElem?_eq_getElem (dedupMaxKCover_m_eq I ▸ hu),
    ← firstOccurFinList_map_val I, List.getElem?_map, List.getElem?_eq_getElem hu1]
  rfl

private lemma list_range_filter_rank (p : ℕ → Bool) {m i : ℕ} (hi : i < m) (hp : p i = true) :
    let L := (List.range m).filter p
    let r := ((List.range i).filter p).length
    ∃ hr : r < L.length, L[r]'hr = i := by
  intro L r
  have hsplit : List.range m = List.range i ++ i :: (List.range (m - (i + 1))).map (i + 1 + ·) := by
    have hm : m = i + 1 + (m - (i + 1)) := by omega
    conv_lhs => rw [hm, List.range_add, List.range_succ]
    simp [List.append_assoc]
  have hfilt : L = (List.range i).filter p ++
      i :: ((List.range (m - (i + 1))).map (i + 1 + ·)).filter p := by
    dsimp only [L]
    rw [hsplit, List.filter_append, List.filter_cons, hp]
    rfl
  have hr : r < L.length := by rw [hfilt, List.length_append, List.length_cons]; omega
  refine ⟨hr, Option.some.inj ?_⟩
  rw [← List.getElem?_eq_getElem hr, hfilt, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero]

private lemma exists_firstOccur_sets_eq (I : MaxKCoverInstance) :
    ∀ (i : ℕ) (hi : i < I.m),
      ∃ u : Fin (dedupMaxKCover I).m, (dedupMaxKCover I).sets u = I.sets ⟨i, hi⟩ := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases hf : isFirstOccurNat I i
    · have hex : ∃ i₀ < i, eqRowBits I i₀ i = true := by
        by_contra hnone
        push Not at hnone
        have htr : isFirstOccurNat I i = true := by
          rw [isFirstOccurNat, List.all_eq_true]
          intro i₀ hi₀
          rw [Bool.not_eq_true']
          exact Bool.eq_false_iff.mpr (hnone i₀ (List.mem_range.mp hi₀))
        rw [htr] at hf; cases hf
      rcases hex with ⟨i₀, hi₀, heq⟩
      obtain ⟨u, hu⟩ := ih i₀ hi₀ (hi₀.trans hi)
      exact ⟨u, hu.trans ((eqRowBits_iff I (hi₀.trans hi) hi).mp heq)⟩
    · have himem : i ∈ firstOccurList I := (mem_firstOccurList_iff I i).mpr ⟨hi, hf⟩
      obtain ⟨u, hu, hget⟩ := List.mem_iff_getElem.mp himem
      have hu' : u < (dedupMaxKCover I).m := by rw [dedupMaxKCover_m_eq]; exact hu
      refine ⟨⟨u, hu'⟩, ?_⟩
      dsimp only [dedupMaxKCover]
      change I.sets ((firstOccurFinList I)[u]'hu') = I.sets ⟨i, hi⟩
      congr 1; ext
      rw [getElem_firstOccurFinList_val I hu']
      exact hget

private lemma computableInPolyTime_isFirstOccurNat :
    ComputableInPolyTime (encodeProdList encodeMaxKCover unaryUnit) encodeBool
      (fun p : MaxKCoverInstance × ℕ ↦ isFirstOccurNat p.1 p.2) := by
  let enc1 := encodeProdList encodeMaxKCover unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hbits3 : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun q : ((MaxKCoverInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.1.incidenceBits) :=
    (pfst.comp pfst).comp (pfst.comp computableInPolyTime_maxKCover_incidenceBits)
  have hn3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : ((MaxKCoverInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.1.n) :=
    (pfst.comp pfst).comp (pfst.comp computableInPolyTime_maxKCover_n)
  have hi3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : ((MaxKCoverInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hi₀3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : ((MaxKCoverInstance × ℕ) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hj3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : ((MaxKCoverInstance × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦ q.1.1.n) :=
    pfst.comp (pfst.comp computableInPolyTime_maxKCover_n)
  have heqRow : ComputableInPolyTime enc2 encodeBool
      (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦ eqRowBits q.1.1 q.2 q.1.2) :=
    hn2.forall_lt
      ((pgetD hbits3 (padd (pmul hi₀3 hn3) hj3)).beq_bool
        (pgetD hbits3 (padd (pmul hi3 hn3) hj3)))
  exact psnd.forall_lt heqRow.not

/-- The number of subsets in `dedupMaxKCover I` never exceeds `I.m`. -/
lemma dedupMaxKCover_m_le (I : MaxKCoverInstance) : (dedupMaxKCover I).m ≤ I.m := by
  rw [dedupMaxKCover_m_eq]
  dsimp only [firstOccurList]
  exact (List.length_filter_le _ _).trans (by simp)

/-- `dedupMaxKCover` is computable in deterministic polynomial time under `encodeMaxKCover`. -/
theorem computableInPolyTime_dedupMaxKCover :
    ComputableInPolyTime encodeMaxKCover encodeMaxKCover dedupMaxKCover := by
  have hn := computableInPolyTime_maxKCover_n
  have hm := computableInPolyTime_maxKCover_m
  have hk := computableInPolyTime_maxKCover_k
  have hbits := computableInPolyTime_maxKCover_incidenceBits
  have hm' : ComputableInPolyTime encodeMaxKCover unaryUnit (fun I ↦ (dedupMaxKCover I).m) :=
    (hm.count_lt computableInPolyTime_isFirstOccurNat).of_eq fun I ↦
      (dedupMaxKCover_m_eq I).symm
  let enc1 := encodeProdList encodeMaxKCover unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦ q.1.1.incidenceBits) := pfst.comp (pfst.comp hbits)
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦ q.1.1.n) := pfst.comp (pfst.comp hn)
  have hi2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hrow := (pfst.comp hn).build_bool_list (pgetD hbits2 (padd (pmul hi2 hn2) hj2))
  have hcondRow := ComputableInPolyTime.ite computableInPolyTime_isFirstOccurNat hrow (pconst [])
  have hfb := hm.build_flatMap_bool hcondRow
  refine PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.mkMaxKCover hn hm' hfb hk
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun I ↦ ?_) (fun _ ↦ rfl)
  dsimp only
  rw [MaxKCoverInstance.incidenceBits_def]
  let rowBits (i : ℕ) : List Bool :=
    (List.range I.n).map fun j ↦ I.incidenceBits.getD (i * I.n + j) false
  have hrow_eq : ∀ u : Fin (dedupMaxKCover I).m,
      ((List.finRange (dedupMaxKCover I).n).map
        fun j ↦ decide (j ∈ (dedupMaxKCover I).sets u)) =
        rowBits ((firstOccurFinList I)[u.val]'u.isLt).val := fun u ↦ by
    refine map_finRange_eq_range I.n _ _ fun j ↦ ?_
    change decide (j ∈ I.sets ((firstOccurFinList I)[u.val]'u.isLt)) = _
    exact (I.getD_incidenceBits ((firstOccurFinList I)[u.val]'u.isLt).isLt j.isLt).symm
  have hfin_map : (List.finRange (firstOccurFinList I).length).map
      (fun u : Fin (firstOccurFinList I).length ↦ ((firstOccurFinList I)[u.val]'u.isLt).val) =
      firstOccurList I := by
    rw [← firstOccurFinList_map_val I]
    refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have hflat : (List.finRange (dedupMaxKCover I).m).flatMap
      (fun u ↦ (List.finRange (dedupMaxKCover I).n).map
        fun j ↦ decide (j ∈ (dedupMaxKCover I).sets u)) =
      (firstOccurList I).flatMap rowBits := by
    have hcongr := List.flatMap_congr (l := List.finRange (dedupMaxKCover I).m)
      fun u _ ↦ hrow_eq u
    rw [hcongr, ← hfin_map, List.flatMap_map]
    rfl
  rw [hflat]
  dsimp only [firstOccurList]
  have hfilter_flatMap : ∀ (L : List ℕ) (p : ℕ → Bool) (f : ℕ → List Bool),
      (L.filter p).flatMap f = L.flatMap fun i ↦ if p i then f i else [] := fun L p f ↦ by
    induction L with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : p x = true
      · simp [hx, ih]
      · have hxf : p x = false := Bool.eq_false_iff.mpr hx
        simp [hxf, ih]
  exact hfilter_flatMap (List.range I.m) (isFirstOccurNat I) rowBits

/-- `liftMaxKCover` is computable in deterministic polynomial time from
`encodeProdList encodeMaxKCover encodeFinsetNat` to `encodeFinsetNat`. -/
theorem computableInPolyTime_liftMaxKCover :
    ComputableInPolyTime (encodeProdList encodeMaxKCover encodeFinsetNat) encodeFinsetNat
      liftMaxKCover := by
  let enc := encodeProdList encodeMaxKCover encodeFinsetNat
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hm : ComputableInPolyTime enc unaryUnit (fun p : MaxKCoverInstance × Finset ℕ ↦ p.1.m) :=
    pfst.comp computableInPolyTime_maxKCover_m
  have hisFirst1 : ComputableInPolyTime enc1 encodeBool
      (fun q : (MaxKCoverInstance × Finset ℕ) × ℕ ↦ isFirstOccurNat q.1.1 q.2) :=
    ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_isFirstOccurNat
  have hisFirst2 : ComputableInPolyTime enc2 encodeBool
      (fun q : ((MaxKCoverInstance × Finset ℕ) × ℕ) × ℕ ↦ isFirstOccurNat q.1.1.1 q.2) :=
    (((pfst.comp pfst).comp pfst).prodMk psnd).comp computableInPolyTime_isFirstOccurNat
  have hrank : ComputableInPolyTime enc1 unaryUnit
      (fun q : (MaxKCoverInstance × Finset ℕ) × ℕ ↦
        ((List.range q.2).filter (isFirstOccurNat q.1.1)).length) :=
    psnd.count_lt hisFirst2
  have hbitsJ0 : ComputableInPolyTime encodeFinsetNat (id : List Bool → List Bool)
      encodeFinsetNat :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbitsJ : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (MaxKCoverInstance × Finset ℕ) × ℕ ↦ encodeFinsetNat q.1.2) :=
    (pfst.comp psnd).comp hbitsJ0
  have hcell : ComputableInPolyTime enc1 encodeBool
      (fun q : (MaxKCoverInstance × Finset ℕ) × ℕ ↦
        isFirstOccurNat q.1.1 q.2 &&
          (encodeFinsetNat q.1.2).getD ((List.range q.2).filter (isFirstOccurNat q.1.1)).length
            false) :=
    hisFirst1.and (pgetD hbitsJ hrank)
  refine
    PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.encodeFinsetNat_of_boolList
    (hm.build_bool_list hcell) fun ⟨I, J'⟩ ↦ ?_
  ext i
  rw [mem_decodeBoolListToFinsetNat_iff, liftMaxKCover_def, Finset.mem_image]
  by_cases hi : i < I.m
  · have hget : ((List.range I.m).map fun k ↦
        isFirstOccurNat I k &&
          (encodeFinsetNat J').getD ((List.range k).filter (isFirstOccurNat I)).length false).getD
          i false =
        (isFirstOccurNat I i &&
          (encodeFinsetNat J').getD ((List.range i).filter (isFirstOccurNat I)).length false) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]; simp
    dsimp only
    rw [hget, Bool.and_eq_true, getD_encodeFinsetNat, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hu, hgetu⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hval := getElem_firstOccurFinList_val I u.isLt
      change ((firstOccurFinList I)[u.val]'u.isLt).val = i at hgetu
      rw [hval] at hgetu
      have himem : i ∈ firstOccurList I := by
        rw [← hgetu]; exact List.getElem_mem (dedupMaxKCover_m_eq I ▸ u.isLt)
      have hfirst : isFirstOccurNat I i = true := ((mem_firstOccurList_iff I i).mp himem).2
      obtain ⟨hr, hrank_eq⟩ := list_range_filter_rank (isFirstOccurNat I) hi hfirst
      change (firstOccurList I)[((List.range i).filter (isFirstOccurNat I)).length]'hr = i
        at hrank_eq
      have hu_eq : u.val = ((List.range i).filter (isFirstOccurNat I)).length :=
        (List.Nodup.getElem_inj_iff (nodup_firstOccurList I)).mp (hgetu.trans hrank_eq.symm)
      exact ⟨hfirst, hu_eq ▸ hu⟩
    · rintro ⟨hfirst, hrankJ⟩
      obtain ⟨hr, hrank_eq⟩ := list_range_filter_rank (isFirstOccurNat I) hi hfirst
      let r := ((List.range i).filter (isFirstOccurNat I)).length
      have hr' : r < (dedupMaxKCover I).m := by rw [dedupMaxKCover_m_eq]; exact hr
      refine ⟨⟨r, hr'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrankJ⟩, ?_⟩
      change ((firstOccurFinList I)[r]'hr').val = i
      rw [getElem_firstOccurFinList_val I hr']
      exact hrank_eq
  · have hfalse : ((List.range I.m).map fun k ↦
        isFirstOccurNat I k &&
          (encodeFinsetNat J').getD ((List.range k).filter (isFirstOccurNat I)).length false).getD
          i false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    dsimp only
    rw [hfalse, Bool.false_eq_true]
    refine iff_of_false ?_ (by decide)
    rintro ⟨u, _, hgetu⟩
    change ((firstOccurFinList I)[u.val]'u.isLt).val = i at hgetu
    rw [getElem_firstOccurFinList_val I u.isLt] at hgetu
    exact hi (hgetu ▸ getElem_firstOccurList_lt I (dedupMaxKCover_m_eq I ▸ u.isLt))

/-- The deduplicated instance `dedupMaxKCover I` always has pairwise distinct sets. -/
theorem hasDistinctSets_dedupMaxKCover (I : MaxKCoverInstance) :
    (dedupMaxKCover I).HasDistinctSets := by
  rw [MaxKCoverInstance.hasDistinctSets_iff]
  intro u v heq
  by_contra hne
  have huv_ne : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
  have huL : u.val < (firstOccurList I).length := dedupMaxKCover_m_eq I ▸ u.isLt
  have hvL : v.val < (firstOccurList I).length := dedupMaxKCover_m_eq I ▸ v.isLt
  have hsets_u : (dedupMaxKCover I).sets u =
      I.sets ⟨(firstOccurList I)[u.val]'huL, getElem_firstOccurList_lt I huL⟩ := by
    dsimp only [dedupMaxKCover]
    congr 1; ext; exact getElem_firstOccurFinList_val I u.isLt
  have hsets_v : (dedupMaxKCover I).sets v =
      I.sets ⟨(firstOccurList I)[v.val]'hvL, getElem_firstOccurList_lt I hvL⟩ := by
    dsimp only [dedupMaxKCover]
    congr 1; ext; exact getElem_firstOccurFinList_val I v.isLt
  rw [hsets_u, hsets_v] at heq
  rcases lt_or_gt_of_ne huv_ne with hlt | hlt
  · have hlt_idx := getElem_firstOccurList_strictMono I huL hvL hlt
    have hv_mem := ((mem_firstOccurList_iff I _).mp (List.getElem_mem hvL)).2
    have hneq := (isFirstOccurNat_iff I (getElem_firstOccurList_lt I hvL)).mp hv_mem
      ((firstOccurList I)[u.val]'huL) (getElem_firstOccurList_lt I huL) hlt_idx
    exact hneq heq
  · have hlt_idx := getElem_firstOccurList_strictMono I hvL huL hlt
    have hu_mem := ((mem_firstOccurList_iff I _).mp (List.getElem_mem huL)).2
    have hneq := (isFirstOccurNat_iff I (getElem_firstOccurList_lt I huL)).mp hu_mem
      ((firstOccurList I)[v.val]'hvL) (getElem_firstOccurList_lt I hvL) hlt_idx
    exact hneq heq.symm

/-- Lifting any feasible selection `J'` for `dedupMaxKCover I` produces a feasible selection
`liftMaxKCover (I, J')` for `I`. -/
theorem isFeasible_liftMaxKCover {I : MaxKCoverInstance} {J' : Finset ℕ}
    (hJ' : (dedupMaxKCover I).IsFeasible J') : I.IsFeasible (liftMaxKCover (I, J')) := by
  rw [I.isFeasible_iff]
  rw [(dedupMaxKCover I).isFeasible_iff] at hJ'
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [liftMaxKCover_def, Finset.mem_image] at hi
    rcases hi with ⟨u, _, rfl⟩
    exact ((firstOccurFinList I)[u.val]'u.isLt).isLt
  · rw [liftMaxKCover_def]
    refine Finset.card_image_le.trans ?_
    have hle : (Finset.univ.filter fun u : Fin (dedupMaxKCover I).m ↦ u.val ∈ J').card ≤
        J'.card := by
      have hinj : Function.Injective (Fin.val : Fin (dedupMaxKCover I).m → ℕ) := Fin.val_injective
      rw [← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card fun x hx ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hu).2
    exact hle.trans hJ'.2

/-- Lifting a feasible selection `J'` for `dedupMaxKCover I` preserves the exact coverage
cardinality. -/
theorem coverCard_liftMaxKCover {I : MaxKCoverInstance} {J' : Finset ℕ}
    (hJ' : (dedupMaxKCover I).IsFeasible J') :
    I.coverCard (liftMaxKCover (I, J')) = (dedupMaxKCover I).coverCard J' := by
  rw [I.coverCard_def, (dedupMaxKCover I).coverCard_def]
  have hset : I.coverSet (liftMaxKCover (I, J')) = (dedupMaxKCover I).coverSet J' := by
    ext j
    rw [I.mem_coverSet_iff]
    refine Iff.trans ?_ ((dedupMaxKCover I).mem_coverSet_iff J' j).symm
    constructor
    · rintro ⟨i, hi, hj⟩
      rw [liftMaxKCover_def, Finset.mem_image] at hi
      rcases hi with ⟨u, hu, hui⟩
      have huJ' : u.val ∈ J' := (Finset.mem_filter.mp hu).2
      have hi_eq : (firstOccurFinList I)[u.val]'u.isLt = i := Fin.ext hui
      exact ⟨u, huJ', by
        change j ∈ I.sets ((firstOccurFinList I)[u.val]'u.isLt); rw [hi_eq]; exact hj⟩
    · rintro ⟨u, huJ', hj⟩
      have hu_lt : u.val < (dedupMaxKCover I).m :=
        ((dedupMaxKCover I).isFeasible_iff J').mp hJ' |>.1 u.val huJ'
      refine ⟨(firstOccurFinList I)[u.val]'u.isLt, ?_, hj⟩
      rw [liftMaxKCover_def, Finset.mem_image]
      exact ⟨⟨u.val, hu_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huJ'⟩, rfl⟩
  rw [hset]
  rfl

/-- Deduplication preserves the optimal $k$-coverage value: `(dedupMaxKCover I).opt = I.opt`. -/
theorem opt_dedupMaxKCover_eq (I : MaxKCoverInstance) : (dedupMaxKCover I).opt = I.opt := by
  refine le_antisymm ?_ ?_
  · rw [(dedupMaxKCover I).opt_le_iff]
    intro J' hJ'
    rw [← coverCard_liftMaxKCover hJ']
    exact I.coverCard_le_opt (isFeasible_liftMaxKCover hJ')
  · rw [I.opt_le_iff]
    intro J hJ
    obtain ⟨_, hJ_card⟩ := (I.isFeasible_iff J).mp hJ
    classical
    let pickU : Fin I.m → Fin (dedupMaxKCover I).m := fun i ↦
      Classical.choose (exists_firstOccur_sets_eq I i.val i.isLt)
    have hpickU : ∀ i : Fin I.m, (dedupMaxKCover I).sets (pickU i) = I.sets i := fun i ↦
      Classical.choose_spec (exists_firstOccur_sets_eq I i.val i.isLt)
    let J' : Finset ℕ :=
      (Finset.univ.filter fun i : Fin I.m ↦ i.val ∈ J).image (fun i ↦ (pickU i).val)
    have hJ'_feas : (dedupMaxKCover I).IsFeasible J' := by
      rw [(dedupMaxKCover I).isFeasible_iff]
      refine ⟨fun u hu ↦ ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact (pickU i).isLt
      · refine Finset.card_image_le.trans ?_
        have hle : (Finset.univ.filter fun i : Fin I.m ↦ i.val ∈ J).card ≤ J.card := by
          rw [← Finset.card_image_of_injective _
            (Fin.val_injective : Function.Injective (Fin.val : Fin I.m → ℕ))]
          exact Finset.card_le_card fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hi).2
        exact hle.trans hJ_card
    have hcov_le : I.coverCard J ≤ (dedupMaxKCover I).coverCard J' := by
      rw [I.coverCard_def, (dedupMaxKCover I).coverCard_def]
      refine Finset.card_le_card fun j hj ↦ ?_
      rcases (I.mem_coverSet_iff J j).mp hj with ⟨i, hiJ, hji⟩
      refine ((dedupMaxKCover I).mem_coverSet_iff J' j).mpr ⟨pickU i, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiJ⟩, rfl⟩
      · rw [hpickU i]; exact hji
    exact hcov_le.trans ((dedupMaxKCover I).coverCard_le_opt hJ'_feas)

/-- Lifting a `c`-approximate solution `J'` for `dedupMaxKCover I` yields a `c`-approximate
solution `liftMaxKCover (I, J')` for `I`. -/
theorem isApprox_liftMaxKCover {I : MaxKCoverInstance} {c : ℝ} {J' : Finset ℕ}
    (hJ' : (dedupMaxKCover I).IsApprox c J') : I.IsApprox c (liftMaxKCover (I, J')) := by
  rw [(dedupMaxKCover I).isApprox_iff] at hJ'
  rw [I.isApprox_iff]
  refine ⟨isFeasible_liftMaxKCover hJ'.1, ?_⟩
  rw [coverCard_liftMaxKCover hJ'.1, ← opt_dedupMaxKCover_eq I]
  exact hJ'.2

/-- Concrete non-degenerate `MaxKCoverInstance` with duplicate subsets (`{0}`, `{0}`, `{0, 1}`)
and budget `k = 1`, illustrating nontrivial deduplication and lifting. -/
def dupWitnessMaxKCover : MaxKCoverInstance where
  n := 2
  m := 3
  sets := fun | 0 => {0} | 1 => {0} | 2 => {0, 1}
  k := 1

/-- Non-vacuity witness for deduplication: `dedupMaxKCover dupWitnessMaxKCover` strictly reduces
`m` from `3` to `2`, has distinct sets, preserves `opt = 2`, and `liftMaxKCover` lifts `{1}`
to `{2}` as an exact `1`-approximation. -/
theorem dupWitnessMaxKCover_spec :
    (dedupMaxKCover dupWitnessMaxKCover).m = 2 ∧
    (dedupMaxKCover dupWitnessMaxKCover).HasDistinctSets ∧
    (dedupMaxKCover dupWitnessMaxKCover).opt = 2 ∧
    liftMaxKCover (dupWitnessMaxKCover, {1}) = {2} ∧
    dupWitnessMaxKCover.IsApprox 1 (liftMaxKCover (dupWitnessMaxKCover, {1})) := by
  have hm : (dedupMaxKCover dupWitnessMaxKCover).m = 2 := by decide
  have hd : (dedupMaxKCover dupWitnessMaxKCover).HasDistinctSets :=
    hasDistinctSets_dedupMaxKCover dupWitnessMaxKCover
  have hlift : liftMaxKCover (dupWitnessMaxKCover, {1}) = {2} := by decide
  have hfeas : (dedupMaxKCover dupWitnessMaxKCover).IsFeasible {1} := by decide
  have hcard : (dedupMaxKCover dupWitnessMaxKCover).coverCard {1} = 2 := by decide
  have hopt_dedup : (dedupMaxKCover dupWitnessMaxKCover).opt = 2 :=
    le_antisymm ((dedupMaxKCover dupWitnessMaxKCover).opt_le_n)
      (hcard ▸ (dedupMaxKCover dupWitnessMaxKCover).coverCard_le_opt hfeas)
  have happrox_dedup : (dedupMaxKCover dupWitnessMaxKCover).IsApprox 1 {1} :=
    ((dedupMaxKCover dupWitnessMaxKCover).isApprox_iff 1 {1}).mpr
      ⟨hfeas, by rw [hopt_dedup, hcard]; norm_num⟩
  exact ⟨hm, hd, hopt_dedup, hlift, isApprox_liftMaxKCover happrox_dedup⟩

end PaperLib.Computability.Complexity.MaxKCover
