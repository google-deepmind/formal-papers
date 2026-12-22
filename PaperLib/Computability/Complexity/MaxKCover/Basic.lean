module

public import PaperLib.Computability.Complexity.MaxKCover.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith

/-!
# Boundary Regimes and Exact Single-Set Solvability for Max-$k$-Cover

Establishes the unconditional boundary regimes for Maximum $k$-Coverage under standard Lean
axioms: zero-budget (`k = 0`) and empty-universe (`n = 0`) instances have `opt = 0` and accept
`∅` as a `c`-approximate solution for every `c : ℝ`; instances with `k ≤ 1` are solvable exactly in
deterministic polynomial time via `PaperLib.Computability.Complexity.MaxKCover.solveMaxOneCover`;
and no function achieves approximation ratio `c > 1` across all `MaxKCoverInstance` inputs.

## Main declarations

- **Zero-budget & empty-universe regimes**:
  `PaperLib.Computability.Complexity.MaxKCover.coverCard_eq_zero_of_k_eq_zero`,
  `PaperLib.Computability.Complexity.MaxKCover.opt_eq_zero_of_k_eq_zero`,
  `PaperLib.Computability.Complexity.MaxKCover.opt_eq_zero_of_n_eq_zero`,
  `PaperLib.Computability.Complexity.MaxKCover.isApprox_empty_of_opt_eq_zero`,
  `PaperLib.Computability.Complexity.MaxKCover.isApprox_empty_of_k_eq_zero_or_n_eq_zero`.
- **Single-set exact polynomial-time solver ($k \le 1$)**:
  `PaperLib.Computability.Complexity.MaxKCover.solveMaxOneCover`,
  `PaperLib.Computability.Complexity.MaxKCover.solveMaxOneCover_def`,
  `PaperLib.Computability.Complexity.MaxKCover.solveMaxOneCover_of_k_eq_zero`,
  `PaperLib.Computability.Complexity.MaxKCover.solveMaxOneCover_of_m_eq_zero`,
  `PaperLib.Computability.Complexity.MaxKCover.isFeasible_solveMaxOneCover`,
  `PaperLib.Computability.Complexity.MaxKCover.coverCard_solveMaxOneCover_eq_opt`,
  `PaperLib.Computability.Complexity.MaxKCover.isApprox_one_solveMaxOneCover`,
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_solveMaxOneCover`,
  `PaperLib.Computability.Complexity.MaxKCover.exists_polyTime_solveMaxOneCover`.
- **Impossibility above ratio $1$**:
  `PaperLib.Computability.Complexity.MaxKCover.unitCoverInstance`,
  `PaperLib.Computability.Complexity.MaxKCover.unitCoverInstance_hasDistinctSets_and_opt`,
  `PaperLib.Computability.Complexity.MaxKCover.exists_not_isApprox_of_one_lt`,
  `PaperLib.Computability.Complexity.MaxKCover.not_forall_isApprox_of_one_lt`.

## References

- G. L. Nemhauser, L. A. Wolsey, and M. L. Fisher, "An analysis of approximations for maximizing
  submodular set functions—I," *Mathematical Programming*, 1978, DOI `10.1007/bf01588971`.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN `978-0-521-42426-4`.
* Marina Drygala, Silvio Lattanzi, Andreas Maggiori, Miltiadis Stouras, Ola Svensson, et al.,
  *Data-Driven Solution Portfolios*, arXiv:2412.00717 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability.Complexity.MaxKCover
open _root_.Computability

/-! ### Local Arithmetic and Combinator Helpers -/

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

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

/-! ### Boundary Regimes for Max-$k$-Cover (`k = 0`, `n = 0`, `k ≤ 1`, `c > 1`) -/

/-- When `I.k = 0`, every feasible index set `J` covers `0` ground elements. -/
theorem coverCard_eq_zero_of_k_eq_zero {I : MaxKCoverInstance} (hk : I.k = 0) {J : Finset ℕ}
    (hJ : I.IsFeasible J) : I.coverCard J = 0 := by
  rw [MaxKCoverInstance.isFeasible_iff, hk] at hJ
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ.2), I.coverCard_empty]

/-- When `I.k = 0`, the optimal coverage value `I.opt` is `0`. -/
theorem opt_eq_zero_of_k_eq_zero {I : MaxKCoverInstance} (hk : I.k = 0) : I.opt = 0 :=
  Nat.eq_zero_of_le_zero ((I.opt_le_iff 0).mpr fun _ hJ ↦
    Nat.le_of_eq (coverCard_eq_zero_of_k_eq_zero hk hJ))

/-- When `I.n = 0`, the optimal coverage value `I.opt` is `0`. -/
theorem opt_eq_zero_of_n_eq_zero {I : MaxKCoverInstance} (hn : I.n = 0) : I.opt = 0 :=
  Nat.eq_zero_of_le_zero (hn ▸ I.opt_le_n)

/-- Whenever `I.opt = 0`, the empty selection `∅` is a `c`-approximate solution for every `c : ℝ`.
-/
theorem isApprox_empty_of_opt_eq_zero {I : MaxKCoverInstance} (hopt : I.opt = 0) (c : ℝ) :
    I.IsApprox c ∅ := by
  rw [MaxKCoverInstance.isApprox_iff]
  exact ⟨I.isFeasible_empty, by simp [hopt]⟩

/-- When `I.k = 0 ∨ I.n = 0`, the empty selection `∅` is a `c`-approximate solution for `I` for
every real ratio `c`. -/
theorem isApprox_empty_of_k_eq_zero_or_n_eq_zero {I : MaxKCoverInstance}
    (h : I.k = 0 ∨ I.n = 0) (c : ℝ) : I.IsApprox c ∅ :=
  isApprox_empty_of_opt_eq_zero (h.elim opt_eq_zero_of_k_eq_zero opt_eq_zero_of_n_eq_zero) c

/-- Exact single-set Max-$k$-Cover solver: returns `∅` when `I.k = 0` or `I.m = 0`, and otherwise
returns `{iStar.1}` for the smallest index `iStar : Fin I.m` maximizing `(I.sets i).card`. -/
def solveMaxOneCover (I : MaxKCoverInstance) : Finset ℕ :=
  if hk : I.k = 0 ∨ I.m = 0 then ∅
  else
    have hm : (Finset.univ : Finset (Fin I.m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero fun h ↦ hk (Or.inr h)⟩, Finset.mem_univ _⟩
    let bestCard := (Finset.univ : Finset (Fin I.m)).sup' hm fun i ↦ (I.sets i).card
    let C := (Finset.univ : Finset (Fin I.m)).filter fun i ↦ (I.sets i).card = bestCard
    have hC : C.Nonempty :=
      let ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hm fun i ↦ (I.sets i).card
      ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩
    {(C.min' hC).val}

/-- Definitional unfolding of `PaperLib.Computability.Complexity.MaxKCover.solveMaxOneCover`. -/
lemma solveMaxOneCover_def (I : MaxKCoverInstance) :
    solveMaxOneCover I =
      (if hk : I.k = 0 ∨ I.m = 0 then ∅
       else
         have hm : (Finset.univ : Finset (Fin I.m)).Nonempty :=
           ⟨⟨0, Nat.pos_of_ne_zero fun h ↦ hk (Or.inr h)⟩, Finset.mem_univ _⟩
         let bestCard := (Finset.univ : Finset (Fin I.m)).sup' hm fun i ↦ (I.sets i).card
         let C := (Finset.univ : Finset (Fin I.m)).filter fun i ↦ (I.sets i).card = bestCard
         have hC : C.Nonempty :=
           let ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hm fun i ↦ (I.sets i).card
           ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩
         {(C.min' hC).val}) := by
  rfl

/-- When `I.k = 0`, `solveMaxOneCover I = ∅`. -/
@[simp, grind =]
lemma solveMaxOneCover_of_k_eq_zero {I : MaxKCoverInstance} (hk : I.k = 0) :
    solveMaxOneCover I = ∅ := by
  rw [solveMaxOneCover_def]
  split_ifs with h
  · rfl
  · exact (h (Or.inl hk)).elim

/-- When `I.m = 0`, `solveMaxOneCover I = ∅`. -/
@[simp, grind =]
lemma solveMaxOneCover_of_m_eq_zero {I : MaxKCoverInstance} (hm : I.m = 0) :
    solveMaxOneCover I = ∅ := by
  rw [solveMaxOneCover_def]
  split_ifs with h
  · rfl
  · exact (h (Or.inr hm)).elim

private lemma exists_solveMaxOneCover_eq_singleton {I : MaxKCoverInstance} (hk : I.k ≠ 0)
    (hm : I.m ≠ 0) :
    ∃ iStar : Fin I.m,
      (∀ r : Fin I.m, (I.sets r).card ≤ (I.sets iStar).card) ∧
      (∀ r : Fin I.m, (I.sets r).card = (I.sets iStar).card → iStar ≤ r) ∧
      solveMaxOneCover I = {iStar.val} := by
  have hmne : (Finset.univ : Finset (Fin I.m)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
  let bestCard := (Finset.univ : Finset (Fin I.m)).sup' hmne fun i ↦ (I.sets i).card
  let C := (Finset.univ : Finset (Fin I.m)).filter fun i ↦ (I.sets i).card = bestCard
  have hC : C.Nonempty :=
    let ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hmne fun i ↦ (I.sets i).card
    ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩
  let iStar := C.min' hC
  have hiStar_eq : (I.sets iStar).card = bestCard := (Finset.mem_filter.mp (C.min'_mem hC)).2
  refine ⟨iStar, fun r ↦ ?_, fun r hr ↦ ?_, ?_⟩
  · rw [hiStar_eq]; exact Finset.le_sup' (fun i ↦ (I.sets i).card) (Finset.mem_univ r)
  · exact C.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr.trans hiStar_eq⟩)
  · rw [solveMaxOneCover_def]
    split_ifs with h
    · exact (not_or.mpr ⟨hk, hm⟩ h).elim
    · rfl

private lemma coverSet_singleton_fin {I : MaxKCoverInstance} (i : Fin I.m) :
    I.coverSet {i.val} = I.sets i := by
  ext j
  simp only [MaxKCoverInstance.mem_coverSet_iff, Finset.mem_singleton]
  exact ⟨fun ⟨r, hr, hj⟩ ↦ by cases Fin.ext hr; exact hj, fun hj ↦ ⟨i, rfl, hj⟩⟩

/-- `solveMaxOneCover I` is feasible for every `I : MaxKCoverInstance`. -/
theorem isFeasible_solveMaxOneCover (I : MaxKCoverInstance) :
    I.IsFeasible (solveMaxOneCover I) := by
  by_cases hk : I.k = 0
  · rw [solveMaxOneCover_of_k_eq_zero hk]; exact I.isFeasible_empty
  by_cases hm : I.m = 0
  · rw [solveMaxOneCover_of_m_eq_zero hm]; exact I.isFeasible_empty
  rcases exists_solveMaxOneCover_eq_singleton hk hm with ⟨iStar, _, _, heq⟩
  rw [heq, MaxKCoverInstance.isFeasible_iff]
  exact ⟨fun r hr ↦ by rw [Finset.mem_singleton.mp hr]; exact iStar.isLt,
    by simp [Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk)]⟩

/-- When `I.k ≤ 1`, `solveMaxOneCover I` attains exact optimal coverage `I.opt`. -/
theorem coverCard_solveMaxOneCover_eq_opt {I : MaxKCoverInstance} (hk : I.k ≤ 1) :
    I.coverCard (solveMaxOneCover I) = I.opt := by
  refine le_antisymm (I.coverCard_le_opt (isFeasible_solveMaxOneCover I)) ?_
  by_cases hk0 : I.k = 0
  · rw [opt_eq_zero_of_k_eq_zero hk0]; exact Nat.zero_le _
  by_cases hm0 : I.m = 0
  · have hopt0 : I.opt = 0 := Nat.eq_zero_of_le_zero ((I.opt_le_iff 0).mpr fun J hJ ↦ by
      rw [MaxKCoverInstance.isFeasible_iff, hm0] at hJ
      have hJempty : J = ∅ :=
        Finset.eq_empty_of_forall_notMem fun r hr ↦ Nat.not_lt_zero r (hJ.1 r hr)
      rw [hJempty, I.coverCard_empty])
    rw [hopt0]; exact Nat.zero_le _
  rcases exists_solveMaxOneCover_eq_singleton hk0 hm0 with ⟨iStar, hmax, _, heq⟩
  rw [heq, MaxKCoverInstance.coverCard_def, coverSet_singleton_fin, I.opt_le_iff]
  intro J hJ
  rw [MaxKCoverInstance.isFeasible_iff] at hJ
  have hcard1 : J.card ≤ 1 := hJ.2.trans hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard1 with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, I.coverCard_empty]; exact Nat.zero_le _
  · rcases Finset.card_eq_one.mp h1 with ⟨r, rfl⟩
    have hr_lt : r < I.m := hJ.1 r (Finset.mem_singleton_self r)
    rw [MaxKCoverInstance.coverCard_def, coverSet_singleton_fin ⟨r, hr_lt⟩]
    exact hmax ⟨r, hr_lt⟩

/-- When `I.k ≤ 1`, `solveMaxOneCover I` is an exact (`1`-approximate) solution for `I`. -/
theorem isApprox_one_solveMaxOneCover {I : MaxKCoverInstance} (hk : I.k ≤ 1) :
    I.IsApprox 1 (solveMaxOneCover I) := by
  rw [MaxKCoverInstance.isApprox_iff]
  exact ⟨isFeasible_solveMaxOneCover I, by
    simpa only [one_mul, Nat.cast_le] using (coverCard_solveMaxOneCover_eq_opt hk).ge⟩

private def setCardBits (I : MaxKCoverInstance) (i : ℕ) : ℕ :=
  ((List.range I.n).filter fun j ↦ I.incidenceBits.getD (i * I.n + j) false).length

private def isBestSingleBit (I : MaxKCoverInstance) (i : ℕ) : Bool :=
  decide (0 < I.k) && decide (i < I.m) &&
    (List.range I.m).all fun i' ↦
      if decide (i' < i) then decide (setCardBits I i' < setCardBits I i)
      else decide (setCardBits I i' ≤ setCardBits I i)

private lemma setCardBits_eq_card (I : MaxKCoverInstance) {i : ℕ} (hi : i < I.m) :
    setCardBits I i = (I.sets ⟨i, hi⟩).card := by
  rw [setCardBits]
  have hnodup :
      ((List.range I.n).filter fun j ↦ I.incidenceBits.getD (i * I.n + j) false).Nodup :=
    (List.nodup_range (n := I.n)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun j hj ↦ ⟨j, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
      exact hj.1⟩)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h) (fun x hx ↦ ?_)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
    have hbit := hj.2
    rw [I.getD_incidenceBits hi hj.1, decide_eq_true_eq] at hbit
    exact hbit
  · refine ⟨x.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt, ?_⟩), rfl⟩
    rw [I.getD_incidenceBits hi x.isLt, decide_eq_true_eq]
    exact hx

/-- `PaperLib.Computability.Complexity.MaxKCover.solveMaxOneCover` is computable in deterministic
polynomial time from `encodeMaxKCover` to `encodeFinsetNat`. -/
theorem computableInPolyTime_solveMaxOneCover :
    ComputableInPolyTime encodeMaxKCover encodeFinsetNat solveMaxOneCover := by
  let idB := (id : List Bool → List Bool)
  let enc1 := encodeProdList encodeMaxKCover unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hcard : ComputableInPolyTime enc1 unaryUnit (fun p : MaxKCoverInstance × ℕ ↦
      setCardBits p.1 p.2) := by
    have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p : MaxKCoverInstance × ℕ ↦ p.1.n) :=
      pfst.comp computableInPolyTime_maxKCover_n
    have hbits2 : ComputableInPolyTime enc2 idB
        (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦ q.1.1.incidenceBits) :=
      (pfst.comp pfst).comp computableInPolyTime_maxKCover_incidenceBits
    have hn2 : ComputableInPolyTime enc2 unaryUnit
        (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦ q.1.1.n) :=
      (pfst.comp pfst).comp computableInPolyTime_maxKCover_n
    have hi2 : ComputableInPolyTime enc2 unaryUnit
        (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
    exact hn1.count_lt (pgetD hbits2 (padd (pmul hi2 hn2) psnd))
  have hm1 : ComputableInPolyTime enc1 unaryUnit (fun p : MaxKCoverInstance × ℕ ↦ p.1.m) :=
    pfst.comp computableInPolyTime_maxKCover_m
  have hk1 : ComputableInPolyTime enc1 unaryUnit (fun p : MaxKCoverInstance × ℕ ↦ p.1.k) :=
    pfst.comp computableInPolyTime_maxKCover_k
  have hi2' : ComputableInPolyTime enc2 unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hcard_i : ComputableInPolyTime enc2 unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦ setCardBits q.1.1 q.1.2) := pfst.comp hcard
  have hcard_i' : ComputableInPolyTime enc2 unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦ setCardBits q.1.1 q.2) :=
    ((pfst.comp pfst).prodMk psnd).comp hcard
  have hAllPred : ComputableInPolyTime enc2 encodeBool
      (fun q : (MaxKCoverInstance × ℕ) × ℕ ↦
        if decide (q.2 < q.1.2) then decide (setCardBits q.1.1 q.2 < setCardBits q.1.1 q.1.2)
        else decide (setCardBits q.1.1 q.2 ≤ setCardBits q.1.1 q.1.2)) :=
    ComputableInPolyTime.ite (plt psnd hi2') (plt hcard_i' hcard_i) (ple hcard_i' hcard_i)
  have hisBest : ComputableInPolyTime enc1 encodeBool
      (fun p : MaxKCoverInstance × ℕ ↦ isBestSingleBit p.1 p.2) :=
    ((plt (pconst 0) hk1).and (plt psnd hm1)).and (hm1.forall_lt hAllPred)
  let maskFn : MaxKCoverInstance → List Bool := fun I ↦ (List.range I.m).map (isBestSingleBit I)
  have hMask : ComputableInPolyTime encodeMaxKCover idB maskFn :=
    computableInPolyTime_maxKCover_m.build_bool_list hisBest
  refine
    PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.encodeFinsetNat_of_boolList
      hMask fun I ↦ ?_
  ext i
  rw [mem_decodeBoolListToFinsetNat_iff]
  by_cases hk0 : I.k = 0
  · rw [solveMaxOneCover_of_k_eq_zero hk0]
    simp only [Finset.notMem_empty, false_iff]
    intro hget
    by_cases hi : i < I.m
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [maskFn, hi])] at hget
      simp [maskFn, isBestSingleBit, hk0] at hget
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [maskFn]; omega),
        Option.getD_none] at hget
      cases hget
  · by_cases hm0 : I.m = 0
    · rw [solveMaxOneCover_of_m_eq_zero hm0]
      simp [maskFn, hm0]
    · rcases exists_solveMaxOneCover_eq_singleton hk0 hm0 with ⟨iStar, hmax, hmin, heq⟩
      rw [heq, Finset.mem_singleton]
      by_cases hi : i < I.m
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [maskFn, hi])]
        simp only [maskFn, List.getElem_map, List.getElem_range, Option.getD_some,
          isBestSingleBit, Nat.pos_of_ne_zero hk0, decide_true, hi, Bool.true_and,
          List.all_eq_true, List.mem_range]
        constructor
        · intro hieq
          subst hieq
          intro i' hi'
          rw [setCardBits_eq_card I hi', setCardBits_eq_card I hi, Fin.eta]
          by_cases hlt : i' < iStar.val
          · simp only [hlt, decide_true, ↓reduceIte, decide_eq_true_eq]
            have hle := hmax ⟨i', hi'⟩
            have hne : (I.sets ⟨i', hi'⟩).card ≠ (I.sets iStar).card := fun hcardeq ↦
              Nat.not_le_of_lt hlt (hmin ⟨i', hi'⟩ hcardeq)
            omega
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            exact hmax ⟨i', hi'⟩
        · intro hall
          by_contra hne
          have hspec := hall iStar.val iStar.isLt
          rw [setCardBits_eq_card I iStar.isLt, Fin.eta, setCardBits_eq_card I hi] at hspec
          have hle1 := hmax ⟨i, hi⟩
          have hle2 : (I.sets iStar).card ≤ (I.sets ⟨i, hi⟩).card := by
            by_cases hlt : iStar.val < i
            · simp only [hlt, decide_true, ↓reduceIte, decide_eq_true_eq] at hspec; omega
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq] at hspec
              exact hspec
          have hiStar_le : iStar.val ≤ i := hmin ⟨i, hi⟩ (le_antisymm hle1 hle2)
          have hlt : iStar.val < i := lt_of_le_of_ne hiStar_le (Ne.symm hne)
          simp only [hlt, decide_true, ↓reduceIte, decide_eq_true_eq] at hspec
          omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [maskFn]; omega),
          Option.getD_none]
        simp only [Bool.false_eq_true, iff_false]
        rintro rfl
        exact hi iStar.isLt

/-- Exact polynomial-time solvability for `k ≤ 1`: there exists a deterministic polynomial-time
algorithm computing an exact feasible optimal solution on every instance with `I.k ≤ 1`. -/
theorem exists_polyTime_solveMaxOneCover :
    ∃ alg : MaxKCoverInstance → Finset ℕ,
      ComputableInPolyTime encodeMaxKCover encodeFinsetNat alg ∧
        ∀ I : MaxKCoverInstance, I.k ≤ 1 → I.IsFeasible (alg I) ∧ I.coverCard (alg I) = I.opt :=
  ⟨solveMaxOneCover, computableInPolyTime_solveMaxOneCover,
   fun I hk ↦ ⟨isFeasible_solveMaxOneCover I, coverCard_solveMaxOneCover_eq_opt hk⟩⟩

/-- Canonical singleton Max-$k$-Cover instance $I_1 = (1, 1, (\{0\}), 1)$ with `HasDistinctSets`
and optimal coverage `1`. -/
def unitCoverInstance : MaxKCoverInstance where
  n := 1
  m := 1
  sets := fun _ ↦ {0}
  k := 1

/-- `unitCoverInstance` has pairwise distinct sets and optimal coverage `1`. -/
theorem unitCoverInstance_hasDistinctSets_and_opt :
    unitCoverInstance.HasDistinctSets ∧ unitCoverInstance.opt = 1 := by
  refine ⟨by decide, le_antisymm unitCoverInstance.opt_le_n ?_⟩
  have hfeas : unitCoverInstance.IsFeasible {0} := by decide
  have hcard : unitCoverInstance.coverCard {0} = 1 := by decide
  exact hcard ▸ unitCoverInstance.coverCard_le_opt hfeas

/-- For every real ratio `c > 1` and every function `A : MaxKCoverInstance → Finset ℕ`, there exists
a distinct-set instance `I` (specifically `unitCoverInstance`) on which `A I` fails to be
`c`-approximate. -/
theorem exists_not_isApprox_of_one_lt {c : ℝ} (hc : 1 < c)
    (A : MaxKCoverInstance → Finset ℕ) :
    ∃ I : MaxKCoverInstance, I.HasDistinctSets ∧ ¬ I.IsApprox c (A I) := by
  refine ⟨unitCoverInstance, unitCoverInstance_hasDistinctSets_and_opt.1, fun h ↦ ?_⟩
  rw [MaxKCoverInstance.isApprox_iff, unitCoverInstance_hasDistinctSets_and_opt.2] at h
  have hcov : (unitCoverInstance.coverCard (A unitCoverInstance) : ℝ) ≤ 1 := by
    exact_mod_cast unitCoverInstance.coverCard_le_n (A unitCoverInstance)
  have hbound : c ≤ (unitCoverInstance.coverCard (A unitCoverInstance) : ℝ) := by simpa using h.2
  linarith

/-- Unconditional impossibility above ratio `1`: for every `c > 1`, no function achieves
`c`-approximation across all Max-$k$-Cover instances. -/
theorem not_forall_isApprox_of_one_lt {c : ℝ} (hc : 1 < c) :
    ¬ ∃ A : MaxKCoverInstance → Finset ℕ, ∀ I : MaxKCoverInstance, I.IsApprox c (A I) := by
  rintro ⟨A, hA⟩
  obtain ⟨I, _, hnot⟩ := exists_not_isApprox_of_one_lt hc A
  exact hnot (hA I)

end PaperLib.Computability.Complexity.MaxKCover
