module

public import PaperLib.Computability.Complexity.PvsNP
public import PaperLib.Computability.Complexity.MaxKCover.Defs
public import PaperLib.Meta.Megatheorem

import PaperLib.Computability.Complexity.MaxKCover.Basic
import PaperLib.Computability.Complexity.MaxKCover.Deduplication
import PaperLib.Computability.Complexity.MaxKCover.Greedy
import PaperLib.Computability.Complexity.MaxKCover.NPCompleteness
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.RazSafra
import PaperLib.Computability.Complexity.SetCover
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Feige's $(1 - e^{-1} + \varepsilon)$ Inapproximability Threshold for Maximum $k$-Coverage

Establishes the $\mathrm{P} = \mathrm{NP}$ decision-collapse equivalence for Maximum $k$-Coverage
(`PaperLib.Computability.Complexity.MaxKCover.inP_maxKCoverDecisionLanguage_iff_pEqNP`) and the
hypothesis-sharpness summary across the boundary regimes $\varepsilon = 0$, $k \le 1$, and
$e^{-1} < \varepsilon$
(`PaperLib.Computability.Complexity.MaxKCover.feige_threshold_hypothesis_sharpness`)
under standard Lean axioms, proves Feige's polynomial-time $(1 - e^{-1} + \varepsilon)$
inapproximability threshold
(`PaperLib.Computability.Complexity.MaxKCover.feige_maxKCover_inapproximability`)
as a `@[megatheorem_corollary]` of the
Dinur–Steurer sharp logarithmic Set Cover gap reduction
(`PaperLib.Computability.dinurSteurer_threeSAT_to_setCover`) via deterministic polynomial-time
iterative residual Max-$k$-Cover rounding, and derives `@[megatheorem_corollary]` specializations to
distinct-subset instances, positive universe sizes, contrapositive hardness under
$\neg\,\mathrm{PEqNP}$, and generic hardness transfer across polynomial-time
approximation-preserving reductions.

## Main declarations

- **Collapse & sharpness theorems (under standard Lean axioms)**:
  `PaperLib.Computability.Complexity.MaxKCover.inP_maxKCoverDecisionLanguage_iff_pEqNP`,
  `PaperLib.Computability.Complexity.MaxKCover.feige_threshold_hypothesis_sharpness`.
- **Feige's $(1 - e^{-1} + \varepsilon)$ threshold (`@[megatheorem_corollary]`)**:
  `PaperLib.Computability.Complexity.MaxKCover.feige_maxKCover_inapproximability`.
- **Distinct-subset, contrapositive, & reduction-transfer corollaries**
  (`@[megatheorem_corollary]`, in `PaperLib.Computability.Complexity.MaxKCover`):
  `pEqNP_of_polyTime_distinctSets_maxKCover_approx`,
  `pEqNP_of_polyTime_pos_distinctSets_maxKCover_approx`,
  `not_exists_polyTime_maxKCover_approx_of_not_pEqNP`,
  `not_exists_polyTime_distinctSets_maxKCover_approx_of_not_pEqNP`,
  `pEqNP_of_approxPreserving_polyTime_reduction`,
  `not_exists_polyTime_approx_of_approxPreserving_reduction`.

## References

* Marina Drygala, Silvio Lattanzi, Andreas Maggiori, Miltiadis Stouras, Ola Svensson, et al.,
  *Data-Driven Solution Portfolios*, arXiv:2412.00717 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability.Complexity.MaxKCover

open _root_.Computability PaperLib.Computability PaperLib.Computability.Complexity

/-! ### Section 1: Standard Lean axioms Decision Collapse and Threshold Hypothesis Sharpness -/

/-- The Max-$k$-Cover decision language belongs to `InP encodeMaxKCoverDecision` if and only if
`PEqNP` holds. -/
theorem inP_maxKCoverDecisionLanguage_iff_pEqNP :
    InP encodeMaxKCoverDecision maxKCoverDecisionLanguage ↔ PEqNP :=
  (pEqNP_iff_inP_of_inNP_of_threeSAT_reducible maxKCoverDecisionLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_maxKCoverDecision)).symm

/-- Sharpness (under standard Lean axioms) summary for Feige's $(1 - e^{-1} + \varepsilon)$
  inapproximability
threshold: (1) at $\varepsilon = 0$, a deterministic polynomial-time $(1 - e^{-1})$-approximation
algorithm exists unconditionally; (2) restricted to selection budgets $k \le 1$, a deterministic
polynomial-time exact ($1$-approximation) algorithm exists unconditionally; and (3) whenever
$e^{-1} < \varepsilon$, no function achieves $(1 - e^{-1} + \varepsilon)$-approximation across all
`MaxKCoverInstance` inputs. -/
theorem feige_threshold_hypothesis_sharpness :
    (∃ alg : MaxKCoverInstance → Finset ℕ,
      ComputableInPolyTime encodeMaxKCover encodeFinsetNat alg ∧
        ∀ I : MaxKCoverInstance, I.IsApprox (1 - Real.exp (-1)) (alg I)) ∧
    (∃ alg₁ : MaxKCoverInstance → Finset ℕ,
      ComputableInPolyTime encodeMaxKCover encodeFinsetNat alg₁ ∧
        ∀ I : MaxKCoverInstance, I.k ≤ 1 → I.IsApprox 1 (alg₁ I)) ∧
    (∀ {ε : ℝ}, Real.exp (-1) < ε →
      ¬ ∃ alg : MaxKCoverInstance → Finset ℕ,
        ∀ I : MaxKCoverInstance, I.IsApprox (1 - Real.exp (-1) + ε) (alg I)) :=
  ⟨exists_polyTime_maxKCover_one_sub_exp_neg_one_approx,
   ⟨solveMaxOneCover, computableInPolyTime_solveMaxOneCover,
    fun _ hk ↦ isApprox_one_solveMaxOneCover hk⟩,
   fun hε ↦ not_forall_isApprox_of_one_lt (by linarith)⟩

/-! ### Section 2: Feige's $(1 - e^{-1} + \varepsilon)$ Inapproximability Theorem -/

section ResidualLoopHelpers

private lemma pfst_ft {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd_ft {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst_ft {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd_ft {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul_ft {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv_ft {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma plt_ft {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pgetD_ft {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma flatMap_finRange_eq_range_ft {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range_ft {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

private def resMaxKCover (H : SetCoverInstance) (k : ℕ)
    (U : Finset (Fin H.numElems)) : MaxKCoverInstance where
  n := H.numElems
  m := H.numSets
  sets := fun j ↦ H.sets j \ U
  k := k

private def resSelectedSets (alg : MaxKCoverInstance → Finset ℕ) (H : SetCoverInstance) (k : ℕ)
    (U : Finset (Fin H.numElems)) : Finset (Fin H.numSets) :=
  Finset.univ.filter fun j : Fin H.numSets ↦ j.val ∈ alg (resMaxKCover H k U)

private def resCoverStep (alg : MaxKCoverInstance → Finset ℕ) (H : SetCoverInstance) (k : ℕ)
    (U : Finset (Fin H.numElems)) : Finset (Fin H.numElems) :=
  U ∪ (resSelectedSets alg H k U).biUnion H.sets

private def resCoverIter (alg : MaxKCoverInstance → Finset ℕ) (H : SetCoverInstance) (k : ℕ)
    (t : ℕ) : Finset (Fin H.numElems) :=
  (resCoverStep alg H k)^[t] ∅

private lemma opt_resMaxKCover_eq {H : SetCoverInstance} {k : ℕ} {C : Finset (Fin H.numSets)}
    (hC : H.IsCover C) (hcard : C.card ≤ k) (U : Finset (Fin H.numElems)) :
    (resMaxKCover H k U).opt = (Finset.univ \ U).card := by
  refine le_antisymm ?_ ?_
  · rw [(resMaxKCover H k U).opt_le_iff]
    intro J _
    rw [MaxKCoverInstance.coverCard_def]
    refine Finset.card_le_card fun v hv ↦ ?_
    rw [MaxKCoverInstance.mem_coverSet_iff] at hv
    rcases hv with ⟨j, _, hvj⟩
    change v ∈ H.sets j \ U at hvj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hvj).2⟩
  · let Jstar : Finset ℕ := C.image Fin.val
    have hfeas : (resMaxKCover H k U).IsFeasible Jstar := by
      rw [MaxKCoverInstance.isFeasible_iff]
      refine ⟨fun i hi ↦ ?_, Finset.card_image_le.trans hcard⟩
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      exact j.isLt
    have hsub : Finset.univ \ U ⊆ (resMaxKCover H k U).coverSet Jstar := by
      intro v hv
      have hvU : v ∉ U := (Finset.mem_sdiff.mp hv).2
      obtain ⟨j, hjC, hvj⟩ := hC v
      exact ((resMaxKCover H k U).mem_coverSet_iff Jstar v).mpr
        ⟨j, Finset.mem_image_of_mem Fin.val hjC, Finset.mem_sdiff.mpr ⟨hvj, hvU⟩⟩
    exact (Finset.card_le_card hsub).trans ((resMaxKCover H k U).coverCard_le_opt hfeas)

private lemma card_compl_resCoverStep_add_coverCard (alg : MaxKCoverInstance → Finset ℕ)
    (H : SetCoverInstance) (k : ℕ) (U : Finset (Fin H.numElems)) :
    (Finset.univ \ resCoverStep alg H k U).card +
      (resMaxKCover H k U).coverCard (alg (resMaxKCover H k U)) =
      (Finset.univ \ U).card := by
  let A : Finset (Fin H.numElems) := Finset.univ \ resCoverStep alg H k U
  let S : Finset (Fin H.numElems) := (resSelectedSets alg H k U).biUnion fun j ↦ H.sets j \ U
  have hS_card : S.card = (resMaxKCover H k U).coverCard (alg (resMaxKCover H k U)) := rfl
  have hdisj : Disjoint A S := by
    rw [Finset.disjoint_left]
    intro v hvA hvS
    rw [Finset.mem_sdiff] at hvA
    rw [Finset.mem_biUnion] at hvS
    rcases hvS with ⟨j, hj, hvj⟩
    apply hvA.2
    exact Finset.mem_union.mpr
      (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, (Finset.mem_sdiff.mp hvj).1⟩))
  have hunion : A ∪ S = Finset.univ \ U := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hvA | hvS
      · have hnot := (Finset.mem_sdiff.mp hvA).2
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ v, fun hvU ↦ hnot (Finset.mem_union.mpr (Or.inl hvU))⟩
      · rcases Finset.mem_biUnion.mp hvS with ⟨j, _, hvj⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hvj).2⟩
    · intro hv
      have hvU : v ∉ U := (Finset.mem_sdiff.mp hv).2
      by_cases hex : ∃ j ∈ resSelectedSets alg H k U, v ∈ H.sets j
      · rcases hex with ⟨j, hj, hvj⟩
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨j, hj, Finset.mem_sdiff.mpr ⟨hvj, hvU⟩⟩))
      · refine Finset.mem_union.mpr
          (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hor ↦ ?_⟩))
        rcases Finset.mem_union.mp hor with hvU' | hvD
        · exact hvU hvU'
        · exact hex (Finset.mem_biUnion.mp hvD)
  rw [← hS_card, ← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_compl_resCoverIter_le {alg : MaxKCoverInstance → Finset ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (happrox : ∀ I : MaxKCoverInstance, I.IsApprox (1 - ρ) (alg I))
    {H : SetCoverInstance} {k : ℕ} {C : Finset (Fin H.numSets)}
    (hC : H.IsCover C) (hcard : C.card ≤ k) (t : ℕ) :
    ((Finset.univ \ resCoverIter alg H k t).card : ℝ) ≤ ρ ^ t * (H.numElems : ℝ) := by
  induction t with
  | zero =>
    simp [resCoverIter]
  | succ t ih =>
    have hstep_eq : resCoverIter alg H k (t + 1) = resCoverStep alg H k (resCoverIter alg H k t) :=
      Function.iterate_succ_apply' _ t ∅
    rw [hstep_eq]
    let U := resCoverIter alg H k t
    have hsum := card_compl_resCoverStep_add_coverCard alg H k U
    have hsum_real : ((Finset.univ \ resCoverStep alg H k U).card : ℝ) +
        ((resMaxKCover H k U).coverCard (alg (resMaxKCover H k U)) : ℝ) =
        ((Finset.univ \ U).card : ℝ) := by
      exact_mod_cast hsum
    have hopt := opt_resMaxKCover_eq hC hcard U
    have happ := ((resMaxKCover H k U).isApprox_iff _ _).mp (happrox (resMaxKCover H k U)) |>.2
    rw [hopt] at happ
    have hone : ((Finset.univ \ resCoverStep alg H k U).card : ℝ) ≤
        ρ * ((Finset.univ \ U).card : ℝ) := by linarith
    calc ((Finset.univ \ resCoverStep alg H k U).card : ℝ)
        ≤ ρ * ((Finset.univ \ U).card : ℝ) := hone
      _ ≤ ρ * (ρ ^ t * (H.numElems : ℝ)) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (t + 1) * (H.numElems : ℝ) := by rw [pow_succ']; ring

private lemma exists_cover_of_resCoverIter {alg : MaxKCoverInstance → Finset ℕ}
    (hfeas : ∀ I : MaxKCoverInstance, I.IsFeasible (alg I))
    (H : SetCoverInstance) (k t : ℕ) :
    ∃ C : Finset (Fin H.numSets),
      C.card ≤ t * k ∧ resCoverIter alg H k t ⊆ C.biUnion H.sets := by
  induction t with
  | zero =>
    exact ⟨∅, by simp, by simp [resCoverIter]⟩
  | succ t ih =>
    rcases ih with ⟨C, hC_card, hC_sub⟩
    let U := resCoverIter alg H k t
    let D := resSelectedSets alg H k U
    have hD_card : D.card ≤ k := by
      have hkJ : (alg (resMaxKCover H k U)).card ≤ k :=
        ((resMaxKCover H k U).isFeasible_iff _).mp (hfeas (resMaxKCover H k U)) |>.2
      have hinj : Function.Injective (Fin.val : Fin H.numSets → ℕ) := Fin.val_injective
      rw [← Finset.card_image_of_injective D hinj]
      refine (Finset.card_le_card fun x hx ↦ ?_).trans hkJ
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    refine ⟨C ∪ D, ?_, ?_⟩
    · calc (C ∪ D).card ≤ C.card + D.card := Finset.card_union_le C D
        _ ≤ t * k + k := Nat.add_le_add hC_card hD_card
        _ = (t + 1) * k := by rw [Nat.add_one_mul]
    · have hstep_eq : resCoverIter alg H k (t + 1) = resCoverStep alg H k U :=
        Function.iterate_succ_apply' _ t ∅
      rw [hstep_eq]
      intro v hv
      rcases Finset.mem_union.mp hv with hvU | hvD
      · rcases Finset.mem_biUnion.mp (hC_sub hvU) with ⟨j, hjC, hvj⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_left D hjC, hvj⟩
      · rcases Finset.mem_biUnion.mp hvD with ⟨j, hjD, hvj⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_right C hjD, hvj⟩

private lemma minCoverSize_le_of_resCoverIter_eq_univ {alg : MaxKCoverInstance → Finset ℕ}
    (hfeas : ∀ I : MaxKCoverInstance, I.IsFeasible (alg I))
    {H : SetCoverInstance} {k T : ℕ} (huniv : resCoverIter alg H k T = Finset.univ) :
    H.minCoverSize ≤ T * k := by
  obtain ⟨C, hC_card, hC_sub⟩ := exists_cover_of_resCoverIter hfeas H k T
  have hcov : H.IsCover C := fun v ↦ by
    have hv : v ∈ C.biUnion H.sets := hC_sub (huniv ▸ Finset.mem_univ v)
    simpa only [Finset.mem_biUnion] using hv
  exact (H.minCoverSize_le_card hcov).trans hC_card

private def boolToCovered (n : ℕ) (state : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ state.getD v.val false = true

private def resBitStep (alg : MaxKCoverInstance → Finset ℕ) (H : SetCoverInstance) (k : ℕ)
    (state : List Bool) : List Bool :=
  let J := encodeFinsetNat (alg (resMaxKCover H k (boolToCovered H.numElems state)))
  (List.range H.numElems).map fun v ↦
    state.getD v false ||
      (List.range H.numSets).any fun j ↦
        J.getD j false && (setCoverBits H).getD (j * H.numElems + v) false

private lemma resBitStep_spec (alg : MaxKCoverInstance → Finset ℕ) (H : SetCoverInstance) (k : ℕ)
    (state : List Bool) (U : Finset (Fin H.numElems))
    (hU : ∀ v : Fin H.numElems, state.getD v.val false = decide (v ∈ U)) :
    (resBitStep alg H k state).length = H.numElems ∧
      ∀ v : Fin H.numElems,
        (resBitStep alg H k state).getD v.val false = decide (v ∈ resCoverStep alg H k U) := by
  have hcov_eq : boolToCovered H.numElems state = U := by
    ext v
    simp only [boolToCovered, Finset.mem_filter, Finset.mem_univ, true_and, hU v,
      decide_eq_true_eq]
  refine ⟨by simp [resBitStep], fun v ↦ ?_⟩
  rw [resBitStep, hcov_eq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact v.isLt)]
  simp only [List.getElem_map, List.getElem_range, Option.getD_some, hU v]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, resCoverStep, resSelectedSets, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine or_congr_right ?_
  constructor
  · rintro ⟨j, hj, hJget, hbit⟩
    rw [getD_encodeFinsetNat, decide_eq_true_eq] at hJget
    rw [setCoverBits_getD_entry H ⟨j, hj⟩ v, decide_eq_true_eq] at hbit
    exact ⟨⟨j, hj⟩, hJget, hbit⟩
  · rintro ⟨j, hjJ, hvj⟩
    refine ⟨j.val, j.isLt, ?_, ?_⟩
    · rw [getD_encodeFinsetNat, decide_eq_true_eq]
      exact hjJ
    · rw [setCoverBits_getD_entry H j v, decide_eq_true_eq]
      exact hvj

private def resLoopDecide (alg : MaxKCoverInstance → Finset ℕ)
    (x : SetCoverDecisionInstance × ℕ) : Bool :=
  let step : ((SetCoverDecisionInstance × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ resBitStep alg q.1.1.1.1 q.1.1.1.2 q.2
  let init : SetCoverDecisionInstance × ℕ → List Bool :=
    fun y ↦ List.replicate y.1.1.numElems false
  let finalState := iterUnary step init x x.2
  (List.range x.1.1.numElems).all fun v ↦ finalState.getD v false

private lemma iterUnary_resBitStep_spec (alg : MaxKCoverInstance → Finset ℕ)
    (x : SetCoverDecisionInstance × ℕ) (t : ℕ) :
    let step : ((SetCoverDecisionInstance × ℕ) × ℕ) × List Bool → List Bool :=
      fun q ↦ resBitStep alg q.1.1.1.1 q.1.1.1.2 q.2
    let init : SetCoverDecisionInstance × ℕ → List Bool :=
      fun y ↦ List.replicate y.1.1.numElems false
    (iterUnary step init x t).length = x.1.1.numElems ∧
      ∀ v : Fin x.1.1.numElems,
        (iterUnary step init x t).getD v.val false =
          decide (v ∈ resCoverIter alg x.1.1 x.1.2 t) := by
  dsimp only
  induction t with
  | zero =>
    rw [iterUnary_zero]
    refine ⟨List.length_replicate, fun v ↦ ?_⟩
    have hv0 : v ∉ resCoverIter alg x.1.1 x.1.2 0 := Finset.notMem_empty v
    simp [hv0, List.getD_eq_getElem?_getD, v.isLt]
  | succ t ih =>
    rw [iterUnary_succ]
    have hstep_eq : resCoverIter alg x.1.1 x.1.2 (t + 1) =
        resCoverStep alg x.1.1 x.1.2 (resCoverIter alg x.1.1 x.1.2 t) :=
      Function.iterate_succ_apply' _ t ∅
    rw [hstep_eq]
    exact resBitStep_spec alg x.1.1 x.1.2 _ _ ih.2

private lemma resLoopDecide_eq_true_iff (alg : MaxKCoverInstance → Finset ℕ)
    (H : SetCoverInstance) (k T : ℕ) :
    resLoopDecide alg ((H, k), T) = true ↔ resCoverIter alg H k T = Finset.univ := by
  have hspec := (iterUnary_resBitStep_spec alg ((H, k), T) T).2
  dsimp only [resLoopDecide] at hspec ⊢
  rw [List.all_eq_true, Finset.eq_univ_iff_forall]
  constructor
  · intro hall v
    have hv := hall v.val (List.mem_range.mpr v.isLt)
    rwa [hspec v, decide_eq_true_eq] at hv
  · intro hall v hv
    have hv' : v < H.numElems := List.mem_range.mp hv
    rw [hspec ⟨v, hv'⟩, decide_eq_true_eq]
    exact hall ⟨v, hv'⟩

private lemma computableInPolyTime_resMaxKCover :
    ComputableInPolyTime (encodeProdList encodeSetCoverDecision (id : List Bool → List Bool))
      encodeMaxKCover
      (fun p ↦ resMaxKCover p.1.1 p.1.2 (boolToCovered p.1.1.numElems p.2)) := by
  let idB := (id : List Bool → List Bool)
  let eX := encodeProdList encodeSetCoverDecision idB
  let encJ := encodeProdList eX unaryUnit
  let encJV := encodeProdList encJ unaryUnit
  have hH0 : ComputableInPolyTime eX encodeSetCover (fun p ↦ p.1.1) :=
    pfst_ft.comp (computableInPolyTime_fst encodeSetCover unaryUnit)
  have hn : ComputableInPolyTime eX unaryUnit (fun p ↦ p.1.1.numElems) :=
    hH0.comp computableInPolyTime_numElems_setCover
  have hm : ComputableInPolyTime eX unaryUnit (fun p ↦ p.1.1.numSets) :=
    hH0.comp computableInPolyTime_numSets_setCover
  have hk : ComputableInPolyTime eX unaryUnit (fun p ↦ p.1.2) :=
    pfst_ft.comp (computableInPolyTime_snd encodeSetCover unaryUnit)
  have hbits0 : ComputableInPolyTime eX idB (fun p ↦ setCoverBits p.1.1) :=
    hH0.comp computableInPolyTime_bits_setCover
  have hbitsJV : ComputableInPolyTime encJV idB
      (fun r : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ setCoverBits r.1.1.1.1) :=
    (pfst_ft.comp pfst_ft).comp hbits0
  have hnJV : ComputableInPolyTime encJV unaryUnit
      (fun r : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.1.1.numElems) :=
    (pfst_ft.comp pfst_ft).comp hn
  have hstJV : ComputableInPolyTime encJV idB
      (fun r : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.2) :=
    (pfst_ft.comp pfst_ft).comp psnd_ft
  have hjJV : ComputableInPolyTime encJV unaryUnit
      (fun r : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ r.1.2) :=
    pfst_ft.comp psnd_ft
  have hvJV : ComputableInPolyTime encJV unaryUnit
      (fun r : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ r.2) :=
    psnd_ft
  have hcell : ComputableInPolyTime encJV encodeBool
      (fun r : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦
        (setCoverBits r.1.1.1.1).getD (r.1.2 * r.1.1.1.1.numElems + r.2) false &&
          !(r.1.1.2.getD r.2 false)) :=
    (pgetD_ft hbitsJV (padd_ft (pmul_ft hjJV hnJV) hvJV)).and (pgetD_ft hstJV hvJV).not
  have hrow := (pfst_ft.comp hn).build_bool_list hcell
  have hfb := hm.build_flatMap_bool hrow
  refine PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.mkMaxKCover hn hm hfb hk
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun ⟨⟨H, k⟩, st⟩ ↦ ?_) (fun _ ↦ rfl)
  dsimp only
  rw [MaxKCoverInstance.incidenceBits_def]
  refine flatMap_finRange_eq_range_ft H.numSets _ _ fun j ↦ ?_
  refine map_finRange_eq_range_ft H.numElems _ _ fun v ↦ ?_
  change decide (v ∈ H.sets j \ boolToCovered H.numElems st) =
    ((setCoverBits H).getD (j.val * H.numElems + v.val) false && !(st.getD v.val false))
  rw [setCoverBits_getD_entry H j v]
  simp only [boolToCovered, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h1 : decide (v ∈ H.sets j) <;> cases h2 : st.getD v.val false <;> simp_all

private lemma computableInPolyTime_resLoopDecide {alg : MaxKCoverInstance → Finset ℕ}
    (hpoly : ComputableInPolyTime encodeMaxKCover encodeFinsetNat alg) :
    ComputableInPolyTime (encodeProdList encodeSetCoverDecision unaryUnit) encodeBool
      (resLoopDecide alg) := by
  let idB := (id : List Bool → List Bool)
  let encX := encodeProdList encodeSetCoverDecision unaryUnit
  let encS := encodeProdList encodeSetCoverDecision idB
  let encSV := encodeProdList encS unaryUnit
  let encSVJ := encodeProdList encSV unaryUnit
  have hJ_bits : ComputableInPolyTime encS idB
      (fun p ↦ encodeFinsetNat
        (alg (resMaxKCover p.1.1 p.1.2 (boolToCovered p.1.1.numElems p.2)))) :=
    (computableInPolyTime_resMaxKCover.comp hpoly).comp
      ((computableInPolyTime_id idB).reencode fun _ ↦ rfl)
  have hH_S : ComputableInPolyTime encS encodeSetCover (fun p ↦ p.1.1) :=
    pfst_ft.comp (computableInPolyTime_fst encodeSetCover unaryUnit)
  have hn_S : ComputableInPolyTime encS unaryUnit (fun p ↦ p.1.1.numElems) :=
    hH_S.comp computableInPolyTime_numElems_setCover
  have hm_SV : ComputableInPolyTime encSV unaryUnit
      (fun q : (SetCoverDecisionInstance × List Bool) × ℕ ↦ q.1.1.1.numSets) :=
    (pfst_ft.comp hH_S).comp computableInPolyTime_numSets_setCover
  have hst_SV : ComputableInPolyTime encSV idB
      (fun q : (SetCoverDecisionInstance × List Bool) × ℕ ↦ q.1.2) :=
    pfst_ft.comp psnd_ft
  have hv_SV : ComputableInPolyTime encSV unaryUnit
      (fun q : (SetCoverDecisionInstance × List Bool) × ℕ ↦ q.2) :=
    psnd_ft
  have hJ_SVJ : ComputableInPolyTime encSVJ idB
      (fun r : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦
        encodeFinsetNat
          (alg (resMaxKCover r.1.1.1.1 r.1.1.1.2 (boolToCovered r.1.1.1.1.numElems r.1.1.2)))) :=
    (pfst_ft.comp pfst_ft).comp hJ_bits
  have hbits_SVJ : ComputableInPolyTime encSVJ idB
      (fun r : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ setCoverBits r.1.1.1.1) :=
    ((pfst_ft.comp pfst_ft).comp hH_S).comp computableInPolyTime_bits_setCover
  have hn_SVJ : ComputableInPolyTime encSVJ unaryUnit
      (fun r : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.1.1.numElems) :=
    (pfst_ft.comp pfst_ft).comp hn_S
  have hv_SVJ : ComputableInPolyTime encSVJ unaryUnit
      (fun r : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ r.1.2) :=
    pfst_ft.comp psnd_ft
  have hj_SVJ : ComputableInPolyTime encSVJ unaryUnit
      (fun r : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ r.2) :=
    psnd_ft
  have hanyPred := (pgetD_ft hJ_SVJ hj_SVJ).and
    (pgetD_ft hbits_SVJ (padd_ft (pmul_ft hj_SVJ hn_SVJ) hv_SVJ))
  have hstep_S : ComputableInPolyTime encS idB (fun p ↦ resBitStep alg p.1.1 p.1.2 p.2) :=
    hn_S.build_bool_list ((pgetD_ft hst_SV hv_SV).or (hm_SV.exists_lt hanyPred))
  let step : ((SetCoverDecisionInstance × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ resBitStep alg q.1.1.1.1 q.1.1.1.2 q.2
  let init : SetCoverDecisionInstance × ℕ → List Bool :=
    fun y ↦ List.replicate y.1.1.numElems false
  have hn_X : ComputableInPolyTime encX unaryUnit (fun x ↦ x.1.1.numElems) :=
    (pfst_ft.comp (computableInPolyTime_fst encodeSetCover unaryUnit)).comp
      computableInPolyTime_numElems_setCover
  have hinit : ComputableInPolyTime encX idB init :=
    (hn_X.prodMk (pconst_ft false)).comp computableInPolyTime_list_replicate
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList encX unaryUnit) idB) idB step :=
    (((pfst_ft.comp pfst_ft).comp pfst_ft).prodMk psnd_ft).comp hstep_S
  have hS : ∀ x j, j ≤ x.2 →
      (iterUnary step init x j).length ≤ Polynomial.X.eval (encX x).length := by
    intro x j _
    rw [Polynomial.eval_X, (iterUnary_resBitStep_spec alg x j).1]
    simp only [encX, length_encodeProdList, length_encodeSetCoverDecision, length_unaryUnit]
    omega
  have hIter := (psnd_ft (ea := encodeSetCoverDecision) (eb := unaryUnit)).iterate_unary
    hinit hstep Polynomial.X hS
  exact hn_X.forall_lt (pgetD_ft (pfst_ft.comp hIter) psnd_ft)

end ResidualLoopHelpers

/-- Feige's polynomial-time inapproximability threshold for maximum `k`-coverage: if a
deterministic polynomial-time algorithm achieves approximation ratio `1 - exp (-1) + ε` for some
`0 < ε` across all `MaxKCoverInstance` inputs, then `PEqNP` holds. -/
@[megatheorem_corollary]
theorem feige_maxKCover_inapproximability :
  ∀ {ε : ℝ}, 0 < ε →
    ∀ {alg : MaxKCoverInstance → Finset ℕ},
      ComputableInPolyTime encodeMaxKCover encodeFinsetNat alg →
        (∀ I : MaxKCoverInstance, I.IsApprox (1 - Real.exp (-1) + ε) (alg I)) →
          PEqNP := by
  intro ε hε alg hpoly happrox
  let ε' : ℝ := min ε (Real.exp (-1) / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by positivity)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ Real.exp (-1) / 2 := min_le_right _ _
  let ρ : ℝ := Real.exp (-1) - ε'
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < Real.exp (-1) := by dsimp only [ρ]; linarith
  have happrox' : ∀ I : MaxKCoverInstance, I.IsApprox (1 - ρ) (alg I) := fun I ↦
    I.isApprox_of_le (happrox I) (by dsimp only [ρ]; linarith)
  have hfeas : ∀ I : MaxKCoverInstance, I.IsFeasible (alg I) := fun I ↦
    ((I.isApprox_iff _ _).mp (happrox' I)).1
  have hlog_ρ : Real.log ρ < -1 := by
    have hlt := Real.log_lt_log hρ_pos hρ_lt
    rwa [Real.log_exp] at hlt
  let μ : ℝ := -Real.log ρ
  have hμ_gt_one : 1 < μ := by dsimp only [μ]; linarith
  have hμ_pos : 0 < μ := by linarith
  have hinv_μ_pos : 0 < 1 / μ := by positivity
  have hinv_μ_lt_one : 1 / μ < 1 := (div_lt_one hμ_pos).mpr hμ_gt_one
  let δ : ℝ := (1 - 1 / μ) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt_one : δ < 1 := by dsimp only [δ]; linarith
  obtain ⟨R, hRc⟩ := dinurSteurer_threeSAT_to_setCover hδ_pos hδ_lt_one
  obtain ⟨q, hq_low, hq_high⟩ := exists_rat_btwn (show 1 / μ < 1 - δ by dsimp only [δ]; linarith)
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := lt_trans hinv_μ_pos hq_low
  have hq_pos : 0 < q := by exact_mod_cast hq_real_pos
  let num : ℕ := q.num.natAbs
  let den : ℕ := q.den
  have hden_pos : 0 < den := q.pos
  have hq_eq : (q : ℝ) = (num : ℝ) / (den : ℝ) := by
    rw [Rat.cast_def]
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_pos.le
    have hnum_eq : q.num = (num : ℤ) := (Int.natAbs_of_nonneg hnum_nonneg).symm
    rw [hnum_eq, Int.cast_natCast]
  let stepBound : ℕ → ℕ := fun s ↦ (num * approxLogScaled s) / (10000 * den * s) + 1
  have hStepBound_P : ComputableInPolyTime unaryUnit unaryUnit stepBound := by
    have hs : ComputableInPolyTime unaryUnit unaryUnit id := computableInPolyTime_id unaryUnit
    have hnumL := pmul_ft (pconst_ft num) computableInPolyTime_approxLogScaled
    have hdenS := pmul_ft (pconst_ft (10000 * den)) hs
    exact (pdiv_ft hnumL hdenS).comp computableInPolyTime_succ_unary
  let M_log : ℝ := max (((q : ℝ) / 50 + 1) / ((q : ℝ) - 1 / μ))
    (((q : ℝ) / 50 + 2) / (1 - δ - (q : ℝ)))
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (max 2 (Real.exp M_log))
  obtain ⟨L_small, hL_sat, hL_complete⟩ := exists_small_3sat_list N₀
  have hN_P : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun ψ : ThreeSATInstance ↦ (R.red ψ).numElems) :=
    R.poly_red.comp computableInPolyTime_numElems_setCover
  have hK_P : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun ψ : ThreeSATInstance ↦ R.K (R.red ψ).numElems) :=
    hN_P.comp R.poly_K
  have hT_P : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun ψ : ThreeSATInstance ↦ stepBound (R.red ψ).numElems) :=
    hN_P.comp hStepBound_P
  have hSCD_P : ComputableInPolyTime encodeThreeSAT encodeSetCoverDecision
      (fun ψ : ThreeSATInstance ↦ (R.red ψ, R.K (R.red ψ).numElems)) :=
    R.poly_red.prodMk hK_P
  have hLoop_P : ComputableInPolyTime encodeThreeSAT encodeBool
      (fun ψ : ThreeSATInstance ↦
        resLoopDecide alg ((R.red ψ, R.K (R.red ψ).numElems), stepBound (R.red ψ).numElems)) :=
    (hSCD_P.prodMk hT_P).comp (computableInPolyTime_resLoopDecide hpoly)
  have hSmall_P := plt_ft hN_P (pconst_ft (ea := encodeThreeSAT) (eb := unaryUnit) N₀)
  have hDec_P := ComputableInPolyTime.ite hSmall_P
    (computableInPolyTime_mem_finite_3sat L_small) hLoop_P
  rw [pEqNP_iff_inP_threeSATLanguage]
  refine inP_iff.mpr ⟨_, fun ψ ↦ ?_, hDec_P⟩
  by_cases hlt : (R.red ψ).numElems < N₀
  · simp only [hlt, decide_true, ↓reduceIte, decide_eq_true_iff]
    exact ⟨fun hsat ↦ hL_complete ψ hsat (lt_of_le_of_lt (R.length_le_numElems ψ) hlt),
      fun hmem ↦ hL_sat ψ hmem⟩
  · have hge_N₀ : N₀ ≤ (R.red ψ).numElems := Nat.le_of_not_lt hlt
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [resLoopDecide_eq_true_iff]
    set s := (R.red ψ).numElems
    have hs2 : 2 ≤ s := R.two_le_numElems ψ
    have hs1 : 1 ≤ s := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hexp_lt_s : Real.exp M_log < (s : ℝ) :=
      lt_of_le_of_lt (le_max_right 2 (Real.exp M_log))
        (lt_of_lt_of_le hN₀_gt (by exact_mod_cast hge_N₀))
    have hM_lt_log : M_log < Real.log (s : ℝ) := by
      have h1 := Real.log_lt_log (Real.exp_pos M_log) hexp_lt_s
      rwa [Real.log_exp] at h1
    set T := stepBound s
    let D : ℕ := 10000 * den * s
    have hD_pos_nat : 0 < D := by dsimp only [D]; positivity
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos_nat
    have hqL_eq : ((num * approxLogScaled s : ℕ) : ℝ) / (D : ℝ) =
        (q : ℝ) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) := by
      rw [hq_eq]
      dsimp only [D]
      push_cast
      have hden_ne : (den : ℝ) ≠ 0 := by positivity
      field_simp [hden_ne, ne_of_gt hs_pos]
    have hT_le : (T : ℝ) ≤ (q : ℝ) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) + 1 := by
      have hdiv_le : ((num * approxLogScaled s) / D) * D ≤ num * approxLogScaled s :=
        Nat.div_mul_le_self _ _
      have hdiv_real : (((num * approxLogScaled s) / D : ℕ) : ℝ) ≤
          ((num * approxLogScaled s : ℕ) : ℝ) / (D : ℝ) := by
        rw [le_div_iff₀ hD_pos]
        exact_mod_cast hdiv_le
      have hT_cast : (T : ℝ) = (((num * approxLogScaled s) / D : ℕ) : ℝ) + 1 := by
        dsimp only [T, stepBound, D]; push_cast; rfl
      linarith
    have hT_gt : (q : ℝ) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) < (T : ℝ) := by
      have hgt_nat : num * approxLogScaled s < T * D := by
        change num * approxLogScaled s < ((num * approxLogScaled s) / D + 1) * D
        have h1 := Nat.div_add_mod (num * approxLogScaled s) D
        have h2 := Nat.mod_lt (num * approxLogScaled s) hD_pos_nat
        nlinarith
      rw [← hqL_eq, div_lt_iff₀ hD_pos]
      exact_mod_cast hgt_nat
    have habs := abs_approxLogScaled_div_sub_log_le hs1
    rw [abs_le] at habs
    have hT_lower : (1 / μ) * Real.log (s : ℝ) < (T : ℝ) := by
      have hgap_pos : 0 < (q : ℝ) - 1 / μ := by linarith
      have hlog_ge : ((q : ℝ) / 50 + 1) / ((q : ℝ) - 1 / μ) < Real.log (s : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) hM_lt_log
      have hmul_gt : (q : ℝ) / 50 + 1 < Real.log (s : ℝ) * ((q : ℝ) - 1 / μ) :=
        (div_lt_iff₀ hgap_pos).mp hlog_ge
      have hq_approx : (q : ℝ) * (Real.log (s : ℝ) - 1 / 50) ≤
          (q : ℝ) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith [habs.1]) hq_real_pos.le
      nlinarith
    have hT_upper : (T : ℝ) < (1 - δ) * Real.log (s : ℝ) := by
      have hgap_pos : 0 < 1 - δ - (q : ℝ) := by linarith
      have hlog_ge : ((q : ℝ) / 50 + 2) / (1 - δ - (q : ℝ)) < Real.log (s : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hM_lt_log
      have hmul_gt : (q : ℝ) / 50 + 2 < Real.log (s : ℝ) * (1 - δ - (q : ℝ)) :=
        (div_lt_iff₀ hgap_pos).mp hlog_ge
      have hq_approx : (q : ℝ) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) ≤
          (q : ℝ) * (Real.log (s : ℝ) + 1 / 50) :=
        mul_le_mul_of_nonneg_left (by linarith [habs.2]) hq_real_pos.le
      nlinarith
    constructor
    · intro hsat
      obtain ⟨Cstar, hCstar, hCstar_card⟩ :=
        (R.red ψ).exists_isCover_card_eq_minCoverSize (R.isCoverable ψ)
      rw [R.sat_minCoverSize ψ hsat] at hCstar_card
      have hrem := card_compl_resCoverIter_le hρ_pos.le happrox' hCstar hCstar_card.le T
      have hpow_lt_one : ρ ^ T * (s : ℝ) < 1 := by
        have hmul_μ : Real.log (s : ℝ) < (T : ℝ) * μ := by
          have h1 := mul_lt_mul_of_pos_right hT_lower hμ_pos
          have h2 : (1 / μ) * Real.log (s : ℝ) * μ = Real.log (s : ℝ) := by
            field_simp [ne_of_gt hμ_pos]
          linarith
        have hlog_neg : Real.log (ρ ^ T * (s : ℝ)) < 0 := by
          rw [Real.log_mul (pow_pos hρ_pos T).ne' hs_pos.ne', Real.log_pow]
          dsimp only [μ] at hmul_μ
          linarith
        have hpos_prod : 0 < ρ ^ T * (s : ℝ) := mul_pos (pow_pos hρ_pos T) hs_pos
        rw [← Real.exp_log hpos_prod, Real.exp_lt_one_iff]
        exact hlog_neg
      have hlt_one_real : ((Finset.univ \ resCoverIter alg (R.red ψ) (R.K s) T).card : ℝ) < 1 :=
        lt_of_le_of_lt hrem hpow_lt_one
      have hlt_one_nat : (Finset.univ \ resCoverIter alg (R.red ψ) (R.K s) T).card < 1 := by
        exact_mod_cast hlt_one_real
      have hemp : Finset.univ \ resCoverIter alg (R.red ψ) (R.K s) T = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      refine Finset.eq_univ_iff_forall.mpr fun v ↦ ?_
      by_contra hv
      have hmem : v ∈ Finset.univ \ resCoverIter alg (R.red ψ) (R.K s) T :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty v hmem
    · intro huniv
      by_contra hunsat
      have hmin_le : (R.red ψ).minCoverSize ≤ T * R.K s :=
        minCoverSize_le_of_resCoverIter_eq_univ hfeas huniv
      have hmin_real : ((R.red ψ).minCoverSize : ℝ) ≤ (T : ℝ) * (R.K s : ℝ) := by
        exact_mod_cast hmin_le
      have hunsat_ge := R.unsat_minCoverSize ψ hunsat
      rw [hRc] at hunsat_ge
      have hK_pos : (0 : ℝ) < (R.K s : ℝ) := by exact_mod_cast (R.one_le_K s)
      have hstrict : (T : ℝ) * (R.K s : ℝ) < (1 - δ) * Real.log (s : ℝ) * (R.K s : ℝ) :=
        mul_lt_mul_of_pos_right hT_upper hK_pos
      linarith

/-! ### Section 3: Distinct-Subset, Contrapositive, and Reduction-Transfer Corollaries -/

/-- Distinct-subset specialization of Feige's threshold: if `0 < ε` and a deterministic
polynomial-time algorithm achieves approximation ratio `1 - Real.exp (-1) + ε` on every
`MaxKCoverInstance` with pairwise distinct sets, then `PEqNP` holds. -/
@[megatheorem_corollary]
theorem pEqNP_of_polyTime_distinctSets_maxKCover_approx {ε : ℝ} (hε : 0 < ε)
    {alg : MaxKCoverInstance → Finset ℕ}
    (hpoly : ComputableInPolyTime encodeMaxKCover encodeFinsetNat alg)
    (happrox : ∀ I : MaxKCoverInstance,
      I.HasDistinctSets → I.IsApprox (1 - Real.exp (-1) + ε) (alg I)) :
    PEqNP := by
  have halg_poly :
      ComputableInPolyTime encodeMaxKCover encodeFinsetNat
        (fun I ↦ liftMaxKCover (I, alg (dedupMaxKCover I))) :=
    (((computableInPolyTime_id encodeMaxKCover).prodMk
      (computableInPolyTime_dedupMaxKCover.comp hpoly)).comp
      computableInPolyTime_liftMaxKCover).of_eq fun _ ↦ rfl
  exact @feige_maxKCover_inapproximability _ hε _ halg_poly fun I ↦
    isApprox_liftMaxKCover (happrox (dedupMaxKCover I) (hasDistinctSets_dedupMaxKCover I))

/-- Positive-universe distinct-subset specialization of Feige's threshold: if `0 < ε` and a
deterministic polynomial-time algorithm achieves approximation ratio `1 - Real.exp (-1) + ε` on
every `MaxKCoverInstance` with `0 < I.n` and `I.HasDistinctSets`, then `PEqNP` holds. -/
@[megatheorem_corollary]
theorem pEqNP_of_polyTime_pos_distinctSets_maxKCover_approx {ε : ℝ} (hε : 0 < ε)
    {alg : MaxKCoverInstance → Finset ℕ}
    (hpoly : ComputableInPolyTime encodeMaxKCover encodeFinsetNat alg)
    (happrox : ∀ I : MaxKCoverInstance,
      0 < I.n → I.HasDistinctSets → I.IsApprox (1 - Real.exp (-1) + ε) (alg I)) :
    PEqNP := by
  have hn0 : ComputableInPolyTime encodeMaxKCover encodeBool
      (fun I : MaxKCoverInstance ↦ decide (I.n = 0)) :=
    (computableInPolyTime_maxKCover_n.prodMk
      (computableInPolyTime_const encodeMaxKCover unaryUnit 0)).comp computableInPolyTime_eq_unary
  have halg_poly :
      ComputableInPolyTime encodeMaxKCover encodeFinsetNat
        (fun I : MaxKCoverInstance ↦ if decide (I.n = 0) then ∅ else alg I) :=
    hn0.ite (computableInPolyTime_empty_finsetNat encodeMaxKCover) hpoly
  refine @pEqNP_of_polyTime_distinctSets_maxKCover_approx _ hε _ halg_poly fun I hd ↦ ?_
  by_cases hn : I.n = 0
  · simp only [hn, decide_true]
    exact isApprox_empty_of_k_eq_zero_or_n_eq_zero (Or.inr hn) (1 - Real.exp (-1) + ε)
  · simp only [hn, decide_false]
    exact happrox I (Nat.pos_of_ne_zero hn) hd

/-- Contrapositive of Feige's threshold: under `¬ PEqNP`, for every `0 < ε`, no deterministic
polynomial-time algorithm achieves approximation ratio `1 - Real.exp (-1) + ε` across all
`MaxKCoverInstance` inputs. -/
@[megatheorem_corollary]
theorem not_exists_polyTime_maxKCover_approx_of_not_pEqNP (hPNeNP : ¬ PEqNP) {ε : ℝ}
    (hε : 0 < ε) :
    ¬ ∃ alg : MaxKCoverInstance → Finset ℕ,
      ComputableInPolyTime encodeMaxKCover encodeFinsetNat alg ∧
        ∀ I : MaxKCoverInstance, I.IsApprox (1 - Real.exp (-1) + ε) (alg I) :=
  fun ⟨_, hpoly, happrox⟩ ↦ hPNeNP (@feige_maxKCover_inapproximability _ hε _ hpoly happrox)

/-- Contrapositive distinct-subset hardness: under `¬ PEqNP`, for every `0 < ε`, no deterministic
polynomial-time algorithm achieves approximation ratio `1 - Real.exp (-1) + ε` across all
distinct-subset `MaxKCoverInstance` inputs. -/
@[megatheorem_corollary]
theorem not_exists_polyTime_distinctSets_maxKCover_approx_of_not_pEqNP (hPNeNP : ¬ PEqNP)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ alg : MaxKCoverInstance → Finset ℕ,
      ComputableInPolyTime encodeMaxKCover encodeFinsetNat alg ∧
        ∀ I : MaxKCoverInstance,
          I.HasDistinctSets → I.IsApprox (1 - Real.exp (-1) + ε) (alg I) :=
  fun ⟨_, hpoly, happrox⟩ ↦
    hPNeNP (@pEqNP_of_polyTime_distinctSets_maxKCover_approx _ hε _ hpoly happrox)

/-- Approximation-preserving polynomial-time reduction transfer from Max-$k$-Cover: if `(R, E)`
reduces positive-universe distinct-subset `MaxKCoverInstance` inputs to `(Y, Z, Approx)` at ratio
`1 - Real.exp (-1) + ε` (`0 < ε`) in deterministic polynomial time, then any deterministic
polynomial-time solver `B : Y → Z` achieving `Approx y (1 - Real.exp (-1) + ε) (B y)` for all
`y : Y` implies `PEqNP`. -/
@[megatheorem_corollary]
theorem pEqNP_of_approxPreserving_polyTime_reduction {Y Z ΓY ΓZ : Type} {eY : Y → List ΓY}
    {eZ : Z → List ΓZ} {Approx : Y → ℝ → Z → Prop} {R : MaxKCoverInstance → Y}
    {E : MaxKCoverInstance × Z → Finset ℕ} {ε : ℝ} (hε : 0 < ε)
    (hR : ComputableInPolyTime encodeMaxKCover eY R)
    (hE : ComputableInPolyTime (encodeProdList encodeMaxKCover eZ) encodeFinsetNat E)
    (hpres : ∀ (I : MaxKCoverInstance) (z : Z), 0 < I.n → I.HasDistinctSets →
      Approx (R I) (1 - Real.exp (-1) + ε) z →
        I.IsApprox (1 - Real.exp (-1) + ε) (E (I, z)))
    {B : Y → Z} (hB : ComputableInPolyTime eY eZ B)
    (hB_approx : ∀ y : Y, Approx y (1 - Real.exp (-1) + ε) (B y)) :
    PEqNP := by
  have : Finite ΓZ := by
    rcases computableInPolyTime_iff.mp hE with ⟨ME⟩
    let _ := ME.tm.Γk₀Fin
    let _ : Fintype (MaxKCoverAlphabet ⊕ ΓZ) := Fintype.ofEquiv _ ME.inputAlphabet
    exact Finite.of_injective (Sum.inr : ΓZ → MaxKCoverAlphabet ⊕ ΓZ) Sum.inr_injective
  have halg_poly :
      ComputableInPolyTime encodeMaxKCover encodeFinsetNat (fun I ↦ E (I, B (R I))) :=
    (((computableInPolyTime_id encodeMaxKCover).prodMk (hR.comp hB)).comp hE).of_eq fun _ ↦ rfl
  exact @pEqNP_of_polyTime_pos_distinctSets_maxKCover_approx _ hε _ halg_poly
    fun I hn hd ↦ hpres I (B (R I)) hn hd (hB_approx (R I))

/-- Contrapositive hardness transfer along an approximation-preserving polynomial-time reduction
from Max-$k$-Cover: under `¬ PEqNP`, for `0 < ε`, no deterministic polynomial-time map `B : Y → Z`
achieves `Approx y (1 - Real.exp (-1) + ε) (B y)` for all `y : Y`. -/
@[megatheorem_corollary]
theorem not_exists_polyTime_approx_of_approxPreserving_reduction (hPNeNP : ¬ PEqNP)
    {Y Z ΓY ΓZ : Type} {eY : Y → List ΓY} {eZ : Z → List ΓZ} {Approx : Y → ℝ → Z → Prop}
    {R : MaxKCoverInstance → Y} {E : MaxKCoverInstance × Z → Finset ℕ} {ε : ℝ} (hε : 0 < ε)
    (hR : ComputableInPolyTime encodeMaxKCover eY R)
    (hE : ComputableInPolyTime (encodeProdList encodeMaxKCover eZ) encodeFinsetNat E)
    (hpres : ∀ (I : MaxKCoverInstance) (z : Z), 0 < I.n → I.HasDistinctSets →
      Approx (R I) (1 - Real.exp (-1) + ε) z →
        I.IsApprox (1 - Real.exp (-1) + ε) (E (I, z))) :
    ¬ ∃ B : Y → Z, ComputableInPolyTime eY eZ B ∧
      ∀ y : Y, Approx y (1 - Real.exp (-1) + ε) (B y) :=
  fun ⟨_, hB, hB_approx⟩ ↦
    hPNeNP
      (@pEqNP_of_approxPreserving_polyTime_reduction _ _ _ _ _ _ _ _ _ _ hε hR hE hpres _ hB
        hB_approx)

/-- Standard Lean axioms non-vacuity witness for the reduction hypotheses of
`pEqNP_of_approxPreserving_polyTime_reduction` and
`not_exists_polyTime_approx_of_approxPreserving_reduction`: for every `ε ≤ Real.exp (-1)`, the
identity reduction on `MaxKCoverInstance` satisfies `(hR, hE, hpres)` and admits a non-degenerate
positive-universe distinct-subset witness (`triangleCoverInstance` with `opt = 3` and `{0, 1}`). -/
private theorem exists_approxPreserving_polyTime_reduction_witness {ε : ℝ}
    (hε : ε ≤ Real.exp (-1)) :
    ∃ (Y Z ΓY ΓZ : Type) (eY : Y → List ΓY) (eZ : Z → List ΓZ) (Approx : Y → ℝ → Z → Prop)
      (R : MaxKCoverInstance → Y) (E : MaxKCoverInstance × Z → Finset ℕ),
      ComputableInPolyTime encodeMaxKCover eY R ∧
      ComputableInPolyTime (encodeProdList encodeMaxKCover eZ) encodeFinsetNat E ∧
      (∀ (I : MaxKCoverInstance) (z : Z), 0 < I.n → I.HasDistinctSets →
        Approx (R I) (1 - Real.exp (-1) + ε) z →
          I.IsApprox (1 - Real.exp (-1) + ε) (E (I, z))) ∧
      ∃ (I : MaxKCoverInstance) (z : Z),
        0 < I.n ∧ I.HasDistinctSets ∧ 0 < I.opt ∧ Approx (R I) (1 - Real.exp (-1) + ε) z := by
  obtain ⟨hd, hopt⟩ := triangleCoverInstance_hasDistinctSets_and_opt
  have hfeas : triangleCoverInstance.IsFeasible {0, 1} := by decide
  have hcard : triangleCoverInstance.coverCard {0, 1} = 3 := by decide
  have happrox1 : triangleCoverInstance.IsApprox 1 {0, 1} :=
    (triangleCoverInstance.isApprox_iff 1 {0, 1}).mpr ⟨hfeas, by rw [hopt, hcard]; norm_num⟩
  refine ⟨MaxKCoverInstance, Finset ℕ, MaxKCoverAlphabet, Bool, encodeMaxKCover, encodeFinsetNat,
    MaxKCoverInstance.IsApprox, id, Prod.snd, computableInPolyTime_id encodeMaxKCover,
    computableInPolyTime_snd encodeMaxKCover encodeFinsetNat, fun _ _ _ _ h ↦ h,
    triangleCoverInstance, {0, 1}, by decide, hd, by omega,
    triangleCoverInstance.isApprox_of_le happrox1 (by linarith)⟩

end PaperLib.Computability.Complexity.MaxKCover
