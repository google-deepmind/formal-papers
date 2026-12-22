module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.Probability.Moments.ConditionalCovariance

import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Mutual Information Chain Rule, Entropic Pinning, and $\{\pm 1\}$ Covariance Pinning

Mutual information chain rules for pairs and finite tuples, coordinate restrictions `coordRestrict`
to finite index subsets, the Montanari / Raghavendra–Tan entropic pinning lemma via powerset
double-counting, the $\{\pm 1\}$-valued Pinsker covariance-to-mutual-information bridge, its
fiberwise lift to sub-σ-algebra conditional covariance `ProbabilityTheory.condCov`, and the
$\{\pm 1\}$ conditional-covariance pinning lemma with independence and correlation-collapse
witnesses under standard Lean axioms.

## Main declarations

- `shannonEntropyRVReal_le_log_card`, `toReal_mutualInfoRV_prod_right`,
  `toReal_mutualInfoRV_prod_left`, `toReal_mutualInfoRV_pi_fin`.
- `coordRestrict`, `coordRestrict_def`, `coordRestrict_apply`, `Measurable.coordRestrict`,
  `AEMeasurable.coordRestrict`, `condEntropyRVReal_coordRestrict_empty`,
  `condMutualInfoRVReal_coordRestrict_empty`, `condEntropyRVReal_coordRestrict_of_mem`,
  `condMutualInfoRVReal_coordRestrict_of_mem_left`,
  `condMutualInfoRVReal_coordRestrict_of_mem_right`,
  `condMutualInfoRVReal_coordRestrict_univ`,
  `condMutualInfoRVReal_coordRestrict_eq_sub_insert`,
  `sum_powersetCard_condMutualInfoRVReal_coordRestrict`,
  `entropic_pinning_bound`, `entropic_pinning_bound_log_card`.
- `sq_covariance_le_two_mul_toReal_mutualInfoRV`, `integrable_sq_condCov_coordRestrict`,
  `integral_sq_condCov_coordRestrict_le`, `sign_cov_pinning_le_div_add_one`,
  `sign_cov_pinning_le`.
- `exists_fin_two_indep_sign_zero_mutualInfo_cov`,
  `exists_fin_two_corr_sign_unpinned_two_pinned_zero`.

## References

* Vishesh Jain, Ashwin Sah, Mehtaab Sawhney, *Optimal minimization of the covariance loss*,
  arXiv:2205.01773 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Mutual Information Chain Rule and Cardinality Bound -/

section MutualInfoChainRule

variable {Ω X Y Z α : Type*} [MeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- For an a.e.-measurable random variable `U : Ω → X` into a finite measurable singleton space
under a probability measure `P`, `H_{P,ℝ}(U) ≤ log |X|`. -/
theorem shannonEntropyRVReal_le_log_card {U : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) : shannonEntropyRVReal U P ≤ Real.log (Fintype.card X) := by
  have : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  rw [shannonEntropyRVReal_def]
  exact shannonEntropyReal_le_log_card (P.map U)

/-- **Binary mutual information chain rule (right product)**:
`(I_P(U; (V, W)))_ℝ = (I_P(U; W))_ℝ + I_{P,ℝ}(U; V | W)`. -/
theorem toReal_mutualInfoRV_prod_right {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal =
      (mutualInfoRV U W P).toReal + condMutualInfoRVReal U V W P := by
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (hV.prodMk hW),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hW,
    condMutualInfoRVReal_eq_cond_sub hU hV hW]

/-- **Binary mutual information chain rule (left product)**:
`(I_P((U, V); W))_ℝ = (I_P(V; W))_ℝ + I_{P,ℝ}(U; W | V)`. -/
theorem toReal_mutualInfoRV_prod_left {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    (mutualInfoRV (fun ω ↦ (U ω, V ω)) W P).toReal =
      (mutualInfoRV V W P).toReal + condMutualInfoRVReal U W V P := by
  rw [mutualInfoRV_comm (hU.prodMk hV) hW, mutualInfoRV_comm hV hW,
    condMutualInfoRVReal_comm hU hW hV]
  exact toReal_mutualInfoRV_prod_right hW hU hV

/-- **$m$-tuple mutual information chain rule**: for `U : Ω → X` and `Y : Ω → Fin m → α`,
`(I_P(U; Y))_ℝ = ∑ k : Fin m, I_{P,ℝ}(U; Y_k | (Y_j)_{j < k})`. -/
theorem toReal_mutualInfoRV_pi_fin [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {m : ℕ} {U : Ω → X} {Y : Ω → Fin m → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hY : ∀ k, AEMeasurable (fun ω ↦ Y ω k) P) :
    (mutualInfoRV U Y P).toReal =
      ∑ k : Fin m, condMutualInfoRVReal U (fun ω ↦ Y ω k)
        (fun ω (j : Fin k) ↦ Y ω (j.castLE k.isLt.le)) P := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (AEMeasurable.of_eval hY),
      show Y = fun _ : Ω ↦ (default : Fin 0 → α) by ext ω k; exact Fin.elim0 k,
      condEntropyRVReal_const_right _ hU, sub_self]
  | succ n ih =>
    let e : (Fin (n + 1) → α) ≃ᵐ α × (Fin n → α) :=
      ⟨(Fin.snocEquiv fun _ ↦ α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have heY : (e ∘ Y) = fun ω ↦ (Y ω (Fin.last n), fun j : Fin n ↦ Y ω j.castSucc) := by
      ext ω <;> rfl
    have he_mi : (mutualInfoRV U Y P).toReal = (mutualInfoRV U (e ∘ Y) P).toReal := by
      rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (AEMeasurable.of_eval hY),
        toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU
          (e.measurable.comp_aemeasurable (AEMeasurable.of_eval hY)),
        condEntropyRVReal_comp_equiv_right e hU (AEMeasurable.of_eval hY)]
    rw [he_mi, heY, toReal_mutualInfoRV_prod_right hU (hY (Fin.last n))
        (AEMeasurable.of_eval fun j : Fin n ↦ hY j.castSucc),
      ih fun j ↦ hY j.castSucc, Fin.sum_univ_castSucc]
    rfl

end MutualInfoChainRule

/-! ### 2. Coordinate Restriction and the Entropic Pinning Lemma -/

section CoordRestrictDefs

/-- Coordinate restriction of an indexed family `X : ι → Ω → α` to a finite subset `S : Finset ι`,
sending `ω : Ω` to `fun k : S ↦ X k.1 ω`. -/
def coordRestrict {ι Ω α : Type*} (X : ι → Ω → α) (S : Finset ι) (ω : Ω) : S → α :=
  fun k ↦ X k.val ω

/-- Definitional unfolding of `coordRestrict`. -/
lemma coordRestrict_def {ι Ω α : Type*} (X : ι → Ω → α) (S : Finset ι) :
    coordRestrict X S = fun ω (k : S) ↦ X k.val ω := by rfl

@[simp, grind =]
theorem coordRestrict_apply {ι Ω α : Type*} (X : ι → Ω → α) (S : Finset ι) (ω : Ω) (k : S) :
    coordRestrict X S ω k = X k.val ω := by rfl

/-- Coordinate restriction `coordRestrict X S` is measurable when every coordinate `X i` is
measurable. -/
theorem _root_.Measurable.coordRestrict {ι Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : ι → Ω → α} (hX : ∀ i, Measurable (X i)) (S : Finset ι) :
    Measurable (coordRestrict X S) :=
  measurable_pi_iff.mpr fun k ↦ hX k.val

/-- Coordinate restriction `coordRestrict X S` is `P`-a.e. measurable when every coordinate `X i`
is `P`-a.e. measurable. -/
theorem _root_.AEMeasurable.coordRestrict {ι Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : ι → Ω → α} {P : Measure Ω} (hX : ∀ i, AEMeasurable (X i) P) (S : Finset ι) :
    AEMeasurable (coordRestrict X S) P :=
  AEMeasurable.of_eval fun k ↦ hX k.val

end CoordRestrictDefs

section EntropicPinning

variable {ι Ω α X Y : Type*} [MeasurableSpace Ω]
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Conditioning on the empty coordinate restriction `coordRestrict Z ∅` reduces to unconditional
Shannon entropy. -/
@[simp]
theorem condEntropyRVReal_coordRestrict_empty {U : Ω → X} (Z : ι → Ω → α) {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    condEntropyRVReal U (coordRestrict Z (∅ : Finset ι)) P = shannonEntropyRVReal U P := by
  have heq : coordRestrict Z (∅ : Finset ι) = fun _ : Ω ↦ (default : (∅ : Finset ι) → α) := by
    ext ω k; exact False.elim (Finset.notMem_empty _ k.property)
  rw [heq, condEntropyRVReal_const_right _ hU]

/-- Conditional mutual information given `coordRestrict Z ∅` reduces to unconditional mutual
information. -/
@[simp]
theorem condMutualInfoRVReal_coordRestrict_empty {U : Ω → X} {V : Ω → Y} (Z : ι → Ω → α)
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condMutualInfoRVReal U V (coordRestrict Z (∅ : Finset ι)) P = (mutualInfoRV U V P).toReal := by
  rw [condMutualInfoRVReal_def, condEntropyRVReal_coordRestrict_empty Z hU,
    condEntropyRVReal_coordRestrict_empty Z hV,
    condEntropyRVReal_coordRestrict_empty Z (hU.prodMk hV),
    toReal_mutualInfoRV_eq_add_sub_joint hU hV]

/-- If `i ∈ S`, the conditional entropy of `Z i` given `coordRestrict Z S` vanishes. -/
theorem condEntropyRVReal_coordRestrict_of_mem [DecidableEq ι] {Z : ι → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : ∀ k, AEMeasurable (Z k) P) {i : ι} {S : Finset ι}
    (hi : i ∈ S) : condEntropyRVReal (Z i) (coordRestrict Z S) P = 0 := by
  let idx : ↥S := ⟨i, hi⟩
  have hcomp : Z i = (fun f : ↥S → α ↦ f idx) ∘ coordRestrict Z S := rfl
  rw [hcomp]
  exact condEntropyRVReal_comp_self (measurable_pi_apply idx) (AEMeasurable.coordRestrict hZ S)

/-- If `i ∈ S`, the conditional mutual information `I_{P,ℝ}(Z i; Z j | Z_S)` vanishes. -/
theorem condMutualInfoRVReal_coordRestrict_of_mem_left [DecidableEq ι] {Z : ι → Ω → α}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : ∀ k, AEMeasurable (Z k) P) {i : ι}
    (j : ι) {S : Finset ι} (hi : i ∈ S) :
    condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P = 0 := by
  have hnn := condMutualInfoRVReal_nonneg (hZ i) (hZ j) (AEMeasurable.coordRestrict hZ S)
  have hsub := condMutualInfoRVReal_eq_cond_sub (hZ i) (hZ j) (AEMeasurable.coordRestrict hZ S)
  have hle := condEntropyRVReal_nonneg (Z i)
    (fun ω ↦ (Z j ω, coordRestrict Z S ω)) P
  rw [condEntropyRVReal_coordRestrict_of_mem hZ hi] at hsub
  linarith

/-- If `j ∈ S`, the conditional mutual information `I_{P,ℝ}(Z i; Z j | Z_S)` vanishes. -/
theorem condMutualInfoRVReal_coordRestrict_of_mem_right [DecidableEq ι] {Z : ι → Ω → α}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : ∀ k, AEMeasurable (Z k) P) (i : ι)
    {j : ι} {S : Finset ι} (hj : j ∈ S) :
    condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P = 0 := by
  rw [condMutualInfoRVReal_comm (hZ i) (hZ j) (AEMeasurable.coordRestrict hZ S)]
  exact condMutualInfoRVReal_coordRestrict_of_mem_left hZ i hj

/-- Conditioning on all coordinates `S = Finset.univ` forces `I_{P,ℝ}(Z i; Z j | Z_univ) = 0`. -/
@[simp]
theorem condMutualInfoRVReal_coordRestrict_univ [Fintype ι] [DecidableEq ι] {Z : ι → Ω → α}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : ∀ k, AEMeasurable (Z k) P) (i j : ι) :
    condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z Finset.univ) P = 0 :=
  condMutualInfoRVReal_coordRestrict_of_mem_right hZ i (Finset.mem_univ j)

private def insertCoordMeasurableEquiv [DecidableEq ι] {S : Finset ι} {j : ι} (hj : j ∉ S) :
    (↥(insert j S) → α) ≃ᵐ α × (↥S → α) where
  toFun f := (f ⟨j, Finset.mem_insert_self j S⟩,
    fun k ↦ f ⟨k.val, Finset.mem_insert_of_mem k.property⟩)
  invFun p k := if h : k.val =
      j then p.1 else p.2 ⟨k.val, (Finset.mem_insert.mp k.property).resolve_left h⟩
  left_inv f := by
    ext ⟨k, hk⟩
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  right_inv := fun ⟨a, g⟩ ↦ Prod.ext (by simp) <| funext fun ⟨k, hk⟩ ↦ by
    have hne : k ≠ j := fun h ↦ hj (h ▸ hk)
    simp [hne]
  measurable_toFun := (measurable_pi_apply _).prodMk
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
    dsimp only [Equiv.coe_fn_symm_mk]
    by_cases h : k.val = j
    · have heq : (fun p : α × (↥S → α) ↦
          if h' : k.val =
              j then p.1 else p.2 ⟨k.val, (Finset.mem_insert.mp k.property).resolve_left h'⟩) =
          Prod.fst := by ext p; simp [h]
      rw [heq]; exact measurable_fst
    · have heq : (fun p : α × (↥S → α) ↦
          if h' : k.val =
              j then p.1 else p.2 ⟨k.val, (Finset.mem_insert.mp k.property).resolve_left h'⟩) =
          (fun f : ↥S → α ↦ f ⟨k.val,
              (Finset.mem_insert.mp k.property).resolve_left h⟩) ∘ Prod.snd := by
        ext p; simp [h]
      rw [heq]; exact (measurable_pi_apply _).comp measurable_snd

/-- **Single-coordinate insertion drop**: for all `i, j : ι` and `S : Finset ι`,
`I_{P,ℝ}(Z i; Z j | Z_S) = H_{P,ℝ}(Z i | Z_S) - H_{P,ℝ}(Z i | Z_{insert j S})`. -/
theorem condMutualInfoRVReal_coordRestrict_eq_sub_insert [DecidableEq ι] {Z : ι → Ω → α}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : ∀ k, AEMeasurable (Z k) P)
    (i j : ι) (S : Finset ι) :
    condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P =
      condEntropyRVReal (Z i) (coordRestrict Z S) P -
        condEntropyRVReal (Z i) (coordRestrict Z (insert j S)) P := by
  by_cases hj : j ∈ S
  · rw [condMutualInfoRVReal_coordRestrict_of_mem_right hZ i hj, Finset.insert_eq_of_mem hj,
      sub_self]
  · rw [condMutualInfoRVReal_eq_cond_sub (hZ i) (hZ j) (AEMeasurable.coordRestrict hZ S)]
    congr 1
    have hcomp : (fun ω ↦ (Z j ω, coordRestrict Z S ω)) =
        insertCoordMeasurableEquiv (α := α) hj ∘ coordRestrict Z (insert j S) := rfl
    rw [hcomp, condEntropyRVReal_comp_equiv_right (insertCoordMeasurableEquiv hj) (hZ i)
      (AEMeasurable.coordRestrict hZ (insert j S))]

private lemma sum_powersetCard_insert_compl [Fintype ι] [DecidableEq ι] (t : ℕ)
    (g : Finset ι → ℝ) :
    (∑ S ∈ (Finset.univ : Finset ι).powersetCard t, ∑ j ∈ Finset.univ \ S, g (insert j S)) =
      ((t + 1 : ℕ) : ℝ) * ∑ T ∈ (Finset.univ : Finset ι).powersetCard (t + 1), g T := by
  have hlhs : (∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
      ∑ j ∈ Finset.univ \ S, g (insert j S)) =
      ∑ j : ι, ∑ S ∈ ((Finset.univ : Finset ι).powersetCard t).filter (j ∉ ·),
        g (insert j S) := by
    have h1 : ∀ S : Finset ι, (∑ j ∈ Finset.univ \ S, g (insert j S)) =
        ∑ j : ι, if j ∉ S then g (insert j S) else 0 := fun S ↦ by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    simp_rw [h1]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_filter _ _).symm
  have hrhs : ((t + 1 : ℕ) : ℝ) *
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard (t + 1), g T) =
      ∑ j : ι, ∑ T ∈ ((Finset.univ : Finset ι).powersetCard (t + 1)).filter (j ∈ ·), g T := by
    have h2 : ((t + 1 : ℕ) : ℝ) * (∑ T ∈ (Finset.univ : Finset ι).powersetCard (t + 1), g T) =
        ∑ T ∈ (Finset.univ : Finset ι).powersetCard (t + 1),
          ∑ j : ι, if j ∈ T then g T else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ T) = T by ext j; simp,
        Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
    rw [h2, Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_filter _ _).symm
  rw [hlhs, hrhs]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_bij (fun S _ ↦ insert j S) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hScard, hjS⟩
    rw [Finset.mem_powersetCard] at hScard
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hjS, hScard.2]⟩,
      Finset.mem_insert_self j S⟩
  · intro S₁ hS₁ S₂ hS₂ hins
    rw [← Finset.erase_insert (Finset.mem_filter.mp hS₁).2, hins,
      Finset.erase_insert (Finset.mem_filter.mp hS₂).2]
  · intro T hT; rcases Finset.mem_filter.mp hT with ⟨hTcard, hjT⟩
    rw [Finset.mem_powersetCard] at hTcard
    exact ⟨T.erase j, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hjT, hTcard.2]; omega⟩,
      Finset.notMem_erase j T⟩, Finset.insert_erase hjT⟩

/-- **Powerset double-counting telescoping identity**: for `t < Fintype.card ι`, averaging
`∑ i, ∑ j ∈ univ \ S, I_{P,ℝ}(Z i; Z j | Z_S)` over `|S| = t` equals `(Fintype.card ι - t)` times
the adjacent-layer drop in average conditional entropy. -/
theorem sum_powersetCard_condMutualInfoRVReal_coordRestrict [Fintype ι] [DecidableEq ι]
    {Z : ι → Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : ∀ i, AEMeasurable (Z i) P) {t : ℕ} (ht : t < Fintype.card ι) :
    (Nat.choose (Fintype.card ι) t : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
          ∑ i : ι, ∑ j ∈ Finset.univ \ S,
            condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P =
      ((Fintype.card ι : ℝ) - (t : ℝ)) *
        ((Nat.choose (Fintype.card ι) t : ℝ)⁻¹ *
            (∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
              ∑ i : ι, condEntropyRVReal (Z i) (coordRestrict Z S) P) -
          (Nat.choose (Fintype.card ι) (t + 1) : ℝ)⁻¹ *
            ∑ T ∈ (Finset.univ : Finset ι).powersetCard (t + 1),
              ∑ i : ι, condEntropyRVReal (Z i) (coordRestrict Z T) P) := by
  set n := Fintype.card ι
  have hchoose_pos : (0 : ℝ) < (Nat.choose n t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos ht.le)
  have hchoose_succ_pos : (0 : ℝ) < (Nat.choose n (t + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos ht)
  have habs_nat : Nat.choose n (t + 1) * (t + 1) = Nat.choose n t * (n - t) :=
    Nat.choose_succ_right_eq n t
  have habs_real : ((t + 1 : ℕ) : ℝ) * (Nat.choose n (t + 1) : ℝ) =
      (Nat.choose n t : ℝ) * ((n : ℝ) - (t : ℝ)) := by
    have hcast : ((Nat.choose n (t + 1) * (t + 1) : ℕ) : ℝ) =
        ((Nat.choose n t * (n - t) : ℕ) : ℝ) := congrArg Nat.cast habs_nat
    push_cast [Nat.cast_sub ht.le] at hcast ⊢
    linarith
  set A := ∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
    ∑ i : ι, condEntropyRVReal (Z i) (coordRestrict Z S) P
  set B := ∑ T ∈ (Finset.univ : Finset ι).powersetCard (t + 1),
    ∑ i : ι, condEntropyRVReal (Z i) (coordRestrict Z T) P
  have hsum : (∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
      ∑ i : ι, ∑ j ∈ Finset.univ \ S,
        condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P) =
      ((n : ℝ) - (t : ℝ)) * A - ((t + 1 : ℕ) : ℝ) * B := by
    have hinner : ∀ S ∈ (Finset.univ : Finset ι).powersetCard t,
        (∑ i : ι, ∑ j ∈ Finset.univ \ S,
          condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P) =
        ((n : ℝ) - (t : ℝ)) * (∑ i : ι, condEntropyRVReal (Z i) (coordRestrict Z S) P) -
          ∑ j ∈ Finset.univ \ S, ∑ i : ι,
            condEntropyRVReal (Z i) (coordRestrict Z (insert j S)) P := fun S hS ↦ by
      have hcard_compl : ((Finset.univ \ S : Finset ι).card : ℝ) = (n : ℝ) - (t : ℝ) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          (Finset.mem_powersetCard.mp hS).2, Nat.cast_sub ht.le]
      simp_rw [condMutualInfoRVReal_coordRestrict_eq_sub_insert hZ, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, hcard_compl, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ \ S)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_powersetCard_insert_compl t
        (fun T ↦ ∑ i : ι, condEntropyRVReal (Z i) (coordRestrict Z T) P)]
  have hratio : (Nat.choose n t : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ) =
      ((n : ℝ) - (t : ℝ)) * (Nat.choose n (t + 1) : ℝ)⁻¹ := by
    field_simp [hchoose_pos.ne', hchoose_succ_pos.ne']; linarith [habs_real]
  rw [hsum]
  calc (Nat.choose n t : ℝ)⁻¹ * (((n : ℝ) - (t : ℝ)) * A - ((t + 1 : ℕ) : ℝ) * B)
      = ((n : ℝ) - (t : ℝ)) * ((Nat.choose n t : ℝ)⁻¹ * A) -
          ((Nat.choose n t : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ)) * B := by ring
    _ = ((n : ℝ) - (t : ℝ)) * ((Nat.choose n t : ℝ)⁻¹ * A - (Nat.choose n (t + 1) : ℝ)⁻¹ * B) := by
          rw [hratio]; ring

/-- **Entropic Pinning Lemma** (Montanari / Raghavendra–Tan): for any finite family `Z : ι → Ω → α`
of discrete random variables and any `ℓ ≤ Fintype.card ι`, the average over `0 ≤ t ≤ ℓ` and
`|S| = t` of `∑ i, ∑ j ≠ i, I_{P,ℝ}(Z i; Z j | Z_S)` is at most
`(|ι| / (ℓ + 1)) * ∑ i, H_{P,ℝ}(Z i)`. -/
theorem entropic_pinning_bound [Fintype ι] [DecidableEq ι] {Z : ι → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : ∀ i, AEMeasurable (Z i) P) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card ι) :
    ((ℓ + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t ∈ Finset.range (ℓ + 1),
          (Nat.choose (Fintype.card ι) t : ℝ)⁻¹ *
            ∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
              ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
                condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P ≤
      (Fintype.card ι : ℝ) / ((ℓ + 1 : ℕ) : ℝ) *
        ∑ i : ι, shannonEntropyRVReal (Z i) P := by
  set n := Fintype.card ι
  let L : ℕ → ℝ := fun t ↦ (Nat.choose n t : ℝ)⁻¹ *
    ∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
      ∑ i : ι, condEntropyRVReal (Z i) (coordRestrict Z S) P
  have hL_nonneg : ∀ t, 0 ≤ L t := fun t ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun S _ ↦ Finset.sum_nonneg fun i _ ↦
      condEntropyRVReal_nonneg (Z i) (coordRestrict Z S) P)
  have hL_zero : L 0 = ∑ i : ι, shannonEntropyRVReal (Z i) P := by
    simp only [L, Nat.choose_zero_right, Nat.cast_one, inv_one, Finset.powersetCard_zero,
      Finset.sum_singleton, one_mul]
    exact Finset.sum_congr rfl fun i _ ↦ condEntropyRVReal_coordRestrict_empty Z (hZ i)
  have hpow_univ : (Finset.univ : Finset ι).powersetCard n = {Finset.univ} := by
    ext S; rw [Finset.mem_powersetCard, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_of_subset_of_card_le h.1 (by simp [n, h.2]),
      fun h ↦ ⟨by simp [h], by simp [h, n]⟩⟩
  have hL_card : L n = 0 := by
    simp only [L, hpow_univ, Finset.sum_singleton]
    rw [Finset.sum_eq_zero fun i _ ↦ condEntropyRVReal_coordRestrict_of_mem hZ (Finset.mem_univ i),
      mul_zero]
  have hL_gt : L (n + 1) = 0 := by
    simp [L, Finset.powersetCard_eq_empty.mpr (show n < n + 1 by omega)]
  have hstep : ∀ t ≤ n,
      (Nat.choose n t : ℝ)⁻¹ *
        (∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P) ≤
      (n : ℝ) * (L t - L (t + 1)) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · simp [hpow_univ, condMutualInfoRVReal_coordRestrict_univ hZ, hL_card, hL_gt]
    · have hS_le : ∀ S : Finset ι, ∀ i : ι,
          (∑ j ∈ Finset.univ.erase i,
            condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P) ≤
          ∑ j ∈ Finset.univ \ S,
            condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P := fun S i ↦ by
        have herase : (∑ j ∈ Finset.univ.erase i,
            condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P) =
            ∑ j ∈ (Finset.univ \ S).erase i,
              condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P := by
          symm
          refine Finset.sum_subset (Finset.erase_subset_erase i (Finset.sdiff_subset))
            fun j hj hnot ↦ ?_
          have hjS : j ∈ S := by
            by_contra hjS
            exact hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩⟩)
          exact condMutualInfoRVReal_coordRestrict_of_mem_right hZ i hjS
        rw [herase]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _) fun j _ _ ↦
          condMutualInfoRVReal_nonneg (hZ i) (hZ j) (AEMeasurable.coordRestrict hZ S)
      have h1 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun S (_ : S ∈ (Finset.univ : Finset ι).powersetCard t) ↦
          Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hS_le S i)
        (inv_nonneg.mpr (Nat.cast_nonneg (Nat.choose n t)))
      have h2 := sum_powersetCard_condMutualInfoRVReal_coordRestrict hZ hlt
      have hnn_rhs : 0 ≤ ((n : ℝ) - (t : ℝ)) * (L t - L (t + 1)) := by
        rw [← h2]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun S _ ↦ Finset.sum_nonneg fun i _ ↦
            Finset.sum_nonneg fun j _ ↦
              condMutualInfoRVReal_nonneg (hZ i) (hZ j) (AEMeasurable.coordRestrict hZ S))
      have hdrop_nn : 0 ≤ L t - L (t + 1) :=
        nonneg_of_mul_nonneg_right hnn_rhs (sub_pos.mpr (Nat.cast_lt.mpr hlt))
      exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right
        (sub_le_self _ (Nat.cast_nonneg t)) hdrop_nn))
  have hsum_le : (∑ t ∈ Finset.range (ℓ + 1),
      (Nat.choose n t : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P) ≤
      (n : ℝ) * ∑ i : ι, shannonEntropyRVReal (Z i) P :=
    calc _ ≤ ∑ t ∈ Finset.range (ℓ + 1), (n : ℝ) * (L t - L (t + 1)) :=
          Finset.sum_le_sum fun t ht ↦ hstep t (by have := Finset.mem_range.mp ht; omega)
      _ = (n : ℝ) * (L 0 - L (ℓ + 1)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' L (ℓ + 1)]
      _ ≤ (n : ℝ) * L 0 := mul_le_mul_of_nonneg_left
          (sub_le_self _ (hL_nonneg (ℓ + 1))) (Nat.cast_nonneg n)
      _ = (n : ℝ) * ∑ i : ι, shannonEntropyRVReal (Z i) P := by rw [hL_zero]
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)

/-- **Alphabet-cardinality corollary of the Entropic Pinning Lemma**: for `Z : ι → Ω → α` into a
finite alphabet `α` and `ℓ ≤ Fintype.card ι`, the pinned mutual information average is at most
`|ι|^2 * log |α| / (ℓ + 1)`. -/
theorem entropic_pinning_bound_log_card [Fintype ι] [DecidableEq ι] {Z : ι → Ω → α}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : ∀ i, AEMeasurable (Z i) P) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card ι) :
    ((ℓ + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t ∈ Finset.range (ℓ + 1),
          (Nat.choose (Fintype.card ι) t : ℝ)⁻¹ *
            ∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
              ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
                condMutualInfoRVReal (Z i) (Z j) (coordRestrict Z S) P ≤
      (Fintype.card ι : ℝ) ^ 2 * Real.log (Fintype.card α) / ((ℓ + 1 : ℕ) : ℝ) := by
  refine (entropic_pinning_bound hZ hℓ).trans ?_
  have hsum_card : (∑ i : ι, shannonEntropyRVReal (Z i) P) ≤
      (Fintype.card ι : ℝ) * Real.log (Fintype.card α) := by
    calc (∑ i : ι, shannonEntropyRVReal (Z i) P)
        ≤ ∑ _ : ι, Real.log (Fintype.card α) :=
          Finset.sum_le_sum fun i _ ↦ shannonEntropyRVReal_le_log_card (hZ i)
      _ = (Fintype.card ι : ℝ) * Real.log (Fintype.card α) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfac_nn : 0 ≤ (Fintype.card ι : ℝ) / ((ℓ + 1 : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left hsum_card hfac_nn).trans_eq (by ring)

end EntropicPinning

/-! ### 3. $\{\pm 1\}$ Pinsker Covariance Bridge and Conditional-Covariance Pinning -/

section SignPinskerAndCovPinning

private def signReal (b : Bool) : ℝ := if b then 1 else -1

private lemma measurable_decide_nonneg {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω ↦ decide (0 ≤ f ω)) := by
  have heq : (fun ω ↦ decide (0 ≤ f ω)) = fun ω ↦ if 0 ≤ f ω then true else false := by
    ext ω; by_cases h : 0 ≤ f ω <;> simp [h]
  rw [heq]
  exact Measurable.ite (hf measurableSet_Ici) measurable_const measurable_const

private lemma signReal_decide_eq_of_pm {x : ℝ} (hx : x = 1 ∨ x = -1) :
    signReal (decide (0 ≤ x)) = x := by
  rcases hx with rfl | rfl <;> norm_num [signReal]

private lemma memLp_two_of_ae_pm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U : Ω → ℝ} (hU : Measurable U) (hpm : ∀ᵐ ω ∂P, U ω = 1 ∨ U ω = -1) :
    MemLp U 2 P := by
  refine MemLp.of_bound hU.aestronglyMeasurable 1 ?_
  filter_upwards [hpm] with ω hω
  rcases hω with h | h <;> simp [h]

/-- **$\{\pm 1\}$ Pinsker covariance-to-mutual-information bridge**: for `P`-a.e. `±1`-valued
measurable real random variables `U, V : Ω → ℝ` under a probability measure `P`,
`(cov[U, V; P])^2 ≤ 2 * (I_P(decide (0 ≤ U); decide (0 ≤ V)))_ℝ`. -/
theorem sq_covariance_le_two_mul_toReal_mutualInfoRV {Ω : Type*} [MeasurableSpace Ω]
    {U V : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hU : Measurable U)
    (hV : Measurable V) (hUpm : ∀ᵐ ω ∂P, U ω = 1 ∨ U ω = -1)
    (hVpm : ∀ᵐ ω ∂P, V ω = 1 ∨ V ω = -1) :
    (cov[U, V; P]) ^ 2 ≤
      2 * (mutualInfoRV (fun ω ↦ decide (0 ≤ U ω)) (fun ω ↦ decide (0 ≤ V ω)) P).toReal := by
  set bU : Ω → Bool := fun ω ↦ decide (0 ≤ U ω)
  set bV : Ω → Bool := fun ω ↦ decide (0 ≤ V ω)
  have hbU : Measurable bU := measurable_decide_nonneg hU
  have hbV : Measurable bV := measurable_decide_nonneg hV
  have hU_ae : U =ᵐ[P] fun ω ↦ signReal (bU ω) :=
    hUpm.mono fun ω hω ↦ (signReal_decide_eq_of_pm hω).symm
  have hV_ae : V =ᵐ[P] fun ω ↦ signReal (bV ω) :=
    hVpm.mono fun ω hω ↦ (signReal_decide_eq_of_pm hω).symm
  let U' : Ω → ℝ := fun ω ↦ signReal (bU ω)
  let V' : Ω → ℝ := fun ω ↦ signReal (bV ω)
  have hU'_meas : Measurable U' := (Measurable.of_discrete (f := signReal)).comp hbU
  have hV'_meas : Measurable V' := (Measurable.of_discrete (f := signReal)).comp hbV
  have hU'_lp : MemLp U' 2 P :=
    memLp_two_of_ae_pm hU'_meas (ae_of_all _ fun ω ↦ by cases h : bU ω <;> simp [U', signReal, h])
  have hV'_lp : MemLp V' 2 P :=
    memLp_two_of_ae_pm hV'_meas (ae_of_all _ fun ω ↦ by cases h : bV ω <;> simp [V', signReal, h])
  have hcov_eq : cov[U, V; P] = cov[U', V'; P] := by
    rw [covariance_eq_sub (memLp_two_of_ae_pm hU hUpm) (memLp_two_of_ae_pm hV hVpm),
      covariance_eq_sub hU'_lp hV'_lp, integral_congr_ae (hU_ae.mul hV_ae),
      integral_congr_ae hU_ae, integral_congr_ae hV_ae]
  set ρ : Measure (Bool × Bool) := P.map fun ω ↦ (bU ω, bV ω)
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply (hbU.prodMk hbV) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let s : Set (Bool × Bool) := {z : Bool × Bool | z.1 = z.2}
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  have hmass_one : ρ.real {(true, true)} + ρ.real {(true, false)} +
      ρ.real {(false, true)} + ρ.real {(false, false)} = 1 := by
    have h1 : ∑ z : Bool × Bool, ρ.real {z} = 1 := by
      rw [← probReal_univ (μ := ρ), Measure.real,
        show (Set.univ : Set (Bool × Bool)) = (Finset.univ : Finset (Bool × Bool)) by simp,
        ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]; rfl
    rw [Fintype.sum_prod_type] at h1; simp only [Fintype.sum_bool] at h1; linarith
  have hint_map : ∀ g : Bool × Bool → ℝ,
      (∫ ω, g (bU ω, bV ω) ∂P) = ∑ z : Bool × Bool, ρ.real {z} * g z := fun g ↦ by
    rw [← integral_map (hbU.prodMk hbV).aemeasurable
      (Measurable.of_discrete (f := g)).stronglyMeasurable.aestronglyMeasurable]
    change (∫ y, g y ∂ρ) = _; rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]
  have hcov_diag : cov[U', V'; P] = 2 * (ρ.real s - (ρ.fst.prod ρ.snd).real s) := by
    rw [covariance_eq_sub hU'_lp hV'_lp]
    have hUV : (∫ ω, (U' * V') ω ∂P) = ρ.real {(true, true)} - ρ.real {(true, false)} -
        ρ.real {(false, true)} + ρ.real {(false, false)} := by
      rw [show (∫ ω, (U' * V') ω ∂P) =
          ∫ ω, (fun z : Bool × Bool ↦ signReal z.1 * signReal z.2) (bU ω, bV ω) ∂P from rfl,
        hint_map fun z ↦ signReal z.1 * signReal z.2]
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, signReal]; ring
    have hEU : (∫ ω, U' ω ∂P) = ρ.real {(true, true)} + ρ.real {(true, false)} -
        ρ.real {(false, true)} - ρ.real {(false, false)} := by
      rw [show (∫ ω, U' ω ∂P) = ∫ ω, (fun z : Bool × Bool ↦ signReal z.1) (bU ω, bV ω) ∂P from rfl,
        hint_map fun z ↦ signReal z.1]
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, signReal]; ring
    have hEV : (∫ ω, V' ω ∂P) = ρ.real {(true, true)} - ρ.real {(true, false)} +
        ρ.real {(false, true)} - ρ.real {(false, false)} := by
      rw [show (∫ ω, V' ω ∂P) = ∫ ω, (fun z : Bool × Bool ↦ signReal z.2) (bU ω, bV ω) ∂P from rfl,
        hint_map fun z ↦ signReal z.2]
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, signReal]; ring
    have hs_eq : s = ({(true, true), (false, false)} : Finset (Bool × Bool)) := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [s]
    have hρs : ρ.real s = ρ.real {(true, true)} + ρ.real {(false, false)} := by
      rw [hs_eq, Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _, Finset.sum_pair (by decide)]; rfl
    have hfst : ∀ b : Bool, ρ.fst.real {b} = ρ.real {(b, true)} + ρ.real {(b, false)} := fun b ↦ by
      rw [Measure.real, Measure.fst_apply (measurableSet_singleton b),
        show Prod.fst ⁻¹' ({b} : Set Bool) = ({(b, true), (b, false)} : Finset (Bool × Bool)) by
          ext ⟨x, y⟩; cases b <;> cases x <;> cases y <;> simp,
        ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _,
        Finset.sum_pair (by simp)]; rfl
    have hsnd : ∀ b : Bool, ρ.snd.real {b} = ρ.real {(true, b)} + ρ.real {(false, b)} := fun b ↦ by
      rw [Measure.real, Measure.snd_apply (measurableSet_singleton b),
        show Prod.snd ⁻¹' ({b} : Set Bool) = ({(true, b), (false, b)} : Finset (Bool × Bool)) by
          ext ⟨x, y⟩; cases b <;> cases x <;> cases y <;> simp,
        ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _,
        Finset.sum_pair (by simp)]; rfl
    have hprods : (ρ.fst.prod ρ.snd).real s =
        ρ.fst.real {true} * ρ.snd.real {true} + ρ.fst.real {false} * ρ.snd.real {false} := by
      rw [hs_eq, Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.sum_pair (by decide),
        ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
        Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl
    have hp00 : ρ.real {(false, false)} =
        1 - ρ.real {(true, true)} - ρ.real {(true, false)} - ρ.real {(false, true)} := by
      linarith [hmass_one]
    rw [hUV, hEU, hEV, hρs, hprods, hfst true, hfst false, hsnd true, hsnd false, hp00]; ring
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := ρ) (ν := ρ.fst.prod ρ.snd) hs
  rw [← mutualInfo_def, ← mutualInfoRV_def bU bV P] at hpinsker
  have hpin_real : 2 * (ρ.real s - (ρ.fst.prod ρ.snd).real s) ^ 2 ≤
      (mutualInfoRV bU bV P).toReal := by
    have h := ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype bU bV P) hpinsker
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  rw [hcov_eq, hcov_diag]; linarith

private def fiberAvg {Ω γ : Type*} [MeasurableSpace Ω] (W : Ω → γ) (P : Measure Ω)
    (f : Ω → ℝ) (w : γ) : ℝ :=
  (P.real (W ⁻¹' {w}))⁻¹ * ∫ ω in W ⁻¹' {w}, f ω ∂P

private lemma isProbabilityMeasure_fiberCond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Set Ω} (hF : P F ≠ 0) :
    IsProbabilityMeasure ((P F)⁻¹ • P.restrict F) :=
  ⟨by rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hF (measure_ne_top P F)]⟩

private lemma condEntropyRVReal_eq_sum_fiberMeasure {Ω α Z : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {T : Ω → α} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : Measurable T) (hW : Measurable W) :
    condEntropyRVReal T W P = ∑ w : Z, if P (W ⁻¹' {w}) ≠ 0 then
      P.real (W ⁻¹' {w}) * shannonEntropyRVReal T ((P (W ⁻¹' {w}))⁻¹ • P.restrict (W ⁻¹' {w}))
      else 0 := by
  rw [condEntropyRVReal_def, condEntropyReal_def,
    Measure.snd_map_prodMk₀ hT.aemeasurable hW.aemeasurable]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hWw : (P.map W).real {w} = P.real (W ⁻¹' {w}) := by
    rw [Measure.real, Measure.map_apply hW (measurableSet_singleton w), Measure.real]
  have hTW : ∀ t : α, (P.map fun ω ↦ (T ω, W ω)).real {(t, w)} =
      P.real (T ⁻¹' {t} ∩ W ⁻¹' {w}) := fun t ↦ by
    rw [Measure.real, Measure.map_apply (hT.prodMk hW) (measurableSet_singleton (t, w)),
      ← Set.singleton_prod_singleton, Set.mk_preimage_prod, Measure.real]
  simp_rw [hWw, hTW]
  by_cases hw : P (W ⁻¹' {w}) = 0
  · have hw0 : P.real (W ⁻¹' {w}) = 0 := by simp [Measure.real, hw]
    have htw0 : ∀ t : α, P.real (T ⁻¹' {t} ∩ W ⁻¹' {w}) = 0 := fun t ↦ by
      simp [Measure.real, measure_mono_null Set.inter_subset_right hw]
    simp [hw, hw0, htw0]
  · rw [ite_eq_left hw, shannonEntropyRVReal_def, shannonEntropyReal_def, Finset.mul_sum]
    have hc_pos : 0 < P.real (W ⁻¹' {w}) := ENNReal.toReal_pos hw (measure_ne_top P _)
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hQt : (((P (W ⁻¹' {w}))⁻¹ • P.restrict (W ⁻¹' {w})).map T).real {t} =
        P.real (T ⁻¹' {t} ∩ W ⁻¹' {w}) / P.real (W ⁻¹' {w}) := by
      rw [Measure.real, Measure.map_apply hT (measurableSet_singleton t),
        _root_.smul_apply, smul_eq_mul,
        Measure.restrict_apply (hT (measurableSet_singleton t)),
        ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, Measure.real, Measure.real,
        div_eq_mul_inv]
    rw [hQt]
    set a := P.real (T ⁻¹' {t} ∩ W ⁻¹' {w})
    by_cases ha : a = 0
    · simp [ha]
    · rw [Real.negMulLog, Real.log_div ha hc_pos.ne', Real.log_div hc_pos.ne' ha]
      have := hc_pos.ne'
      field_simp
      ring

private lemma condMutualInfoRVReal_eq_sum_fiberMeasure {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoRVReal U V W P = ∑ w : Z, if P (W ⁻¹' {w}) ≠ 0 then
      P.real (W ⁻¹' {w}) *
        (mutualInfoRV U V ((P (W ⁻¹' {w}))⁻¹ • P.restrict (W ⁻¹' {w}))).toReal
      else 0 := by
  rw [condMutualInfoRVReal_def, condEntropyRVReal_eq_sum_fiberMeasure hU hW,
    condEntropyRVReal_eq_sum_fiberMeasure hV hW,
    condEntropyRVReal_eq_sum_fiberMeasure (hU.prodMk hV) hW,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : P (W ⁻¹' {w}) = 0
  · simp [hw]
  · simp only [ite_eq_left hw]
    have : IsProbabilityMeasure ((P (W ⁻¹' {w}))⁻¹ • P.restrict (W ⁻¹' {w})) :=
      isProbabilityMeasure_fiberCond hw
    rw [toReal_mutualInfoRV_eq_add_sub_joint hU.aemeasurable hV.aemeasurable]
    ring

private lemma condExp_comap_coordRestrict_ae_eq {ι Ω : Type*} {m₀ : MeasurableSpace Ω}
    {X : ι → Ω → ℝ} {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hpm : ∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1) (S : Finset ι) {f : Ω → ℝ}
    (hf : Integrable f P) :
    let B : ι → Ω → Bool := fun k ω ↦ decide (0 ≤ X k ω)
    P[f | MeasurableSpace.comap (coordRestrict X S) inferInstance] =ᵐ[P]
      fun ω ↦ fiberAvg (coordRestrict B S) P f (coordRestrict B S ω) := by
  classical
  intro B
  let WX := coordRestrict X S
  let WB := coordRestrict B S
  have hWX : Measurable WX := Measurable.coordRestrict hX S
  have hWB : Measurable WB := Measurable.coordRestrict (fun k ↦ measurable_decide_nonneg (hX k)) S
  have hmXS : MeasurableSpace.comap WX inferInstance ≤ m₀ := hWX.comap_le
  let enc : (S → Bool) → (S → ℝ) := fun w k ↦ signReal (w k)
  have henc_inj : Function.Injective enc := fun w₁ w₂ hEq ↦ by
    ext k
    have hk := congrFun hEq k
    cases h1 : w₁ k <;> cases h2 : w₂ k <;> simp [enc, signReal, h1, h2] at hk ⊢ <;> norm_num at hk
  let G : Set Ω := {ω | ∀ k : S, X k.val ω = 1 ∨ X k.val ω = -1}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := ae_all_iff.mpr fun k ↦ hpm k.val
  have hG_enc : ∀ {ω : Ω}, ω ∈ G → WX ω = enc (WB ω) := fun {ω} hω ↦ by
    ext k; exact (signReal_decide_eq_of_pm (hω k)).symm
  let gX : Ω → ℝ := fun ω ↦
    ∑ w : S → Bool, (WX ⁻¹' {enc w}).indicator (fun _ ↦ fiberAvg WB P f w) ω
  have hgX_sm : StronglyMeasurable[MeasurableSpace.comap WX inferInstance] gX := by
    rw [show gX = ∑ w : S → Bool, (WX ⁻¹' {enc w}).indicator (fun _ ↦ fiberAvg WB P f w) by
      ext ω; simp [gX, Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum (m := MeasurableSpace.comap WX inferInstance) Finset.univ
      fun w _ ↦ stronglyMeasurable_const.indicator
        ((measurableSet_singleton (enc w)).preimage
          (@comap_measurable _ _ inferInstance WX))
  have hgX_int : Integrable gX P :=
    integrable_finsetSum Finset.univ fun w _ ↦
      (integrable_const _).indicator (hWX (measurableSet_singleton _))
  have hgX_ae : gX =ᵐ[P] fun ω ↦ fiberAvg WB P f (WB ω) := by
    filter_upwards [hG_ae] with ω hω
    simp only [gX]
    rw [Finset.sum_eq_single (WB ω)]
    · exact Set.indicator_of_mem (hG_enc hω) _
    · intro w _ hne
      exact Set.indicator_of_notMem
        (fun hmem ↦ hne (henc_inj ((hG_enc hω).symm.trans hmem)).symm) _
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hset_int : ∀ s : Set Ω, MeasurableSet[MeasurableSpace.comap WX inferInstance] s →
      P s < ∞ → ∫ ω in s, gX ω ∂P = ∫ ω in s, f ω ∂P := by
    rintro s hs _
    rw [MeasurableSpace.measurableSet_comap] at hs
    rcases hs with ⟨A, _, rfl⟩
    let U : Finset (S → Bool) := Finset.univ.filter fun w ↦ enc w ∈ A
    let s' : Set Ω := ⋃ w ∈ U, WB ⁻¹' {w}
    have hs_ae : (WX ⁻¹' A : Set Ω) =ᵐ[P] s' := by
      filter_upwards [hG_ae] with ω hω
      simp [s', U, hG_enc hω]
    rw [setIntegral_congr_set hs_ae, setIntegral_congr_set hs_ae]
    have hdisj : (U : Set (S → Bool)).PairwiseDisjoint fun w ↦ WB ⁻¹' {w} :=
      fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hmeas_fib : ∀ w ∈ U, MeasurableSet (WB ⁻¹' {w}) :=
      fun w _ ↦ hWB (measurableSet_singleton w)
    rw [integral_biUnion_finset U hmeas_fib hdisj fun w _ ↦ hgX_int.integrableOn,
      integral_biUnion_finset U hmeas_fib hdisj fun w _ ↦ hf.integrableOn]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hgX_fib : gX =ᵐ[P.restrict (WB ⁻¹' {w})] fun _ ↦ fiberAvg WB P f w := by
      refine Filter.EventuallyEq.trans (ae_restrict_of_ae hgX_ae) ?_
      filter_upwards [ae_restrict_mem (hWB (measurableSet_singleton w))] with ω hω
      rw [Set.mem_singleton_iff.mp hω]
    rw [integral_congr_ae hgX_fib, setIntegral_const, smul_eq_mul, fiberAvg]
    by_cases hw0 : P.real (WB ⁻¹' {w}) = 0
    · have hp0 : P (WB ⁻¹' {w}) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hw0).resolve_right (measure_ne_top P _)
      simp [hw0, Measure.restrict_eq_zero.mpr hp0]
    · rw [← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
  exact (ae_eq_condExp_of_forall_setIntegral_eq hmXS hf
    (fun s _ _ ↦ hgX_int.integrableOn) hset_int hgX_sm.aestronglyMeasurable).symm.trans hgX_ae

private lemma condCov_coordRestrict_ae_eq {ι Ω : Type*} {m₀ : MeasurableSpace Ω}
    {X : ι → Ω → ℝ} {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hpm : ∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1) (S : Finset ι) (i j : ι) :
    let B : ι → Ω → Bool := fun k ω ↦ decide (0 ≤ X k ω)
    let WB := coordRestrict B S
    cov[X i, X j; P | MeasurableSpace.comap (coordRestrict X S) inferInstance] =ᵐ[P]
      fun ω ↦ fiberAvg WB P (X i * X j) (WB ω) -
        fiberAvg WB P (X i) (WB ω) * fiberAvg WB P (X j) (WB ω) := by
  intro B WB
  have hmXS : MeasurableSpace.comap (coordRestrict X S) inferInstance ≤ m₀ :=
    (Measurable.coordRestrict hX S).comap_le
  have hXi : MemLp (X i) 2 P := memLp_two_of_ae_pm (hX i) (hpm i)
  have hXj : MemLp (X j) 2 P := memLp_two_of_ae_pm (hX j) (hpm j)
  filter_upwards [condCov_ae_eq_condExp_mul_sub_mul_condExp hmXS hXi hXj,
    condExp_comap_coordRestrict_ae_eq hX hpm S (hXi.integrable_mul hXj),
    condExp_comap_coordRestrict_ae_eq hX hpm S (hXi.integrable one_le_two),
    condExp_comap_coordRestrict_ae_eq hX hpm S (hXj.integrable one_le_two)] with ω h1 h2 h3 h4
  simp only [Pi.sub_apply, Pi.mul_apply] at h1
  rw [h1, h2, h3, h4]

/-- For `P`-a.e. `±1`-valued measurable coordinates `X : ι → Ω → ℝ`, the squared conditional
covariance `(cov[X i, X j; P | comap (coordRestrict X S)])^2` is `P`-integrable. -/
theorem integrable_sq_condCov_coordRestrict {ι Ω : Type*} [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hpm : ∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1) (S : Finset ι) (i j : ι) :
    Integrable
      (fun ω ↦ (cov[X i, X j; P | MeasurableSpace.comap (coordRestrict X S) inferInstance] ω) ^ 2)
      P := by
  classical
  let B : ι → Ω → Bool := fun k ω ↦ decide (0 ≤ X k ω)
  let WB := coordRestrict B S
  have hWB : Measurable WB := Measurable.coordRestrict (fun k ↦ measurable_decide_nonneg (hX k)) S
  let c : (S → Bool) → ℝ := fun w ↦
    (fiberAvg WB P (X i * X j) w - fiberAvg WB P (X i) w * fiberAvg WB P (X j) w) ^ 2
  have hc_int : Integrable (fun ω ↦ c (WB ω)) P := by
    have heq : (fun ω ↦ c (WB ω)) = fun ω ↦
        ∑ w : S → Bool, (WB ⁻¹' {w}).indicator (fun _ ↦ c w) ω := by
      ext ω; rw [Finset.sum_eq_single (WB ω)]
      · simp
      · intro w _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    exact integrable_finsetSum Finset.univ fun w _ ↦
      (integrable_const _).indicator (hWB (measurableSet_singleton w))
  exact hc_int.congr
    ((condCov_coordRestrict_ae_eq hX hpm S i j).mono fun ω hω ↦ by dsimp [c, WB]; rw [hω])

/-- **Fiberwise conditional-covariance Pinsker bridge**: for `P`-a.e. `±1`-valued measurable
coordinates `X : ι → Ω → ℝ` and any `S : Finset ι`,
`∫ (cov[X i, X j; P | σ(X_S)])^2 ∂P ≤ 2 * I_{P,ℝ}(B i; B j | B_S)` where
`B k ω = decide (0 ≤ X k ω)`. -/
theorem integral_sq_condCov_coordRestrict_le {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hpm : ∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1) (S : Finset ι) (i j : ι) :
    ∫ ω, (cov[X i, X j; P | MeasurableSpace.comap (coordRestrict X S) inferInstance] ω) ^ 2 ∂P ≤
      2 * condMutualInfoRVReal (fun ω ↦ decide (0 ≤ X i ω)) (fun ω ↦ decide (0 ≤ X j ω))
        (coordRestrict (fun k ω ↦ decide (0 ≤ X k ω)) S) P := by
  let B : ι → Ω → Bool := fun k ω ↦ decide (0 ≤ X k ω)
  let WB := coordRestrict B S
  have hB : ∀ k, Measurable (B k) := fun k ↦ measurable_decide_nonneg (hX k)
  have hWB : Measurable WB := Measurable.coordRestrict hB S
  let c : (S → Bool) → ℝ := fun w ↦
    fiberAvg WB P (X i * X j) w - fiberAvg WB P (X i) w * fiberAvg WB P (X j) w
  have hae_sq : (fun ω ↦
      (cov[X i, X j; P | MeasurableSpace.comap (coordRestrict X S) inferInstance] ω) ^ 2) =ᵐ[P]
      fun ω ↦ ∑ w : S → Bool, (WB ⁻¹' {w}).indicator (fun _ ↦ (c w) ^ 2) ω := by
    filter_upwards [condCov_coordRestrict_ae_eq hX hpm S i j] with ω hω
    rw [hω, Finset.sum_eq_single (WB ω)]
    · simp [c, WB, B]
    · intro w _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [integral_congr_ae hae_sq,
    integral_finsetSum Finset.univ fun w _ ↦
      (integrable_const _).indicator (hWB (measurableSet_singleton w)),
    condMutualInfoRVReal_eq_sum_fiberMeasure (hB i) (hB j) hWB, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [integral_indicator (hWB (measurableSet_singleton w)), setIntegral_const, smul_eq_mul]
  by_cases hw : P (WB ⁻¹' {w}) = 0
  · have hw0 : P.real (WB ⁻¹' {w}) = 0 := by simp [Measure.real, hw]
    simp [hw, hw0]
  · rw [ite_eq_left hw, ← mul_assoc, mul_comm 2 (P.real (WB ⁻¹' {w})), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    let Q : Measure Ω := (P (WB ⁻¹' {w}))⁻¹ • P.restrict (WB ⁻¹' {w})
    have : IsProbabilityMeasure Q := isProbabilityMeasure_fiberCond hw
    have hQ_ac : Q ≪ P := Measure.AbsolutelyContinuous.mk fun N _ hN ↦ by
      rw [_root_.smul_apply, smul_eq_mul,
        Measure.restrict_apply' (hWB (measurableSet_singleton w)),
        measure_mono_null Set.inter_subset_left hN, mul_zero]
    have hXiQ_pm : ∀ᵐ ω ∂Q, X i ω = 1 ∨ X i ω = -1 := hQ_ac.ae_le (hpm i)
    have hXjQ_pm : ∀ᵐ ω ∂Q, X j ω = 1 ∨ X j ω = -1 := hQ_ac.ae_le (hpm j)
    have hQ_int : ∀ g : Ω → ℝ, (∫ ω, g ω ∂Q) = fiberAvg WB P g w := fun g ↦ by
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def, fiberAvg]
    have hcovQ : c w = cov[X i, X j; Q] := by
      rw [covariance_eq_sub (memLp_two_of_ae_pm (hX i) hXiQ_pm)
        (memLp_two_of_ae_pm (hX j) hXjQ_pm), hQ_int, hQ_int, hQ_int]
    rw [hcovQ]
    exact sq_covariance_le_two_mul_toReal_mutualInfoRV (hX i) (hX j) hXiQ_pm hXjQ_pm

/-- **Sharp $\{\pm 1\}$ Covariance Pinning Lemma** (`ℓ + 1` denominator): for `P`-a.e. `±1`-valued
measurable coordinates `X : ι → Ω → ℝ` and `ℓ ≤ Fintype.card ι`, the average over `0 ≤ t ≤ ℓ`
and `|S| = t` of `∫ (∑ i, ∑ j ≠ i, (cov[X i, X j; P | σ(X_S)])^2) ∂P` is at most
`2 * |ι|^2 * log 2 / (ℓ + 1)`. -/
theorem sign_cov_pinning_le_div_add_one {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {X : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hpm : ∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1)
    {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card ι) :
    ((ℓ + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t ∈ Finset.range (ℓ + 1),
          (Nat.choose (Fintype.card ι) t : ℝ)⁻¹ *
            ∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
              ∫ ω, (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
                (cov[X i, X j; P |
                  MeasurableSpace.comap (coordRestrict X S) inferInstance] ω) ^ 2) ∂P ≤
      2 * (Fintype.card ι : ℝ) ^ 2 * Real.log 2 / ((ℓ + 1 : ℕ) : ℝ) := by
  let B : ι → Ω → Bool := fun k ω ↦ decide (0 ≤ X k ω)
  have hB : ∀ k, AEMeasurable (B k) P := fun k ↦ (measurable_decide_nonneg (hX k)).aemeasurable
  have hS_bound : ∀ S : Finset ι,
      ∫ ω, (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (cov[X i, X j; P |
          MeasurableSpace.comap (coordRestrict X S) inferInstance] ω) ^ 2) ∂P ≤
      2 * ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        condMutualInfoRVReal (B i) (B j) (coordRestrict B S) P := fun S ↦ by
    rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum (Finset.univ.erase i) fun j _ ↦
          integrable_sq_condCov_coordRestrict hX hpm S i j,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_finsetSum (Finset.univ.erase i) fun j _ ↦
        integrable_sq_condCov_coordRestrict hX hpm S i j,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ integral_sq_condCov_coordRestrict_le hX hpm S i j
  have hfactor : ∀ t : ℕ,
      (Nat.choose (Fintype.card ι) t : ℝ)⁻¹ *
        (∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
          2 * ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            condMutualInfoRVReal (B i) (B j) (coordRestrict B S) P) =
      2 * ((Nat.choose (Fintype.card ι) t : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            condMutualInfoRVReal (B i) (B j) (coordRestrict B S) P) := fun t ↦ by
    rw [← Finset.mul_sum]; ring
  have h1 := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t (_ : t ∈ Finset.range (ℓ + 1)) ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun S (_ : S ∈ (Finset.univ : Finset ι).powersetCard t) ↦ hS_bound S)
      (inv_nonneg.mpr (Nat.cast_nonneg (Nat.choose (Fintype.card ι) t))))
    (inv_nonneg.mpr (Nat.cast_nonneg (ℓ + 1)))
  simp_rw [hfactor] at h1
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((ℓ + 1 : ℕ) : ℝ)⁻¹ 2, mul_assoc] at h1
  have h2 := mul_le_mul_of_nonneg_left (entropic_pinning_bound_log_card hB hℓ) zero_le_two
  rw [Fintype.card_bool, Nat.cast_ofNat] at h2
  exact h1.trans (h2.trans_eq (by ring))

/-- **Standard $\{\pm 1\}$ Covariance Pinning Lemma** (`1 ≤ ℓ` corollary): for `1 ≤ ℓ ≤ |ι|`,
the pinned squared conditional-covariance average is bounded by `8 * |ι|^2 * log 2 / ℓ`. -/
theorem sign_cov_pinning_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {X : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hpm : ∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1)
    {ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓ : ℓ ≤ Fintype.card ι) :
    ((ℓ + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t ∈ Finset.range (ℓ + 1),
          (Nat.choose (Fintype.card ι) t : ℝ)⁻¹ *
            ∑ S ∈ (Finset.univ : Finset ι).powersetCard t,
              ∫ ω, (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
                (cov[X i, X j; P |
                  MeasurableSpace.comap (coordRestrict X S) inferInstance] ω) ^ 2) ∂P ≤
      8 * (Fintype.card ι : ℝ) ^ 2 * Real.log 2 / (ℓ : ℝ) := by
  refine (sign_cov_pinning_le_div_add_one hX hpm hℓ).trans ?_
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ₁
  have hℓ_succ_pos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
  have hnum_nn : 0 ≤ (Fintype.card ι : ℝ) ^ 2 * Real.log 2 :=
    mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num))
  rw [div_le_div_iff₀ hℓ_succ_pos hℓ_pos]
  have hle_cast : (ℓ : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ ℓ
  nlinarith

end SignPinskerAndCovPinning

/-! ### 4. standard Lean axioms Nontrivial Base and Separation Witnesses -/

section Witnesses

/-- **Independent uniform sign witness on `Bool × Bool`**: two non-degenerate (`Var = 1`)
`±1`-valued coordinates indexed by `Fin 2` with zero mutual information and zero covariance. -/
theorem exists_fin_two_indep_sign_zero_mutualInfo_cov :
    ∃ (P : Measure (Bool × Bool)) (X : Fin 2 → Bool × Bool → ℝ),
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1) ∧
      (∀ i, Var[X i; P] = 1) ∧
      mutualInfoRV (fun ω ↦ decide (0 ≤ X 0 ω)) (fun ω ↦ decide (0 ≤ X 1 ω)) P = 0 ∧
      cov[X 0, X 1; P] = 0 := by
  let μ₀ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let P : Measure (Bool × Bool) := μ₀.prod μ₀
  let X : Fin 2 → Bool × Bool → ℝ := fun i ω ↦ if i = 0 then signReal ω.1 else signReal ω.2
  have hX_meas : ∀ i, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hX_pm : ∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1 := fun i ↦
    ae_of_all _ fun ⟨a, b⟩ ↦ by fin_cases i <;> [cases a; cases b] <;> simp [X, signReal]
  have hsing_μ₀ : ∀ b : Bool, μ₀.real {b} = 2⁻¹ := fun b ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
      PMF.uniformFintype_apply, Fintype.card_bool]; norm_num
  have hsing_P : ∀ a b : Bool, P.real {(a, b)} = 4⁻¹ := fun a b ↦ by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
      ENNReal.toReal_mul, ← Measure.real, ← Measure.real, hsing_μ₀, hsing_μ₀]; norm_num
  have hdec0 : (fun ω : Bool × Bool ↦ decide (0 ≤ X 0 ω)) = Prod.fst := by
    ext ⟨a, b⟩; cases a <;> simp [X, signReal]
  have hdec1 : (fun ω : Bool × Bool ↦ decide (0 ≤ X 1 ω)) = Prod.snd := by
    ext ⟨a, b⟩; cases b <;> simp [X, signReal]
  have hindep : (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[P] Prod.snd :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr <| by
      rw [show P.map (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = P from Measure.map_id,
        ← Measure.fst, ← Measure.snd, Measure.fst_prod, Measure.snd_prod]
  have hmi : mutualInfoRV (fun ω ↦ decide (0 ≤ X 0 ω)) (fun ω ↦ decide (0 ≤ X 1 ω)) P = 0 := by
    rw [hdec0, hdec1]
    exact (mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr hindep
  have hcov : cov[X 0, X 1; P] = 0 := by
    have hsq := sq_covariance_le_two_mul_toReal_mutualInfoRV (hX_meas 0) (hX_meas 1)
      (hX_pm 0) (hX_pm 1)
    rw [hmi, ENNReal.toReal_zero, mul_zero] at hsq
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hvar : ∀ i : Fin 2, Var[X i; P] = 1 := fun i ↦ by
    have hlp : MemLp (X i) 2 P := memLp_two_of_ae_pm (hX_meas i) (hX_pm i)
    rw [← covariance_self (hX_meas i).aemeasurable, covariance_eq_sub hlp hlp]
    simp_rw [integral_fintype Integrable.of_finite]
    fin_cases i <;> simp [Fintype.sum_prod_type, smul_eq_mul, hsing_P, X, signReal] <;> norm_num
  exact ⟨P, X, inferInstance, hX_meas, hX_pm, hvar, hmi, hcov⟩

/-- **Perfectly correlated uniform sign witness on `Bool` (`X 0 = X 1`)**: unpinned (`S = ∅`)
expected off-diagonal squared conditional covariance equals `2 > 0`, whereas pinning any singleton
`S ∈ powersetCard 1` collapses all conditional covariances identically to `0`. -/
theorem exists_fin_two_corr_sign_unpinned_two_pinned_zero :
    ∃ (P : Measure Bool) (X : Fin 2 → Bool → ℝ),
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1) ∧
      X 0 = X 1 ∧
      ∫ ω, (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
        (cov[X i, X j; P |
          MeasurableSpace.comap (coordRestrict X ∅) inferInstance] ω) ^ 2) ∂P = 2 ∧
      ∀ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1, ∀ i j : Fin 2,
        cov[X i, X j; P | MeasurableSpace.comap (coordRestrict X S) inferInstance] = 0 := by
  let P : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let X : Fin 2 → Bool → ℝ := fun _ b ↦ signReal b
  have hX_meas : ∀ i, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hX_pm : ∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1 := fun _ ↦
    ae_of_all _ fun b ↦ by cases b <;> simp [X, signReal]
  have hsing_P : ∀ b : Bool, P.real {b} = 2⁻¹ := fun b ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
      PMF.uniformFintype_apply, Fintype.card_bool]; norm_num
  have hm_empty : MeasurableSpace.comap (coordRestrict X ∅) inferInstance = ⊥ := by
    rw [eq_bot_iff]; rintro s ⟨A, _, rfl⟩
    let z₀ : (∅ : Finset (Fin 2)) → ℝ := fun k ↦ False.elim (Finset.notMem_empty _ k.property)
    by_cases hz : z₀ ∈ A
    · rw [show coordRestrict X ∅ ⁻¹' A = Set.univ by
        ext b; simp [Subsingleton.elim (coordRestrict X ∅ b) z₀, hz]]
      exact @MeasurableSet.univ _ ⊥
    · rw [show coordRestrict X ∅ ⁻¹' A = ∅ by
        ext b; simp [Subsingleton.elim (coordRestrict X ∅ b) z₀, hz]]
      exact @MeasurableSet.empty _ ⊥
  have hcov_one : ∀ i j : Fin 2, cov[X i, X j; P] = 1 := fun i j ↦ by
    rw [covariance_eq_sub (memLp_two_of_ae_pm (hX_meas i) (hX_pm i))
      (memLp_two_of_ae_pm (hX_meas j) (hX_pm j))]
    simp_rw [integral_fintype Integrable.of_finite]
    simp [smul_eq_mul, hsing_P, X, signReal]; norm_num
  have hunpinned : ∫ ω, (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
      (cov[X i, X j; P |
        MeasurableSpace.comap (coordRestrict X ∅) inferInstance] ω) ^ 2) ∂P = 2 := by
    simp only [hm_empty, condCov_bot, hcov_one, one_pow]
    simp_rw [show (∑ i : Fin 2, ∑ _ ∈ Finset.univ.erase i, (1 : ℝ)) = 2 by
      norm_num [Fin.sum_univ_two]]
    rw [integral_const, probReal_univ, one_smul]
  have hpinned : ∀ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1, ∀ i j : Fin 2,
      cov[X i, X j; P | MeasurableSpace.comap (coordRestrict X S) inferInstance] = 0 := by
    intro S hS i j
    obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
    let idx : ↥S := ⟨k₀, hk₀ ▸ Finset.mem_singleton_self k₀⟩
    have hsm : StronglyMeasurable[MeasurableSpace.comap (coordRestrict X S) inferInstance]
        (X i) := by
      rw [show X i = (fun f : S → ℝ ↦ f idx) ∘ coordRestrict X S from rfl]
      exact ((measurable_pi_apply idx).comp
        (@comap_measurable _ _ inferInstance (coordRestrict X S))).stronglyMeasurable
    exact condCov_of_stronglyMeasurable_left
      (hm := (Measurable.coordRestrict hX_meas S).comap_le) hsm Integrable.of_finite
  exact ⟨P, X, inferInstance, hX_meas, hX_pm, rfl, hunpinned, hpinned⟩

end Witnesses

end InformationTheory

end
