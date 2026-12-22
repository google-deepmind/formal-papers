module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sym

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# $p$-Biased Product Measures, Influences, Russo's Formula, and Threshold Probabilities

Finite-set $p$-biased product measure theory for set families $\mathcal{F} \subseteq \mathcal{P}(X)$
on a finite ground type $X$: nontrivial upper sets, $p$-biased weights and product measures,
conditioned measures, coordinate and total influences, Russo's formula, threshold and critical
probabilities, $J$-junta families with Bayes-optimal monotone rounding, and clique-containment
families with nontrivial witnesses on `Fin 2`.

## Main declarations

- `BooleanFunction.IsNontrivialUpperSet`,
  `BooleanFunction.isNontrivialUpperSet_iff_nonempty_ne_univ`
- `BooleanFunction.pBiasedWeight`, `BooleanFunction.pBiasedMeasure`,
  `BooleanFunction.sum_pBiasedWeight_eq_one`, `BooleanFunction.principalUpper`,
  `BooleanFunction.pBiasedMeasure_principalUpper`, `BooleanFunction.pBiasedMeasure_disjoint_from`,
  `BooleanFunction.hittingFamily`, `BooleanFunction.pBiasedMeasure_hittingFamily`,
  `BooleanFunction.pBiasedMeasure_prod_hitting`, `BooleanFunction.continuous_pBiasedMeasure`
- `BooleanFunction.pBiasedCondMeasure`, `BooleanFunction.pBiasedCondMeasure_mul_pow`,
  `BooleanFunction.pBiasedCondMeasure_eq_div`, `BooleanFunction.pBiasedCondMeasure_principalUpper`
- `BooleanFunction.pBiasedCoordInf`, `BooleanFunction.pBiasedTotalInf`,
  `BooleanFunction.hasDerivAt_pBiasedMeasure`, `BooleanFunction.monotoneOn_pBiasedMeasure`,
  `BooleanFunction.pBiasedTotalInf_pos_of_isNontrivialUpperSet`,
  `BooleanFunction.strictMonoOn_pBiasedMeasure`
- `BooleanFunction.thresholdProb`, `BooleanFunction.criticalProb`,
  `BooleanFunction.pBiasedMeasure_thresholdProb`, `BooleanFunction.thresholdProb_strictMono_alpha`,
  `BooleanFunction.thresholdProb_principalUpper`, `BooleanFunction.thresholdProb_hittingFamily`,
  `BooleanFunction.criticalProb_principalUpper`, `BooleanFunction.criticalProb_dictator`,
  `BooleanFunction.criticalProb_hittingFamily`
- `BooleanFunction.FamilyDependsOnlyOn`, `BooleanFunction.fiberProb`,
  `BooleanFunction.monotoneJuntaRound`, `BooleanFunction.familyDependsOnlyOn_monotoneJuntaRound`,
  `BooleanFunction.isUpperSet_monotoneJuntaRound`,
  `BooleanFunction.pBiasedMeasure_symmDiff_monotoneJuntaRound_le`
- `BooleanFunction.GraphEdge`, `BooleanFunction.cliqueEdges`, `BooleanFunction.card_cliqueEdges`,
  `BooleanFunction.cliqueFamily`, `BooleanFunction.isNontrivialUpperSet_cliqueFamily`,
  `BooleanFunction.pBiasedMeasure_cliqueFamily_eq_of_card_eq`,
  `BooleanFunction.thresholdProb_cliqueFamily_eq_of_card_eq`,
  `BooleanFunction.criticalProb_cliqueFamily_eq_of_card_eq`

## References

* Jinyoung Park, Huy Tuan Pham, *A Proof of the Kahn-Kalai Conjecture*, arXiv:2203.17207 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

/-! ### Nontrivial Upper Sets -/

section NontrivialUpperSet
variable {X : Type*} [Fintype X] {ℱ : Set (Finset X)}

/-- Upward-closed family $\mathcal{F} \subseteq \mathcal{P}(X)$ with $\emptyset \notin \mathcal{F}$
and `Finset.univ` $\in \mathcal{F}$. -/
def IsNontrivialUpperSet (ℱ : Set (Finset X)) : Prop := IsUpperSet ℱ ∧ ∅ ∉ ℱ ∧ Finset.univ ∈ ℱ

/-- Definitional characterization of `BooleanFunction.IsNontrivialUpperSet`. -/
lemma isNontrivialUpperSet_def (ℱ : Set (Finset X)) :
    IsNontrivialUpperSet ℱ ↔ IsUpperSet ℱ ∧ ∅ ∉ ℱ ∧ Finset.univ ∈ ℱ := Iff.rfl

/-- Simp characterization of `BooleanFunction.IsNontrivialUpperSet`. -/
@[simp, grind =] lemma isNontrivialUpperSet_iff (ℱ : Set (Finset X)) :
    IsNontrivialUpperSet ℱ ↔ IsUpperSet ℱ ∧ ∅ ∉ ℱ ∧ Finset.univ ∈ ℱ := Iff.rfl

/-- Every nontrivial upper set is an upper set. -/
lemma IsNontrivialUpperSet.isUpperSet (h : IsNontrivialUpperSet ℱ) : IsUpperSet ℱ := h.1

/-- The empty set does not belong to a nontrivial upper set. -/
lemma IsNontrivialUpperSet.empty_notMem (h : IsNontrivialUpperSet ℱ) : ∅ ∉ ℱ := h.2.1

/-- The full ground set `Finset.univ` belongs to every nontrivial upper set. -/
lemma IsNontrivialUpperSet.univ_mem (h : IsNontrivialUpperSet ℱ) : Finset.univ ∈ ℱ := h.2.2

/-- Every nontrivial upper set is nonempty. -/
lemma IsNontrivialUpperSet.nonempty (h : IsNontrivialUpperSet ℱ) : ℱ.Nonempty := ⟨_, h.univ_mem⟩

/-- No nontrivial upper set equals `Set.univ`. -/
lemma IsNontrivialUpperSet.ne_univ (h : IsNontrivialUpperSet ℱ) : ℱ ≠ Set.univ :=
  fun hEq ↦ h.empty_notMem (hEq ▸ Set.mem_univ ∅)

/-- An upper set is nontrivial if and only if it is nonempty and proper. -/
lemma isNontrivialUpperSet_iff_nonempty_ne_univ (ℱ : Set (Finset X)) :
    IsNontrivialUpperSet ℱ ↔ IsUpperSet ℱ ∧ ℱ.Nonempty ∧ ℱ ≠ Set.univ := by
  refine ⟨fun h ↦ ⟨h.isUpperSet, h.nonempty, h.ne_univ⟩, fun ⟨hUp, ⟨A, hA⟩, hNe⟩ ↦ ?_⟩
  refine ⟨hUp, fun hE ↦ hNe ?_, hUp (Finset.subset_univ A) hA⟩
  ext B; exact ⟨fun _ ↦ Set.mem_univ B, fun _ ↦ hUp (Finset.empty_subset B) hE⟩

/-- The ground type of a nontrivial upper set is nonempty. -/
lemma IsNontrivialUpperSet.nonempty_type (h : IsNontrivialUpperSet ℱ) : Nonempty X := by
  by_contra hE; rw [not_nonempty_iff] at hE
  exact h.empty_notMem ((Finset.univ_eq_empty_iff.mpr hE) ▸ h.univ_mem)

/-- The ground type of a nontrivial upper set has positive cardinality. -/
lemma IsNontrivialUpperSet.card_pos (h : IsNontrivialUpperSet ℱ) : 0 < Fintype.card X :=
  Fintype.card_pos_iff.mpr h.nonempty_type
end NontrivialUpperSet

/-! ### $p$-Biased Product Measure on `Finset X` -/

section CoordWeightHelpers
variable {X : Type*} [DecidableEq X]

private def coordWeight (p : ℝ) (S A : Finset X) : ℝ := ∏ x ∈ S, if x ∈ A then p else 1 - p

private lemma coordWeight_congr_inter {p : ℝ} {S A B : Finset X} (h : A ∩ S = B ∩ S) :
    coordWeight p S A = coordWeight p S B :=
  Finset.prod_congr rfl fun x hx ↦ by
    simp [show x ∈ A ↔ x ∈ B by simpa [Finset.mem_inter, hx] using Finset.ext_iff.mp h x]

private lemma coordWeight_eq_pow {p : ℝ} {S A : Finset X} (hAS : A ⊆ S) :
    coordWeight p S A = p ^ A.card * (1 - p) ^ (S.card - A.card) := by
  rw [coordWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    show S.filter (· ∈ A) = A by ext x; simpa using fun hx ↦ hAS hx,
    show S.filter (· ∉ A) = S \ A by ext x; simp [Finset.mem_sdiff],
    Finset.card_sdiff, Finset.inter_eq_left.mpr hAS]

private lemma sum_coordWeight_powerset (p : ℝ) (S : Finset X) :
    ∑ A ∈ S.powerset, coordWeight p S A = 1 := by
  have h := Finset.prod_add (fun _ : X ↦ p) (fun _ : X ↦ 1 - p) S
  rw [show (∏ _x ∈ S, (p + (1 - p))) = 1 by simp] at h; rw [h]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAS := Finset.mem_powerset.mp hA
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hAS,
    coordWeight_eq_pow hAS]

private lemma coordWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (S A : Finset X) :
    0 ≤ coordWeight p S A :=
  Finset.prod_nonneg fun _ _ ↦ by split_ifs; exacts [hp.1, by linarith [hp.2]]
end CoordWeightHelpers

section ProductMeasure
variable {X : Type*} [Fintype X]

/-- The $p$-biased product weight $w_p(A) := p^{|A|}(1 - p)^{|X| - |A|}$ of $A \subseteq X$. -/
def pBiasedWeight (p : ℝ) (A : Finset X) : ℝ := p ^ A.card * (1 - p) ^ (Fintype.card X - A.card)

/-- Definitional unfolding of `BooleanFunction.pBiasedWeight`. -/
lemma pBiasedWeight_def (p : ℝ) (A : Finset X) :
    pBiasedWeight p A = p ^ A.card * (1 - p) ^ (Fintype.card X - A.card) := rfl

/-- The $p$-biased product measure $\mu_p(\mathcal{F}) := \sum_{A \in \mathcal{F}} w_p(A)$. -/
def pBiasedMeasure (p : ℝ) (ℱ : Set (Finset X)) : ℝ :=
  by classical exact ∑ A : Finset X, if A ∈ ℱ then pBiasedWeight p A else 0

/-- Definitional unfolding of `BooleanFunction.pBiasedMeasure` using any decidable membership
instance on $\mathcal{F}$. -/
lemma pBiasedMeasure_def (p : ℝ) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    pBiasedMeasure p ℱ = ∑ A : Finset X, if A ∈ ℱ then pBiasedWeight p A else 0 := by
  simp only [pBiasedMeasure]
  exact Finset.sum_congr rfl fun A _ ↦ by by_cases hA : A ∈ ℱ <;> simp [hA]

private lemma pBiasedWeight_eq_coordWeight [DecidableEq X] (p : ℝ) (A : Finset X) :
    pBiasedWeight p A = coordWeight p Finset.univ A := by
  rw [coordWeight_eq_pow (Finset.subset_univ A), Finset.card_univ, pBiasedWeight_def]

private lemma union_inter_of_subset_compl [DecidableEq X] {S A₁ A₂ : Finset X}
    (h1 : A₁ ⊆ S) (h2 : A₂ ⊆ Sᶜ) : (A₁ ∪ A₂) ∩ S = A₁ ∧ (A₁ ∪ A₂) ∩ Sᶜ = A₂ := by
  constructor <;> ext x <;> simp only [Finset.mem_inter, Finset.mem_union]
  · exact ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_right fun hx2 ↦ (Finset.mem_compl.mp (h2 hx2)) hxS,
      fun hx1 ↦ ⟨Or.inl hx1, h1 hx1⟩⟩
  · exact ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_left fun hx1 ↦ (Finset.mem_compl.mp hxS) (h1 hx1),
      fun hx2 ↦ ⟨Or.inr hx2, h2 hx2⟩⟩

private lemma sum_finset_split [DecidableEq X] (S : Finset X) (g : Finset X → ℝ) :
    ∑ A : Finset X, g A = ∑ A₁ ∈ S.powerset, ∑ A₂ ∈ Sᶜ.powerset, g (A₁ ∪ A₂) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_nbij (fun q ↦ q.1 ∪ q.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro q₁ hq₁ q₂ hq₂ hEq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hq₁ hq₂
    have hA := union_inter_of_subset_compl hq₁.1 hq₁.2
    have hB := union_inter_of_subset_compl hq₂.1 hq₂.2
    ext x
    · have h := congrArg (· ∩ S) hEq; rw [hA.1, hB.1] at h; exact Finset.ext_iff.mp h x
    · have h := congrArg (· ∩ Sᶜ) hEq; rw [hA.2, hB.2] at h; exact Finset.ext_iff.mp h x
  · intro A _; exact ⟨(A ∩ S, A ∩ Sᶜ), by simp, by ext x; by_cases hx : x ∈ S <;> simp⟩

private lemma pBiasedMeasure_split [DecidableEq X] (p : ℝ) (S : Finset X) (ℱ : Set (Finset X))
    [DecidablePred (· ∈ ℱ)] :
    pBiasedMeasure p ℱ = ∑ A₁ ∈ S.powerset, coordWeight p S A₁ *
      ∑ A₂ ∈ Sᶜ.powerset, if A₁ ∪ A₂ ∈ ℱ then coordWeight p Sᶜ A₂ else 0 := by
  rw [pBiasedMeasure_def, sum_finset_split S]
  refine Finset.sum_congr rfl fun A₁ hA₁ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A₂ hA₂ ↦ ?_
  have h1 := Finset.mem_powerset.mp hA₁; have h2 := Finset.mem_powerset.mp hA₂
  have hU := union_inter_of_subset_compl h1 h2
  have hW : pBiasedWeight p (A₁ ∪ A₂) = coordWeight p S A₁ * coordWeight p Sᶜ A₂ := by
    rw [pBiasedWeight_eq_coordWeight, show coordWeight p Finset.univ (A₁ ∪ A₂) =
        coordWeight p S (A₁ ∪ A₂) * coordWeight p Sᶜ (A₁ ∪ A₂) by
      simp only [coordWeight]; rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl],
      coordWeight_congr_inter (hU.1.trans (Finset.inter_eq_left.mpr h1).symm),
      coordWeight_congr_inter (hU.2.trans (Finset.inter_eq_left.mpr h2).symm)]
  by_cases hMem : A₁ ∪ A₂ ∈ ℱ <;> simp [hMem, hW]

private lemma pBiasedMeasure_split_single [DecidableEq X] (p : ℝ) {S T : Finset X}
    (hTS : T ⊆ S) {ℱ : Set (Finset X)} [DecidablePred (· ∈ ℱ)]
    (hℱ : ∀ A : Finset X, A ∈ ℱ → A ∩ S = T) :
    pBiasedMeasure p ℱ = coordWeight p S T *
      ∑ A₂ ∈ Sᶜ.powerset, if T ∪ A₂ ∈ ℱ then coordWeight p Sᶜ A₂ else 0 := by
  rw [pBiasedMeasure_split p S ℱ, Finset.sum_eq_single T]
  · intro A₁ hA₁ hNe
    rw [Finset.sum_eq_zero fun A₂ hA₂ ↦ by
      have hNot : A₁ ∪ A₂ ∉ ℱ := fun hM ↦ hNe <| (union_inter_of_subset_compl
        (Finset.mem_powerset.mp hA₁) (Finset.mem_powerset.mp hA₂)).1.symm.trans (hℱ _ hM)
      simp [hNot], mul_zero]
  · exact fun hAbs ↦ absurd (Finset.mem_powerset.mpr hTS) hAbs

private lemma pBiasedMeasure_split_indep [DecidableEq X] (p : ℝ) (S : Finset X) (ℱ : Set (Finset X))
    (P : Finset X → Prop) [DecidablePred P]
    (hP : ∀ A₁ ∈ S.powerset, ∀ A₂ ∈ Sᶜ.powerset, A₁ ∪ A₂ ∈ ℱ ↔ P A₂) :
    pBiasedMeasure p ℱ = ∑ A₂ ∈ Sᶜ.powerset, if P A₂ then coordWeight p Sᶜ A₂ else 0 := by
  classical
  rw [pBiasedMeasure_split p S ℱ, show (∑ A₁ ∈ S.powerset, coordWeight p S A₁ *
        ∑ A₂ ∈ Sᶜ.powerset, if A₁ ∪ A₂ ∈ ℱ then coordWeight p Sᶜ A₂ else 0) =
      (∑ A₁ ∈ S.powerset, coordWeight p S A₁) *
        ∑ A₂ ∈ Sᶜ.powerset, if P A₂ then coordWeight p Sᶜ A₂ else 0 by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun A₁ hA₁ ↦ congrArg _ <|
        Finset.sum_congr rfl fun A₂ hA₂ ↦ if_congr (hP A₁ hA₁ A₂ hA₂) rfl rfl,
    sum_coordWeight_powerset, one_mul]

private lemma pBiasedMeasure_eq_coordWeight_of_iff [DecidableEq X] (p : ℝ) {S T : Finset X}
    (hTS : T ⊆ S) {ℱ : Set (Finset X)} (hℱ : ∀ A, A ∈ ℱ ↔ A ∩ S = T) :
    pBiasedMeasure p ℱ = coordWeight p S T := by
  classical
  rw [pBiasedMeasure_split_single p hTS (fun _ hA ↦ (hℱ _).mp hA),
    show (∑ A₂ ∈ Sᶜ.powerset, if T ∪ A₂ ∈ ℱ then coordWeight p Sᶜ A₂ else 0) =
      ∑ A₂ ∈ Sᶜ.powerset, coordWeight p Sᶜ A₂ from Finset.sum_congr rfl fun A₂ hA₂ ↦ by
        simp [(hℱ _).mpr (union_inter_of_subset_compl hTS (Finset.mem_powerset.mp hA₂)).1],
    sum_coordWeight_powerset, mul_one]

/-- Every $p$-biased product weight is nonnegative when $p \in [0, 1]$. -/
lemma pBiasedWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (A : Finset X) :
    0 ≤ pBiasedWeight p A := mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)

/-- Every $p$-biased product weight is strictly positive when $p \in (0, 1)$. -/
lemma pBiasedWeight_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (A : Finset X) :
    0 < pBiasedWeight p A := mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.mpr hp.2) _)

/-- The $p$-biased weights sum to $1$ over all $A \subseteq X$ for every real $p \in \mathbb{R}$. -/
theorem sum_pBiasedWeight_eq_one (p : ℝ) : ∑ A : Finset X, pBiasedWeight p A = 1 := by
  classical
  rw [show (∑ A : Finset X, pBiasedWeight p A) =
      ∑ A ∈ (Finset.univ : Finset X).powerset, coordWeight p Finset.univ A by
    rw [Finset.powerset_univ]
    exact Finset.sum_congr rfl fun A _ ↦ pBiasedWeight_eq_coordWeight p A]
  exact sum_coordWeight_powerset p Finset.univ

/-- The $p$-biased measure of the empty family is $0$. -/
@[simp, grind =] lemma pBiasedMeasure_empty (p : ℝ) :
    pBiasedMeasure p (∅ : Set (Finset X)) = 0 := by classical simp [pBiasedMeasure_def]

/-- The $p$-biased measure of the full family `Set.univ` is $1$. -/
@[simp, grind =] lemma pBiasedMeasure_univ (p : ℝ) :
    pBiasedMeasure p (Set.univ : Set (Finset X)) = 1 := by
  classical simp [pBiasedMeasure_def, sum_pBiasedWeight_eq_one]

/-- The $p$-biased measure of a singleton family `{A}` is the weight $w_p(A)$. -/
@[simp, grind =] lemma pBiasedMeasure_singleton (p : ℝ) (A : Finset X) :
    pBiasedMeasure p ({A} : Set (Finset X)) = pBiasedWeight p A := by
  classical simp [pBiasedMeasure_def]

/-- At $p = 0$, the $p$-biased measure is the indicator of $\emptyset \in \mathcal{F}$. -/
@[simp, grind =] lemma pBiasedMeasure_zero (ℱ : Set (Finset X)) [Decidable (∅ ∈ ℱ)] :
    pBiasedMeasure (0 : ℝ) ℱ = if ∅ ∈ ℱ then 1 else 0 := by
  classical
  rw [pBiasedMeasure_def, Finset.sum_eq_single ∅]
  · simp [pBiasedWeight_def]
  · intro A _ hA
    have hNe := Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hA)
    simp [pBiasedWeight_def, zero_pow hNe]
  · exact fun hAbs ↦ absurd (Finset.mem_univ ∅) hAbs

/-- At $p = 1$, the $p$-biased measure is the indicator of `Finset.univ` $\in \mathcal{F}$. -/
@[simp, grind =] lemma pBiasedMeasure_one (ℱ : Set (Finset X)) [Decidable (Finset.univ ∈ ℱ)] :
    pBiasedMeasure (1 : ℝ) ℱ = if Finset.univ ∈ ℱ then 1 else 0 := by
  classical
  rw [pBiasedMeasure_def, Finset.sum_eq_single Finset.univ]
  · simp [pBiasedWeight_def]
  · intro A _ hA
    have hLt : A.card < Fintype.card X := by
      simpa using Finset.card_lt_card ((Finset.subset_univ A).ssubset_of_ne hA)
    simp [pBiasedWeight_def, zero_pow (Nat.sub_ne_zero_of_lt hLt)]
  · exact fun hAbs ↦ absurd (Finset.mem_univ Finset.univ) hAbs

/-- At $p = 1/2$, $\mu_{1/2}(\mathcal{F})$ equals the uniform density $|\mathcal{F}| / 2^{|X|}$. -/
lemma pBiasedMeasure_half (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    pBiasedMeasure (1 / 2 : ℝ) ℱ =
      ((Finset.univ.filter (· ∈ ℱ)).card : ℝ) / 2 ^ Fintype.card X := by
  rw [pBiasedMeasure_def, ← Finset.sum_filter,
    Finset.sum_congr rfl fun A _ ↦ show pBiasedWeight (1 / 2 : ℝ) A = (2 ^ Fintype.card X : ℝ)⁻¹ by
      rw [pBiasedWeight_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
        Nat.add_sub_of_le (Finset.card_le_univ A), one_div, inv_pow]]
  simp [div_eq_mul_inv]

/-- The $p$-biased measure is nonnegative whenever $p \in [0, 1]$. -/
lemma pBiasedMeasure_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ℱ : Set (Finset X)) :
    0 ≤ pBiasedMeasure p ℱ := by
  classical
  rw [pBiasedMeasure_def]
  exact Finset.sum_nonneg fun A _ ↦ by split_ifs; exacts [pBiasedWeight_nonneg hp A, le_rfl]

/-- For $p \in [0, 1]$, the $p$-biased measure is monotone in the set family. -/
lemma pBiasedMeasure_mono {p : ℝ} (hp : p ∈ Set.Icc 0 1) {ℱ 𝒢 : Set (Finset X)} (h : ℱ ⊆ 𝒢) :
    pBiasedMeasure p ℱ ≤ pBiasedMeasure p 𝒢 := by
  classical
  rw [pBiasedMeasure_def, pBiasedMeasure_def]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  by_cases hA : A ∈ ℱ
  · simp [hA, h hA]
  · simp only [hA, ↓reduceIte]; split_ifs; exacts [pBiasedWeight_nonneg hp A, le_rfl]

/-- The $p$-biased measure is at most $1$ whenever $p \in [0, 1]$. -/
lemma pBiasedMeasure_le_one {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ℱ : Set (Finset X)) :
    pBiasedMeasure p ℱ ≤ 1 := by simpa using pBiasedMeasure_mono hp (Set.subset_univ ℱ)

/-- For $p \in [0, 1]$, removing a family $\mathcal{G}$ does not increase the $p$-biased
measure. -/
lemma pBiasedMeasure_diff_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ℱ 𝒢 : Set (Finset X)) :
    pBiasedMeasure p (ℱ \ 𝒢) ≤ pBiasedMeasure p ℱ := pBiasedMeasure_mono hp Set.sdiff_subset

/-- Complement rule for the $p$-biased measure: $\mu_p(\mathcal{F}^c) = 1 - \mu_p(\mathcal{F})$. -/
lemma pBiasedMeasure_compl (p : ℝ) (ℱ : Set (Finset X)) :
    pBiasedMeasure p ℱᶜ = 1 - pBiasedMeasure p ℱ := by
  classical
  rw [pBiasedMeasure_def, pBiasedMeasure_def, eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
    ← sum_pBiasedWeight_eq_one (X := X) p]
  exact Finset.sum_congr rfl fun A _ ↦ by by_cases hA : A ∈ ℱ <;> simp [hA]

/-- Inclusion-exclusion identity for two families under $\mu_p$. -/
lemma pBiasedMeasure_union_add_inter (p : ℝ) (ℱ 𝒢 : Set (Finset X)) :
    pBiasedMeasure p (ℱ ∪ 𝒢) + pBiasedMeasure p (ℱ ∩ 𝒢) =
      pBiasedMeasure p ℱ + pBiasedMeasure p 𝒢 := by
  classical
  simp only [pBiasedMeasure_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hF : A ∈ ℱ <;> by_cases hG : A ∈ 𝒢 <;> simp [hF, hG]

/-- Finite subadditivity (binary union bound) of $\mu_p$ for $p \in [0, 1]$. -/
lemma pBiasedMeasure_union_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ℱ 𝒢 : Set (Finset X)) :
    pBiasedMeasure p (ℱ ∪ 𝒢) ≤ pBiasedMeasure p ℱ + pBiasedMeasure p 𝒢 := by
  linarith [pBiasedMeasure_union_add_inter p ℱ 𝒢, pBiasedMeasure_nonneg hp (ℱ ∩ 𝒢)]

/-- Finite subadditivity (indexed union bound) of $\mu_p$ for $p \in [0, 1]$. -/
lemma pBiasedMeasure_biUnion_le {β : Type*} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (𝒢 : Finset β)
    (f : β → Set (Finset X)) :
    pBiasedMeasure p (⋃ i ∈ 𝒢, f i) ≤ ∑ i ∈ 𝒢, pBiasedMeasure p (f i) := by
  classical
  induction 𝒢 using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, show (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i by
      ext A; simp [Finset.mem_insert]]
    exact (pBiasedMeasure_union_le hp _ _).trans (add_le_add_right ih _)

/-- The principal upper set $\{A \subseteq X \mid S \subseteq A\}$ generated by $S \subseteq X$. -/
def principalUpper {Y : Type*} (S : Finset Y) : Set (Finset Y) := {A | S ⊆ A}

/-- Definitional unfolding of `BooleanFunction.principalUpper`. -/
lemma principalUpper_def {Y : Type*} (S : Finset Y) : principalUpper S = {A | S ⊆ A} := rfl

/-- Membership characterization for `BooleanFunction.principalUpper`. -/
@[simp, grind =] lemma mem_principalUpper_iff {Y : Type*} {S A : Finset Y} :
    A ∈ principalUpper S ↔ S ⊆ A := Iff.rfl

/-- Every principal upper set is upward closed. -/
lemma isUpperSet_principalUpper {Y : Type*} (S : Finset Y) : IsUpperSet (principalUpper S) :=
  fun _ _ hSub hA ↦ hA.trans hSub

/-- The principal upper set generated by a nonempty finset $S$ is a nontrivial upper set. -/
lemma isNontrivialUpperSet_principalUpper {S : Finset X} (hS : S.Nonempty) :
    IsNontrivialUpperSet (principalUpper S) :=
  ⟨isUpperSet_principalUpper S, by simp [Finset.subset_empty, hS.ne_empty], Finset.subset_univ S⟩

/-- Exact $p$-biased measure of a principal upper set: $\mu_p(\mathcal{U}_S) = p^{|S|}$. -/
theorem pBiasedMeasure_principalUpper (p : ℝ) (S : Finset X) :
    pBiasedMeasure p (principalUpper S) = p ^ S.card := by
  classical
  rw [pBiasedMeasure_eq_coordWeight_of_iff p subset_rfl (fun _ ↦ Finset.inter_eq_right.symm),
    coordWeight_eq_pow subset_rfl]; simp

/-- Exact $p$-biased measure of disjointness from $S$: $\mu_p(\{A \mid \mathrm{Disjoint}\ A\ S\})
= (1 - p)^{|S|}$. -/
theorem pBiasedMeasure_disjoint_from (p : ℝ) (S : Finset X) :
    pBiasedMeasure p {A : Finset X | Disjoint A S} = (1 - p) ^ S.card := by
  classical
  rw [pBiasedMeasure_eq_coordWeight_of_iff p (Finset.empty_subset S)
    (fun _ ↦ by simp [Finset.disjoint_iff_inter_eq_empty]),
    coordWeight_eq_pow (Finset.empty_subset S)]; simp

/-- The hitting family $\{A \subseteq X \mid \exists x \in T,\, x \in A\}$ meeting $T$. -/
def hittingFamily {Y : Type*} (T : Finset Y) : Set (Finset Y) := {A | ∃ x ∈ T, x ∈ A}

/-- Definitional unfolding of `BooleanFunction.hittingFamily`. -/
lemma hittingFamily_def {Y : Type*} (T : Finset Y) : hittingFamily T = {A | ∃ x ∈ T, x ∈ A} := rfl

/-- Membership characterization for `BooleanFunction.hittingFamily`. -/
@[simp, grind =] lemma mem_hittingFamily_iff {Y : Type*} {T A : Finset Y} :
    A ∈ hittingFamily T ↔ ∃ x ∈ T, x ∈ A := Iff.rfl

/-- Every hitting family is upward closed. -/
lemma isUpperSet_hittingFamily {Y : Type*} (T : Finset Y) : IsUpperSet (hittingFamily T) :=
  fun _ _ hSub ⟨x, hxT, hxA⟩ ↦ ⟨x, hxT, hSub hxA⟩

/-- The hitting family of a nonempty finset $T$ is a nontrivial upper set. -/
lemma isNontrivialUpperSet_hittingFamily {T : Finset X} (hT : T.Nonempty) :
    IsNontrivialUpperSet (hittingFamily T) := by
  obtain ⟨x, hx⟩ := hT; exact ⟨isUpperSet_hittingFamily T, by simp, ⟨x, hx, Finset.mem_univ x⟩⟩

/-- Exact $p$-biased measure of a hitting family: $\mu_p(\mathcal{H}_T) = 1 - (1 - p)^{|T|}$. -/
theorem pBiasedMeasure_hittingFamily (p : ℝ) (T : Finset X) :
    pBiasedMeasure p (hittingFamily T) = 1 - (1 - p) ^ T.card := by
  rw [show hittingFamily T = {A : Finset X | Disjoint A T}ᶜ by ext A; simp [Finset.disjoint_right],
    pBiasedMeasure_compl, pBiasedMeasure_disjoint_from]

/-- Exact $p$-biased measure of hitting every fiber in $X \times Y$:
$\mu_p(\{A \mid \forall x,\, \exists y,\, (x, y) \in A\}) = (1 - (1 - p)^{|Y|})^{|X|}$. -/
theorem pBiasedMeasure_prod_hitting {Y : Type*} [Fintype Y] (p : ℝ) :
    pBiasedMeasure p {A : Finset (X × Y) | ∀ x : X, ∃ y : Y, (x, y) ∈ A} =
      (1 - (1 - p) ^ Fintype.card Y) ^ Fintype.card X := by
  classical
  let e : Finset (X × Y) ≃ (X → Finset Y) :=
    ⟨fun A x ↦ Finset.univ.filter (fun y ↦ (x, y) ∈ A),
     fun f ↦ Finset.univ.filter (fun q : X × Y ↦ q.2 ∈ f q.1),
     fun A ↦ by ext ⟨x, y⟩; simp, fun f ↦ by ext x y; simp⟩
  let g : X → Finset Y → ℝ := fun _ B ↦
    if B ∈ hittingFamily (Finset.univ : Finset Y) then pBiasedWeight p B else 0
  have hW : ∀ A : Finset (X × Y), pBiasedWeight p A = ∏ x : X, pBiasedWeight p (e A x) := fun A ↦ by
    rw [pBiasedWeight_eq_coordWeight, show (∏ x : X, pBiasedWeight p (e A x)) =
        ∏ x : X, ∏ y : Y, if (x, y) ∈ A then p else 1 - p from Finset.prod_congr rfl fun x _ ↦ by
          rw [pBiasedWeight_eq_coordWeight]; exact Finset.prod_congr rfl fun y _ ↦ by simp [e],
      ← Fintype.prod_prod_type']; rfl
  rw [pBiasedMeasure_def, show (∑ A : Finset (X × Y),
        if A ∈ {A : Finset (X × Y) | ∀ x : X, ∃ y : Y, (x, y) ∈ A} then pBiasedWeight p A else 0) =
      ∑ f : X → Finset Y, ∏ x : X, g x (f x) from Fintype.sum_equiv e _ _ fun A ↦ by
        rw [hW A]
        by_cases hA : A ∈ {A : Finset (X × Y) | ∀ x : X, ∃ y : Y, (x, y) ∈ A}
        · simp only [hA, ↓reduceIte]; refine Finset.prod_congr rfl fun x _ ↦ ?_
          obtain ⟨y, hy⟩ := hA x
          have hx : e A x ∈ hittingFamily (Finset.univ : Finset Y) := ⟨y, by simp, by simp [e, hy]⟩
          simp only [g, hx, ↓reduceIte]
        · simp only [hA, ↓reduceIte]; simp only [Set.mem_ofPred_eq, not_forall, not_exists] at hA
          obtain ⟨x₀, hx₀⟩ := hA
          have hxNot : e A x₀ ∉ hittingFamily (Finset.univ : Finset Y) := by simp [e, hx₀]
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp only [g, hxNot, ↓reduceIte]),
    ← Fintype.prod_sum g]
  have hEach : ∀ x : X, ∑ B : Finset Y, g x B = 1 - (1 - p) ^ Fintype.card Y := fun _ ↦ by
    simpa [g, Finset.card_univ] using
      (pBiasedMeasure_def p (hittingFamily (Finset.univ : Finset Y))).symm.trans
        (pBiasedMeasure_hittingFamily p (Finset.univ : Finset Y))
  simp [hEach]

/-- The $p$-biased measure $p \mapsto \mu_p(\mathcal{F})$ is continuous on $\mathbb{R}$. -/
theorem continuous_pBiasedMeasure (ℱ : Set (Finset X)) :
    Continuous (fun p ↦ pBiasedMeasure p ℱ) := by
  classical
  rw [show (fun p ↦ pBiasedMeasure p ℱ) =
      fun p ↦ ∑ A : Finset X, if A ∈ ℱ then pBiasedWeight p A else 0 from
    funext fun p ↦ pBiasedMeasure_def p ℱ]
  refine continuous_finsetSum Finset.univ fun A _ ↦ ?_
  by_cases hA : A ∈ ℱ
  · simp only [hA, ↓reduceIte, pBiasedWeight_def]
    exact (continuous_pow _).mul ((continuous_const.sub continuous_id).pow _)
  · simp only [hA, ↓reduceIte]; exact continuous_const
end ProductMeasure

/-! ### Conditioned $p$-Biased Measure -/

section ConditionedMeasure
variable {X : Type*} [Fintype X]

/-- The conditioned $p$-biased measure $\mu_p(\mathcal{F} \mid B) :=
\mu_p(\{A \subseteq X \mid A \cup B \in \mathcal{F}\})$. -/
def pBiasedCondMeasure (p : ℝ) (ℱ : Set (Finset X)) (B : Finset X) : ℝ :=
  by classical exact pBiasedMeasure p {A : Finset X | A ∪ B ∈ ℱ}

/-- Definitional unfolding of `BooleanFunction.pBiasedCondMeasure`. -/
lemma pBiasedCondMeasure_def [DecidableEq X] (p : ℝ) (ℱ : Set (Finset X)) (B : Finset X) :
    pBiasedCondMeasure p ℱ B = pBiasedMeasure p {A : Finset X | A ∪ B ∈ ℱ} := by
  simp only [pBiasedCondMeasure]; convert rfl

/-- Conditioning on the empty set leaves the $p$-biased measure unchanged. -/
@[simp, grind =] lemma pBiasedCondMeasure_empty (p : ℝ) (ℱ : Set (Finset X)) :
    pBiasedCondMeasure p ℱ ∅ = pBiasedMeasure p ℱ := by
  classical
  rw [pBiasedCondMeasure_def]; simp

/-- Every conditioned $p$-biased measure is nonnegative when $p \in [0, 1]$. -/
lemma pBiasedCondMeasure_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ℱ : Set (Finset X))
    (B : Finset X) : 0 ≤ pBiasedCondMeasure p ℱ B := by classical exact pBiasedMeasure_nonneg hp _

/-- Every conditioned $p$-biased measure is at most $1$ when $p \in [0, 1]$. -/
lemma pBiasedCondMeasure_le_one {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ℱ : Set (Finset X))
    (B : Finset X) : pBiasedCondMeasure p ℱ B ≤ 1 := by classical exact pBiasedMeasure_le_one hp _

/-- For an upper set $\mathcal{F}$ containing $B$, $\mu_p(\mathcal{F} \mid B) = 1$. -/
lemma pBiasedCondMeasure_eq_one_of_mem {p : ℝ} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {B : Finset X} (hB : B ∈ ℱ) : pBiasedCondMeasure p ℱ B = 1 := by
  classical
  rw [pBiasedCondMeasure_def, show {A : Finset X | A ∪ B ∈ ℱ} = Set.univ from
    Set.eq_univ_of_forall fun _ ↦ hℱ Finset.subset_union_right hB, pBiasedMeasure_univ]

/-- For an upper set $\mathcal{F}$ and $p \in [0, 1]$, $\mu_p(\mathcal{F} \mid B)$ is monotone in
the conditioning set $B$. -/
lemma pBiasedCondMeasure_mono_right {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {B₁ B₂ : Finset X} (hB : B₁ ⊆ B₂) :
    pBiasedCondMeasure p ℱ B₁ ≤ pBiasedCondMeasure p ℱ B₂ := by
  classical
  rw [pBiasedCondMeasure_def, pBiasedCondMeasure_def]
  exact pBiasedMeasure_mono hp fun _ hA ↦ hℱ (Finset.union_subset_union_right hB) hA

/-- For an upper set $\mathcal{F}$ and $p \in [0, 1]$, conditioning on any set $B$ cannot decrease
the $p$-biased measure. -/
lemma pBiasedCondMeasure_ge_of_isUpperSet {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (B : Finset X) :
    pBiasedMeasure p ℱ ≤ pBiasedCondMeasure p ℱ B := by
  simpa using pBiasedCondMeasure_mono_right hℱ hp (Finset.empty_subset B)

/-- Conditioning identity $\mu_p(\mathcal{F} \mid B)\,p^{|B|} =
\mu_p(\{A \in \mathcal{F} \mid B \subseteq A\})$ for all $p \in \mathbb{R}$. -/
theorem pBiasedCondMeasure_mul_pow (p : ℝ) (ℱ : Set (Finset X)) (B : Finset X) :
    pBiasedCondMeasure p ℱ B * p ^ B.card = pBiasedMeasure p {A | A ∈ ℱ ∧ B ⊆ A} := by
  classical
  have hL : pBiasedCondMeasure p ℱ B =
      ∑ A₂ ∈ Bᶜ.powerset, if B ∪ A₂ ∈ ℱ then coordWeight p Bᶜ A₂ else 0 := by
    rw [pBiasedCondMeasure_def]
    refine pBiasedMeasure_split_indep p B _ (fun A₂ ↦ B ∪ A₂ ∈ ℱ) fun A₁ hA₁ A₂ _ ↦ ?_
    simp only [Set.mem_ofPred_eq, Finset.union_right_comm,
      Finset.union_eq_right.mpr (Finset.mem_powerset.mp hA₁)]
  have hR := pBiasedMeasure_split_single p (S := B) (T := B) subset_rfl
    (ℱ := {A | A ∈ ℱ ∧ B ⊆ A}) (fun _ hA ↦ Finset.inter_eq_right.mpr hA.2)
  rw [hL, hR, coordWeight_eq_pow subset_rfl, Nat.sub_self, pow_zero, mul_one, mul_comm (p ^ B.card)]
  exact congrArg (· * p ^ B.card) <| Finset.sum_congr rfl fun _ _ ↦ by simp

/-- For $p \ne 0$, the conditioned measure equals
$\mu_p(\{A \in \mathcal{F} \mid B \subseteq A\}) / p^{|B|}$. -/
lemma pBiasedCondMeasure_eq_div {p : ℝ} (hp : p ≠ 0) (ℱ : Set (Finset X)) (B : Finset X) :
    pBiasedCondMeasure p ℱ B = pBiasedMeasure p {A | A ∈ ℱ ∧ B ⊆ A} / p ^ B.card := by
  rw [← pBiasedCondMeasure_mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hp)]

/-- Exact conditioned measure of a principal upper set:
$\mu_p(\mathcal{U}_S \mid B) = p^{|S \setminus B|}$. -/
lemma pBiasedCondMeasure_principalUpper [DecidableEq X] (p : ℝ) (S B : Finset X) :
    pBiasedCondMeasure p (principalUpper S) B = p ^ (S \ B).card := by
  rw [pBiasedCondMeasure_def, show {A : Finset X | A ∪ B ∈ principalUpper S} =
      principalUpper (S \ B) by
    ext A; simp only [Set.mem_ofPred_eq, mem_principalUpper_iff, Finset.subset_iff,
      Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h x ⟨hxS, hxB⟩ ↦ (h hxS).resolve_right hxB,
      fun h x hxS ↦ by by_cases hxB : x ∈ B; exacts [Or.inr hxB, Or.inl (h ⟨hxS, hxB⟩)]⟩,
    pBiasedMeasure_principalUpper]
end ConditionedMeasure

/-! ### Influences and Russo's Formula -/

section InfluenceAndRusso
variable {X : Type*} [Fintype X]

/-- The $p$-biased coordinate influence $\mathrm{Inf}_x^{(p)}(\mathcal{F})$ of $x \in X$. -/
def pBiasedCoordInf (p : ℝ) (x : X) (ℱ : Set (Finset X)) : ℝ :=
  by classical exact pBiasedMeasure p {A : Finset X | (insert x A ∈ ℱ) ≠ (A.erase x ∈ ℱ)}

/-- Definitional unfolding of `BooleanFunction.pBiasedCoordInf`. -/
lemma pBiasedCoordInf_def [DecidableEq X] (p : ℝ) (x : X) (ℱ : Set (Finset X)) :
    pBiasedCoordInf p x ℱ =
      pBiasedMeasure p {A : Finset X | (insert x A ∈ ℱ) ≠ (A.erase x ∈ ℱ)} := by
  simp only [pBiasedCoordInf]; convert rfl

/-- The $p$-biased total influence $I_p(\mathcal{F}) := \sum_{x \in X}
\mathrm{Inf}_x^{(p)}(\mathcal{F})$. -/
def pBiasedTotalInf (p : ℝ) (ℱ : Set (Finset X)) : ℝ := ∑ x : X, pBiasedCoordInf p x ℱ

/-- Definitional unfolding of `BooleanFunction.pBiasedTotalInf`. -/
lemma pBiasedTotalInf_def (p : ℝ) (ℱ : Set (Finset X)) :
    pBiasedTotalInf p ℱ = ∑ x : X, pBiasedCoordInf p x ℱ := rfl

/-- Every $p$-biased coordinate influence is nonnegative when $p \in [0, 1]$. -/
lemma pBiasedCoordInf_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : X) (ℱ : Set (Finset X)) :
    0 ≤ pBiasedCoordInf p x ℱ := by classical exact pBiasedMeasure_nonneg hp _

/-- Every $p$-biased coordinate influence is at most $1$ when $p \in [0, 1]$. -/
lemma pBiasedCoordInf_le_one {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : X) (ℱ : Set (Finset X)) :
    pBiasedCoordInf p x ℱ ≤ 1 := by classical exact pBiasedMeasure_le_one hp _

/-- The $p$-biased total influence is nonnegative when $p \in [0, 1]$. -/
lemma pBiasedTotalInf_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ℱ : Set (Finset X)) :
    0 ≤ pBiasedTotalInf p ℱ := Finset.sum_nonneg fun x _ ↦ pBiasedCoordInf_nonneg hp x ℱ

/-- For an upper set $\mathcal{F}$, a coordinate $x$ is pivotal at $A$ iff
`insert x A ∈ ℱ ∧ A.erase x ∉ ℱ`. -/
lemma pBiasedCoordInf_upperSet_eq [DecidableEq X] {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    (p : ℝ) (x : X) :
    pBiasedCoordInf p x ℱ = pBiasedMeasure p {A : Finset X | insert x A ∈ ℱ ∧ A.erase x ∉ ℱ} := by
  rw [pBiasedCoordInf_def]; congr 1; ext A; simp only [Set.mem_ofPred_eq, ne_eq, eq_iff_iff]
  have hM := hℱ ((Finset.erase_subset x A).trans (Finset.subset_insert x A)); tauto

/-- Coordinate influence is invariant under taking complements of the set family. -/
lemma pBiasedCoordInf_compl (p : ℝ) (x : X) (ℱ : Set (Finset X)) :
    pBiasedCoordInf p x ℱᶜ = pBiasedCoordInf p x ℱ := by
  classical
  rw [pBiasedCoordInf_def, pBiasedCoordInf_def]; congr 1; ext A
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ne_eq, eq_iff_iff, not_iff_not]

/-- Total influence is invariant under taking complements of the set family. -/
lemma pBiasedTotalInf_compl (p : ℝ) (ℱ : Set (Finset X)) :
    pBiasedTotalInf p ℱᶜ = pBiasedTotalInf p ℱ := by
  simp only [pBiasedTotalInf_def, pBiasedCoordInf_compl]

/-- Exact coordinate influence of a principal upper set $\mathcal{U}_S$:
$p^{|S| - 1}$ for $x \in S$ and $0$ otherwise. -/
lemma pBiasedCoordInf_principalUpper [DecidableEq X] (p : ℝ) (x : X) (S : Finset X) :
    pBiasedCoordInf p x (principalUpper S) = if x ∈ S then p ^ (S.card - 1) else 0 := by
  rw [pBiasedCoordInf_upperSet_eq (isUpperSet_principalUpper S)]
  by_cases hx : x ∈ S
  · simp only [hx, ↓reduceIte]
    rw [show {A : Finset X | insert x A ∈ principalUpper S ∧ A.erase x ∉ principalUpper S} =
        principalUpper (S.erase x) by
      ext A; simp only [Set.mem_ofPred_eq, mem_principalUpper_iff, Finset.subset_iff,
        Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hI, _⟩ y ⟨hyx, hyS⟩ ↦ (hI hyS).resolve_left hyx,
        fun h ↦ ⟨fun y hyS ↦ by by_cases hyx : y = x; exacts [Or.inl hyx, Or.inr (h ⟨hyx, hyS⟩)],
          fun h' ↦ (h' hx).1 rfl⟩⟩, pBiasedMeasure_principalUpper, Finset.card_erase_of_mem hx]
  · simp only [hx, ↓reduceIte]
    rw [show {A : Finset X | insert x A ∈ principalUpper S ∧ A.erase x ∉ principalUpper S} = ∅ by
      ext A; simp only [Set.mem_ofPred_eq, mem_principalUpper_iff, Set.mem_empty_iff_false,
        iff_false, not_and, not_not]
      intro hI y hy; have hyx : y ≠ x := fun hEq ↦ hx (hEq ▸ hy)
      exact Finset.mem_erase.mpr ⟨hyx, (Finset.mem_insert.mp (hI hy)).resolve_left hyx⟩,
      pBiasedMeasure_empty]

/-- Exact total influence of a principal upper set:
$I_p(\mathcal{U}_S) = |S|\,p^{|S| - 1}$. -/
lemma pBiasedTotalInf_principalUpper (p : ℝ) (S : Finset X) :
    pBiasedTotalInf p (principalUpper S) = (S.card : ℝ) * p ^ (S.card - 1) := by
  classical
  simp only [pBiasedTotalInf_def, pBiasedCoordInf_principalUpper, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

private lemma pBiasedCoordInf_eq_sum_compl [DecidableEq X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) (p : ℝ) (x : X) [DecidablePred (· ∈ ℱ)] :
    pBiasedCoordInf p x ℱ = ∑ A₂ ∈ ({x} : Finset X)ᶜ.powerset,
      if insert x A₂ ∈ ℱ ∧ A₂ ∉ ℱ then coordWeight p ({x} : Finset X)ᶜ A₂ else 0 := by
  rw [pBiasedCoordInf_upperSet_eq hℱ]
  refine pBiasedMeasure_split_indep p {x} _
    (fun A₂ ↦ insert x A₂ ∈ ℱ ∧ A₂ ∉ ℱ) fun A₁ hA₁ A₂ hA₂ ↦ ?_
  have hxNot : x ∉ A₂ := fun hx ↦
    (Finset.mem_compl.mp (Finset.mem_powerset.mp hA₂ hx)) (Finset.mem_singleton_self x)
  rcases Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp hA₁) with rfl | rfl
  · simp [Finset.erase_eq_of_notMem hxNot]
  · simp only [Set.mem_ofPred_eq, Finset.singleton_union, Finset.insert_idem,
      Finset.erase_insert hxNot]

/-- **Russo's formula**: for every upper set $\mathcal{F} \subseteq \mathcal{P}(X)$ and every
$p \in \mathbb{R}$, $\frac{d}{dp}\mu_p(\mathcal{F}) = I_p(\mathcal{F})$. -/
theorem hasDerivAt_pBiasedMeasure {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) (p : ℝ) :
    HasDerivAt (fun t ↦ pBiasedMeasure t ℱ) (pBiasedTotalInf p ℱ) p := by
  classical
  rw [show (fun t ↦ pBiasedMeasure t ℱ) =
      fun t ↦ ∑ A : Finset X, if A ∈ ℱ then pBiasedWeight t A else 0 from
    funext fun t ↦ pBiasedMeasure_def t ℱ]
  have hWD : ∀ A : Finset X, HasDerivAt (fun t ↦ pBiasedWeight t A)
      (∑ x : X, (if x ∈ A then (1 : ℝ) else -1) * coordWeight p ({x} : Finset X)ᶜ A) p := fun A ↦ by
    rw [show (fun t ↦ pBiasedWeight t A) = fun t ↦ ∏ x : X, if x ∈ A then t else 1 - t from
      funext fun t ↦ pBiasedWeight_eq_coordWeight t A]
    refine (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset X))
      (f := fun x t ↦ if x ∈ A then t else 1 - t) (f' := fun x ↦ if x ∈ A then (1 : ℝ) else -1)
      (x := p) fun x _ ↦ by
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceIte]; exact hasDerivAt_id p
        · simp only [hx, ↓reduceIte]; exact (hasDerivAt_id p).const_sub (1 : ℝ)).congr_deriv
      (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [show (Finset.univ : Finset X).erase x = ({x} : Finset X)ᶜ by ext y; simp, smul_eq_mul,
      mul_comm]; rfl
  have hSD : HasDerivAt (fun t ↦ ∑ A : Finset X, if A ∈ ℱ then pBiasedWeight t A else 0)
      (∑ A : Finset X, if A ∈ ℱ then
        ∑ x : X, (if x ∈ A then (1 : ℝ) else -1) * coordWeight p ({x} : Finset X)ᶜ A else 0) p :=
    HasDerivAt.fun_sum fun A _ ↦ by
      by_cases hA : A ∈ ℱ
      · simpa [hA] using hWD A
      · simpa [hA] using hasDerivAt_const p (0 : ℝ)
  refine hSD.congr_deriv ?_
  rw [show (∑ A : Finset X, if A ∈ ℱ then
        ∑ x : X, (if x ∈ A then (1 : ℝ) else -1) * coordWeight p ({x} : Finset X)ᶜ A else 0) =
      ∑ x : X, ∑ A : Finset X, if A ∈ ℱ then
        (if x ∈ A then (1 : ℝ) else -1) * coordWeight p ({x} : Finset X)ᶜ A else 0 by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> simp,
    pBiasedTotalInf_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pBiasedCoordInf_eq_sum_compl hℱ p x, sum_finset_split ({x} : Finset X),
    show ({x} : Finset X).powerset = {∅, {x}} by ext S; simp [Finset.subset_singleton_iff],
    Finset.sum_pair (Finset.singleton_nonempty x).ne_empty.symm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A₂ hA₂ ↦ ?_
  have hxNot : x ∉ A₂ := fun hx ↦
    (Finset.mem_compl.mp (Finset.mem_powerset.mp hA₂ hx)) (Finset.mem_singleton_self x)
  have hCw : coordWeight p ({x} : Finset X)ᶜ (insert x A₂) = coordWeight p ({x} : Finset X)ᶜ A₂ :=
    coordWeight_congr_inter (by ext y; by_cases hyx : y = x <;> simp [hyx])
  simp only [Finset.empty_union, Finset.singleton_union, hxNot, ↓reduceIte,
    Finset.mem_insert_self, hCw]
  by_cases hM : A₂ ∈ ℱ
  · have hI : insert x A₂ ∈ ℱ := hℱ (Finset.subset_insert x A₂) hM; simp [hM, hI]
  · by_cases hI : insert x A₂ ∈ ℱ <;> simp [hM, hI]

/-- Exact total influence of a hitting family: $I_p(\mathcal{H}_T) = |T|\,(1 - p)^{|T| - 1}$. -/
lemma pBiasedTotalInf_hittingFamily (p : ℝ) (T : Finset X) :
    pBiasedTotalInf p (hittingFamily T) = (T.card : ℝ) * (1 - p) ^ (T.card - 1) := by
  have hD1 := hasDerivAt_pBiasedMeasure (isUpperSet_hittingFamily T) p
  rw [show (fun t ↦ pBiasedMeasure t (hittingFamily T)) = fun t ↦ 1 - (1 - t) ^ T.card from
    funext fun t ↦ pBiasedMeasure_hittingFamily t T] at hD1
  have hPow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ T.card)
      ((T.card : ℝ) * (1 - p) ^ (T.card - 1) * (-1)) p :=
    ((hasDerivAt_id p).const_sub (1 : ℝ)).pow T.card
  exact hD1.unique ((hPow.const_sub (1 : ℝ)).congr_deriv (by ring))

/-- For every upper set $\mathcal{F}$, $p \mapsto \mu_p(\mathcal{F})$ is monotone on $[0, 1]$. -/
theorem monotoneOn_pBiasedMeasure {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    MonotoneOn (fun p ↦ pBiasedMeasure p ℱ) (Set.Icc 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (continuous_pBiasedMeasure ℱ).continuousOn
    (fun p _ ↦ (hasDerivAt_pBiasedMeasure hℱ p).differentiableAt.differentiableWithinAt)
    fun p hp ↦ by
      rw [interior_Icc] at hp; rw [(hasDerivAt_pBiasedMeasure hℱ p).deriv]
      exact pBiasedTotalInf_nonneg ⟨hp.1.le, hp.2.le⟩ ℱ

/-- Every nontrivial upper set has strictly positive total influence for all $p \in (0, 1)$. -/
theorem pBiasedTotalInf_pos_of_isNontrivialUpperSet {ℱ : Set (Finset X)}
    (hℱ : IsNontrivialUpperSet ℱ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < pBiasedTotalInf p ℱ := by
  classical
  obtain ⟨A, hAs, hMin⟩ := Finset.exists_min_image (Finset.univ.filter (· ∈ ℱ)) Finset.card
    ⟨Finset.univ, by simp [hℱ.univ_mem]⟩
  have hA : A ∈ ℱ := (Finset.mem_filter.mp hAs).2
  obtain ⟨x, hxA⟩ := Finset.ne_empty_iff_nonempty.mp fun hEq ↦ hℱ.empty_notMem (hEq ▸ hA)
  have hEr : A.erase x ∉ ℱ := fun hMem ↦ by
    have hLe := hMin (A.erase x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMem⟩)
    have hLt := Finset.card_erase_lt_of_mem hxA; omega
  have hInfPos : 0 < pBiasedCoordInf p x ℱ := by
    rw [pBiasedCoordInf_upperSet_eq hℱ.isUpperSet]
    exact (pBiasedWeight_pos ⟨hp0, hp1⟩ A).trans_le <| (pBiasedMeasure_singleton p A).symm.trans_le
      (pBiasedMeasure_mono ⟨hp0.le, hp1.le⟩ fun B hB ↦ by
        simpa [Set.mem_singleton_iff.mp hB, Finset.insert_eq_of_mem hxA] using ⟨hA, hEr⟩)
  rw [pBiasedTotalInf_def]
  exact hInfPos.trans_le (Finset.single_le_sum
    (fun y _ ↦ pBiasedCoordInf_nonneg ⟨hp0.le, hp1.le⟩ y ℱ) (Finset.mem_univ x))

/-- For every nontrivial upper set $\mathcal{F}$, $p \mapsto \mu_p(\mathcal{F})$ is strictly
monotone on $[0, 1]$. -/
theorem strictMonoOn_pBiasedMeasure {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) :
    StrictMonoOn (fun p ↦ pBiasedMeasure p ℱ) (Set.Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_pBiasedMeasure ℱ).continuousOn
    fun p hp ↦ by
      rw [interior_Icc] at hp; rw [(hasDerivAt_pBiasedMeasure hℱ.isUpperSet p).deriv]
      exact pBiasedTotalInf_pos_of_isNontrivialUpperSet hℱ hp.1 hp.2
end InfluenceAndRusso

/-! ### Threshold and Critical Probabilities -/

section ThresholdAndCriticalProb
variable {X : Type*} [Fintype X] {ℱ : Set (Finset X)}

/-- The $\alpha$-threshold probability
$p_\alpha(\mathcal{F}) := \inf \{p \in [0, 1] \mid \alpha \le \mu_p(\mathcal{F})\}$. -/
def thresholdProb (α : ℝ) (ℱ : Set (Finset X)) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc 0 1 ∧ α ≤ pBiasedMeasure p ℱ}

/-- Definitional unfolding of `BooleanFunction.thresholdProb`. -/
lemma thresholdProb_def (α : ℝ) (ℱ : Set (Finset X)) :
    thresholdProb α ℱ = sInf {p : ℝ | p ∈ Set.Icc 0 1 ∧ α ≤ pBiasedMeasure p ℱ} := rfl

/-- The critical probability $p_c(\mathcal{F}) := p_{1/2}(\mathcal{F})$. -/
def criticalProb (ℱ : Set (Finset X)) : ℝ := thresholdProb (1 / 2) ℱ

/-- Definitional unfolding of `BooleanFunction.criticalProb`. -/
lemma criticalProb_def (ℱ : Set (Finset X)) : criticalProb ℱ = thresholdProb (1 / 2) ℱ := rfl

/-- Every nontrivial upper set attains every $\alpha \in (0, 1)$ at some $p \in (0, 1)$. -/
theorem exists_pBiasedMeasure_eq (hℱ : IsNontrivialUpperSet ℱ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, pBiasedMeasure p ℱ = α := by
  classical
  have h0 : pBiasedMeasure 0 ℱ = 0 := by simp [hℱ.empty_notMem]
  have h1 : pBiasedMeasure 1 ℱ = 1 := by simp [hℱ.univ_mem]
  obtain ⟨p, hpIcc, hpEq⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
    (continuous_pBiasedMeasure ℱ).continuousOn (by rw [h0, h1]; exact ⟨hα.1.le, hα.2.le⟩)
  dsimp only at hpEq
  refine ⟨p, ⟨lt_of_le_of_ne hpIcc.1 fun hE ↦ ?_, lt_of_le_of_ne hpIcc.2 fun hE ↦ ?_⟩, hpEq⟩
  · rw [← hE, h0] at hpEq; linarith [hα.1]
  · rw [hE, h1] at hpEq; linarith [hα.2]

private lemma thresholdProb_eq_of_measure_eq (hℱ : IsNontrivialUpperSet ℱ)
    {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Icc 0 1) {α : ℝ} (hEq : pBiasedMeasure p₀ ℱ = α) :
    thresholdProb α ℱ = p₀ := by
  have hSet : {p : ℝ | p ∈ Set.Icc 0 1 ∧ α ≤ pBiasedMeasure p ℱ} = Set.Icc p₀ 1 := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨fun ⟨hp, hLe⟩ ↦ ⟨((strictMonoOn_pBiasedMeasure hℱ).le_iff_le hp₀ hp).mp
      (hEq.symm ▸ hLe), hp.2⟩, fun ⟨hGe, hLe1⟩ ↦ ?_⟩
    have hp : p ∈ Set.Icc 0 1 := ⟨hp₀.1.trans hGe, hLe1⟩
    exact ⟨hp, hEq ▸ monotoneOn_pBiasedMeasure hℱ.isUpperSet hp₀ hp hGe⟩
  rw [thresholdProb_def, hSet, csInf_Icc hp₀.2]

/-- For a nontrivial upper set and $\alpha \in (0, 1)$, the threshold probability lies in
$(0, 1)$. -/
lemma thresholdProb_mem_Ioo (hℱ : IsNontrivialUpperSet ℱ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    thresholdProb α ℱ ∈ Set.Ioo 0 1 := by
  obtain ⟨p₀, hp₀, hEq⟩ := exists_pBiasedMeasure_eq hℱ hα
  rwa [thresholdProb_eq_of_measure_eq hℱ ⟨hp₀.1.le, hp₀.2.le⟩ hEq]

/-- For a nontrivial upper set $\mathcal{F}$ and $\alpha \in (0, 1)$,
$\mu_{p_\alpha(\mathcal{F})}(\mathcal{F}) = \alpha$. -/
theorem pBiasedMeasure_thresholdProb (hℱ : IsNontrivialUpperSet ℱ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    pBiasedMeasure (thresholdProb α ℱ) ℱ = α := by
  obtain ⟨p₀, hp₀, hEq⟩ := exists_pBiasedMeasure_eq hℱ hα
  rwa [thresholdProb_eq_of_measure_eq hℱ ⟨hp₀.1.le, hp₀.2.le⟩ hEq]

/-- For $p \in [0, 1]$ and $\alpha \in (0, 1)$, $p_\alpha(\mathcal{F}) = p$ iff
$\mu_p(\mathcal{F}) = \alpha$. -/
lemma thresholdProb_eq_iff (hℱ : IsNontrivialUpperSet ℱ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) : thresholdProb α ℱ = p ↔ pBiasedMeasure p ℱ = α :=
  ⟨fun h ↦ h ▸ pBiasedMeasure_thresholdProb hℱ hα, thresholdProb_eq_of_measure_eq hℱ hp⟩

/-- For $p \in [0, 1]$ and $\alpha \in (0, 1)$, $p \le p_\alpha(\mathcal{F})$ iff
$\mu_p(\mathcal{F}) \le \alpha$. -/
lemma le_thresholdProb_iff (hℱ : IsNontrivialUpperSet ℱ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) : p ≤ thresholdProb α ℱ ↔ pBiasedMeasure p ℱ ≤ α := by
  have ht := thresholdProb_mem_Ioo hℱ hα
  simpa [pBiasedMeasure_thresholdProb hℱ hα] using
    ((strictMonoOn_pBiasedMeasure hℱ).le_iff_le hp ⟨ht.1.le, ht.2.le⟩).symm

/-- For $p \in [0, 1]$ and $\alpha \in (0, 1)$, $p_\alpha(\mathcal{F}) \le p$ iff
$\alpha \le \mu_p(\mathcal{F})$. -/
lemma thresholdProb_le_iff (hℱ : IsNontrivialUpperSet ℱ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) : thresholdProb α ℱ ≤ p ↔ α ≤ pBiasedMeasure p ℱ := by
  have ht := thresholdProb_mem_Ioo hℱ hα
  simpa [pBiasedMeasure_thresholdProb hℱ hα] using
    ((strictMonoOn_pBiasedMeasure hℱ).le_iff_le ⟨ht.1.le, ht.2.le⟩ hp).symm

/-- For a nontrivial upper set $\mathcal{F}$, $\alpha \mapsto p_\alpha(\mathcal{F})$ is strictly
increasing on $(0, 1)$. -/
theorem thresholdProb_strictMono_alpha (hℱ : IsNontrivialUpperSet ℱ) :
    StrictMonoOn (fun α ↦ thresholdProb α ℱ) (Set.Ioo 0 1) := by
  intro α₁ h₁ α₂ h₂ hLt
  have ht₁ := thresholdProb_mem_Ioo hℱ h₁; have ht₂ := thresholdProb_mem_Ioo hℱ h₂
  have hIff := (strictMonoOn_pBiasedMeasure hℱ).lt_iff_lt ⟨ht₁.1.le, ht₁.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩
  rw [pBiasedMeasure_thresholdProb hℱ h₁, pBiasedMeasure_thresholdProb hℱ h₂] at hIff
  exact hIff.mp hLt

private lemma half_mem_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num

/-- The critical probability of a nontrivial upper set lies in $(0, 1)$. -/
lemma criticalProb_mem_Ioo (hℱ : IsNontrivialUpperSet ℱ) : criticalProb ℱ ∈ Set.Ioo 0 1 :=
  thresholdProb_mem_Ioo hℱ half_mem_Ioo

/-- The critical probability of a nontrivial upper set is strictly positive. -/
lemma criticalProb_pos (hℱ : IsNontrivialUpperSet ℱ) : 0 < criticalProb ℱ :=
  (criticalProb_mem_Ioo hℱ).1

/-- The critical probability of a nontrivial upper set is strictly less than $1$. -/
lemma criticalProb_lt_one (hℱ : IsNontrivialUpperSet ℱ) : criticalProb ℱ < 1 :=
  (criticalProb_mem_Ioo hℱ).2

/-- At the critical probability of a nontrivial upper set, $\mu_{p_c(\mathcal{F})}(\mathcal{F}) =
1/2$. -/
lemma pBiasedMeasure_criticalProb (hℱ : IsNontrivialUpperSet ℱ) :
    pBiasedMeasure (criticalProb ℱ) ℱ = 1 / 2 := pBiasedMeasure_thresholdProb hℱ half_mem_Ioo

/-- For $p \in [0, 1]$, $p_c(\mathcal{F}) = p$ iff $\mu_p(\mathcal{F}) = 1/2$. -/
lemma criticalProb_eq_iff (hℱ : IsNontrivialUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    criticalProb ℱ = p ↔ pBiasedMeasure p ℱ = 1 / 2 := thresholdProb_eq_iff hℱ half_mem_Ioo hp

/-- For $p \in [0, 1]$, $p \le p_c(\mathcal{F})$ iff $\mu_p(\mathcal{F}) \le 1/2$. -/
lemma le_criticalProb_iff (hℱ : IsNontrivialUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    p ≤ criticalProb ℱ ↔ pBiasedMeasure p ℱ ≤ 1 / 2 := le_thresholdProb_iff hℱ half_mem_Ioo hp

/-- For $p \in [0, 1]$, $p_c(\mathcal{F}) \le p$ iff $1/2 \le \mu_p(\mathcal{F})$. -/
lemma criticalProb_le_iff (hℱ : IsNontrivialUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    criticalProb ℱ ≤ p ↔ 1 / 2 ≤ pBiasedMeasure p ℱ := thresholdProb_le_iff hℱ half_mem_Ioo hp

private lemma rpow_inv_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (α ^ (1 / (n : ℝ))) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg hα.1 _,
    Real.rpow_le_one hα.1 hα.2 (one_div_nonneg.mpr (Nat.cast_nonneg n))⟩

private lemma rpow_inv_pow {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 0 < n) :
    (α ^ (1 / (n : ℝ))) ^ n = α := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hα,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]

/-- For $\alpha \in (0, 1)$, the $\alpha$-threshold probability of a nonempty principal upper set
$\mathcal{U}_S$ is $\alpha^{1/|S|}$. -/
theorem thresholdProb_principalUpper {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {S : Finset X} (hS : S.Nonempty) :
    thresholdProb α (principalUpper S) = α ^ (1 / (S.card : ℝ)) := by
  rw [thresholdProb_eq_iff (isNontrivialUpperSet_principalUpper hS) hα
      (rpow_inv_mem_Icc ⟨hα.1.le, hα.2.le⟩ S.card),
    pBiasedMeasure_principalUpper, rpow_inv_pow hα.1.le hS.card_pos]

/-- For $\alpha \in (0, 1)$, the $\alpha$-threshold probability of a dictator family is $\alpha$. -/
theorem thresholdProb_dictator {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    thresholdProb α (principalUpper ({x} : Finset X)) = α := by
  rw [thresholdProb_principalUpper hα (Finset.singleton_nonempty x)]; simp

/-- For $\alpha \in (0, 1)$, the $\alpha$-threshold probability of a nonempty hitting family
$\mathcal{H}_T$ is $1 - (1 - \alpha)^{1/|T|}$. -/
theorem thresholdProb_hittingFamily {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {T : Finset X} (hT : T.Nonempty) :
    thresholdProb α (hittingFamily T) = 1 - (1 - α) ^ (1 / (T.card : ℝ)) := by
  have h1α : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hα.2.le, sub_le_self 1 hα.1.le⟩
  have hIcc := rpow_inv_mem_Icc h1α T.card
  rw [thresholdProb_eq_iff (isNontrivialUpperSet_hittingFamily hT) hα
      ⟨sub_nonneg.mpr hIcc.2, sub_le_self 1 hIcc.1⟩,
    pBiasedMeasure_hittingFamily, sub_sub_cancel, rpow_inv_pow h1α.1 hT.card_pos, sub_sub_cancel]

/-- The critical probability of a nonempty principal upper set $\mathcal{U}_S$ is
$(1/2)^{1/|S|}$. -/
theorem criticalProb_principalUpper {S : Finset X} (hS : S.Nonempty) :
    criticalProb (principalUpper S) = (1 / 2 : ℝ) ^ (1 / (S.card : ℝ)) :=
  thresholdProb_principalUpper half_mem_Ioo hS

/-- The critical probability of a dictator family $\{A \mid x \in A\}$ is $1/2$. -/
theorem criticalProb_dictator (x : X) : criticalProb (principalUpper ({x} : Finset X)) = 1 / 2 :=
  thresholdProb_dictator half_mem_Ioo x

/-- The critical probability of a nonempty hitting family $\mathcal{H}_T$ is
$1 - (1/2)^{1/|T|}$. -/
theorem criticalProb_hittingFamily {T : Finset X} (hT : T.Nonempty) :
    criticalProb (hittingFamily T) = 1 - (1 / 2 : ℝ) ^ (1 / (T.card : ℝ)) := by
  rw [criticalProb_def]
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    thresholdProb_hittingFamily half_mem_Ioo hT
end ThresholdAndCriticalProb

/-! ### Junta Set Families and Monotone Bayes Rounding -/

section JuntaAndRounding
variable {X : Type*}

/-- A set family $\mathcal{G}$ depends only on $J \subseteq X$ (a $J$-junta) if membership of
$A \in \mathcal{G}$ is determined by $A \cap J$. -/
def FamilyDependsOnlyOn (J : Finset X) (𝒢 : Set (Finset X)) : Prop :=
  ∀ ⦃A B : Finset X⦄, (∀ x ∈ J, x ∈ A ↔ x ∈ B) → (A ∈ 𝒢 ↔ B ∈ 𝒢)

/-- Definitional characterization of `BooleanFunction.FamilyDependsOnlyOn`. -/
lemma familyDependsOnlyOn_def (J : Finset X) (𝒢 : Set (Finset X)) :
    FamilyDependsOnlyOn J 𝒢 ↔
      ∀ ⦃A B : Finset X⦄, (∀ x ∈ J, x ∈ A ↔ x ∈ B) → (A ∈ 𝒢 ↔ B ∈ 𝒢) := Iff.rfl

/-- Simp characterization of `BooleanFunction.FamilyDependsOnlyOn`. -/
@[simp, grind =] lemma familyDependsOnlyOn_iff (J : Finset X) (𝒢 : Set (Finset X)) :
    FamilyDependsOnlyOn J 𝒢 ↔
      ∀ ⦃A B : Finset X⦄, (∀ x ∈ J, x ∈ A ↔ x ∈ B) → (A ∈ 𝒢 ↔ B ∈ 𝒢) := Iff.rfl

/-- The empty set family depends only on any coordinate set $J$. -/
lemma familyDependsOnlyOn_empty (J : Finset X) :
    FamilyDependsOnlyOn J (∅ : Set (Finset X)) := fun _ _ _ ↦ Iff.rfl

/-- The full set family `Set.univ` depends only on any coordinate set $J$. -/
lemma familyDependsOnlyOn_univ (J : Finset X) :
    FamilyDependsOnlyOn J (Set.univ : Set (Finset X)) := fun _ _ _ ↦ Iff.rfl

/-- A $J_1$-junta is also a $J_2$-junta whenever $J_1 \subseteq J_2$. -/
lemma FamilyDependsOnlyOn.mono {J₁ J₂ : Finset X} {𝒢 : Set (Finset X)}
    (h𝒢 : FamilyDependsOnlyOn J₁ 𝒢) (hJ : J₁ ⊆ J₂) : FamilyDependsOnlyOn J₂ 𝒢 :=
  fun _ _ hEq ↦ h𝒢 fun x hx ↦ hEq x (hJ hx)

/-- Every principal upper set $\mathcal{U}_S$ depends only on its generator set $S$. -/
lemma familyDependsOnlyOn_principalUpper (S : Finset X) :
    FamilyDependsOnlyOn S (principalUpper S) := fun _ _ hEq ↦
  ⟨fun h x hx ↦ (hEq x hx).mp (h hx), fun h x hx ↦ (hEq x hx).mpr (h hx)⟩

/-- Every hitting family $\mathcal{H}_T$ depends only on its target set $T$. -/
lemma familyDependsOnlyOn_hittingFamily (T : Finset X) :
    FamilyDependsOnlyOn T (hittingFamily T) := fun _ _ hEq ↦
  ⟨fun ⟨x, hxT, hxA⟩ ↦ ⟨x, hxT, (hEq x hxT).mp hxA⟩,
    fun ⟨x, hxT, hxB⟩ ↦ ⟨x, hxT, (hEq x hxT).mpr hxB⟩⟩

/-- A family $\mathcal{G}$ depends only on $J$ iff membership of $A$ coincides with membership of
$A \cap J$ for every $A$. -/
lemma familyDependsOnlyOn_iff_inter [DecidableEq X] (J : Finset X) (𝒢 : Set (Finset X)) :
    FamilyDependsOnlyOn J 𝒢 ↔ ∀ A : Finset X, A ∈ 𝒢 ↔ A ∩ J ∈ 𝒢 := by
  refine ⟨fun h A ↦ h fun x hx ↦ by simp [hx], fun h A B hEq ↦ ?_⟩
  rw [h A, h B, show A ∩ J = B ∩ J by ext x; by_cases hx : x ∈ J <;> simp [hx, hEq]]

variable [Fintype X]

/-- The $p$-biased fiber probability $\mu_p(\{B \mid (A \cap J) \cup (B \setminus J) \in
\mathcal{F}\})$. -/
def fiberProb (p : ℝ) (J : Finset X) (ℱ : Set (Finset X)) (A : Finset X) : ℝ :=
  by classical exact pBiasedMeasure p {B : Finset X | (A ∩ J) ∪ (B \ J) ∈ ℱ}

/-- Definitional unfolding of `BooleanFunction.fiberProb`. -/
lemma fiberProb_def [DecidableEq X] (p : ℝ) (J : Finset X) (ℱ : Set (Finset X)) (A : Finset X) :
    fiberProb p J ℱ A = pBiasedMeasure p {B : Finset X | (A ∩ J) ∪ (B \ J) ∈ ℱ} := by
  simp only [fiberProb]; convert rfl

/-- Monotone Bayes rounding of $\mathcal{F}$ onto $J$: $\{A \mid 1/2 \le
q_{p,J,\mathcal{F}}(A)\}$. -/
def monotoneJuntaRound (p : ℝ) (J : Finset X) (ℱ : Set (Finset X)) : Set (Finset X) :=
  {A | (1 / 2 : ℝ) ≤ fiberProb p J ℱ A}

/-- Definitional unfolding of `BooleanFunction.monotoneJuntaRound`. -/
lemma monotoneJuntaRound_def (p : ℝ) (J : Finset X) (ℱ : Set (Finset X)) :
    monotoneJuntaRound p J ℱ = {A | (1 / 2 : ℝ) ≤ fiberProb p J ℱ A} := rfl

/-- Membership characterization for `BooleanFunction.monotoneJuntaRound`. -/
@[simp, grind =] lemma mem_monotoneJuntaRound_iff {p : ℝ} {J : Finset X} {ℱ : Set (Finset X)}
    {A : Finset X} : A ∈ monotoneJuntaRound p J ℱ ↔ (1 / 2 : ℝ) ≤ fiberProb p J ℱ A := Iff.rfl

/-- Monotone Bayes rounding onto $J$ always yields a $J$-junta. -/
lemma familyDependsOnlyOn_monotoneJuntaRound (p : ℝ) (J : Finset X) (ℱ : Set (Finset X)) :
    FamilyDependsOnlyOn J (monotoneJuntaRound p J ℱ) := by
  classical
  intro A B hEq
  simp [fiberProb_def, show A ∩ J = B ∩ J by ext x; by_cases hx : x ∈ J <;> simp [hx, hEq]]

/-- For $p \in [0, 1]$, monotone Bayes rounding preserves upward closure. -/
lemma isUpperSet_monotoneJuntaRound {p : ℝ} (hp : p ∈ Set.Icc 0 1) (J : Finset X)
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) : IsUpperSet (monotoneJuntaRound p J ℱ) := by
  classical
  intro A₁ A₂ hSub hA₁
  rw [mem_monotoneJuntaRound_iff, fiberProb_def] at hA₁ ⊢
  exact hA₁.trans (pBiasedMeasure_mono hp fun B hB ↦
    hℱ (Finset.union_subset_union_left (Finset.inter_subset_inter_right hSub)) hB)

private lemma fiberProb_eq_sum_compl [DecidableEq X] (p : ℝ) (J : Finset X) (ℱ : Set (Finset X))
    [DecidablePred (· ∈ ℱ)] {A₁ : Finset X} (hA₁ : A₁ ⊆ J) :
    fiberProb p J ℱ A₁ = ∑ A₂ ∈ Jᶜ.powerset, if A₁ ∪ A₂ ∈ ℱ then coordWeight p Jᶜ A₂ else 0 := by
  rw [fiberProb_def]
  refine pBiasedMeasure_split_indep p J _ (fun B₂ ↦ A₁ ∪ B₂ ∈ ℱ) fun B₁ hB₁ B₂ hB₂ ↦ ?_
  have hDiff : (B₁ ∪ B₂) \ J = B₂ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hxJ⟩ ↦ hx.resolve_left fun hx1 ↦ hxJ (Finset.mem_powerset.mp hB₁ hx1),
      fun hx2 ↦ ⟨Or.inr hx2, Finset.mem_compl.mp (Finset.mem_powerset.mp hB₂ hx2)⟩⟩
  simp only [Set.mem_ofPred_eq, Finset.inter_eq_left.mpr hA₁, hDiff]

private lemma pBiasedMeasure_symmDiff_junta [DecidableEq X] (p : ℝ) (J : Finset X)
    (ℱ 𝒢 : Set (Finset X)) [DecidablePred (· ∈ 𝒢)] (h𝒢 : FamilyDependsOnlyOn J 𝒢) :
    pBiasedMeasure p (symmDiff ℱ 𝒢) = ∑ A₁ ∈ J.powerset, coordWeight p J A₁ *
      if A₁ ∈ 𝒢 then 1 - fiberProb p J ℱ A₁ else fiberProb p J ℱ A₁ := by
  classical
  rw [pBiasedMeasure_split p J (symmDiff ℱ 𝒢)]
  refine Finset.sum_congr rfl fun A₁ hA₁ ↦ congrArg _ ?_
  have hSub := Finset.mem_powerset.mp hA₁
  have hEqG : ∀ A₂ ∈ Jᶜ.powerset, (A₁ ∪ A₂ ∈ 𝒢 ↔ A₁ ∈ 𝒢) := fun A₂ hA₂ ↦ h𝒢 fun x hxJ ↦ by
    simp [show x ∉ A₂ from fun h ↦ (Finset.mem_compl.mp (Finset.mem_powerset.mp hA₂ h)) hxJ]
  by_cases hA₁G : A₁ ∈ 𝒢
  · simp only [hA₁G, ↓reduceIte, fiberProb_eq_sum_compl p J ℱ hSub]
    have hSum :
        (∑ A₂ ∈ Jᶜ.powerset, if A₁ ∪ A₂ ∈ symmDiff ℱ 𝒢 then coordWeight p Jᶜ A₂ else 0) +
        (∑ A₂ ∈ Jᶜ.powerset, if A₁ ∪ A₂ ∈ ℱ then coordWeight p Jᶜ A₂ else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← sum_coordWeight_powerset p Jᶜ]
      refine Finset.sum_congr rfl fun A₂ hA₂ ↦ ?_
      have hG2 := (hEqG A₂ hA₂).mpr hA₁G
      by_cases hF2 : A₁ ∪ A₂ ∈ ℱ <;> simp [Set.mem_symmDiff, hG2, hF2]
    linarith
  · simp only [hA₁G, ↓reduceIte, fiberProb_eq_sum_compl p J ℱ hSub]
    refine Finset.sum_congr rfl fun A₂ hA₂ ↦ ?_
    have hG2 : A₁ ∪ A₂ ∉ 𝒢 := mt (hEqG A₂ hA₂).mp hA₁G
    by_cases hF2 : A₁ ∪ A₂ ∈ ℱ <;> simp [Set.mem_symmDiff, hG2, hF2]

/-- **Bayes optimality of monotone junta rounding**: for $p \in [0, 1]$ and any $J$-junta
$\mathcal{G}$, `BooleanFunction.monotoneJuntaRound` minimizes $\mu_p(\mathcal{F} \triangle
\mathcal{G})$. -/
theorem pBiasedMeasure_symmDiff_monotoneJuntaRound_le {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (J : Finset X) (ℱ 𝒢 : Set (Finset X)) (h𝒢 : FamilyDependsOnlyOn J 𝒢) :
    pBiasedMeasure p (symmDiff ℱ (monotoneJuntaRound p J ℱ)) ≤
      pBiasedMeasure p (symmDiff ℱ 𝒢) := by
  classical
  rw [pBiasedMeasure_symmDiff_junta p J ℱ (monotoneJuntaRound p J ℱ)
    (familyDependsOnlyOn_monotoneJuntaRound p J ℱ), pBiasedMeasure_symmDiff_junta p J ℱ 𝒢 h𝒢]
  refine Finset.sum_le_sum fun A₁ _ ↦ mul_le_mul_of_nonneg_left ?_ (coordWeight_nonneg hp J A₁)
  by_cases hH : (1 / 2 : ℝ) ≤ fiberProb p J ℱ A₁
  · simp only [mem_monotoneJuntaRound_iff, hH, ↓reduceIte]; split_ifs <;> linarith
  · simp only [mem_monotoneJuntaRound_iff, hH, ↓reduceIte]; split_ifs <;> linarith
end JuntaAndRounding

/-! ### Clique Containment Families and Non-Vacuity Witnesses -/

section CliqueFamily

/-- An undirected simple-graph edge on vertex type $V$: a non-diagonal pair in `Sym2 V`. -/
abbrev GraphEdge (V : Type*) : Type _ := {e : Sym2 V // ¬ e.IsDiag}

/-- The finite set of all edges of the complete graph on $S \subseteq V$. -/
def cliqueEdges {V : Type*} [DecidableEq V] (S : Finset V) : Finset (GraphEdge V) :=
  S.sym2.subtype (fun e : Sym2 V ↦ ¬ e.IsDiag)

/-- Definitional unfolding of `BooleanFunction.cliqueEdges`. -/
lemma cliqueEdges_def {V : Type*} [DecidableEq V] (S : Finset V) :
    cliqueEdges S = S.sym2.subtype (fun e : Sym2 V ↦ ¬ e.IsDiag) := rfl

/-- An edge belongs to `BooleanFunction.cliqueEdges S` iff both of its endpoints lie in $S$. -/
@[simp, grind =] lemma mem_cliqueEdges_iff {V : Type*} [DecidableEq V] {S : Finset V}
    {e : GraphEdge V} : e ∈ cliqueEdges S ↔ ∀ v ∈ (e : Sym2 V), v ∈ S := by
  simp [cliqueEdges, Finset.mem_sym2_iff]

/-- The complete graph on $S$ has exactly $\binom{|S|}{2}$ edges. -/
theorem card_cliqueEdges {V : Type*} [DecidableEq V] (S : Finset V) :
    (cliqueEdges S).card = S.card.choose 2 := by
  rw [cliqueEdges_def, Finset.card_subtype]
  have hSplit := Finset.card_filter_add_card_filter_not (s := S.sym2) (p := Sym2.IsDiag)
  have hDiag : S.sym2.filter Sym2.IsDiag = S.image Sym2.diag := by
    ext e; simp only [Finset.mem_filter, Finset.mem_sym2_iff, Finset.mem_image]
    refine ⟨fun ⟨hMem, hD⟩ ↦ ⟨e.diagElem hD, ?_, Sym2.diag_diagElem hD⟩,
      fun ⟨v, hv, hEq⟩ ↦ ⟨fun w hw ↦ ?_, hEq ▸ Sym2.diag_isDiag v⟩⟩
    · have hIn : e.diagElem hD ∈ Sym2.diag (e.diagElem hD) := by simp [Sym2.diag]
      rw [Sym2.diag_diagElem hD] at hIn; exact hMem _ hIn
    · subst hEq; simp only [Sym2.diag, Sym2.mem_iff, or_self] at hw; exact hw ▸ hv
  have hDiagCard : (S.sym2.filter Sym2.IsDiag).card = S.card := by
    rw [hDiag, Finset.card_image_of_injective S Sym2.diag_injective]
  have hSym2 : S.sym2.card = (S.card + 1).choose 2 := Finset.card_sym2 S
  have hChoose : (S.card + 1).choose 2 = S.card.choose 2 + S.card := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  omega

/-- The $r$-clique containment family on vertex type $V$. -/
def cliqueFamily (V : Type*) [DecidableEq V] (r : ℕ) : Set (Finset (GraphEdge V)) :=
  {E | ∃ S : Finset V, S.card = r ∧ cliqueEdges S ⊆ E}

/-- Definitional unfolding of `BooleanFunction.cliqueFamily`. -/
lemma cliqueFamily_def (V : Type*) [DecidableEq V] (r : ℕ) :
    cliqueFamily V r = {E | ∃ S : Finset V, S.card = r ∧ cliqueEdges S ⊆ E} := rfl

/-- Membership characterization for `BooleanFunction.cliqueFamily`. -/
@[simp, grind =] lemma mem_cliqueFamily_iff {V : Type*} [DecidableEq V] {r : ℕ}
    {E : Finset (GraphEdge V)} :
    E ∈ cliqueFamily V r ↔ ∃ S : Finset V, S.card = r ∧ cliqueEdges S ⊆ E := Iff.rfl

/-- For $2 \le r \le |V|$, the $r$-clique containment family is a nontrivial upper set. -/
theorem isNontrivialUpperSet_cliqueFamily {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr2 : 2 ≤ r) (hrV : r ≤ Fintype.card V) : IsNontrivialUpperSet (cliqueFamily V r) := by
  refine ⟨fun _ _ hSub ⟨S, hCard, hS⟩ ↦ ⟨S, hCard, hS.trans hSub⟩, ?_, ?_⟩
  · rintro ⟨S, hCard, hSub⟩
    have hZ : (cliqueEdges S).card = 0 := by rw [Finset.subset_empty.mp hSub, Finset.card_empty]
    rw [card_cliqueEdges, hCard] at hZ; exact (Nat.choose_pos hr2).ne' hZ
  · obtain ⟨S, _, hCard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (by simpa using hrV)
    exact ⟨S, hCard, Finset.subset_univ _⟩

/-- When $r = |V|$, the $r$-clique family equals the principal upper set of `cliqueEdges univ`. -/
lemma cliqueFamily_eq_principalUpper_of_card_eq {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : r = Fintype.card V) :
    cliqueFamily V r = principalUpper (cliqueEdges (Finset.univ : Finset V)) := by
  ext E; simp only [mem_cliqueFamily_iff, mem_principalUpper_iff]
  refine ⟨fun ⟨S, hCard, hSub⟩ ↦ ?_, fun hSub ↦ ⟨Finset.univ, by simpa using hr.symm, hSub⟩⟩
  rwa [← Finset.eq_univ_of_card S (hCard.trans hr)]

/-- For $r = |V|$, the $p$-biased measure of the spanning-clique family is $p^{\binom{r}{2}}$. -/
theorem pBiasedMeasure_cliqueFamily_eq_of_card_eq {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : r = Fintype.card V) (p : ℝ) :
    pBiasedMeasure p (cliqueFamily V r) = p ^ r.choose 2 := by
  rw [cliqueFamily_eq_principalUpper_of_card_eq hr, pBiasedMeasure_principalUpper,
    card_cliqueEdges, Finset.card_univ, ← hr]

/-- For $2 \le r = |V|$ and $\alpha \in (0, 1)$, the $\alpha$-threshold probability of the
spanning-clique family equals $\alpha^{1/\binom{r}{2}}$. -/
theorem thresholdProb_cliqueFamily_eq_of_card_eq {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr2 : 2 ≤ r) (hr : r = Fintype.card V) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    thresholdProb α (cliqueFamily V r) = α ^ (1 / ((r.choose 2 : ℕ) : ℝ)) := by
  have hNe : (cliqueEdges (Finset.univ : Finset V)).Nonempty := by
    rw [← Finset.card_pos, card_cliqueEdges, Finset.card_univ, ← hr]; exact Nat.choose_pos hr2
  rw [cliqueFamily_eq_principalUpper_of_card_eq hr, thresholdProb_principalUpper hα hNe,
    card_cliqueEdges, Finset.card_univ, ← hr]

/-- For $2 \le r = |V|$, the critical probability of the spanning-clique family equals
$(1/2)^{1/\binom{r}{2}}$. -/
theorem criticalProb_cliqueFamily_eq_of_card_eq {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr2 : 2 ≤ r) (hr : r = Fintype.card V) :
    criticalProb (cliqueFamily V r) = (1 / 2 : ℝ) ^ (1 / ((r.choose 2 : ℕ) : ℝ)) :=
  thresholdProb_cliqueFamily_eq_of_card_eq hr2 hr half_mem_Ioo

/-- Positive non-vacuity witness on `Fin 2`: a nontrivial upper set with critical probability
$1/2$. -/
lemma exists_isNontrivialUpperSet_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), IsNontrivialUpperSet ℱ ∧ criticalProb ℱ = 1 / 2 :=
  ⟨principalUpper {(0 : Fin 2)},
    isNontrivialUpperSet_principalUpper (Finset.singleton_nonempty 0),
    criticalProb_dictator (0 : Fin 2)⟩

/-- Negative separation witness on `Fin 2`: a nonempty set family that is not a nontrivial upper
set. -/
lemma exists_not_isNontrivialUpperSet_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), ℱ.Nonempty ∧ ¬ IsNontrivialUpperSet ℱ :=
  ⟨{∅}, ⟨∅, Set.mem_singleton ∅⟩, fun h ↦ h.empty_notMem (Set.mem_singleton ∅)⟩

/-- Positive junta witness on `Fin 2`: a nontrivial upper set depending only on coordinate `0`. -/
lemma exists_familyDependsOnlyOn_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), IsNontrivialUpperSet ℱ ∧ FamilyDependsOnlyOn {(0 : Fin 2)} ℱ :=
  ⟨principalUpper {(0 : Fin 2)},
    isNontrivialUpperSet_principalUpper (Finset.singleton_nonempty 0),
    familyDependsOnlyOn_principalUpper {(0 : Fin 2)}⟩

/-- Negative junta separation witness on `Fin 2`: a nontrivial upper set not depending only on
coordinate `1`. -/
lemma exists_not_familyDependsOnlyOn_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), IsNontrivialUpperSet ℱ ∧ ¬ FamilyDependsOnlyOn {(1 : Fin 2)} ℱ := by
  refine ⟨principalUpper {(0 : Fin 2)},
    isNontrivialUpperSet_principalUpper (Finset.singleton_nonempty 0), fun h ↦ ?_⟩
  have hEq := h (A := ∅) (B := {(0 : Fin 2)}) (by intro x hx; simp [Finset.mem_singleton.mp hx])
  simp at hEq
end CliqueFamily

end BooleanFunction
