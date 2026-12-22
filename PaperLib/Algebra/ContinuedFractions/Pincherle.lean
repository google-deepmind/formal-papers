module

public import PaperLib.Algebra.LinearRecurrence.ThreeTermDichotomy
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.ContinuedFractions.ConvergentsEquiv
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# General Continued Fraction Backward Evaluation and Pincherle's Theorem

This module develops general-field backward finite evaluation, continuant representation, and
**Pincherle's Theorem** for generalized continued fractions (`GenContFract`), proving both the
forward minimal-solution convergence theorem and the converse minimal-solution construction,
their diagonal-dominance specialization via
`PaperLib.Algebra.LinearRecurrence.ThreeTermDichotomy`, plus concrete golden-ratio positive and
sharpness witnesses.

## Main declarations

* `GenContFract.IsNonTerminating`, `GenContFract.isNonTerminating_def`,
  `GenContFract.isNonTerminating_iff`, `GenContFract.s_get?_ofStream`,
  `GenContFract.partNums_get?_ofStream`, `GenContFract.partDens_get?_ofStream`,
  `GenContFract.isNonTerminating_ofStream`: non-terminating continued fractions and infinite-stream
  accessors.
* `GenContFract.backwardEval`, `GenContFract.backwardEval_def`,
  `GenContFract.backwardEval_of_le`, `GenContFract.backwardEval_of_lt`,
  `GenContFract.backwardEval_self`, `GenContFract.backwardEval_zero_eq_convs'`,
  `GenContFract.convs_eq_convs'_of_ne_zero`,
  `GenContFract.convs_eq_convs'_of_backwardEval_ne_zero`: backward finite continued-fraction
  evaluation and general-field equivalence `g.convs n = g.convs' n` whenever all tail
  continued-fraction denominators do not vanish.
* `GenContFract.isShiftedRec_nums`, `GenContFract.isShiftedRec_dens`,
  `GenContFract.mul_partNum_zero_eq`, `GenContFract.pincherle_sub_convs_eq`,
  `GenContFract.neg_mul_partNum_zero_div_eq`: continuant recurrences, fundamental continuant
  representation, and Pincherle remainder identity.
* `GenContFract.tendsto_convs_of_minimal`, `GenContFract.tendsto_convs_eq_neg_div_of_minimal`,
  `GenContFract.pincherleSeq`, `GenContFract.pincherleSol`,
  `GenContFract.exists_minimal_of_tendsto_convs`: forward and converse Pincherle's theorem.
* `GenContFract.tendsto_convs_of_minimal_branch`,
  `GenContFract.minimal_of_tendsto_convs_diag_dom`: Pincherle convergence and converse minimality
  under diagonal dominance `2 * ‖a n‖ + 2 ≤ ‖b n‖`.
* `GenContFract.goldenRatio_tendsto_convs`, `GenContFract.goldenRatio_dominant_witness`,
  `GenContFract.diagDom_concrete_witness`: concrete golden-ratio positive and sharpness witnesses
  and diagonally-dominant witness.

## References

* David Berenstein, Upamanyu Moitra, *Analytic Bootstrap Solution for Quantum Mechanics on a
  Circle*, arXiv:2610.36031 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace GenContFract

/-! ### 1. Non-Terminating `GenContFract` and General-Field Backward Evaluation -/

section NonTerminating

variable {α : Type*}

/-- A generalized continued fraction is non-terminating if it does not terminate at any index
`n : ℕ`. -/
def IsNonTerminating (g : GenContFract α) : Prop :=
  ∀ n : ℕ, ¬ g.TerminatedAt n

/-- Definitional unfolding of `GenContFract.IsNonTerminating`. -/
theorem isNonTerminating_def (g : GenContFract α) :
    g.IsNonTerminating ↔ ∀ n : ℕ, ¬ g.TerminatedAt n :=
  Iff.rfl

/-- Pointwise characterization of `GenContFract.IsNonTerminating`. -/
@[simp, grind =]
theorem isNonTerminating_iff (g : GenContFract α) :
    g.IsNonTerminating ↔ ∀ n : ℕ, ¬ g.TerminatedAt n :=
  Iff.rfl

/-- Stream entry lookup for an infinite stream `Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩`. -/
theorem s_get?_ofStream (a b : ℕ → α) (n : ℕ) :
    (Stream'.Seq.ofStream fun k ↦ (⟨a k, b k⟩ : Pair α)).get? n = some ⟨a n, b n⟩ :=
  rfl

/-- Partial-numerator lookup for an infinite `GenContFract` backed by `Stream'.Seq.ofStream`. -/
theorem partNums_get?_ofStream (h : α) (a b : ℕ → α) (n : ℕ) :
    (⟨h, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract α).partNums.get? n =
      some (a n) :=
  rfl

/-- Partial-denominator lookup for an infinite `GenContFract` backed by `Stream'.Seq.ofStream`. -/
theorem partDens_get?_ofStream (h : α) (a b : ℕ → α) (n : ℕ) :
    (⟨h, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract α).partDens.get? n =
      some (b n) :=
  rfl

/-- Any generalized continued fraction backed by an infinite stream `Stream'.Seq.ofStream` is
non-terminating. -/
theorem isNonTerminating_ofStream (h : α) (a b : ℕ → α) :
    (⟨h, Stream'.Seq.ofStream fun n ↦ ⟨a n, b n⟩⟩ : GenContFract α).IsNonTerminating := by
  intro n hn
  rw [terminatedAt_iff_s_none, s_get?_ofStream] at hn
  contradiction

end NonTerminating

section BackwardEval

variable {K : Type*}

/-- Backward finite continued-fraction evaluation from depth `D`: `backwardEval a b D n` evaluates
the tail fraction from index `n` up to `D`, returning `0` for `D ≤ n` and
`a n / (b n + backwardEval a b D (n + 1))` for `n < D`. -/
def backwardEval [DivisionRing K] (a b : ℕ → K) (D n : ℕ) : K :=
  if n < D then a n / (b n + backwardEval a b D (n + 1)) else 0
termination_by D - n

/-- Definitional recursion equation for `GenContFract.backwardEval`. -/
theorem backwardEval_def [DivisionRing K] (a b : ℕ → K) (D n : ℕ) :
    backwardEval a b D n =
      if n < D then a n / (b n + backwardEval a b D (n + 1)) else 0 := by
  rw [backwardEval]

/-- Vanishing of `GenContFract.backwardEval a b D n` at or beyond the truncation depth `D ≤ n`. -/
@[simp]
theorem backwardEval_of_le [DivisionRing K] (a b : ℕ → K) {D n : ℕ} (h : D ≤ n) :
    backwardEval a b D n = 0 := by
  rw [backwardEval_def]
  by_cases hlt : n < D
  · exact (not_lt.mpr h hlt).elim
  · simp [hlt]

/-- Recursive step of `GenContFract.backwardEval a b D n` strictly below truncation depth
`n < D`. -/
@[simp]
theorem backwardEval_of_lt [DivisionRing K] (a b : ℕ → K) {D n : ℕ} (h : n < D) :
    backwardEval a b D n = a n / (b n + backwardEval a b D (n + 1)) := by
  rw [backwardEval_def]
  by_cases hlt : n < D
  · simp [hlt]
  · exact (hlt h).elim

/-- Boundary evaluation `GenContFract.backwardEval a b D D = 0`. -/
theorem backwardEval_self [DivisionRing K] (a b : ℕ → K) (D : ℕ) :
    backwardEval a b D D = 0 :=
  backwardEval_of_le a b le_rfl

private theorem backwardEval_eq_convs'Aux_drop [DivisionRing K] (a b : ℕ → K) (D : ℕ) :
    ∀ k ≤ D, backwardEval a b D k =
      convs'Aux ((Stream'.Seq.ofStream fun n ↦ ⟨a n, b n⟩).drop k) (D - k) := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [backwardEval_of_lt a b (by omega), show k + (d + 1) - k = d + 1 by omega]
    have hhead : ((Stream'.Seq.ofStream fun n ↦ (⟨a n, b n⟩ : Pair K)).drop k).head =
        some ⟨a k, b k⟩ := by rw [Stream'.Seq.head_dropn, s_get?_ofStream]
    rw [convs'Aux_succ_some hhead d]
    have ihk := ih (k + 1)
    rw [show k + 1 + d - (k + 1) = d by omega, ← show k + (d + 1) = k + 1 + d by omega] at ihk
    exact congrArg (fun x ↦ a k / (b k + x)) ihk

/-- Backward evaluation from index `0` up to depth `D` equals `convs' D` for the infinite
generalized continued fraction with head `0` and coefficients `(a n, b n)`. -/
theorem backwardEval_zero_eq_convs' [DivisionRing K] (a b : ℕ → K) (D : ℕ) :
    backwardEval a b D 0 =
      (⟨0, Stream'.Seq.ofStream fun n ↦ ⟨a n, b n⟩⟩ : GenContFract K).convs' D := by
  rw [backwardEval_eq_convs'Aux_drop a b D 0 (Nat.zero_le D)]
  simp [convs']

private theorem squashSeq_drop [DivisionRing K] (s : Stream'.Seq (Pair K)) :
    ∀ d m : ℕ, d ≤ m → (squashSeq s m).drop d = squashSeq (s.drop d) (m - d)
  | 0, m, _ => rfl
  | d + 1, m, hdm => by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [← Stream'.Seq.dropn_tail, squashSeq_succ_n_tail_eq_squashSeq_tail_n,
      squashSeq_drop s.tail d r (by omega), Stream'.Seq.dropn_tail,
      show r + 1 - (d + 1) = r - d by omega]

/-- Over any field `K`, the recurrence convergents `g.convs n` and direct fraction evaluations
`g.convs' n` coincide whenever all tail continued-fraction denominators up to `n` do not
vanish. -/
theorem convs_eq_convs'_of_ne_zero [Field K] (g : GenContFract K) (n : ℕ)
    (hden : ∀ k < n, ∀ gp : Pair K, g.s.get? k = some gp →
      gp.b + convs'Aux (g.s.drop (k + 1)) (n - k - 1) ≠ 0) :
    g.convs n = g.convs' n := by
  induction n generalizing g with
  | zero =>
    simp only [zeroth_conv_eq_h, zeroth_conv'_eq_h]
  | succ n ih =>
    set g' := squashGCF g n
    rw [succ_nth_conv'_eq_squashGCF_nth_conv']
    rcases Decidable.em (g.TerminatedAt n) with hterm | hnotterm
    · have hg' : squashGCF g n = g := squashGCF_eq_self_of_terminated hterm
      rw [convs_stable_of_terminated n.le_succ hterm, hg']
      refine ih g fun k hk gp hgk ↦ ?_
      have hdrop_term : (g.s.drop (k + 1)).TerminatedAt (n - k - 1) := by
        change (g.s.drop (k + 1)).get? (n - k - 1) = none
        rw [Stream'.Seq.drop_get?]
        have hidx : k + 1 + (n - k - 1) = n := by omega
        rw [hidx]
        exact hterm
      have haux := convs'Aux_stable_step_of_terminated hdrop_term
      have hsub : n + 1 - k - 1 = n - k - 1 + 1 := by omega
      have h0 := hden k (Nat.lt_succ_of_lt hk) gp hgk
      rwa [hsub, haux] at h0
    · obtain ⟨gp_n, hsn⟩ : ∃ gp_n, g.s.get? n = some gp_n :=
        Option.ne_none_iff_exists'.mp hnotterm
      have hpart : ∀ {b : K}, g.partDens.get? n = some b → b ≠ 0 := by
        intro b hb
        obtain ⟨gp', hgp', rfl⟩ := exists_s_b_of_partDen hb
        rw [hsn, Option.some.injEq] at hgp'
        subst hgp'
        have h0 := hden n (Nat.lt_succ_self n) gp_n hsn
        simpa using h0
      rw [succ_nth_conv_eq_squashGCF_nth_conv hpart]
      refine ih g' fun k hk gp' hgk' ↦ ?_
      rcases n with _ | m
      · exact (Nat.not_lt_zero k hk).elim
      · have hkm : k ≤ m := by omega
        rcases eq_or_lt_of_le hkm with rfl | hklt
        · obtain ⟨gp_k, hsk⟩ : ∃ gp_k, g.s.get? k = some gp_k :=
            g.s.ge_stable k.le_succ hsn
          have hsq : g'.s.get? k = some ⟨gp_k.a, gp_k.b + gp_n.a / gp_n.b⟩ :=
            squashSeq_nth_of_not_terminated hsk hsn
          rw [hsq, Option.some.injEq] at hgk'
          subst hgk'
          have h0 := hden k (by omega) gp_k hsk
          have hhead : (g.s.drop (k + 1)).head = some gp_n := by
            rw [Stream'.Seq.head_dropn]; exact hsn
          have hsub1 : k + 1 + 1 - k - 1 = 1 := by omega
          have hsub2 : k + 1 - k - 1 = 0 := by omega
          rw [hsub2, zeroth_conv'Aux_eq_zero, add_zero]
          rw [hsub1, convs'Aux_succ_some hhead 0, zeroth_conv'Aux_eq_zero, add_zero] at h0
          exact h0
        · have hgk : g.s.get? k = some gp' := by
            simpa [g', squashGCF_nth_of_lt hklt] using hgk'
          have hdrop : g'.s.drop (k + 1) = squashSeq (g.s.drop (k + 1)) (m - k - 1) :=
            squashSeq_drop g.s (k + 1) m (by omega)
          rw [hdrop]
          have hsub1 : m + 1 - k - 1 = (m - k - 1) + 1 := by omega
          have hsub2 : m + 1 + 1 - k - 1 = (m - k - 1) + 2 := by omega
          rw [hsub1, ← succ_succ_nth_conv'Aux_eq_succ_nth_conv'Aux_squashSeq, ← hsub2]
          exact hden k (by omega) gp' hgk

/-- Over any field `K`, for an infinite generalized continued fraction with coefficients `(a, b)`,
`convs n = convs' n` whenever backward-evaluation denominators `b k + backwardEval a b n (k + 1)`
for `k < n` do not vanish. -/
theorem convs_eq_convs'_of_backwardEval_ne_zero [Field K] (h : K) (a b : ℕ → K) (n : ℕ)
    (hden : ∀ k < n, b k + backwardEval a b n (k + 1) ≠ 0) :
    (⟨h, Stream'.Seq.ofStream fun m ↦ ⟨a m, b m⟩⟩ : GenContFract K).convs n =
      (⟨h, Stream'.Seq.ofStream fun m ↦ ⟨a m, b m⟩⟩ : GenContFract K).convs' n := by
  refine convs_eq_convs'_of_ne_zero _ n fun k hk gp hgk ↦ ?_
  rw [s_get?_ofStream, Option.some.injEq] at hgk
  subst hgk
  have hb := backwardEval_eq_convs'Aux_drop a b n (k + 1) (by omega)
  have hsub : n - (k + 1) = n - k - 1 := by omega
  rw [hsub] at hb
  rw [← hb]
  exact hden k hk

end BackwardEval

/-! ### 2. Continuant Recurrences and Fundamental Continuant Representation -/

section ContinuantRep

variable {K : Type*}

/-- The continuant numerators `g.nums` of `g = ⟨h, Stream'.Seq.ofStream fun n ↦ ⟨a n, b n⟩⟩`
satisfy `LinearRecurrence.IsShiftedRec a b`. -/
theorem isShiftedRec_nums [DivisionRing K] (h : K) (a b : ℕ → K) :
    LinearRecurrence.IsShiftedRec a b
      (⟨h, Stream'.Seq.ofStream fun n ↦ ⟨a n, b n⟩⟩ : GenContFract K).nums := by
  refine (LinearRecurrence.isShiftedRec_iff a b _).mpr fun n hn ↦ ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact nums_recurrence (g := ⟨h, Stream'.Seq.ofStream fun n ↦ ⟨a n, b n⟩⟩)
    (s_get?_ofStream a b (k + 1)) rfl rfl

/-- The continuant denominators `g.dens` of `g = ⟨h, Stream'.Seq.ofStream fun n ↦ ⟨a n, b n⟩⟩`
satisfy `LinearRecurrence.IsShiftedRec a b`. -/
theorem isShiftedRec_dens [DivisionRing K] (h : K) (a b : ℕ → K) :
    LinearRecurrence.IsShiftedRec a b
      (⟨h, Stream'.Seq.ofStream fun n ↦ ⟨a n, b n⟩⟩ : GenContFract K).dens := by
  refine (LinearRecurrence.isShiftedRec_iff a b _).mpr fun n hn ↦ ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact dens_recurrence (g := ⟨h, Stream'.Seq.ofStream fun n ↦ ⟨a n, b n⟩⟩)
    (s_get?_ofStream a b (k + 1)) rfl rfl

/-- Fundamental continuant representation: for any solution `y : ℤ → K` of `IsThreeTermRec a b y`
and any `n : ℕ` (without requiring `a 0 ≠ 0`),
`a 0 * y ((n : ℤ) - 1) = a 0 * y (-1) * g.dens n + (y 0 - b 0 * y (-1)) * g.nums n`. -/
theorem mul_partNum_zero_eq [Field K] (a b : ℕ → K) (y : ℤ → K)
    (hy : LinearRecurrence.IsThreeTermRec a b y) (n : ℕ) :
    a 0 * y ((n : ℤ) - 1) =
      a 0 * y (-1) * (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).dens n +
      (y 0 - b 0 * y (-1)) *
        (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).nums n := by
  set g : GenContFract K := ⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k
    · simp [g]
    · have hnum1 : g.nums 1 = a 0 := by
        simpa [g] using first_num_eq (g := g) (s_get?_ofStream a b 0)
      have hden1 : g.dens 1 = b 0 := by
        simpa [g] using first_den_eq (g := g) (s_get?_ofStream a b 0)
      have hcast0 : (((1 : ℕ) : ℤ) - 1) = 0 := rfl
      rw [hcast0, hnum1, hden1]; ring
    · have ih0 := ih k (by omega)
      have ih1 := ih (k + 1) (by omega)
      have hrec : y (k + 1) = b (k + 1) * y k + a (k + 1) * y ((k : ℤ) - 1) := by
        have h := (LinearRecurrence.isThreeTermRec_iff a b y).mp hy (k + 1) (by omega)
        have h1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
        have h2 : (((k + 1 : ℕ) : ℤ) - 2) = (k : ℤ) - 1 := by omega
        rwa [h1, h2] at h
      have hnum : g.nums (k + 2) = b (k + 1) * g.nums (k + 1) + a (k + 1) * g.nums k := by
        simpa using (LinearRecurrence.isShiftedRec_iff _ _ _).mp
          (isShiftedRec_nums (0 : K) a b) (k + 1) (by omega)
      have hden : g.dens (k + 2) = b (k + 1) * g.dens (k + 1) + a (k + 1) * g.dens k := by
        simpa using (LinearRecurrence.isShiftedRec_iff _ _ _).mp
          (isShiftedRec_dens (0 : K) a b) (k + 1) (by omega)
      have hcast : (((k + 2 : ℕ) : ℤ) - 1) = (k + 1 : ℤ) := by omega
      have hcast1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
      rw [hcast1] at ih1
      rw [hcast, hrec, hnum, hden]
      have h1 : a 0 * (b (k + 1) * y k + a (k + 1) * y ((k : ℤ) - 1)) =
          b (k + 1) * (a 0 * y k) + a (k + 1) * (a 0 * y ((k : ℤ) - 1)) := by ring
      rw [h1, ih1, ih0]
      ring

/-- Exact Pincherle remainder identity: whenever `y 0 - b 0 * y (-1) ≠ 0` and `g.dens n ≠ 0`,
`-(a 0 * y (-1)) / (y 0 - b 0 * y (-1)) - g.convs n` equals
`-(a 0 * y ((n : ℤ) - 1)) / ((y 0 - b 0 * y (-1)) * g.dens n)`. -/
theorem pincherle_sub_convs_eq [Field K] (a b : ℕ → K) (y : ℤ → K)
    (hy : LinearRecurrence.IsThreeTermRec a b y)
    (hden : y 0 - b 0 * y (-1) ≠ 0) (n : ℕ)
    (hdens : (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).dens n ≠ 0) :
    -(a 0 * y (-1)) / (y 0 - b 0 * y (-1)) -
        (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).convs n =
      -(a 0 * y ((n : ℤ) - 1)) /
        ((y 0 - b 0 * y (-1)) *
          (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).dens n) := by
  set g : GenContFract K := ⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩
  have hrep : a 0 * y ((n : ℤ) - 1) =
      a 0 * y (-1) * g.dens n + (y 0 - b 0 * y (-1)) * g.nums n :=
    mul_partNum_zero_eq a b y hy n
  rw [conv_eq_num_div_den, div_sub_div _ _ hden hdens,
    div_eq_div_iff (mul_ne_zero hden hdens) (mul_ne_zero hden hdens)]
  have hnum : -(a 0 * y (-1)) * g.dens n - (y 0 - b 0 * y (-1)) * g.nums n =
      -(a 0 * y ((n : ℤ) - 1)) := by
    rw [hrep]; ring
  rw [hnum]

/-- Identification of the Pincherle limit expression `-(a 0 * y (-1)) / (y 0 - b 0 * y (-1))` with
`-y (-1) / y (-2)` when the three-term recurrence holds at `m = 0`
(`y 0 = b 0 * y (-1) + a 0 * y (-2)`), `a 0 ≠ 0`, and `y (-2) ≠ 0`. -/
theorem neg_mul_partNum_zero_div_eq [Field K] (a b : ℕ → K) (y : ℤ → K)
    (ha0 : a 0 ≠ 0) (hy0 : y 0 = b 0 * y (-1) + a 0 * y (-2)) (hy2 : y (-2) ≠ 0) :
    -(a 0 * y (-1)) / (y 0 - b 0 * y (-1)) = -y (-1) / y (-2) := by
  have hsub : y 0 - b 0 * y (-1) = a 0 * y (-2) := by rw [hy0]; ring
  rw [hsub]
  field_simp [ha0, hy2]

end ContinuantRep

/-! ### 3. Pincherle's Theorem — Forward and Converse Directions -/

section Pincherle

variable {K : Type*}

/-- **Pincherle's Theorem (Forward Direction)**: Over any normed field `K`, if `y : ℤ → K` solves
the three-term recurrence `IsThreeTermRec a b y` with `y 0 - b 0 * y (-1) ≠ 0`, `g.dens n ≠ 0`
eventually, and `y ((n : ℤ) - 1) / g.dens n → 0` as `n → ∞`, then the continued fraction
convergents `g.convs n` converge to `-(a 0 * y (-1)) / (y 0 - b 0 * y (-1))`. -/
theorem tendsto_convs_of_minimal [NormedField K] (a b : ℕ → K) (y : ℤ → K)
    (hy : LinearRecurrence.IsThreeTermRec a b y)
    (hden : y 0 - b 0 * y (-1) ≠ 0)
    (hdens : ∀ᶠ n in atTop,
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).dens n ≠ 0)
    (hmin : Tendsto
      (fun n : ℕ ↦ y ((n : ℤ) - 1) /
        (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).dens n)
      atTop (𝓝 0)) :
    Tendsto
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).convs
      atTop (𝓝 (-(a 0 * y (-1)) / (y 0 - b 0 * y (-1)))) := by
  set g : GenContFract K := ⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩
  set L : K := -(a 0 * y (-1)) / (y 0 - b 0 * y (-1))
  set c : K := -a 0 / (y 0 - b 0 * y (-1))
  have hmul : Tendsto (fun n : ℕ ↦ c * (y ((n : ℤ) - 1) / g.dens n)) atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul hmin
  rw [mul_zero] at hmul
  have hsub : Tendsto (fun n : ℕ ↦ L - g.convs n) atTop (𝓝 0) := by
    refine hmul.congr' ?_
    filter_upwards [hdens] with n hn
    rw [pincherle_sub_convs_eq a b y hy hden n hn]
    dsimp only [c, g] at hn ⊢
    field_simp [hden, hn]
  have hconv : Tendsto (fun n : ℕ ↦ L - (L - g.convs n)) atTop (𝓝 (L - 0)) :=
    tendsto_const_nhds.sub hsub
  simpa only [sub_sub_cancel, sub_zero] using hconv

/-- **Pincherle's Theorem (Forward Ratio Corollary)**: When `y` also satisfies the `m = 0`
recurrence `y 0 = b 0 * y (-1) + a 0 * y (-2)` with `a 0 ≠ 0` and `y (-2) ≠ 0`, `g.convs` converges
to `-y (-1) / y (-2)`. -/
theorem tendsto_convs_eq_neg_div_of_minimal [NormedField K] (a b : ℕ → K) (y : ℤ → K)
    (ha0 : a 0 ≠ 0) (hy : LinearRecurrence.IsThreeTermRec a b y)
    (hy0 : y 0 = b 0 * y (-1) + a 0 * y (-2)) (hy2 : y (-2) ≠ 0)
    (hdens : ∀ᶠ n in atTop,
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).dens n ≠ 0)
    (hmin : Tendsto
      (fun n : ℕ ↦ y ((n : ℤ) - 1) /
        (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).dens n)
      atTop (𝓝 0)) :
    Tendsto
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).convs
      atTop (𝓝 (-y (-1) / y (-2))) := by
  have hden : y 0 - b 0 * y (-1) ≠ 0 := by
    have hsub : y 0 - b 0 * y (-1) = a 0 * y (-2) := by rw [hy0]; ring
    rw [hsub]
    exact mul_ne_zero ha0 hy2
  have hlim := tendsto_convs_of_minimal a b y hy hden hdens hmin
  rwa [neg_mul_partNum_zero_div_eq a b y ha0 hy0 hy2] at hlim

/-- Auxiliary `ℕ`-indexed sequence for the converse of Pincherle's theorem, with
`pincherleSeq a b L 0 = L`, `pincherleSeq a b L 1 = b 0 * L - a 0`, and
`pincherleSeq a b L (n + 2) = b (n + 1) * pincherleSeq a b L (n + 1) + a (n + 1) * ...`. -/
def pincherleSeq [Ring K] (a b : ℕ → K) (L : K) : ℕ → K
  | 0 => L
  | 1 => b 0 * L - a 0
  | n + 2 => b (n + 1) * pincherleSeq a b L (n + 1) + a (n + 1) * pincherleSeq a b L n

/-- Structural recursion equation for `GenContFract.pincherleSeq`. -/
theorem pincherleSeq_def [Ring K] (a b : ℕ → K) (L : K) (n : ℕ) :
    pincherleSeq a b L n = match n with
      | 0 => L
      | 1 => b 0 * L - a 0
      | k + 2 =>
          b (k + 1) * pincherleSeq a b L (k + 1) + a (k + 1) * pincherleSeq a b L k := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Zeroth value `pincherleSeq a b L 0 = L`. -/
@[simp, grind =]
theorem pincherleSeq_zero [Ring K] (a b : ℕ → K) (L : K) :
    pincherleSeq a b L 0 = L := by
  rfl

/-- First value `pincherleSeq a b L 1 = b 0 * L - a 0`. -/
@[simp, grind =]
theorem pincherleSeq_one [Ring K] (a b : ℕ → K) (L : K) :
    pincherleSeq a b L 1 = b 0 * L - a 0 := by
  rfl

/-- Recurrence step for `GenContFract.pincherleSeq`. -/
@[simp, grind =]
theorem pincherleSeq_succ_succ [Ring K] (a b : ℕ → K) (L : K) (n : ℕ) :
    pincherleSeq a b L (n + 2) =
      b (n + 1) * pincherleSeq a b L (n + 1) + a (n + 1) * pincherleSeq a b L n := by
  rfl

/-- Canonical `ℤ`-indexed recurrence solution associated with a limit `L` in the converse of
Pincherle's theorem: `y (-1) = L`, `y 0 = b 0 * L - a 0`, `y m = b m * y (m - 1) + a m * y (m - 2)`
for `m ≥ 1`, and `y k = 0` for `k < -1`. -/
def pincherleSol [Ring K] (a b : ℕ → K) (L : K) (k : ℤ) : K :=
  if -1 ≤ k then pincherleSeq a b L (k + 1).toNat else 0

/-- Definitional unfolding of `GenContFract.pincherleSol`. -/
theorem pincherleSol_def [Ring K] (a b : ℕ → K) (L : K) (k : ℤ) :
    pincherleSol a b L k = if -1 ≤ k then pincherleSeq a b L (k + 1).toNat else 0 := by
  rw [pincherleSol]

/-- Pointwise evaluation of `GenContFract.pincherleSol`. -/
@[simp, grind =]
theorem pincherleSol_apply [Ring K] (a b : ℕ → K) (L : K) (k : ℤ) :
    pincherleSol a b L k = if -1 ≤ k then pincherleSeq a b L (k + 1).toNat else 0 := by
  rw [pincherleSol]

/-- Vanishing of `GenContFract.pincherleSol a b L k` for `k < -1`. -/
theorem pincherleSol_of_lt_neg_one [Ring K] (a b : ℕ → K) (L : K) {k : ℤ} (hk : k < -1) :
    pincherleSol a b L k = 0 := by
  rw [pincherleSol_apply]
  split_ifs with hle
  · exact (not_le.mpr hk hle).elim
  · rfl

/-- Initial value `pincherleSol a b L (-1) = L`. -/
theorem pincherleSol_neg_one [Ring K] (a b : ℕ → K) (L : K) :
    pincherleSol a b L (-1) = L := by
  simp [pincherleSol_apply]

/-- Initial value `pincherleSol a b L 0 = b 0 * L - a 0`. -/
theorem pincherleSol_zero [Ring K] (a b : ℕ → K) (L : K) :
    pincherleSol a b L 0 = b 0 * L - a 0 := by
  simp [pincherleSol_apply]

/-- Shifted identification `pincherleSol a b L ((n : ℤ) - 1) = pincherleSeq a b L n`. -/
theorem pincherleSol_nat_sub_one [Ring K] (a b : ℕ → K) (L : K) (n : ℕ) :
    pincherleSol a b L ((n : ℤ) - 1) = pincherleSeq a b L n := by
  rw [pincherleSol_apply]
  have hle : (-1 : ℤ) ≤ (n : ℤ) - 1 := by omega
  simp [hle]

/-- The canonical converse Pincherle solution `pincherleSol a b L` satisfies
`IsThreeTermRec a b`. -/
theorem isThreeTermRec_pincherleSol [Ring K] (a b : ℕ → K) (L : K) :
    LinearRecurrence.IsThreeTermRec a b (pincherleSol a b L) := by
  rw [LinearRecurrence.isThreeTermRec_iff]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h2 : (((k + 1 : ℕ) : ℤ) - 2) = (k : ℤ) - 1 := by omega
  have h0 : ((k + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) - 1 := by omega
  rw [h2]
  nth_rw 1 [h0]
  simp only [pincherleSol_nat_sub_one]
  exact pincherleSeq_succ_succ a b L k

/-- Exact remainder identity for the canonical converse Pincherle solution `pincherleSol a b L`:
whenever `a 0 ≠ 0` and `g.dens n ≠ 0`,
`pincherleSol a b L ((n : ℤ) - 1) / g.dens n = L - g.convs n`. -/
theorem pincherleSol_div_dens_eq [Field K] (a b : ℕ → K) (L : K) (ha0 : a 0 ≠ 0) (n : ℕ)
    (hdens : (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).dens n ≠ 0) :
    let g : GenContFract K := ⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩
    pincherleSol a b L ((n : ℤ) - 1) / g.dens n = L - g.convs n := by
  intro g
  set y := pincherleSol a b L
  have hy : LinearRecurrence.IsThreeTermRec a b y := isThreeTermRec_pincherleSol a b L
  have hden : y 0 - b 0 * y (-1) = -a 0 := by
    simp [y]
  have hden_ne : y 0 - b 0 * y (-1) ≠ 0 := by
    rw [hden]
    exact neg_ne_zero.mpr ha0
  have hL : -(a 0 * y (-1)) / (y 0 - b 0 * y (-1)) = L := by
    rw [hden]
    simp only [y, pincherleSol_neg_one]
    field_simp [ha0]
  have hsub := pincherle_sub_convs_eq a b y hy hden_ne n hdens
  rw [hL, hden] at hsub
  dsimp only [g] at hsub ⊢
  rw [hsub]
  field_simp [ha0, hdens]

/-- **Pincherle's Theorem (Converse Direction)**: Over any normed field `K`, if `a 0 ≠ 0`,
`g.dens n ≠ 0` eventually, and `g.convs n → L` as `n → ∞`, then the canonical sequence
`y = pincherleSol a b L` satisfies `IsThreeTermRec a b y`, `y (-1) = L`, `y 0 = b 0 * L - a 0`,
`y k = 0` for `k < -1`, `y 0 - b 0 * y (-1) = -a 0`,
`y ((n : ℤ) - 1) / g.dens n = L - g.convs n` whenever `g.dens n ≠ 0`, and
`y ((n : ℤ) - 1) / g.dens n → 0` as `n → ∞`. -/
theorem exists_minimal_of_tendsto_convs [NormedField K] (a b : ℕ → K) {L : K}
    (ha0 : a 0 ≠ 0)
    (hdens : ∀ᶠ n in atTop,
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).dens n ≠ 0)
    (hconv : Tendsto
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).convs
      atTop (𝓝 L)) :
    let g : GenContFract K := ⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩
    ∃ y : ℤ → K,
      LinearRecurrence.IsThreeTermRec a b y ∧
      y (-1) = L ∧
      y 0 = b 0 * L - a 0 ∧
      (∀ k : ℤ, k < -1 → y k = 0) ∧
      y 0 - b 0 * y (-1) = -a 0 ∧
      (∀ n : ℕ, g.dens n ≠ 0 → y ((n : ℤ) - 1) / g.dens n = L - g.convs n) ∧
      Tendsto (fun n : ℕ ↦ y ((n : ℤ) - 1) / g.dens n) atTop (𝓝 0) := by
  intro g
  refine ⟨pincherleSol a b L, isThreeTermRec_pincherleSol a b L, pincherleSol_neg_one a b L,
    pincherleSol_zero a b L, fun k hk ↦ pincherleSol_of_lt_neg_one a b L hk,
    by simp, fun n hn ↦ pincherleSol_div_dens_eq a b L ha0 n hn, ?_⟩
  have hsub : Tendsto (fun n : ℕ ↦ L - g.convs n) atTop (𝓝 (L - L)) :=
    tendsto_const_nhds.sub hconv
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [hdens] with n hn
  exact (pincherleSol_div_dens_eq a b L ha0 n hn).symm

end Pincherle

/-! ### 4. Pincherle Convergence and Minimality under Diagonal Dominance -/

section DiagonallyDominant

variable {K : Type*} [NormedField K]

/-- **Pincherle Convergence from Minimal Branch under Diagonal Dominance**: Under
`∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖` and `∀ n, a n ≠ 0`, if `y : ℤ → K` satisfies
`IsThreeTermRec a b y` with `y 0 - b 0 * y (-1) ≠ 0` and `n ↦ y ((n : ℤ) - 1)` is bounded, then
`g.dens` lies in the dominant branch `(a)`, `‖g.dens n‖ → +∞`, `y ((n : ℤ) - 1) / g.dens n → 0`,
and `g.convs n → -(a 0 * y (-1)) / (y 0 - b 0 * y (-1))`. -/
theorem tendsto_convs_of_minimal_branch {a b : ℕ → K} {y : ℤ → K} {M₀ : ℕ}
    (hdom : ∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖) (ha : ∀ n, a n ≠ 0)
    (hy : LinearRecurrence.IsThreeTermRec a b y) (hy0 : y 0 - b 0 * y (-1) ≠ 0)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖y ((n : ℤ) - 1)‖ ≤ C) :
    let g : GenContFract K := ⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩
    (∃ m₀ ≥ max M₀ 1, ∀ n ≥ m₀,
      (‖b n‖ - ‖a n‖) * ‖g.dens n‖ ≤ ‖g.dens (n + 1)‖ ∧ g.dens n ≠ 0) ∧
    Tendsto (fun n ↦ ‖g.dens n‖) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ y ((n : ℤ) - 1) / g.dens n) atTop (𝓝 0) ∧
    Tendsto g.convs atTop (𝓝 (-(a 0 * y (-1)) / (y 0 - b 0 * y (-1)))) := by
  intro g
  set x : ℕ → K := fun n ↦ y ((n : ℤ) - 1)
  have hx : LinearRecurrence.IsShiftedRec a b x :=
    (LinearRecurrence.isShiftedRec_iff_isThreeTermRec a b y).mpr hy
  have hxb : ∀ n ≥ max M₀ 1,
      ‖x n‖ ≤ ‖x (n - 1)‖ ∧ (‖b n‖ - 1) * ‖x n‖ ≤ ‖a n‖ * ‖x (n - 1)‖ := by
    rcases LinearRecurrence.dichotomy_of_diag_dom hdom hx with hxa | hxb
    · obtain ⟨C, hC⟩ := hbdd
      obtain ⟨htend, _⟩ := LinearRecurrence.tendsto_norm_atTop_of_branch_a hdom hxa
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htend (C + 1))
      exfalso; linarith [hN N le_rfl, hC N]
    · exact hxb
  have hden_rec : LinearRecurrence.IsShiftedRec a b (fun n ↦ g.dens n) :=
    isShiftedRec_dens (0 : K) a b
  have hcas : LinearRecurrence.casoratian x (fun n ↦ g.dens n) 0 ≠ 0 := by
    have hden0 : g.dens 0 = 1 := zeroth_den_eq_one
    have hden1 : g.dens 1 = b 0 := first_den_eq (g := g) (s_get?_ofStream a b 0)
    have hcas_eq :
        LinearRecurrence.casoratian x (fun n ↦ g.dens n) 0 = -(y 0 - b 0 * y (-1)) := by
      have h0 : ((0 : ℕ) : ℤ) - 1 = -1 := rfl
      have h1 : ((0 + 1 : ℕ) : ℤ) - 1 = 0 := rfl
      rw [LinearRecurrence.casoratian_apply]; dsimp only [x]; rw [h0, h1, hden0, hden1]; ring
    rw [hcas_eq]; exact neg_ne_zero.mpr hy0
  have hden_a : ∃ m₀ ≥ max M₀ 1, ∀ n ≥ m₀,
      (‖b n‖ - ‖a n‖) * ‖g.dens n‖ ≤ ‖g.dens (n + 1)‖ ∧ g.dens n ≠ 0 := by
    rcases LinearRecurrence.dichotomy_of_diag_dom hdom hden_rec with hda | hdb
    · exact hda
    · exact (LinearRecurrence.not_both_branch_b_of_casoratian_ne_zero
        hdom ha hx hden_rec hcas hxb hdb).elim
  obtain ⟨htend_den, hne_den⟩ := LinearRecurrence.tendsto_norm_atTop_of_branch_a hdom hden_a
  have hmin : Tendsto (fun n : ℕ ↦ y ((n : ℤ) - 1) / g.dens n) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hbdd
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hzero : Tendsto (fun n : ℕ ↦ C / ‖g.dens n‖) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htend_den
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [norm_div]
    exact div_le_div_of_nonneg_right (hC n) (norm_nonneg _)
  exact ⟨hden_a, htend_den, hmin, tendsto_convs_of_minimal a b y hy hy0 hne_den hmin⟩

private lemma dens_branch_a_of_tendsto_convs {a b : ℕ → K} {L : K} {M₀ : ℕ}
    (hdom : ∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖) (ha : ∀ n, a n ≠ 0)
    (hconv : Tendsto
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).convs
      atTop (𝓝 L)) :
    let g : GenContFract K := ⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩
    ∃ m₀ ≥ max M₀ 1, ∀ n ≥ m₀,
      (‖b n‖ - ‖a n‖) * ‖g.dens n‖ ≤ ‖g.dens (n + 1)‖ ∧ g.dens n ≠ 0 := by
  intro g
  have hnum_rec : LinearRecurrence.IsShiftedRec a b (fun n ↦ g.nums n) :=
    isShiftedRec_nums (0 : K) a b
  have hden_rec : LinearRecurrence.IsShiftedRec a b (fun n ↦ g.dens n) :=
    isShiftedRec_dens (0 : K) a b
  have hcas_nd :
      LinearRecurrence.casoratian (fun n ↦ g.nums n) (fun n ↦ g.dens n) 0 ≠ 0 := by
    have hnum0 : g.nums 0 = 0 := zeroth_num_eq_h
    have hden0 : g.dens 0 = 1 := zeroth_den_eq_one
    have hnum1 : g.nums 1 = a 0 := by
      have h1 := first_num_eq (g := g) (s_get?_ofStream a b 0)
      change g.nums 1 = b 0 * 0 + a 0 at h1; rw [h1]; ring
    have hden1 : g.dens 1 = b 0 := first_den_eq (g := g) (s_get?_ofStream a b 0)
    rw [LinearRecurrence.casoratian_apply, hnum0, hden0, hnum1, hden1]; simp [ha 0]
  rcases LinearRecurrence.dichotomy_of_diag_dom hdom hden_rec with hda | hdb
  · exact hda
  · exfalso
    have hnum_a : ∃ m₀ ≥ max M₀ 1, ∀ n ≥ m₀,
        (‖b n‖ - ‖a n‖) * ‖g.nums n‖ ≤ ‖g.nums (n + 1)‖ ∧ g.nums n ≠ 0 := by
      rcases LinearRecurrence.dichotomy_of_diag_dom hdom hnum_rec with hna | hnb
      · exact hna
      · exact (LinearRecurrence.not_both_branch_b_of_casoratian_ne_zero
          hdom ha hnum_rec hden_rec hcas_nd hnb hdb).elim
    obtain ⟨htend_num, _⟩ := LinearRecurrence.tendsto_norm_atTop_of_branch_a hdom hnum_a
    set N₀ := max M₀ 1
    have hden_mono : ∀ n ≥ N₀, ‖g.dens n‖ ≤ ‖g.dens N₀‖ := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := (hdb (N₀ + k + 1) (by omega)).1
        simp only [Nat.add_sub_cancel] at h1
        have hassoc : N₀ + (k + 1) = N₀ + k + 1 := by omega
        rw [hassoc]; exact h1.trans (ih (by omega))
    have hden_pos : ∀ n ≥ N₀, 0 < ‖g.dens n‖ := by
      intro n hn
      by_contra! hle
      have hzero : g.dens n = 0 := norm_le_zero_iff.mp hle
      have hprev_ne : g.dens (n - 1) ≠ 0 := by
        intro hprev
        have hcas_prev := LinearRecurrence.casoratian_eq_prod hnum_rec hden_rec (n - 1)
        have hsub : n - 1 + 1 = n := by omega
        have hleft :
            LinearRecurrence.casoratian (fun k ↦ g.nums k) (fun k ↦ g.dens k) (n - 1) = 0 := by
          rw [LinearRecurrence.casoratian_apply, hsub, hprev, hzero]; ring
        have hright_ne :
            LinearRecurrence.casoratian (fun k ↦ g.nums k) (fun k ↦ g.dens k) 0 *
              ∏ k ∈ Finset.range (n - 1), (-a (k + 1)) ≠ 0 :=
          mul_ne_zero hcas_nd (Finset.prod_ne_zero_iff.mpr fun k _ ↦ neg_ne_zero.mpr (ha _))
        exact hright_ne (hcas_prev.symm.trans hleft)
      have hnext_eq : g.dens (n + 1) = a n * g.dens (n - 1) := by
        have hrec : g.dens (n + 1) = b n * g.dens n + a n * g.dens (n - 1) :=
          (LinearRecurrence.isShiftedRec_iff _ _ _).mp hden_rec n (by omega)
        rw [hrec, hzero]; ring
      have hnext_ne : g.dens (n + 1) ≠ 0 := by rw [hnext_eq]; exact mul_ne_zero (ha n) hprev_ne
      have hle_next := (hdb (n + 1) (by omega)).1
      simp only [Nat.add_sub_cancel, hzero, norm_zero] at hle_next
      exact hnext_ne (norm_le_zero_iff.mp hle_next)
    have hconv_atTop : Tendsto (fun n ↦ ‖g.convs n‖) atTop atTop := by
      rw [tendsto_atTop]; intro R
      have hdenN_pos : 0 < ‖g.dens N₀‖ := hden_pos N₀ le_rfl
      obtain ⟨M₁, hM₁⟩ :=
        eventually_atTop.mp (tendsto_atTop.mp htend_num (max R 0 * ‖g.dens N₀‖))
      refine eventually_atTop.mpr ⟨max N₀ M₁, fun n hn ↦ ?_⟩
      rw [conv_eq_num_div_den, norm_div]
      have h1 : max R 0 * ‖g.dens N₀‖ ≤ ‖g.nums n‖ := hM₁ n (by omega)
      have h2 : ‖g.dens n‖ ≤ ‖g.dens N₀‖ := hden_mono n (by omega)
      have h3 : 0 < ‖g.dens n‖ := hden_pos n (by omega)
      have h4 : max R 0 * ‖g.dens n‖ ≤ ‖g.nums n‖ :=
        (mul_le_mul_of_nonneg_left h2 (le_max_right R 0)).trans h1
      exact (le_max_left R 0).trans ((le_div_iff₀ h3).mpr h4)
    have hconv_norm : Tendsto (fun n ↦ ‖g.convs n‖) atTop (𝓝 ‖L‖) := hconv.norm
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hconv_atTop (‖L‖ + 1))
    obtain ⟨M₂, hM₂⟩ :=
      eventually_atTop.mp ((tendsto_order.1 hconv_norm).2 (‖L‖ + 1) (by linarith))
    set M := max M₁ M₂
    linarith [hM₁ M (le_max_left M₁ M₂), hM₂ M (le_max_right M₁ M₂)]

private lemma pincherleSol_bdd_of_branch_a {a b : ℕ → K} {L : K} {M₀ : ℕ}
    (hdom : ∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖) (ha : ∀ n, a n ≠ 0)
    (hconv : Tendsto
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).convs
      atTop (𝓝 L))
    (hden_a : ∃ m₀ ≥ max M₀ 1, ∀ n ≥ m₀,
      (‖b n‖ - ‖a n‖) *
        ‖(⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).dens n‖ ≤
        ‖(⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).dens (n + 1)‖ ∧
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).dens n ≠ 0) :
    ∃ C : ℝ, ∀ n : ℕ, ‖pincherleSol a b L ((n : ℤ) - 1)‖ ≤ C := by
  set g : GenContFract K := ⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩
  set y : ℤ → K := pincherleSol a b L
  set x : ℕ → K := fun n ↦ y ((n : ℤ) - 1)
  obtain ⟨m₀, hm₀, hden_branch⟩ := hden_a
  obtain ⟨_, hden_ne_ev⟩ :=
    LinearRecurrence.tendsto_norm_atTop_of_branch_a hdom ⟨m₀, hm₀, hden_branch⟩
  have hmin_tend : Tendsto (fun n : ℕ ↦ x n / g.dens n) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ L - g.convs n) atTop (𝓝 (L - L)) :=
      tendsto_const_nhds.sub hconv
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [hden_ne_ev] with n hn
    exact (pincherleSol_div_dens_eq a b L (ha 0) n hn).symm
  have hy_rec : LinearRecurrence.IsThreeTermRec a b y := isThreeTermRec_pincherleSol a b L
  have hx_rec : LinearRecurrence.IsShiftedRec a b x :=
    (LinearRecurrence.isShiftedRec_iff_isThreeTermRec a b y).mpr hy_rec
  have hden_rec : LinearRecurrence.IsShiftedRec a b (fun n ↦ g.dens n) :=
    isShiftedRec_dens (0 : K) a b
  have hcas_xd : LinearRecurrence.casoratian x (fun n ↦ g.dens n) 0 = a 0 := by
    have hden0 : g.dens 0 = 1 := zeroth_den_eq_one
    have hden1 : g.dens 1 = b 0 := first_den_eq (g := g) (s_get?_ofStream a b 0)
    have h0 : ((0 : ℕ) : ℤ) - 1 = -1 := rfl
    have h1 : ((0 + 1 : ℕ) : ℤ) - 1 = 0 := rfl
    rw [LinearRecurrence.casoratian_apply]; dsimp only [x, y]
    rw [h0, h1, pincherleSol_neg_one, pincherleSol_zero, hden0, hden1]
    ring
  have hprod_bound : ∀ k ≥ m₀,
      (∏ i ∈ Finset.Ico m₀ (k + 1), ‖a i‖) * ‖g.dens m₀‖ ≤ ‖g.dens (k + 1)‖ := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      rw [Nat.Ico_succ_singleton, Finset.prod_singleton]
      have hdom0 := hdom m₀ (by omega)
      have hle0 : ‖a m₀‖ ≤ ‖b m₀‖ - ‖a m₀‖ := by linarith [norm_nonneg (a m₀)]
      exact (mul_le_mul_of_nonneg_right hle0 (norm_nonneg _)).trans (hden_branch m₀ le_rfl).1
    | succ d ih =>
      have hsplit : Finset.Ico m₀ (m₀ + (d + 1) + 1) =
          insert (m₀ + d + 1) (Finset.Ico m₀ (m₀ + d + 1)) := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      have hdomd := hdom (m₀ + d + 1) (by omega)
      have hled : ‖a (m₀ + d + 1)‖ ≤ ‖b (m₀ + d + 1)‖ - ‖a (m₀ + d + 1)‖ := by
        linarith [norm_nonneg (a (m₀ + d + 1))]
      have hassoc : m₀ + (d + 1) + 1 = m₀ + d + 1 + 1 := by omega
      rw [hassoc]
      have hm1 := mul_le_mul_of_nonneg_left ih (norm_nonneg (a (m₀ + d + 1)))
      have hm2 := mul_le_mul_of_nonneg_right hled (norm_nonneg (g.dens (m₀ + d + 1)))
      have hstep := (hden_branch (m₀ + d + 1) (by omega)).1
      have heq : ‖a (m₀ + d + 1)‖ * (∏ i ∈ Finset.Ico m₀ (m₀ + d + 1), ‖a i‖) * ‖g.dens m₀‖ =
          ‖a (m₀ + d + 1)‖ * ((∏ i ∈ Finset.Ico m₀ (m₀ + d + 1), ‖a i‖) * ‖g.dens m₀‖) := by ring
      linarith
  have hden_ge_pow : ∀ n ≥ m₀, ∀ k ≥ n, (2 : ℝ) ^ (k - n) * ‖g.dens n‖ ≤ ‖g.dens k‖ := by
    intro n hn k hnk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk; clear hnk
    simp only [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      have hdomd := hdom (n + d) (by omega)
      have h2 : (2 : ℝ) ≤ ‖b (n + d)‖ - ‖a (n + d)‖ := by linarith [norm_nonneg (a (n + d))]
      have hassoc : n + (d + 1) = n + d + 1 := by omega
      rw [hassoc]
      have hm1 := mul_le_mul h2 ih (by positivity) (by positivity)
      have hstep := (hden_branch (n + d) (by omega)).1
      have heq : (2 : ℝ) ^ (d + 1) * ‖g.dens n‖ = 2 * ((2 : ℝ) ^ d * ‖g.dens n‖) := by ring
      linarith
  set C₀ : ℝ := (∏ i ∈ Finset.range m₀, ‖a i‖) / ‖g.dens m₀‖
  have hstep_diff : ∀ n ≥ m₀, ∀ k ≥ n,
      ‖x k / g.dens k - x (k + 1) / g.dens (k + 1)‖ ≤
        C₀ * (1 / 2 : ℝ) ^ (k - n) / ‖g.dens n‖ := by
    intro n hn k hnk
    have hBk_ne : g.dens k ≠ 0 := (hden_branch k (by omega)).2
    have hBk1_ne : g.dens (k + 1) ≠ 0 := (hden_branch (k + 1) (by omega)).2
    have hBk_pos : 0 < ‖g.dens k‖ := norm_pos_iff.mpr hBk_ne
    have hBk1_pos : 0 < ‖g.dens (k + 1)‖ := norm_pos_iff.mpr hBk1_ne
    have hBm0_pos : 0 < ‖g.dens m₀‖ := norm_pos_iff.mpr (hden_branch m₀ le_rfl).2
    have hBn_pos : 0 < ‖g.dens n‖ := norm_pos_iff.mpr (hden_branch n hn).2
    have hdiff_eq : x k / g.dens k - x (k + 1) / g.dens (k + 1) =
        LinearRecurrence.casoratian x (fun m ↦ g.dens m) k / (g.dens k * g.dens (k + 1)) := by
      rw [LinearRecurrence.casoratian_apply, div_sub_div _ _ hBk_ne hBk1_ne,
        div_eq_div_iff (mul_ne_zero hBk_ne hBk1_ne) (mul_ne_zero hBk_ne hBk1_ne)]
    rw [hdiff_eq, norm_div, norm_mul]
    have hcas_k :
        ‖LinearRecurrence.casoratian x (fun m ↦ g.dens m) k‖ =
          ∏ i ∈ Finset.range (k + 1), ‖a i‖ := by
      rw [LinearRecurrence.casoratian_eq_prod hx_rec hden_rec k, hcas_xd, norm_mul, norm_prod]
      simp only [norm_neg]; rw [Finset.prod_range_succ']; ring
    rw [hcas_k]
    have hsplit_a : ∏ i ∈ Finset.range (k + 1), ‖a i‖ =
        (∏ i ∈ Finset.range m₀, ‖a i‖) * (∏ i ∈ Finset.Ico m₀ (k + 1), ‖a i‖) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.prod_Ico_consecutive (fun i ↦ ‖a i‖) (Nat.zero_le m₀) (by omega)).symm
    rw [hsplit_a]
    have hpb := hprod_bound k (by omega)
    have hpowk := hden_ge_pow n hn k hnk
    have hC0_nn : 0 ≤ C₀ := by positivity
    have h1 : (∏ i ∈ Finset.range m₀, ‖a i‖) * (∏ i ∈ Finset.Ico m₀ (k + 1), ‖a i‖) /
        (‖g.dens k‖ * ‖g.dens (k + 1)‖) ≤ C₀ / ‖g.dens k‖ := by
      rw [div_le_div_iff₀ (mul_pos hBk_pos hBk1_pos) hBk_pos]
      have hC0 : C₀ * ‖g.dens m₀‖ = ∏ i ∈ Finset.range m₀, ‖a i‖ := div_mul_cancel₀ _ hBm0_pos.ne'
      have hmul_le : C₀ * ((∏ i ∈ Finset.Ico m₀ (k + 1), ‖a i‖) * ‖g.dens m₀‖) * ‖g.dens k‖ ≤
          C₀ * ‖g.dens (k + 1)‖ * ‖g.dens k‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpb hC0_nn) hBk_pos.le
      have heq1 : (∏ i ∈ Finset.range m₀, ‖a i‖) * (∏ i ∈ Finset.Ico m₀ (k + 1), ‖a i‖) *
          ‖g.dens k‖ = C₀ * ((∏ i ∈ Finset.Ico m₀ (k + 1), ‖a i‖) * ‖g.dens m₀‖) * ‖g.dens k‖ := by
        rw [← hC0]; ring
      have heq2 : C₀ * ‖g.dens (k + 1)‖ * ‖g.dens k‖ = C₀ * (‖g.dens k‖ * ‖g.dens (k + 1)‖) := by
        ring
      linarith
    have h2 : C₀ / ‖g.dens k‖ ≤ C₀ * (1 / 2 : ℝ) ^ (k - n) / ‖g.dens n‖ := by
      rw [div_le_div_iff₀ hBk_pos hBn_pos]
      have hhalf2 : (1 / 2 : ℝ) ^ (k - n) * (2 : ℝ) ^ (k - n) = 1 := by rw [← mul_pow]; norm_num
      have hmul_le : C₀ * ((1 / 2 : ℝ) ^ (k - n) * ((2 : ℝ) ^ (k - n) * ‖g.dens n‖)) ≤
          C₀ * ((1 / 2 : ℝ) ^ (k - n) * ‖g.dens k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowk (by positivity)) hC0_nn
      have heq1 : C₀ * ‖g.dens n‖ =
          C₀ * ((1 / 2 : ℝ) ^ (k - n) * ((2 : ℝ) ^ (k - n) * ‖g.dens n‖)) := by
        rw [← mul_assoc, ← mul_assoc, mul_assoc C₀, hhalf2, mul_one]
      have heq2 : C₀ * ((1 / 2 : ℝ) ^ (k - n) * ‖g.dens k‖) =
          C₀ * (1 / 2 : ℝ) ^ (k - n) * ‖g.dens k‖ := by ring
      linarith
    exact h1.trans h2
  have hxbdd_tail : ∀ n ≥ m₀, ‖x n‖ ≤ 2 * C₀ := by
    intro n hn
    have hBn_pos : 0 < ‖g.dens n‖ := norm_pos_iff.mpr (hden_branch n hn).2
    have hlim_norm : Tendsto (fun N : ℕ ↦ ‖x n / g.dens n - x N / g.dens N‖)
        atTop (𝓝 ‖x n / g.dens n - 0‖) := (tendsto_const_nhds.sub hmin_tend).norm
    rw [sub_zero] at hlim_norm
    have hev_le : ∀ᶠ N in atTop, ‖x n / g.dens n - x N / g.dens N‖ ≤ 2 * C₀ / ‖g.dens n‖ := by
      refine eventually_atTop.mpr ⟨n, fun N hNn ↦ ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNn
      have htel : x n / g.dens n - x (n + d) / g.dens (n + d) =
          ∑ i ∈ Finset.range d,
            (x (n + i) / g.dens (n + i) - x (n + i + 1) / g.dens (n + i + 1)) := by
        symm
        simpa [Nat.add_assoc] using Finset.sum_range_sub' (fun i ↦ x (n + i) / g.dens (n + i)) d
      rw [htel]
      have hsum_le : ‖∑ i ∈ Finset.range d,
            (x (n + i) / g.dens (n + i) - x (n + i + 1) / g.dens (n + i + 1))‖ ≤
          ∑ i ∈ Finset.range d, C₀ * (1 / 2 : ℝ) ^ i / ‖g.dens n‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        simpa [Nat.add_sub_cancel_left] using hstep_diff n hn (n + i) (by omega)
      have hgeom : (∑ i ∈ Finset.range d, C₀ * (1 / 2 : ℝ) ^ i / ‖g.dens n‖) ≤
          2 * C₀ / ‖g.dens n‖ := by
        have hfact : (∑ i ∈ Finset.range d, C₀ * (1 / 2 : ℝ) ^ i / ‖g.dens n‖) =
            (C₀ / ‖g.dens n‖) * ∑ i ∈ Finset.range d, (1 / 2 : ℝ) ^ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        have hgs : (∑ i ∈ Finset.range d, (1 / 2 : ℝ) ^ i) ≤ 2 := by
          rw [geom_sum_eq (by norm_num)]
          have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ d := by positivity
          have hgs_eq : ((1 / 2 : ℝ) ^ d - 1) / (1 / 2 - 1 : ℝ) = 2 - 2 * (1 / 2 : ℝ) ^ d := by
            ring
          rw [hgs_eq]; linarith
        have hC0_nn : 0 ≤ C₀ / ‖g.dens n‖ := by positivity
        have hmul := mul_le_mul_of_nonneg_left hgs hC0_nn
        have heq : (C₀ / ‖g.dens n‖) * 2 = 2 * C₀ / ‖g.dens n‖ := by ring
        linarith
      exact hsum_le.trans hgeom
    have hdiv_le : ‖x n / g.dens n‖ ≤ 2 * C₀ / ‖g.dens n‖ := le_of_tendsto hlim_norm hev_le
    rw [norm_div, div_le_div_iff_of_pos_right hBn_pos] at hdiv_le
    exact hdiv_le
  refine ⟨max (2 * C₀) ((Finset.range (m₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun k ↦ ‖x k‖), fun n ↦ ?_⟩
  rcases le_or_gt m₀ n with hn | hn
  · exact (hxbdd_tail n hn).trans (le_max_left _ _)
  · exact (Finset.le_sup' (fun k ↦ ‖x k‖) (Finset.mem_range.mpr (by omega))).trans
      (le_max_right _ _)

/-- **Converse Minimality under Diagonal Dominance**: Under `∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖`
and `∀ n, a n ≠ 0`, if `g.convs n → L` as `n → ∞`, then `g.dens` lies in the dominant branch `(a)`
and the canonical converse Pincherle solution `y = pincherleSol a b L` lies in the minimal branch
`(b)`. -/
theorem minimal_of_tendsto_convs_diag_dom {a b : ℕ → K} {L : K} {M₀ : ℕ}
    (hdom : ∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖) (ha : ∀ n, a n ≠ 0)
    (hconv : Tendsto
      (⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩ : GenContFract K).convs
      atTop (𝓝 L)) :
    let g : GenContFract K := ⟨0, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩
    let y : ℤ → K := pincherleSol a b L
    (∃ m₀ ≥ max M₀ 1, ∀ n ≥ m₀,
      (‖b n‖ - ‖a n‖) * ‖g.dens n‖ ≤ ‖g.dens (n + 1)‖ ∧ g.dens n ≠ 0) ∧
    (∀ n ≥ max M₀ 1,
      ‖y ((n : ℤ) - 1)‖ ≤ ‖y ((n : ℤ) - 2)‖ ∧
      (‖b n‖ - 1) * ‖y ((n : ℤ) - 1)‖ ≤ ‖a n‖ * ‖y ((n : ℤ) - 2)‖) := by
  intro g y
  have hden_a := dens_branch_a_of_tendsto_convs hdom ha hconv
  refine ⟨hden_a, ?_⟩
  obtain ⟨C, hC⟩ := pincherleSol_bdd_of_branch_a hdom ha hconv hden_a
  set x : ℕ → K := fun n ↦ y ((n : ℤ) - 1)
  have hx_rec : LinearRecurrence.IsShiftedRec a b x :=
    (LinearRecurrence.isShiftedRec_iff_isThreeTermRec a b y).mpr
      (isThreeTermRec_pincherleSol a b L)
  rcases LinearRecurrence.dichotomy_of_diag_dom hdom hx_rec with hxa | hxb
  · obtain ⟨htend, _⟩ := LinearRecurrence.tendsto_norm_atTop_of_branch_a hdom hxa
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htend (C + 1))
    exfalso; linarith [hN N le_rfl, hC N]
  · intro n hn
    have hcast : (((n - 1 : ℕ) : ℤ) - 1) = (n : ℤ) - 2 := by omega
    simpa [x, hcast] using hxb n hn

end DiagonallyDominant

/-! ### 5. Concrete Positive and Sharpness Witnesses -/

section Witnesses

private lemma zpow_witness_props {r a b : ℝ} (ha0 : a ≠ 0) (hr0 : r ≠ 0)
    (hr : r ^ 2 = b * r + a) :
    let y : ℤ → ℝ := fun k ↦ r ^ k
    LinearRecurrence.IsThreeTermRec (fun _ ↦ a) (fun _ ↦ b) y ∧
    y 0 = b * y (-1) + a * y (-2) ∧
    y (-2) ≠ 0 ∧
    y 0 - b * y (-1) ≠ 0 ∧
    -y (-1) / y (-2) = -r := by
  intro y
  have hy_rec : LinearRecurrence.IsThreeTermRec (fun _ : ℕ ↦ a) (fun _ : ℕ ↦ b) y := by
    rw [LinearRecurrence.isThreeTermRec_iff]
    intro m _
    have h2 : (m : ℤ) - 1 = ((m : ℤ) - 2) + 1 := by omega
    have h1 : (m : ℤ) = ((m : ℤ) - 2) + 2 := by omega
    dsimp only [y]
    rw [h2, h1, zpow_add₀ hr0 _ 2, zpow_add₀ hr0 _ 1]
    norm_num [hr]; ring
  have hy0 : y 0 = b * y (-1) + a * y (-2) := by
    dsimp only [y]
    have h0 : (0 : ℤ) = -2 + 2 := rfl
    have h1 : (-1 : ℤ) = -2 + 1 := rfl
    rw [h0, h1, zpow_add₀ hr0 (-2) 2, zpow_add₀ hr0 (-2) 1]
    norm_num [hr]; ring
  have hy2 : y (-2) ≠ 0 := zpow_ne_zero (-2) hr0
  have hy0_ne : y 0 - b * y (-1) ≠ 0 := by
    have hsub : y 0 - b * y (-1) = a * y (-2) := by rw [hy0]; ring
    rw [hsub]; exact mul_ne_zero ha0 hy2
  have hratio : -y (-1) / y (-2) = -r := by
    dsimp only [y]
    have h1 : (-1 : ℤ) = -2 + 1 := rfl
    rw [h1, zpow_add₀ hr0 (-2) 1]
    field_simp [hy2]
  exact ⟨hy_rec, hy0, hy2, hy0_ne, hratio⟩

private lemma abs_zpow_sub_one_eq {r : ℝ} (hr0 : r ≠ 0) (n : ℕ) :
    |r ^ ((n : ℤ) - 1)| = |r| ^ n / |r| := by
  rw [zpow_sub₀ hr0 (n : ℤ) 1, abs_div]
  have hzp : |r ^ (n : ℤ)| = |r| ^ n := by simp
  rw [hzp]; simp

private lemma one_lt_sqrt_five_lt_three : 1 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Concrete Positive Witness (Golden Ratio)**: For the regular continued fraction
`a n = 1, b n = 1` over `ℝ`, the minimal Fibonacci-power solution
`y k = ((1 - Real.sqrt 5) / 2) ^ k` satisfies `IsThreeTermRec`, `y 0 = 1 * y (-1) + 1 * y (-2)`,
`y (-2) ≠ 0`, `-y (-1) / y (-2) = (Real.sqrt 5 - 1) / 2`, and
`g.convs n → (Real.sqrt 5 - 1) / 2`. -/
theorem goldenRatio_tendsto_convs :
    let g : GenContFract ℝ := ⟨0, Stream'.Seq.ofStream fun _ ↦ ⟨1, 1⟩⟩
    let ψ : ℝ := (1 - Real.sqrt 5) / 2
    let y : ℤ → ℝ := fun k ↦ ψ ^ k
    LinearRecurrence.IsThreeTermRec (fun _ ↦ 1) (fun _ ↦ 1) y ∧
    y 0 = 1 * y (-1) + 1 * y (-2) ∧
    y (-2) ≠ 0 ∧
    -y (-1) / y (-2) = (Real.sqrt 5 - 1) / 2 ∧
    Tendsto g.convs atTop (𝓝 ((Real.sqrt 5 - 1) / 2)) := by
  intro g ψ y
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hψ_sq : ψ ^ 2 = 1 * ψ + 1 := by dsimp [ψ]; ring_nf; rw [hsq5]; ring
  have hψ_ne : ψ ≠ 0 := fun h ↦ by rw [h] at hψ_sq; norm_num at hψ_sq
  obtain ⟨hy_rec, hy0, hy2, _, hratio⟩ := zpow_witness_props one_ne_zero hψ_ne hψ_sq
  have hratio' : -y (-1) / y (-2) = (Real.sqrt 5 - 1) / 2 := by rw [hratio]; dsimp [ψ]; ring
  have hden_ge : ∀ n : ℕ, 1 ≤ g.dens n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | k
      · simp [g]
      · have h1 : g.dens 1 = 1 := by
          simpa [g] using first_den_eq (g := g) (s_get?_ofStream (fun _ : ℕ ↦ (1 : ℝ))
            (fun _ ↦ 1) 0)
        linarith
      · have h2 : g.dens (k + 2) = 1 * g.dens (k + 1) + 1 * g.dens k := by
          simpa [g] using (LinearRecurrence.isShiftedRec_iff _ _ _).mp
            (isShiftedRec_dens (0 : ℝ) (fun _ ↦ 1) (fun _ ↦ 1)) (k + 1) (by omega)
        linarith [ih k (by omega), ih (k + 1) (by omega)]
  have hψ_abs : |ψ| < 1 := by
    obtain ⟨hgt, hlt⟩ := one_lt_sqrt_five_lt_three
    dsimp [ψ]; rw [abs_lt]; constructor <;> linarith
  have hmin : Tendsto (fun n : ℕ ↦ y ((n : ℤ) - 1) / g.dens n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ |ψ| ^ n / |ψ|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg ψ) hψ_abs).div_const |ψ|
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_div]
    dsimp [y]
    rw [abs_zpow_sub_one_eq hψ_ne n]
    exact div_le_self (by positivity) ((hden_ge n).trans (le_abs_self _))
  have hdens_ne : ∀ᶠ n in atTop, g.dens n ≠ 0 :=
    eventually_atTop.mpr ⟨0, fun n _ ↦ by linarith [hden_ge n]⟩
  have htend := tendsto_convs_eq_neg_div_of_minimal (fun _ ↦ 1) (fun _ ↦ 1) y one_ne_zero
    hy_rec hy0 hy2 hdens_ne hmin
  rw [hratio'] at htend
  exact ⟨hy_rec, hy0, hy2, hratio', htend⟩

/-- **Concrete Sharpness Witness (Dominant Fibonacci Solution)**: For the same continued fraction
`a n = 1, b n = 1` over `ℝ`, the dominant Fibonacci-power solution
`y k = ((1 + Real.sqrt 5) / 2) ^ k` solves the recurrence and satisfies
`y 0 = 1 * y (-1) + 1 * y (-2)` and `y (-2) ≠ 0`, yet produces a different candidate ratio
`-y (-1) / y (-2) ≠ (Real.sqrt 5 - 1) / 2`, showing the minimality condition in Pincherle's
theorem is sharp. -/
theorem goldenRatio_dominant_witness :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let y : ℤ → ℝ := fun k ↦ φ ^ k
    LinearRecurrence.IsThreeTermRec (fun _ ↦ 1) (fun _ ↦ 1) y ∧
    y 0 = 1 * y (-1) + 1 * y (-2) ∧
    y (-2) ≠ 0 ∧
    y 0 - 1 * y (-1) ≠ 0 ∧
    -y (-1) / y (-2) ≠ (Real.sqrt 5 - 1) / 2 := by
  intro φ y
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_sq : φ ^ 2 = 1 * φ + 1 := by dsimp [φ]; ring_nf; rw [hsq5]; ring
  have hφ_ne : φ ≠ 0 := fun h ↦ by rw [h] at hφ_sq; norm_num at hφ_sq
  obtain ⟨hy_rec, hy0, hy2, hy0_ne, hratio⟩ := zpow_witness_props one_ne_zero hφ_ne hφ_sq
  refine ⟨hy_rec, hy0, hy2, hy0_ne, fun heq ↦ ?_⟩
  rw [hratio] at heq
  have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  dsimp [φ] at heq; linarith

/-- **Concrete Diagonally-Dominant Witness**: For `a n = 1, b n = 4` over `ℝ`
(`2 * ‖a n‖ + 2 = 4 ≤ ‖b n‖`), the minimal solution `y k = (2 - Real.sqrt 5) ^ k` yields
dominant denominator growth and convergence `g.convs n → Real.sqrt 5 - 2`. -/
theorem diagDom_concrete_witness :
    let g : GenContFract ℝ := ⟨0, Stream'.Seq.ofStream fun _ ↦ ⟨1, 4⟩⟩
    (∃ m₀ ≥ 1, ∀ n ≥ m₀,
      (‖(4 : ℝ)‖ - ‖(1 : ℝ)‖) * ‖g.dens n‖ ≤ ‖g.dens (n + 1)‖ ∧ g.dens n ≠ 0) ∧
    Tendsto (fun n ↦ ‖g.dens n‖) atTop atTop ∧
    Tendsto g.convs atTop (𝓝 (Real.sqrt 5 - 2)) := by
  intro g
  set r : ℝ := 2 - Real.sqrt 5
  set y : ℤ → ℝ := fun k ↦ r ^ k
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr_sq : r ^ 2 = 4 * r + 1 := by dsimp [r]; ring_nf; rw [hsq5]; ring
  have hr_ne : r ≠ 0 := fun h ↦ by rw [h] at hr_sq; norm_num at hr_sq
  obtain ⟨hy_rec, hy0, hy2, hy0_ne, hratio⟩ := zpow_witness_props one_ne_zero hr_ne hr_sq
  have hr_abs : |r| ≤ 1 := by
    obtain ⟨hgt, hlt⟩ := one_lt_sqrt_five_lt_three
    dsimp [r]; rw [abs_le]; constructor <;> linarith
  have hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖y ((n : ℤ) - 1)‖ ≤ C := by
    refine ⟨|r|⁻¹, fun n ↦ ?_⟩
    have habs : |r ^ ((n : ℤ) - 1)| = |r| ^ n / |r| := by
      dsimp [r]; exact abs_zpow_sub_one_eq hr_ne n
    change |r ^ ((n : ℤ) - 1)| ≤ |r|⁻¹
    rw [habs, div_eq_mul_inv]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg r) hr_abs)
      (inv_nonneg.mpr (abs_nonneg r))
  have hdom : ∀ n ≥ 0, 2 * ‖(1 : ℝ)‖ + 2 ≤ ‖(4 : ℝ)‖ := fun _ _ ↦ by norm_num
  have hres := tendsto_convs_of_minimal_branch
    hdom (fun _ ↦ one_ne_zero) hy_rec hy0_ne hbdd
  have hlim_eq : -(1 * y (-1)) / (y 0 - 4 * y (-1)) = Real.sqrt 5 - 2 := by
    rw [neg_mul_partNum_zero_div_eq (fun _ ↦ 1) (fun _ ↦ 4) y one_ne_zero hy0 hy2, hratio]
    dsimp [r]; ring
  rw [hlim_eq] at hres
  exact ⟨by simpa using hres.1, hres.2.1, hres.2.2.2⟩

end Witnesses

end GenContFract
