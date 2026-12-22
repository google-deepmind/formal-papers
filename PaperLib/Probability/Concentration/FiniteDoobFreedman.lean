module

public import PaperLib.Topology.MetricSpace.NaorNeimanAssouad.WeightedLocalLemma
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Product Doob–Freedman Concentration and Conditional LLL Averaging

This module provides finite-product martingale concentration inequalities and conditional Lovász
Local Lemma averaging tools built over `Metric.NaorNeiman.configWeight`,
`Metric.NaorNeiman.IsProbWeight`, and `Metric.NaorNeiman.weightedPiProb`:

- `ProbabilityTheory.doobCondVar`: the predictable quadratic variation (sum of conditional
  step variances) of the coordinate-exposure Doob martingale on `∀ i : Fin m, α i`.
- `ProbabilityTheory.prodDist_doob_freedman_mgf`,
  `ProbabilityTheory.prodDist_doob_freedman_upper_tail`, and
  `ProbabilityTheory.prodDist_doob_freedman_abs_tail`: Freedman exponential MGF bound and
  one- and two-sided tail inequalities under bounded coordinate differences.
- `ProbabilityTheory.boolProbWeight`, `ProbabilityTheory.condExpectSuffix`,
  `ProbabilityTheory.doobCondVar_bool_le`, `ProbabilityTheory.doobCondVar_bool_linear_le`,
  `ProbabilityTheory.doobCondVar_le_sum_sq`, `ProbabilityTheory.prodDist_bernoulli_abs_tail`,
  and `ProbabilityTheory.bernoulliBool_sum_upper_tail`: specialized Boolean product variance
  bounds and Bernstein/Freedman concentration inequalities.
- `ProbabilityTheory.weightedPiProb_good_le_of_localLemma`,
  `ProbabilityTheory.weightedPiProb_and_good_le_of_localLemma`, and
  `ProbabilityTheory.exists_forall_not_and_sum_le_of_weightedPiProb_localLemma`: symmetric
  Lovász Local Lemma conditional probability bounds and linear averaging under standard Lean
  axioms.

## References

* Anish Gupta, *A rate for the average vacancy of uniformly random matchings in linear
  hypergraphs*, arXiv:2609.26133 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

open Finset Metric.NaorNeiman

section Helpers

private lemma exp_le_one_add_sq {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

private def piFinSuccEquiv {m : ℕ} (α : Fin (m + 1) → Type*) :
    (∀ i : Fin (m + 1), α i) ≃ (∀ i : Fin m, α i.castSucc) × α (Fin.last m) where
  toFun ω := (fun i ↦ ω i.castSucc, ω (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  left_inv ω := by
    funext i
    refine Fin.lastCases ?_ (fun _ ↦ by simp) i
    simp
  right_inv p := by
    rcases p with ⟨η, a⟩
    apply Prod.ext
    · funext i; simp
    · simp

private lemma sum_piFinSucc {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)]
    (F : (∀ i : Fin (m + 1), α i) → ℝ) :
    (∑ ω : ∀ i : Fin (m + 1), α i, F ω) =
      ∑ η : ∀ i : Fin m, α i.castSucc, ∑ a : α (Fin.last m), F (Fin.snoc η a) := by
  rw [← Fintype.sum_equiv (piFinSuccEquiv α).symm _ F (fun _ ↦ rfl), Fintype.sum_prod_type]
  rfl

private lemma configWeight_snoc {m : ℕ} {α : Fin (m + 1) → Type*}
    (w : ∀ i : Fin (m + 1), α i → ℝ) (η : ∀ i : Fin m, α i.castSucc)
    (a : α (Fin.last m)) :
    configWeight w (Fin.snoc η a) =
      configWeight (fun i : Fin m ↦ w i.castSucc) η * w (Fin.last m) a := by
  simp only [configWeight_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma snoc_update_castSucc {m : ℕ} {α : Fin (m + 1) → Type*}
    (η : ∀ i : Fin m, α i.castSucc) (i : Fin m) (u : α i.castSucc)
    (a : α (Fin.last m)) :
    Fin.snoc (Function.update η i u) a =
      Function.update (Fin.snoc η a) i.castSucc u := by
  funext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · have hne : Fin.last m ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
    simp [Function.update, hne]
  · by_cases hk : k = i
    · subst hk; simp [Function.update]
    · have hne : k.castSucc ≠ i.castSucc := fun h ↦ hk (Fin.castSucc_inj.mp h)
      simp [Function.update, hk, hne]

private lemma snoc_eq_update_last {m : ℕ} {α : Fin (m + 1) → Type*}
    (η : ∀ i : Fin m, α i.castSucc) (a b : α (Fin.last m)) :
    Fin.snoc η b = Function.update (Fin.snoc η a) (Fin.last m) b := by
  funext j
  refine Fin.lastCases (by simp [Function.update]) (fun _ ↦ by
    simp [Function.update, Fin.castSucc_ne_last]) j

private lemma isProbWeight_castSucc {m : ℕ} {α : Fin (m + 1) → Type*}
    [∀ i, Fintype (α i)] {w : ∀ i : Fin (m + 1), α i → ℝ} (hw : IsProbWeight w) :
    IsProbWeight (fun i : Fin m ↦ w i.castSucc) :=
  ⟨fun i b ↦ hw.1 i.castSucc b, fun i ↦ hw.2 i.castSucc⟩

private lemma nonneg_of_lip_isProbWeight {m : ℕ} {α : Fin (m + 1) → Type*}
    [∀ i, Fintype (α i)] {w : ∀ i : Fin (m + 1), α i → ℝ} (hw : IsProbWeight w)
    (X : (∀ i : Fin (m + 1), α i) → ℝ) {b : ℝ}
    (hdiff : ∀ i ω a a', |X (Function.update ω i a) - X (Function.update ω i a')| ≤ b) :
    0 ≤ b := by
  have hne : ∀ i : Fin (m + 1), Nonempty (α i) := by
    intro i
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 := hw.2 i
    simp at h0
  let ω : ∀ i : Fin (m + 1), α i := fun i ↦ Classical.arbitrary (α i)
  exact (abs_nonneg _).trans (hdiff (Fin.last m) ω (ω (Fin.last m)) (ω (Fin.last m)))

end Helpers

section DoobFreedman

/-- Conditional variance (predictable quadratic variation) of the coordinate-exposure Doob
martingale for `X : (∀ i : Fin m, α i) → ℝ` under product coordinate weights
`w : ∀ i : Fin m, α i → ℝ`, evaluated at configuration `ω`. -/
noncomputable def doobCondVar :
    ∀ {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)],
      (∀ i : Fin m, α i → ℝ) → ((∀ i : Fin m, α i) → ℝ) → (∀ i : Fin m, α i) → ℝ
  | 0, _, _, _, _, _ => 0
  | m + 1, α, _, w, X, ω =>
    let ω' : ∀ i : Fin m, α i.castSucc := fun i ↦ ω i.castSucc
    let g : (∀ i : Fin m, α i.castSucc) → ℝ :=
      fun η ↦ ∑ a : α (Fin.last m), w (Fin.last m) a * X (Fin.snoc η a)
    let lastVar : ℝ :=
      ∑ a : α (Fin.last m), w (Fin.last m) a * (X (Fin.snoc ω' a) - g ω') ^ 2
    doobCondVar (fun i ↦ w i.castSucc) g ω' + lastVar

/-- Base-case evaluation of `doobCondVar` on length-`0` product spaces. -/
@[simp]
theorem doobCondVar_zero {α : Fin 0 → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin 0, α i → ℝ) (X : (∀ i : Fin 0, α i) → ℝ) (ω : ∀ i : Fin 0, α i) :
    doobCondVar w X ω = 0 := by
  unfold doobCondVar; rfl

/-- Recursive splitting of `doobCondVar` into prefix conditional variance and last-step variance. -/
theorem doobCondVar_succ {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin (m + 1), α i → ℝ) (X : (∀ i : Fin (m + 1), α i) → ℝ)
    (ω : ∀ i : Fin (m + 1), α i) :
    doobCondVar w X ω =
      doobCondVar (fun i ↦ w i.castSucc)
        (fun η ↦ ∑ a : α (Fin.last m), w (Fin.last m) a * X (Fin.snoc η a))
        (fun i ↦ ω i.castSucc) +
      ∑ a : α (Fin.last m), w (Fin.last m) a *
        (X (Fin.snoc (fun i ↦ ω i.castSucc) a) -
          ∑ b : α (Fin.last m), w (Fin.last m) b *
            X (Fin.snoc (fun i ↦ ω i.castSucc) b)) ^ 2 := by
  conv_lhs => unfold doobCondVar

private lemma doobCondVar_congr_aux :
    ∀ {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
      (w : ∀ i : Fin m, α i → ℝ) {X Y : (∀ i : Fin m, α i) → ℝ},
      (∀ η, X η = Y η) → ∀ ω, doobCondVar w X ω = doobCondVar w Y ω
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, α, _, w, X, Y, hXY, ω => by
    rw [doobCondVar_succ, doobCondVar_succ]
    have hg : ∀ η : ∀ i : Fin m, α i.castSucc,
        (∑ a : α (Fin.last m), w (Fin.last m) a * X (Fin.snoc η a)) =
          ∑ a : α (Fin.last m), w (Fin.last m) a * Y (Fin.snoc η a) := fun η ↦
      Finset.sum_congr rfl fun a _ ↦ by rw [hXY]
    congr 1
    · exact doobCondVar_congr_aux (fun i ↦ w i.castSucc) hg (fun i ↦ ω i.castSucc)
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hXY, hg]

/-- Congruence of `doobCondVar` under pointwise-equal observables. -/
theorem doobCondVar_congr {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin m, α i → ℝ) {X Y : (∀ i : Fin m, α i) → ℝ}
    (hXY : ∀ η, X η = Y η) (ω : ∀ i : Fin m, α i) :
    doobCondVar w X ω = doobCondVar w Y ω :=
  doobCondVar_congr_aux w hXY ω

private lemma doobCondVar_nonneg_aux :
    ∀ {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
      {w : ∀ i : Fin m, α i → ℝ}, IsProbWeight w →
      ∀ (X : (∀ i : Fin m, α i) → ℝ) (ω : ∀ i : Fin m, α i), 0 ≤ doobCondVar w X ω
  | 0, _, _, _, _, _, _ => le_rfl
  | _ + 1, _, _, _, hw, X, ω => by
    rw [doobCondVar_succ]
    exact add_nonneg
      (doobCondVar_nonneg_aux (isProbWeight_castSucc hw) _ _)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw.1 _ a) (sq_nonneg _))

/-- Nonnegativity of `doobCondVar` under a valid coordinate probability weight family. -/
theorem doobCondVar_nonneg {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i : Fin m, α i → ℝ} (hw : IsProbWeight w) (X : (∀ i : Fin m, α i) → ℝ)
    (ω : ∀ i : Fin m, α i) : 0 ≤ doobCondVar w X ω :=
  doobCondVar_nonneg_aux hw X ω

private lemma doobCondVar_neg_aux :
    ∀ {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
      (w : ∀ i : Fin m, α i → ℝ) (X : (∀ i : Fin m, α i) → ℝ)
      (ω : ∀ i : Fin m, α i), doobCondVar w (-X) ω = doobCondVar w X ω
  | 0, _, _, _, _, _ => rfl
  | m + 1, α, _, w, X, ω => by
    rw [doobCondVar_succ, doobCondVar_succ]
    let g : (∀ i : Fin m, α i.castSucc) → ℝ :=
      fun η ↦ ∑ a : α (Fin.last m), w (Fin.last m) a * X (Fin.snoc η a)
    have hgneg : ∀ η : ∀ i : Fin m, α i.castSucc,
        (∑ a : α (Fin.last m), w (Fin.last m) a * (-X) (Fin.snoc η a)) = (-g) η := fun η ↦ by
      simp [g, Pi.neg_apply, Finset.sum_neg_distrib]
    rw [doobCondVar_congr (fun i ↦ w i.castSucc) hgneg, doobCondVar_neg_aux]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hgneg]; simp only [Pi.neg_apply]; ring

/-- Negation invariance of `doobCondVar`: `doobCondVar w (-X) ω = doobCondVar w X ω`. -/
@[simp]
theorem doobCondVar_neg {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin m, α i → ℝ) (X : (∀ i : Fin m, α i) → ℝ) (ω : ∀ i : Fin m, α i) :
    doobCondVar w (-X) ω = doobCondVar w X ω :=
  doobCondVar_neg_aux w X ω

private lemma prodDist_doob_freedman_mgf_aux :
    ∀ {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
      {w : ∀ i : Fin m, α i → ℝ}, IsProbWeight w →
      ∀ (X : (∀ i : Fin m, α i) → ℝ) {b lam : ℝ},
      (∀ i ω a a', |X (Function.update ω i a) - X (Function.update ω i a')| ≤ b) →
      0 ≤ lam → lam * b ≤ 1 →
      ∑ ω : ∀ i : Fin m, α i,
        configWeight w ω *
          Real.exp (lam * (X ω - ∑ η, configWeight w η * X η) -
            lam ^ 2 * doobCondVar w X ω) ≤ 1
  | 0, α, _, w, _, X, _, _, _, _, _ => by
    let _ : Unique (∀ i : Fin 0, α i) := Pi.uniqueOfIsEmpty _
    simp only [configWeight_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Fintype.sum_unique, sub_self, doobCondVar_zero, mul_zero, sub_zero, Real.exp_zero, le_refl]
  | m + 1, α, _, w, hw, X, b, lam, hdiff, hlam0, hlamb => by
    let w' : ∀ i : Fin m, α i.castSucc → ℝ := fun i ↦ w i.castSucc
    let wLast : α (Fin.last m) → ℝ := w (Fin.last m)
    let g : (∀ i : Fin m, α i.castSucc) → ℝ :=
      fun η ↦ ∑ a : α (Fin.last m), wLast a * X (Fin.snoc η a)
    have hw' : IsProbWeight w' := isProbWeight_castSucc hw
    have hwLast0 : ∀ a, 0 ≤ wLast a := hw.1 (Fin.last m)
    have hwLast1 : ∑ a, wLast a = 1 := hw.2 (Fin.last m)
    have hmu : (∑ η : ∀ i : Fin (m + 1), α i, configWeight w η * X η) =
        ∑ η' : ∀ i : Fin m, α i.castSucc, configWeight w' η' * g η' := by
      rw [sum_piFinSucc]
      refine Finset.sum_congr rfl fun η' _ ↦ ?_
      simp_rw [configWeight_snoc, mul_assoc, ← Finset.mul_sum, g, w', wLast]
    have hg_diff : ∀ (i : Fin m) (η' : ∀ j : Fin m, α j.castSucc)
        (u u' : α i.castSucc),
        |g (Function.update η' i u) - g (Function.update η' i u')| ≤ b := by
      intro i η' u u'
      have hsub : g (Function.update η' i u) - g (Function.update η' i u') =
          ∑ a, wLast a * (X (Function.update (Fin.snoc η' a) i.castSucc u) -
            X (Function.update (Fin.snoc η' a) i.castSucc u')) := by
        simp only [g, ← Finset.sum_sub_distrib, ← mul_sub, snoc_update_castSucc]
      rw [hsub]
      calc |∑ a, wLast a * (X (Function.update (Fin.snoc η' a) i.castSucc u) -
              X (Function.update (Fin.snoc η' a) i.castSucc u'))|
          ≤ ∑ a, wLast a * |X (Function.update (Fin.snoc η' a) i.castSucc u) -
              X (Function.update (Fin.snoc η' a) i.castSucc u')| := by
            refine (abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (hwLast0 a)]
        _ ≤ ∑ a, wLast a * b := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (hdiff i.castSucc (Fin.snoc η' a) u u') (hwLast0 a)
        _ = b := by rw [← Finset.sum_mul, hwLast1, one_mul]
    have hstep : ∀ η' : ∀ i : Fin m, α i.castSucc,
        (∑ a : α (Fin.last m), wLast a *
          Real.exp (lam * (X (Fin.snoc η' a) - g η') -
            lam ^ 2 * ∑ c : α (Fin.last m), wLast c * (X (Fin.snoc η' c) - g η') ^ 2)) ≤ 1 := by
      intro η'
      let V : ℝ := ∑ c : α (Fin.last m), wLast c * (X (Fin.snoc η' c) - g η') ^ 2
      have hdiff_g : ∀ a : α (Fin.last m), |X (Fin.snoc η' a) - g η'| ≤ b := by
        intro a
        have hsub : X (Fin.snoc η' a) - g η' =
            ∑ c, wLast c * (X (Fin.snoc η' a) - X (Fin.snoc η' c)) := by
          simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwLast1, one_mul]
        rw [hsub]
        calc |∑ c, wLast c * (X (Fin.snoc η' a) - X (Fin.snoc η' c))|
            ≤ ∑ c, wLast c * |X (Fin.snoc η' a) - X (Fin.snoc η' c)| := by
              refine (abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun c _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg (hwLast0 c)]
          _ ≤ ∑ c, wLast c * b := by
              refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (hwLast0 c)
              simpa only [← snoc_eq_update_last] using hdiff (Fin.last m) (Fin.snoc η' a) a c
          _ = b := by rw [← Finset.sum_mul, hwLast1, one_mul]
      have hsum_exp : (∑ a, wLast a * Real.exp (lam * (X (Fin.snoc η' a) - g η'))) ≤
          1 + lam ^ 2 * V := by
        have hzero : ∑ a, wLast a * (X (Fin.snoc η' a) - g η') = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwLast1, one_mul, g]
          ring
        calc (∑ a, wLast a * Real.exp (lam * (X (Fin.snoc η' a) - g η')))
            ≤ ∑ a, wLast a * (1 + lam * (X (Fin.snoc η' a) - g η') +
                lam ^ 2 * (X (Fin.snoc η' a) - g η') ^ 2) := by
              refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hwLast0 a)
              have hx : |lam * (X (Fin.snoc η' a) - g η')| ≤ 1 := by
                rw [abs_mul, abs_of_nonneg hlam0]
                exact (mul_le_mul_of_nonneg_left (hdiff_g a) hlam0).trans hlamb
              simpa [mul_pow] using exp_le_one_add_sq hx
          _ = (∑ a, wLast a) + lam * (∑ a, wLast a * (X (Fin.snoc η' a) - g η')) +
                lam ^ 2 * V := by
              simp only [V, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_one]
              congr 1
              · congr 1
                exact Finset.sum_congr rfl fun a _ ↦ by ring
              · exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ = 1 + lam ^ 2 * V := by rw [hwLast1, hzero, mul_zero, add_zero]
      have hexp_le : (1 + lam ^ 2 * V) * Real.exp (-(lam ^ 2 * V)) ≤ 1 := by
        have h1 : 1 + lam ^ 2 * V ≤ Real.exp (lam ^ 2 * V) := by
          linarith [Real.add_one_le_exp (lam ^ 2 * V)]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(lam ^ 2 * V)))
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      have hfactor : (∑ a, wLast a *
            Real.exp (lam * (X (Fin.snoc η' a) - g η') - lam ^ 2 * V)) =
          (∑ a, wLast a * Real.exp (lam * (X (Fin.snoc η' a) - g η'))) *
            Real.exp (-(lam ^ 2 * V)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [sub_eq_add_neg, Real.exp_add]; ring
      rw [hfactor]
      exact (mul_le_mul_of_nonneg_right hsum_exp (Real.exp_nonneg _)).trans hexp_le
    have hrew : (∑ ω : ∀ i : Fin (m + 1), α i, configWeight w ω *
          Real.exp (lam * (X ω - ∑ η, configWeight w η * X η) -
            lam ^ 2 * doobCondVar w X ω)) ≤
        ∑ η' : ∀ i : Fin m, α i.castSucc, configWeight w' η' *
          Real.exp (lam * (g η' - ∑ η, configWeight w' η * g η) -
            lam ^ 2 * doobCondVar w' g η') := by
      rw [sum_piFinSucc]
      refine Finset.sum_le_sum fun η' _ ↦ ?_
      have hinner : (∑ a : α (Fin.last m), configWeight w (Fin.snoc η' a) *
            Real.exp (lam * (X (Fin.snoc η' a) - ∑ η, configWeight w η * X η) -
              lam ^ 2 * doobCondVar w X (Fin.snoc η' a))) =
          (configWeight w' η' * Real.exp (lam * (g η' - ∑ η, configWeight w' η * g η) -
            lam ^ 2 * doobCondVar w' g η')) *
          (∑ a : α (Fin.last m), wLast a *
            Real.exp (lam * (X (Fin.snoc η' a) - g η') -
              lam ^ 2 * ∑ c, wLast c * (X (Fin.snoc η' c) - g η') ^ 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hsnoc_sub : (fun i : Fin m ↦ Fin.snoc η' a i.castSucc) = η' := by
          funext i; simp
        rw [configWeight_snoc, hmu, doobCondVar_succ, hsnoc_sub]
        have hexp_split :
            lam * (X (Fin.snoc η' a) - ∑ η, configWeight w' η * g η) -
              lam ^ 2 * (doobCondVar w' g η' +
                ∑ c, wLast c * (X (Fin.snoc η' c) - g η') ^ 2) =
            (lam * (g η' - ∑ η, configWeight w' η * g η) - lam ^ 2 * doobCondVar w' g η') +
              (lam * (X (Fin.snoc η' a) - g η') -
                lam ^ 2 * ∑ c, wLast c * (X (Fin.snoc η' c) - g η') ^ 2) := by
          simp only [g, wLast]; ring
        rw [hexp_split, Real.exp_add]
        simp only [w', wLast]; ring
      rw [hinner]
      have hpre : 0 ≤ configWeight w' η' *
          Real.exp (lam * (g η' - ∑ η, configWeight w' η * g η) -
            lam ^ 2 * doobCondVar w' g η') :=
        mul_nonneg (configWeight_nonneg hw' η') (Real.exp_nonneg _)
      simpa using mul_le_mul_of_nonneg_left (hstep η') hpre
    exact hrew.trans (prodDist_doob_freedman_mgf_aux hw' g hg_diff hlam0 hlamb)

/-- Exponential moment generating function bound for the finite-product Doob martingale under
uniform bounded coordinate differences. -/
theorem prodDist_doob_freedman_mgf {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i : Fin m, α i → ℝ} (hw : IsProbWeight w) (X : (∀ i : Fin m, α i) → ℝ)
    {b lam : ℝ}
    (hdiff : ∀ i ω a a', |X (Function.update ω i a) - X (Function.update ω i a')| ≤ b)
    (hlam0 : 0 ≤ lam) (hlamb : lam * b ≤ 1) :
    ∑ ω : ∀ i : Fin m, α i,
      configWeight w ω *
        Real.exp (lam * (X ω - ∑ η, configWeight w η * X η) -
          lam ^ 2 * doobCondVar w X ω) ≤ 1 :=
  prodDist_doob_freedman_mgf_aux hw X hdiff hlam0 hlamb

/-- One-sided Freedman upper tail inequality for a finite-product Doob martingale. -/
theorem prodDist_doob_freedman_upper_tail {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i : Fin m, α i → ℝ} (hw : IsProbWeight w) (X : (∀ i : Fin m, α i) → ℝ)
    {b V u : ℝ}
    (hdiff : ∀ i ω a a', |X (Function.update ω i a) - X (Function.update ω i a')| ≤ b)
    (hu : 0 < u) (hV : 0 ≤ V) (hden : 0 < 2 * V + b * u) :
    ∑ ω ∈ Finset.univ.filter
        (fun ω ↦ u ≤ X ω - ∑ η, configWeight w η * X η ∧ doobCondVar w X ω ≤ V),
      configWeight w ω ≤ Real.exp (-u ^ 2 / (4 * V + 2 * b * u)) := by
  classical
  cases m with
  | zero =>
    let _ : Unique (∀ i : Fin 0, α i) := Pi.uniqueOfIsEmpty _
    have hempty : Finset.univ.filter
        (fun ω : ∀ i : Fin 0, α i ↦
          u ≤ X ω - ∑ η, configWeight w η * X η ∧ doobCondVar w X ω ≤ V) = ∅ := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro hu'
      have hzero : X ω - ∑ η, configWeight w η * X η = 0 := by
        simp only [configWeight_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
          Fintype.sum_unique]
        rw [Subsingleton.elim ω default, sub_self]
      linarith
    rw [hempty, sum_empty]
    exact Real.exp_nonneg _
  | succ m =>
    have hb : 0 ≤ b := nonneg_of_lip_isProbWeight hw X hdiff
    let lam : ℝ := u / (2 * V + b * u)
    have hlam0 : 0 ≤ lam := div_nonneg hu.le hden.le
    have hlamb : lam * b ≤ 1 := by
      dsimp only [lam]; rw [div_mul_eq_mul_div, div_le_one hden]; nlinarith
    have hmgf := prodDist_doob_freedman_mgf hw X hdiff hlam0 hlamb
    let S := Finset.univ.filter
      (fun ω : ∀ i : Fin (m + 1), α i ↦
        u ≤ X ω - ∑ η, configWeight w η * X η ∧ doobCondVar w X ω ≤ V)
    have hterm : ∀ ω ∈ S,
        Real.exp (u ^ 2 / (4 * V + 2 * b * u)) * configWeight w ω ≤
          configWeight w ω *
            Real.exp (lam * (X ω - ∑ η, configWeight w η * X η) -
              lam ^ 2 * doobCondVar w X ω) := by
      intro ω hω
      have hω' := (mem_filter.mp hω).2
      have hexp_le : u ^ 2 / (4 * V + 2 * b * u) ≤
          lam * (X ω - ∑ η, configWeight w η * X η) - lam ^ 2 * doobCondVar w X ω := by
        have hstep1 : lam * u - lam ^ 2 * V ≤
            lam * (X ω - ∑ η, configWeight w η * X η) - lam ^ 2 * doobCondVar w X ω := by
          have h1 := mul_le_mul_of_nonneg_left hω'.1 hlam0
          have h2 := mul_le_mul_of_nonneg_left hω'.2 (sq_nonneg lam)
          linarith
        have hstep2 : u ^ 2 / (4 * V + 2 * b * u) ≤ lam * u - lam ^ 2 * V := by
          have hid : 4 * V + 2 * b * u = 2 * (2 * V + b * u) := by ring
          rw [hid]; dsimp only [lam]
          have hcalc : u / (2 * V + b * u) * u - (u / (2 * V + b * u)) ^ 2 * V -
              u ^ 2 / (2 * (2 * V + b * u)) =
              u ^ 2 * (b * u) / (2 * (2 * V + b * u) ^ 2) := by
            field_simp; ring
          have hnn : 0 ≤ u ^ 2 * (b * u) / (2 * (2 * V + b * u) ^ 2) := by positivity
          linarith
        exact hstep2.trans hstep1
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (configWeight_nonneg hw ω)
    have hsum_le : Real.exp (u ^ 2 / (4 * V + 2 * b * u)) * ∑ ω ∈ S, configWeight w ω ≤ 1 := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ S, Real.exp (u ^ 2 / (4 * V + 2 * b * u)) * configWeight w ω
          ≤ ∑ ω ∈ S, configWeight w ω *
              Real.exp (lam * (X ω - ∑ η, configWeight w η * X η) -
                lam ^ 2 * doobCondVar w X ω) := Finset.sum_le_sum hterm
        _ ≤ ∑ ω : ∀ i : Fin (m + 1), α i, configWeight w ω *
              Real.exp (lam * (X ω - ∑ η, configWeight w η * X η) -
                lam ^ 2 * doobCondVar w X ω) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun ω _ _ ↦
              mul_nonneg (configWeight_nonneg hw ω) (Real.exp_nonneg _)
        _ ≤ 1 := hmgf
    have hpos := Real.exp_pos (u ^ 2 / (4 * V + 2 * b * u))
    have hdiv : ∑ ω ∈ S, configWeight w ω ≤ (Real.exp (u ^ 2 / (4 * V + 2 * b * u)))⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)
      have heq : (Real.exp (u ^ 2 / (4 * V + 2 * b * u)))⁻¹ *
          (Real.exp (u ^ 2 / (4 * V + 2 * b * u)) * ∑ ω ∈ S, configWeight w ω) =
          ∑ ω ∈ S, configWeight w ω := by field_simp
      linarith
    simpa [Real.exp_neg, neg_div] using hdiv

/-- Two-sided Freedman tail inequality for a finite-product Doob martingale. -/
theorem prodDist_doob_freedman_abs_tail {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i : Fin m, α i → ℝ} (hw : IsProbWeight w) (X : (∀ i : Fin m, α i) → ℝ)
    {b V u : ℝ}
    (hdiff : ∀ i ω a a', |X (Function.update ω i a) - X (Function.update ω i a')| ≤ b)
    (hu : 0 < u) (hV : 0 ≤ V) (hden : 0 < 2 * V + b * u) :
    ∑ ω ∈ Finset.univ.filter
        (fun ω ↦ u ≤ |X ω - ∑ η, configWeight w η * X η| ∧ doobCondVar w X ω ≤ V),
      configWeight w ω ≤ 2 * Real.exp (-u ^ 2 / (4 * V + 2 * b * u)) := by
  classical
  let μ := ∑ η, configWeight w η * X η
  let S_abs := Finset.univ.filter (fun ω ↦ u ≤ |X ω - μ| ∧ doobCondVar w X ω ≤ V)
  let S_pos := Finset.univ.filter (fun ω ↦ u ≤ X ω - μ ∧ doobCondVar w X ω ≤ V)
  let S_neg := Finset.univ.filter
    (fun ω ↦ u ≤ (-X) ω - ∑ η, configWeight w η * (-X) η ∧ doobCondVar w (-X) ω ≤ V)
  have hdiff_neg : ∀ i ω a a',
      |(-X) (Function.update ω i a) - (-X) (Function.update ω i a')| ≤ b := by
    intro i ω a a'
    simp only [Pi.neg_apply, neg_sub_neg]
    rw [abs_sub_comm]
    exact hdiff i ω a a'
  have hsum_le : ∑ ω ∈ S_abs, configWeight w ω ≤
      (∑ ω ∈ S_pos, configWeight w ω) + ∑ ω ∈ S_neg, configWeight w ω := by
    simp only [S_abs, S_pos, S_neg, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hcw := configWeight_nonneg hw ω
    have hμ_neg : ∑ η, configWeight w η * (-X) η = -μ := by
      simp [μ, Finset.sum_neg_distrib]
    rw [hμ_neg, Pi.neg_apply, doobCondVar_neg]
    by_cases hA : u ≤ |X ω - μ| ∧ doobCondVar w X ω ≤ V
    · have hPN : u ≤ X ω - μ ∨ u ≤ -X ω - -μ := by
        rcases le_abs.mp hA.1 with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      rcases hPN with hP | hN
      · simp only [hA, hP, and_self, ↓reduceIte]; split_ifs <;> linarith
      · simp only [hA, hN, and_self, ↓reduceIte]; split_ifs <;> linarith
    · simp only [hA, ↓reduceIte]
      split_ifs <;> linarith
  have h1 := prodDist_doob_freedman_upper_tail hw X hdiff hu hV hden
  have h2 := prodDist_doob_freedman_upper_tail hw (-X) hdiff_neg hu hV hden
  linarith

end DoobFreedman

section BooleanBridge

/-- Two-point Bernoulli mass weight on `Bool`: `true` has weight `p` and `false` has weight
`1 - p`. -/
def boolProbWeight (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

/-- Evaluation of `boolProbWeight p b`. -/
@[simp]
theorem boolProbWeight_apply (p : ℝ) (b : Bool) :
    boolProbWeight p b = if b then p else 1 - p := by
  unfold boolProbWeight; rfl

/-- `fun i ↦ boolProbWeight (p i)` is a valid coordinate probability weight family whenever
`0 ≤ p i ≤ 1` for every `i`. -/
theorem isProbWeight_boolProbWeight {α : Type*} {p : α → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    IsProbWeight (fun i ↦ boolProbWeight (p i)) := by
  refine ⟨fun i b ↦ ?_, fun i ↦ ?_⟩
  · cases b <;> simp [hp0 i, sub_nonneg.mpr (hp1 i)]
  · simp

/-- Conditional expectation of `f : (∀ i : Fin m, α i) → ℝ` over suffix coordinates `i ≥ j`,
keeping prefix coordinates `i < j` fixed to `ω`. -/
noncomputable def condExpectSuffix {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin m, α i → ℝ) (f : (∀ i : Fin m, α i) → ℝ) (j : Fin m)
    (ω : ∀ i : Fin m, α i) : ℝ :=
  by classical exact
    ∑ η : ∀ i : Fin m, α i,
      if (∀ i : Fin m, i < j → η i = ω i) then
        (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ≤ i), w i (η i)) * f η
      else 0

/-- Definitional unfolding of `condExpectSuffix`. -/
theorem condExpectSuffix_apply {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin m, α i → ℝ) (f : (∀ i : Fin m, α i) → ℝ) (j : Fin m)
    (ω : ∀ i : Fin m, α i) :
    condExpectSuffix w f j ω =
      by classical exact
        ∑ η : ∀ i : Fin m, α i,
          if (∀ i : Fin m, i < j → η i = ω i) then
            (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ≤ i), w i (η i)) * f η
          else 0 := by
  unfold condExpectSuffix; rfl

/-- Evaluation of `condExpectSuffix` at the final coordinate `Fin.last m`. -/
theorem condExpectSuffix_last {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin (m + 1), α i → ℝ) (f : (∀ i : Fin (m + 1), α i) → ℝ)
    (ω : ∀ i : Fin (m + 1), α i) :
    condExpectSuffix w f (Fin.last m) ω =
      ∑ a : α (Fin.last m), w (Fin.last m) a * f (Fin.snoc (fun i ↦ ω i.castSucc) a) := by
  classical
  rw [condExpectSuffix_apply, sum_piFinSucc]
  have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ Fin.last m ≤ i) = {Fin.last m} := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h ↦ le_antisymm (Fin.le_last i) h, fun h ↦ h ▸ le_rfl⟩
  have hcond : ∀ p₁ : ∀ i : Fin m, α i.castSucc, ∀ a : α (Fin.last m),
      (∀ i : Fin (m + 1), i < Fin.last m → Fin.snoc p₁ a i = ω i) ↔
        p₁ = fun i : Fin m ↦ ω i.castSucc := fun p₁ a ↦ by
    refine ⟨fun h ↦ funext fun i ↦ by simpa using h i.castSucc (Fin.castSucc_lt_last i),
      fun h i hi ↦ ?_⟩
    subst h
    obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
    simp
  have houter : ∀ p₁ : ∀ i : Fin m, α i.castSucc,
      (∑ a : α (Fin.last m),
        if (∀ i : Fin (m + 1), i < Fin.last m → Fin.snoc p₁ a i = ω i) then
          (∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ Fin.last m ≤ i),
            w i (Fin.snoc p₁ a i)) * f (Fin.snoc p₁ a)
        else 0) =
      if p₁ = fun i : Fin m ↦ ω i.castSucc then
        ∑ a : α (Fin.last m), w (Fin.last m) a * f (Fin.snoc (fun i ↦ ω i.castSucc) a)
      else 0 := by
    intro p₁
    by_cases hp : p₁ = fun i : Fin m ↦ ω i.castSucc
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ((hcond _ a).mpr rfl)),
        hfilt, Finset.prod_singleton, Fin.snoc_last]
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hp ((hcond p₁ a).mp h))]
  simp_rw [houter]; simp

/-- Recursive reduction of `condExpectSuffix` at a prefix coordinate `j.castSucc`. -/
theorem condExpectSuffix_castSucc {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin (m + 1), α i → ℝ) (f : (∀ i : Fin (m + 1), α i) → ℝ)
    (j : Fin m) (ω : ∀ i : Fin (m + 1), α i) :
    condExpectSuffix w f j.castSucc ω =
      condExpectSuffix (fun i ↦ w i.castSucc)
        (fun η ↦ ∑ a : α (Fin.last m), w (Fin.last m) a * f (Fin.snoc η a))
        j (fun i ↦ ω i.castSucc) := by
  classical
  rw [condExpectSuffix_apply, condExpectSuffix_apply, sum_piFinSucc]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hcond : ∀ a : α (Fin.last m),
      (∀ i : Fin (m + 1), i < j.castSucc → Fin.snoc η a i = ω i) ↔
        ∀ i : Fin m, i < j → η i = ω i.castSucc := fun a ↦ by
    refine ⟨fun h i hi ↦ by simpa using h i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hi),
      fun h i hi ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr (hi.trans (Fin.castSucc_lt_last j)).ne
    simpa using h r (Fin.castSucc_lt_castSucc_iff.mp hi)
  have hprod : ∀ a : α (Fin.last m),
      (∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ j.castSucc ≤ i),
        w i (Fin.snoc η a i)) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ≤ i), w i.castSucc (η i)) *
        w (Fin.last m) a := by
    intro a
    let S := Finset.univ.filter (fun i : Fin (m + 1) ↦ j.castSucc ≤ i)
    have hmem : Fin.last m ∈ S := mem_filter.mpr ⟨mem_univ _, Fin.le_last _⟩
    rw [← Finset.mul_prod_erase S _ hmem, mul_comm (w (Fin.last m) _)]
    simp only [Fin.snoc_last]
    congr 1
    symm
    refine Finset.prod_bij (fun (i : Fin m) _ ↦ i.castSucc)
      (fun i hi ↦ by
        simp only [mem_filter, mem_univ, true_and] at hi
        exact mem_erase.mpr ⟨Fin.castSucc_ne_last i,
          mem_filter.mpr ⟨mem_univ _, Fin.castSucc_le_castSucc_iff.mpr hi⟩⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
      (fun x hx ↦ by
        have hx1 : x ≠ Fin.last m := (mem_erase.mp hx).1
        have hx2 : j.castSucc ≤ x := (mem_filter.mp (mem_erase.mp hx).2).2
        obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.mpr hx1
        refine ⟨r, mem_filter.mpr ⟨mem_univ _, Fin.castSucc_le_castSucc_iff.mp ?_⟩, hr⟩
        exact hr ▸ hx2)
      (fun i _ ↦ by simp)
  by_cases hη : ∀ i : Fin m, i < j → η i = ω i.castSucc
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hη)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ((hcond a).mpr hη))), hprod a]; ring
  · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hη hp))]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hη ((hcond a).mp hp)))]

private lemma condExpectSuffix_const_aux :
    ∀ {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
      {w : ∀ i : Fin m, α i → ℝ}, (∀ i, ∑ a, w i a = 1) →
      ∀ (c : ℝ) (j : Fin m) (ω : ∀ i : Fin m, α i),
        condExpectSuffix w (fun _ ↦ c) j ω = c
  | 0, _, _, _, _, _, j, _ => Fin.elim0 j
  | m + 1, α, _, w, hw, c, j, ω => by
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [condExpectSuffix_last, ← Finset.sum_mul, hw (Fin.last m), one_mul]
    · rw [condExpectSuffix_castSucc]
      have hinner : (fun _ : ∀ i : Fin m, α i.castSucc ↦ ∑ a, w (Fin.last m) a * c) =
          fun _ ↦ c := funext fun _ ↦ by rw [← Finset.sum_mul, hw (Fin.last m), one_mul]
      rw [hinner]
      exact condExpectSuffix_const_aux (fun i ↦ hw i.castSucc) c k (fun i ↦ ω i.castSucc)

/-- Suffix conditional expectation of a constant function under normalized weights. -/
theorem condExpectSuffix_const {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i : Fin m, α i → ℝ} (hw : ∀ i, ∑ a, w i a = 1)
    (c : ℝ) (j : Fin m) (ω : ∀ i : Fin m, α i) :
    condExpectSuffix w (fun _ ↦ c) j ω = c :=
  condExpectSuffix_const_aux hw c j ω

/-- Additivity of `condExpectSuffix`. -/
theorem condExpectSuffix_add {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin m, α i → ℝ) (f g : (∀ i : Fin m, α i) → ℝ)
    (j : Fin m) (ω : ∀ i : Fin m, α i) :
    condExpectSuffix w (fun η ↦ f η + g η) j ω =
      condExpectSuffix w f j ω + condExpectSuffix w g j ω := by
  classical
  simp only [condExpectSuffix_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun η _ ↦ by split_ifs <;> ring

/-- Scalar left-linearity of `condExpectSuffix`. -/
theorem condExpectSuffix_mul_left {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin m, α i → ℝ) (c : ℝ) (f : (∀ i : Fin m, α i) → ℝ)
    (j : Fin m) (ω : ∀ i : Fin m, α i) :
    condExpectSuffix w (fun η ↦ c * f η) j ω = c * condExpectSuffix w f j ω := by
  classical
  simp only [condExpectSuffix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun η _ ↦ by split_ifs <;> ring

/-- Finite-sum linearity of `condExpectSuffix`. -/
theorem condExpectSuffix_sum {ι : Type*} {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin m, α i → ℝ) (s : Finset ι) (F : ι → (∀ i : Fin m, α i) → ℝ)
    (j : Fin m) (ω : ∀ i : Fin m, α i) :
    condExpectSuffix w (fun η ↦ ∑ g ∈ s, F g η) j ω =
      ∑ g ∈ s, condExpectSuffix w (F g) j ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condExpectSuffix_apply]
  | @insert g t hgt ih => simp only [Finset.sum_insert hgt]; rw [condExpectSuffix_add, ih]

private lemma condExpectSuffix_coord_aux :
    ∀ {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
      {w : ∀ i : Fin m, α i → ℝ}, (∀ i, ∑ a, w i a = 1) →
      ∀ (g j : Fin m) (h : α g → ℝ) (ω : ∀ i : Fin m, α i),
        condExpectSuffix w (fun η ↦ h (η g)) j ω =
          if g < j then h (ω g) else ∑ a : α g, w g a * h a
  | 0, _, _, _, _, g, _, _, _ => Fin.elim0 g
  | m + 1, α, _, w, hw, g, j, h, ω => by
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [condExpectSuffix_last]
      revert h
      refine Fin.lastCases (fun h ↦ by simp) (fun r h ↦ ?_) g
      simp [Fin.castSucc_lt_last r, ← Finset.sum_mul, hw (Fin.last m)]
    · rw [condExpectSuffix_castSucc]
      revert h
      refine Fin.lastCases (fun h ↦ ?_) (fun r h ↦ ?_) g
      · have hn : ¬ Fin.last m < k.castSucc := fun hlt ↦
          absurd (hlt.trans (Fin.castSucc_lt_last k)) (lt_irrefl _)
        simpa [hn] using condExpectSuffix_const (fun i ↦ hw i.castSucc)
          (∑ a : α (Fin.last m), w (Fin.last m) a * h a) k (fun i ↦ ω i.castSucc)
      · have hinner : (fun η : ∀ i : Fin m, α i.castSucc ↦
            ∑ a : α (Fin.last m), w (Fin.last m) a * h (Fin.snoc η a r.castSucc)) =
            fun η ↦ h (η r) := funext fun η ↦ by simp [← Finset.sum_mul, hw (Fin.last m)]
        rw [hinner, condExpectSuffix_coord_aux (fun i ↦ hw i.castSucc) r k h (fun i ↦ ω i.castSucc)]
        simp [Fin.castSucc_lt_castSucc_iff]

/-- Single-coordinate evaluation of `condExpectSuffix`: revealed if `g < j`, averaged if `j ≤ g`. -/
theorem condExpectSuffix_coord {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    {w : ∀ i : Fin m, α i → ℝ} (hw : ∀ i, ∑ a, w i a = 1)
    (g j : Fin m) (h : α g → ℝ) (ω : ∀ i : Fin m, α i) :
    condExpectSuffix w (fun η ↦ h (η g)) j ω =
      if g < j then h (ω g) else ∑ a : α g, w g a * h a :=
  condExpectSuffix_coord_aux hw g j h ω

/-- Explicit affine formula for `condExpectSuffix` of a Boolean linear functional under
`boolProbWeight ∘ p`. -/
theorem condExpectSuffix_bool_linear {m : ℕ} (p : Fin m → ℝ)
    (a : ℝ) (c : Fin m → ℝ) (j : Fin m) (ω : Fin m → Bool) :
    condExpectSuffix (fun i ↦ boolProbWeight (p i))
        (fun η ↦ a + ∑ g : Fin m, c g * (if η g then 1 else 0)) j ω =
      a + ∑ g : Fin m, c g * (if g < j then (if ω g then 1 else 0) else p g) := by
  have hw : ∀ i : Fin m, ∑ b : Bool, boolProbWeight (p i) b = 1 := fun i ↦ by simp
  rw [condExpectSuffix_add, condExpectSuffix_const hw, condExpectSuffix_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [condExpectSuffix_mul_left]
  congr 1
  have hsum_bool : (∑ b : Bool, boolProbWeight (p g) b * (if b then (1 : ℝ) else 0)) = p g := by
    simp
  simpa [hsum_bool] using condExpectSuffix_coord hw g j (fun b ↦ if b then (1 : ℝ) else 0) ω

private lemma bool_lastVar_eq (q xT xF : ℝ) :
    (∑ a : Bool, boolProbWeight q a *
      ((if a then xT else xF) - ∑ b : Bool, boolProbWeight q b * (if b then xT else xF)) ^ 2) =
      q * (1 - q) * (xT - xF) ^ 2 := by
  simp; ring

private lemma bool_g_diff_le {m : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (X : (Fin (m + 1) → Bool) → ℝ) (B : (Fin (m + 1) → Bool) → ℝ) (j : Fin m)
    (hB : ∀ ω, |X (Function.update ω j.castSucc true) -
      X (Function.update ω j.castSucc false)| ≤ B ω)
    (η : Fin m → Bool) :
    |(∑ a : Bool, boolProbWeight q a * X (Fin.snoc (Function.update η j true) a)) -
      (∑ a : Bool, boolProbWeight q a * X (Fin.snoc (Function.update η j false) a))| ≤
      ∑ a : Bool, boolProbWeight q a * B (Fin.snoc η a) := by
  have hw0 : ∀ a, 0 ≤ boolProbWeight q a := fun a ↦ by cases a <;> simp [hq0, sub_nonneg.mpr hq1]
  have hsub : (∑ a : Bool, boolProbWeight q a * X (Fin.snoc (Function.update η j true) a)) -
      (∑ a : Bool, boolProbWeight q a * X (Fin.snoc (Function.update η j false) a)) =
      ∑ a : Bool, boolProbWeight q a *
        (X (Function.update (Fin.snoc η a) j.castSucc true) -
          X (Function.update (Fin.snoc η a) j.castSucc false)) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub, snoc_update_castSucc]
  rw [hsub]
  calc |∑ a : Bool, boolProbWeight q a *
          (X (Function.update (Fin.snoc η a) j.castSucc true) -
            X (Function.update (Fin.snoc η a) j.castSucc false))|
      ≤ ∑ a : Bool, boolProbWeight q a *
          |X (Function.update (Fin.snoc η a) j.castSucc true) -
            X (Function.update (Fin.snoc η a) j.castSucc false)| := by
        refine (abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hw0 a)]
    _ ≤ ∑ a : Bool, boolProbWeight q a * B (Fin.snoc η a) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hB (Fin.snoc η a)) (hw0 a)

private lemma doobCondVar_bool_le_aux :
    ∀ {m : ℕ} {p : Fin m → ℝ}, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) →
      ∀ (X : (Fin m → Bool) → ℝ) (stepBound : Fin m → (Fin m → Bool) → ℝ) {b : ℝ},
      (∀ j ω, 0 ≤ stepBound j ω) →
      (∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ stepBound j ω) →
      (∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ b) →
      ∀ ω : Fin m → Bool,
        doobCondVar (fun i ↦ boolProbWeight (p i)) X ω ≤
          b * ∑ j : Fin m, p j *
            condExpectSuffix (fun i ↦ boolProbWeight (p i)) (stepBound j) j ω
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp
  | m + 1, p, hp0, hp1, X, stepBound, b, hsb0, hsb, hb, ω => by
    let p' : Fin m → ℝ := fun i ↦ p i.castSucc
    let w : ∀ _ : Fin (m + 1), Bool → ℝ := fun i ↦ boolProbWeight (p i)
    let w' : ∀ _ : Fin m, Bool → ℝ := fun i ↦ boolProbWeight (p' i)
    let ω' : Fin m → Bool := fun i ↦ ω i.castSucc
    let g : (Fin m → Bool) → ℝ :=
      fun η ↦ ∑ a : Bool, boolProbWeight (p (Fin.last m)) a * X (Fin.snoc η a)
    let stepBound' : Fin m → (Fin m → Bool) → ℝ :=
      fun j η ↦ ∑ a : Bool, boolProbWeight (p (Fin.last m)) a * stepBound j.castSucc (Fin.snoc η a)
    have hwLast := isProbWeight_boolProbWeight hp0 hp1
    have hsb0' : ∀ j η, 0 ≤ stepBound' j η := fun j η ↦
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (hwLast.1 _ a) (hsb0 j.castSucc (Fin.snoc η a))
    have hsb' : ∀ j η, |g (Function.update η j true) - g (Function.update η j false)| ≤
        stepBound' j η := fun j η ↦
      bool_g_diff_le (hp0 _) (hp1 _) X (stepBound j.castSucc) j (hsb j.castSucc) η
    have hb' : ∀ j η, |g (Function.update η j true) - g (Function.update η j false)| ≤ b := by
      intro j η
      calc |g (Function.update η j true) - g (Function.update η j false)|
          ≤ ∑ a : Bool, boolProbWeight (p (Fin.last m)) a * b :=
            bool_g_diff_le (hp0 _) (hp1 _) X (fun _ ↦ b) j (hb j.castSucc) η
        _ = b := by rw [← Finset.sum_mul, hwLast.2 _, one_mul]
    have hrec := doobCondVar_bool_le_aux (fun i ↦ hp0 i.castSucc) (fun i ↦ hp1 i.castSucc)
      g stepBound' hsb0' hsb' hb' ω'
    have hrec_eq : (∑ j : Fin m, p' j * condExpectSuffix w' (stepBound' j) j ω') =
        ∑ j : Fin m, p j.castSucc * condExpectSuffix w (stepBound j.castSucc) j.castSucc ω :=
      Finset.sum_congr rfl fun j _ ↦ by rw [condExpectSuffix_castSucc]
    let xT := X (Fin.snoc ω' true)
    let xF := X (Fin.snoc ω' false)
    have hlast_eq : (∑ a : Bool, w (Fin.last m) a *
          (X (Fin.snoc ω' a) - ∑ b : Bool, w (Fin.last m) b * X (Fin.snoc ω' b)) ^ 2) =
        p (Fin.last m) * (1 - p (Fin.last m)) * (xT - xF) ^ 2 := by
      have hfn : ∀ a : Bool, X (Fin.snoc ω' a) = if a then xT else xF := fun a ↦ by
        cases a <;> rfl
      simp_rw [hfn]; exact bool_lastVar_eq (p (Fin.last m)) xT xF
    have hxtf_b : |xT - xF| ≤ b := by
      simpa only [← snoc_eq_update_last] using hb (Fin.last m) (Fin.snoc ω' true)
    have hxtf_sb : |xT - xF| ≤ condExpectSuffix w (stepBound (Fin.last m)) (Fin.last m) ω := by
      rw [condExpectSuffix_last]
      calc |xT - xF|
          = ∑ a : Bool, w (Fin.last m) a * |xT - xF| := by
            rw [← Finset.sum_mul, hwLast.2 _, one_mul]
        _ ≤ ∑ a : Bool, w (Fin.last m) a * stepBound (Fin.last m) (Fin.snoc ω' a) := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hwLast.1 _ a)
            simpa only [← snoc_eq_update_last] using hsb (Fin.last m) (Fin.snoc ω' a)
    have hlast_le : p (Fin.last m) * (1 - p (Fin.last m)) * (xT - xF) ^ 2 ≤
        b * (p (Fin.last m) * condExpectSuffix w (stepBound (Fin.last m)) (Fin.last m) ω) := by
      have hsq : (xT - xF) ^ 2 ≤ b * condExpectSuffix w (stepBound (Fin.last m)) (Fin.last m) ω :=
        calc (xT - xF) ^ 2 = |xT - xF| * |xT - xF| := by rw [← sq_abs, sq]
          _ ≤ b * |xT - xF| := mul_le_mul_of_nonneg_right hxtf_b (abs_nonneg _)
          _ ≤ b * condExpectSuffix w (stepBound (Fin.last m)) (Fin.last m) ω :=
              mul_le_mul_of_nonneg_left hxtf_sb ((abs_nonneg _).trans hxtf_b)
      have h1mp : 1 - p (Fin.last m) ≤ 1 := by linarith [hp0 (Fin.last m)]
      have hpm : 0 ≤ p (Fin.last m) * (1 - p (Fin.last m)) :=
        mul_nonneg (hp0 _) (sub_nonneg.mpr (hp1 _))
      calc p (Fin.last m) * (1 - p (Fin.last m)) * (xT - xF) ^ 2
          ≤ p (Fin.last m) * (1 - p (Fin.last m)) *
              (b * condExpectSuffix w (stepBound (Fin.last m)) (Fin.last m) ω) :=
            mul_le_mul_of_nonneg_left hsq hpm
        _ ≤ p (Fin.last m) * 1 *
              (b * condExpectSuffix w (stepBound (Fin.last m)) (Fin.last m) ω) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1mp (hp0 _))
              (mul_nonneg ((abs_nonneg _).trans hxtf_b) ((abs_nonneg _).trans hxtf_sb))
        _ = b * (p (Fin.last m) * condExpectSuffix w (stepBound (Fin.last m)) (Fin.last m) ω) :=
            by ring
    rw [doobCondVar_succ, hlast_eq, Fin.sum_univ_castSucc, mul_add]
    exact add_le_add (hrec.trans_eq (by rw [hrec_eq])) hlast_le

/-- Conditional variance upper bound for functions of independent Boolean random variables under
both a uniform Lipschitz bound `b` and a state-dependent step bound `stepBound j ω`. -/
theorem doobCondVar_bool_le {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (X : (Fin m → Bool) → ℝ) (stepBound : Fin m → (Fin m → Bool) → ℝ) {b : ℝ}
    (hsb0 : ∀ j ω, 0 ≤ stepBound j ω)
    (hsb : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ stepBound j ω)
    (hb : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ b)
    (ω : Fin m → Bool) :
    doobCondVar (fun i ↦ boolProbWeight (p i)) X ω ≤
      b * ∑ j : Fin m, p j *
        condExpectSuffix (fun i ↦ boolProbWeight (p i)) (stepBound j) j ω :=
  doobCondVar_bool_le_aux hp0 hp1 X stepBound hsb0 hsb hb ω

/-- Specialized conditional variance bound when `stepBound j ω` is an affine linear function of
the Boolean indicator coordinates `if ω g then 1 else 0`. -/
theorem doobCondVar_bool_linear_le {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (X : (Fin m → Bool) → ℝ) (a : Fin m → ℝ) (c : Fin m → Fin m → ℝ) {b : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hc : ∀ j g, 0 ≤ c j g)
    (hsb : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤
      a j + ∑ g : Fin m, c j g * (if ω g then 1 else 0))
    (hb : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ b)
    (ω : Fin m → Bool) :
    doobCondVar (fun i ↦ boolProbWeight (p i)) X ω ≤
      b * ∑ j : Fin m, p j *
        (a j + ∑ g : Fin m, c j g * (if g < j then (if ω g then 1 else 0) else p g)) := by
  let stepBound : Fin m → (Fin m → Bool) → ℝ :=
    fun j η ↦ a j + ∑ g : Fin m, c j g * (if η g then 1 else 0)
  have hsb0 : ∀ j η, 0 ≤ stepBound j η := fun j η ↦
    add_nonneg (ha j) (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hc j g) (by split_ifs <;> norm_num))
  refine (doobCondVar_bool_le hp0 hp1 X stepBound hsb0 hsb hb ω).trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [condExpectSuffix_bool_linear]

/-- Symmetric (index-order-free) form of `doobCondVar_bool_linear_le`. -/
theorem doobCondVar_bool_linear_add_le {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (X : (Fin m → Bool) → ℝ) (a : Fin m → ℝ) (c : Fin m → Fin m → ℝ) {b : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hc : ∀ j g, 0 ≤ c j g)
    (hsb : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤
      a j + ∑ g : Fin m, c j g * (if ω g then 1 else 0))
    (hb : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ b)
    (ω : Fin m → Bool) :
    doobCondVar (fun i ↦ boolProbWeight (p i)) X ω ≤
      b * ∑ j : Fin m, p j *
        (a j + ∑ g : Fin m, c j g * ((if ω g then 1 else 0) + p g)) := by
  cases m with
  | zero => simp
  | succ m =>
    have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0 ω)
    refine (doobCondVar_bool_linear_le hp0 hp1 X a c ha hc hsb hb ω).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hb0
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun g _ ↦ ?_)) (hp0 j)
    refine mul_le_mul_of_nonneg_left ?_ (hc j g)
    split_ifs <;> linarith [hp0 g]

private lemma doobCondVar_le_sum_sq_aux :
    ∀ {m : ℕ} {p : Fin m → ℝ}, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) →
      ∀ (X : (Fin m → Bool) → ℝ) (c : Fin m → ℝ),
      (∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ c j) →
      ∀ ω : Fin m → Bool,
        doobCondVar (fun i ↦ boolProbWeight (p i)) X ω ≤
          ∑ j : Fin m, p j * (1 - p j) * (c j) ^ 2
  | 0, _, _, _, _, _, _, _ => by simp
  | m + 1, p, hp0, hp1, X, c, hc, ω => by
    let w : ∀ _ : Fin (m + 1), Bool → ℝ := fun i ↦ boolProbWeight (p i)
    let ω' : Fin m → Bool := fun i ↦ ω i.castSucc
    let g : (Fin m → Bool) → ℝ :=
      fun η ↦ ∑ a : Bool, boolProbWeight (p (Fin.last m)) a * X (Fin.snoc η a)
    have hwLast := isProbWeight_boolProbWeight hp0 hp1
    have hc' : ∀ j η, |g (Function.update η j true) - g (Function.update η j false)| ≤
        c j.castSucc := by
      intro j η
      calc |g (Function.update η j true) - g (Function.update η j false)|
          ≤ ∑ a : Bool, boolProbWeight (p (Fin.last m)) a * c j.castSucc :=
            bool_g_diff_le (hp0 _) (hp1 _) X (fun _ ↦ c j.castSucc) j (hc j.castSucc) η
        _ = c j.castSucc := by rw [← Finset.sum_mul, hwLast.2 _, one_mul]
    have hrec := doobCondVar_le_sum_sq_aux (fun i ↦ hp0 i.castSucc) (fun i ↦ hp1 i.castSucc)
      g (fun i ↦ c i.castSucc) hc' ω'
    let xT := X (Fin.snoc ω' true)
    let xF := X (Fin.snoc ω' false)
    have hlast_eq : (∑ a : Bool, w (Fin.last m) a *
          (X (Fin.snoc ω' a) - ∑ b : Bool, w (Fin.last m) b * X (Fin.snoc ω' b)) ^ 2) =
        p (Fin.last m) * (1 - p (Fin.last m)) * (xT - xF) ^ 2 := by
      have hfn : ∀ a : Bool, X (Fin.snoc ω' a) = if a then xT else xF := fun a ↦ by
        cases a <;> rfl
      simp_rw [hfn]; exact bool_lastVar_eq (p (Fin.last m)) xT xF
    have hxtf : |xT - xF| ≤ c (Fin.last m) := by
      simpa only [← snoc_eq_update_last] using hc (Fin.last m) (Fin.snoc ω' true)
    have hsq : (xT - xF) ^ 2 ≤ (c (Fin.last m)) ^ 2 := by
      rw [← sq_abs (xT - xF)]
      exact sq_le_sq' (by linarith [abs_nonneg (xT - xF)]) hxtf
    have hlast_le : p (Fin.last m) * (1 - p (Fin.last m)) * (xT - xF) ^ 2 ≤
        p (Fin.last m) * (1 - p (Fin.last m)) * (c (Fin.last m)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (hp0 _) (sub_nonneg.mpr (hp1 _)))
    rw [doobCondVar_succ, hlast_eq, Fin.sum_univ_castSucc]
    exact add_le_add hrec hlast_le

/-- Pointwise quadratic bound on the Doob conditional variance for functions of independent
Boolean variables with coordinate-wise difference bounds `c j`. -/
theorem doobCondVar_le_sum_sq {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (X : (Fin m → Bool) → ℝ) (c : Fin m → ℝ)
    (hc : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ c j)
    (ω : Fin m → Bool) :
    doobCondVar (fun i ↦ boolProbWeight (p i)) X ω ≤
      ∑ j : Fin m, p j * (1 - p j) * (c j) ^ 2 :=
  doobCondVar_le_sum_sq_aux hp0 hp1 X c hc ω

/-- Simplified `p j * (c j) ^ 2` bound on the Doob conditional variance for Boolean products. -/
theorem doobCondVar_le_sum_mul_sq {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (X : (Fin m → Bool) → ℝ) (c : Fin m → ℝ)
    (hc : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ c j)
    (ω : Fin m → Bool) :
    doobCondVar (fun i ↦ boolProbWeight (p i)) X ω ≤ ∑ j : Fin m, p j * (c j) ^ 2 := by
  refine (doobCondVar_le_sum_sq hp0 hp1 X c hc ω).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have h1mp : 1 - p j ≤ 1 := by linarith [hp0 j]
  calc p j * (1 - p j) * (c j) ^ 2
      ≤ p j * 1 * (c j) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1mp (hp0 j)) (sq_nonneg _)
    _ = p j * (c j) ^ 2 := by ring

private lemma bool_diff_le_of_update_tf {m : ℕ} (X : (Fin m → Bool) → ℝ) (c : Fin m → ℝ)
    {b : ℝ} (hdiff : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ c j)
    (hcb : ∀ j, c j ≤ b) :
    ∀ i ω a a', |X (Function.update ω i a) - X (Function.update ω i a')| ≤ b := by
  intro i ω a a'
  have h0 : 0 ≤ b := (abs_nonneg _).trans ((hdiff i ω).trans (hcb i))
  cases a <;> cases a'
  · simp [h0]
  · rw [abs_sub_comm]; exact (hdiff i ω).trans (hcb i)
  · exact (hdiff i ω).trans (hcb i)
  · simp [h0]

/-- One-sided Bernstein/Freedman tail bound for functions of independent Boolean random variables
without `doobCondVar` in the event filter. -/
theorem prodDist_bernoulli_upper_tail {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (X : (Fin m → Bool) → ℝ) (c : Fin m → ℝ)
    {b V u : ℝ}
    (hdiff : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ c j)
    (hcb : ∀ j, c j ≤ b) (hV0 : 0 ≤ V) (hV : ∑ j, p j * (c j) ^ 2 ≤ V)
    (hu : 0 < u) (hden : 0 < 2 * V + b * u) :
    ∑ ω ∈ Finset.univ.filter
        (fun ω ↦ u ≤ X ω - ∑ η, configWeight (fun i ↦ boolProbWeight (p i)) η * X η),
      configWeight (fun i ↦ boolProbWeight (p i)) ω ≤ Real.exp (-u ^ 2 / (4 * V + 2 * b * u)) := by
  let w := fun i ↦ boolProbWeight (p i)
  have hw := isProbWeight_boolProbWeight hp0 hp1
  have hsub : Finset.univ.filter (fun ω ↦ u ≤ X ω - ∑ η, configWeight w η * X η) ⊆
      Finset.univ.filter
        (fun ω ↦ u ≤ X ω - ∑ η, configWeight w η * X η ∧ doobCondVar w X ω ≤ V) := by
    intro ω hω; rw [mem_filter] at hω ⊢
    exact ⟨hω.1, hω.2, (doobCondVar_le_sum_mul_sq hp0 hp1 X c hdiff ω).trans hV⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ configWeight_nonneg hw ω).trans
    (prodDist_doob_freedman_upper_tail hw X (bool_diff_le_of_update_tf X c hdiff hcb) hu hV0 hden)

/-- Two-sided Bernstein/Freedman tail bound for functions of independent Boolean random variables
without `doobCondVar` in the event filter. -/
theorem prodDist_bernoulli_abs_tail {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (X : (Fin m → Bool) → ℝ) (c : Fin m → ℝ)
    {b V u : ℝ}
    (hdiff : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ c j)
    (hcb : ∀ j, c j ≤ b) (hV0 : 0 ≤ V) (hV : ∑ j, p j * (c j) ^ 2 ≤ V)
    (hu : 0 < u) (hden : 0 < 2 * V + b * u) :
    ∑ ω ∈ Finset.univ.filter
        (fun ω ↦ u ≤ |X ω - ∑ η, configWeight (fun i ↦ boolProbWeight (p i)) η * X η|),
      configWeight (fun i ↦ boolProbWeight (p i)) ω ≤
      2 * Real.exp (-u ^ 2 / (4 * V + 2 * b * u)) := by
  let w := fun i ↦ boolProbWeight (p i)
  have hw := isProbWeight_boolProbWeight hp0 hp1
  have hsub : Finset.univ.filter (fun ω ↦ u ≤ |X ω - ∑ η, configWeight w η * X η|) ⊆
      Finset.univ.filter
        (fun ω ↦ u ≤ |X ω - ∑ η, configWeight w η * X η| ∧ doobCondVar w X ω ≤ V) := by
    intro ω hω; rw [mem_filter] at hω ⊢
    exact ⟨hω.1, hω.2, (doobCondVar_le_sum_mul_sq hp0 hp1 X c hdiff ω).trans hV⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ configWeight_nonneg hw ω).trans
    (prodDist_doob_freedman_abs_tail hw X (bool_diff_le_of_update_tf X c hdiff hcb) hu hV0 hden)

end BooleanBridge

section BernoulliSum

/-- Upper-tail concentration inequality for sums of independent bounded nonnegative Bernoulli
random variables. -/
theorem bernoulliBool_sum_upper_tail {m : ℕ} {q a : Fin m → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (ha0 : ∀ i, 0 ≤ a i) {b V u : ℝ} (hab : ∀ i, a i ≤ b)
    (hV0 : 0 ≤ V) (hV : ∑ i : Fin m, q i * (a i) ^ 2 ≤ V)
    (hu : 0 < u) (hden : 0 < 2 * V + b * u) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin m →
      Bool ↦ (∑ i, q i * a i) + u ≤ ∑ i, if ω i then a i else 0),
      configWeight (fun i ↦ boolProbWeight (q i)) ω ≤
      Real.exp (-u ^ 2 / (4 * V + 2 * b * u)) := by
  let w := fun i ↦ boolProbWeight (q i)
  have hw := isProbWeight_boolProbWeight hq0 hq1
  let X : (Fin m → Bool) → ℝ := fun ω ↦ ∑ i : Fin m, if ω i then a i else 0
  have hmu : (∑ η : Fin m → Bool, configWeight w η * X η) = ∑ i : Fin m, q i * a i := by
    calc (∑ η : Fin m → Bool, configWeight w η * ∑ i : Fin m, if η i then a i else 0)
        = ∑ i : Fin m, ∑ η : Fin m → Bool, configWeight w η * (if η i then a i else 0) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ i : Fin m, a i * weightedPiProb w (fun η ↦ η i = true) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [weightedPiProb_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          cases η i <;> simp; ring
      _ = ∑ i : Fin m, q i * a i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hcoord := weightedPiProb_coord hw i (fun b ↦ b = true)
          have hsum : (∑ b : Bool, if b = true then w i b else 0) = q i := by simp [w]
          rw [hcoord, hsum, mul_comm]
  have hdiff : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ a j := by
    intro j ω
    have hsub : X (Function.update ω j true) - X (Function.update ω j false) = a j := by
      simp only [X, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (mem_univ j)]
      have hrest : (∑ i ∈ Finset.univ.erase j,
          ((if Function.update ω j true i then a i else 0) -
            (if Function.update ω j false i then a i else 0))) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [Function.update, (mem_erase.mp hi).1]
      simp [hrest]
    rw [hsub, abs_of_nonneg (ha0 j)]
  have hfilt : Finset.univ.filter (fun ω : Fin m → Bool ↦ (∑ i, q i * a i) + u ≤ X ω) =
      Finset.univ.filter (fun ω : Fin m → Bool ↦ u ≤ X ω - ∑ η, configWeight w η * X η) := by
    ext ω; simp only [mem_filter, mem_univ, true_and, hmu]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hfilt]
  exact prodDist_bernoulli_upper_tail hq0 hq1 X a hdiff hab hV0 hV hu hden

end BernoulliSum

section ConditionalLLL

private lemma one_sub_pow_ge_one_sub_mul {x : ℝ} (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1mx : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (d : ℝ) * x) * (1 - x) ≤ (1 - x) ^ d * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1mx
    have hexp : (1 - (d : ℝ) * x) * (1 - x) = 1 - ((d : ℝ) + 1) * x + (d : ℝ) * x ^ 2 := by ring
    have hdx2 : 0 ≤ (d : ℝ) * x ^ 2 := by positivity
    linarith

private lemma lll_main_invariant {α I : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    {β : α → Type*} [∀ a, Fintype (β a)]
    {w : ∀ a, β a → ℝ} (hw : IsProbWeight w)
    (supp : I → Finset α) (bad : I → (∀ a, β a) → Prop)
    {d : ℕ} {p : ℝ}
    (hloc : ∀ i f g, (∀ a ∈ supp i, f a = g a) → (bad i f ↔ bad i g))
    (hdeg : ∀ i : I,
      (Finset.univ.filter fun j : I ↦ j ≠ i ∧ ¬ Disjoint (supp i) (supp j)).card ≤ d)
    (hp0 : 0 ≤ p) (hcrit : 4 * p * ((d : ℝ) + 1) ≤ 1)
    (hprob : ∀ i : I, weightedPiProb w (bad i) ≤ p) :
    ∀ n : ℕ, ∀ S : Finset I, S.card ≤ n →
      (∀ T ⊆ S, (1 - 2 * p) ^ (S \ T).card *
          weightedPiProb w (fun f ↦ ∀ j ∈ T, ¬ bad j f) ≤
        weightedPiProb w (fun f ↦ ∀ j ∈ S, ¬ bad j f)) ∧
      (∀ i ∉ S, weightedPiProb w (fun f ↦ bad i f ∧ ∀ j ∈ S, ¬ bad j f) ≤
        2 * p * weightedPiProb w (fun f ↦ ∀ j ∈ S, ¬ bad j f)) := by
  let x : ℝ := 2 * p
  have hx0 : 0 ≤ x := by positivity
  have hx_le_half : x ≤ 1 / 2 := by
    have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith
  have hx1 : x < 1 := by linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1mx_le_one : 1 - x ≤ 1 := by linarith
  let dep : I → Finset I := fun i ↦
    Finset.univ.filter fun j : I ↦ j ≠ i ∧ ¬ Disjoint (supp i) (supp j)
  have hp_le_lll : ∀ i : I, p ≤ x * (1 - x) ^ (dep i).card := fun i ↦ by
    have hbern : 1 / 2 ≤ (1 - x) ^ d := by
      have h1 := one_sub_pow_ge_one_sub_mul hx1.le d
      have hdx : (d : ℝ) * x ≤ 1 / 2 := by dsimp [x]; nlinarith
      linarith
    have hpow := pow_le_pow_of_le_one h1mx_pos.le h1mx_le_one (hdeg i)
    calc p = x * (1 / 2) := by ring
      _ ≤ x * (1 - x) ^ (dep i).card := mul_le_mul_of_nonneg_left (hbern.trans hpow) hx0
  let good : Finset I → (∀ a, β a) → Prop := fun S f ↦ ∀ j ∈ S, ¬ bad j f
  intro n
  induction n with
  | zero =>
    intro S hScard
    have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hScard)
    subst hSempty
    refine ⟨fun T hT ↦ by rw [Finset.subset_empty.mp hT]; simp, fun i _ ↦ ?_⟩
    have hgood_empty : weightedPiProb w (good ∅) = 1 := by
      rw [weightedPiProb_congr (Q := fun _ ↦ True) fun _ ↦ by simp [good],
        weightedPiProb_true hw]
    have hbad_eq : weightedPiProb w (fun f ↦ bad i f ∧ good ∅ f) = weightedPiProb w (bad i) :=
      weightedPiProb_congr fun f ↦ by simp [good]
    rw [hgood_empty, hbad_eq, mul_one]
    have h1 : (1 - x) ^ (dep i).card ≤ 1 := pow_le_one₀ h1mx_pos.le h1mx_le_one
    exact (hprob i).trans ((hp_le_lll i).trans (by
      simpa [x] using mul_le_mul_of_nonneg_left h1 hx0))
  | @succ n ih =>
    intro S hScard
    rcases S.eq_empty_or_nonempty with rfl | _hSne
    · exact ih ∅ (Nat.zero_le n)
    · have hpart1 : ∀ T ⊆ S, (1 - x) ^ (S \ T).card * weightedPiProb w (good T) ≤
          weightedPiProb w (good S) := by
        intro T hTS
        by_cases hTeq : T = S
        · subst hTeq; simp
        · obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp
            (Finset.sdiff_eq_empty_iff_subset.not.mpr fun h ↦ hTeq (Finset.Subset.antisymm hTS h))
          have hbS : b ∈ S := (Finset.mem_sdiff.mp hb).1
          have hbT : b ∉ T := (Finset.mem_sdiff.mp hb).2
          let S' := S.erase b
          have hS'card : S'.card ≤ n := by
            have hpos := Finset.card_pos.mpr ⟨b, hbS⟩
            have hcard : S'.card = S.card - 1 := Finset.card_erase_of_mem hbS
            omega
          have hTS' : T ⊆ S' := fun y hy ↦ Finset.mem_erase.mpr ⟨fun hyb ↦ hbT (hyb ▸ hy), hTS hy⟩
          have hbS' : b ∉ S' := Finset.notMem_erase b S
          obtain ⟨ih_prod, ih_cond⟩ := ih S' hS'card
          have hgood_S : weightedPiProb w (good S) =
              weightedPiProb w (good S') - weightedPiProb w (fun f ↦ bad b f ∧ good S' f) := by
            have hcongr : weightedPiProb w (good S) =
                weightedPiProb w (fun f ↦ ¬ bad b f ∧ good S' f) := by
              refine weightedPiProb_congr fun f ↦ ?_
              rw [← Finset.insert_erase hbS]
              exact Finset.forall_mem_insert b S' (fun j ↦ ¬ bad j f)
            rw [hcongr, weightedPiProb_not_and]
          have hsdiff_eq : S \ T = insert b (S' \ T) := by
            ext y; simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            by_cases hyb : y = b <;> simp [hyb, hbS, hbT]
          have hbsdiff : b ∉ S' \ T := fun h ↦ hbS' (Finset.mem_sdiff.mp h).1
          rw [hsdiff_eq, Finset.card_insert_of_notMem hbsdiff, pow_succ', mul_assoc]
          have hstep1 : (1 - x) * weightedPiProb w (good S') ≤ weightedPiProb w (good S) := by
            linarith [hgood_S, ih_cond b hbS']
          exact (mul_le_mul_of_nonneg_left (ih_prod T hTS') h1mx_pos.le).trans hstep1
      refine ⟨hpart1, fun i hiS ↦ ?_⟩
      let S₁ := S ∩ dep i
      let S₂ := S \ dep i
      have hS₂_sub : S₂ ⊆ S := Finset.sdiff_subset
      have hS_sdiff : S \ S₂ = S₁ := by
        ext y; simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hS₂_disj : ∀ j ∈ S₂, Disjoint (supp i) (supp j) := by
        intro j hj; by_contra hnd
        exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, fun h ↦ hiS (h ▸ (Finset.mem_sdiff.mp hj).1), hnd⟩)
      have hnum_le := weightedPiProb_mono hw (P := fun f ↦ bad i f ∧ good S f)
        (Q := fun f ↦ bad i f ∧ good S₂ f) fun f ⟨hb, hg⟩ ↦ ⟨hb, fun j hj ↦ hg j (hS₂_sub hj)⟩
      have hindep := weightedPiProb_and_eq_mul_of_disjoint_support hw (supp i) (bad i) (good S₂)
        (hloc i) (fun f g hfg ↦ forall₂_congr fun j hj ↦ not_congr <| hloc j f g fun a ha ↦
          hfg a (Finset.disjoint_right.mp (hS₂_disj j hj) ha))
      have hpow_ge := pow_le_pow_of_le_one h1mx_pos.le h1mx_le_one
        (Finset.card_le_card (Finset.inter_subset_right : S₁ ⊆ dep i))
      have hgood_S_ge : (1 - x) ^ S₁.card * weightedPiProb w (good S₂) ≤
          weightedPiProb w (good S) := by simpa [hS_sdiff] using hpart1 S₂ hS₂_sub
      have hgS₂ := weightedPiProb_nonneg hw (good S₂)
      calc weightedPiProb w (fun f ↦ bad i f ∧ good S f)
          ≤ weightedPiProb w (fun f ↦ bad i f ∧ good S₂ f) := hnum_le
        _ = weightedPiProb w (bad i) * weightedPiProb w (good S₂) := hindep
        _ ≤ p * weightedPiProb w (good S₂) := mul_le_mul_of_nonneg_right (hprob i) hgS₂
        _ ≤ (x * (1 - x) ^ (dep i).card) * weightedPiProb w (good S₂) :=
            mul_le_mul_of_nonneg_right (hp_le_lll i) hgS₂
        _ ≤ (x * (1 - x) ^ S₁.card) * weightedPiProb w (good S₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge hx0) hgS₂
        _ = x * ((1 - x) ^ S₁.card * weightedPiProb w (good S₂)) := by ring
        _ ≤ x * weightedPiProb w (good S) := mul_le_mul_of_nonneg_left hgood_S_ge hx0

/-- Lower bound on the probability that all bad events in `Finset.univ` hold simultaneously,
relative to avoiding a subset `T` of bad events, under the symmetric LLL condition
`4 * p * (d + 1) ≤ 1`. -/
theorem weightedPiProb_good_le_of_localLemma {α I : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    {β : α → Type*} [∀ a, Fintype (β a)]
    {w : ∀ a, β a → ℝ} (hw : IsProbWeight w)
    (supp : I → Finset α) (bad : I → (∀ a, β a) → Prop)
    {d : ℕ} {p : ℝ}
    (hloc : ∀ i f g, (∀ a ∈ supp i, f a = g a) → (bad i f ↔ bad i g))
    (hdeg : ∀ i : I,
      (Finset.univ.filter fun j : I ↦ j ≠ i ∧ ¬ Disjoint (supp i) (supp j)).card ≤ d)
    (hp0 : 0 ≤ p) (hcrit : 4 * p * ((d : ℝ) + 1) ≤ 1)
    (hprob : ∀ i : I, weightedPiProb w (bad i) ≤ p)
    (T : Finset I) :
    weightedPiProb w (fun f ↦ ∀ j ∈ T, ¬ bad j f) * (1 - 2 * p) ^ (Finset.univ \ T).card ≤
      weightedPiProb w (fun f ↦ ∀ i : I, ¬ bad i f) := by
  obtain ⟨hprod, -⟩ :=
    lll_main_invariant hw supp bad hloc hdeg hp0 hcrit hprob (Fintype.card I) Finset.univ le_rfl
  have h1 := hprod T (Finset.subset_univ T)
  have heq : weightedPiProb w (fun f ↦ ∀ j ∈ (Finset.univ : Finset I), ¬ bad j f) =
      weightedPiProb w (fun f ↦ ∀ i : I, ¬ bad i f) :=
    weightedPiProb_congr fun f ↦ by simp
  rw [heq, mul_comm] at h1
  exact h1

/-- Strict positivity of the probability that all bad events are avoided simultaneously under the
symmetric Lovász Local Lemma condition `4 * p * (d + 1) ≤ 1`. -/
theorem weightedPiProb_good_pos_of_localLemma {α I : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    {β : α → Type*} [∀ a, Fintype (β a)]
    {w : ∀ a, β a → ℝ} (hw : IsProbWeight w)
    (supp : I → Finset α) (bad : I → (∀ a, β a) → Prop)
    {d : ℕ} {p : ℝ}
    (hloc : ∀ i f g, (∀ a ∈ supp i, f a = g a) → (bad i f ↔ bad i g))
    (hdeg : ∀ i : I,
      (Finset.univ.filter fun j : I ↦ j ≠ i ∧ ¬ Disjoint (supp i) (supp j)).card ≤ d)
    (hp0 : 0 ≤ p) (hcrit : 4 * p * ((d : ℝ) + 1) ≤ 1)
    (hprob : ∀ i : I, weightedPiProb w (bad i) ≤ p) :
    0 < weightedPiProb w (fun f ↦ ∀ i : I, ¬ bad i f) := by
  have h1 := weightedPiProb_good_le_of_localLemma hw supp bad hloc hdeg hp0 hcrit hprob ∅
  have hempty : weightedPiProb w (fun f ↦ ∀ j ∈ (∅ : Finset I), ¬ bad j f) = 1 := by
    rw [weightedPiProb_congr (Q := fun _ ↦ True) fun _ ↦ by simp, weightedPiProb_true hw]
  rw [hempty, one_mul] at h1
  have h2p : 2 * p ≤ 1 / 2 := by have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith
  exact (pow_pos (by linarith) _).trans_le h1

/-- Conditional Lovász Local Lemma upper bound for an event `ev` supported on `suppE` meeting at
most `dE` bad-event supports:
`P(ev ∧ good) * (1 - 2 p)^dE ≤ P(ev) * P(good)`. -/
theorem weightedPiProb_and_good_le_of_localLemma {α I : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    {β : α → Type*} [∀ a, Fintype (β a)]
    {w : ∀ a, β a → ℝ} (hw : IsProbWeight w)
    (supp : I → Finset α) (bad : I → (∀ a, β a) → Prop)
    {d dE : ℕ} {p : ℝ}
    (hloc : ∀ i f g, (∀ a ∈ supp i, f a = g a) → (bad i f ↔ bad i g))
    (hdeg : ∀ i : I,
      (Finset.univ.filter fun j : I ↦ j ≠ i ∧ ¬ Disjoint (supp i) (supp j)).card ≤ d)
    (hp0 : 0 ≤ p) (hcrit : 4 * p * ((d : ℝ) + 1) ≤ 1)
    (hprob : ∀ i : I, weightedPiProb w (bad i) ≤ p)
    (suppE : Finset α) (ev : (∀ a, β a) → Prop)
    (hlocE : ∀ f g, (∀ a ∈ suppE, f a = g a) → (ev f ↔ ev g))
    (hdegE : (Finset.univ.filter fun j : I ↦ ¬ Disjoint suppE (supp j)).card ≤ dE) :
    weightedPiProb w (fun f ↦ ev f ∧ ∀ i : I, ¬ bad i f) * (1 - 2 * p) ^ dE ≤
      weightedPiProb w ev * weightedPiProb w (fun f ↦ ∀ i : I, ¬ bad i f) := by
  let T : Finset I := Finset.univ.filter fun j : I ↦ Disjoint suppE (supp j)
  have hT_card : (Finset.univ \ T).card ≤ dE := by
    have hcomp : Finset.univ \ T = Finset.univ.filter fun j : I ↦ ¬ Disjoint suppE (supp j) := by
      ext j; simp [T]
    rwa [hcomp]
  have h2p : 2 * p ≤ 1 / 2 := by have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith
  have h1m2p_pos : 0 < 1 - 2 * p := by linarith
  have hpow := pow_le_pow_of_le_one h1m2p_pos.le (by linarith) hT_card
  have hmono := weightedPiProb_mono hw (P := fun f ↦ ev f ∧ ∀ i : I, ¬ bad i f)
    (Q := fun f ↦ ev f ∧ ∀ j ∈ T, ¬ bad j f) fun f ⟨hev, hg⟩ ↦ ⟨hev, fun j _ ↦ hg j⟩
  have hindep := weightedPiProb_and_eq_mul_of_disjoint_support hw suppE ev
    (fun f ↦ ∀ j ∈ T, ¬ bad j f) hlocE
    fun f g hfg ↦ forall₂_congr fun j hj ↦ not_congr <| hloc j f g fun a ha ↦
      hfg a (Finset.disjoint_right.mp (mem_filter.mp hj).2 ha)
  have hgood := weightedPiProb_good_le_of_localLemma hw supp bad hloc hdeg hp0 hcrit hprob T
  have hev0 := weightedPiProb_nonneg hw ev
  have hgoodT0 := weightedPiProb_nonneg hw (fun f ↦ ∀ j ∈ T, ¬ bad j f)
  calc weightedPiProb w (fun f ↦ ev f ∧ ∀ i : I, ¬ bad i f) * (1 - 2 * p) ^ dE
      ≤ weightedPiProb w (fun f ↦ ev f ∧ ∀ j ∈ T, ¬ bad j f) * (1 - 2 * p) ^ dE :=
        mul_le_mul_of_nonneg_right hmono (pow_nonneg h1m2p_pos.le _)
    _ = weightedPiProb w ev *
          (weightedPiProb w (fun f ↦ ∀ j ∈ T, ¬ bad j f) * (1 - 2 * p) ^ dE) := by
        rw [hindep]; ring
    _ ≤ weightedPiProb w ev *
          (weightedPiProb w (fun f ↦ ∀ j ∈ T, ¬ bad j f) * (1 - 2 * p) ^ (Finset.univ \ T).card) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hgoodT0) hev0
    _ ≤ weightedPiProb w ev * weightedPiProb w (fun f ↦ ∀ i : I, ¬ bad i f) :=
        mul_le_mul_of_nonneg_left hgood hev0

/-- Linear-averaging Lovász Local Lemma: under the symmetric LLL condition `4 * p * (d + 1) ≤ 1`,
for any finite weighted family of local events `ev j` (`j ∈ J`) each overlapping at most `dE`
bad-event supports, if `∑ j ∈ J, wt j * weightedPiProb w (ev j) ≤ B * (1 - 2 * p) ^ dE`, then
there exists an LLL-valid configuration `f` with `∑ j ∈ J, (if ev j f then wt j else 0) ≤ B`. -/
theorem exists_forall_not_and_sum_le_of_weightedPiProb_localLemma
    {α I κ : Type*} [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    {β : α → Type*} [∀ a, Fintype (β a)]
    {w : ∀ a, β a → ℝ} (hw : IsProbWeight w)
    (supp : I → Finset α) (bad : I → (∀ a, β a) → Prop)
    {d dE : ℕ} {p : ℝ}
    (hloc : ∀ i f g, (∀ a ∈ supp i, f a = g a) → (bad i f ↔ bad i g))
    (hdeg : ∀ i : I,
      (Finset.univ.filter fun j : I ↦ j ≠ i ∧ ¬ Disjoint (supp i) (supp j)).card ≤ d)
    (hp0 : 0 ≤ p) (hcrit : 4 * p * ((d : ℝ) + 1) ≤ 1)
    (hprob : ∀ i : I, weightedPiProb w (bad i) ≤ p)
    (J : Finset κ) (wt : κ → ℝ) (hwt : ∀ j ∈ J, 0 ≤ wt j)
    (suppE : κ → Finset α) (ev : κ → (∀ a, β a) → Prop) [∀ j, DecidablePred (ev j)]
    (hlocE : ∀ j ∈ J, ∀ f g, (∀ a ∈ suppE j, f a = g a) → (ev j f ↔ ev j g))
    (hdegE : ∀ j ∈ J,
      (Finset.univ.filter fun i : I ↦ ¬ Disjoint (suppE j) (supp i)).card ≤ dE)
    {B : ℝ}
    (hsum : ∑ j ∈ J, wt j * weightedPiProb w (ev j) ≤ B * (1 - 2 * p) ^ dE) :
    ∃ f : ∀ a, β a, (∀ i : I, ¬ bad i f) ∧
      ∑ j ∈ J, (if ev j f then wt j else 0) ≤ B := by
  classical
  let goodUniv : (∀ a, β a) → Prop := fun f ↦ ∀ i : I, ¬ bad i f
  let Z : ℝ := weightedPiProb w goodUniv
  have hZpos := weightedPiProb_good_pos_of_localLemma hw supp bad hloc hdeg hp0 hcrit hprob
  let c : ℝ := (1 - 2 * p) ^ dE
  have h2p : 2 * p ≤ 1 / 2 := by have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith
  have hcpos : 0 < c := pow_pos (by linarith) dE
  let S : (∀ a, β a) → ℝ := fun f ↦ ∑ j ∈ J, (if ev j f then wt j else 0)
  have hswap : (∑ f : ∀ a, β a, (if goodUniv f then configWeight w f else 0) * S f) =
      ∑ j ∈ J, wt j * weightedPiProb w (fun f ↦ ev j f ∧ goodUniv f) := by
    simp_rw [S, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [weightedPiProb_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hg : goodUniv f <;> by_cases he : ev j f <;> simp [hg, he]; ring
  have hbound_c : c * (∑ f : ∀ a, β a, (if goodUniv f then configWeight w f else 0) * S f) ≤
      c * (B * Z) := by
    rw [hswap, Finset.mul_sum]
    calc (∑ j ∈ J, c * (wt j * weightedPiProb w (fun f ↦ ev j f ∧ goodUniv f)))
        = ∑ j ∈ J, wt j * (weightedPiProb w (fun f ↦ ev j f ∧ goodUniv f) * c) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j ∈ J, wt j * (weightedPiProb w (ev j) * Z) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (weightedPiProb_and_good_le_of_localLemma hw supp bad hloc hdeg hp0 hcrit hprob
              (suppE j) (ev j) (hlocE j hj) (hdegE j hj)) (hwt j hj)
      _ = (∑ j ∈ J, wt j * weightedPiProb w (ev j)) * Z := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (B * c) * Z := mul_le_mul_of_nonneg_right hsum hZpos.le
      _ = c * (B * Z) := by ring
  have havg := le_of_mul_le_mul_left hbound_c hcpos
  have hBZ : B * Z = ∑ f : ∀ a, β a, (if goodUniv f then configWeight w f else 0) * B := by
    dsimp only [Z]; rw [weightedPiProb_eq, ← Finset.sum_mul]; ring
  rw [hBZ] at havg
  by_contra hno
  push Not at hno
  have hex : ∃ f₀ ∈ (Finset.univ : Finset (∀ a, β a)),
      (if goodUniv f₀ then configWeight w f₀ else 0) ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hz : (∑ f : ∀ a, β a, if goodUniv f then configWeight w f else 0) = 0 :=
      Finset.sum_eq_zero fun f hf ↦ hzero f hf
    have hZ_sum : 0 < ∑ f : ∀ a, β a, if goodUniv f then configWeight w f else 0 := by
      simpa [Z, weightedPiProb_eq] using hZpos
    linarith
  obtain ⟨f₀, hf₀_mem, hf₀_ne⟩ := hex
  have hf₀_good : goodUniv f₀ := by by_contra hng; simp [hng] at hf₀_ne
  have hf₀_pos : 0 < configWeight w f₀ :=
    lt_of_le_of_ne (configWeight_nonneg hw f₀) (by simpa [hf₀_good] using hf₀_ne.symm)
  have hstrict : (∑ f : ∀ a, β a, (if goodUniv f then configWeight w f else 0) * B) <
      ∑ f : ∀ a, β a, (if goodUniv f then configWeight w f else 0) * S f := by
    refine Finset.sum_lt_sum (fun f _ ↦ ?_) ⟨f₀, hf₀_mem, ?_⟩
    · by_cases hg : goodUniv f
      · simp only [hg, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (hno f hg).le (configWeight_nonneg hw f)
      · simp [hg]
    · simp only [hf₀_good, ↓reduceIte]
      exact mul_lt_mul_of_pos_left (hno f₀ hf₀_good) hf₀_pos
  linarith

end ConditionalLLL

end ProbabilityTheory
