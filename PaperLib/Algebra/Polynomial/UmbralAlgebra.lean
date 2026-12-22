module

public import PaperLib.Algebra.Polynomial.FiniteOperatorCalculus
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Trunc

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rota's Umbral Algebra, Heisenberg-Weyl Conjugate, and Basic Polynomials

This module develops the inverse shift-invariant operator calculus and Rota's umbral algebra on
univariate polynomials over a field `K` of characteristic zero:

1. *Neumann-series inversion in `𝒜_h`*: every `h`-shift-invariant operator `T` with
   `(T 1).eval 0 ≠ 0` admits a unique two-sided shift-invariant inverse `invShiftInvariant`
   constructed via the locally nilpotent Neumann series `(1 - c⁻¹ T)^k`.
2. *Pincherle conjugate and Heisenberg-Weyl relation*: for any delta operator `Q`, its Pincherle
   derivative `Q'` has `(Q' 1).eval 0 ≠ 0`, yielding the unique conjugate operator
   `betaOp = (Q')⁻¹` satisfying `[Q, X β] = 1`, together with explicit formulas for `D`,
   `fwdDiffOp`, and `bwdDiffOp`.
3. *Basic polynomial sequences*: existence and uniqueness of the basic polynomial sequence
   `basicPoly` via `(X β)^n · 1`, degree preservation `natDegree (basicPoly n) = n`, and
   identifications with `X^n`, `fallingStepPoly h n`, and `risingStepPoly h n`.
4. *Umbral equivalence, Rota `*`-product, and formal power series bridge*: the `K`-linear umbral
   transfer equivalence `umbralEquiv` sending `X^n ↦ p_n(X)`, the associative commutative Rota
   product `rotaMul` satisfying `p_m *_Q p_n = p_{m+n}` and the Leibniz rule `Q (f *_Q g) =
   (Q f) *_Q g + f *_Q (Q g)`, truncation of `PowerSeries` to `K[X]` commuting with derivatives,
   and explicit rational sharpness witnesses.

## Main declarations

* `Polynomial.Rota.invShiftInvariant`, `Polynomial.Rota.comp_invShiftInvariant`,
  `Polynomial.Rota.invShiftInvariant_comp`, `Polynomial.Rota.invShiftInvariant_unique`:
  Neumann-series inverse of shift-invariant operators with nonzero constant evaluation.
* `Polynomial.Rota.betaOp`, `Polynomial.Rota.heisenbergWeyl_commutator`: the conjugate operator
  `β = (Q')⁻¹` and the Heisenberg-Weyl commutation relation `[Q, X β] = 1`.
* `Polynomial.Rota.IsBasicPolySeq`, `Polynomial.Rota.basicPoly`,
  `Polynomial.Rota.isBasicPolySeq_basicPoly`, `Polynomial.Rota.eq_basicPoly_of_isBasicPolySeq`:
  existence and uniqueness of basic polynomial sequences.
* `Polynomial.Rota.umbralEquiv`, `Polynomial.Rota.rotaMul`,
  `Polynomial.Rota.apply_rotaMul_leibniz`, `Polynomial.Rota.truncUmbral`,
  `Polynomial.Rota.truncUmbral_derivative`: Rota's umbral transfer equivalence, `*`-product
  Leibniz rule, and `PowerSeries` truncation bridge.

## References

* Miguel A. Rodríguez, Piergiulio Tempesta, *A new discretization of the Euler equation via the
  finite operator theory*, arXiv:2507.05040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Polynomial.Rota

section FieldHelpers

variable {K : Type*} [Field K]

private lemma isShiftInvariant_neumann {h c : K} {T : Module.End K K[X]}
    (hT : IsShiftInvariant h T) : IsShiftInvariant h (LinearMap.id - c⁻¹ • T) :=
  (IsShiftInvariant.id h).sub (hT.smul c⁻¹)

private lemma neumann_apply_one_eval_zero {T : Module.End K K[X]}
    (hc : (T 1).eval 0 ≠ 0) :
    (((LinearMap.id : Module.End K K[X]) - ((T 1).eval 0)⁻¹ • T) (1 : K[X])).eval 0 = 0 := by
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_smul, smul_eq_mul,
    inv_mul_cancel₀ hc, sub_self]

/-- Evaluating the Pincherle derivative `Q' 1` at `0` recovers the constant `Q X`. -/
theorem pincherleDeriv_apply_one_eval_zero {h : K} (hh : h ≠ 0)
    {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q) :
    (pincherleDeriv Q 1).eval 0 = (Q X).eval 0 := by
  have hreg : IsRegular h := IsRegular.of_ne_zero hh
  have hQ1 : Q 1 = 0 := by simpa using hQ.apply_C hreg 1
  simp [pincherleDeriv_apply, hQ1]

/-- For any delta operator `Q`, `(Q' 1).eval 0 ≠ 0`. -/
theorem pincherleDeriv_apply_one_eval_zero_ne_zero {h : K} (hh : h ≠ 0)
    {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q) :
    (pincherleDeriv Q 1).eval 0 ≠ 0 := by
  obtain ⟨c, hc0, hQX⟩ := ((isDeltaOperator_iff h Q).mp hQ).2
  rw [pincherleDeriv_apply_one_eval_zero hh hQ, hQX, Polynomial.eval_C]
  exact hc0

/-- Predicate characterizing a sequence `{p_n}` of basic polynomials associated with an operator
`Q`: `p_0 = 1`, `p_n(0) = 0` for `n > 0`, and `Q p_n = n p_{n-1}`. -/
def IsBasicPolySeq (Q : Module.End K K[X]) (p : ℕ → K[X]) : Prop :=
  p 0 = 1 ∧ (∀ n : ℕ, 0 < n → (p n).eval 0 = 0) ∧ ∀ n : ℕ, Q (p n) = (n : K) • p (n - 1)

theorem isBasicPolySeq_def (Q : Module.End K K[X]) (p : ℕ → K[X]) :
    IsBasicPolySeq Q p ↔
      p 0 = 1 ∧ (∀ n : ℕ, 0 < n → (p n).eval 0 = 0) ∧ ∀ n : ℕ, Q (p n) = (n : K) • p (n - 1) :=
  Iff.rfl

theorem isBasicPolySeq_iff {Q : Module.End K K[X]} {p : ℕ → K[X]} :
    IsBasicPolySeq Q p ↔
      p 0 = 1 ∧ (∀ n : ℕ, 0 < n → (p n).eval 0 = 0) ∧
        ∀ n : ℕ, Q (p n) = (n : K) • p (n - 1) :=
  Iff.rfl

end FieldHelpers

section InverseAndBeta

variable {K : Type*} [Field K] [CharZero K]

private lemma neumann_pow_apply_eq_zero {h : K} (hh : h ≠ 0)
    {T : Module.End K K[X]} (hT : IsShiftInvariant h T) (hc : (T 1).eval 0 ≠ 0)
    {m : ℕ} {p : K[X]} (hp : p.natDegree < m) :
    ((((LinearMap.id : Module.End K K[X]) - ((T 1).eval 0)⁻¹ • T) ^ m) p) = 0 :=
  (isShiftInvariant_neumann hT).pow_apply_eq_zero_of_apply_one_zero hh
    (neumann_apply_one_eval_zero hc) m p hp

private lemma sum_neumann_eq_of_le {h : K} (hh : h ≠ 0)
    {T : Module.End K K[X]} (hT : IsShiftInvariant h T) (hc : (T 1).eval 0 ≠ 0)
    {M : ℕ} {p : K[X]} (hp : p.natDegree ≤ M) :
    ∑ k ∈ Finset.range (M + 1),
        ((((LinearMap.id : Module.End K K[X]) - ((T 1).eval 0)⁻¹ • T) ^ k) p) =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        ((((LinearMap.id : Module.End K K[X]) - ((T 1).eval 0)⁻¹ • T) ^ k) p) := by
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp))]
  intro k _ hnot
  have hgt : p.natDegree < k := by
    by_contra hle
    exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hle)))
  exact neumann_pow_apply_eq_zero hh hT hc hgt

/-- Two-sided inverse of an `h`-shift-invariant operator `T` satisfying `(T 1).eval 0 ≠ 0`,
constructed as the terminating Neumann series `c⁻¹ ∑_{k ≤ deg p} (1 - c⁻¹ T)^k p` where
`c = (T 1).eval 0`. -/
def invShiftInvariant {h : K} (hh : h ≠ 0) {T : Module.End K K[X]}
    (hT : IsShiftInvariant h T) (hc : (T 1).eval 0 ≠ 0) : Module.End K K[X] where
  toFun p := ((T 1).eval 0)⁻¹ •
    ∑ k ∈ Finset.range (p.natDegree + 1),
      ((((LinearMap.id : Module.End K K[X]) - ((T 1).eval 0)⁻¹ • T) ^ k) p)
  map_add' p q := by
    let M := max p.natDegree q.natDegree
    have hpq : (p + q).natDegree ≤ M := (Polynomial.natDegree_add_le p q).trans le_rfl
    have hp : p.natDegree ≤ M := le_max_left _ _
    have hq : q.natDegree ≤ M := le_max_right _ _
    rw [← sum_neumann_eq_of_le hh hT hc hpq,
      ← sum_neumann_eq_of_le hh hT hc hp,
      ← sum_neumann_eq_of_le hh hT hc hq, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact map_add _ p q
  map_smul' a p := by
    have hap : (a • p).natDegree ≤ p.natDegree := Polynomial.natDegree_smul_le a p
    rw [← sum_neumann_eq_of_le hh hT hc hap, RingHom.id_apply, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact map_smul _ a p

theorem invShiftInvariant_def {h : K} (hh : h ≠ 0) {T : Module.End K K[X]}
    (hT : IsShiftInvariant h T) (hc : (T 1).eval 0 ≠ 0) (p : K[X]) :
    invShiftInvariant hh hT hc p = ((T 1).eval 0)⁻¹ •
      ∑ k ∈ Finset.range (p.natDegree + 1),
        ((((LinearMap.id : Module.End K K[X]) - ((T 1).eval 0)⁻¹ • T) ^ k) p) := by
  rfl

theorem invShiftInvariant_apply_of_le {h : K} (hh : h ≠ 0) {T : Module.End K K[X]}
    (hT : IsShiftInvariant h T) (hc : (T 1).eval 0 ≠ 0) {M : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ M) :
    invShiftInvariant hh hT hc p = ((T 1).eval 0)⁻¹ •
      ∑ k ∈ Finset.range (M + 1),
        ((((LinearMap.id : Module.End K K[X]) - ((T 1).eval 0)⁻¹ • T) ^ k) p) := by
  rw [invShiftInvariant_def, sum_neumann_eq_of_le hh hT hc hp]

/-- The Neumann-series inverse `invShiftInvariant hh hT hc` is `h`-shift-invariant. -/
theorem invShiftInvariant_isShiftInvariant {h : K} (hh : h ≠ 0) {T : Module.End K K[X]}
    (hT : IsShiftInvariant h T) (hc : (T 1).eval 0 ≠ 0) :
    IsShiftInvariant h (invShiftInvariant hh hT hc) := by
  rw [isShiftInvariant_iff]
  intro p
  have hdeg : (shiftOp h p).natDegree = p.natDegree := natDegree_shiftOp h p
  rw [invShiftInvariant_def, hdeg, invShiftInvariant_def, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : IsShiftInvariant h
      (((LinearMap.id : Module.End K K[X]) - ((T 1).eval 0)⁻¹ • T) ^ k) :=
    (isShiftInvariant_neumann hT).pow k
  exact (isShiftInvariant_iff h _).mp hpow p

/-- Right-inverse identity `T ∘ (invShiftInvariant hh hT hc) = 1`. -/
theorem comp_invShiftInvariant {h : K} (hh : h ≠ 0) {T : Module.End K K[X]}
    (hT : IsShiftInvariant h T) (hc : (T 1).eval 0 ≠ 0) :
    T ∘ₗ invShiftInvariant hh hT hc = LinearMap.id := by
  refine LinearMap.ext fun p ↦ ?_
  let c : K := (T 1).eval 0
  let N : Module.End K K[X] := (LinearMap.id : Module.End K K[X]) - c⁻¹ • T
  have hT_eq : c⁻¹ • T = LinearMap.id - N := by
    simp only [N, sub_sub_cancel]
  rw [LinearMap.comp_apply, LinearMap.id_apply, invShiftInvariant_def]
  change T (c⁻¹ • ∑ k ∈ Finset.range (p.natDegree + 1), (N ^ k) p) = p
  rw [map_smul, ← LinearMap.smul_apply, hT_eq, LinearMap.sub_apply, LinearMap.id_apply, map_sum]
  have hshift : ∑ k ∈ Finset.range (p.natDegree + 1), N ((N ^ k) p) =
      ∑ k ∈ Finset.range (p.natDegree + 1), (N ^ (k + 1)) p := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', mul_apply_eq_comp]
  rw [hshift]
  have htele : ∑ k ∈ Finset.range (p.natDegree + 1), (N ^ k) p -
      ∑ k ∈ Finset.range (p.natDegree + 1), (N ^ (k + 1)) p =
      (N ^ 0) p - (N ^ (p.natDegree + 1)) p := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub' (fun k ↦ (N ^ k) p) (p.natDegree + 1)
  have hNend : (N ^ (p.natDegree + 1)) p = 0 :=
    neumann_pow_apply_eq_zero hh hT hc (Nat.lt_succ_self p.natDegree)
  rw [htele, pow_zero, one_apply_eq_self, hNend, sub_zero]

/-- Left-inverse identity `(invShiftInvariant hh hT hc) ∘ T = 1`. -/
theorem invShiftInvariant_comp {h : K} (hh : h ≠ 0) {T : Module.End K K[X]}
    (hT : IsShiftInvariant h T) (hc : (T 1).eval 0 ≠ 0) :
    invShiftInvariant hh hT hc ∘ₗ T = LinearMap.id := by
  rw [(invShiftInvariant_isShiftInvariant hh hT hc).comm hh hT]
  exact comp_invShiftInvariant hh hT hc

/-- Any right inverse to `T` in `Module.End K K[X]` coincides with `invShiftInvariant hh hT hc`. -/
theorem invShiftInvariant_unique {h : K} (hh : h ≠ 0) {T R : Module.End K K[X]}
    (hT : IsShiftInvariant h T) (hc : (T 1).eval 0 ≠ 0) (hTR : T ∘ₗ R = LinearMap.id) :
    R = invShiftInvariant hh hT hc := by
  calc
    R = LinearMap.id ∘ₗ R := (LinearMap.id_comp R).symm
    _ = (invShiftInvariant hh hT hc ∘ₗ T) ∘ₗ R := by rw [invShiftInvariant_comp hh hT hc]
    _ = invShiftInvariant hh hT hc ∘ₗ (T ∘ₗ R) := LinearMap.comp_assoc _ _ _
    _ = invShiftInvariant hh hT hc := by rw [hTR, LinearMap.comp_id]

/-- `invShiftInvariant hh hT hc` preserves polynomial degree. -/
theorem natDegree_invShiftInvariant {h : K} (hh : h ≠ 0) {T : Module.End K K[X]}
    (hT : IsShiftInvariant h T) (hc : (T 1).eval 0 ≠ 0) (p : K[X]) :
    (invShiftInvariant hh hT hc p).natDegree = p.natDegree := by
  refine le_antisymm ((invShiftInvariant_isShiftInvariant hh hT hc).natDegree_le hh p) ?_
  have hcomp := LinearMap.congr_fun (comp_invShiftInvariant hh hT hc) p
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hcomp
  conv_lhs => rw [← hcomp]
  exact hT.natDegree_le hh (invShiftInvariant hh hT hc p)

/-- The Pincherle conjugate operator `β = (Q')⁻¹` associated with a delta operator `Q`. -/
def betaOp {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q) :
    Module.End K K[X] :=
  invShiftInvariant hh hQ.isShiftInvariant.pincherleDeriv
    (pincherleDeriv_apply_one_eval_zero_ne_zero hh hQ)

theorem betaOp_def {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q) :
    betaOp hh hQ = invShiftInvariant hh hQ.isShiftInvariant.pincherleDeriv
      (pincherleDeriv_apply_one_eval_zero_ne_zero hh hQ) := by
  rfl

theorem betaOp_isShiftInvariant {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) : IsShiftInvariant h (betaOp hh hQ) :=
  invShiftInvariant_isShiftInvariant hh hQ.isShiftInvariant.pincherleDeriv
    (pincherleDeriv_apply_one_eval_zero_ne_zero hh hQ)

theorem pincherleDeriv_comp_betaOp {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) :
    pincherleDeriv Q ∘ₗ betaOp hh hQ = LinearMap.id :=
  comp_invShiftInvariant hh hQ.isShiftInvariant.pincherleDeriv
    (pincherleDeriv_apply_one_eval_zero_ne_zero hh hQ)

theorem betaOp_comp_pincherleDeriv {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) :
    betaOp hh hQ ∘ₗ pincherleDeriv Q = LinearMap.id :=
  invShiftInvariant_comp hh hQ.isShiftInvariant.pincherleDeriv
    (pincherleDeriv_apply_one_eval_zero_ne_zero hh hQ)

/-- Characterization of `betaOp hh hQ` as the unique right inverse to `pincherleDeriv Q`. -/
theorem betaOp_unique {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q)
    {R : Module.End K K[X]} (hR : pincherleDeriv Q ∘ₗ R = LinearMap.id) :
    R = betaOp hh hQ :=
  invShiftInvariant_unique hh hQ.isShiftInvariant.pincherleDeriv
    (pincherleDeriv_apply_one_eval_zero_ne_zero hh hQ) hR

theorem natDegree_betaOp {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q)
    (p : K[X]) : (betaOp hh hQ p).natDegree = p.natDegree :=
  natDegree_invShiftInvariant hh hQ.isShiftInvariant.pincherleDeriv
    (pincherleDeriv_apply_one_eval_zero_ne_zero hh hQ) p

/-- **Heisenberg-Weyl relation**: for every delta operator `Q` and its conjugate `β = (Q')⁻¹`,
the commutator `[Q, X β] = Q ∘ (X β) - (X β) ∘ Q` equals the identity. -/
theorem heisenbergWeyl_commutator {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) :
    Q ∘ₗ (mulX K ∘ₗ betaOp hh hQ) - (mulX K ∘ₗ betaOp hh hQ) ∘ₗ Q = LinearMap.id := by
  have hcomm : betaOp hh hQ ∘ₗ Q = Q ∘ₗ betaOp hh hQ :=
    (betaOp_isShiftInvariant hh hQ).comm hh hQ.isShiftInvariant
  calc
    Q ∘ₗ (mulX K ∘ₗ betaOp hh hQ) - (mulX K ∘ₗ betaOp hh hQ) ∘ₗ Q
        = (Q ∘ₗ mulX K) ∘ₗ betaOp hh hQ - mulX K ∘ₗ (betaOp hh hQ ∘ₗ Q) := by
          simp only [LinearMap.comp_assoc]
    _ = (Q ∘ₗ mulX K) ∘ₗ betaOp hh hQ - (mulX K ∘ₗ Q) ∘ₗ betaOp hh hQ := by
          rw [hcomm, ← LinearMap.comp_assoc]
    _ = (Q ∘ₗ mulX K - mulX K ∘ₗ Q) ∘ₗ betaOp hh hQ := by rw [LinearMap.sub_comp]
    _ = pincherleDeriv Q ∘ₗ betaOp hh hQ := by rw [pincherleDeriv_def]
    _ = LinearMap.id := pincherleDeriv_comp_betaOp hh hQ

/-- Pointwise form of the Heisenberg-Weyl relation: `Q (X * β p) = X * β (Q p) + p`. -/
theorem apply_mulX_betaOp {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q)
    (p : K[X]) :
    Q (X * betaOp hh hQ p) = X * betaOp hh hQ (Q p) + p := by
  have hhw := LinearMap.congr_fun (heisenbergWeyl_commutator hh hQ) p
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, mulX_apply, LinearMap.id_apply] at hhw
  exact eq_add_of_sub_eq' hhw

/-- For the standard derivative `D`, `betaOp = 1`. -/
theorem betaOp_derivative_eq_id {h : K} (hh : h ≠ 0) :
    betaOp hh (isDeltaOperator_derivative h) = LinearMap.id := by
  symm
  refine betaOp_unique hh (isDeltaOperator_derivative h) ?_
  refine LinearMap.ext fun p ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, pincherleDeriv_apply,
    Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, add_sub_cancel_right]

/-- For the forward difference `fwdDiffOp h`, `betaOp = T_{-h}`. -/
theorem betaOp_fwdDiffOp_eq_shiftOp_neg {h : K} (hh : h ≠ 0) :
    betaOp hh (isDeltaOperator_fwdDiffOp hh) = (shiftOp (-h)).toLinearMap := by
  symm
  refine betaOp_unique hh (isDeltaOperator_fwdDiffOp hh) ?_
  have hpd : pincherleDeriv (fwdDiffOp h) = (shiftOp h).toLinearMap := by
    refine LinearMap.ext fun p ↦ ?_
    rw [pincherleDeriv_apply, fwdDiffOp_apply, fwdDiffOp_apply, map_mul, shiftOp_X]
    simp only [AlgHom.toLinearMap_apply, Polynomial.smul_eq_C_mul]
    calc
      C h⁻¹ * ((X + C h) * shiftOp h p - X * p) - X * (C h⁻¹ * (shiftOp h p - p))
          = (C h⁻¹ * C h) * shiftOp h p := by ring
      _ = C (h⁻¹ * h) * shiftOp h p := by rw [← C_mul]
      _ = shiftOp h p := by rw [inv_mul_cancel₀ hh, C_1, one_mul]
  rw [hpd, shiftOp_comp_neg]

/-- For the backward difference `bwdDiffOp h`, `betaOp = T_h`. -/
theorem betaOp_bwdDiffOp_eq_shiftOp {h : K} (hh : h ≠ 0) :
    betaOp hh (isDeltaOperator_bwdDiffOp hh) = (shiftOp h).toLinearMap := by
  symm
  refine betaOp_unique hh (isDeltaOperator_bwdDiffOp hh) ?_
  have hpd : pincherleDeriv (bwdDiffOp h) = (shiftOp (-h)).toLinearMap := by
    refine LinearMap.ext fun p ↦ ?_
    rw [pincherleDeriv_apply, bwdDiffOp_apply, bwdDiffOp_apply, map_mul, shiftOp_X, C_neg,
      ← sub_eq_add_neg]
    simp only [AlgHom.toLinearMap_apply, Polynomial.smul_eq_C_mul]
    calc
      C h⁻¹ * (X * p - (X - C h) * shiftOp (-h) p) - X * (C h⁻¹ * (p - shiftOp (-h) p))
          = (C h⁻¹ * C h) * shiftOp (-h) p := by ring
      _ = C (h⁻¹ * h) * shiftOp (-h) p := by rw [← C_mul]
      _ = shiftOp (-h) p := by rw [inv_mul_cancel₀ hh, C_1, one_mul]
  rw [hpd, shiftOp_neg_comp]

end InverseAndBeta

section BasicPolynomials

variable {K : Type*} [Field K] [CharZero K]

/-- Canonical basic polynomial sequence `p_n = (X β)^n · 1` associated with a delta operator
`Q`. -/
def basicPoly {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q)
    (n : ℕ) : K[X] :=
  ((mulX K ∘ₗ betaOp hh hQ) ^ n) 1

theorem basicPoly_def {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q)
    (n : ℕ) :
    basicPoly hh hQ n = ((mulX K ∘ₗ betaOp hh hQ) ^ n) 1 := by
  rfl

@[simp]
theorem basicPoly_zero {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q) :
    basicPoly hh hQ 0 = 1 := by
  rw [basicPoly_def, pow_zero, one_apply_eq_self]

@[simp]
theorem basicPoly_succ {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q)
    (n : ℕ) :
    basicPoly hh hQ (n + 1) = X * betaOp hh hQ (basicPoly hh hQ n) := by
  rw [basicPoly_def, pow_succ', mul_apply_eq_comp, LinearMap.comp_apply, mulX_apply, basicPoly_def]

@[simp]
theorem eval_zero_basicPoly {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) {n : ℕ} (hn : 0 < n) :
    (basicPoly hh hQ n).eval 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [basicPoly_succ]
  simp

theorem basicPoly_ne_zero {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q)
    (n : ℕ) : basicPoly hh hQ n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [basicPoly_succ]
    refine mul_ne_zero Polynomial.X_ne_zero ?_
    intro h0
    have hcomp := LinearMap.congr_fun (pincherleDeriv_comp_betaOp hh hQ) (basicPoly hh hQ n)
    rw [LinearMap.comp_apply, LinearMap.id_apply, h0, map_zero] at hcomp
    exact ih hcomp.symm

@[simp]
theorem natDegree_basicPoly {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (n : ℕ) :
    (basicPoly hh hQ n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [basicPoly_succ]
    have hq0 : betaOp hh hQ (basicPoly hh hQ n) ≠ 0 := by
      intro h0
      have hcomp := LinearMap.congr_fun (pincherleDeriv_comp_betaOp hh hQ) (basicPoly hh hQ n)
      rw [LinearMap.comp_apply, LinearMap.id_apply, h0, map_zero] at hcomp
      exact basicPoly_ne_zero hh hQ n hcomp.symm
    rw [Polynomial.natDegree_X_mul hq0, natDegree_betaOp, ih]

theorem apply_basicPoly_succ {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (n : ℕ) :
    Q (basicPoly hh hQ (n + 1)) = ((n + 1 : ℕ) : K) • basicPoly hh hQ n := by
  induction n with
  | zero =>
    have hreg : IsRegular h := IsRegular.of_ne_zero hh
    have hQ1 : Q 1 = 0 := by simpa using hQ.apply_C hreg 1
    rw [basicPoly_succ, basicPoly_zero, apply_mulX_betaOp hh hQ, hQ1, map_zero, mul_zero,
      zero_add]
    simp
  | succ n ih =>
    rw [basicPoly_succ, apply_mulX_betaOp hh hQ, ih, map_smul]
    have heq : (X * (((n + 1 : ℕ) : K) • betaOp hh hQ (basicPoly hh hQ n))) =
        ((n + 1 : ℕ) : K) • basicPoly hh hQ (n + 1) := by
      rw [basicPoly_succ, mul_smul_comm]
    rw [heq]
    conv_lhs =>
      rhs
      rw [← one_smul K (basicPoly hh hQ (n + 1))]
    rw [← add_smul]
    congr 1
    push_cast
    ring

theorem apply_basicPoly {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q)
    (n : ℕ) :
    Q (basicPoly hh hQ n) = (n : K) • basicPoly hh hQ (n - 1) := by
  cases n with
  | zero =>
    have hreg : IsRegular h := IsRegular.of_ne_zero hh
    have hQ1 : Q 1 = 0 := by simpa using hQ.apply_C hreg 1
    simp [hQ1]
  | succ n =>
    simpa using apply_basicPoly_succ hh hQ n

/-- Existence of basic polynomials: `basicPoly hh hQ` satisfies `IsBasicPolySeq Q`. -/
theorem isBasicPolySeq_basicPoly {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) :
    IsBasicPolySeq Q (basicPoly hh hQ) :=
  ⟨basicPoly_zero hh hQ, fun _ hn ↦ eval_zero_basicPoly hh hQ hn, apply_basicPoly hh hQ⟩

/-- Uniqueness of basic polynomials: every `IsBasicPolySeq Q p` coincides with `basicPoly hh hQ`. -/
theorem eq_basicPoly_of_isBasicPolySeq {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) {p : ℕ → K[X]} (hp : IsBasicPolySeq Q p) (n : ℕ) :
    p n = basicPoly hh hQ n := by
  induction n with
  | zero => rw [hp.1, basicPoly_zero]
  | succ n ih =>
    have hdiff : Q (p (n + 1) - basicPoly hh hQ (n + 1)) = 0 := by
      rw [map_sub, hp.2.2 (n + 1), Nat.add_sub_cancel, apply_basicPoly_succ hh hQ n, ih, sub_self]
    have hC := hQ.eq_C_of_apply_eq_zero hh hdiff
    have hev : (p (n + 1) - basicPoly hh hQ (n + 1)).eval 0 = 0 := by
      rw [Polynomial.eval_sub, hp.2.1 (n + 1) (Nat.succ_pos n),
        eval_zero_basicPoly hh hQ (Nat.succ_pos n), sub_self]
    rw [hev, map_zero, sub_eq_zero] at hC
    exact hC

/-- Basic polynomials for `Polynomial.derivative` are the monomials `X ^ n`. -/
theorem basicPoly_derivative {h : K} (hh : h ≠ 0) (n : ℕ) :
    basicPoly hh (isDeltaOperator_derivative h) n = X ^ n := by
  symm
  refine eq_basicPoly_of_isBasicPolySeq hh (isDeltaOperator_derivative h) ?_ n
  refine ⟨by simp, fun m hm ↦ by simp [Nat.ne_of_gt hm], fun m ↦ ?_⟩
  cases m with
  | zero => simp
  | succ m =>
    simp only [Polynomial.derivative_X_pow, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      ← Polynomial.smul_eq_C_mul]

/-- Basic polynomials for `fwdDiffOp h` are `fallingStepPoly h n`. -/
theorem basicPoly_fwdDiffOp {h : K} (hh : h ≠ 0) (n : ℕ) :
    basicPoly hh (isDeltaOperator_fwdDiffOp hh) n = fallingStepPoly h n := by
  symm
  refine eq_basicPoly_of_isBasicPolySeq hh (isDeltaOperator_fwdDiffOp hh) ?_ n
  exact ⟨fallingStepPoly_zero h, fun _ hm ↦ eval_zero_fallingStepPoly h hm,
    fwdDiffOp_fallingStepPoly_nat hh⟩

/-- Basic polynomials for `bwdDiffOp h` are `risingStepPoly h n`. -/
theorem basicPoly_bwdDiffOp {h : K} (hh : h ≠ 0) (n : ℕ) :
    basicPoly hh (isDeltaOperator_bwdDiffOp hh) n = risingStepPoly h n := by
  symm
  refine eq_basicPoly_of_isBasicPolySeq hh (isDeltaOperator_bwdDiffOp hh) ?_ n
  refine ⟨risingStepPoly_zero h, fun _ hm ↦ eval_zero_risingStepPoly h hm, fun m ↦ ?_⟩
  cases m with
  | zero => simp [bwdDiffOp_apply]
  | succ m => simpa using bwdDiffOp_risingStepPoly hh m

end BasicPolynomials

section UmbralLinearHelpers

variable {K : Type*} [Field K]

private def umbralLinearMap (p : ℕ → K[X]) : K[X] →ₗ[K] K[X] where
  toFun f := f.sum fun k a ↦ a • p k
  map_add' f g :=
    Polynomial.sum_add_index f g (fun k a ↦ a • p k) (fun _ ↦ zero_smul K _)
      (fun _ _ _ ↦ add_smul _ _ _)
  map_smul' c f := by
    rw [RingHom.id_apply]
    have hsm : (c • f).sum (fun k a ↦ a • p k) = f.sum (fun k a ↦ (c * a) • p k) :=
      Polynomial.sum_smul_index f c (fun k a ↦ a • p k) (fun _ ↦ zero_smul K _)
    rw [hsm]
    simp only [Polynomial.sum, Finset.smul_sum, smul_smul]

private lemma umbralLinearMap_apply (p : ℕ → K[X]) (f : K[X]) :
    umbralLinearMap p f = f.sum fun k a ↦ a • p k := rfl

private lemma umbralLinearMap_X_pow (p : ℕ → K[X]) (n : ℕ) :
    umbralLinearMap p (X ^ n) = p n := by
  rw [umbralLinearMap_apply, Polynomial.X_pow_eq_monomial,
    Polynomial.sum_monomial_index 1 (fun k a ↦ a • p k) (zero_smul K (p n))]
  exact one_smul K (p n)

private lemma umbralLinearMap_eq_sum_range (p : ℕ → K[X]) {N : ℕ} {f : K[X]}
    (hf : f.natDegree ≤ N) :
    umbralLinearMap p f = ∑ k ∈ Finset.range (N + 1), f.coeff k • p k := by
  rw [umbralLinearMap_apply]
  exact Polynomial.sum_over_range' (p := f) (f := fun k a ↦ a • p k)
    (fun k ↦ zero_smul K (p k)) (N + 1) (Nat.lt_succ_of_le hf)

private lemma poly_ne_zero_of_natDegree_eq {p : ℕ → K[X]} (hp0 : p 0 ≠ 0)
    (hp : ∀ n, (p n).natDegree = n) (n : ℕ) : p n ≠ 0 := by
  cases n with
  | zero => exact hp0
  | succ m =>
    intro h0
    have hdeg := hp (m + 1)
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact Nat.succ_ne_zero m hdeg.symm

private lemma coeff_self_ne_zero_of_natDegree_eq {p : ℕ → K[X]} (hp0 : p 0 ≠ 0)
    (hp : ∀ n, (p n).natDegree = n) (n : ℕ) : (p n).coeff n ≠ 0 := by
  have hne := poly_ne_zero_of_natDegree_eq hp0 hp n
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hne
  rwa [Polynomial.leadingCoeff, hp n] at hl

private lemma umbralLinearMap_injective {p : ℕ → K[X]} (hp0 : p 0 ≠ 0)
    (hp : ∀ n, (p n).natDegree = n) : Function.Injective (umbralLinearMap p) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  let d := f.natDegree
  have hsum := umbralLinearMap_eq_sum_range p (le_refl d)
  rw [hf] at hsum
  have hcoeff := congrArg (fun q : K[X] ↦ q.coeff d) hsum
  have hlin : (∑ k ∈ Finset.range (d + 1), f.coeff k • p k).coeff d =
      ∑ k ∈ Finset.range (d + 1), (f.coeff k • p k).coeff d :=
    map_sum (Polynomial.lcoeff K d) _ _
  rw [Polynomial.coeff_zero, hlin, Finset.sum_range_succ] at hcoeff
  have hlow : ∑ k ∈ Finset.range d, (f.coeff k • p k).coeff d = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : (p k).natDegree < d := by
      rw [hp k]
      exact Finset.mem_range.mp hk
    rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_eq_zero_of_natDegree_lt hklt,
      smul_zero]
  rw [hlow, zero_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hcoeff
  have hfd : f.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hpd : (p d).coeff d ≠ 0 := coeff_self_ne_zero_of_natDegree_eq hp0 hp d
  exact mul_ne_zero hfd hpd hcoeff.symm

private lemma umbralLinearMap_surjective_of_le {p : ℕ → K[X]} (hp0 : p 0 ≠ 0)
    (hp : ∀ n, (p n).natDegree = n) :
    ∀ (n : ℕ) (q : K[X]), q.natDegree ≤ n → ∃ f : K[X], umbralLinearMap p f = q
  | 0, q, hq => by
    have hpd : (p 0).coeff 0 ≠ 0 := coeff_self_ne_zero_of_natDegree_eq hp0 hp 0
    have hpC : p 0 = C ((p 0).coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero (hp 0).le
    have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hq
    let a : K := q.coeff 0 * ((p 0).coeff 0)⁻¹
    refine ⟨C a, ?_⟩
    rw [← mul_one (C a), ← Polynomial.smul_eq_C_mul, map_smul]
    have hX0 : (1 : K[X]) = X ^ 0 := (pow_zero X).symm
    rw [hX0, umbralLinearMap_X_pow, hpC, Polynomial.smul_eq_C_mul, ← C_mul]
    rw [hqC]
    congr 1
    simp [a, mul_assoc, inv_mul_cancel₀ hpd]
  | n + 1, q, hq => by
    have hpd : (p (n + 1)).coeff (n + 1) ≠ 0 := coeff_self_ne_zero_of_natDegree_eq hp0 hp (n + 1)
    let a : K := q.coeff (n + 1) * ((p (n + 1)).coeff (n + 1))⁻¹
    let q' : K[X] := q - a • p (n + 1)
    have hq'_deg : q'.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      have hN' : n + 1 ≤ N := hN
      rcases eq_or_lt_of_le hN' with rfl | hgt
      · simp only [q', a, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        calc
          q.coeff (n + 1) - q.coeff (n + 1) * ((p (n + 1)).coeff (n + 1))⁻¹ *
              (p (n + 1)).coeff (n + 1)
              = q.coeff (n + 1) - q.coeff (n + 1) * (((p (n + 1)).coeff (n + 1))⁻¹ *
                  (p (n + 1)).coeff (n + 1)) := by ring
          _ = q.coeff (n + 1) - q.coeff (n + 1) * 1 := by rw [inv_mul_cancel₀ hpd]
          _ = 0 := by ring
      · have hq0 : q.coeff N = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hgt)
        have hpN : (p (n + 1)).coeff N = 0 := by
          refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
          rw [hp (n + 1)]
          exact hgt
        simp only [q', Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hq0,
          hpN, mul_zero, sub_zero]
    obtain ⟨f', hf'⟩ := umbralLinearMap_surjective_of_le hp0 hp n q' hq'_deg
    refine ⟨f' + a • X ^ (n + 1), ?_⟩
    rw [map_add, map_smul, hf', umbralLinearMap_X_pow]
    simp only [q', sub_add_cancel]

private lemma umbralLinearMap_bijective {p : ℕ → K[X]} (hp0 : p 0 ≠ 0)
    (hp : ∀ n, (p n).natDegree = n) : Function.Bijective (umbralLinearMap p) :=
  ⟨umbralLinearMap_injective hp0 hp,
    fun q ↦ umbralLinearMap_surjective_of_le hp0 hp q.natDegree q le_rfl⟩

end UmbralLinearHelpers

section UmbralAlgebraAndLeibniz

variable {K : Type*} [Field K] [CharZero K]

/-- Rota's `K`-linear umbral transfer equivalence `K[X] ≃ₗ[K] K[X]` mapping `X^n ↦ p_n(X)` for
the basic polynomial sequence `{p_n}` of a delta operator `Q`. -/
def umbralEquiv {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q) :
    K[X] ≃ₗ[K] K[X] :=
  LinearEquiv.ofBijective (umbralLinearMap (basicPoly hh hQ))
    (umbralLinearMap_bijective (basicPoly_ne_zero hh hQ 0) (natDegree_basicPoly hh hQ))

theorem umbralEquiv_apply {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (f : K[X]) :
    umbralEquiv hh hQ f = f.sum fun k a ↦ a • basicPoly hh hQ k := by
  rfl

@[simp]
theorem umbralEquiv_X_pow {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (n : ℕ) :
    umbralEquiv hh hQ (X ^ n) = basicPoly hh hQ n :=
  umbralLinearMap_X_pow (basicPoly hh hQ) n

@[simp]
theorem umbralEquiv_symm_basicPoly {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (n : ℕ) :
    (umbralEquiv hh hQ).symm (basicPoly hh hQ n) = X ^ n := by
  rw [← umbralEquiv_X_pow hh hQ n, LinearEquiv.symm_apply_apply]

@[simp]
theorem umbralEquiv_one {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) : umbralEquiv hh hQ 1 = 1 := by
  have h1 : (1 : K[X]) = X ^ 0 := (pow_zero X).symm
  conv_lhs => rw [h1]
  rw [umbralEquiv_X_pow, basicPoly_zero]

@[simp]
theorem umbralEquiv_symm_one {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) : (umbralEquiv hh hQ).symm 1 = 1 := by
  conv_lhs => rw [← umbralEquiv_one hh hQ]
  rw [LinearEquiv.symm_apply_apply]

theorem umbralEquiv_X {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) : umbralEquiv hh hQ X = basicPoly hh hQ 1 := by
  simpa using umbralEquiv_X_pow hh hQ 1

/-- Umbral intertwining: `Q` acts via `umbralEquiv` as the ordinary polynomial derivative. -/
theorem umbralEquiv_derivative {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (f : K[X]) :
    Q (umbralEquiv hh hQ f) = umbralEquiv hh hQ (Polynomial.derivative f) := by
  have hf : f = ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • X ^ k := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow f
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul]
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  simp only [map_sum, map_smul, umbralEquiv_X_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [apply_basicPoly hh hQ k]
  cases k with
  | zero => simp
  | succ m =>
    have hder : Polynomial.derivative ((X : K[X]) ^ (m + 1)) = ((m + 1 : ℕ) : K) • X ^ m := by
      simp [Polynomial.smul_eq_C_mul]
    rw [Nat.add_sub_cancel, hder, map_smul, umbralEquiv_X_pow]

theorem umbralEquiv_symm_apply_eq_derivative {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (f : K[X]) :
    (umbralEquiv hh hQ).symm (Q f) = Polynomial.derivative ((umbralEquiv hh hQ).symm f) := by
  apply (umbralEquiv hh hQ).injective
  rw [LinearEquiv.apply_symm_apply, ← umbralEquiv_derivative hh hQ, LinearEquiv.apply_symm_apply]

/-- Rota's nonlocal `*`-product `f *_Q g` on `K[X]` transported from polynomial multiplication
along `umbralEquiv hh hQ`. -/
def rotaMul {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q)
    (f g : K[X]) : K[X] :=
  umbralEquiv hh hQ ((umbralEquiv hh hQ).symm f * (umbralEquiv hh hQ).symm g)

theorem rotaMul_def {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q)
    (f g : K[X]) :
    rotaMul hh hQ f g =
      umbralEquiv hh hQ ((umbralEquiv hh hQ).symm f * (umbralEquiv hh hQ).symm g) := by
  rfl

theorem umbralEquiv_mul {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (p q : K[X]) :
    umbralEquiv hh hQ (p * q) =
      rotaMul hh hQ (umbralEquiv hh hQ p) (umbralEquiv hh hQ q) := by
  simp [rotaMul_def]

theorem rotaMul_comm {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (f g : K[X]) :
    rotaMul hh hQ f g = rotaMul hh hQ g f := by
  simp [rotaMul_def, mul_comm]

theorem rotaMul_assoc {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (f₁ f₂ f₃ : K[X]) :
    rotaMul hh hQ (rotaMul hh hQ f₁ f₂) f₃ = rotaMul hh hQ f₁ (rotaMul hh hQ f₂ f₃) := by
  simp [rotaMul_def, mul_assoc]

@[simp]
theorem one_rotaMul {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (f : K[X]) :
    rotaMul hh hQ 1 f = f := by
  simp [rotaMul_def]

@[simp]
theorem rotaMul_one {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (f : K[X]) :
    rotaMul hh hQ f 1 = f := by
  simp [rotaMul_def]

@[simp]
theorem zero_rotaMul {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (f : K[X]) :
    rotaMul hh hQ 0 f = 0 := by
  simp [rotaMul_def]

@[simp]
theorem rotaMul_zero {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (f : K[X]) :
    rotaMul hh hQ f 0 = 0 := by
  simp [rotaMul_def]

theorem rotaMul_add {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (f g₁ g₂ : K[X]) :
    rotaMul hh hQ f (g₁ + g₂) = rotaMul hh hQ f g₁ + rotaMul hh hQ f g₂ := by
  simp [rotaMul_def, map_add, mul_add]

theorem add_rotaMul {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (f₁ f₂ g : K[X]) :
    rotaMul hh hQ (f₁ + f₂) g = rotaMul hh hQ f₁ g + rotaMul hh hQ f₂ g := by
  simp [rotaMul_def, map_add, add_mul]

theorem smul_rotaMul {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (c : K) (f g : K[X]) :
    rotaMul hh hQ (c • f) g = c • rotaMul hh hQ f g := by
  simp [rotaMul_def, map_smul]

theorem rotaMul_smul {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (c : K) (f g : K[X]) :
    rotaMul hh hQ f (c • g) = c • rotaMul hh hQ f g := by
  simp [rotaMul_def, map_smul]

/-- Basic polynomial multiplication law in Rota's algebra: `p_m *_Q p_n = p_{m+n}`. -/
@[simp]
theorem basicPoly_rotaMul {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (m n : ℕ) :
    rotaMul hh hQ (basicPoly hh hQ m) (basicPoly hh hQ n) = basicPoly hh hQ (m + n) := by
  rw [rotaMul_def, umbralEquiv_symm_basicPoly, umbralEquiv_symm_basicPoly, ← pow_add,
    umbralEquiv_X_pow]

/-- **Leibniz rule in Rota's umbral algebra**: `Q (f *_Q g) = (Q f) *_Q g + f *_Q (Q g)`. -/
theorem apply_rotaMul_leibniz {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (f g : K[X]) :
    Q (rotaMul hh hQ f g) = rotaMul hh hQ (Q f) g + rotaMul hh hQ f (Q g) := by
  rw [rotaMul_def, umbralEquiv_derivative, Polynomial.derivative_mul, map_add,
    umbralEquiv_mul, umbralEquiv_mul, ← umbralEquiv_derivative, ← umbralEquiv_derivative,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Truncated umbral map sending a formal power series `f : PowerSeries K` to the finite umbral
sum `∑ k < n, coeff k f • p_k(X)`. -/
def truncUmbral {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]} (hQ : IsDeltaOperator h Q)
    (n : ℕ) : PowerSeries K →ₗ[K] K[X] :=
  (umbralEquiv hh hQ).toLinearMap ∘ₗ PowerSeries.trunc n

theorem truncUmbral_def {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (n : ℕ) :
    truncUmbral hh hQ n = (umbralEquiv hh hQ).toLinearMap ∘ₗ PowerSeries.trunc n := by
  rfl

theorem truncUmbral_apply {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (n : ℕ) (f : PowerSeries K) :
    truncUmbral hh hQ n f = ∑ k ∈ Finset.range n, PowerSeries.coeff k f • basicPoly hh hQ k := by
  rw [truncUmbral_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PowerSeries.trunc_apply,
    Nat.Ico_zero_eq_range, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [umbralEquiv_apply, Polynomial.sum_monomial_index (PowerSeries.coeff k f)
    (fun m a ↦ a • basicPoly hh hQ m) (zero_smul K (basicPoly hh hQ k))]

/-- Umbral truncation intertwines formal power series differentiation with `Q`. -/
theorem truncUmbral_derivative {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) (n : ℕ) (f : PowerSeries K) :
    Q (truncUmbral hh hQ (n + 1) f) = truncUmbral hh hQ n (PowerSeries.derivative f) := by
  simp only [truncUmbral_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    umbralEquiv_derivative, PowerSeries.trunc_derivative]

/-- On polynomial embeddings into `PowerSeries K`, sufficiently high umbral truncation recovers
`rotaMul`. -/
theorem truncUmbral_mul_of_natDegree_add_lt {h : K} (hh : h ≠ 0) {Q : Module.End K K[X]}
    (hQ : IsDeltaOperator h Q) {p q : K[X]} {n : ℕ} (hn : p.natDegree + q.natDegree < n) :
    truncUmbral hh hQ n ((p : PowerSeries K) * (q : PowerSeries K)) =
      rotaMul hh hQ (umbralEquiv hh hQ p) (umbralEquiv hh hQ q) := by
  rw [truncUmbral_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← Polynomial.coe_mul,
    PowerSeries.trunc_coe_eq_self ((Polynomial.natDegree_mul_le).trans_lt hn),
    umbralEquiv_mul]

end UmbralAlgebraAndLeibniz

section Witnesses

/-- Rational witness: for `fwdDiffOp (1 : ℚ)`, `basicPoly` at degree `2` equals `X * (X - 1)`. -/
theorem basicPoly_fwdDiffOp_two_rat :
    basicPoly (K := ℚ) (h := 1) one_ne_zero (isDeltaOperator_fwdDiffOp one_ne_zero) 2 =
      X * (X - 1) := by
  rw [basicPoly_fwdDiffOp, fallingStepPoly_def, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  simp

/-- Rational witness: for `bwdDiffOp (1 : ℚ)`, `basicPoly` at degree `2` equals `X * (X + 1)`. -/
theorem basicPoly_bwdDiffOp_two_rat :
    basicPoly (K := ℚ) (h := 1) one_ne_zero (isDeltaOperator_bwdDiffOp one_ne_zero) 2 =
      X * (X + 1) := by
  rw [basicPoly_bwdDiffOp, risingStepPoly_def, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  simp

/-- Non-triviality witness: in the Rota algebra of `fwdDiffOp (1 : ℚ)`, `X *_Δ X = X * (X - 1)`. -/
theorem rotaMul_fwdDiffOp_witness_rat :
    rotaMul (K := ℚ) (h := 1) one_ne_zero (isDeltaOperator_fwdDiffOp one_ne_zero) X X =
      X * (X - 1) := by
  have h1 :
      basicPoly (K := ℚ) (h := 1) one_ne_zero (isDeltaOperator_fwdDiffOp one_ne_zero) 1 = X := by
    rw [basicPoly_fwdDiffOp, fallingStepPoly_one]
  conv_lhs => rw [← h1]
  rw [basicPoly_rotaMul]
  simpa only [one_add_one_eq_two] using basicPoly_fwdDiffOp_two_rat

/-- Sharpness witness: `fwdDiffOp (1 : ℚ)` violates the Leibniz rule for ordinary pointwise
polynomial multiplication on `X * X`, whereas `apply_rotaMul_leibniz` restores it for `rotaMul`. -/
theorem fwdDiffOp_pointwise_leibniz_fails_rat :
    fwdDiffOp (1 : ℚ) (X * X) ≠
      fwdDiffOp (1 : ℚ) X * X + X * fwdDiffOp (1 : ℚ) X := by
  have hcalc : fwdDiffOp (1 : ℚ) (X * X) = 2 • X + 1 := by
    rw [fwdDiffOp_apply, shiftOp_apply]
    simp only [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_1, inv_one, one_smul]
    ring
  have hx : fwdDiffOp (1 : ℚ) X = 1 := by
    rw [fwdDiffOp_apply, shiftOp_X]
    simp
  rw [hcalc, hx, one_mul, mul_one]
  intro heq
  have h0 := congrArg (fun p : ℚ[X] ↦ p.eval 0) heq
  norm_num at h0

end Witnesses

end Polynomial.Rota

end
