module

public import PaperLib.Algebra.Polynomial.JoukowskyLift
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import PaperLib.NumberTheory.AlgebraicIntegers.PowerSum
public import PaperLib.NumberTheory.AlgebraicIntegers.SalemTrace

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shifted Joukowsky Correspondence for Salem Numbers

This module establishes the shifted Joukowsky lift (`Polynomial.shiftedReciprocalLift`) and trace
descent (`Polynomial.shiftedReciprocalTrace`) under `z = x + x⁻¹ + 2`, the trace shift formulas,
the forward characterization of minimal polynomials of Salem numbers (`Real.IsSalem`, building on
integer minimal polynomial reciprocity and evenness from `SalemTrace`), and the converse
automatic-irreducibility, Salem-property, uniqueness, and root-enclosure theorems.

## References

* Jean-Marc Sac-Épée, *Small degree Salem numbers with trace -3*, arXiv:2404.03288 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

section ShiftedJoukowsky

variable {R : Type*} [CommRing R]

/-- Shifted Joukowsky reciprocal lift sending `Q : R[X]` of degree at most `d` to
`reciprocalLift d (Q.comp (X + C 2))`, satisfying `P(x) = x ^ d * Q(x + x⁻¹ + 2)`. -/
@[expose] noncomputable def shiftedReciprocalLift (d : ℕ) (Q : R[X]) : R[X] :=
  reciprocalLift d (Q.comp (X + C 2))

/-- Functional definitional characterization of `Polynomial.shiftedReciprocalLift`. -/
theorem shiftedReciprocalLift_def (d : ℕ) :
    shiftedReciprocalLift (R := R) d = fun Q ↦ reciprocalLift d (Q.comp (X + C 2)) := rfl

/-- Evaluation formula for `Polynomial.shiftedReciprocalLift`. -/
@[simp] theorem shiftedReciprocalLift_apply (d : ℕ) (Q : R[X]) :
    shiftedReciprocalLift d Q = reciprocalLift d (Q.comp (X + C 2)) := rfl

/-- Shifted Joukowsky trace descent sending `P : R[X]` to `(reciprocalTrace d P).comp (X - C 2)`,
inverting `Polynomial.shiftedReciprocalLift` on even-degree self-reciprocal polynomials. -/
@[expose] noncomputable def shiftedReciprocalTrace (d : ℕ) (P : R[X]) : R[X] :=
  (reciprocalTrace d P).comp (X - C 2)

/-- Functional definitional characterization of `Polynomial.shiftedReciprocalTrace`. -/
theorem shiftedReciprocalTrace_def (d : ℕ) :
    shiftedReciprocalTrace (R := R) d = fun P ↦ (reciprocalTrace d P).comp (X - C 2) := rfl

/-- Evaluation formula for `Polynomial.shiftedReciprocalTrace`. -/
@[simp] theorem shiftedReciprocalTrace_apply (d : ℕ) (P : R[X]) :
    shiftedReciprocalTrace d P = (reciprocalTrace d P).comp (X - C 2) := rfl

private lemma map_divX {S : Type*} [CommRing S] (f : R →+* S) (P : R[X]) :
    P.divX.map f = (P.map f).divX := by ext k; simp [coeff_divX]

private lemma reciprocalTrace_map {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ) (P : R[X]) :
    (reciprocalTrace d P).map f = reciprocalTrace d (P.map f) := by
  induction d generalizing P with
  | zero => simp [reciprocalTrace_zero]
  | succ d ih =>
    rw [reciprocalTrace_succ, reciprocalTrace_succ, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, coeff_map, ih, map_divX,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]

/-- `Polynomial.shiftedReciprocalLift` commutes with coefficient maps along ring homomorphisms. -/
theorem shiftedReciprocalLift_map {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ) (Q : R[X]) :
    (shiftedReciprocalLift d Q).map f = shiftedReciprocalLift d (Q.map f) := by
  simp [reciprocalLift_map, Polynomial.map_comp, map_ofNat]

/-- `Polynomial.shiftedReciprocalTrace` commutes with coefficient maps along ring
homomorphisms. -/
theorem shiftedReciprocalTrace_map {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ) (P : R[X]) :
    (shiftedReciprocalTrace d P).map f = shiftedReciprocalTrace d (P.map f) := by
  simp [Polynomial.map_comp, reciprocalTrace_map, map_ofNat]

private lemma natDegree_X_add_C_pow_le (a : R) (n : ℕ) : ((X + C a : R[X]) ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans <|
    (Nat.mul_le_mul_left n
      ((natDegree_add_le X (C a)).trans (max_le natDegree_X_le (by simp)))).trans_eq (mul_one n)

private lemma coeff_self_X_add_C_pow (a : R) (n : ℕ) : ((X + C a : R[X]) ^ n).coeff n = 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · have hdeg : ((X + C a : R[X]) ^ n).natDegree = n := by
      rw [(monic_X_add_C a).natDegree_pow, natDegree_X_add_C, mul_one]
    nth_rw 2 [← hdeg]
    rw [coeff_natDegree, ((monic_X_add_C a).pow n).leadingCoeff]

private lemma coeff_sub_one_X_add_C_pow (a : R) :
    ∀ {n : ℕ}, 1 ≤ n → ((X + C a : R[X]) ^ n).coeff (n - 1) = (n : R) * a
  | 0, hn => (Nat.not_succ_le_zero 0 hn).elim
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := coeff_sub_one_X_add_C_pow a (Nat.succ_pos n)
    rw [Nat.succ_sub_one] at ih
    rw [show n + 2 - 1 = n + 1 from rfl, pow_succ', add_mul, coeff_add, coeff_X_mul, coeff_C_mul,
      ih, coeff_self_X_add_C_pow]
    push_cast; ring

private lemma natDegree_comp_X_add_C_le (Q : R[X]) (a : R) :
    (Q.comp (X + C a)).natDegree ≤ Q.natDegree :=
  natDegree_comp_le.trans <|
    (Nat.mul_le_mul_left _
      ((natDegree_add_le X (C a)).trans (max_le natDegree_X_le (by simp)))).trans_eq (mul_one _)

private lemma natDegree_comp_X_add_C (Q : R[X]) (a : R) :
    (Q.comp (X + C a)).natDegree = Q.natDegree := by
  rcases subsingleton_or_nontrivial R with h | h
  · simp [Subsingleton.eq_zero Q]
  · refine le_antisymm (natDegree_comp_X_add_C_le Q a) ?_
    have hq : (Q.comp (X + C a)).comp (X + C (-a)) = Q := by simp [comp_assoc]
    conv_lhs => rw [← hq]
    exact natDegree_comp_X_add_C_le _ _

private lemma monic_comp_X_add_C {Q : R[X]} (hmon : Q.Monic) (a : R) :
    (Q.comp (X + C a)).Monic := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · exact hmon.comp (monic_X_add_C a) (by rw [natDegree_X_add_C]; exact one_ne_zero)

private lemma coeff_sub_one_comp_X_add_C {Q : R[X]} {d : ℕ} (hd : 1 ≤ d) (hQ : Q.natDegree ≤ d)
    (a : R) :
    (Q.comp (X + C a)).coeff (d - 1) = Q.coeff (d - 1) + (d : R) * a * Q.coeff d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hcomp : Q.comp (X + C a) =
      ∑ i ∈ Finset.range (m + 2), C (Q.coeff i) * (X + C a) ^ i := by
    conv_lhs => rw [Q.as_sum_range' (m + 2) (by omega)]
    simp [sum_comp]
  rw [Nat.add_sub_cancel, hcomp, Finset.sum_range_succ, Finset.sum_range_succ, coeff_add,
    coeff_add, finsetSum_coeff]
  have hlt : ∑ i ∈ Finset.range m, (C (Q.coeff i) * (X + C a) ^ i).coeff m = 0 :=
    Finset.sum_eq_zero fun i hi ↦ coeff_eq_zero_of_natDegree_lt <|
      (natDegree_C_mul_le _ _).trans_lt <|
        (natDegree_X_add_C_pow_le a i).trans_lt (Finset.mem_range.mp hi)
  have hsub := coeff_sub_one_X_add_C_pow a (Nat.succ_pos m)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hsub
  rw [hlt, zero_add, coeff_C_mul, coeff_C_mul, coeff_self_X_add_C_pow, hsub]
  push_cast; ring

private lemma coeff_odd_X_sq_add_one_pow :
    ∀ (n : ℕ) {k : ℕ}, Odd k → ((X ^ 2 + 1 : R[X]) ^ n).coeff k = 0
  | 0, _, ⟨_, rfl⟩ => by simp [coeff_one]
  | n + 1, _, ⟨m, rfl⟩ => by
    rw [pow_succ, mul_add, mul_one, coeff_add, coeff_odd_X_sq_add_one_pow n ⟨m, rfl⟩, add_zero]
    rcases m with _ | m
    · simp [coeff_mul_X_pow']
    · rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, coeff_mul_X_pow]
      exact coeff_odd_X_sq_add_one_pow n ⟨m, rfl⟩

private lemma coeff_two_mul_sub_one_reciprocalLift {d : ℕ} (hd : 1 ≤ d) (G : R[X]) :
    (reciprocalLift d G).coeff (2 * d - 1) = G.coeff (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    reciprocalLift_succ, coeff_add, coeff_X_mul, coeff_two_mul_reciprocalLift, coeff_C_mul,
    coeff_odd_X_sq_add_one_pow (m + 1) ⟨m, rfl⟩, mul_zero, add_zero]

private lemma coeff_sub_one_reciprocalTrace {d : ℕ} (hd : 1 ≤ d) (P : R[X]) :
    (reciprocalTrace d P).coeff (d - 1) = P.coeff (2 * d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    reciprocalTrace_succ, coeff_add, coeff_reciprocalTrace_self, coeff_C_mul, coeff_X_pow,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero, add_zero, coeff_divX, coeff_sub,
    coeff_C_mul, coeff_odd_X_sq_add_one_pow (m + 1) ⟨m, rfl⟩, mul_zero, sub_zero]

/-- Degree upper bound `(shiftedReciprocalLift d Q).natDegree ≤ 2 * d`. -/
theorem natDegree_shiftedReciprocalLift_le (d : ℕ) (Q : R[X]) :
    (shiftedReciprocalLift d Q).natDegree ≤ 2 * d := natDegree_reciprocalLift_le d _

/-- When `Q.natDegree = d`, `shiftedReciprocalLift d Q` has natural degree `2 * d`. -/
theorem natDegree_shiftedReciprocalLift {d : ℕ} {Q : R[X]} (hQ : Q.natDegree = d) :
    (shiftedReciprocalLift d Q).natDegree = 2 * d :=
  natDegree_reciprocalLift ((natDegree_comp_X_add_C Q 2).trans hQ)

/-- When `Q` is monic of degree `d`, `shiftedReciprocalLift d Q` is monic. -/
theorem monic_shiftedReciprocalLift {d : ℕ} {Q : R[X]} (hmon : Q.Monic) (hQ : Q.natDegree = d) :
    (shiftedReciprocalLift d Q).Monic :=
  monic_reciprocalLift (monic_comp_X_add_C hmon 2) ((natDegree_comp_X_add_C Q 2).trans hQ)

/-- When `Q.natDegree = d`, `shiftedReciprocalLift d Q` is self-reciprocal. -/
theorem isSelfReciprocal_shiftedReciprocalLift {d : ℕ} {Q : R[X]} (hQ : Q.natDegree = d) :
    (shiftedReciprocalLift d Q).IsSelfReciprocal :=
  isSelfReciprocal_reciprocalLift ((natDegree_comp_X_add_C Q 2).trans hQ)

/-- Degree upper bound `(shiftedReciprocalTrace d P).natDegree ≤ d`. -/
theorem natDegree_shiftedReciprocalTrace_le (d : ℕ) (P : R[X]) :
    (shiftedReciprocalTrace d P).natDegree ≤ d := by
  rw [shiftedReciprocalTrace_apply, sub_eq_add_neg, ← C_neg]
  exact (natDegree_comp_X_add_C_le _ _).trans (natDegree_reciprocalTrace_le d P)

/-- When `P.natDegree = 2 * d`, `shiftedReciprocalTrace d P` has natural degree `d`. -/
theorem natDegree_shiftedReciprocalTrace {d : ℕ} {P : R[X]} (hdeg : P.natDegree = 2 * d) :
    (shiftedReciprocalTrace d P).natDegree = d := by
  rw [shiftedReciprocalTrace_apply, sub_eq_add_neg, ← C_neg, natDegree_comp_X_add_C]
  exact natDegree_reciprocalTrace hdeg

/-- When `P` is monic of even degree `2 * d`, `shiftedReciprocalTrace d P` is monic. -/
theorem monic_shiftedReciprocalTrace {d : ℕ} {P : R[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = 2 * d) : (shiftedReciprocalTrace d P).Monic := by
  rw [shiftedReciprocalTrace_apply, sub_eq_add_neg, ← C_neg]
  exact monic_comp_X_add_C (monic_reciprocalTrace hmon hdeg) (-2)

/-- Left inverse property: `shiftedReciprocalTrace d (shiftedReciprocalLift d Q) = Q` when
`Q.natDegree ≤ d`. -/
theorem shiftedReciprocalTrace_shiftedReciprocalLift {d : ℕ} {Q : R[X]} (hQ : Q.natDegree ≤ d) :
    shiftedReciprocalTrace d (shiftedReciprocalLift d Q) = Q := by
  rw [shiftedReciprocalTrace_apply, shiftedReciprocalLift_apply,
    reciprocalTrace_reciprocalLift ((natDegree_comp_X_add_C_le Q 2).trans hQ), comp_assoc]
  simp

/-- Right inverse property: `shiftedReciprocalLift d (shiftedReciprocalTrace d P) = P` for every
self-reciprocal polynomial `P` of even degree `2 * d`. -/
theorem shiftedReciprocalLift_shiftedReciprocalTrace {d : ℕ} {P : R[X]}
    (hP : P.IsSelfReciprocal) (hdeg : P.natDegree = 2 * d) :
    shiftedReciprocalLift d (shiftedReciprocalTrace d P) = P := by
  rw [shiftedReciprocalLift_apply, shiftedReciprocalTrace_apply, comp_assoc]
  simp only [sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
  exact reciprocalLift_reciprocalTrace hP hdeg

/-- Multiplicativity of `Polynomial.shiftedReciprocalLift` on bounded-degree products. -/
theorem shiftedReciprocalLift_mul {m₁ m₂ : ℕ} {Q₁ Q₂ : R[X]} (h₁ : Q₁.natDegree ≤ m₁)
    (h₂ : Q₂.natDegree ≤ m₂) :
    shiftedReciprocalLift (m₁ + m₂) (Q₁ * Q₂) =
      shiftedReciprocalLift m₁ Q₁ * shiftedReciprocalLift m₂ Q₂ := by
  simp only [shiftedReciprocalLift_apply, mul_comp]
  exact reciprocalLift_mul ((natDegree_comp_X_add_C_le Q₁ 2).trans h₁)
    ((natDegree_comp_X_add_C_le Q₂ 2).trans h₂)

/-- Evaluation identity for `Polynomial.shiftedReciprocalLift` when `x * y = 1`. -/
theorem eval_shiftedReciprocalLift_of_mul_eq_one {d : ℕ} {Q : R[X]} (hQ : Q.natDegree ≤ d)
    {x y : R} (hxy : x * y = 1) :
    (shiftedReciprocalLift d Q).eval x = x ^ d * Q.eval (x + y + 2) := by
  rw [shiftedReciprocalLift_apply,
    eval_reciprocalLift_of_mul_eq_one ((natDegree_comp_X_add_C_le Q 2).trans hQ) hxy,
    eval_comp, eval_add, eval_X, eval_C, add_assoc]

/-- Evaluation identity over a field `K`: for `x ≠ 0` and `Q.natDegree ≤ d`,
`(shiftedReciprocalLift d Q).eval x = x ^ d * Q.eval (x + x⁻¹ + 2)`. -/
theorem eval_shiftedReciprocalLift {K : Type*} [Field K] {d : ℕ} {Q : K[X]} (hQ : Q.natDegree ≤ d)
    {x : K} (hx : x ≠ 0) :
    (shiftedReciprocalLift d Q).eval x = x ^ d * Q.eval (x + x⁻¹ + 2) :=
  eval_shiftedReciprocalLift_of_mul_eq_one hQ (mul_inv_cancel₀ hx)

/-- Root correspondence over a field `K`: for `x ≠ 0` and `Q.natDegree ≤ d`, `x` is a root of
`shiftedReciprocalLift d Q` if and only if `x + x⁻¹ + 2` is a root of `Q`. -/
theorem isRoot_shiftedReciprocalLift_iff {K : Type*} [Field K] {d : ℕ} {Q : K[X]}
    (hQ : Q.natDegree ≤ d) {x : K} (hx : x ≠ 0) :
    (shiftedReciprocalLift d Q).IsRoot x ↔ Q.IsRoot (x + x⁻¹ + 2) := by
  rw [IsRoot.def, IsRoot.def, eval_shiftedReciprocalLift hQ hx, mul_eq_zero,
    or_iff_right (pow_ne_zero d hx)]

/-- Over an algebraically closed field `K`, `u : K` is a root of `Q` (`Q.natDegree ≤ d`) if and
only if there exists `x ≠ 0` with `x ^ 2 - (u - 2) * x + 1 = 0` and
`(shiftedReciprocalLift d Q).IsRoot x`. -/
theorem isRoot_iff_exists_isRoot_shiftedReciprocalLift {K : Type*} [Field K] [IsAlgClosed K]
    {d : ℕ} {Q : K[X]} (hQ : Q.natDegree ≤ d) (u : K) :
    Q.IsRoot u ↔
      ∃ x : K, x ≠ 0 ∧ x ^ 2 - (u - 2) * x + 1 = 0 ∧ (shiftedReciprocalLift d Q).IsRoot x := by
  have hcomp : Q.IsRoot u ↔ (Q.comp (X + C 2)).IsRoot (u - 2) := by simp [IsRoot.def, eval_comp]
  rw [hcomp, isRoot_iff_exists_isRoot_reciprocalLift ((natDegree_comp_X_add_C_le Q 2).trans hQ)]
  simp only [shiftedReciprocalLift_apply]

/-- **Trace shift formula (lift)**: for `1 ≤ d` and `Q.natDegree = d`,
`(shiftedReciprocalLift d Q).coeff (2 * d - 1) = Q.coeff (d - 1) + 2 * (d : R) * Q.coeff d`. -/
theorem coeff_two_mul_sub_one_shiftedReciprocalLift {d : ℕ} (hd : 1 ≤ d) {Q : R[X]}
    (hQ : Q.natDegree = d) :
    (shiftedReciprocalLift d Q).coeff (2 * d - 1) =
      Q.coeff (d - 1) + 2 * (d : R) * Q.coeff d := by
  rw [shiftedReciprocalLift_apply, coeff_two_mul_sub_one_reciprocalLift hd,
    coeff_sub_one_comp_X_add_C hd hQ.le 2]
  ring

/-- **Trace shift formula (descent)**: for `1 ≤ d` and monic `P : R[X]` of degree `2 * d`,
`(shiftedReciprocalTrace d P).coeff (d - 1) = P.coeff (2 * d - 1) - 2 * (d : R)`. -/
theorem coeff_sub_one_shiftedReciprocalTrace {d : ℕ} (hd : 1 ≤ d) {P : R[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = 2 * d) :
    (shiftedReciprocalTrace d P).coeff (d - 1) = P.coeff (2 * d - 1) - 2 * (d : R) := by
  rw [shiftedReciprocalTrace_apply, sub_eq_add_neg, ← C_neg,
    coeff_sub_one_comp_X_add_C hd (natDegree_reciprocalTrace_le d P) (-2),
    coeff_sub_one_reciprocalTrace hd, coeff_reciprocalTrace_self, ← hdeg, coeff_natDegree,
    hmon.leadingCoeff]
  ring

/-- **Newton trace shift formula (lift)**: for `1 ≤ d` and monic `Q : R[X]` of degree `d`,
`(shiftedReciprocalLift d Q).newtonPowerSum (2 * d) 1 = Q.newtonPowerSum d 1 - 2 * (d : R)`. -/
theorem newtonPowerSum_one_shiftedReciprocalLift {d : ℕ} (hd : 1 ≤ d) {Q : R[X]}
    (hmon : Q.Monic) (hQ : Q.natDegree = d) :
    (shiftedReciprocalLift d Q).newtonPowerSum (2 * d) 1 =
      Q.newtonPowerSum d 1 - 2 * (d : R) := by
  rw [newtonPowerSum_one _ (by omega : 1 ≤ 2 * d), newtonPowerSum_one _ hd,
    coeff_two_mul_sub_one_shiftedReciprocalLift hd hQ, ← hQ, coeff_natDegree, hmon.leadingCoeff]
  ring

/-- **Newton trace shift formula (descent)**: for `1 ≤ d` and monic `P : R[X]` of degree `2 * d`,
`(shiftedReciprocalTrace d P).newtonPowerSum d 1 = P.newtonPowerSum (2 * d) 1 + 2 * (d : R)`. -/
theorem newtonPowerSum_one_shiftedReciprocalTrace {d : ℕ} (hd : 1 ≤ d) {P : R[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = 2 * d) :
    (shiftedReciprocalTrace d P).newtonPowerSum d 1 =
      P.newtonPowerSum (2 * d) 1 + 2 * (d : R) := by
  rw [newtonPowerSum_one _ hd, newtonPowerSum_one _ (by omega : 1 ≤ 2 * d),
    coeff_sub_one_shiftedReciprocalTrace hd hmon hdeg]
  ring

end ShiftedJoukowsky

private lemma one_le_natDegree_of_not_isUnit_rat {A : ℚ[X]} (hA0 : A ≠ 0) (hAnu : ¬ IsUnit A) :
    1 ≤ A.natDegree := by
  by_contra h0
  rw [eq_C_of_natDegree_eq_zero (p := A) (by omega)] at hAnu hA0
  exact hAnu (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hA0)))

end Polynomial

section ForwardCorrespondence

open Polynomial

namespace Real

/-- The rational minimal polynomial `minpoly ℚ β` of a Salem number `β` is self-reciprocal. -/
theorem IsSalem.isSelfReciprocal_minpoly {β : ℝ} (hβ : β.IsSalem) :
    (minpoly ℚ β).IsSelfReciprocal := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral,
    isSelfReciprocal_iff_coeff]
  have hsr := hβ.isSelfReciprocal_minpoly_int
  have hinj := RingHom.injective_int (algebraMap ℤ ℚ)
  intro k hk
  rw [natDegree_map_eq_of_injective hinj] at hk ⊢
  rw [coeff_map, coeff_map, hsr.coeff_natDegree_sub hk]

/-- Every Salem number `β` has even algebraic degree `Even (minpoly ℚ β).natDegree`. -/
theorem IsSalem.even_natDegree_minpoly {β : ℝ} (hβ : β.IsSalem) :
    Even (minpoly ℚ β).natDegree :=
  hβ.even_natDegree_minpoly_rat

private lemma four_lt_add_inv_add_two {β : ℝ} (hβ : 1 < β) : 4 < β + β⁻¹ + 2 := by
  have hpos : 0 < β := zero_lt_one.trans hβ
  have hmul : 2 * β < (β + β⁻¹) * β := by
    rw [add_mul, inv_mul_cancel₀ hpos.ne']
    nlinarith [sq_pos_of_pos (sub_pos.mpr hβ)]
  linarith [lt_of_mul_lt_mul_right hmul hpos.le]

/-- **Forward Salem correspondence**: if `β` is a Salem number with
`(minpoly ℤ β).natDegree = 2 * d`, then `2 ≤ d` and `Q = shiftedReciprocalTrace d (minpoly ℤ β)`
is monic of degree `d`, irreducible over `ℤ` and `ℚ`, splits completely over `ℝ` with `d - 1`
simple roots in `(0, 4)` and one simple root `β + β⁻¹ + 2 > 4`, and satisfies
`-(Q.coeff (d - 1)) = -(minpoly ℤ β).coeff (2 * d - 1) + 2 * d`. -/
theorem IsSalem.shiftedReciprocalTrace_props {β : ℝ} (hβ : β.IsSalem) {d : ℕ}
    (hdeg : (minpoly ℤ β).natDegree = 2 * d) :
    let Q := shiftedReciprocalTrace d (minpoly ℤ β)
    2 ≤ d ∧ Q.Monic ∧ Q.natDegree = d ∧ Irreducible Q ∧
      Irreducible (Q.map (Int.castRingHom ℚ)) ∧ (Q.map (algebraMap ℤ ℝ)).Splits ∧
      4 < β + β⁻¹ + 2 ∧ (Q.map (algebraMap ℤ ℝ)).rootMultiplicity (β + β⁻¹ + 2) = 1 ∧
      (∀ r : ℝ, (Q.map (algebraMap ℤ ℝ)).IsRoot r →
        0 < r ∧ (r = β + β⁻¹ + 2 ∨ r ∈ Set.Ioo (0 : ℝ) 4)) ∧
      (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1 ∧
      (Q.map (algebraMap ℤ ℝ)).roots.countP (· < 4) = d - 1 ∧
      (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1 ∧
      -(Q.coeff (d - 1)) = -(minpoly ℤ β).coeff (2 * d - 1) + 2 * (d : ℤ) := by
  classical
  intro Q
  set P := minpoly ℤ β
  have hd2 : 2 ≤ d := by
    have h4 : 4 ≤ P.natDegree := hβ.four_le_natDegree_minpoly_int
    omega
  have hP_mon : P.Monic := minpoly.monic hβ.isIntegral
  have hQ_mon : Q.Monic := monic_shiftedReciprocalTrace hP_mon hdeg
  have hQ_deg : Q.natDegree = d := natDegree_shiftedReciprocalTrace hdeg
  have hP_eq : shiftedReciprocalLift d Q = P :=
    shiftedReciprocalLift_shiftedReciprocalTrace hβ.isSelfReciprocal_minpoly_int hdeg
  have hP_rat_irr : Irreducible (P.map (Int.castRingHom ℚ)) := by
    change Irreducible (P.map (algebraMap ℤ ℚ))
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral]
    exact minpoly.irreducible hβ.isIntegral.tower_top
  have hQ_rat_irr : Irreducible (Q.map (Int.castRingHom ℚ)) := by
    refine ⟨fun hu ↦ ?_, fun A B hAB ↦ ?_⟩
    · have h0 := natDegree_eq_zero_of_isUnit hu
      rw [hQ_mon.natDegree_map (Int.castRingHom ℚ), hQ_deg] at h0; omega
    by_contra hnot; obtain ⟨hAnu, hBnu⟩ := not_or.mp hnot
    have hA0 : A ≠ 0 := fun h0 ↦ (hQ_mon.map _).ne_zero (by rw [h0, zero_mul] at hAB; exact hAB)
    have hB0 : B ≠ 0 := fun h0 ↦ (hQ_mon.map _).ne_zero (by rw [h0, mul_zero] at hAB; exact hAB)
    have hAdeg := one_le_natDegree_of_not_isUnit_rat hA0 hAnu
    have hBdeg := one_le_natDegree_of_not_isUnit_rat hB0 hBnu
    have hsum : A.natDegree + B.natDegree = d := by
      rw [← natDegree_mul hA0 hB0, ← hAB, hQ_mon.natDegree_map (Int.castRingHom ℚ), hQ_deg]
    have hPq_fac : P.map (Int.castRingHom ℚ) =
        shiftedReciprocalLift A.natDegree A * shiftedReciprocalLift B.natDegree B := by
      rw [← shiftedReciprocalLift_mul le_rfl le_rfl, hsum, ← hAB, ← shiftedReciprocalLift_map,
        hP_eq]
    have hLA := natDegree_shiftedReciprocalLift (rfl : A.natDegree = A.natDegree)
    have hLB := natDegree_shiftedReciprocalLift (rfl : B.natDegree = B.natDegree)
    rcases hP_rat_irr.isUnit_or_isUnit hPq_fac with hu | hu <;>
      exact absurd (natDegree_eq_zero_of_isUnit hu) (by omega)
  have hQ_irr : Irreducible Q := hQ_mon.irreducible_int_iff_map_rat.mpr hQ_rat_irr
  set Qr : ℝ[X] := Q.map (algebraMap ℤ ℝ)
  have hQr_mon : Qr.Monic := hQ_mon.map _
  have hQr_deg : Qr.natDegree = d := by rw [hQ_mon.natDegree_map, hQ_deg]
  have hcomplex_classify : ∀ u : ℂ, (Q.map (algebraMap ℤ ℂ)).IsRoot u →
      u.im = 0 ∧ (u = ((β + β⁻¹ + 2 : ℝ) : ℂ) ∨ u.re ∈ Set.Ioo (0 : ℝ) 4) := fun u hu ↦ by
    obtain ⟨γ, hγ0, hquad, hγ_root⟩ := (isRoot_iff_exists_isRoot_shiftedReciprocalLift
      (by rw [hQ_mon.natDegree_map, hQ_deg]) u).mp hu
    have hγ_P : γ ∈ (minpoly ℚ β).rootSet ℂ := by
      have hmap : P.map (algebraMap ℤ ℂ) = (minpoly ℚ β).map (algebraMap ℚ ℂ) := by
        rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral, Polynomial.map_map]
        rfl
      rw [mem_rootSet_of_ne (minpoly.ne_zero hβ.isIntegral.tower_top), aeval_def, ← eval_map,
        ← hmap, ← hP_eq, shiftedReciprocalLift_map]
      exact hγ_root
    have hu_eq : u = γ + γ⁻¹ + 2 := mul_right_cancel₀ hγ0 <| by
      rw [add_mul, add_mul, inv_mul_cancel₀ hγ0]; linear_combination -hquad
    by_cases hγ_beta : γ = (β : ℂ) ∨ γ = (β : ℂ)⁻¹
    · rcases hγ_beta with rfl | rfl
      · exact ⟨by simp [hu_eq], Or.inl (by simp [hu_eq])⟩
      · exact ⟨by simp [hu_eq], Or.inl (by simp [hu_eq]; ring)⟩
    · have hnorm : ‖γ‖ = 1 := le_antisymm (hβ.norm_le_one hγ_P (fun h ↦ hγ_beta (Or.inl h)))
        (hβ.one_le_norm_of_mem_rootSet_minpoly_of_ne_inv hγ_P (fun h ↦ hγ_beta (Or.inr h)))
      have hns : Complex.normSq γ = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
      have hconj : γ⁻¹ = starRingEnd ℂ γ := mul_left_cancel₀ hγ0 <| by
        rw [mul_inv_cancel₀ hγ0, Complex.mul_conj, hns, Complex.ofReal_one]
      have hu_re : u = ((2 * γ.re + 2 : ℝ) : ℂ) := by
        rw [hu_eq, hconj]; apply Complex.ext <;> simp [two_mul]
      have hsq : γ.re ^ 2 + γ.im ^ 2 = 1 := by simpa [Complex.normSq_apply, sq] using hns
      have hre_lt : γ.re < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg γ.im]) fun h1 ↦
        hβ.ne_of_mem_rootSet_minpoly_of_le_one hγ_P (q := 1) (by norm_num)
          (Complex.ext (by simp [h1]) (by simp; nlinarith [sq_nonneg γ.im]))
      have hre_gt : -1 < γ.re := lt_of_le_of_ne (by nlinarith [sq_nonneg γ.im]) fun hm1 ↦
        hβ.ne_of_mem_rootSet_minpoly_of_le_one hγ_P (q := -1) (by norm_num)
          (Complex.ext (by simp [hm1]) (by simp; nlinarith [sq_nonneg γ.im]))
      rw [hu_re]; exact ⟨Complex.ofReal_im _, Or.inr ⟨by simp; linarith, by simp; linarith⟩⟩
  have hQr_c_map : Qr.map (algebraMap ℝ ℂ) = Q.map (algebraMap ℤ ℂ) := by
    rw [Polynomial.map_map]; rfl
  have hQr_split : Qr.Splits := by
    refine Splits.of_splits_algebraMap (IsAlgClosed.splits (Qr.map (algebraMap ℝ ℂ)))
      fun u hu ↦ ?_
    have hu_root : (Q.map (algebraMap ℤ ℂ)).IsRoot u := by
      rw [← hQr_c_map, IsRoot.def, eval_map_algebraMap]
      exact (mem_rootSet_of_ne hQr_mon.ne_zero).mp hu
    exact ⟨u.re, Complex.ext rfl (hcomplex_classify u hu_root).1.symm⟩
  have hgt4 : 4 < β + β⁻¹ + 2 := four_lt_add_inv_add_two hβ.one_lt
  have hroot_classify : ∀ r : ℝ, Qr.IsRoot r →
      0 < r ∧ (r = β + β⁻¹ + 2 ∨ r ∈ Set.Ioo (0 : ℝ) 4) := fun r hr ↦ by
    have hr_c : (Q.map (algebraMap ℤ ℂ)).IsRoot (r : ℂ) := by
      rw [← hQr_c_map]; exact hr.map (algebraMap ℝ ℂ)
    rcases (hcomplex_classify (r : ℂ) hr_c).2 with h1 | h2
    · exact ⟨by linarith [Complex.ofReal_injective h1], Or.inl (Complex.ofReal_injective h1)⟩
    · rw [Complex.ofReal_re] at h2; exact ⟨h2.1, Or.inr h2⟩
  have hbeta_root : Qr.IsRoot (β + β⁻¹ + 2) := by
    have hP_beta : (P.map (algebraMap ℤ ℝ)).IsRoot β := by
      rw [IsRoot.def, eval_map_algebraMap]; exact minpoly.aeval ℤ β
    rw [← hP_eq, shiftedReciprocalLift_map] at hP_beta
    exact (isRoot_shiftedReciprocalLift_iff hQr_deg.le hβ.pos.ne').mp hP_beta
  have hQr_sep : Qr.Separable := by
    have hmap : Qr = (Q.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) := by
      rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ))
        (algebraMap ℤ ℝ)]
    exact hmap ▸ hQ_rat_irr.separable.map
  have hmult_one : Qr.rootMultiplicity (β + β⁻¹ + 2) = 1 :=
    le_antisymm (Polynomial.rootMultiplicity_le_one_of_separable hQr_sep _)
      ((rootMultiplicity_pos hQr_mon.ne_zero).mpr hbeta_root)
  have hcard : Qr.roots.card = d := by rw [← hQr_split.natDegree_eq_card_roots, hQr_deg]
  have hcount_not_lt4 : Qr.roots.countP (fun r ↦ ¬ (r < 4)) = 1 := by
    calc Qr.roots.countP (fun r ↦ ¬ (r < 4))
        = Qr.roots.count (β + β⁻¹ + 2) :=
            Multiset.countP_congr rfl fun r hr ↦ propext <| by
              rcases (hroot_classify r ((mem_roots hQr_mon.ne_zero).mp hr)).2 with rfl | hIoo
              · exact ⟨fun _ ↦ rfl, fun _ ↦ not_lt.mpr hgt4.le⟩
              · exact ⟨fun h ↦ absurd hIoo.2 h, fun h ↦ by linarith [hIoo.2, hgt4]⟩
      _ = 1 := by rw [count_roots, hmult_one]
  have hcount_lt4 : Qr.roots.countP (· < 4) = d - 1 := by
    have := (Multiset.card_eq_countP_add_countP (· < 4) Qr.roots).symm; rw [hcard] at this; omega
  have hcount_Ioo : Qr.roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1 := by
    rw [← hcount_lt4]
    exact Multiset.countP_congr rfl fun r hr ↦ propext <| by
      simp [Set.mem_Ioo, (hroot_classify r ((mem_roots hQr_mon.ne_zero).mp hr)).1]
  have hcount_gt4 : Qr.roots.countP (4 < ·) = 1 := by
    rw [← hcount_not_lt4]
    exact Multiset.countP_congr rfl fun r hr ↦ propext <| by
      rcases (hroot_classify r ((mem_roots hQr_mon.ne_zero).mp hr)).2 with rfl | hIoo
      · exact ⟨fun _ ↦ not_lt.mpr hgt4.le, fun _ ↦ hgt4⟩
      · exact ⟨fun h ↦ absurd h hIoo.2.not_gt, fun h ↦ absurd hIoo.2 h⟩
  have htr : -(Q.coeff (d - 1)) = -(P.coeff (2 * d - 1)) + 2 * (d : ℤ) := by
    have h := coeff_sub_one_shiftedReciprocalTrace (by omega : 1 ≤ d) hP_mon hdeg
    change Q.coeff (d - 1) = P.coeff (2 * d - 1) - 2 * (d : ℤ) at h; linarith
  exact ⟨hd2, hQ_mon, hQ_deg, hQ_irr, hQ_rat_irr, hQr_split, hgt4, hmult_one,
    hroot_classify, hcount_Ioo, hcount_lt4, hcount_gt4, htr⟩

end Real

end ForwardCorrespondence

namespace Polynomial

section ConverseCorrespondence

private lemma isSelfReciprocal_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (hf : Function.Injective f) {P : R[X]} (hP : P.IsSelfReciprocal) :
    (P.map f).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff_coeff]
  intro k hk
  rw [natDegree_map_eq_of_injective hf] at hk ⊢
  rw [coeff_map, coeff_map, hP.coeff_natDegree_sub hk]

private lemma mem_rootSet_ne_zero_of_isSelfReciprocal {F E : Type*} [Field F] [Field E]
    [Algebra F E] {P : F[X]} (hP : P.IsSelfReciprocal) {r : E} (hr : r ∈ P.rootSet E) :
    r ≠ 0 := by
  rintro rfl
  have ha := aeval_eq_zero_of_mem_rootSet hr
  rw [aeval_def, eval₂_at_zero] at ha
  exact hP.coeff_zero_ne_zero (ne_zero_of_mem_rootSet hr)
    ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp ha)

private lemma splits_of_splits_shiftedReciprocalLift {K E : Type*} [Field K] [Field E]
    [Algebra K E] {d : ℕ} {Q : K[X]} (hQ0 : Q ≠ 0) (hQ : Q.natDegree ≤ d)
    (hsp : ((shiftedReciprocalLift d Q).map (algebraMap K E)).Splits) :
    (Q.map (algebraMap K E)).Splits := by
  let Ω := AlgebraicClosure E
  set Qe := Q.map (algebraMap K E)
  refine Splits.of_splits_algebraMap (IsAlgClosed.splits (Qe.map (algebraMap E Ω))) fun u hu ↦ ?_
  have hmap : Qe.map (algebraMap E Ω) = Q.map (algebraMap K Ω) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K E Ω]
  have hu_root : (Q.map (algebraMap K Ω)).IsRoot u := by
    rw [IsRoot.def, ← hmap, eval_map_algebraMap]; exact aeval_eq_zero_of_mem_rootSet hu
  obtain ⟨x, hx0, hquad, hx_root⟩ := (isRoot_iff_exists_isRoot_shiftedReciprocalLift (d := d)
    (natDegree_map_le.trans hQ) u).mp hu_root
  have hP0 : shiftedReciprocalLift d Q ≠ 0 := fun h0 ↦ hQ0 <| by
    rw [← shiftedReciprocalTrace_shiftedReciprocalLift hQ, h0, shiftedReciprocalTrace_apply,
      map_zero, zero_comp]
  have hx_mem : x ∈ (((shiftedReciprocalLift d Q).map (algebraMap K E)).map
      (algebraMap E Ω)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero (Polynomial.map_ne_zero hP0)), IsRoot.def,
      Polynomial.map_map, ← IsScalarTower.algebraMap_eq K E Ω, shiftedReciprocalLift_map]
    exact hx_root
  rw [hsp.roots_map (algebraMap E Ω), Multiset.mem_map] at hx_mem
  obtain ⟨y, _, hy⟩ := hx_mem
  have hu_x : u = x + x⁻¹ + 2 := mul_right_cancel₀ hx0 <| by
    rw [add_mul, add_mul, inv_mul_cancel₀ hx0]; linear_combination -hquad
  exact ⟨y + y⁻¹ + 2, by rw [map_add, map_add, map_inv₀, map_ofNat, hy, hu_x]⟩

private lemma exists_preimage_root_of_splits {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] (ι : E →ₐ[F] L) {p : F[X]} (hp0 : p ≠ 0)
    (hsp : (p.map (algebraMap F E)).Splits) {r : L} (hr : r ∈ p.rootSet L) :
    ∃ s ∈ p.rootSet E, ι s = r := by
  classical
  have hroots : (p.map (algebraMap F L)).roots = (p.map (algebraMap F E)).roots.map ι := by
    rw [← ι.comp_algebraMap, ← Polynomial.map_map, hsp.roots_map (ι : E →+* L)]; rfl
  have hr_mem : r ∈ (p.map (algebraMap F L)).roots :=
    (mem_roots (Polynomial.map_ne_zero hp0)).mpr <| by
      rw [IsRoot.def, eval_map_algebraMap]; exact aeval_eq_zero_of_mem_rootSet hr
  rw [hroots, Multiset.mem_map] at hr_mem
  obtain ⟨s, hs_mem, hs_eq⟩ := hr_mem
  refine ⟨s, ?_, hs_eq⟩
  rw [mem_rootSet_of_ne hp0, aeval_def, ← eval_map]
  exact (mem_roots (Polynomial.map_ne_zero hp0)).mp hs_mem

private lemma quad_eq_zero_of_add_inv_add_two {z u : ℂ} (hz : z ≠ 0) (h : z + z⁻¹ + 2 = u) :
    z ^ 2 - (u - 2) * z + 1 = 0 := by
  apply mul_left_cancel₀ (inv_ne_zero hz)
  have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  calc z⁻¹ * (z ^ 2 - (u - 2) * z + 1) = z⁻¹ * z * z - (u - 2) * (z⁻¹ * z) + z⁻¹ := by ring
    _ = (z + z⁻¹ + 2) - u := by rw [h1]; ring
    _ = 0 := sub_eq_zero.mpr h
    _ = z⁻¹ * 0 := (mul_zero z⁻¹).symm

private lemma conj_add_inv_add_two {z : ℂ} {u : ℝ} (h : z + z⁻¹ + 2 = (u : ℂ)) :
    starRingEnd ℂ z + (starRingEnd ℂ z)⁻¹ + 2 = (u : ℂ) := by
  calc starRingEnd ℂ z + (starRingEnd ℂ z)⁻¹ + 2 = starRingEnd ℂ (z + z⁻¹ + 2) := by
        simp [map_ofNat]
    _ = (u : ℂ) := by rw [h, Complex.conj_ofReal]

private lemma norm_eq_one_of_quad_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 4) {γ : ℂ}
    (hquad : γ ^ 2 - ((r : ℂ) - 2) * γ + 1 = 0) : γ.im ≠ 0 ∧ ‖γ‖ = 1 := by
  have hdisc : (r - 2) ^ 2 < 4 := by
    have : -2 < r - 2 ∧ r - 2 < 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩; nlinarith
  have him : γ.im ≠ 0 := fun him0 ↦ by
    have hre : γ.re ^ 2 - (r - 2) * γ.re + 1 = 0 := by
      have h := congr_arg Complex.re hquad; simp [sq, him0] at h; linarith
    nlinarith [sq_nonneg (γ.re - (r - 2) / 2)]
  have hdiff_ne : γ - starRingEnd ℂ γ ≠ 0 := fun h0 ↦ by
    have := congr_arg Complex.im (sub_eq_zero.mp h0); simp at this; exact him (by linarith)
  have hquad_conj : (starRingEnd ℂ γ) ^ 2 - ((r : ℂ) - 2) * (starRingEnd ℂ γ) + 1 = 0 := by
    simpa [Complex.conj_ofReal, map_ofNat] using congr_arg (starRingEnd ℂ) hquad
  have hsum : γ + starRingEnd ℂ γ = ((r : ℂ) - 2) := sub_eq_zero.mp <|
    (mul_eq_zero.mp (by linear_combination hquad - hquad_conj :
      (γ - starRingEnd ℂ γ) * (γ + starRingEnd ℂ γ - ((r : ℂ) - 2)) = 0)).resolve_left
      hdiff_ne
  have hmul : γ * starRingEnd ℂ γ = 1 := by
    rw [eq_sub_of_add_eq' hsum]; linear_combination -hquad
  have hns : Complex.normSq γ = 1 := by
    have hre := congr_arg Complex.re hmul
    rwa [Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at hre
  exact ⟨him, by nlinarith [norm_nonneg γ, Complex.normSq_eq_norm_sq γ ▸ hns]⟩

private lemma exists_root_over_root_of_dvd {d : ℕ} {Q : ℤ[X]} (hmon : Q.Monic)
    (hQ : Q.natDegree = d) (hirr : Irreducible (Q.map (Int.castRingHom ℚ)))
    {A : ℚ[X]} (hAdvd : A ∣ (shiftedReciprocalLift d Q).map (Int.castRingHom ℚ))
    (hAdeg : 1 ≤ A.natDegree) {u : ℂ} (hu : u ∈ (Q.map (Int.castRingHom ℚ)).rootSet ℂ) :
    ∃ r : ℂ, (A.map (algebraMap ℚ ℂ)).IsRoot r ∧ r ≠ 0 ∧ r + r⁻¹ + 2 = u := by
  classical
  set Qq := Q.map (Int.castRingHom ℚ)
  set Pq := (shiftedReciprocalLift d Q).map (Int.castRingHom ℚ)
  have hQq_mon : Qq.Monic := hmon.map _
  have hQq_deg : Qq.natDegree = d := by rw [hmon.natDegree_map, hQ]
  have hPq_eq : shiftedReciprocalLift d Qq = Pq := (shiftedReciprocalLift_map _ d Q).symm
  have hPq_mon : Pq.Monic := (monic_shiftedReciprocalLift hmon hQ).map _
  have hPq_sr : Pq.IsSelfReciprocal := isSelfReciprocal_map _
    (RingHom.injective_int (Int.castRingHom ℚ)) (isSelfReciprocal_shiftedReciprocalLift hQ)
  set E := Pq.SplittingField
  let ι : E →ₐ[ℚ] ℂ := SplittingField.lift Pq (IsAlgClosed.splits _)
  have hι_inj : Function.Injective ι := ι.toRingHom.injective
  have hQq_spE : (Qq.map (algebraMap ℚ E)).Splits := by
    refine splits_of_splits_shiftedReciprocalLift hQq_mon.ne_zero hQq_deg.le ?_
    rw [hPq_eq]; exact SplittingField.splits Pq
  have : Fact ((Qq.map (algebraMap ℚ E)).Splits) := ⟨hQq_spE⟩
  obtain ⟨r₀, hr₀_A⟩ := IsAlgClosed.exists_root (A.map (algebraMap ℚ ℂ)) fun h0 ↦ by
    have hpos : 0 < (A.map (algebraMap ℚ ℂ)).natDegree := by
      rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]; omega
    exact hpos.ne' (natDegree_eq_zero_iff_degree_le_zero.mpr h0.le)
  have hr₀_Pq : r₀ ∈ Pq.rootSet ℂ := by
    rw [mem_rootSet_of_ne hPq_mon.ne_zero, aeval_def, ← eval_map]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd (algebraMap ℚ ℂ) hAdvd) hr₀_A
  obtain ⟨s₀, hs₀_P, hs₀_eq⟩ := exists_preimage_root_of_splits ι hPq_mon.ne_zero
    (SplittingField.splits Pq) hr₀_Pq
  have hs₀_ne : s₀ ≠ 0 := mem_rootSet_ne_zero_of_isSelfReciprocal hPq_sr hs₀_P
  have hs₀_A : aeval s₀ A = 0 := hι_inj <| by
    rw [map_zero, ← aeval_algHom_apply ι s₀ A, hs₀_eq, aeval_def, ← eval_map]; exact hr₀_A
  set v₀ : E := s₀ + s₀⁻¹ + 2
  have hv₀_Q : v₀ ∈ Qq.rootSet E := by
    rw [mem_rootSet_of_ne hQq_mon.ne_zero, aeval_def, ← eval_map]
    have hs₀_Pq : (Pq.map (algebraMap ℚ E)).IsRoot s₀ := by
      rw [IsRoot.def, eval_map, ← aeval_def]; exact aeval_eq_zero_of_mem_rootSet hs₀_P
    have hs₀_lift : (shiftedReciprocalLift d (Qq.map (algebraMap ℚ E))).IsRoot s₀ := by
      rw [← shiftedReciprocalLift_map, hPq_eq]; exact hs₀_Pq
    exact (isRoot_shiftedReciprocalLift_iff
      (by rw [hQq_mon.natDegree_map]; exact hQq_deg.le) hs₀_ne).mp hs₀_lift
  obtain ⟨v, hv_Q, hv_eq⟩ := exists_preimage_root_of_splits ι hQq_mon.ne_zero hQq_spE hu
  have : MulAction.IsPretransitive Qq.Gal (Qq.rootSet E) :=
    Gal.galAction_isPretransitive Qq E hirr
  obtain ⟨τ, hτ⟩ := MulAction.exists_smul_eq (α := Qq.rootSet E) Qq.Gal ⟨v₀, hv₀_Q⟩ ⟨v, hv_Q⟩
  obtain ⟨σ, hσ⟩ := Gal.restrict_surjective Qq E τ
  have hσ_v₀ : σ v₀ = v := by
    have h1 := congr_arg Subtype.val hτ; rwa [← hσ, Gal.restrict_smul] at h1
  set s : E := σ s₀
  have hs_A : aeval s A = 0 := by
    dsimp [s]; rw [aeval_algEquiv, AlgHom.comp_apply, hs₀_A, map_zero]
  refine ⟨ι s, ?_, by simp [s, hs₀_ne], ?_⟩
  · rw [IsRoot.def, eval_map_algebraMap, aeval_algHom_apply, hs_A, map_zero]
  · calc ι s + (ι s)⁻¹ + 2 = ι (σ (s₀ + s₀⁻¹ + 2)) := by simp [s, map_ofNat]
      _ = ι v := by rw [← hσ_v₀]
      _ = u := hv_eq

private lemma natDegree_ge_two_mul_sub_one_of_dvd {d : ℕ} {Q : ℤ[X]} (hmon : Q.Monic)
    (hQ : Q.natDegree = d) (hirr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hsplit : (Q.map (algebraMap ℤ ℝ)).Splits)
    (hu₀ : ∃ u₀ : ℝ, 4 < u₀ ∧ (Q.map (algebraMap ℤ ℝ)).IsRoot u₀ ∧
      ∀ r : ℝ, (Q.map (algebraMap ℤ ℝ)).IsRoot r → r ≠ u₀ → r ∈ Set.Ioo (0 : ℝ) 4)
    {A : ℚ[X]} (hAdvd : A ∣ (shiftedReciprocalLift d Q).map (Int.castRingHom ℚ))
    (hAdeg : 1 ≤ A.natDegree) : 2 * d - 1 ≤ A.natDegree := by
  classical
  set Qq := Q.map (Int.castRingHom ℚ)
  set Qr := Q.map (algebraMap ℤ ℝ)
  have hA0 : A ≠ 0 := fun h0 ↦
    ((monic_shiftedReciprocalLift hmon hQ).map (Int.castRingHom ℚ)).ne_zero
      (by rw [h0, zero_dvd_iff] at hAdvd; exact hAdvd)
  have hQr_mon : Qr.Monic := hmon.map _
  have hQr_nodup : Qr.roots.Nodup := nodup_roots <| by
    have heq : Qr = Qq.map (algebraMap ℚ ℝ) := by rw [Polynomial.map_map]; rfl
    rw [heq]; exact hirr.separable.map
  have hQr_card : Qr.roots.card = d := by
    rw [← hsplit.natDegree_eq_card_roots, hmon.natDegree_map, hQ]
  obtain ⟨u₀, hu₀_gt, hu₀_root, hu₀_other⟩ := hu₀
  have hu₀_mem : u₀ ∈ Qr.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hQr_mon.ne_zero).mpr hu₀_root)
  have hd_pos : 1 ≤ d := by
    rw [← hQr_card]
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨u₀, Multiset.mem_toFinset.mp hu₀_mem⟩
  set U₀ : Finset ℝ := Qr.roots.toFinset.erase u₀
  have hU₀_card : U₀.card = d - 1 := by
    rw [Finset.card_erase_of_mem hu₀_mem, Multiset.toFinset_card_of_nodup hQr_nodup, hQr_card]
  have hroot_Q : ∀ u ∈ Qr.roots.toFinset, (u : ℂ) ∈ Qq.rootSet ℂ := fun u hu ↦ by
    have hu' := (mem_roots hQr_mon.ne_zero).mp (Multiset.mem_toFinset.mp hu)
    have hmap : Qq.map (algebraMap ℚ ℂ) = Qr.map (algebraMap ℝ ℂ) := by
      rw [Polynomial.map_map, Polynomial.map_map]; rfl
    have hu_c : (Qr.map (algebraMap ℝ ℂ)).IsRoot (u : ℂ) := hu'.map (algebraMap ℝ ℂ)
    rw [← hmap, IsRoot.def, eval_map] at hu_c
    rwa [mem_rootSet_of_ne (hmon.map (Int.castRingHom ℚ)).ne_zero, aeval_def]
  have hchoose : ∀ u ∈ Qr.roots.toFinset,
      ∃ r : ℂ, (A.map (algebraMap ℚ ℂ)).IsRoot r ∧ r ≠ 0 ∧ r + r⁻¹ + 2 = (u : ℂ) :=
    fun u hu ↦ exists_root_over_root_of_dvd hmon hQ hirr hAdvd hAdeg (hroot_Q u hu)
  let pick : ℝ → ℂ := fun u ↦ if h : u ∈ Qr.roots.toFinset then (hchoose u h).choose else 1
  have hpick : ∀ u (hu : u ∈ Qr.roots.toFinset),
      (A.map (algebraMap ℚ ℂ)).IsRoot (pick u) ∧ pick u ≠ 0 ∧ pick u + (pick u)⁻¹ + 2 = (u : ℂ) :=
    fun u hu ↦ by dsimp only [pick]; split_ifs; exact (hchoose u hu).choose_spec
  have hconj_root : ∀ z : ℂ, (A.map (algebraMap ℚ ℂ)).IsRoot z →
      (A.map (algebraMap ℚ ℂ)).IsRoot (starRingEnd ℂ z) := fun z hz ↦ by
    have hz_conj : starRingEnd ℂ z ∈ A.rootSet ℂ := rootSet_mapsTo
      (Complex.conjAe.restrictScalars ℚ).toAlgHom (by
        rw [mem_rootSet_of_ne hA0, aeval_def, ← eval_map]; exact hz)
    rwa [mem_rootSet_of_ne hA0, aeval_def, ← eval_map] at hz_conj
  have hnonreal : ∀ u ∈ U₀, (pick u).im ≠ 0 := fun u hu ↦ by
    have hu_mem := Finset.mem_of_mem_erase hu
    have hIoo := hu₀_other u ((mem_roots hQr_mon.ne_zero).mp (Multiset.mem_toFinset.mp hu_mem))
      (Finset.ne_of_mem_erase hu)
    obtain ⟨_, hr0, hsum⟩ := hpick u hu_mem
    exact (norm_eq_one_of_quad_Ioo hIoo (quad_eq_zero_of_add_inv_add_two hr0 hsum)).1
  have hproj : ∀ u (hu : u ∈ Qr.roots.toFinset),
      ∀ w ∈ ({pick u, starRingEnd ℂ (pick u)} : Finset ℂ),
        w + w⁻¹ + 2 = (u : ℂ) := fun u hu w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (hpick u hu).2.2
    · exact conj_add_inv_add_two (hpick u hu).2.2
  set S₀ : Finset ℂ := U₀.biUnion fun u ↦ {pick u, starRingEnd ℂ (pick u)}
  have hS₀_card : S₀.card = 2 * (d - 1) := by
    rw [Finset.card_biUnion]
    · calc ∑ u ∈ U₀, ({pick u, starRingEnd ℂ (pick u)} : Finset ℂ).card
          = ∑ _ ∈ U₀, 2 := Finset.sum_congr rfl fun u hu ↦ Finset.card_pair fun h ↦
              hnonreal u hu (by have := congr_arg Complex.im h.symm; simp at this; linarith)
        _ = 2 * (d - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hU₀_card]
    · intro u hu v hv huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro z hzu hzv
      exact huv (Complex.ofReal_injective
        ((hproj u (Finset.mem_of_mem_erase hu) z hzu).symm.trans
          (hproj v (Finset.mem_of_mem_erase hv) z hzv)))
  set r₁ : ℂ := pick u₀
  have hr₁_not_mem : r₁ ∉ S₀ := fun hmem ↦ by
    rw [Finset.mem_biUnion] at hmem; obtain ⟨u, hu, hzu⟩ := hmem
    exact (Finset.ne_of_mem_erase hu) (Complex.ofReal_injective <|
      (hproj u (Finset.mem_of_mem_erase hu) r₁ hzu).symm.trans (hpick u₀ hu₀_mem).2.2)
  set S : Finset ℂ := insert r₁ S₀
  have hS_sub : S ⊆ (A.map (algebraMap ℚ ℂ)).roots.toFinset := fun z hz ↦ by
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hA0)]
    simp only [S, Finset.mem_insert, S₀, Finset.mem_biUnion, Finset.mem_singleton] at hz
    rcases hz with rfl | ⟨u, hu, rfl | rfl⟩
    · exact (hpick u₀ hu₀_mem).1
    · exact (hpick u (Finset.mem_of_mem_erase hu)).1
    · exact hconj_root _ (hpick u (Finset.mem_of_mem_erase hu)).1
  calc 2 * d - 1 = S.card := by rw [Finset.card_insert_of_notMem hr₁_not_mem, hS₀_card]; omega
    _ ≤ (A.map (algebraMap ℚ ℂ)).roots.toFinset.card := Finset.card_le_card hS_sub
    _ ≤ (A.map (algebraMap ℚ ℂ)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (A.map (algebraMap ℚ ℂ)).natDegree := card_roots' _
    _ = A.natDegree := natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective A

/-- **Converse irreducibility for shifted Joukowsky lifts**: if `Q : ℤ[X]` is monic of degree
`d ≥ 2`, irreducible over `ℚ`, splits completely over `ℝ` with one root `u₀ > 4` and all other
roots in `(0, 4)`, then `shiftedReciprocalLift d Q` is automatically irreducible over `ℤ` and `ℚ`.
-/
theorem irreducible_shiftedReciprocalLift_of_one_root_gt_four {d : ℕ} (hd : 2 ≤ d) {Q : ℤ[X]}
    (hmon : Q.Monic) (hQ : Q.natDegree = d)
    (hirr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hsplit : (Q.map (algebraMap ℤ ℝ)).Splits)
    (hu₀ : ∃ u₀ : ℝ, 4 < u₀ ∧ (Q.map (algebraMap ℤ ℝ)).IsRoot u₀ ∧
      ∀ r : ℝ, (Q.map (algebraMap ℤ ℝ)).IsRoot r → r ≠ u₀ → r ∈ Set.Ioo (0 : ℝ) 4) :
    Irreducible (shiftedReciprocalLift d Q) ∧
      Irreducible ((shiftedReciprocalLift d Q).map (Int.castRingHom ℚ)) := by
  set P := shiftedReciprocalLift d Q
  set Pq := P.map (Int.castRingHom ℚ)
  have hP_mon : P.Monic := monic_shiftedReciprocalLift hmon hQ
  have hPq_mon : Pq.Monic := hP_mon.map _
  have hPq_deg : Pq.natDegree = 2 * d := by
    rw [hP_mon.natDegree_map, natDegree_shiftedReciprocalLift hQ]
  have hPq_irr : Irreducible Pq := by
    refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun A B hAB ↦ ?_⟩
    by_contra hnot; obtain ⟨hAnu, hBnu⟩ := not_or.mp hnot
    have hA0 : A ≠ 0 := fun h0 ↦ hPq_mon.ne_zero (by rw [h0, zero_mul] at hAB; exact hAB)
    have hB0 : B ≠ 0 := fun h0 ↦ hPq_mon.ne_zero (by rw [h0, mul_zero] at hAB; exact hAB)
    have hA_bound := natDegree_ge_two_mul_sub_one_of_dvd hmon hQ hirr hsplit hu₀ ⟨B, hAB⟩
      (one_le_natDegree_of_not_isUnit_rat hA0 hAnu)
    have hB_bound := natDegree_ge_two_mul_sub_one_of_dvd hmon hQ hirr hsplit hu₀
      ⟨A, mul_comm A B ▸ hAB⟩ (one_le_natDegree_of_not_isUnit_rat hB0 hBnu)
    have hsum : A.natDegree + B.natDegree = 2 * d := by
      rw [← natDegree_mul hA0 hB0, ← hAB, hPq_deg]
    omega
  exact ⟨hP_mon.irreducible_int_iff_map_rat.mpr hPq_irr, hPq_irr⟩

private lemma countP_or_eq_add_of_disjoint {α : Type*} (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x, p x → ¬ q x) (s : Multiset α) :
    s.countP (fun x ↦ p x ∨ q x) = s.countP p + s.countP q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases hp : p a <;> by_cases hq : q a
    · exact (hpq a hp hq).elim
    · simp [hp, hq, ih]; omega
    · simp [hp, hq, ih]; omega
    · simp [hp, hq, ih]

/-- If `Q : ℤ[X]` is monic of degree `d` splitting over `ℝ` with `d - 1` roots in `(0, 4)` and
`1` root in `(4, ∞)`, then there exists a unique real root `u₀ > 4` of `Q` and every other real
root lies in `(0, 4)`. -/
theorem existsUnique_root_gt_four_of_countP {d : ℕ} {Q : ℤ[X]} (hmon : Q.Monic)
    (hQ : Q.natDegree = d) (hsplit : (Q.map (algebraMap ℤ ℝ)).Splits)
    (hIoo : (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1)
    (hgt : (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1) :
    (∃! u₀ : ℝ, 4 < u₀ ∧ (Q.map (algebraMap ℤ ℝ)).IsRoot u₀) ∧
      ∃ u₀ : ℝ, 4 < u₀ ∧ (Q.map (algebraMap ℤ ℝ)).IsRoot u₀ ∧
        ∀ r : ℝ, (Q.map (algebraMap ℤ ℝ)).IsRoot r → r ≠ u₀ → r ∈ Set.Ioo (0 : ℝ) 4 := by
  classical
  set Qr := Q.map (algebraMap ℤ ℝ)
  have hQr_mon : Qr.Monic := hmon.map _
  have hcard : Qr.roots.card = d := by
    rw [← hsplit.natDegree_eq_card_roots, hmon.natDegree_map, hQ]
  have hpos_gt : 0 < Qr.roots.countP (4 < ·) := by rw [hgt]; exact zero_lt_one
  obtain ⟨u₀, hu₀_roots, hu₀_gt⟩ := Multiset.countP_pos.mp hpos_gt
  have hu₀_root : Qr.IsRoot u₀ := (mem_roots hQr_mon.ne_zero).mp hu₀_roots
  have hall_or : ∀ r ∈ Qr.roots, r ∈ Set.Ioo (0 : ℝ) 4 ∨ 4 < r := by
    have hd_pos : 1 ≤ d := ((by omega : 1 ≤ Qr.roots.countP (4 < ·)).trans
      (Multiset.countP_le_card (4 < ·) Qr.roots)).trans_eq hcard
    have hsum : Qr.roots.countP (fun r ↦ r ∈ Set.Ioo (0 : ℝ) 4 ∨ 4 < r) = Qr.roots.card := by
      rw [countP_or_eq_add_of_disjoint _ _ (fun r h1 h2 ↦ by linarith [h1.2]), hIoo, hgt,
        Nat.sub_add_cancel hd_pos, hcard]
    intro r hr; by_contra hnot
    have := Multiset.card_eq_countP_add_countP (fun r ↦ r ∈ Set.Ioo (0 : ℝ) 4 ∨ 4 < r) Qr.roots
    have hpos_not : 0 < Qr.roots.countP (fun r ↦ ¬ (r ∈ Set.Ioo (0 : ℝ) 4 ∨ 4 < r)) :=
      Multiset.countP_pos.mpr ⟨r, hr, hnot⟩
    omega
  have huniq : ∀ r : ℝ, Qr.IsRoot r → r ≠ u₀ → r ∈ Set.Ioo (0 : ℝ) 4 := fun r hr hne ↦ by
    have hr_roots := (mem_roots hQr_mon.ne_zero).mpr hr
    rcases hall_or r hr_roots with hIoo_r | hgt_r
    · exact hIoo_r
    · exfalso
      have hcard_ge : 2 ≤ (Qr.roots.filter (4 < ·)).card := by
        calc 2 = ({u₀, r} : Finset ℝ).card := (Finset.card_pair hne.symm).symm
          _ ≤ (Qr.roots.filter (4 < ·)).toFinset.card := Finset.card_le_card fun x hx ↦ by
              rw [Multiset.mem_toFinset, Multiset.mem_filter]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ⟨hu₀_roots, hu₀_gt⟩
              · exact ⟨hr_roots, hgt_r⟩
          _ ≤ (Qr.roots.filter (4 < ·)).card := Multiset.toFinset_card_le _
      rw [← Multiset.countP_eq_card_filter, hgt] at hcard_ge; omega
  refine ⟨⟨u₀, ⟨hu₀_gt, hu₀_root⟩, fun r ⟨hr_gt, hr_root⟩ ↦ ?_⟩, ⟨u₀, hu₀_gt, hu₀_root, huniq⟩⟩
  by_contra hne; exact absurd (huniq r hr_root hne).2 (by linarith)

/-- `Multiset.countP` variant of
`Polynomial.irreducible_shiftedReciprocalLift_of_one_root_gt_four`. -/
theorem irreducible_shiftedReciprocalLift_of_countP {d : ℕ} (hd : 2 ≤ d) {Q : ℤ[X]}
    (hmon : Q.Monic) (hQ : Q.natDegree = d)
    (hirr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hsplit : (Q.map (algebraMap ℤ ℝ)).Splits)
    (hIoo : (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1)
    (hgt : (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1) :
    Irreducible (shiftedReciprocalLift d Q) ∧
      Irreducible ((shiftedReciprocalLift d Q).map (Int.castRingHom ℚ)) :=
  irreducible_shiftedReciprocalLift_of_one_root_gt_four hd hmon hQ hirr hsplit
    (existsUnique_root_gt_four_of_countP hmon hQ hsplit hIoo hgt).2

end ConverseCorrespondence

end Polynomial

section EnclosureAndUniqueness

open Polynomial

namespace Real

/-- Every Salem number `β` is the unique real root strictly greater than `1` of its integer
minimal polynomial `minpoly ℤ β`. -/
theorem IsSalem.eq_of_one_lt_of_aeval_eq_zero {β x : ℝ} (hβ : β.IsSalem) (hx : 1 < x)
    (haeval : aeval x (minpoly ℤ β) = 0) : x = β := by
  have hx_rat : aeval x (minpoly ℚ β) = 0 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral, aeval_map_algebraMap]
    exact haeval
  have hx_set : (x : ℂ) ∈ (minpoly ℚ β).rootSet ℂ := by
    rw [mem_rootSet_of_ne (minpoly.ne_zero hβ.isIntegral.tower_top)]
    change aeval (algebraMap ℝ ℂ x) (minpoly ℚ β) = 0
    rw [aeval_algebraMap_apply, hx_rat, map_zero]
  by_contra hne
  have hle := hβ.norm_le_one hx_set (fun h ↦ hne (Complex.ofReal_injective h))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hx)] at hle; linarith

/-- Root-enclosure transfer for Salem numbers: if `1 ≤ r₁ < r₂` and `minpoly ℤ β` changes sign
from negative at `r₁` to positive at `r₂`, then `r₁ < β ∧ β < r₂`. -/
theorem IsSalem.mem_Ioo_of_eval_neg_pos {β r₁ r₂ : ℝ} (hβ : β.IsSalem) (hr₁ : 1 ≤ r₁)
    (hlt : r₁ < r₂) (heval₁ : ((minpoly ℤ β).map (algebraMap ℤ ℝ)).eval r₁ < 0)
    (heval₂ : 0 < ((minpoly ℤ β).map (algebraMap ℤ ℝ)).eval r₂) : r₁ < β ∧ β < r₂ := by
  set Pr := (minpoly ℤ β).map (algebraMap ℤ ℝ)
  obtain ⟨x, hx_Ioo, hx_eval⟩ := intermediate_value_Ioo hlt.le Pr.continuous.continuousOn
    (⟨heval₁, heval₂⟩ : (0 : ℝ) ∈ Set.Ioo (Pr.eval r₁) (Pr.eval r₂))
  have hx_aeval : aeval x (minpoly ℤ β) = 0 := by rwa [aeval_def, ← eval_map]
  rwa [← hβ.eq_of_one_lt_of_aeval_eq_zero (lt_of_le_of_lt hr₁ hx_Ioo.1) hx_aeval]

end Real

end EnclosureAndUniqueness

namespace Polynomial

section SalemConverse

/-- **Converse Salem correspondence**: suppose `Q : ℤ[X]` is monic of degree `d ≥ 2`, irreducible
over `ℚ`, splits completely over `ℝ`, and has one root `u₀ > 4` with all other roots in `(0, 4)`.
Setting `P = shiftedReciprocalLift d Q` and
`β = ((u₀ - 2) + Real.sqrt ((u₀ - 2) ^ 2 - 4)) / 2`, `β` is a Salem number with minimal
polynomial `P`, is the unique real root of `P` in `(1, ∞)`, and satisfies root enclosure under
sign-change brackets `1 < r₁ < r₂`. -/
theorem isSalem_of_irreducible_shiftedReciprocal {d : ℕ} (hd : 2 ≤ d) {Q : ℤ[X]}
    (hmon : Q.Monic) (hQ : Q.natDegree = d)
    (hirr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hsplit : (Q.map (algebraMap ℤ ℝ)).Splits) {u₀ : ℝ} (hu₀_gt : 4 < u₀)
    (hu₀_root : (Q.map (algebraMap ℤ ℝ)).IsRoot u₀)
    (hother : ∀ r : ℝ, (Q.map (algebraMap ℤ ℝ)).IsRoot r → r ≠ u₀ → r ∈ Set.Ioo (0 : ℝ) 4) :
    let P := shiftedReciprocalLift d Q
    let β := ((u₀ - 2) + Real.sqrt ((u₀ - 2) ^ 2 - 4)) / 2
    1 < β ∧ aeval β P = 0 ∧ minpoly ℤ β = P ∧ minpoly ℚ β = P.map (Int.castRingHom ℚ) ∧
      β.IsSalem ∧ (∀ x : ℝ, 1 < x → aeval x P = 0 → x = β) ∧
      (∀ r₁ r₂ : ℝ, 1 < r₁ → r₁ < r₂ →
        (P.map (algebraMap ℤ ℝ)).eval r₁ < 0 → 0 < (P.map (algebraMap ℤ ℝ)).eval r₂ →
        r₁ < β ∧ β < r₂) := by
  classical
  intro P β
  set Qr := Q.map (algebraMap ℤ ℝ)
  have hdisc_pos : 0 < (u₀ - 2) ^ 2 - 4 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt ((u₀ - 2) ^ 2 - 4) := Real.sqrt_pos.mpr hdisc_pos
  have hbeta_gt1 : 1 < β := by dsimp [β]; linarith
  have hbeta_pos : 0 < β := zero_lt_one.trans hbeta_gt1
  have hbeta_quad : β ^ 2 - (u₀ - 2) * β + 1 = 0 := by
    dsimp [β]; linear_combination (Real.sq_sqrt hdisc_pos.le) / 4
  have hbeta_sum : β + β⁻¹ + 2 = u₀ := mul_right_cancel₀ hbeta_pos.ne' <| by
    rw [add_mul, add_mul, inv_mul_cancel₀ hbeta_pos.ne']; linear_combination hbeta_quad
  have hQr_deg : Qr.natDegree = d := by rw [hmon.natDegree_map, hQ]
  have hbeta_aeval : aeval β P = 0 := by
    rw [aeval_def, ← eval_map]
    change (P.map (algebraMap ℤ ℝ)).eval β = 0
    rw [shiftedReciprocalLift_map, eval_shiftedReciprocalLift hQr_deg.le hbeta_pos.ne', hbeta_sum,
      hu₀_root, mul_zero]
  have hP_mon : P.Monic := monic_shiftedReciprocalLift hmon hQ
  have hP_irr := irreducible_shiftedReciprocalLift_of_one_root_gt_four hd hmon hQ hirr hsplit
    ⟨u₀, hu₀_gt, hu₀_root, hother⟩
  have hPq_irr : Irreducible (P.map (algebraMap ℤ ℚ)) := hP_irr.2
  have hmin_int : minpoly ℤ β = P := minpoly_int_eq_of_irreducible_rat hP_mon hPq_irr hbeta_aeval
  have hint : IsIntegral ℤ β := ⟨P, hP_mon, hbeta_aeval⟩
  have hmin_rat : minpoly ℚ β = P.map (Int.castRingHom ℚ) := by
    have h := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint; rwa [hmin_int] at h
  have hQr_mon : Qr.Monic := hmon.map _
  have hQr_card : Qr.roots.card = d := by rw [← hsplit.natDegree_eq_card_roots, hQr_deg]
  have hQr_nodup : Qr.roots.Nodup := nodup_roots <| by
    have heq : Qr = (Q.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) := by
      rw [Polynomial.map_map]; rfl
    rw [heq]; exact hirr.separable.map
  have hle_one : ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ ≤ 1 := fun γ hγ hne ↦ by
    have hγ_P : (P.map (algebraMap ℤ ℂ)).IsRoot γ := by
      rw [hmin_rat, mem_rootSet_of_ne (hP_mon.map (Int.castRingHom ℚ)).ne_zero, aeval_def,
        ← eval_map, Polynomial.map_map] at hγ
      exact hγ
    have hγ0 : γ ≠ 0 := fun h0 ↦ mem_rootSet_ne_zero_of_isSelfReciprocal
      (isSelfReciprocal_map _ (RingHom.injective_int _)
        (isSelfReciprocal_shiftedReciprocalLift hQ))
      (by rwa [← hmin_rat, ← h0] : (0 : ℂ) ∈ (P.map (Int.castRingHom ℚ)).rootSet ℂ) rfl
    rw [shiftedReciprocalLift_map, isRoot_shiftedReciprocalLift_iff
      (by rw [hmon.natDegree_map, hQ]) hγ0] at hγ_P
    have hQc_eq : Q.map (algebraMap ℤ ℂ) = Qr.map (algebraMap ℝ ℂ) := by
      rw [Polynomial.map_map]; rfl
    have hu_mem : γ + γ⁻¹ + 2 ∈ (Qr.map (algebraMap ℝ ℂ)).roots :=
      (mem_roots (Polynomial.map_ne_zero hQr_mon.ne_zero)).mpr (by rwa [← hQc_eq])
    rw [hsplit.roots_map (algebraMap ℝ ℂ), Multiset.mem_map] at hu_mem
    obtain ⟨r, hr_roots, hr_eq⟩ := hu_mem
    have hquad := quad_eq_zero_of_add_inv_add_two hγ0
      (show γ + γ⁻¹ + 2 = (r : ℂ) from hr_eq.symm)
    by_cases hru : r = u₀
    · rw [hru] at hquad
      have hfac : (γ - (β : ℂ)) * (γ - (β : ℂ)⁻¹) = 0 := by
        have h1 : (β : ℂ) + (β : ℂ)⁻¹ = (u₀ : ℂ) - 2 := by
          have hsum_c : ((β + β⁻¹ + 2 : ℝ) : ℂ) = (u₀ : ℂ) := congr_arg Complex.ofReal hbeta_sum
          push_cast at hsum_c
          linear_combination hsum_c
        have h2 : (β : ℂ) * (β : ℂ)⁻¹ = 1 :=
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hbeta_pos.ne')
        calc (γ - (β : ℂ)) * (γ - (β : ℂ)⁻¹)
            = γ ^ 2 - ((β : ℂ) + (β : ℂ)⁻¹) * γ + (β : ℂ) * (β : ℂ)⁻¹ := by ring
          _ = 0 := by rw [h1, h2]; exact hquad
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact (hne (sub_eq_zero.mp h1)).elim
      · rw [sub_eq_zero.mp h2, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hbeta_pos]
        exact (inv_lt_one_of_one_lt₀ hbeta_gt1).le
    · exact (norm_eq_one_of_quad_Ioo
        (hother r ((mem_roots hQr_mon.ne_zero).mp hr_roots) hru) hquad).2.le
  have hexists_circle : ∃ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ = 1 := by
    have hu₀_mem : u₀ ∈ Qr.roots := (mem_roots hQr_mon.ne_zero).mpr hu₀_root
    have hpos_erase : 1 ≤ (Qr.roots.erase u₀).card := by
      have hcard_e := Multiset.card_erase_add_one hu₀_mem
      rw [hQr_card] at hcard_e; omega
    obtain ⟨r₁, hr₁_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hpos_erase
    have hr₁_ne : r₁ ≠ u₀ := fun h ↦ (Multiset.Nodup.notMem_erase hQr_nodup) (h ▸ hr₁_mem)
    have hr₁_root : Qr.IsRoot r₁ :=
      (mem_roots hQr_mon.ne_zero).mp (Multiset.mem_of_mem_erase hr₁_mem)
    have hr₁_c : (Q.map (algebraMap ℤ ℂ)).IsRoot (r₁ : ℂ) := by
      have hmap : Q.map (algebraMap ℤ ℂ) = Qr.map (algebraMap ℝ ℂ) := by
        rw [Polynomial.map_map]; rfl
      rw [hmap]; exact hr₁_root.map (algebraMap ℝ ℂ)
    obtain ⟨γ, _, hquad, hγ_root⟩ := (isRoot_iff_exists_isRoot_shiftedReciprocalLift
      (by rw [hmon.natDegree_map, hQ]) (r₁ : ℂ)).mp hr₁_c
    have hγ_set : γ ∈ (minpoly ℚ β).rootSet ℂ := by
      rw [hmin_rat, mem_rootSet_of_ne (hP_mon.map (Int.castRingHom ℚ)).ne_zero, aeval_def,
        ← eval_map, Polynomial.map_map]
      have heq : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ :=
        RingHom.ext fun _ ↦ by simp
      rw [heq]; dsimp only [P]; rw [shiftedReciprocalLift_map]
      exact hγ_root
    exact ⟨γ, hγ_set, (norm_eq_one_of_quad_Ioo (hother r₁ hr₁_root hr₁_ne) hquad).2⟩
  have hsalem : β.IsSalem := ⟨hbeta_gt1, ⟨hint, hle_one⟩, hexists_circle⟩
  refine ⟨hbeta_gt1, hbeta_aeval, hmin_int, hmin_rat, hsalem,
    fun x hx ha ↦ hsalem.eq_of_one_lt_of_aeval_eq_zero hx (hmin_int ▸ ha),
    fun r₁ r₂ hr₁ hlt h1 h2 ↦ hsalem.mem_Ioo_of_eval_neg_pos hr₁.le hlt (hmin_int ▸ h1)
      (hmin_int ▸ h2)⟩

/-- `Multiset.countP` variant of `Polynomial.isSalem_of_irreducible_shiftedReciprocal`: under
the hypotheses of `Polynomial.irreducible_shiftedReciprocalLift_of_countP`, there exists a unique
root `u₀ > 4` of `Q`, and `β = ((u₀ - 2) + Real.sqrt ((u₀ - 2) ^ 2 - 4)) / 2` satisfies all
conclusions of the converse Salem correspondence. -/
theorem isSalem_of_irreducible_shiftedReciprocal_of_countP {d : ℕ} (hd : 2 ≤ d) {Q : ℤ[X]}
    (hmon : Q.Monic) (hQ : Q.natDegree = d)
    (hirr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hsplit : (Q.map (algebraMap ℤ ℝ)).Splits)
    (hIoo : (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1)
    (hgt : (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1) :
    ∃! u₀ : ℝ, 4 < u₀ ∧ (Q.map (algebraMap ℤ ℝ)).IsRoot u₀ ∧
      let P := shiftedReciprocalLift d Q
      let β := ((u₀ - 2) + Real.sqrt ((u₀ - 2) ^ 2 - 4)) / 2
      1 < β ∧ aeval β P = 0 ∧ minpoly ℤ β = P ∧ minpoly ℚ β = P.map (Int.castRingHom ℚ) ∧
        β.IsSalem ∧ (∀ x : ℝ, 1 < x → aeval x P = 0 → x = β) ∧
        (∀ r₁ r₂ : ℝ, 1 < r₁ → r₁ < r₂ →
          (P.map (algebraMap ℤ ℝ)).eval r₁ < 0 → 0 < (P.map (algebraMap ℤ ℝ)).eval r₂ →
          r₁ < β ∧ β < r₂) := by
  obtain ⟨⟨u₀, ⟨hu₀_gt, hu₀_root⟩, hu₀_uniq⟩, ⟨u₁, hu₁_gt, hu₁_root, hother⟩⟩ :=
    existsUnique_root_gt_four_of_countP hmon hQ hsplit hIoo hgt
  refine ⟨u₁, ⟨hu₁_gt, hu₁_root, isSalem_of_irreducible_shiftedReciprocal hd hmon hQ hirr
    hsplit hu₁_gt hu₁_root hother⟩, fun v ⟨hv_gt, hv_root, _⟩ ↦ ?_⟩
  exact (hu₀_uniq v ⟨hv_gt, hv_root⟩).trans (hu₀_uniq u₁ ⟨hu₁_gt, hu₁_root⟩).symm

end SalemConverse

end Polynomial
