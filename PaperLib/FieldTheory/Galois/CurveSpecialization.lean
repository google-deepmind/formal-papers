module

public import PaperLib.FieldTheory.Galois.PClosedField
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.Algebra.Polynomial.Bivariate.PowerGraphs
import TauCeti.Algebra.Polynomial.Bivariate.SchwartzZippel
import TauCeti.Algebra.Polynomial.Bivariate.Specialization
import TauCeti.Algebra.Polynomial.Bivariate.Vanishing
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Smooth Plane Curve Specialization over $p$-Closed Fields

Over a $p$-closed field $K$ (`Field.IsPClosed p K` with $p$ prime), every affine plane curve
passing smoothly through a $K$-rational point admits infinitely many $K$-rational points avoiding
any prescribed proper closed condition. Building on `Polynomial.evalEval`, `Polynomial.aevalAeval`,
and `Polynomial.Bivariate.equivMvPolynomial` from `Mathlib.Algebra.Polynomial.Bivariate` and
`TauCeti.Algebra.Polynomial.Bivariate`, this module develops recursive formal Newton-Hensel Taylor
jets (`Polynomial.smoothTaylorJet`) and smooth formal branches (`Polynomial.smoothBranchSeries`),
unique smooth irreducible branch factorization, and smooth plane curve specialization over
$p$-closed fields in $K[X][Y]$ and $K[X_0, X_1]$.

## Main declarations

* `Polynomial.nextTaylorCoeff`, `Polynomial.smoothTaylorJet`, `Polynomial.smoothBranchSeries`,
  `Polynomial.X_pow_dvd_eval_smoothTaylorJet`, `Polynomial.aevalAeval_smoothBranchSeries`,
  `MvPolynomial.aeval_smoothBranchSeries`, `Polynomial.exists_irreducible_dvd_evalEval_zero_zero`:
  formal Newton-Hensel Taylor jets, formal branches, and smooth irreducible factorization.
* `Field.IsPClosed.exists_evalEval_eq_zero_of_irreducible`,
  `Field.IsPClosed.infinite_evalEval_eq_zero_of_irreducible`,
  `Field.IsPClosed.infinite_evalEval_eq_zero_of_powerSeries_ne_zero`,
  `Field.IsPClosed.infinite_evalEval_eq_zero_of_evalEval_ne_zero`,
  `Field.IsPClosed.infinite_mvPolynomial_eval_eq_zero_of_powerSeries_ne_zero`,
  `Field.IsPClosed.infinite_mvPolynomial_eval_eq_zero_of_eval_ne_zero`: Pop's smooth plane curve
  specialization over $p$-closed fields.
-/

@[expose] public section

open scoped Polynomial.Bivariate

section FormalTaylorJets

namespace Polynomial

private lemma evalEval_zero_zero {R : Type*} [CommSemiring R] (F : R[X][Y]) :
    F.evalEval 0 0 = (F.coeff 0).coeff 0 := by
  rw [evalEval, C_0, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]

private lemma evalEval_zero_zero_derivative {R : Type*} [CommSemiring R] (F : R[X][Y]) :
    (derivative F).evalEval 0 0 = (F.coeff 1).coeff 0 := by
  simp [evalEval_zero_zero, coeff_derivative]

/-- Next recursive Newton-Hensel Taylor coefficient
$a_m = -[X^m] F(X, A(X)) / (\partial_z F)(0, 0)$ along a formal branch through $(0, 0)$. -/
noncomputable def nextTaylorCoeff {K : Type*} [Field K] (F : K[X][Y]) (A : K[X]) (m : ℕ) : K :=
  -((F.eval A).coeff m) / (F.coeff 1).coeff 0

/-- Recursive degree-$n$ formal Newton-Hensel Taylor jet $A_n(t) \in K[X]$ of $F \in K[X][Y]$ at
$(0, 0)$; when $F(0, 0) = 0$ and $(\partial_z F)(0, 0) \ne 0$, $A_n$ satisfies
$X^{n+1} \mid F(X, A_n(X))$. -/
noncomputable def smoothTaylorJet {K : Type*} [Field K] (F : K[X][Y]) : ℕ → K[X]
  | 0 => 0
  | n + 1 =>
      smoothTaylorJet F n + C (nextTaylorCoeff F (smoothTaylorJet F n) (n + 1)) * X ^ (n + 1)

/-- Explicit formula for `Polynomial.nextTaylorCoeff`. -/
@[simp, grind =]
theorem nextTaylorCoeff_apply {K : Type*} [Field K] (F : K[X][Y]) (A : K[X]) (m : ℕ) :
    nextTaylorCoeff F A m = -((F.eval A).coeff m) / (F.coeff 1).coeff 0 := rfl

/-- The degree-$0$ formal Newton-Hensel Taylor jet `Polynomial.smoothTaylorJet` vanishes. -/
@[simp, grind =]
theorem smoothTaylorJet_zero {K : Type*} [Field K] (F : K[X][Y]) : smoothTaylorJet F 0 = 0 := rfl

/-- Recurrence step for the formal Newton-Hensel Taylor jet `Polynomial.smoothTaylorJet`. -/
@[simp, grind =]
theorem smoothTaylorJet_succ {K : Type*} [Field K] (F : K[X][Y]) (n : ℕ) :
    smoothTaylorJet F (n + 1) =
      smoothTaylorJet F n + C (nextTaylorCoeff F (smoothTaylorJet F n) (n + 1)) * X ^ (n + 1) :=
  rfl

/-- Every formal Newton-Hensel Taylor jet $A_n(X)$ (`Polynomial.smoothTaylorJet`) is divisible by
$X$. -/
theorem X_dvd_smoothTaylorJet {K : Type*} [Field K] (F : K[X][Y]) (n : ℕ) :
    X ∣ smoothTaylorJet F n := by
  induction n with
  | zero => exact dvd_zero X
  | succ n ih =>
    exact dvd_add ih (dvd_mul_of_dvd_right (dvd_pow_self X (Nat.succ_ne_zero n)) _)

/-- Every formal Newton-Hensel Taylor jet $A_n(X)$ (`Polynomial.smoothTaylorJet`) has natural
degree at most $n$. -/
theorem natDegree_smoothTaylorJet_le {K : Type*} [Field K] (F : K[X][Y]) (n : ℕ) :
    (smoothTaylorJet F n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [smoothTaylorJet_succ]
    exact (natDegree_add_le _ _).trans
      (max_le (ih.trans n.le_succ) (natDegree_C_mul_X_pow_le _ (n + 1)))

private lemma X_pow_succ_dvd_eval_add_sub {R : Type*} [CommRing R] (F : R[X][Y]) {A : R[X]}
    (hA : X ∣ A) (n : ℕ) (μ : R) : X ^ (n + 2) ∣
      (F.eval (A + C μ * X ^ (n + 1)) - F.eval A - F.coeff 1 * (C μ * X ^ (n + 1))) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (p + q).eval (A + C μ * X ^ (n + 1)) - (p + q).eval A -
          (p + q).coeff 1 * (C μ * X ^ (n + 1)) =
        (p.eval (A + C μ * X ^ (n + 1)) - p.eval A - p.coeff 1 * (C μ * X ^ (n + 1))) +
          (q.eval (A + C μ * X ^ (n + 1)) - q.eval A - q.coeff 1 * (C μ * X ^ (n + 1))) := by
      simp only [eval_add, coeff_add]; ring
    exact heq ▸ dvd_add hp hq
  | monomial i g =>
    rcases i with _ | _ | m
    · simp
    · simp only [eval_monomial, zero_add, pow_one, coeff_monomial_apply, ↓reduceIte]
      have h0 : g * (A + C μ * X ^ (n + 1)) - g * A - g * (C μ * X ^ (n + 1)) = 0 := by ring
      exact h0 ▸ dvd_zero _
    · have hne : 1 ≠ m + 2 := by omega
      simp only [eval_monomial, coeff_monomial_apply, hne, ↓reduceIte, zero_mul, sub_zero]
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ?_ g
      set P : R[X] := A + C μ * X ^ (n + 1)
      have hXP : X ∣ P :=
        dvd_add hA (dvd_mul_of_dvd_right (dvd_pow_self X (Nat.succ_ne_zero n)) _)
      have hgeom : (∑ k ∈ Finset.range (m + 2), P ^ k * A ^ (m + 1 - k)) * (P - A) =
          P ^ (m + 2) - A ^ (m + 2) := by
        simpa [Nat.add_sub_cancel] using geom_sum₂_mul P A (m + 2)
      rw [← hgeom, pow_succ']
      refine mul_dvd_mul (Finset.dvd_sum fun k _ ↦ ?_) ⟨C μ, by dsimp [P]; ring⟩
      rcases eq_or_ne k 0 with rfl | hk0
      · exact dvd_mul_of_dvd_right (dvd_pow hA (by omega)) _
      · exact dvd_mul_of_dvd_left (dvd_pow hXP hk0) _

private lemma coeff_eval_add_C_mul_X_pow {R : Type*} [CommRing R] (F : R[X][Y]) {A : R[X]}
    (hA : X ∣ A) (n : ℕ) (μ : R) : (F.eval (A + C μ * X ^ (n + 1))).coeff (n + 1) =
      (F.eval A).coeff (n + 1) + (F.coeff 1).coeff 0 * μ := by
  have hzero : (F.eval (A + C μ * X ^ (n + 1)) - F.eval A -
      F.coeff 1 * (C μ * X ^ (n + 1))).coeff (n + 1) = 0 :=
    (X_pow_dvd_iff.mp (X_pow_succ_dvd_eval_add_sub F hA n μ)) (n + 1) (by omega)
  have hlin : (F.coeff 1 * (C μ * X ^ (n + 1))).coeff (n + 1) = (F.coeff 1).coeff 0 * μ := by
    have hmul : F.coeff 1 * (C μ * X ^ (n + 1)) = (C μ * F.coeff 1) * X ^ (n + 1) := by ring
    rw [hmul, coeff_mul_X_pow']
    simp [mul_comm]
  simp only [coeff_sub] at hzero
  rwa [hlin, sub_sub, sub_eq_zero] at hzero

private lemma X_pow_dvd_eval_add_of_dvd {R : Type*} [CommRing R] (F : R[X][Y]) {A : R[X]}
    (hA : X ∣ A) {n : ℕ} (hdvdA : X ^ (n + 1) ∣ F.eval A) (μ : R) :
    X ^ (n + 1) ∣ F.eval (A + C μ * X ^ (n + 1)) := by
  have hdvd_diff : X ^ (n + 1) ∣
      (F.eval (A + C μ * X ^ (n + 1)) - F.eval A - F.coeff 1 * (C μ * X ^ (n + 1))) :=
    (pow_dvd_pow X (by omega : n + 1 ≤ n + 2)).trans (X_pow_succ_dvd_eval_add_sub F hA n μ)
  have hdvd_lin : X ^ (n + 1) ∣ F.coeff 1 * (C μ * X ^ (n + 1)) :=
    dvd_mul_of_dvd_right (dvd_mul_left (X ^ (n + 1)) (C μ)) (F.coeff 1)
  have hsum := dvd_add (dvd_add hdvd_diff hdvdA) hdvd_lin
  have heq : (F.eval (A + C μ * X ^ (n + 1)) - F.eval A - F.coeff 1 * (C μ * X ^ (n + 1))) +
      F.eval A + F.coeff 1 * (C μ * X ^ (n + 1)) = F.eval (A + C μ * X ^ (n + 1)) := by ring
  rwa [heq] at hsum

/-- If $F \in K[X][Y]$ satisfies $F(0, 0) = 0$ and $(\partial_z F)(0, 0) \ne 0$, then for every
$n \in \mathbb{N}$ the Taylor jet $A_n(X)$ (`Polynomial.smoothTaylorJet`) satisfies
$X^{n+1} \mid F(X, A_n(X))$. -/
theorem X_pow_dvd_eval_smoothTaylorJet {K : Type*} [Field K] {F : K[X][Y]}
    (h0 : F.evalEval 0 0 = 0) (h1 : (derivative F).evalEval 0 0 ≠ 0) (n : ℕ) :
    X ^ (n + 1) ∣ F.eval (smoothTaylorJet F n) := by
  rw [evalEval_zero_zero] at h0
  rw [evalEval_zero_zero_derivative] at h1
  induction n with
  | zero =>
    rw [pow_one, smoothTaylorJet_zero, ← coeff_zero_eq_eval_zero F, X_dvd_iff]
    exact h0
  | succ n ih =>
    have hXA : X ∣ smoothTaylorJet F n := X_dvd_smoothTaylorJet F n
    have hdvd1 :=
      X_pow_dvd_eval_add_of_dvd F hXA ih (nextTaylorCoeff F (smoothTaylorJet F n) (n + 1))
    rw [X_pow_dvd_iff]
    intro d hd
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hlt | rfl
    · rw [smoothTaylorJet_succ]
      exact (X_pow_dvd_iff.mp hdvd1) d hlt
    · rw [smoothTaylorJet_succ, coeff_eval_add_C_mul_X_pow F hXA n, nextTaylorCoeff_apply,
        mul_div_cancel₀ _ h1]
      ring

private noncomputable def supNatDegreeCoeff {R : Type*} [Semiring R] (F : R[X][Y]) : ℕ :=
  F.support.sup fun j ↦ (F.coeff j).natDegree

private lemma coeff_natDegree_le_supNatDegreeCoeff {R : Type*} [Semiring R] (F : R[X][Y])
    (j : ℕ) : (F.coeff j).natDegree ≤ supNatDegreeCoeff F := by
  by_cases hj : j ∈ F.support
  · exact Finset.le_sup (f := fun k ↦ (F.coeff k).natDegree) hj
  · rw [notMem_support_iff.mp hj, natDegree_zero]
    exact Nat.zero_le _

private lemma natDegree_eval_smoothTaylorJet_add {K : Type*} [Field K] {F : K[X][Y]}
    (hD : 0 < F.natDegree) {n : ℕ} (hn : supNatDegreeCoeff F < n + 1) {μ : K} (hμ : μ ≠ 0) :
    (F.eval (smoothTaylorJet F n + C μ * X ^ (n + 1))).natDegree =
      F.leadingCoeff.natDegree + F.natDegree * (n + 1) := by
  let P : K[X] := smoothTaylorJet F n + C μ * X ^ (n + 1)
  have hdeg_right : (C μ * X ^ (n + 1)).natDegree = n + 1 := natDegree_C_mul_X_pow (n + 1) μ hμ
  have hdeg_P : P.natDegree = n + 1 := by
    dsimp [P]
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · exact hdeg_right
    · exact (natDegree_smoothTaylorJet_le F n).trans_lt (hdeg_right.symm ▸ Nat.lt_succ_self n)
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
  have hF0 : F ≠ 0 := ne_zero_of_natDegree_gt hD
  have heval : F.eval P =
      (∑ j ∈ Finset.range F.natDegree, F.coeff j * P ^ j) + F.leadingCoeff * P ^ F.natDegree := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree]
  have htop_deg : (F.leadingCoeff * P ^ F.natDegree).natDegree =
      F.leadingCoeff.natDegree + F.natDegree * (n + 1) := by
    rw [natDegree_mul (leadingCoeff_ne_zero.mpr hF0) (pow_ne_zero _ hP0), natDegree_pow, hdeg_P]
  have hlow_lt : (∑ j ∈ Finset.range F.natDegree, F.coeff j * P ^ j).natDegree <
      (F.leadingCoeff * P ^ F.natDegree).natDegree := by
    rw [htop_deg]
    refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨by nlinarith, fun j hj ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [Finset.mem_range] at hj
    have hle1 : (F.coeff j * P ^ j).natDegree ≤ (F.coeff j).natDegree + j * (n + 1) :=
      (natDegree_mul_le (p := F.coeff j) (q := P ^ j)).trans (by rw [natDegree_pow, hdeg_P])
    have hle2 := coeff_natDegree_le_supNatDegreeCoeff F j
    have hj_le : j * (n + 1) ≤ (F.natDegree - 1) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (by omega)
    have hmul_eq : (n + 1) + (F.natDegree - 1) * (n + 1) = F.natDegree * (n + 1) := by
      cases hF : F.natDegree with
      | zero => omega
      | succ d => simp [Nat.succ_mul, add_comm]
    omega
  rw [heval, natDegree_add_eq_right_of_natDegree_lt hlow_lt, htop_deg]

private lemma map_evalRingHom_ne_zero_of_irreducible {K : Type*} [Field K] {F₁ : K[X][Y]}
    (hirr : Irreducible F₁) (hD : 0 < F₁.natDegree) (c : K) : F₁.map (evalRingHom c) ≠ 0 := by
  intro hmap
  have hdvd_coeff : ∀ j : ℕ, (X - C c) ∣ F₁.coeff j := fun j ↦ by
    rw [dvd_iff_isRoot]
    simpa [coeff_map] using congr_arg (fun p : K[X] ↦ p.coeff j) hmap
  choose q hq using hdvd_coeff
  let Q : K[X][Y] := ∑ j ∈ F₁.support, monomial j (q j)
  have hprod : C (X - C c) * Q = F₁ := by
    ext j
    rw [coeff_C_mul, finsetSum_coeff]
    simp only [coeff_monomial_apply]
    by_cases hj : j ∈ F₁.support
    · rw [Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj.symm]) (fun h ↦ absurd hj h)]
      simp [hq j]
    · rw [Finset.sum_eq_zero (fun b hb ↦ by
          rw [ite_eq_right_iff]; rintro rfl; exact absurd hb hj),
        notMem_support_iff.mp hj, mul_zero]
  have hnu_left : ¬ IsUnit (C (X - C c) : K[X][Y]) := fun hu ↦ by
    have hu' := hu.map (evalEvalRingHom c 0)
    simp at hu'
  have hnu_right : ¬ IsUnit Q := fun hu ↦ by
    have hle := natDegree_mul_le (p := C (X - C c)) (q := Q)
    rw [hprod, natDegree_C, zero_add, natDegree_eq_zero_of_isUnit hu] at hle
    omega
  exact (hirr.isUnit_or_isUnit hprod.symm).elim hnu_left hnu_right

private lemma constantCoeff_aevalAeval {R : Type*} [CommRing R] {ζ : PowerSeries R}
    (hζ : PowerSeries.constantCoeff ζ = 0) (P : R[X][Y]) :
    PowerSeries.constantCoeff (aevalAeval (PowerSeries.X : PowerSeries R) ζ P) =
      P.evalEval 0 0 := by
  have heq : PowerSeries.constantCoeff.comp
      (aevalAeval (PowerSeries.X : PowerSeries R) ζ).toRingHom = evalEvalRingHom 0 0 := by
    refine ringHom_ext' (ringHom_ext (fun r ↦ ?_) ?_) ?_
    · simp
    · simp [PowerSeries.constantCoeff_X]
    · simp [hζ]
  exact DFunLike.congr_fun heq P

private lemma sub_dvd_aevalAeval_sub {R : Type*} [CommRing R] (F : R[X][Y])
    (ζ : PowerSeries R) (A : R[X]) : (ζ - aeval (PowerSeries.X : PowerSeries R) A) ∣
      (aevalAeval (PowerSeries.X : PowerSeries R) ζ F -
        aeval (PowerSeries.X : PowerSeries R) (F.eval A)) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : aevalAeval (PowerSeries.X : PowerSeries R) ζ (p + q) -
          aeval (PowerSeries.X : PowerSeries R) ((p + q).eval A) =
        (aevalAeval (PowerSeries.X : PowerSeries R) ζ p -
          aeval (PowerSeries.X : PowerSeries R) (p.eval A)) +
          (aevalAeval (PowerSeries.X : PowerSeries R) ζ q -
            aeval (PowerSeries.X : PowerSeries R) (q.eval A)) := by
      simp only [map_add, eval_add]; ring
    exact heq ▸ dvd_add hp hq
  | monomial k g =>
    have hmon : aevalAeval (PowerSeries.X : PowerSeries R) ζ (monomial k g) -
          aeval (PowerSeries.X : PowerSeries R) ((monomial k g).eval A) =
        aeval (PowerSeries.X : PowerSeries R) g *
          (ζ ^ k - (aeval (PowerSeries.X : PowerSeries R) A) ^ k) := by
      rw [aevalAeval_eq_eval₂]
      simp [eval_monomial, mul_sub]
    rw [hmon]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ k) _

/-- Formal power series branch $\zeta_F \in K[[X]]$ of $F \in K[X][Y]$ with $\zeta_F(0) = 0$
assembled from `Polynomial.smoothTaylorJet`; when $F(0, 0) = 0$ and $(\partial_z F)(0, 0) \ne 0$,
$\zeta_F$ satisfies $F(X, \zeta_F(X)) = 0$ in $K[[X]]$. -/
noncomputable def smoothBranchSeries {K : Type*} [Field K] (F : K[X][Y]) : PowerSeries K :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else nextTaylorCoeff F (smoothTaylorJet F (m - 1)) m

/-- Unfolding equality for `Polynomial.smoothBranchSeries`. -/
theorem smoothBranchSeries_def {K : Type*} [Field K] (F : K[X][Y]) :
    smoothBranchSeries F =
      PowerSeries.mk fun m ↦
        if m = 0 then 0 else nextTaylorCoeff F (smoothTaylorJet F (m - 1)) m :=
  rfl

/-- The constant coefficient of `Polynomial.smoothBranchSeries` vanishes. -/
@[simp, grind =]
theorem constantCoeff_smoothBranchSeries {K : Type*} [Field K] (F : K[X][Y]) :
    PowerSeries.constantCoeff (smoothBranchSeries F) = 0 := by simp [smoothBranchSeries_def]

/-- The $(n + 1)$-st coefficient of `Polynomial.smoothBranchSeries` is the next Newton-Hensel
Taylor coefficient `Polynomial.nextTaylorCoeff`. -/
@[simp, grind =]
theorem coeff_smoothBranchSeries_succ {K : Type*} [Field K] (F : K[X][Y]) (n : ℕ) :
    PowerSeries.coeff (n + 1) (smoothBranchSeries F) =
      nextTaylorCoeff F (smoothTaylorJet F n) (n + 1) := by simp [smoothBranchSeries_def]

/-- If $F \in K[X][Y]$ satisfies $F(0, 0) = 0$ and $(\partial_z F)(0, 0) \ne 0$, then the
formal branch $\zeta_F$ (`Polynomial.smoothBranchSeries`) satisfies $F(X, \zeta_F(X)) = 0$ in
$K[[X]]$. -/
theorem aevalAeval_smoothBranchSeries {K : Type*} [Field K] {F : K[X][Y]}
    (h0 : F.evalEval 0 0 = 0) (h1 : (derivative F).evalEval 0 0 ≠ 0) :
    aevalAeval (PowerSeries.X : PowerSeries K) (smoothBranchSeries F) F = 0 := by
  have hι_coeff : ∀ (Q : K[X]) (m : ℕ),
      PowerSeries.coeff m (aeval (PowerSeries.X : PowerSeries K) Q) = Q.coeff m := fun Q m ↦ by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial k c =>
      rw [aeval_monomial, PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, coeff_monomial_apply]
      split_ifs <;> grind
  have hjet_coeff : ∀ (n m : ℕ), m ≤ n →
      PowerSeries.coeff m (smoothBranchSeries F) = (smoothTaylorJet F n).coeff m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      rcases Nat.eq_zero_of_le_zero hm with rfl
      simp [smoothBranchSeries]
    | succ n ih =>
      intro m hm
      rcases lt_or_eq_of_le hm with hlt | rfl
      · rw [ih m (Nat.le_of_lt_succ hlt), smoothTaylorJet_succ, coeff_add, coeff_C_mul,
          coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero, add_zero]
      · have hlt_deg : (smoothTaylorJet F n).natDegree < n + 1 :=
          Nat.lt_succ_of_le (natDegree_smoothTaylorJet_le F n)
        simp [coeff_eq_zero_of_natDegree_lt hlt_deg]
  ext n
  rw [map_zero]
  obtain ⟨U, hU⟩ := sub_dvd_aevalAeval_sub F (smoothBranchSeries F) (smoothTaylorJet F n)
  have hdiff_zero : PowerSeries.coeff n
      (aevalAeval (PowerSeries.X : PowerSeries K) (smoothBranchSeries F) F -
        aeval (PowerSeries.X : PowerSeries K) (F.eval (smoothTaylorJet F n))) = 0 := by
    rw [hU, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hc0 : PowerSeries.coeff pq.1 (smoothBranchSeries F -
        aeval (PowerSeries.X : PowerSeries K) (smoothTaylorJet F n)) = 0 := by
      rw [map_sub, hjet_coeff n pq.1 (Nat.le.intro (Finset.mem_antidiagonal.mp hpq)),
        hι_coeff _ pq.1, sub_self]
    rw [hc0, zero_mul]
  rw [map_sub, sub_eq_zero] at hdiff_zero
  rw [hdiff_zero, hι_coeff]
  exact (X_pow_dvd_iff.mp (X_pow_dvd_eval_smoothTaylorJet h0 h1 n)) n (Nat.lt_succ_self n)

/-- Every $F \in K[X][Y]$ satisfying $F(0, 0) = 0$ and $(\partial_z F)(0, 0) \ne 0$ factors as
$F = F_1 G$ where $F_1$ is irreducible with $F_1(0, 0) = 0$ and $(\partial_z F_1)(0, 0) \ne 0$,
$G(0, 0) \ne 0$, and every irreducible divisor of $F$ vanishing at $(0, 0)$ is associated to
$F_1$. -/
theorem exists_irreducible_dvd_evalEval_zero_zero {K : Type*} [Field K] {F : K[X][Y]}
    (h0 : F.evalEval 0 0 = 0) (h1 : (derivative F).evalEval 0 0 ≠ 0) :
    ∃ F₁ G : K[X][Y], F = F₁ * G ∧ Irreducible F₁ ∧ F₁.evalEval 0 0 = 0 ∧
      (derivative F₁).evalEval 0 0 ≠ 0 ∧ G.evalEval 0 0 ≠ 0 ∧
      ∀ Q : K[X][Y], Irreducible Q → Q ∣ F → Q.evalEval 0 0 = 0 → Associated Q F₁ := by
  classical
  have hF0 : F ≠ 0 := fun h ↦ h1 (by simp [h])
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF0
  have hev_prod : ((UniqueFactorizationMonoid.factors F).map (evalEvalRingHom 0 0)).prod = 0 := by
    have hmul := congr_arg (evalEvalRingHom 0 0) hu
    rw [map_mul, ← Multiset.prod_hom (UniqueFactorizationMonoid.factors F) (evalEvalRingHom 0 0),
      coe_evalEvalRingHom, h0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (u.isUnit.map (evalEvalRingHom 0 0)).ne_zero
  obtain ⟨F₁, hF₁_mem, hF₁0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hev_prod)
  rw [coe_evalEvalRingHom] at hF₁0
  have hirr : Irreducible F₁ := UniqueFactorizationMonoid.irreducible_of_factor F₁ hF₁_mem
  obtain ⟨G, hFG⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hF₁_mem
  have hderiv : (derivative F₁).evalEval 0 0 * G.evalEval 0 0 ≠ 0 := by
    rw [hFG, derivative_mul, evalEval_add, evalEval_mul, evalEval_mul, hF₁0, zero_mul, add_zero]
      at h1
    exact h1
  refine ⟨F₁, G, hFG, hirr, hF₁0, left_ne_zero_of_mul hderiv, right_ne_zero_of_mul hderiv,
    fun Q hQ hQF hQ0 ↦ ?_⟩
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ).dvd_or_dvd (hFG ▸ hQF) with
    ⟨c, rfl⟩ | ⟨H, hGH⟩
  · exact (hirr.isUnit_or_isUnit rfl).elim (fun hQu ↦ False.elim (hQ.not_isUnit hQu))
      (associated_mul_unit_right Q c)
  · exact False.elim ((right_ne_zero_of_mul hderiv) (by rw [hGH, evalEval_mul, hQ0, zero_mul]))

end Polynomial

namespace MvPolynomial

private lemma evalEval_equivMvPolynomial_symm {R : Type*} [CommSemiring R] (x : Fin 2 → R)
    (f : MvPolynomial (Fin 2) R) :
    ((Polynomial.Bivariate.equivMvPolynomial R).symm f).evalEval (x 0) (x 1) = eval x f := by
  have h := DFunLike.congr_fun
    (Polynomial.Bivariate.aevalAeval_comp_equivMvPolynomial_symm (R := R) (A := R) (x 0) (x 1)) f
  have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.coe_aevalAeval_eq_evalEval, hx,
    aeval_eq_eval] using h

private lemma evalEval_zero_zero_equivMvPolynomial_symm {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 2) R) :
    ((Polynomial.Bivariate.equivMvPolynomial R).symm f).evalEval 0 0 = eval 0 f :=
  evalEval_equivMvPolynomial_symm 0 f

private lemma evalEval_zero_zero_derivative_equivMvPolynomial_symm {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 2) R) :
    (Polynomial.derivative ((Polynomial.Bivariate.equivMvPolynomial R).symm f)).evalEval 0 0 =
      eval 0 (pderiv 1 f) := by
  have hpderiv : (Polynomial.Bivariate.equivMvPolynomial R).symm (pderiv 1 f) =
      Polynomial.derivative ((Polynomial.Bivariate.equivMvPolynomial R).symm f) := by
    apply (Polynomial.Bivariate.equivMvPolynomial R).injective
    rw [AlgEquiv.apply_symm_apply, ← Polynomial.Bivariate.pderiv_one_equivMvPolynomial,
      AlgEquiv.apply_symm_apply]
  rw [← hpderiv, evalEval_zero_zero_equivMvPolynomial_symm]

private lemma aevalAeval_equivMvPolynomial_symm {R : Type*} [CommRing R] (ζ : PowerSeries R)
    (f : MvPolynomial (Fin 2) R) :
    Polynomial.aevalAeval (PowerSeries.X : PowerSeries R) ζ
        ((Polynomial.Bivariate.equivMvPolynomial R).symm f) =
      aeval ![PowerSeries.X, ζ] f :=
  DFunLike.congr_fun
    (Polynomial.Bivariate.aevalAeval_comp_equivMvPolynomial_symm (R := R) (A := PowerSeries R)
      PowerSeries.X ζ) f

/-- If $f \in K[X_0, X_1]$ satisfies $f(0) = 0$ and $(\partial_{X_1} f)(0) \ne 0$, then the formal
power series branch $\zeta \in K[[X]]$ built via `Polynomial.smoothBranchSeries` and
`(Polynomial.Bivariate.equivMvPolynomial K).symm` satisfies $f(X, \zeta(X)) = 0$ in $K[[X]]$. -/
theorem aeval_smoothBranchSeries {K : Type*} [Field K] {f : MvPolynomial (Fin 2) K}
    (h0 : eval 0 f = 0) (h1 : eval 0 (pderiv 1 f) ≠ 0) :
    aeval ![PowerSeries.X,
      Polynomial.smoothBranchSeries ((Polynomial.Bivariate.equivMvPolynomial K).symm f)] f = 0 := by
  rw [← aevalAeval_equivMvPolynomial_symm]
  exact Polynomial.aevalAeval_smoothBranchSeries
    ((evalEval_zero_zero_equivMvPolynomial_symm f).trans h0)
    (fun hd ↦ h1 ((evalEval_zero_zero_derivative_equivMvPolynomial_symm f).symm.trans hd))

end MvPolynomial

end FormalTaylorJets

section SmoothPlaneCurveSpecialization

namespace Field

open Polynomial

private lemma resultant_ne_zero_of_irreducible_not_dvd {K : Type*} [Field K] {F₁ h : K[X][Y]}
    (hirr : Irreducible F₁) (hD : 0 < F₁.natDegree) (hndvd : ¬ F₁ ∣ h) :
    F₁.resultant h ≠ 0 := by
  have hprim : F₁.IsPrimitive := isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦ by
    obtain ⟨Q, hQ⟩ := hr
    refine (hirr.isUnit_or_isUnit hQ).elim (fun hu ↦ isUnit_C.mp hu) fun huQ ↦ False.elim ?_
    have hle := natDegree_mul_le (p := C r) (q := Q)
    rw [← hQ, natDegree_C, zero_add, natDegree_eq_zero_of_isUnit huQ] at hle
    omega
  let L := FractionRing K[X]
  let ι : K[X] →+* L := algebraMap K[X] L
  have hinj : Function.Injective ι := IsFractionRing.injective K[X] L
  have hirrL : Irreducible (F₁.map ι) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := L)).mp hirr
  have hndvdL : ¬ F₁.map ι ∣ h.map ι := fun hdvdL ↦
    hndvd ((hprim.dvd_iff_fraction_map_dvd_fraction_map L).mpr hdvdL)
  have hcop : IsCoprime (F₁.map ι) (h.map ι) := hirrL.coprime_iff_not_dvd.mpr hndvdL
  have hresL_ne : (F₁.map ι).resultant (h.map ι) ≠ 0 := fun hres0 ↦
    ((resultant_eq_zero_iff.mp hres0).2 hcop).elim
  have hres_eq : (F₁.map ι).resultant (h.map ι) = ι (F₁.resultant h) :=
    resultant_map_of_natDegree_eq ι (natDegree_map_eq_of_injective hinj F₁)
      (natDegree_map_eq_of_injective hinj h)
  exact fun h0 ↦ hresL_ne (by rw [hres_eq, h0, map_zero])

private lemma IsPClosed.exists_evalEval_eq_zero_of_dvd_natDegree {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] (hK : IsPClosed p K) {F₁ : K[X][Y]} (hirr : Irreducible F₁)
    (h0 : F₁.evalEval 0 0 = 0) (h1 : (derivative F₁).evalEval 0 0 ≠ 0)
    (hD : 0 < F₁.natDegree) (hpD : p ∣ F₁.natDegree) {B' : K[X]} (hB'0 : B' ≠ 0) :
    ∃ t₀ z₀ : K, t₀ ≠ 0 ∧ B'.eval t₀ ≠ 0 ∧ F₁.evalEval t₀ z₀ = 0 := by
  classical
  have : Infinite K := hK.infinite
  have hp_ndvd_pred : ¬ p ∣ (F₁.natDegree - 1) := fun hdvd ↦ by
    have hsub : F₁.natDegree - (F₁.natDegree - 1) = 1 := by omega
    exact (Fact.out : p.Prime).not_dvd_one (hsub ▸ Nat.dvd_sub hpD hdvd)
  let n₀ := supNatDegreeCoeff F₁
  have hex_n : ∃ n : ℕ, supNatDegreeCoeff F₁ < n + 1 ∧
      ¬ p ∣ (F₁.leadingCoeff.natDegree + (F₁.natDegree - 1) * (n + 1)) := by
    by_cases h_n0 : p ∣ (F₁.leadingCoeff.natDegree + (F₁.natDegree - 1) * (n₀ + 1))
    · refine ⟨n₀ + 1, by omega, fun h_n1 ↦ hp_ndvd_pred ?_⟩
      have hmul : (F₁.natDegree - 1) * (n₀ + 2) =
          (F₁.natDegree - 1) * (n₀ + 1) + (F₁.natDegree - 1) := by ring
      have hdiff : (F₁.leadingCoeff.natDegree + (F₁.natDegree - 1) * (n₀ + 2)) -
          (F₁.leadingCoeff.natDegree + (F₁.natDegree - 1) * (n₀ + 1)) = F₁.natDegree - 1 := by
        omega
      exact hdiff ▸ Nat.dvd_sub h_n1 h_n0
    · exact ⟨n₀, by omega, h_n0⟩
  obtain ⟨n, hn_gt, hn_ndvd⟩ := hex_n
  set A := smoothTaylorJet F₁ n with hA_def
  let a_next := nextTaylorCoeff F₁ A (n + 1)
  let badRoots : Finset K := B'.roots.toFinset.biUnion fun c ↦
    ((F₁.map (evalRingHom c)).roots.toFinset).image fun z ↦ (z - A.eval c) / c ^ (n + 1)
  let Bad : Finset K := insert 0 (insert a_next badRoots)
  obtain ⟨μ, hμ_bad⟩ := Infinite.exists_notMem_finset Bad
  set P : K[X] := A + C μ * X ^ (n + 1) with hP_def
  obtain ⟨G, hG⟩ := X_pow_dvd_eval_add_of_dvd F₁ (X_dvd_smoothTaylorJet F₁ n)
    (X_pow_dvd_eval_smoothTaylorJet h0 h1 n) μ
  have hb1_ne : (F₁.coeff 1).coeff 0 ≠ 0 := by rwa [← evalEval_zero_zero_derivative]
  have hG0_coeff : G.coeff 0 = (F₁.coeff 1).coeff 0 * (μ - a_next) := by
    have hc := coeff_eval_add_C_mul_X_pow F₁ (X_dvd_smoothTaylorJet F₁ n) n μ
    have hXG : (X ^ (n + 1) * G).coeff (n + 1) = G.coeff 0 := by
      rw [mul_comm, coeff_mul_X_pow']; simp
    have han : (F₁.eval A).coeff (n + 1) = -((F₁.coeff 1).coeff 0 * a_next) := by
      dsimp [a_next, nextTaylorCoeff]; field_simp [hb1_ne]
    rw [← hP_def] at hc
    rw [hG, hXG, han] at hc
    rw [hc]; ring
  have hG_eval0 : G.eval 0 ≠ 0 := coeff_zero_eq_eval_zero G ▸ hG0_coeff ▸
    mul_ne_zero hb1_ne (sub_ne_zero.mpr fun h ↦ hμ_bad (by simp [Bad, h]))
  have hG_deg : G.natDegree = F₁.leadingCoeff.natDegree + (F₁.natDegree - 1) * (n + 1) := by
    have hP_deg := natDegree_eval_smoothTaylorJet_add hD hn_gt (μ := μ) fun h ↦
      hμ_bad (by simp [Bad, h])
    rw [← hA_def, ← hP_def, hG,
      natDegree_mul (pow_ne_zero _ X_ne_zero) (fun h ↦ hG_eval0 (by simp [h])),
      natDegree_X_pow] at hP_deg
    have : F₁.natDegree * (n + 1) = (n + 1) + (F₁.natDegree - 1) * (n + 1) := by
      cases hF : F₁.natDegree with
      | zero => omega
      | succ d => simp [Nat.succ_mul, add_comm]
    omega
  obtain ⟨t₀, ht₀_root⟩ := hK.exists_isRoot_of_not_dvd_natDegree (hG_deg ▸ hn_ndvd)
  have ht₀_ne0 : t₀ ≠ 0 := by rintro rfl; exact hG_eval0 ht₀_root
  let z₀ : K := P.eval t₀
  have hF₁_zero : F₁.evalEval t₀ z₀ = 0 := by
    have hev : (F₁.eval P).eval t₀ = F₁.evalEval t₀ z₀ := by
      rw [← coe_evalRingHom, eval, hom_eval₂, RingHom.comp_id, coe_evalRingHom, eval₂_evalRingHom]
    rw [← hev, hG, eval_mul, eval_pow, eval_X, ht₀_root.eq_zero, mul_zero]
  refine ⟨t₀, z₀, ht₀_ne0, fun hB'0_ev ↦
    hμ_bad (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)), hF₁_zero⟩
  rw [Finset.mem_biUnion]
  refine ⟨t₀, Multiset.mem_toFinset.mpr ((mem_roots hB'0).mpr hB'0_ev), Finset.mem_image.mpr ?_⟩
  have hmap_ne := map_evalRingHom_ne_zero_of_irreducible hirr hD t₀
  refine ⟨z₀, Multiset.mem_toFinset.mpr ((mem_roots hmap_ne).mpr
    ((map_evalRingHom_eval t₀ z₀ F₁).trans hF₁_zero)), ?_⟩
  simp only [z₀, P, eval_add, eval_mul, eval_C, eval_pow, eval_X, add_sub_cancel_left]
  exact mul_div_cancel_right₀ μ (pow_ne_zero _ ht₀_ne0)

private lemma natDegree_pos_of_evalEval_derivative {K : Type*} [Field K] {F : K[X][Y]}
    (h1 : (derivative F).evalEval 0 0 ≠ 0) : 0 < F.natDegree := by
  by_contra! hle
  have hc1 : F.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  exact h1 (by rw [evalEval_zero_zero_derivative, hc1, coeff_zero])

/-- Over a $p$-closed field $K$ ($p$ prime), for any irreducible $F_1 \in K[X][Y]$ satisfying
$F_1(0, 0) = 0$ and $(\partial_z F_1)(0, 0) \ne 0$ and any nonzero $B \in K[X]$, there exist
$t_0, z_0 \in K$ with $t_0 \ne 0$, $B(t_0) \ne 0$, and $F_1(t_0, z_0) = 0$. -/
theorem IsPClosed.exists_evalEval_eq_zero_of_irreducible {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] (hK : IsPClosed p K) {F₁ : K[X][Y]} (hirr : Irreducible F₁)
    (h0 : F₁.evalEval 0 0 = 0) (h1 : (derivative F₁).evalEval 0 0 ≠ 0)
    {B : K[X]} (hB : B ≠ 0) : ∃ t₀ z₀ : K, t₀ ≠ 0 ∧ B.eval t₀ ≠ 0 ∧ F₁.evalEval t₀ z₀ = 0 := by
  classical
  have : Infinite K := hK.infinite
  have hD : 0 < F₁.natDegree := natDegree_pos_of_evalEval_derivative h1
  let B' : K[X] := X * B
  have hB'0 : B' ≠ 0 := mul_ne_zero X_ne_zero hB
  by_cases hpD : p ∣ F₁.natDegree
  · obtain ⟨t₀, z₀, ht₀, hB'ev, hF₁⟩ :=
      hK.exists_evalEval_eq_zero_of_dvd_natDegree hirr h0 h1 hD hpD hB'0
    exact ⟨t₀, z₀, ht₀, fun hB0 ↦ hB'ev (by simp [B', hB0]), hF₁⟩
  · let Q : K[X] := B' * F₁.leadingCoeff
    have hQ_ne0 : Q ≠ 0 := mul_ne_zero hB'0 (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hD))
    obtain ⟨t₀, ht₀_not_root⟩ := Infinite.exists_notMem_finset Q.roots.toFinset
    have hQ_ev : Q.eval t₀ ≠ 0 := fun h ↦
      ht₀_not_root (Multiset.mem_toFinset.mpr ((mem_roots hQ_ne0).mpr h))
    rw [eval_mul] at hQ_ev
    have hB'_ev : B'.eval t₀ ≠ 0 := left_ne_zero_of_mul hQ_ev
    have hdeg_map : (F₁.map (evalRingHom t₀)).natDegree = F₁.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero (evalRingHom t₀) (right_ne_zero_of_mul hQ_ev)
    obtain ⟨z₀, hz₀⟩ := hK.exists_isRoot_of_not_dvd_natDegree (hdeg_map ▸ hpD)
    rw [eval_mul, eval_X] at hB'_ev
    exact ⟨t₀, z₀, left_ne_zero_of_mul hB'_ev, right_ne_zero_of_mul hB'_ev,
      (map_evalRingHom_eval t₀ z₀ F₁).symm.trans hz₀⟩

/-- Over a $p$-closed field $K$ ($p$ prime), if $F_1 \in K[X][Y]$ is irreducible with
$F_1(0, 0) = 0$ and $(\partial_z F_1)(0, 0) \ne 0$ and $F_1 \nmid h$, then infinitely many
$t_0 \in K$ admit $z_0 \in K$ with $F_1(t_0, z_0) = 0$ and $h(t_0, z_0) \ne 0$. -/
theorem IsPClosed.infinite_evalEval_eq_zero_of_irreducible {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] (hK : IsPClosed p K) {F₁ h : K[X][Y]} (hirr : Irreducible F₁)
    (h0 : F₁.evalEval 0 0 = 0) (h1 : (derivative F₁).evalEval 0 0 ≠ 0) (hndvd : ¬ F₁ ∣ h) :
    {t₀ : K | ∃ z₀ : K, F₁.evalEval t₀ z₀ = 0 ∧ h.evalEval t₀ z₀ ≠ 0}.Infinite := by
  classical
  have hD : 0 < F₁.natDegree := natDegree_pos_of_evalEval_derivative h1
  have hR_ne0 : F₁.resultant h ≠ 0 := resultant_ne_zero_of_irreducible_not_dvd hirr hD hndvd
  obtain ⟨U, V, -, -, hbez⟩ :=
    exists_mul_add_mul_eq_C_resultant F₁ h le_rfl le_rfl (Or.inl hD.ne')
  by_contra hfin
  obtain ⟨s, hs⟩ := (Set.not_infinite.mp hfin).exists_finset_coe
  let B : K[X] := F₁.resultant h * ∏ c ∈ s, (X - C c)
  have hB_ne0 : B ≠ 0 :=
    mul_ne_zero hR_ne0 (Finset.prod_ne_zero_iff.mpr fun c _ ↦ X_sub_C_ne_zero c)
  obtain ⟨t₀, z₀, -, hB_ev, hF₁_ev⟩ :=
    hK.exists_evalEval_eq_zero_of_irreducible hirr h0 h1 hB_ne0
  rw [eval_mul] at hB_ev
  have ht₀_notMem : t₀ ∉ s := fun hmem ↦ (right_ne_zero_of_mul hB_ev) <|
    (eval_prod s _ t₀).trans (Finset.prod_eq_zero hmem (by simp))
  have hh_ev : h.evalEval t₀ z₀ ≠ 0 := fun hh0 ↦ (left_ne_zero_of_mul hB_ev) <| by
    have hev := congr_arg (evalEval t₀ z₀) hbez
    rw [evalEval_add, evalEval_mul, evalEval_mul, hF₁_ev, hh0, zero_mul, zero_mul, add_zero,
      evalEval_C] at hev
    exact hev.symm
  exact ht₀_notMem (Finset.mem_coe.mp (hs.symm ▸ ⟨z₀, hF₁_ev, hh_ev⟩))

/-- Over a $p$-closed field $K$ ($p$ prime), if $F, h \in K[X][Y]$ satisfy $F(0, 0) = 0$ and
$(\partial_z F)(0, 0) \ne 0$, and $\zeta \in K[[X]]$ satisfies $\zeta(0) = 0$,
$F(X, \zeta(X)) = 0$, and $h(X, \zeta(X)) \ne 0$, then infinitely many $t_0 \in K$ admit
$z_0 \in K$ with $F(t_0, z_0) = 0$ and $h(t_0, z_0) \ne 0$. -/
theorem IsPClosed.infinite_evalEval_eq_zero_of_powerSeries_ne_zero {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] (hK : IsPClosed p K) {F h : K[X][Y]}
    (h0 : F.evalEval 0 0 = 0) (h1 : (derivative F).evalEval 0 0 ≠ 0)
    {ζ : PowerSeries K} (hζ0 : PowerSeries.constantCoeff ζ = 0)
    (hFζ : aevalAeval (PowerSeries.X : PowerSeries K) ζ F = 0)
    (hhζ : aevalAeval (PowerSeries.X : PowerSeries K) ζ h ≠ 0) :
    {t₀ : K | ∃ z₀ : K, F.evalEval t₀ z₀ = 0 ∧ h.evalEval t₀ z₀ ≠ 0}.Infinite := by
  obtain ⟨F₁, G, hFG, hirr, hF₁0, hF₁1, hG0, -⟩ :=
    exists_irreducible_dvd_evalEval_zero_zero h0 h1
  have hGζ_ne0 : aevalAeval (PowerSeries.X : PowerSeries K) ζ G ≠ 0 := fun hGζ ↦ hG0 <| by
    rw [← constantCoeff_aevalAeval hζ0 G, hGζ, map_zero]
  have hF₁ζ : aevalAeval (PowerSeries.X : PowerSeries K) ζ F₁ = 0 :=
    (mul_eq_zero.mp (map_mul (aevalAeval (PowerSeries.X : PowerSeries K) ζ) F₁ G ▸
      hFG ▸ hFζ)).resolve_right hGζ_ne0
  have hndvd : ¬ F₁ ∣ h := by
    rintro ⟨Q, rfl⟩
    exact hhζ (by rw [map_mul, hF₁ζ, zero_mul])
  refine (hK.infinite_evalEval_eq_zero_of_irreducible hirr hF₁0 hF₁1 hndvd).mono ?_
  rintro t₀ ⟨z₀, hF₁_ev, hh_ev⟩
  exact ⟨z₀, by rw [hFG, evalEval_mul, hF₁_ev, zero_mul], hh_ev⟩

/-- Over a $p$-closed field $K$ ($p$ prime), if $F, h \in K[X][Y]$ satisfy $F(0, 0) = 0$ and
$(\partial_z F)(0, 0) \ne 0$, and $\zeta \in K[[X]]$ satisfies $\zeta(0) = 0$,
$F(X, \zeta(X)) = 0$, and $h(X, \zeta(X)) \ne 0$, then there exist $t_0, z_0 \in K$ with
$t_0 \ne 0$, $F(t_0, z_0) = 0$, and $h(t_0, z_0) \ne 0$. -/
theorem IsPClosed.exists_evalEval_eq_zero_of_powerSeries_ne_zero {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] (hK : IsPClosed p K) {F h : K[X][Y]}
    (h0 : F.evalEval 0 0 = 0) (h1 : (derivative F).evalEval 0 0 ≠ 0)
    {ζ : PowerSeries K} (hζ0 : PowerSeries.constantCoeff ζ = 0)
    (hFζ : aevalAeval (PowerSeries.X : PowerSeries K) ζ F = 0)
    (hhζ : aevalAeval (PowerSeries.X : PowerSeries K) ζ h ≠ 0) :
    ∃ t₀ z₀ : K, t₀ ≠ 0 ∧ F.evalEval t₀ z₀ = 0 ∧ h.evalEval t₀ z₀ ≠ 0 := by
  obtain ⟨t₀, ⟨z₀, hF_ev, hh_ev⟩, ht₀⟩ :=
    ((hK.infinite_evalEval_eq_zero_of_powerSeries_ne_zero h0 h1 hζ0 hFζ hhζ).sdiff
      (Set.finite_singleton 0)).nonempty
  exact ⟨t₀, z₀, Set.notMem_singleton_iff.mp ht₀, hF_ev, hh_ev⟩

private lemma aevalAeval_smoothBranchSeries_ne_zero {K : Type*} [Field K]
    (F : K[X][Y]) {h : K[X][Y]} (hh0 : h.evalEval 0 0 ≠ 0) :
    aevalAeval (PowerSeries.X : PowerSeries K) (smoothBranchSeries F) h ≠ 0 := fun hh_zero ↦
  hh0 <| by
    rw [← constantCoeff_aevalAeval (constantCoeff_smoothBranchSeries F) h, hh_zero, map_zero]

/-- Over a $p$-closed field $K$ ($p$ prime), if $F, h \in K[X][Y]$ satisfy $F(0, 0) = 0$,
$(\partial_z F)(0, 0) \ne 0$, and $h(0, 0) \ne 0$, then infinitely many $t_0 \in K$ admit
$z_0 \in K$ with $F(t_0, z_0) = 0$ and $h(t_0, z_0) \ne 0$. -/
theorem IsPClosed.infinite_evalEval_eq_zero_of_evalEval_ne_zero {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] (hK : IsPClosed p K) {F h : K[X][Y]}
    (h0 : F.evalEval 0 0 = 0) (h1 : (derivative F).evalEval 0 0 ≠ 0)
    (hh0 : h.evalEval 0 0 ≠ 0) :
    {t₀ : K | ∃ z₀ : K, F.evalEval t₀ z₀ = 0 ∧ h.evalEval t₀ z₀ ≠ 0}.Infinite :=
  hK.infinite_evalEval_eq_zero_of_powerSeries_ne_zero h0 h1 (constantCoeff_smoothBranchSeries F)
    (aevalAeval_smoothBranchSeries h0 h1) (aevalAeval_smoothBranchSeries_ne_zero F hh0)

/-- Over a $p$-closed field $K$ ($p$ prime), if $F, h \in K[X][Y]$ satisfy $F(0, 0) = 0$,
$(\partial_z F)(0, 0) \ne 0$, and $h(0, 0) \ne 0$, then there exist $t_0, z_0 \in K$ with
$t_0 \ne 0$, $F(t_0, z_0) = 0$, and $h(t_0, z_0) \ne 0$. -/
theorem IsPClosed.exists_evalEval_eq_zero_of_evalEval_ne_zero {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] (hK : IsPClosed p K) {F h : K[X][Y]}
    (h0 : F.evalEval 0 0 = 0) (h1 : (derivative F).evalEval 0 0 ≠ 0)
    (hh0 : h.evalEval 0 0 ≠ 0) :
    ∃ t₀ z₀ : K, t₀ ≠ 0 ∧ F.evalEval t₀ z₀ = 0 ∧ h.evalEval t₀ z₀ ≠ 0 :=
  hK.exists_evalEval_eq_zero_of_powerSeries_ne_zero h0 h1 (constantCoeff_smoothBranchSeries F)
    (aevalAeval_smoothBranchSeries h0 h1) (aevalAeval_smoothBranchSeries_ne_zero F hh0)

/-- Over a $p$-closed field $K$ ($p$ prime), if $F, h \in K[X_0, X_1]$ satisfy $F(0) = 0$ and
$(\partial_{X_1} F)(0) \ne 0$, and $\zeta \in K[[X]]$ satisfies $\zeta(0) = 0$,
$F(X, \zeta(X)) = 0$, and $h(X, \zeta(X)) \ne 0$, then the set of points $x_0 \in K^2$ satisfying
$F(x_0) = 0$ and $h(x_0) \ne 0$ is infinite. -/
theorem IsPClosed.infinite_mvPolynomial_eval_eq_zero_of_powerSeries_ne_zero {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] (hK : IsPClosed p K) {F h : MvPolynomial (Fin 2) K}
    (h0 : MvPolynomial.eval 0 F = 0) (h1 : MvPolynomial.eval 0 (MvPolynomial.pderiv 1 F) ≠ 0)
    {ζ : PowerSeries K} (hζ0 : PowerSeries.constantCoeff ζ = 0)
    (hFζ : MvPolynomial.aeval ![PowerSeries.X, ζ] F = 0)
    (hhζ : MvPolynomial.aeval ![PowerSeries.X, ζ] h ≠ 0) :
    {x₀ : Fin 2 → K | MvPolynomial.eval x₀ F = 0 ∧ MvPolynomial.eval x₀ h ≠ 0}.Infinite := by
  have hinf := hK.infinite_evalEval_eq_zero_of_powerSeries_ne_zero
    ((MvPolynomial.evalEval_zero_zero_equivMvPolynomial_symm F).trans h0)
    (fun hd ↦ h1
      ((MvPolynomial.evalEval_zero_zero_derivative_equivMvPolynomial_symm F).symm.trans hd))
    hζ0 ((MvPolynomial.aevalAeval_equivMvPolynomial_symm ζ F).trans hFζ)
    (fun hh ↦ hhζ ((MvPolynomial.aevalAeval_equivMvPolynomial_symm ζ h).symm.trans hh))
  refine fun hfin ↦ hinf ((hfin.image fun x₀ : Fin 2 → K ↦ x₀ 0).subset ?_)
  rintro t₀ ⟨z₀, hF_ev, hh_ev⟩
  refine ⟨![t₀, z₀], ⟨?_, ?_⟩, rfl⟩
  · simpa using (MvPolynomial.evalEval_equivMvPolynomial_symm ![t₀, z₀] F).symm.trans hF_ev
  · exact fun hh0 ↦ hh_ev ((MvPolynomial.evalEval_equivMvPolynomial_symm ![t₀, z₀] h).trans hh0)

/-- Over a $p$-closed field $K$ ($p$ prime), if $F, h \in K[X_0, X_1]$ satisfy $F(0) = 0$ and
$(\partial_{X_1} F)(0) \ne 0$, and $\zeta \in K[[X]]$ satisfies $\zeta(0) = 0$,
$F(X, \zeta(X)) = 0$, and $h(X, \zeta(X)) \ne 0$, then there exists $x_0 \in K^2$ with
$x_0(0) \ne 0$, $F(x_0) = 0$, and $h(x_0) \ne 0$. -/
theorem IsPClosed.exists_mvPolynomial_eval_eq_zero_of_powerSeries_ne_zero {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] (hK : IsPClosed p K) {F h : MvPolynomial (Fin 2) K}
    (h0 : MvPolynomial.eval 0 F = 0) (h1 : MvPolynomial.eval 0 (MvPolynomial.pderiv 1 F) ≠ 0)
    {ζ : PowerSeries K} (hζ0 : PowerSeries.constantCoeff ζ = 0)
    (hFζ : MvPolynomial.aeval ![PowerSeries.X, ζ] F = 0)
    (hhζ : MvPolynomial.aeval ![PowerSeries.X, ζ] h ≠ 0) :
    ∃ x₀ : Fin 2 → K, x₀ 0 ≠ 0 ∧ MvPolynomial.eval x₀ F = 0 ∧ MvPolynomial.eval x₀ h ≠ 0 := by
  obtain ⟨t₀, z₀, ht₀, hF_ev, hh_ev⟩ := hK.exists_evalEval_eq_zero_of_powerSeries_ne_zero
    ((MvPolynomial.evalEval_zero_zero_equivMvPolynomial_symm F).trans h0)
    (fun hd ↦ h1
      ((MvPolynomial.evalEval_zero_zero_derivative_equivMvPolynomial_symm F).symm.trans hd))
    hζ0 ((MvPolynomial.aevalAeval_equivMvPolynomial_symm ζ F).trans hFζ)
    (fun hh ↦ hhζ ((MvPolynomial.aevalAeval_equivMvPolynomial_symm ζ h).symm.trans hh))
  refine ⟨![t₀, z₀], ht₀, ?_, ?_⟩
  · simpa using (MvPolynomial.evalEval_equivMvPolynomial_symm ![t₀, z₀] F).symm.trans hF_ev
  · exact fun hh0 ↦ hh_ev ((MvPolynomial.evalEval_equivMvPolynomial_symm ![t₀, z₀] h).trans hh0)

private lemma aeval_smoothBranchSeries_ne_zero {K : Type*} [Field K]
    (F : MvPolynomial (Fin 2) K) {h : MvPolynomial (Fin 2) K} (hh0 : MvPolynomial.eval 0 h ≠ 0) :
    MvPolynomial.aeval ![PowerSeries.X,
      smoothBranchSeries ((Bivariate.equivMvPolynomial K).symm F)] h ≠ 0 := fun hh_zero ↦ hh0 <| by
  rw [← MvPolynomial.evalEval_zero_zero_equivMvPolynomial_symm,
    ← constantCoeff_aevalAeval
      (constantCoeff_smoothBranchSeries ((Bivariate.equivMvPolynomial K).symm F)),
    MvPolynomial.aevalAeval_equivMvPolynomial_symm, hh_zero, map_zero]

/-- Over a $p$-closed field $K$ ($p$ prime), if $F, h \in K[X_0, X_1]$ satisfy $F(0) = 0$,
$(\partial_{X_1} F)(0) \ne 0$, and $h(0) \ne 0$, then the set of points $x_0 \in K^2$ satisfying
$F(x_0) = 0$ and $h(x_0) \ne 0$ is infinite. -/
theorem IsPClosed.infinite_mvPolynomial_eval_eq_zero_of_eval_ne_zero {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] (hK : IsPClosed p K) {F h : MvPolynomial (Fin 2) K}
    (h0 : MvPolynomial.eval 0 F = 0) (h1 : MvPolynomial.eval 0 (MvPolynomial.pderiv 1 F) ≠ 0)
    (hh0 : MvPolynomial.eval 0 h ≠ 0) :
    {x₀ : Fin 2 → K | MvPolynomial.eval x₀ F = 0 ∧ MvPolynomial.eval x₀ h ≠ 0}.Infinite :=
  hK.infinite_mvPolynomial_eval_eq_zero_of_powerSeries_ne_zero h0 h1
    (constantCoeff_smoothBranchSeries _) (MvPolynomial.aeval_smoothBranchSeries h0 h1)
    (aeval_smoothBranchSeries_ne_zero F hh0)

/-- Over a $p$-closed field $K$ ($p$ prime), if $F, h \in K[X_0, X_1]$ satisfy $F(0) = 0$,
$(\partial_{X_1} F)(0) \ne 0$, and $h(0) \ne 0$, then there exists $x_0 \in K^2$ with
$x_0(0) \ne 0$, $F(x_0) = 0$, and $h(x_0) \ne 0$. -/
theorem IsPClosed.exists_mvPolynomial_eval_eq_zero_of_eval_ne_zero {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] (hK : IsPClosed p K) {F h : MvPolynomial (Fin 2) K}
    (h0 : MvPolynomial.eval 0 F = 0) (h1 : MvPolynomial.eval 0 (MvPolynomial.pderiv 1 F) ≠ 0)
    (hh0 : MvPolynomial.eval 0 h ≠ 0) :
    ∃ x₀ : Fin 2 → K, x₀ 0 ≠ 0 ∧ MvPolynomial.eval x₀ F = 0 ∧ MvPolynomial.eval x₀ h ≠ 0 :=
  hK.exists_mvPolynomial_eval_eq_zero_of_powerSeries_ne_zero h0 h1
    (constantCoeff_smoothBranchSeries _) (MvPolynomial.aeval_smoothBranchSeries h0 h1)
    (aeval_smoothBranchSeries_ne_zero F hh0)

end Field

end SmoothPlaneCurveSpecialization
