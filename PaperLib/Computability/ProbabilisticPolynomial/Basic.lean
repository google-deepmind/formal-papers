module

public import PaperLib.Computability.Circuit.Monotone
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Polynomials over the Boolean Hypercube

This file develops basic theory for representing and approximating Boolean functions by
multivariate polynomials and probabilistic polynomials over the `{0, 1}` Boolean hypercube.
It includes multilinearization of polynomials on `{0, 1}^n`, closure properties of
probabilistic polynomials under ring homomorphisms, negation, and conjunction, an exact
degree lower bound for majority over characteristic zero rings, and a degree-2 exact
representation of 3-bit majority over `ZMod 2`.

## References

* M. Minsky and S. Papert, *Perceptrons: An Introduction to Computational Geometry* (1969).
* A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*, Mathematical Notes of the Academy of Sciences of the USSR 41 (1987), 333–338.
* R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit complexity*,
  Proceedings of the 19th Annual ACM Symposium on Theory of Computing (1987), 77–82.
* N. Nisan and M. Szegedy, *On the degree of Boolean functions as real polynomials*,
  Computational Complexity 4 (1994), 301–313.
* S. Jukna, *Boolean Function Complexity: Advances and Frontiers* (2012).
-/

@[expose] public section

namespace Computability

open scoped BigOperators ENNReal

section BoolBitAndHypercube

/-- Embed a Boolean value `b` into a type with `0` and `1` as `1` for `true` and `0` for
`false`. -/
def boolBit (R : Type*) [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

lemma boolBit_def (R : Type*) [Zero R] [One R] (b : Bool) :
    boolBit R b = if b then 1 else 0 := rfl

@[simp, grind =]
lemma boolBit_false (R : Type*) [Zero R] [One R] : boolBit R false = 0 := by
  simp [boolBit]

@[simp, grind =]
lemma boolBit_true (R : Type*) [Zero R] [One R] : boolBit R true = 1 := by
  simp [boolBit]

@[simp, grind =]
lemma boolBit_and (R : Type*) [MulZeroOneClass R] (a b : Bool) :
    boolBit R (a && b) = boolBit R a * boolBit R b := by
  cases a <;> cases b <;> simp [boolBit]

lemma boolBit_not (R : Type*) [Ring R] (b : Bool) :
    boolBit R (!b) = 1 - boolBit R b := by
  cases b <;> simp [boolBit]

lemma boolBit_bne_of_charTwo (R : Type*) [Semiring R] [CharP R 2] (a b : Bool) :
    boolBit R (bne a b) = boolBit R a + boolBit R b := by
  have h2 : (1 : R) + 1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact CharP.cast_eq_zero R 2
  cases a <;> cases b <;> simp [boolBit, h2]

/-- Map a Boolean hypercube point `x : ι → Bool` to `ι → R` coordinatewise via `boolBit R`. -/
def boolPoint (R : Type*) [Zero R] [One R] {ι : Type*} (x : ι → Bool) : ι → R :=
  fun i ↦ boolBit R (x i)

@[simp, grind =]
lemma boolPoint_apply (R : Type*) [Zero R] [One R] {ι : Type*} (x : ι → Bool) (i : ι) :
    boolPoint R x i = boolBit R (x i) := rfl

/-- Evaluate a multivariate polynomial over `R` at a Boolean hypercube point `x : ι → Bool`. -/
def evalCube {R : Type*} [CommSemiring R] {ι : Type*} (p : MvPolynomial ι R) (x : ι → Bool) : R :=
  MvPolynomial.eval (boolPoint R x) p

@[simp, grind =]
lemma evalCube_zero {R : Type*} [CommSemiring R] {ι : Type*} (x : ι → Bool) :
    evalCube (0 : MvPolynomial ι R) x = 0 := by
  simp only [evalCube, map_zero]

@[simp, grind =]
lemma evalCube_X {R : Type*} [CommSemiring R] {ι : Type*} (i : ι) (x : ι → Bool) :
    evalCube (MvPolynomial.X i : MvPolynomial ι R) x = boolBit R (x i) := by
  simp only [evalCube, MvPolynomial.eval_X, boolPoint]

@[simp, grind =]
lemma evalCube_add {R : Type*} [CommSemiring R] {ι : Type*} (p q : MvPolynomial ι R)
    (x : ι → Bool) : evalCube (p + q) x = evalCube p x + evalCube q x := by
  simp only [evalCube, map_add]

@[simp, grind =]
lemma evalCube_neg {R : Type*} [CommRing R] {ι : Type*} (p : MvPolynomial ι R)
    (x : ι → Bool) : evalCube (-p) x = -evalCube p x := by
  simp only [evalCube, map_neg]

@[simp, grind =]
lemma evalCube_smul {R : Type*} [CommSemiring R] {ι : Type*} (c : R) (p : MvPolynomial ι R)
    (x : ι → Bool) : evalCube (c • p) x = c * evalCube p x := by
  simp only [evalCube, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

@[simp, grind =]
lemma evalCube_natCast {R : Type*} [CommSemiring R] {ι : Type*} (n : ℕ) (x : ι → Bool) :
    evalCube (n : MvPolynomial ι R) x = n := by
  simp only [evalCube, map_natCast]

@[simp, grind =]
lemma evalCube_intCast {R : Type*} [CommRing R] {ι : Type*} (n : ℤ) (x : ι → Bool) :
    evalCube (n : MvPolynomial ι R) x = n := by
  simp only [evalCube, map_intCast]

lemma evalCube_def {R : Type*} [CommSemiring R] {ι : Type*} (p : MvPolynomial ι R)
    (x : ι → Bool) : evalCube p x = MvPolynomial.eval (boolPoint R x) p := rfl

@[simp, grind =]
lemma evalCube_C {R : Type*} [CommSemiring R] {ι : Type*} (c : R) (x : ι → Bool) :
    evalCube (MvPolynomial.C c) x = c := by
  simp [evalCube]

@[simp, grind =]
lemma evalCube_one {R : Type*} [CommSemiring R] {ι : Type*} (x : ι → Bool) :
    evalCube (1 : MvPolynomial ι R) x = 1 := by
  simp [evalCube]

@[simp, grind =]
lemma evalCube_mul {R : Type*} [CommSemiring R] {ι : Type*} (p q : MvPolynomial ι R)
    (x : ι → Bool) : evalCube (p * q) x = evalCube p x * evalCube q x := by
  simp [evalCube]

@[simp, grind =]
lemma evalCube_sub {R : Type*} [CommRing R] {ι : Type*} (p q : MvPolynomial ι R)
    (x : ι → Bool) : evalCube (p - q) x = evalCube p x - evalCube q x := by
  simp [evalCube]

@[simp, grind =]
lemma evalCube_pow {R : Type*} [CommSemiring R] {ι : Type*} (p : MvPolynomial ι R) (k : ℕ)
    (x : ι → Bool) : evalCube (p ^ k) x = evalCube p x ^ k := by
  simp [evalCube]

lemma evalCube_finset_sum {R : Type*} [CommSemiring R] {ι α : Type*} (s : Finset α)
    (f : α → MvPolynomial ι R) (x : ι → Bool) :
    evalCube (∑ a ∈ s, f a) x = ∑ a ∈ s, evalCube (f a) x := by
  simp [evalCube, map_sum]

lemma evalCube_finset_prod {R : Type*} [CommSemiring R] {ι α : Type*} (s : Finset α)
    (f : α → MvPolynomial ι R) (x : ι → Bool) :
    evalCube (∏ a ∈ s, f a) x = ∏ a ∈ s, evalCube (f a) x := by
  simp [evalCube, map_prod]

lemma evalCube_monomial {R : Type*} [CommSemiring R] {ι : Type*} (m : ι →₀ ℕ) (c : R)
    (x : ι → Bool) :
    evalCube (MvPolynomial.monomial m c) x =
      if ∀ i ∈ m.support, x i = true then c else 0 := by
  rw [evalCube, MvPolynomial.eval_monomial]
  split_ifs with h
  · have hprod : (m.prod fun i e ↦ boolPoint R x i ^ e) = 1 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp [boolPoint_apply, h i hi]
    rw [hprod, mul_one]
  · push Not at h
    obtain ⟨i, hi, hxi⟩ := h
    have hxfalse : x i = false := Bool.eq_false_iff.mpr hxi
    have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hprod : (m.prod fun i e ↦ boolPoint R x i ^ e) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hi ?_
      simp [boolPoint_apply, hxfalse, zero_pow hmi]
    rw [hprod, mul_zero]

@[simp, grind =]
lemma evalCube_map {R S : Type*} [CommSemiring R] [CommSemiring S] {ι : Type*}
    (φ : R →+* S) (p : MvPolynomial ι R) (x : ι → Bool) :
    evalCube (MvPolynomial.map φ p) x = φ (evalCube p x) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalCube]
  | add p q hp hq =>
    simp only [evalCube, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    have hpt : boolPoint S x i = φ (boolPoint R x i) := by
      cases x i <;> simp [boolBit]
    simp only [evalCube, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X] at hp ⊢
    rw [hp, hpt]

lemma totalDegree_map_ringHom_le {R S : Type*} [CommSemiring R] [CommSemiring S] {ι : Type*}
    (φ : R →+* S) (p : MvPolynomial ι R) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
  have hm' : m ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    apply hm
    rw [h0, map_zero]
  exact Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ e ↦ e) hm'

end BoolBitAndHypercube

section MultilinearAndSparse

/-- A polynomial has multilinear support if every exponent in every monomial in its support is
at most `1`. -/
def HasMultilinearSupport {R : Type*} [CommSemiring R] {ι : Type*}
    (p : MvPolynomial ι R) : Prop :=
  ∀ m ∈ p.support, ∀ i : ι, m i ≤ 1

lemma hasMultilinearSupport_def {R : Type*} [CommSemiring R] {ι : Type*}
    (p : MvPolynomial ι R) :
    HasMultilinearSupport p = ∀ m ∈ p.support, ∀ i : ι, m i ≤ 1 := rfl

/-- Clamp every coordinate of an exponent vector `m : ι →₀ ℕ` to at most `1`. -/
noncomputable def multilinExp {ι : Type*} (m : ι →₀ ℕ) : ι →₀ ℕ :=
  m.mapRange (fun k ↦ min k 1) rfl

private lemma support_multilinExp {ι : Type*} (m : ι →₀ ℕ) :
    (multilinExp m).support = m.support := by
  ext i
  simp only [Finsupp.mem_support_iff, multilinExp, Finsupp.mapRange_apply]
  omega

/-- Replace each monomial of `p` by its multilinearized counterpart on `{0, 1}^ι`. -/
noncomputable def multilinPoly {R : Type*} [CommSemiring R] {ι : Type*}
    (p : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ m ∈ p.support, MvPolynomial.monomial (multilinExp m) (p.coeff m)

@[simp, grind =]
lemma evalCube_multilinPoly {R : Type*} [CommSemiring R] {ι : Type*}
    (p : MvPolynomial ι R) (x : ι → Bool) :
    evalCube (multilinPoly p) x = evalCube p x := by
  rw [multilinPoly, evalCube_finset_sum]
  conv_rhs => rw [p.as_sum]
  rw [evalCube_finset_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [evalCube_monomial, evalCube_monomial, support_multilinExp]

lemma totalDegree_multilinPoly_le {R : Type*} [CommSemiring R] {ι : Type*}
    (p : MvPolynomial ι R) : (multilinPoly p).totalDegree ≤ p.totalDegree := by
  classical
  apply Finset.sup_le
  intro n hn
  rw [MvPolynomial.mem_support_iff, multilinPoly, MvPolynomial.coeff_sum] at hn
  obtain ⟨m, hm, hcoeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [MvPolynomial.coeff_monomial] at hcoeff
  split_ifs at hcoeff with hnm
  · subst hnm
    have hle : (multilinExp m).sum (fun _ e ↦ e) ≤ m.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum, Finsupp.sum, support_multilinExp]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Nat.min_le_left _ _
    exact hle.trans (Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ e ↦ e) hm)
  · exact False.elim (hcoeff rfl)

lemma hasMultilinearSupport_multilinPoly {R : Type*} [CommSemiring R] {ι : Type*}
    (p : MvPolynomial ι R) : HasMultilinearSupport (multilinPoly p) := by
  classical
  intro n hn i
  rw [MvPolynomial.mem_support_iff, multilinPoly, MvPolynomial.coeff_sum] at hn
  obtain ⟨m, _, hcoeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [MvPolynomial.coeff_monomial] at hcoeff
  split_ifs at hcoeff with hnm
  · subst hnm
    exact Nat.min_le_right _ _
  · exact False.elim (hcoeff rfl)

/-- The indicator exponent vector associated to a finite subset of variables `S : Finset ι`. -/
noncomputable def setMonomial {ι : Type*} (S : Finset ι) : ι →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

lemma setMonomial_def {ι : Type*} (S : Finset ι) :
    setMonomial S = ∑ i ∈ S, Finsupp.single i 1 := rfl

lemma setMonomial_apply {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) :
    setMonomial S i = if i ∈ S then 1 else 0 := by
  induction S using Finset.induction with
  | empty => simp [setMonomial]
  | @insert a s ha ih =>
    rw [setMonomial, Finset.sum_insert ha, add_apply, Finsupp.single_apply,
      ← setMonomial, ih]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia]

@[simp, grind =]
lemma support_setMonomial {ι : Type*} (S : Finset ι) :
    (setMonomial S).support = S := by
  classical
  ext i
  simp only [Finsupp.mem_support_iff, setMonomial_apply]
  split_ifs <;> simp_all

lemma sum_setMonomial {ι : Type*} (S : Finset ι) :
    (setMonomial S).sum (fun _ ↦ id) = S.card := by
  classical
  rw [Finsupp.sum, support_setMonomial]
  calc
    ∑ i ∈ S, id (setMonomial S i) = ∑ _i ∈ S, 1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [setMonomial_apply, hi]
    _ = S.card := by simp

/-- Convert a finitely supported map on variable subsets to a multilinear polynomial. -/
noncomputable def sparseToMvPoly {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι →₀ R) : MvPolynomial ι R :=
  s.sum fun S c ↦ MvPolynomial.monomial (setMonomial S) c

lemma sparseToMvPoly_def {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι →₀ R) :
    sparseToMvPoly s = s.sum fun S c ↦ MvPolynomial.monomial (setMonomial S) c := rfl

end MultilinearAndSparse

section ProbabilisticPolynomials

/-- The uniform probability mass function on a nonempty finite type `Ω`. -/
noncomputable def uniformPMF (Ω : Type*) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ : Ω ↦ (Fintype.card Ω : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)])

lemma uniformPMF_apply (Ω : Type*) [Fintype Ω] [Nonempty Ω] (ω : Ω) :
    uniformPMF Ω ω = (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
  simp [uniformPMF]

/-- The pushforward of the uniform distribution on `Ω` along `P : Ω → α`. -/
noncomputable def uniformSamplePMF {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → α) : PMF α := (uniformPMF Ω).map P

lemma uniformSamplePMF_def {Ω α : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → α) :
    uniformSamplePMF P = (uniformPMF Ω).map P := rfl

/-- A distribution `D` of polynomials over `R` computes `f` as a `(d, ε)`-probabilistic
polynomial if every polynomial in `D.support` has total degree at most `d` and on every
Boolean input `x` the error probability is at most `ε`. -/
def IsProbabilisticPoly {ι R : Type*} [CommSemiring R]
    (D : PMF (MvPolynomial ι R)) (f : (ι → Bool) → Bool) (d : ℕ) (ε : ℝ) : Prop :=
  (∀ p ∈ D.support, p.totalDegree ≤ d) ∧
    ∀ x : ι → Bool,
      (D.toOuterMeasure {p | evalCube p x ≠ boolBit R (f x)}).toReal ≤ ε

private lemma toOuterMeasure_le_one {α : Type*} (D : PMF α) (s : Set α) :
    D.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← D.tsum_coe]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ s <;> simp [Set.indicator, ha]

private lemma toOuterMeasure_ne_top {α : Type*} (D : PMF α) (s : Set α) :
    D.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one D s)

lemma isProbabilisticPoly_uniformSamplePMF_iff {Ω ι R : Type*} [Fintype Ω] [Nonempty Ω]
    [CommSemiring R] [DecidableEq R] (P : Ω → MvPolynomial ι R)
    (f : (ι → Bool) → Bool) (d : ℕ) (ε : ℝ) :
    IsProbabilisticPoly (uniformSamplePMF P) f d ε ↔
      (∀ ω : Ω, (P ω).totalDegree ≤ d) ∧
        ∀ x : ι → Bool,
          ((Finset.univ.filter (fun ω : Ω ↦ evalCube (P ω) x ≠ boolBit R (f x))).card : ℝ) ≤
            ε * (Fintype.card Ω : ℝ) := by
  have hsupp_u : (uniformPMF Ω).support = Set.univ := by
    ext ω
    simp only [PMF.mem_support_iff, uniformPMF_apply, Set.mem_univ, iff_true, ne_eq,
      ENNReal.inv_eq_zero]
    exact ENNReal.natCast_ne_top _
  have hsupp : (uniformSamplePMF P).support = Set.range P := by
    rw [uniformSamplePMF, PMF.support_map, hsupp_u, Set.image_univ]
  have hdeg : (∀ p ∈ (uniformSamplePMF P).support, p.totalDegree ≤ d) ↔
      ∀ ω : Ω, (P ω).totalDegree ≤ d := by
    rw [hsupp]
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  have herr : (∀ x : ι → Bool,
        ((uniformSamplePMF P).toOuterMeasure {p | evalCube p x ≠ boolBit R (f x)}).toReal ≤ ε) ↔
      ∀ x : ι → Bool,
        ((Finset.univ.filter (fun ω : Ω ↦ evalCube (P ω) x ≠ boolBit R (f x))).card : ℝ) ≤
          ε * (Fintype.card Ω : ℝ) := by
    refine forall_congr' fun x ↦ ?_
    rw [uniformSamplePMF, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype]
    have hsum : (∑ ω : Ω, (P ⁻¹' {p | evalCube p x ≠ boolBit R (f x)}).indicator
          (uniformPMF Ω) ω) =
        ((Finset.univ.filter (fun ω : Ω ↦ evalCube (P ω) x ≠ boolBit R (f x))).card : ℝ≥0∞) *
          (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
      calc
        (∑ ω : Ω, (P ⁻¹' {p | evalCube p x ≠ boolBit R (f x)}).indicator (uniformPMF Ω) ω) =
            ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ evalCube (P ω) x ≠ boolBit R (f x)),
              (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hω : evalCube (P ω) x ≠ boolBit R (f x)
          · simp [Set.indicator, hω, uniformPMF_apply]
          · simp [Set.indicator, hω]
        _ = ((Finset.univ.filter (fun ω : Ω ↦
              evalCube (P ω) x ≠ boolBit R (f x))).card : ℝ≥0∞) *
              (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← div_eq_mul_inv]
    have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    exact div_le_iff₀ hpos
  exact and_congr hdeg herr

lemma IsProbabilisticPoly.mono {ι R : Type*} [CommSemiring R]
    {D : PMF (MvPolynomial ι R)} {f : (ι → Bool) → Bool} {d₁ d₂ : ℕ} {ε₁ ε₂ : ℝ}
    (h : IsProbabilisticPoly D f d₁ ε₁) (hd : d₁ ≤ d₂) (hε : ε₁ ≤ ε₂) :
    IsProbabilisticPoly D f d₂ ε₂ := by
  refine ⟨fun p hp ↦ (h.1 p hp).trans hd, fun x ↦ ?_⟩
  have hx := h.2 x
  linarith

lemma IsProbabilisticPoly.multilin {ι R : Type*} [CommSemiring R]
    {D : PMF (MvPolynomial ι R)} {f : (ι → Bool) → Bool} {d : ℕ} {ε : ℝ}
    (h : IsProbabilisticPoly D f d ε) :
    IsProbabilisticPoly (D.map multilinPoly) f d ε ∧
      ∀ q ∈ (D.map multilinPoly).support, HasMultilinearSupport q := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q hq
    rw [PMF.support_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (totalDegree_multilinPoly_le p).trans (h.1 p hp)
  · intro x
    rw [PMF.toOuterMeasure_map_apply]
    have hset : multilinPoly ⁻¹' {q | evalCube q x ≠ boolBit R (f x)} =
        {p | evalCube p x ≠ boolBit R (f x)} := by
      ext p
      simp [evalCube_multilinPoly]
    rw [hset]
    exact h.2 x
  · intro q hq
    rw [PMF.support_map] at hq
    obtain ⟨p, _, rfl⟩ := hq
    exact hasMultilinearSupport_multilinPoly p

theorem IsProbabilisticPoly.mapRingHom {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {D : PMF (MvPolynomial ι R)} {f : (ι → Bool) → Bool} {d : ℕ} {ε : ℝ}
    (h : IsProbabilisticPoly D f d ε) :
    IsProbabilisticPoly (D.map (MvPolynomial.map φ)) f d ε := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rw [PMF.support_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (totalDegree_map_ringHom_le φ p).trans (h.1 p hp)
  · intro x
    rw [PMF.toOuterMeasure_map_apply]
    have hsub : MvPolynomial.map φ ⁻¹' {q | evalCube q x ≠ boolBit S (f x)} ⊆
        {p | evalCube p x ≠ boolBit R (f x)} := by
      intro p hp heq
      apply hp
      have hbit : boolBit S (f x) = φ (boolBit R (f x)) := by
        cases f x <;> simp [boolBit]
      rw [evalCube_map, hbit, heq]
    have hm := D.toOuterMeasure.mono hsub
    exact (ENNReal.toReal_mono (toOuterMeasure_ne_top D _) hm).trans (h.2 x)

theorem IsProbabilisticPoly.ofInt (R : Type*) [CommRing R] {ι : Type*}
    {D : PMF (MvPolynomial ι ℤ)} {f : (ι → Bool) → Bool} {d : ℕ} {ε : ℝ}
    (h : IsProbabilisticPoly D f d ε) :
    IsProbabilisticPoly (D.map (MvPolynomial.map (Int.castRingHom R))) f d ε :=
  h.mapRingHom (Int.castRingHom R)

theorem IsProbabilisticPoly.compl {ι R : Type*} [CommRing R]
    {D : PMF (MvPolynomial ι R)} {f : (ι → Bool) → Bool} {d : ℕ} {ε : ℝ}
    (h : IsProbabilisticPoly D f d ε) :
    IsProbabilisticPoly (D.map (fun p ↦ 1 - p)) (fun x ↦ !(f x)) d ε := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rw [PMF.support_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hdeg_sub : (1 - p).totalDegree ≤ p.totalDegree :=
      (MvPolynomial.totalDegree_sub 1 p).trans (by simp)
    exact hdeg_sub.trans (h.1 p hp)
  · intro x
    rw [PMF.toOuterMeasure_map_apply]
    have hset : (fun p : MvPolynomial ι R ↦ 1 - p) ⁻¹'
          {q | evalCube q x ≠ boolBit R (!(f x))} =
        {p | evalCube p x ≠ boolBit R (f x)} := by
      ext p
      simp [evalCube_sub, evalCube_one, boolBit_not, sub_right_inj]
    rw [hset]
    exact h.2 x

theorem IsProbabilisticPoly.and_mul {ι R : Type*} [CommSemiring R]
    {D₁ D₂ : PMF (MvPolynomial ι R)} {f₁ f₂ : (ι → Bool) → Bool} {d₁ d₂ : ℕ} {ε₁ ε₂ : ℝ}
    (h₁ : IsProbabilisticPoly D₁ f₁ d₁ ε₁) (h₂ : IsProbabilisticPoly D₂ f₂ d₂ ε₂) :
    IsProbabilisticPoly (D₁.bind fun p₁ ↦ D₂.map fun p₂ ↦ p₁ * p₂)
      (fun x ↦ f₁ x && f₂ x) (d₁ + d₂) (ε₁ + ε₂) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rw [PMF.mem_support_iff, PMF.bind_apply] at hq
    have hex : ∃ p₁, D₁ p₁ * (D₂.map fun p₂ ↦ p₁ * p₂) q ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hq
      simp only [hnone, tsum_zero]
    obtain ⟨p₁, hp₁⟩ := hex
    have hp₁' : p₁ ∈ D₁.support := left_ne_zero_of_mul hp₁
    have hq₂ : q ∈ (D₂.map fun p₂ ↦ p₁ * p₂).support := right_ne_zero_of_mul hp₁
    rw [PMF.support_map] at hq₂
    obtain ⟨p₂, hp₂, rfl⟩ := hq₂
    exact (MvPolynomial.totalDegree_mul p₁ p₂).trans (Nat.add_le_add (h₁.1 p₁ hp₁') (h₂.1 p₂ hp₂))
  · intro x
    let E : Set (MvPolynomial ι R) := {q | evalCube q x ≠ boolBit R (f₁ x && f₂ x)}
    let E₁ : Set (MvPolynomial ι R) := {p₁ | evalCube p₁ x ≠ boolBit R (f₁ x)}
    let E₂ : Set (MvPolynomial ι R) := {p₂ | evalCube p₂ x ≠ boolBit R (f₂ x)}
    have hbind : (D₁.bind fun p₁ ↦ D₂.map fun p₂ ↦ p₁ * p₂).toOuterMeasure E =
        ∑' p₁, D₁ p₁ * D₂.toOuterMeasure ((fun p₂ ↦ p₁ * p₂) ⁻¹' E) := by
      rw [PMF.toOuterMeasure_bind_apply]
      refine tsum_congr fun p₁ ↦ ?_
      rw [PMF.toOuterMeasure_map_apply]
    have hpoint : ∀ p₁, D₁ p₁ * D₂.toOuterMeasure ((fun p₂ ↦ p₁ * p₂) ⁻¹' E) ≤
        E₁.indicator D₁ p₁ + D₁ p₁ * D₂.toOuterMeasure E₂ := by
      intro p₁
      by_cases hp₁ : p₁ ∈ E₁
      · have hle1 : D₂.toOuterMeasure ((fun p₂ ↦ p₁ * p₂) ⁻¹' E) ≤ 1 :=
          toOuterMeasure_le_one D₂ _
        calc
          D₁ p₁ * D₂.toOuterMeasure ((fun p₂ ↦ p₁ * p₂) ⁻¹' E) ≤ D₁ p₁ * 1 := by gcongr
          _ = E₁.indicator D₁ p₁ := by simp [Set.indicator, hp₁]
          _ ≤ E₁.indicator D₁ p₁ + D₁ p₁ * D₂.toOuterMeasure E₂ := le_self_add
      · have hp₁eq : evalCube p₁ x = boolBit R (f₁ x) := by
          simpa [E₁] using hp₁
        have hsub : (fun p₂ ↦ p₁ * p₂) ⁻¹' E ⊆ E₂ := by
          intro p₂ hp₂ heq
          apply hp₂
          rw [evalCube_mul, boolBit_and, hp₁eq, heq]
        have hm := D₂.toOuterMeasure.mono hsub
        calc
          D₁ p₁ * D₂.toOuterMeasure ((fun p₂ ↦ p₁ * p₂) ⁻¹' E) ≤
              D₁ p₁ * D₂.toOuterMeasure E₂ := by gcongr
          _ ≤ E₁.indicator D₁ p₁ + D₁ p₁ * D₂.toOuterMeasure E₂ := le_add_self
    have hmeas : (D₁.bind fun p₁ ↦ D₂.map fun p₂ ↦ p₁ * p₂).toOuterMeasure E ≤
        D₁.toOuterMeasure E₁ + D₂.toOuterMeasure E₂ := by
      rw [hbind]
      calc
        (∑' p₁, D₁ p₁ * D₂.toOuterMeasure ((fun p₂ ↦ p₁ * p₂) ⁻¹' E)) ≤
            ∑' p₁, (E₁.indicator D₁ p₁ + D₁ p₁ * D₂.toOuterMeasure E₂) :=
          tsum_le_tsum hpoint
        _ = (∑' p₁, E₁.indicator D₁ p₁) + ∑' p₁, D₁ p₁ * D₂.toOuterMeasure E₂ :=
          tsum_add
        _ = D₁.toOuterMeasure E₁ + (∑' p₁, D₁ p₁) * D₂.toOuterMeasure E₂ := by
          rw [← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
        _ = D₁.toOuterMeasure E₁ + D₂.toOuterMeasure E₂ := by
          rw [D₁.tsum_coe, one_mul]
    have hne : D₁.toOuterMeasure E₁ + D₂.toOuterMeasure E₂ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top D₁ E₁, toOuterMeasure_ne_top D₂ E₂⟩
    have hreal : ((D₁.bind fun p₁ ↦ D₂.map fun p₂ ↦ p₁ * p₂).toOuterMeasure E).toReal ≤
        (D₁.toOuterMeasure E₁).toReal + (D₂.toOuterMeasure E₂).toReal := by
      calc
        ((D₁.bind fun p₁ ↦ D₂.map fun p₂ ↦ p₁ * p₂).toOuterMeasure E).toReal ≤
            (D₁.toOuterMeasure E₁ + D₂.toOuterMeasure E₂).toReal :=
          ENNReal.toReal_mono hne hmeas
        _ = (D₁.toOuterMeasure E₁).toReal + (D₂.toOuterMeasure E₂).toReal :=
          ENNReal.toReal_add (toOuterMeasure_ne_top D₁ E₁) (toOuterMeasure_ne_top D₂ E₂)
    have hx₁ := h₁.2 x
    have hx₂ := h₂.2 x
    linarith

end ProbabilisticPolynomials

section ExactInterpolationAndLowerBounds

private lemma thresholdFunc_eq_decide {n : ℕ} (k : ℕ) (x : Fin n → Bool) :
    BooleanCircuit.thresholdFunc k x =
      decide (k ≤ (Finset.univ.filter (fun i ↦ x i = true)).card) := by
  unfold BooleanCircuit.thresholdFunc
  rfl

theorem totalDegree_ge_odd_of_evalCube_majority_charZero {R : Type*} [CommRing R] [CharZero R]
    (k : ℕ) {p : MvPolynomial (Fin (2 * k + 1)) R}
    (hp : ∀ x : Fin (2 * k + 1) → Bool,
      evalCube p x = boolBit R (BooleanCircuit.thresholdFunc (k + 1) x)) :
    2 * k + 1 ≤ p.totalDegree := by
  by_contra hlt
  push Not at hlt
  let numFalse (x : Fin (2 * k + 1) → Bool) : ℕ :=
    (Finset.univ.filter (fun i ↦ x i = false)).card
  let S : R := ∑ x : Fin (2 * k + 1) → Bool, ((-1 : ℤ) ^ numFalse x : R) * evalCube p x
  have hS_zero : S = 0 := by
    have hsum : S = ∑ m ∈ p.support,
        ∑ x : Fin (2 * k + 1) → Bool,
          ((-1 : ℤ) ^ numFalse x : R) *
            evalCube (MvPolynomial.monomial m (p.coeff m)) x := by
      dsimp only [S]
      conv_lhs =>
        arg 2; ext x
        rw [p.as_sum, evalCube_finset_sum, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_card : m.support.card < 2 * k + 1 := by
      have h1 : m.support.card ≤ m.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum, Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
        omega
      have h2 : m.sum (fun _ e ↦ e) ≤ p.totalDegree :=
        Finset.le_sup (f := fun s : Fin (2 * k + 1) →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
      omega
    have hne_univ : m.support ≠ Finset.univ := by
      intro heq
      rw [heq, Finset.card_univ, Fintype.card_fin] at hm_card
      omega
    have hex : ∃ i₀ : Fin (2 * k + 1), i₀ ∉ m.support := by
      by_contra hnone
      push Not at hnone
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hnone)
    obtain ⟨i₀, hi₀⟩ := hex
    let flip (x : Fin (2 * k + 1) → Bool) : Fin (2 * k + 1) → Bool :=
      Function.update x i₀ (!(x i₀))
    have hflip_inv : ∀ x, flip (flip x) = x := by
      intro x
      ext i
      by_cases hi : i = i₀
      · subst hi; simp [flip]
      · simp [flip, hi]
    let g (x : Fin (2 * k + 1) → Bool) : R :=
      ((-1 : ℤ) ^ numFalse x : R) * evalCube (MvPolynomial.monomial m (p.coeff m)) x
    have hg_pair : ∀ x, g x + g (flip x) = 0 := by
      intro x
      have heval : evalCube (MvPolynomial.monomial m (p.coeff m)) (flip x) =
          evalCube (MvPolynomial.monomial m (p.coeff m)) x := by
        rw [evalCube_monomial, evalCube_monomial]
        have hiff : (∀ i ∈ m.support, flip x i = true) ↔ ∀ i ∈ m.support, x i = true := by
          refine forall₂_congr fun i hi ↦ ?_
          have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
          simp [flip, hne]
        by_cases h1 : ∀ i ∈ m.support, flip x i = true
        · have h2 : ∀ i ∈ m.support, x i = true := hiff.mp h1
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h2 : ¬ ∀ i ∈ m.support, x i = true := fun h ↦ h1 (hiff.mpr h)
          rw [ite_eq_right h1, ite_eq_right h2]
      have hnf : ((-1 : ℤ) ^ numFalse (flip x) : R) = - ((-1 : ℤ) ^ numFalse x : R) := by
        have hsum_nf : ∀ y : Fin (2 * k + 1) → Bool,
            numFalse y = (if y i₀ = false then 1 else 0) +
              ∑ i ∈ Finset.univ.erase i₀, (if y i = false then 1 else 0) := by
          intro y
          dsimp only [numFalse]
          rw [Finset.card_filter]
          exact (Finset.add_sum_erase Finset.univ (fun i ↦ if y i = false then 1 else 0)
            (Finset.mem_univ i₀)).symm
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (if flip x i = false then 1 else 0) =
            ∑ i ∈ Finset.univ.erase i₀, (if x i = false then 1 else 0) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          simp [flip, hne]
        have h1 : numFalse (flip x) = numFalse x + 1 ∨ numFalse x = numFalse (flip x) + 1 := by
          rw [hsum_nf (flip x), hsum_nf x, hrest]
          cases hx : x i₀ <;> simp [flip, hx] <;> omega
        rcases h1 with h1 | h1
        · rw [h1, pow_succ, Int.cast_neg, Int.cast_one, mul_neg_one]
        · rw [h1, pow_succ, Int.cast_neg, Int.cast_one, mul_neg_one, neg_neg]
      dsimp only [g]
      rw [heval, hnf]
      ring
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin (2 * k + 1) → Bool ↦ x i₀ = true)]
    have hbij : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * k + 1) → Bool ↦ ¬ (x i₀ = true)), g x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * k + 1) → Bool ↦ x i₀ = true), g (flip x) := by
      refine Finset.sum_bij (fun x _ ↦ flip x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        cases h : x i₀ <;> simp_all [flip]
      · intro x₁ _ x₂ _ h
        have := congrArg flip h
        simpa [hflip_inv] using this
      · intro y hy
        refine ⟨flip y, ?_, hflip_inv y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simp [flip, hy]
      · intro x _
        rw [hflip_inv]
    change (∑ x ∈ Finset.univ.filter (fun x ↦ x i₀ = true), g x) +
        (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (x i₀ = true)), g x) = 0
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ ↦ hg_pair x
  let e : (Fin (2 * k + 1) → Bool) ≃ Finset (Fin (2 * k + 1)) :=
    { toFun := fun x ↦ Finset.univ.filter (fun i ↦ x i = true)
      invFun := fun A i ↦ decide (i ∈ A)
      left_inv := fun x ↦ by
        ext i
        cases hx : x i <;> simp [hx]
      right_inv := fun A ↦ by
        ext i
        simp }
  let S_int : ℤ := ∑ j ∈ Finset.range (2 * k + 2),
    if k + 1 ≤ j then (-1 : ℤ) ^ (2 * k + 1 - j) * ((2 * k + 1).choose j : ℤ) else 0
  have hS_int : S = (S_int : R) := by
    have h1 : S = ∑ x : Fin (2 * k + 1) → Bool,
        ((if k + 1 ≤ (e x).card then (-1 : ℤ) ^ (2 * k + 1 - (e x).card) else 0 : ℤ) : R) := by
      dsimp only [S]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hcard : numFalse x + (e x).card = 2 * k + 1 := by
        change (Finset.univ.filter (fun i ↦ x i = false)).card +
            (Finset.univ.filter (fun i ↦ x i = true)).card = 2 * k + 1
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        have hbit : ∀ i : Fin (2 * k + 1),
            (if x i = false then 1 else 0) + (if x i = true then 1 else 0) = 1 := by
          intro i; cases x i <;> rfl
        simp_rw [hbit]
        simp
      have hnf : numFalse x = 2 * k + 1 - (e x).card := by omega
      rw [hp x, thresholdFunc_eq_decide, hnf]
      change ((-1 : ℤ) ^ (2 * k + 1 - (e x).card) : R) *
          boolBit R (decide (k + 1 ≤ (e x).card)) = _
      by_cases hk : k + 1 ≤ (e x).card
      · simp [hk, boolBit]
      · simp [hk, boolBit]
    have h2 : (∑ x : Fin (2 * k + 1) → Bool,
          (if k + 1 ≤ (e x).card then (-1 : ℤ) ^ (2 * k + 1 - (e x).card) else 0)) =
        ∑ A : Finset (Fin (2 * k + 1)),
          (if k + 1 ≤ A.card then (-1 : ℤ) ^ (2 * k + 1 - A.card) else 0) :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have h3 : (∑ A : Finset (Fin (2 * k + 1)),
          (if k + 1 ≤ A.card then (-1 : ℤ) ^ (2 * k + 1 - A.card) else 0)) = S_int := by
      have hmaps : ∀ A ∈ (Finset.univ : Finset (Finset (Fin (2 * k + 1)))),
          A.card ∈ Finset.range (2 * k + 2) := by
        intro A _
        rw [Finset.mem_range]
        have := A.card_le_univ
        rw [Fintype.card_fin] at this
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfib : (Finset.univ.filter (fun A : Finset (Fin (2 * k + 1)) ↦ A.card = j)) =
          Finset.univ.powersetCard j := by
        ext A
        simp [Finset.mem_powersetCard]
      rw [hfib]
      have hconst : ∀ A ∈ (Finset.univ : Finset (Fin (2 * k + 1))).powersetCard j,
          (if k + 1 ≤ A.card then (-1 : ℤ) ^ (2 * k + 1 - A.card) else 0) =
            if k + 1 ≤ j then (-1 : ℤ) ^ (2 * k + 1 - j) else 0 := by
        intro A hA
        rw [(Finset.mem_powersetCard.mp hA).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      split_ifs <;> ring
    rw [h1, ← Int.cast_sum, h2, h3]
  have hS_val : S_int = (-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) := by
    let T (j : ℕ) : ℤ := (-1 : ℤ) ^ (2 * k + 1 - j) * ((2 * k).choose j : ℤ)
    have hsplit : S_int = ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (2 * k + 1 - (k + 1 + i)) * ((2 * k + 1).choose (k + 1 + i) : ℤ) := by
      dsimp only [S_int]
      have h2k : 2 * k + 2 = (k + 1) + (k + 1) := by omega
      rw [h2k, Finset.sum_range_add]
      have hleft : (∑ j ∈ Finset.range (k + 1),
          if k + 1 ≤ j then (-1 : ℤ) ^ (2 * k + 1 - j) * ((2 * k + 1).choose j : ℤ) else 0) =
          0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp [Nat.not_le.mpr hj]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    have htele : ∀ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (2 * k + 1 - (k + 1 + i)) * ((2 * k + 1).choose (k + 1 + i) : ℤ) =
          T (k + i + 1) - T (k + i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hsub : 2 * k + 1 - (k + i) = (2 * k + 1 - (k + i + 1)) + 1 := by omega
      have hch : (2 * k + 1).choose (k + 1 + i) =
          (2 * k).choose (k + i) + (2 * k).choose (k + i + 1) := by
        have hki : k + 1 + i = k + i + 1 := by omega
        rw [hki]
        rfl
      dsimp only [T]
      rw [hsub, pow_succ, mul_neg_one, hch, Nat.cast_add]
      have hki : k + 1 + i = k + i + 1 := by omega
      rw [hki]
      ring
    rw [hsplit, Finset.sum_congr rfl htele]
    have hsum_sub : (∑ i ∈ Finset.range (k + 1), (T (k + i + 1) - T (k + i))) =
        T (k + (k + 1)) - T k :=
      Finset.sum_range_sub (fun i ↦ T (k + i)) (k + 1)
    rw [hsum_sub]
    dsimp only [T]
    have hzero : (2 * k).choose (k + (k + 1)) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    have hksub : 2 * k + 1 - k = k + 1 := by omega
    rw [hzero, Nat.cast_zero, mul_zero, zero_sub, hksub, pow_succ, mul_neg_one]
    ring
  have hne : (S_int : R) ≠ 0 := by
    rw [hS_val, Int.cast_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (by omega))
      (Int.natCast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  exact hne (hS_int.symm.trans hS_zero)

/-- The degree-2 polynomial over `ZMod 2` computing 3-bit majority. -/
noncomputable def majorityThreeZModTwoPoly : MvPolynomial (Fin 3) (ZMod 2) :=
  MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.X 1 * MvPolynomial.X 2

theorem evalCube_majorityThreeZModTwoPoly_and_totalDegree :
    majorityThreeZModTwoPoly.totalDegree ≤ 2 ∧
      ∀ x : Fin 3 → Bool,
        evalCube majorityThreeZModTwoPoly x =
          boolBit (ZMod 2) (BooleanCircuit.thresholdFunc 2 x) := by
  refine ⟨?_, ?_⟩
  · have hdegX : ∀ i : Fin 3,
        (MvPolynomial.X i : MvPolynomial (Fin 3) (ZMod 2)).totalDegree ≤ 1 := by
      intro i
      apply Finset.sup_le
      intro m hm
      rw [show (MvPolynomial.X i : MvPolynomial (Fin 3) (ZMod 2)) =
          MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
        MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with h
      · subst h; simp
      · exact (hm rfl).elim
    have hdeg_mul : ∀ i j : Fin 3,
        (MvPolynomial.X i * MvPolynomial.X j :
          MvPolynomial (Fin 3) (ZMod 2)).totalDegree ≤ 2 := by
      intro i j
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hdegX i) (hdegX j))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hdeg_mul 1 2))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hdeg_mul 0 1) (hdeg_mul 0 2))
  · intro x
    rw [thresholdFunc_eq_decide]
    have hcard : (Finset.univ.filter (fun i : Fin 3 ↦ x i = true)).card =
        (if x 0 = true then 1 else 0) + (if x 1 = true then 1 else 0) +
          (if x 2 = true then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_three]
    rw [hcard]
    simp only [evalCube, majorityThreeZModTwoPoly, map_add, map_mul,
      MvPolynomial.eval_X, boolPoint_apply]
    cases x 0 <;> cases x 1 <;> cases x 2 <;>
      (simp only [boolBit, Bool.false_eq_true, ite_true, ite_false]; decide)

end ExactInterpolationAndLowerBounds

end Computability

end
