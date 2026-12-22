module

public import PaperLib.Probability.LogSobolev.Hypercontractivity
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import PaperLib.Analysis.SpecialFunctions.Mehler
import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Janson Moment Hypercontractivity for Multivariate Gaussian Polynomials

This module establishes Janson's moment equivalence (hypercontractivity) theorem for finite-degree
multivariate polynomials in independent standard normal random variables:

1. **Mehler semigroup action on Hermite polynomials**: `ProbabilityTheory.mehler_aeval_hermite`,
   `ProbabilityTheory.stdGaussianMehler_hermite_inner`, and multivariate tensor Hermite polynomials
   `ProbabilityTheory.mvHermite`, showing
   `stdGaussianMehler t (eval ·.ofLp (mvHermite a)) x = exp (-((∑ i, a i : ℕ) : ℝ) * t) * ...`.
2. **Hermite polynomial chaos decomposition and orthogonality**:
   `ProbabilityTheory.exists_mvHermite_expansion` and
   `ProbabilityTheory.integral_eval_mvHermite_mul_stdGaussian`.
3. **Janson's polynomial moment bound (Theorem 5.10)**: for every `P : MvPolynomial ι ℝ` of total
   degree at most `d` and every `q ≥ 2`,
   $$\left(\mathbb{E}\bigl[|P(Z)|^q\bigr]\right)^{1/q}
     \le (q - 1)^{d/2} \left(\mathbb{E}\bigl[|P(Z)|^2\bigr]\right)^{1/2},$$
   including the quartic specialization (`d = 4`, `(q - 1) ^ 2`), product-Gaussian and `HasLaw`
   forms, and sharpness witnesses under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.mehler_aeval_hermite`, `ProbabilityTheory.stdGaussianMehler_hermite_inner`,
  `ProbabilityTheory.mvHermite`, `ProbabilityTheory.mvHermite_def`,
  `ProbabilityTheory.eval_mvHermite`, `ProbabilityTheory.totalDegree_mvHermite_le`,
  `ProbabilityTheory.exists_mvHermite_expansion`,
  `ProbabilityTheory.stdGaussianMehler_eval_mvHermite`,
  `ProbabilityTheory.integral_eval_mvHermite_mul_stdGaussian`,
  `ProbabilityTheory.eval_mvPolynomial_memLp_stdGaussian`.
* `ProbabilityTheory.hypercontractivity_rpow_le_of_totalDegree_le`,
  `ProbabilityTheory.integral_abs_eval_rpow_le_of_totalDegree_le`,
  `ProbabilityTheory.pi_gaussianReal_hypercontractivity_of_totalDegree_le`,
  `ProbabilityTheory.HasLaw.moment_le_of_totalDegree_le`,
  `ProbabilityTheory.quartic_polynomial_moment_bound`,
  `ProbabilityTheory.exists_polynomialHypercontractivity_sharpness`.

## Source correspondence

* S. Janson (1997), *Gaussian Hilbert Spaces*, Cambridge Tracts in Mathematics 129, Theorem 5.10.

## References

* Sissi Xiaoxiao Wu, Sherry Xue-Ying Ni, Jiaying Li, Anthony Man-Cho So, *Quartic
  Perturbation-based Outage-constrained Robust Design in Two-hop One-way Relay Networks*,
  arXiv:2101.06907 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Polynomial ProbabilityTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

section MehlerHermite

/-- Eigenfunction action of the 1D Mehler semigroup `TauCeti.Probability.mehler t` (`0 ≤ t`) on
probabilists' Hermite polynomials `Polynomial.hermite n`. -/
theorem mehler_aeval_hermite (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    TauCeti.Probability.mehler t (fun y ↦ aeval y (hermite n)) x =
      Real.exp (-(n : ℝ) * t) * aeval x (hermite n) :=
  TauCeti.Probability.mehler_aeval_hermite n ht x

/-- Eigenfunction identity for the multivariate Mehler semigroup `stdGaussianMehler t` (`0 ≤ t`) on
a one-dimensional Hermite polynomial along a unit direction `v : EuclideanSpace ℝ σ` (`‖v‖ = 1`). -/
theorem stdGaussianMehler_hermite_inner {σ : Type*} [Fintype σ]
    {v : EuclideanSpace ℝ σ} (hv : ‖v‖ = 1) (q : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ σ) :
    stdGaussianMehler t (fun z : EuclideanSpace ℝ σ ↦ aeval (inner ℝ v z) (hermite q)) x =
      Real.exp (-(q : ℝ) * t) * aeval (inner ℝ v x) (hermite q) := by
  have hlaw_raw := (isIsonormalProcess_stdGaussian (EuclideanSpace ℝ σ)).hasLaw v
  have hv_nn : ‖v‖₊ ^ 2 = 1 := by
    ext
    simp [hv]
  have hlaw : HasLaw (fun y : EuclideanSpace ℝ σ ↦ inner ℝ v y) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ σ)) := by
    simpa only [stdGaussianLinearObservable_def, hv_nn] using hlaw_raw
  let g : ℝ → ℝ := fun u ↦
    aeval (Real.exp (-t) * inner ℝ v x + Real.sqrt (1 - Real.exp (-2 * t)) * u) (hermite q)
  have hg_cont : Continuous g := by
    have hpoly : Continuous (fun r : ℝ ↦ aeval r (hermite q)) := by
      have heq : (fun r : ℝ ↦ aeval r (hermite q)) =
          fun r : ℝ ↦ ((hermite q).map (Int.castRingHom ℝ)).eval r := by
        ext r
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        rfl
      rw [heq]
      exact ((hermite q).map (Int.castRingHom ℝ)).continuous
    exact hpoly.comp (by fun_prop)
  rw [stdGaussianMehler_def]
  have harg : (fun y : EuclideanSpace ℝ σ ↦
      aeval (inner ℝ v (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y))
        (hermite q)) = fun y ↦ g (inner ℝ v y) := by
    ext y
    simp only [g, inner_add_right, real_inner_smul_right]
  rw [harg,
    ← integral_map hlaw.aemeasurable
      (by rw [hlaw.map_eq]; exact hg_cont.aestronglyMeasurable),
    hlaw.map_eq]
  dsimp only [g]
  rw [← TauCeti.Probability.mehler_def (f := fun u : ℝ ↦ aeval u (hermite q))]
  exact mehler_aeval_hermite q ht (inner ℝ v x)

end MehlerHermite

section MultivariateHermite

variable {ι : Type*} [Fintype ι]

/-- Multivariate tensor Hermite polynomial `∏ i, H_{a i}(X_i)` indexed by `a : ι → ℕ`. -/
def mvHermite (a : ι → ℕ) : MvPolynomial ι ℝ :=
  ∏ i, Polynomial.aeval (MvPolynomial.X i) (Polynomial.hermite (a i))

/-- Definitional unfolding of `mvHermite`. -/
lemma mvHermite_def (a : ι → ℕ) :
    mvHermite a = ∏ i, Polynomial.aeval (MvPolynomial.X i) (Polynomial.hermite (a i)) := by
  rfl

/-- Evaluation of `mvHermite a` at a point `x : ι → ℝ`. -/
@[simp, grind =]
theorem eval_mvHermite (x : ι → ℝ) (a : ι → ℕ) :
    MvPolynomial.eval x (mvHermite a) = ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (a i)) := by
  rw [mvHermite_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · simp

omit [Fintype ι] in
private lemma totalDegree_sum_le {σ α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℝ) :
    (∑ k ∈ s, f k).totalDegree ≤ s.sup fun k ↦ (f k).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

omit [Fintype ι] in
private lemma continuous_eval_pi (P : MvPolynomial ι ℝ) :
    Continuous (fun x : ι → ℝ ↦ MvPolynomial.eval x P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s r =>
    have hfn : (fun x : ι → ℝ ↦ MvPolynomial.eval x (MvPolynomial.monomial s r)) =
        fun x : ι → ℝ ↦ r * ∏ i ∈ s.support, (x i) ^ (s i) := by
      ext x
      simp [MvPolynomial.eval_monomial, Finsupp.prod]
    rw [hfn]
    fun_prop
  | add P Q hP hQ =>
    have hadd : (fun x : ι → ℝ ↦ MvPolynomial.eval x (P + Q)) =
        fun x : ι → ℝ ↦ MvPolynomial.eval x P + MvPolynomial.eval x Q := by
      ext x
      simp [map_add]
    rw [hadd]
    exact hP.add hQ

omit [Fintype ι] in
private lemma totalDegree_aeval_X_le (i : ι) (p : ℤ[X]) :
    (Polynomial.aeval (MvPolynomial.X i) p : MvPolynomial ι ℝ).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Algebra.smul_def, eq_intCast]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hint_deg : ((p.coeff k : ℤ) : MvPolynomial ι ℝ).totalDegree = 0 := by
    rw [← map_intCast (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ)]
    exact MvPolynomial.totalDegree_C _
  rw [hint_deg, zero_add, MvPolynomial.totalDegree_X_pow]
  exact hk_le

/-- Total degree of `mvHermite a` is bounded above by `∑ i, a i`. -/
theorem totalDegree_mvHermite_le (a : ι → ℕ) :
    (mvHermite a).totalDegree ≤ ∑ i, a i := by
  rw [mvHermite_def]
  have hprod : ∀ s : Finset ι,
      (∏ i ∈ s,
          (Polynomial.aeval (MvPolynomial.X i) (Polynomial.hermite (a i)) :
            MvPolynomial ι ℝ)).totalDegree ≤
        ∑ i ∈ s,
          (Polynomial.aeval (MvPolynomial.X i) (Polynomial.hermite (a i)) :
            MvPolynomial ι ℝ).totalDegree := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add le_rfl ih)
  refine (hprod Finset.univ).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact (totalDegree_aeval_X_le i (Polynomial.hermite (a i))).trans_eq
    (Polynomial.natDegree_hermite (n := a i))

private lemma exists_hermite_expansion_int_X_pow (n : ℕ) :
    ∃ c : ℕ → ℤ,
      (Polynomial.X : ℤ[X]) ^ n = ∑ k ∈ Finset.range (n + 1), c k • Polynomial.hermite k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · refine ⟨fun _ ↦ 1, ?_⟩
      simp
    · let q : ℤ[X] := Polynomial.X ^ (m + 1) - Polynomial.hermite (m + 1)
      have hnat_h : (Polynomial.hermite (m + 1)).natDegree = m + 1 :=
        Polynomial.natDegree_hermite
      have hdeg_lt : q.natDegree < m + 1 := by
        have hlc : (Polynomial.X ^ (m + 1) : ℤ[X]).coeff (m + 1) =
            (Polynomial.hermite (m + 1)).coeff (m + 1) := by
          rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_hermite_self]
        have hdeg_q : q.natDegree ≤ m + 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hnat_h.le)
          exact Polynomial.natDegree_X_pow_le (m + 1)
        refine lt_of_le_of_ne hdeg_q fun hEq ↦ ?_
        have hq0 : q ≠ 0 := by
          intro hz
          rw [hz, Polynomial.natDegree_zero] at hEq
          exact Nat.succ_ne_zero m hEq.symm
        have hcoeff_top : q.coeff (m + 1) = 0 := by
          simp [q, hlc]
        have hlead := Polynomial.leadingCoeff_ne_zero.mpr hq0
        rw [Polynomial.leadingCoeff, hEq, hcoeff_top] at hlead
        exact hlead rfl
      have hq_sum : q = ∑ k ∈ Finset.range (m + 1), q.coeff k • Polynomial.X ^ k := by
        calc q = ∑ k ∈ Finset.range (m + 1), Polynomial.monomial k (q.coeff k) :=
              Polynomial.as_sum_range' q (m + 1) hdeg_lt
          _ = ∑ k ∈ Finset.range (m + 1), q.coeff k • Polynomial.X ^ k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
      choose b hb using fun k (hk : k ∈ Finset.range (m + 1)) ↦ ih k (Finset.mem_range.mp hk)
      refine ⟨fun j ↦ if j = m + 1 then 1 else
          ∑ k : ↥(Finset.range (m + 1)), if j ≤
              (k : ℕ) then q.coeff k * b k k.property j else 0, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, one_smul]
      have hsub : (∑ x ∈ Finset.range (m + 1),
          (if x = m + 1 then (1 : ℤ) else
            ∑ k : ↥(Finset.range (m + 1)),
              if x ≤ (k : ℕ) then q.coeff k * b k k.property x else 0) •
            Polynomial.hermite x) = q := by
        have hdrop : (∑ x ∈ Finset.range (m + 1),
            (if x = m + 1 then (1 : ℤ) else
              ∑ k : ↥(Finset.range (m + 1)),
                if x ≤ (k : ℕ) then q.coeff k * b k k.property x else 0) •
              Polynomial.hermite x) =
            ∑ x ∈ Finset.range (m + 1),
              (∑ k : ↥(Finset.range (m + 1)),
                if x ≤ (k : ℕ) then q.coeff k * b k k.property x else 0) •
                Polynomial.hermite x := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ m + 1 := (Finset.mem_range.mp hj).ne
          simp [hne]
        rw [hdrop]
        symm
        calc q = ∑ k ∈ Finset.range (m + 1), q.coeff k • Polynomial.X ^ k := hq_sum
          _ = ∑ k : ↥(Finset.range (m + 1)), q.coeff k • Polynomial.X ^ (k : ℕ) :=
                (Finset.sum_coe_sort (Finset.range (m + 1))
                  (fun k ↦ q.coeff k • Polynomial.X ^ k)).symm
          _ = ∑ k : ↥(Finset.range (m + 1)),
                q.coeff k • ∑ j ∈ Finset.range ((k : ℕ) + 1),
                  b k k.property j • Polynomial.hermite j := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [hb k k.property]
          _ = ∑ k : ↥(Finset.range (m + 1)),
                ∑ j ∈ Finset.range (m + 1),
                  (if j ≤ (k : ℕ) then q.coeff k * b k k.property j else 0) •
                    Polynomial.hermite j := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.smul_sum]
                have hk_sub : Finset.range ((k : ℕ) + 1) ⊆ Finset.range (m + 1) :=
                  Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp k.property))
                rw [← Finset.sum_subset hk_sub]
                · refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hjk : j ≤ (k : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                  simp only [hjk, ↓reduceIte, mul_smul]
                · intro j _ hj_not
                  have hjk : ¬ j ≤ (k : ℕ) := fun h ↦
                    hj_not (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
                  simp [hjk]
          _ = ∑ j ∈ Finset.range (m + 1),
                (∑ k : ↥(Finset.range (m + 1)),
                  if j ≤ (k : ℕ) then q.coeff k * b k k.property j else 0) •
                  Polynomial.hermite j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_smul]
      rw [hsub]
      dsimp only [q]
      abel

private lemma exists_mvHermite_expansion_monomial (s : ι →₀ ℕ) (r : ℝ) :
    ∃ T : Finset (ι → ℕ), ∃ c : (ι → ℕ) → ℝ,
      (∀ a ∈ T, ∑ i, a i ≤ s.sum fun _ n ↦ n) ∧
        MvPolynomial.monomial s r = ∑ a ∈ T, c a • mvHermite a := by
  classical
  have h1d : ∀ i : ι, ∃ ci : ℕ → ℝ,
      (MvPolynomial.X i : MvPolynomial ι ℝ) ^ (s i) =
        ∑ k ∈ Finset.range (s i + 1), ci k • Polynomial.aeval (MvPolynomial.X i) (hermite k) := by
    intro i
    obtain ⟨ci, hci⟩ := exists_hermite_expansion_int_X_pow (s i)
    refine ⟨fun k ↦ (ci k : ℝ), ?_⟩
    have hmap := congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℝ)) hci
    simpa only [map_pow, Polynomial.aeval_X, map_sum, map_zsmul, Int.cast_smul_eq_zsmul] using hmap
  choose ci hci using h1d
  let box : Finset (∀ i : ι, ↥(Finset.range (s i + 1))) :=
    Fintype.piFinset fun i ↦ (Finset.range (s i + 1)).attach
  let toIdx : (∀ i : ι, ↥(Finset.range (s i + 1))) → (ι → ℕ) := fun f i ↦ (f i : ℕ)
  have htoIdx_inj : Function.Injective toIdx := by
    intro f g hfg
    ext i
    exact congrArg (fun φ : ι → ℕ ↦ φ i) hfg
  refine ⟨box.image toIdx, fun a ↦ r * ∏ i, ci i (a i), fun a ha ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp ha with ⟨f, _, rfl⟩
    have hle : ∀ i, toIdx f i ≤ s i := fun i ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (f i).property)
    have hsum_s : (∑ i, s i) = s.sum fun _ n ↦ n := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq hsum_s
  · have hmon : MvPolynomial.monomial s r =
        r • ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι ℝ) ^ (s i) := by
      rw [MvPolynomial.monomial_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq, Finsupp.prod]
      congr 1
      have hsub : ∏ i ∈ s.support, (MvPolynomial.X i : MvPolynomial ι ℝ) ^ (s i) =
          ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι ℝ) ^ (s i) :=
        Finset.prod_subset (Finset.subset_univ s.support) fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
      exact hsub
    rw [hmon]
    calc r • ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι ℝ) ^ (s i)
        = r • ∏ i : ι, ∑ k : ↥(Finset.range (s i + 1)),
            ci i (k : ℕ) • Polynomial.aeval (MvPolynomial.X i) (hermite (k : ℕ)) := by
            congr 1
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [hci i, ← Finset.sum_coe_sort (Finset.range (s i + 1))]
      _ = r • ∑ f ∈ box, ∏ i : ι,
            ci i (toIdx f i) • Polynomial.aeval (MvPolynomial.X i) (hermite (toIdx f i)) := by
            congr 1
            exact Finset.prod_univ_sum (fun i : ι ↦ (Finset.range (s i + 1)).attach)
              (fun i k ↦ ci i (k : ℕ) • Polynomial.aeval (MvPolynomial.X i) (hermite (k : ℕ)))
      _ = ∑ f ∈ box, (r * ∏ i, ci i (toIdx f i)) • mvHermite (toIdx f) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            simp only [Algebra.smul_def, Finset.prod_mul_distrib, mvHermite_def]
            rw [map_mul, map_prod]
            ring
      _ = ∑ a ∈ box.image toIdx, (r * ∏ i, ci i (a i)) • mvHermite a :=
            (Finset.sum_image (f := fun a ↦ (r * ∏ i, ci i (a i)) • mvHermite a)
              (fun f _ g _ h ↦ htoIdx_inj h)).symm

/-- Every multivariate polynomial `P : MvPolynomial ι ℝ` admits a finite expansion into tensor
Hermite polynomials `mvHermite a` of total degree `∑ i, a i ≤ P.totalDegree`. -/
theorem exists_mvHermite_expansion (P : MvPolynomial ι ℝ) :
    ∃ S : Finset (ι → ℕ), ∃ c : (ι → ℕ) → ℝ,
      (∀ a ∈ S, ∑ i, a i ≤ P.totalDegree) ∧ P = ∑ a ∈ S, c a • mvHermite a := by
  classical
  choose T cM hT_deg hM_eq using fun s : ↥P.support ↦
    exists_mvHermite_expansion_monomial (s : ι →₀ ℕ) (P.coeff s)
  let S : Finset (ι → ℕ) := Finset.univ.biUnion T
  refine ⟨S, fun a ↦ ∑ s : ↥P.support, if a ∈ T s then cM s a else 0, fun a ha ↦ ?_, ?_⟩
  · rcases Finset.mem_biUnion.mp ha with ⟨s, _, has⟩
    exact (hT_deg s a has).trans (MvPolynomial.le_totalDegree s.property)
  · conv_lhs => rw [P.as_sum]
    calc ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s)
        = ∑ s : ↥P.support, MvPolynomial.monomial (s : ι →₀ ℕ) (P.coeff s) :=
            (Finset.sum_coe_sort P.support
              (fun s ↦ MvPolynomial.monomial s (P.coeff s))).symm
      _ = ∑ s : ↥P.support, ∑ a ∈ T s, cM s a • mvHermite a :=
            Finset.sum_congr rfl fun s _ ↦ hM_eq s
      _ = ∑ s : ↥P.support, ∑ a ∈ S, (if a ∈ T s then cM s a else 0) • mvHermite a := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem T (Finset.mem_univ s))]
            · refine Finset.sum_congr rfl fun a ha ↦ by simp [ha]
            · intro a _ ha_not; simp [ha_not]
      _ = ∑ a ∈ S, (∑ s : ↥P.support, if a ∈ T s then cM s a else 0) • mvHermite a := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_smul]

/-- Eigenfunction action of `stdGaussianMehler t` (`0 ≤ t`) on `mvHermite a`:
`stdGaussianMehler t (eval ·.ofLp (mvHermite a)) x = exp (-((∑ i, a i : ℕ) : ℝ) * t) * ...`. -/
theorem stdGaussianMehler_eval_mvHermite {t : ℝ} (ht : 0 ≤ t) (a : ι → ℕ)
    (x : EuclideanSpace ℝ ι) :
    stdGaussianMehler t (fun z : EuclideanSpace ℝ ι ↦ MvPolynomial.eval z.ofLp (mvHermite a)) x =
      Real.exp (-((∑ i, a i : ℕ) : ℝ) * t) * MvPolynomial.eval x.ofLp (mvHermite a) := by
  rw [stdGaussianMehler_def, ← map_pi_eq_stdGaussian (ι := ι)]
  have hcont : Continuous (fun y : EuclideanSpace ℝ ι ↦
      MvPolynomial.eval (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y).ofLp
        (mvHermite a)) := by
    have hφ : Continuous (fun y : EuclideanSpace ℝ ι ↦
        (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y).ofLp) := by
      fun_prop
    exact (continuous_eval_pi (mvHermite a)).comp hφ
  rw [integral_map (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable hcont.aestronglyMeasurable]
  have hprod_fn : (fun y : ι → ℝ ↦ MvPolynomial.eval
      (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • WithLp.toLp 2 y).ofLp
      (mvHermite a)) =
      fun y : ι → ℝ ↦ ∏ i : ι, Polynomial.aeval
        (Real.exp (-t) * x.ofLp i + Real.sqrt (1 - Real.exp (-2 * t)) * y i)
        (Polynomial.hermite (a i)) := by
    ext y
    rw [eval_mvHermite]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [hprod_fn, (integral_fintype_prod_eq_prod
    (fun (i : ι) (y : ℝ) ↦ Polynomial.aeval
      (Real.exp (-t) * x.ofLp i + Real.sqrt (1 - Real.exp (-2 * t)) * y)
      (Polynomial.hermite (a i)))
    (μ := fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)))]
  have hfac : ∀ i : ι, (∫ y : ℝ, Polynomial.aeval
      (Real.exp (-t) * x.ofLp i + Real.sqrt (1 - Real.exp (-2 * t)) * y)
      (Polynomial.hermite (a i)) ∂gaussianReal 0 1) =
      Real.exp (-(a i : ℝ) * t) * Polynomial.aeval (x.ofLp i) (Polynomial.hermite (a i)) :=
    fun i ↦ by
      rw [← TauCeti.Probability.mehler_def (f := fun y : ℝ ↦
        Polynomial.aeval y (Polynomial.hermite (a i)))]
      exact mehler_aeval_hermite (a i) ht (x.ofLp i)
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib, ← eval_mvHermite]
  congr 1
  rw [← Real.exp_sum]
  congr 1
  simp only [Nat.cast_sum, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]

/-- Orthogonal `L²(stdGaussian (EuclideanSpace ℝ ι))` pairing of `mvHermite a` and `mvHermite b`:
`∫ x, eval x.ofLp (mvHermite a) * eval x.ofLp (mvHermite b) ∂stdGaussian`
equals `∏ i, (a i)!` if `a = b` and `0` otherwise. -/
theorem integral_eval_mvHermite_mul_stdGaussian (a b : ι → ℕ) :
    ∫ x : EuclideanSpace ℝ ι,
        MvPolynomial.eval x.ofLp (mvHermite a) * MvPolynomial.eval x.ofLp (mvHermite b)
          ∂stdGaussian (EuclideanSpace ℝ ι) =
      if a = b then ∏ i, ((a i).factorial : ℝ) else 0 := by
  classical
  rw [← map_pi_eq_stdGaussian (ι := ι)]
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦
      MvPolynomial.eval x.ofLp (mvHermite a) * MvPolynomial.eval x.ofLp (mvHermite b)) :=
    ((continuous_eval_pi (mvHermite a)).comp (EuclideanSpace.equiv ι ℝ).continuous).mul
      ((continuous_eval_pi (mvHermite b)).comp (EuclideanSpace.equiv ι ℝ).continuous)
  rw [integral_map (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable hcont.aestronglyMeasurable]
  have hprod_fn : (fun x : ι → ℝ ↦
      MvPolynomial.eval (WithLp.toLp 2 x).ofLp (mvHermite a) *
        MvPolynomial.eval (WithLp.toLp 2 x).ofLp (mvHermite b)) =
      fun x : ι → ℝ ↦ ∏ i : ι,
        Polynomial.aeval (x i) (Polynomial.hermite (a i)) *
          Polynomial.aeval (x i) (Polynomial.hermite (b i)) := by
    ext x
    simp only [eval_mvHermite, Finset.prod_mul_distrib]
  rw [hprod_fn, (integral_fintype_prod_eq_prod
    (fun (i : ι) (y : ℝ) ↦ Polynomial.aeval y (Polynomial.hermite (a i)) *
      Polynomial.aeval y (Polynomial.hermite (b i)))
    (μ := fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)))]
  simp_rw [TauCeti.integral_hermite_mul_hermite_gaussianReal]
  by_cases hab : a = b
  · subst hab
    simp
  · have hne : ∃ i : ι, a i ≠ b i := by
      by_contra h
      push Not at h
      exact hab (funext h)
    rcases hne with ⟨i₀, hi₀⟩
    have hzero : (∏ i : ι, if a i = b i then ((b i).factorial : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simpa [hab] using hzero

end MultivariateHermite

section JansonHypercontractivity

variable {ι : Type*} [Fintype ι]

private lemma memLp_eval_pow_pi_gaussianReal (i : ι) (n : ℕ) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    MemLp (fun x : ι → ℝ ↦ x i ^ n) r
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using memLp_const (1 : ℝ)
  have h1d : MemLp (fun y : ℝ ↦ y ^ n) r (gaussianReal 0 1) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · exact memLp_zero_iff.mpr ⟨by fun_prop, measure_lt_top _ _⟩
    have hdiv := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) ((n : ℝ≥0∞) * r)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hr)).norm_rpow_div
      (q := (n : ℝ≥0∞)) (Or.inr (Nat.cast_ne_zero.mpr hn)) (ENNReal.natCast_ne_top n)
    have hexp : ((n : ℝ≥0∞) * r) / (n : ℝ≥0∞) = r := by
      rw [mul_comm, mul_div_assoc, ENNReal.div_self (Nat.cast_ne_zero.mpr hn)
        (ENNReal.natCast_ne_top n), mul_one]
    rw [hexp, ENNReal.toReal_natCast] at hdiv
    exact hdiv.congr_norm (by fun_prop) (Filter.Eventually.of_forall fun y ↦ by simp)
  exact h1d.comp_measurePreserving (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) i)

/-- Every multivariate polynomial evaluation `x ↦ MvPolynomial.eval x.ofLp P` belongs to
`L^r(stdGaussian (EuclideanSpace ℝ ι))` for every finite exponent `r ≠ ∞`. -/
theorem eval_mvPolynomial_memLp_stdGaussian (P : MvPolynomial ι ℝ) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp P) r
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hpi : MemLp (fun x : ι → ℝ ↦ MvPolynomial.eval x P) r
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    induction P using MvPolynomial.induction_on' with
    | monomial s c =>
      rw [show (fun x : ι → ℝ ↦ MvPolynomial.eval x (MvPolynomial.monomial s c)) =
          fun x ↦ c * ∏ i ∈ s.support, x i ^ s i by
        ext x; rw [MvPolynomial.eval_monomial, Finsupp.prod]]
      rcases eq_or_ne s.support.card 0 with hcard | hcard
      · simp [Finset.card_eq_zero.mp hcard, memLp_const]
      · have hmem := MeasureTheory.MemLp.fun_prod (s := s.support)
          (f := fun i (x : ι → ℝ) ↦ x i ^ s i) (p := fun _ ↦ (s.support.card : ℝ≥0∞) * r)
          fun i _ ↦ memLp_eval_pow_pi_gaussianReal i (s i)
            (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hr)
        have hexp : (∑ _i ∈ s.support, ((s.support.card : ℝ≥0∞) * r)⁻¹)⁻¹ = r := by
          have hinner : (s.support.card : ℝ≥0∞) * ((s.support.card : ℝ≥0∞) * r)⁻¹ = r⁻¹ := by
            rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hcard))
              (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
              ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard) (ENNReal.natCast_ne_top _),
              one_mul]
          rw [Finset.sum_const, nsmul_eq_mul, hinner, inv_inv]
        exact (hexp ▸ hmem).const_mul c
    | add P Q hP hQ =>
      have hsum : (fun x : ι → ℝ ↦ MvPolynomial.eval x (P + Q)) =
          (fun x ↦ MvPolynomial.eval x P) + fun x ↦ MvPolynomial.eval x Q := by
        ext x; simp
      rw [hsum]; exact hP.add hQ
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp P) :=
    (continuous_eval_pi P).comp (EuclideanSpace.equiv ι ℝ).continuous
  rw [← map_pi_eq_stdGaussian (ι := ι)]
  exact (memLp_map_measure_iff hcont.aestronglyMeasurable
    (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable).mpr hpi

private lemma integrable_eval_mvPolynomial_stdGaussian (P : MvPolynomial ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp P)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
  (eval_mvPolynomial_memLp_stdGaussian P (by simp)).integrable one_le_two

private lemma integrable_eval_shift_stdGaussian (t : ℝ) (P : MvPolynomial ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦
        MvPolynomial.eval (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y).ofLp P)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  let a : ℝ := Real.exp (-t)
  let b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  let Q : MvPolynomial ι ℝ := MvPolynomial.aeval
    (fun i : ι ↦ MvPolynomial.C (a * x.ofLp i) + MvPolynomial.C b * MvPolynomial.X i) P
  have hpt : (fun y : EuclideanSpace ℝ ι ↦
      MvPolynomial.eval (a • x + b • y).ofLp P) =
      fun y : EuclideanSpace ℝ ι ↦ MvPolynomial.eval y.ofLp Q := by
    ext y
    have halg : (MvPolynomial.aeval y.ofLp : MvPolynomial ι ℝ →ₐ[ℝ] ℝ).comp
        (MvPolynomial.aeval (fun i : ι ↦
          MvPolynomial.C (a * x.ofLp i) + MvPolynomial.C b * MvPolynomial.X i)) =
        MvPolynomial.aeval (a • x + b • y).ofLp := by
      ext i
      simp [mul_comm b]
    exact (DFunLike.congr_fun halg P).symm
  rw [hpt]
  exact integrable_eval_mvPolynomial_stdGaussian Q

private lemma stdGaussianMehler_sum_mvHermite {t : ℝ} (ht : 0 ≤ t)
    (S : Finset (ι → ℕ)) (w : (ι → ℕ) → ℝ) (x : EuclideanSpace ℝ ι) :
    stdGaussianMehler t (fun z : EuclideanSpace ℝ ι ↦
        MvPolynomial.eval z.ofLp (∑ a ∈ S, w a • mvHermite a)) x =
      ∑ a ∈ S, w a * Real.exp (-((∑ i, a i : ℕ) : ℝ) * t) *
        MvPolynomial.eval x.ofLp (mvHermite a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hpt : (fun z : EuclideanSpace ℝ ι ↦
        MvPolynomial.eval z.ofLp (∑ b ∈ insert a S, w b • mvHermite b)) =
        fun z : EuclideanSpace ℝ ι ↦
          (w a * MvPolynomial.eval z.ofLp (mvHermite a)) +
            MvPolynomial.eval z.ofLp (∑ b ∈ S, w b • mvHermite b) := by
      ext z
      rw [Finset.sum_insert ha, map_add]
      simp only [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
    rw [hpt, stdGaussianMehler_add t x
        ((integrable_eval_shift_stdGaussian t (mvHermite a) x).const_mul (w a))
        (integrable_eval_shift_stdGaussian t (∑ b ∈ S, w b • mvHermite b) x),
      stdGaussianMehler_const_mul, stdGaussianMehler_eval_mvHermite ht a x, ih,
      Finset.sum_insert ha]
    ring

private lemma integral_sq_sum_mvHermite (S : Finset (ι → ℕ)) (w : (ι → ℕ) → ℝ) :
    ∫ x : EuclideanSpace ℝ ι,
        |MvPolynomial.eval x.ofLp (∑ a ∈ S, w a • mvHermite a)| ^ 2
          ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∑ a ∈ S, w a ^ 2 * ∏ i, ((a i).factorial : ℝ) := by
  classical
  let P : MvPolynomial ι ℝ := ∑ a ∈ S, w a • mvHermite a
  have hsq_pt : (fun x : EuclideanSpace ℝ ι ↦ |MvPolynomial.eval x.ofLp P| ^ 2) =
      fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp (P * P) := by
    ext x
    rw [sq_abs, map_mul, sq]
  have hexp_pt : (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp (P * P)) =
      fun x : EuclideanSpace ℝ ι ↦ ∑ a ∈ S, ∑ b ∈ S,
        (w a * w b) * (MvPolynomial.eval x.ofLp (mvHermite a) *
          MvPolynomial.eval x.ofLp (mvHermite b)) := by
    ext x
    simp only [P, map_mul, map_sum, MvPolynomial.smul_eval, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hsq_pt, hexp_pt, integral_finsetSum S fun a _ ↦ integrable_finsetSum S fun b _ ↦
    ((integrable_eval_mvPolynomial_stdGaussian (mvHermite a * mvHermite b)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)).const_mul (w a * w b)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [integral_finsetSum S fun b _ ↦
    ((integrable_eval_mvPolynomial_stdGaussian (mvHermite a * mvHermite b)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)).const_mul (w a * w b)]
  have hterm : ∀ b ∈ S, (∫ x : EuclideanSpace ℝ ι,
      (w a * w b) * (MvPolynomial.eval x.ofLp (mvHermite a) *
        MvPolynomial.eval x.ofLp (mvHermite b)) ∂stdGaussian (EuclideanSpace ℝ ι)) =
      if a = b then w a ^ 2 * ∏ i, ((a i).factorial : ℝ) else 0 := fun b _ ↦ by
    rw [integral_const_mul, integral_eval_mvHermite_mul_stdGaussian a b]
    split_ifs with hab
    · subst hab; ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq S a]
  simp [ha]

/-- **Janson's Polynomial Moment Hypercontractivity (Theorem 5.10)** on
`EuclideanSpace ℝ ι`: for every multivariate polynomial `P : MvPolynomial ι ℝ` of total degree at
most `d` and every real exponent `q ≥ 2`,
$$\left(\mathbb{E}\bigl[|P(X)|^q\bigr]\right)^{1/q}
  \le (q - 1)^{d/2} \left(\mathbb{E}\bigl[|P(X)|^2\bigr]\right)^{1/2}.$$ -/
theorem hypercontractivity_rpow_le_of_totalDegree_le {d : ℕ} {P : MvPolynomial ι ℝ}
    (hdeg : P.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    (∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp P| ^ q
        ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (1 / q) ≤
      (q - 1) ^ ((d : ℝ) / 2) *
        (∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp P| ^ 2
          ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hq0 : (2 - 1 : ℝ) ^ ((d : ℝ) / 2) = 1 := by norm_num
    rw [hq0, one_mul]
    simp
  · have hq1_gt : 1 < q - 1 := by linarith
    have hq1_pos : 0 < q - 1 := by linarith
    set t : ℝ := (1 / 2 : ℝ) * Real.log (q - 1)
    have ht : 0 ≤ t := mul_nonneg (by positivity) (Real.log_pos hq1_gt).le
    have hcond : Real.exp (-t) ≤ Real.sqrt ((2 - 1 : ℝ) / (q - 1)) := by
      have hrw : -t = Real.log ((q - 1) ^ (-(1 / 2 : ℝ))) := by
        rw [Real.log_rpow hq1_pos]
        dsimp only [t]
        ring
      rw [hrw, Real.exp_log (Real.rpow_pos_of_pos hq1_pos _), Real.sqrt_div (by positivity),
        show (2 - 1 : ℝ) = 1 by norm_num, Real.sqrt_one, one_div, Real.sqrt_eq_rpow]
      rw [Real.rpow_neg hq1_pos.le]
      norm_num
    obtain ⟨S, c, hS_deg, hP_eq⟩ := exists_mvHermite_expansion P
    let w : (ι → ℕ) → ℝ := fun a ↦ c a * Real.exp (((∑ i, a i : ℕ) : ℝ) * t)
    let Q : MvPolynomial ι ℝ := ∑ a ∈ S, w a • mvHermite a
    have hmehler_Q : ∀ x : EuclideanSpace ℝ ι,
        stdGaussianMehler t (fun z : EuclideanSpace ℝ ι ↦ MvPolynomial.eval z.ofLp Q) x =
          MvPolynomial.eval x.ofLp P := fun x ↦ by
      rw [stdGaussianMehler_sum_mvHermite ht S w x]
      conv_rhs => rw [hP_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
      dsimp only [w]
      have hexp0 : Real.exp (((∑ i, a i : ℕ) : ℝ) * t) *
          Real.exp (-((∑ i, a i : ℕ) : ℝ) * t) = 1 := by
        rw [← Real.exp_add, show ((∑ i, a i : ℕ) : ℝ) * t +
          -((∑ i, a i : ℕ) : ℝ) * t = 0 by ring, Real.exp_zero]
      calc c a * Real.exp (((∑ i, a i : ℕ) : ℝ) * t) *
            Real.exp (-((∑ i, a i : ℕ) : ℝ) * t) * MvPolynomial.eval x.ofLp (mvHermite a)
          = c a * (Real.exp (((∑ i, a i : ℕ) : ℝ) * t) *
              Real.exp (-((∑ i, a i : ℕ) : ℝ) * t)) * MvPolynomial.eval x.ofLp (mvHermite a) := by
              ring
        _ = c a * MvPolynomial.eval x.ofLp (mvHermite a) := by rw [hexp0, mul_one]
    have hhyper := hypercontractivity_stdGaussian_mvPolynomial (σ := ι)
      one_lt_two hq ht hcond Q
    have hLHS_eq : (∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp P| ^ q
        ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (1 / q) =
        (∫ x : EuclideanSpace ℝ ι,
          |stdGaussianMehler t (fun z : EuclideanSpace ℝ ι ↦ MvPolynomial.eval z.ofLp Q) x| ^ q
            ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (1 / q) := by
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [hmehler_Q x]
    have hQ_l2_le : (∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp Q| ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
        (q - 1) ^ d * (∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp P| ^ 2
          ∂stdGaussian (EuclideanSpace ℝ ι)) := by
      rw [integral_sq_sum_mvHermite S w, show P = ∑ a ∈ S, c a • mvHermite a from hP_eq,
        integral_sq_sum_mvHermite S c, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have had : ((∑ i, a i : ℕ) : ℝ) ≤ (d : ℝ) :=
        Nat.cast_le.mpr ((hS_deg a ha).trans hdeg)
      have hexp_le : Real.exp (((∑ i, a i : ℕ) : ℝ) * t) ^ 2 ≤ (q - 1) ^ d := by
        have h2t : Real.exp (((∑ i, a i : ℕ) : ℝ) * t) ^ 2 =
            Real.exp (((∑ i, a i : ℕ) : ℝ) * Real.log (q - 1)) := by
          rw [sq, ← Real.exp_add]
          congr 1
          dsimp only [t]
          ring
        have hqd : (q - 1) ^ d = Real.exp ((d : ℝ) * Real.log (q - 1)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq1_pos]
          ring_nf
        rw [h2t, hqd, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_right had (Real.log_pos hq1_gt).le
      have hfac_nn : 0 ≤ c a ^ 2 * ∏ i, ((a i).factorial : ℝ) := by positivity
      calc w a ^ 2 * ∏ i, ((a i).factorial : ℝ)
          = Real.exp (((∑ i, a i : ℕ) : ℝ) * t) ^ 2 *
              (c a ^ 2 * ∏ i, ((a i).factorial : ℝ)) := by
              dsimp only [w]; ring
        _ ≤ (q - 1) ^ d * (c a ^ 2 * ∏ i, ((a i).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hexp_le hfac_nn
    have hRHS_le : (∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp Q| ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (1 / 2 : ℝ) ≤
        (q - 1) ^ ((d : ℝ) / 2) *
          (∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp P| ^ 2
            ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (1 / 2 : ℝ) := by
      have hP_nn : 0 ≤ ∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp P| ^ 2
          ∂stdGaussian (EuclideanSpace ℝ ι) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hQ_l2_le
        (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (pow_nonneg hq1_pos.le d) hP_nn, ← Real.rpow_natCast (q - 1) d,
        ← Real.rpow_mul hq1_pos.le] at hrpow
      simpa only [mul_one_div] using hrpow
    have hQ_rpow : (∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp Q| ^ (2 : ℝ)
        ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (1 / 2 : ℝ) =
        (∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp Q| ^ 2
          ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (1 / 2 : ℝ) := by
      simp only [Real.rpow_two]
    rw [hQ_rpow] at hhyper
    exact (hLHS_eq.trans_le hhyper).trans hRHS_le

/-- Power form of Janson's polynomial moment inequality: for `P.totalDegree ≤ d` and `2 ≤ q`,
`∫ x, |eval x.ofLp P| ^ q ≤ (q - 1) ^ (q * d / 2) * (∫ x, |eval x.ofLp P| ^ 2) ^ (q / 2)`. -/
theorem integral_abs_eval_rpow_le_of_totalDegree_le {d : ℕ} {P : MvPolynomial ι ℝ}
    (hdeg : P.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    ∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp P| ^ q
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      (q - 1) ^ (q * (d : ℝ) / 2) *
        (∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp P| ^ 2
          ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (q / 2) := by
  have hq0 : 0 < q := by linarith
  have hq1_nn : 0 ≤ q - 1 := by linarith
  have hLHS_nn : 0 ≤ ∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp P| ^ q
      ∂stdGaussian (EuclideanSpace ℝ ι) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  have hL2_nn : 0 ≤ ∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp P| ^ 2
      ∂stdGaussian (EuclideanSpace ℝ ι) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hLHS_nn _)
    (hypercontractivity_rpow_le_of_totalDegree_le hdeg hq) hq0.le
  rw [← Real.rpow_mul hLHS_nn, one_div_mul_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hq1_nn _) (Real.rpow_nonneg hL2_nn _),
    ← Real.rpow_mul hq1_nn, ← Real.rpow_mul hL2_nn] at hpow
  rw [div_mul_eq_mul_div, mul_comm (d : ℝ) q] at hpow
  simpa only [div_mul_eq_mul_div, one_mul] using hpow

/-- Product-Gaussian form of Janson's moment inequality on `(ι → ℝ, γ^ι)` for
`P : MvPolynomial ι ℝ` with `P.totalDegree ≤ d` and `2 ≤ q`. -/
theorem pi_gaussianReal_hypercontractivity_of_totalDegree_le {d : ℕ} {P : MvPolynomial ι ℝ}
    (hdeg : P.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    (∫ x : ι → ℝ, |MvPolynomial.eval x P| ^ q
        ∂Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) ^ (1 / q) ≤
      (q - 1) ^ ((d : ℝ) / 2) *
        (∫ x : ι → ℝ, |MvPolynomial.eval x P| ^ 2
          ∂Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) ^ (1 / 2 : ℝ) := by
  have hmap (r : ℝ) (hr : 0 ≤ r) :
      (∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp P| ^ r
        ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ x : ι → ℝ, |MvPolynomial.eval x P| ^ r
        ∂Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ) := by
    rw [← map_pi_eq_stdGaussian (ι := ι)]
    have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ |MvPolynomial.eval x.ofLp P| ^ r) :=
      ((continuous_eval_pi P).comp (EuclideanSpace.equiv ι ℝ).continuous).abs.rpow_const
        fun _ ↦ Or.inr hr
    exact integral_map (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable hcont.aestronglyMeasurable
  have hq_eq := hmap q (by linarith)
  have h2_eq : (∫ x : EuclideanSpace ℝ ι, |MvPolynomial.eval x.ofLp P| ^ 2
      ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ x : ι → ℝ, |MvPolynomial.eval x P| ^ 2
        ∂Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ) := by
    simpa only [Real.rpow_two] using hmap 2 (by norm_num)
  rw [← hq_eq, ← h2_eq]
  exact hypercontractivity_rpow_le_of_totalDegree_le hdeg hq

/-- `HasLaw` pushforward of Janson's polynomial moment inequality for any standard normal random
vector `Z : Ω → ι → ℝ` on a measure space `(Ω, μ)`. -/
theorem HasLaw.moment_le_of_totalDegree_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ι → ℝ} (hZ : HasLaw Z (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) μ)
    {d : ℕ} {P : MvPolynomial ι ℝ} (hdeg : P.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    (∫ ω, |MvPolynomial.eval (Z ω) P| ^ q ∂μ) ^ (1 / q) ≤
      (q - 1) ^ ((d : ℝ) / 2) * (∫ ω, |MvPolynomial.eval (Z ω) P| ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hmap (r : ℝ) (hr : 0 ≤ r) :
      (∫ ω, |MvPolynomial.eval (Z ω) P| ^ r ∂μ) =
      ∫ x : ι → ℝ, |MvPolynomial.eval x P| ^ r
        ∂Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ) := by
    have hcont : Continuous (fun x : ι → ℝ ↦ |MvPolynomial.eval x P| ^ r) :=
      (continuous_eval_pi P).abs.rpow_const fun _ ↦ Or.inr hr
    rw [← hZ.map_eq, integral_map hZ.aemeasurable hcont.aestronglyMeasurable]
  have hq_eq := hmap q (by linarith)
  have h2_eq : (∫ ω, |MvPolynomial.eval (Z ω) P| ^ 2 ∂μ) =
      ∫ x : ι → ℝ, |MvPolynomial.eval x P| ^ 2
        ∂Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ) := by
    simpa only [Real.rpow_two] using hmap 2 (by norm_num)
  rw [hq_eq, h2_eq]
  exact pi_gaussianReal_hypercontractivity_of_totalDegree_le hdeg hq

/-- **Quartic Gaussian Polynomial Moment Bound**: for any multivariate polynomial `P` of total
degree at most `4` in independent standard normal random variables and any `q ≥ 2`,
$$\left(\mathbb{E}\bigl[|P(Z)|^q\bigr]\right)^{1/q}
  \le (q - 1)^2 \left(\mathbb{E}\bigl[|P(Z)|^2\bigr]\right)^{1/2}.$$ -/
theorem quartic_polynomial_moment_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ι → ℝ} (hZ : HasLaw Z (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) μ)
    {P : MvPolynomial ι ℝ} (hdeg : P.totalDegree ≤ 4) {q : ℝ} (hq : 2 ≤ q) :
    (∫ ω, |MvPolynomial.eval (Z ω) P| ^ q ∂μ) ^ (1 / q) ≤
      (q - 1) ^ 2 * (∫ ω, |MvPolynomial.eval (Z ω) P| ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := hZ.moment_le_of_totalDegree_le hdeg hq
  have hexp : ((4 : ℕ) : ℝ) / 2 = (2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_two] at h
  exact h

/-- Sharpness and base-case witness under standard Lean axioms: for `d = 0` (`P = 1`), equality
holds with `(q - 1) ^ 0 = 1`; for `d = 1` (`P = X 0`) at `q = 4`, `(∫ |x₀|^4)^(1/4) = 3^(1/4)`
while `(4 - 1)^(1/2) * (∫ |x₀|^2)^(1/2) = 3^(1/2)`, witnessing strictness for `q > 2`. -/
theorem exists_polynomialHypercontractivity_sharpness :
    (∀ q : ℝ, 2 ≤ q →
      (∫ x : EuclideanSpace ℝ (Fin 1), |MvPolynomial.eval x.ofLp (1 : MvPolynomial (Fin 1) ℝ)| ^ q
          ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) ^ (1 / q) =
        (q - 1) ^ (((0 : ℕ) : ℝ) / 2) *
          (∫ x : EuclideanSpace ℝ (Fin 1),
            |MvPolynomial.eval x.ofLp (1 : MvPolynomial (Fin 1) ℝ)| ^ 2
              ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) ^ (1 / 2 : ℝ)) ∧
    ((∫ x : EuclideanSpace ℝ (Fin 1),
        |MvPolynomial.eval x.ofLp (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)| ^ (4 : ℝ)
          ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) ^ (1 / 4 : ℝ) <
      (4 - 1 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) *
        (∫ x : EuclideanSpace ℝ (Fin 1),
          |MvPolynomial.eval x.ofLp (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)| ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) ^ (1 / 2 : ℝ)) := by
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · have hq0 : q ≠ 0 := by linarith
    simp
  · have hu2 : ∫ u : ℝ, u ^ 2 ∂gaussianReal 0 1 = 1 := by
      have hid_diff : Differentiable ℝ (fun u : ℝ ↦ u) := differentiable_id
      have hid_deriv : deriv (fun u : ℝ ↦ u) = fun _ : ℝ ↦ 1 := by ext u; simp
      have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
        (fun u : ℝ ↦ u) hid_diff
        (by simpa [sq] using TauCeti.integrable_pow_gaussianReal 0 1 2)
        (by rw [hid_deriv]; exact integrable_const 1)
      rw [hid_deriv] at hibp
      simpa [sq] using hibp
    have hu4 : ∫ u : ℝ, u ^ 4 ∂gaussianReal 0 1 = 3 := by
      have hdiff : Differentiable ℝ (fun u : ℝ ↦ u ^ 3) := by fun_prop
      have hderiv : deriv (fun u : ℝ ↦ u ^ 3) = fun u : ℝ ↦ 3 * u ^ 2 := by
        ext u; simp
      have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
        (fun u : ℝ ↦ u ^ 3) hdiff
        (by
          have heq : (fun u : ℝ ↦ u * u ^ 3) = fun u : ℝ ↦ u ^ 4 := by ext u; ring
          rw [heq]; exact TauCeti.integrable_pow_gaussianReal 0 1 4)
        (by
          rw [hderiv]
          exact (TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul 3)
      rw [hderiv, integral_const_mul, hu2] at hibp
      have heq : (fun u : ℝ ↦ u * u ^ 3) = fun u : ℝ ↦ u ^ 4 := by ext u; ring
      rw [heq] at hibp
      linarith
    have hm4 : (∫ x : EuclideanSpace ℝ (Fin 1),
        |MvPolynomial.eval x.ofLp (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)| ^ (4 : ℝ)
          ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) = 3 := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
          |MvPolynomial.eval x.ofLp (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)| ^ (4 : ℝ)) :=
        ((continuous_eval_pi (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)).comp
          (EuclideanSpace.equiv (Fin 1) ℝ).continuous).abs.rpow_const fun _ ↦ Or.inr (by norm_num)
      have h1 : (∫ x : EuclideanSpace ℝ (Fin 1),
          |MvPolynomial.eval x.ofLp (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)| ^ (4 : ℝ)
            ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) =
          ∫ u : ℝ, u ^ 4 ∂gaussianReal 0 1 := by
        rw [← map_pi_eq_stdGaussian (ι := Fin 1),
          integral_map (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).aemeasurable
            hcont.aestronglyMeasurable]
        have hrew : (fun x : Fin 1 → ℝ ↦
            |MvPolynomial.eval (WithLp.toLp 2 x).ofLp (MvPolynomial.X 0)| ^ (4 : ℝ)) =
            fun x : Fin 1 → ℝ ↦ ∏ i : Fin 1, (x i) ^ 4 := by
          ext x
          have hpow : |x 0| ^ (4 : ℝ) = (x 0) ^ (4 : ℕ) := by
            have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
            rw [h4, Real.rpow_natCast, ← abs_pow]
            exact abs_of_nonneg (even_two.mul_left 2 |>.pow_nonneg _)
          simp only [MvPolynomial.eval_X, hpow, Fin.prod_univ_one]
        rw [hrew, (integral_fintype_prod_eq_prod (fun (_ : Fin 1) (y : ℝ) ↦ y ^ 4)
          (μ := fun _ : Fin 1 ↦ (gaussianReal 0 1 : Measure ℝ)))]
        simp
      exact h1.trans hu4
    have hm2 : (∫ x : EuclideanSpace ℝ (Fin 1),
        |MvPolynomial.eval x.ofLp (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)| ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) = 1 := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
          |MvPolynomial.eval x.ofLp (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)| ^ 2) :=
        ((continuous_eval_pi (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)).comp
          (EuclideanSpace.equiv (Fin 1) ℝ).continuous).abs.pow 2
      have h1 : (∫ x : EuclideanSpace ℝ (Fin 1),
          |MvPolynomial.eval x.ofLp (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)| ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) =
          ∫ u : ℝ, u ^ 2 ∂gaussianReal 0 1 := by
        rw [← map_pi_eq_stdGaussian (ι := Fin 1),
          integral_map (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).aemeasurable
            hcont.aestronglyMeasurable]
        have hrew : (fun x : Fin 1 → ℝ ↦
            |MvPolynomial.eval (WithLp.toLp 2 x).ofLp (MvPolynomial.X 0)| ^ 2) =
            fun x : Fin 1 → ℝ ↦ ∏ i : Fin 1, (x i) ^ 2 := by
          ext x; simp [sq_abs]
        rw [hrew, (integral_fintype_prod_eq_prod (fun (_ : Fin 1) (y : ℝ) ↦ y ^ 2)
          (μ := fun _ : Fin 1 ↦ (gaussianReal 0 1 : Measure ℝ)))]
        simp
      exact h1.trans hu2
    rw [hm4, hm2]
    norm_num

end JansonHypercontractivity

end ProbabilityTheory
