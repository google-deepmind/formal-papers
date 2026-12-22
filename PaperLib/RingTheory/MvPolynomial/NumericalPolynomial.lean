module

public import PaperLib.RingTheory.MvPolynomial.PolyaBasis
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.PiLex
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Multivariate Numerical Polynomials, Shifted Binomial Basis, and Eventually Monotone Polynomials

Develops multivariate numerical polynomials over `ℚ`, the shifted upper-binomial product basis,
coordinatewise degree bounds for iterated forward differences, and asymptotic invariants for
eventually nonnegative, eventually coordinatewise monotone polynomials:

1. **Multivariate numerical polynomials (`MvPolynomial.IsNumericalPoly`)**: eventual
   integrality on `ι → ℤ` (equivalently `ι → ℕ`, or membership in `mvIntValuedInt ι`).
2. **Coordinatewise degree bounds & shifted binomial basis (`MvPolynomial.upperChooseProd`)**:
   triangular Chu–Vandermonde & binomial inversion, forward-difference degree lowering,
   the free `ℤ`-basis `upperChooseIntBasis`, and unique coordinate-degree-bounded `ℤ`-expansions.
3. **Eventually coordinatewise monotone polynomials**: diagonal degree equality, shift-equivalence
   invariance of total degree and top homogeneous component, and `<_π`-maximal shifted-binomial
   leading-term invariance.
4. **Examples and counterexamples** in `MvPolynomial (Fin 2) ℚ`.

## References

* Alexander Levin, *Multivariate Bernstein-type Polynomials of Finitely Generated D-Modules*,
  arXiv:2404.02069 (2024) (source licensed under CC0 1.0).
-/

public section

namespace MvPolynomial

open Finset

/-! ### Multivariate numerical polynomials -/

section NumericalPoly

/-- A polynomial `f : MvPolynomial ι ℚ` is a *numerical polynomial* if there exists `s : ι → ℤ`
such that `f(r) ∈ ℤ` for all `r : ι → ℤ` with `s ≤ r` coordinatewise. -/
def IsNumericalPoly {ι : Type*} (f : MvPolynomial ι ℚ) : Prop :=
  ∃ s : ι → ℤ, ∀ r : ι → ℤ, s ≤ r → eval (Int.cast ∘ r) f ∈ Set.range (Int.cast : ℤ → ℚ)

/-- Definitional unfolding of `MvPolynomial.IsNumericalPoly`. -/
theorem isNumericalPoly_def {ι : Type*} :
    (IsNumericalPoly (ι := ι)) = fun f ↦
      ∃ s : ι → ℤ, ∀ r : ι → ℤ, s ≤ r → eval (Int.cast ∘ r) f ∈ Set.range (Int.cast : ℤ → ℚ) :=
  (rfl)

/-- Membership characterization of `MvPolynomial.IsNumericalPoly`. -/
theorem isNumericalPoly_iff {ι : Type*} {f : MvPolynomial ι ℚ} :
    IsNumericalPoly f ↔
      ∃ s : ι → ℤ, ∀ r : ι → ℤ, s ≤ r → eval (Int.cast ∘ r) f ∈ Set.range (Int.cast : ℤ → ℚ) :=
  (Iff.rfl)

/-- A multivariate rational polynomial is numerical iff it belongs to `mvIntValuedInt ι`. -/
theorem isNumericalPoly_iff_mem_mvIntValuedInt {ι : Type*} {f : MvPolynomial ι ℚ} :
    IsNumericalPoly f ↔ f ∈ mvIntValuedInt ι := by
  constructor
  · rintro ⟨s, hs⟩; let g := taylor (Int.cast ∘ s) f
    have hg : ∀ u : ι → ℕ, eval (fun i ↦ (u i : ℚ)) g ∈ Set.range (Int.cast : ℤ → ℚ) := fun u ↦ by
      rw [eval_taylor, show (fun i ↦ (u i : ℚ)) + Int.cast ∘ s = Int.cast ∘ fun i ↦ s i + u i from
        _root_.funext fun i ↦ by simp [add_comm]]
      exact hs _ fun i ↦ le_add_of_nonneg_right (Int.natCast_nonneg (u i))
    have hshift := taylor_algebraMap_mem_mvIntValued (-s)
      (((mem_mvIntValued_int_tfae ℚ g).out 2 1).mp hg)
    rwa [show algebraMap ℤ ℚ ∘ (-s) = -(Int.cast ∘ s : ι → ℚ) from
      _root_.funext fun i ↦ by simp, taylor_neg_taylor] at hshift
  · exact fun hf ↦ ⟨0, fun r _ ↦ by simpa [Function.comp_def, eq_intCast] using hf r⟩

/-- A multivariate rational polynomial is numerical iff it maps all `ι → ℕ` into `ℤ`. -/
theorem isNumericalPoly_iff_forall_nat {ι : Type*} {f : MvPolynomial ι ℚ} :
    IsNumericalPoly f ↔ ∀ u : ι → ℕ, eval (Nat.cast ∘ u) f ∈ Set.range (Int.cast : ℤ → ℚ) := by
  rw [isNumericalPoly_iff_mem_mvIntValuedInt]
  simpa [Function.comp_def] using (mem_mvIntValued_int_tfae ℚ f).out 1 2

/-- Eventual integrality on `ι → ℕ` suffices for `f : MvPolynomial ι ℚ` to be numerical. -/
theorem isNumericalPoly_of_eventually_nat {ι : Type*} {f : MvPolynomial ι ℚ}
    (hf : ∃ s : ι → ℕ, ∀ r : ι → ℕ, s ≤ r →
      eval (Nat.cast ∘ r) f ∈ Set.range (Int.cast : ℤ → ℚ)) : IsNumericalPoly f := by
  obtain ⟨s, hs⟩ := hf; refine ⟨fun i ↦ (s i : ℤ), fun r hsr ↦ ?_⟩
  let u : ι → ℕ := fun i ↦ s i + (r i - s i).toNat
  rw [show (Int.cast ∘ r : ι → ℚ) = Nat.cast ∘ u from _root_.funext fun i ↦ by
    have hu : (u i : ℤ) = r i := by
      dsimp only [u]; rw [Nat.cast_add, Int.toNat_of_nonneg (sub_nonneg.mpr (hsr i))]
      exact add_sub_cancel _ _
    simp only [Function.comp_apply, ← hu, Int.cast_natCast]]
  exact hs u fun i ↦ Nat.le_add_right (s i) _

/-- The zero polynomial is numerical. -/
theorem isNumericalPoly_zero {ι : Type*} : IsNumericalPoly (0 : MvPolynomial ι ℚ) :=
  isNumericalPoly_iff_mem_mvIntValuedInt.mpr (mvIntValuedInt ι).zero_mem

/-- The unit constant polynomial `1` is numerical. -/
theorem isNumericalPoly_one {ι : Type*} : IsNumericalPoly (1 : MvPolynomial ι ℚ) :=
  isNumericalPoly_iff_mem_mvIntValuedInt.mpr (mvIntValuedInt ι).one_mem

/-- Every integer constant polynomial `C (z : ℚ)` is numerical. -/
theorem isNumericalPoly_C_intCast {ι : Type*} (z : ℤ) :
    IsNumericalPoly (C (z : ℚ) : MvPolynomial ι ℚ) :=
  isNumericalPoly_iff_mem_mvIntValuedInt.mpr (C_algebraMap_mem_mvIntValued z)

/-- Every coordinate indeterminate `X i` is numerical. -/
theorem isNumericalPoly_X {ι : Type*} (i : ι) : IsNumericalPoly (X i : MvPolynomial ι ℚ) :=
  isNumericalPoly_iff_mem_mvIntValuedInt.mpr (X_mem_mvIntValued i)

/-- Sums of numerical polynomials are numerical. -/
theorem IsNumericalPoly.add {ι : Type*} {f g : MvPolynomial ι ℚ} (hf : IsNumericalPoly f)
    (hg : IsNumericalPoly g) : IsNumericalPoly (f + g) :=
  isNumericalPoly_iff_mem_mvIntValuedInt.mpr ((mvIntValuedInt ι).add_mem
    (isNumericalPoly_iff_mem_mvIntValuedInt.mp hf) (isNumericalPoly_iff_mem_mvIntValuedInt.mp hg))

/-- Negations of numerical polynomials are numerical. -/
theorem IsNumericalPoly.neg {ι : Type*} {f : MvPolynomial ι ℚ} (hf : IsNumericalPoly f) :
    IsNumericalPoly (-f) :=
  isNumericalPoly_iff_mem_mvIntValuedInt.mpr
    ((mvIntValuedInt ι).neg_mem (isNumericalPoly_iff_mem_mvIntValuedInt.mp hf))

/-- Differences of numerical polynomials are numerical. -/
theorem IsNumericalPoly.sub {ι : Type*} {f g : MvPolynomial ι ℚ} (hf : IsNumericalPoly f)
    (hg : IsNumericalPoly g) : IsNumericalPoly (f - g) :=
  isNumericalPoly_iff_mem_mvIntValuedInt.mpr ((mvIntValuedInt ι).sub_mem
    (isNumericalPoly_iff_mem_mvIntValuedInt.mp hf) (isNumericalPoly_iff_mem_mvIntValuedInt.mp hg))

/-- Products of numerical polynomials are numerical. -/
theorem IsNumericalPoly.mul {ι : Type*} {f g : MvPolynomial ι ℚ} (hf : IsNumericalPoly f)
    (hg : IsNumericalPoly g) : IsNumericalPoly (f * g) :=
  isNumericalPoly_iff_mem_mvIntValuedInt.mpr ((mvIntValuedInt ι).mul_mem
    (isNumericalPoly_iff_mem_mvIntValuedInt.mp hf) (isNumericalPoly_iff_mem_mvIntValuedInt.mp hg))

/-- Integer scalar multiples of numerical polynomials are numerical. -/
theorem IsNumericalPoly.zsmul {ι : Type*} {f : MvPolynomial ι ℚ} (z : ℤ)
    (hf : IsNumericalPoly f) : IsNumericalPoly (z • f) :=
  isNumericalPoly_iff_mem_mvIntValuedInt.mpr
    ((mvIntValuedInt ι).toSubmodule.smul_mem z (isNumericalPoly_iff_mem_mvIntValuedInt.mp hf))

/-- Every shifted binomial polynomial `Ring.choose (X i + C (k : ℚ)) m` is numerical. -/
theorem isNumericalPoly_ringChoose_X_add {ι : Type*} (i : ι) (k : ℤ) (m : ℕ) :
    IsNumericalPoly (Ring.choose (X i + C (k : ℚ) : MvPolynomial ι ℚ) m) := by
  refine ⟨0, fun r _ ↦ ⟨Ring.choose (r i + k) m, ?_⟩⟩
  rw [Ring.map_choose (eval (Int.cast ∘ r : ι → ℚ)),
    show eval (Int.cast ∘ r : ι → ℚ) (X i + C (k : ℚ)) = ((r i + k : ℤ) : ℚ) by
      simp [Function.comp_def], TauCeti.Ring.choose_intCast]

/-- Every naturally shifted binomial polynomial `Ring.choose (X i + k) m` is numerical. -/
theorem isNumericalPoly_ringChoose_X_add_nat {ι : Type*} (i : ι) (k m : ℕ) :
    IsNumericalPoly (Ring.choose (X i + (k : MvPolynomial ι ℚ)) m) := by
  simpa [Int.cast_natCast, C_eq_natCast] using isNumericalPoly_ringChoose_X_add (ι := ι) i k m

end NumericalPoly

/-! ### Shifted binomial products and univariate binomial inversion -/

section UpperChooseProd

private lemma ringChoose_eq_of_binomialRing {R : Type*} [Ring R] (b₁ b₂ : BinomialRing R)
    (r : R) (n : ℕ) : @Ring.choose R _ _ b₁ r n = @Ring.choose R _ _ b₂ r n := by
  let _ := b₁.toHasUniqueDiv; apply nsmul_right_injective n.factorial_ne_zero; dsimp only
  rw [← @Ring.descPochhammer_eq_factorial_smul_choose R _ _ b₁ _ r n,
    ← @Ring.descPochhammer_eq_factorial_smul_choose R _ _ b₂ _ r n]

/-- The shifted upper-binomial product polynomial indexed by `i : ι →₀ ℕ`, defined as
`i.prod fun j k ↦ Ring.choose (X j + k) k`. -/
noncomputable def upperChooseProd (K : Type*) {ι : Type*} [CommRing K]
    [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) : MvPolynomial ι K :=
  i.prod fun j k ↦ Ring.choose (X j + (k : MvPolynomial ι K)) k

/-- Definitional unfolding of `MvPolynomial.upperChooseProd`. -/
theorem upperChooseProd_def (K : Type*) {ι : Type*} [CommRing K]
    [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) :
    upperChooseProd K i = i.prod fun j k ↦ Ring.choose (X j + (k : MvPolynomial ι K)) k := (rfl)

/-- At the zero multi-index, `upperChooseProd K 0 = 1`. -/
@[simp]
theorem upperChooseProd_zero (K : Type*) {ι : Type*} [CommRing K]
    [BinomialRing (MvPolynomial ι K)] : upperChooseProd K (0 : ι →₀ ℕ) = 1 := by
  rw [upperChooseProd_def, Finsupp.prod_zero_index]

/-- At a single-coordinate multi-index `Finsupp.single j k`,
`upperChooseProd K (Finsupp.single j k) = Ring.choose (X j + k) k`. -/
@[simp]
theorem upperChooseProd_single (K : Type*) {ι : Type*} [CommRing K]
    [BinomialRing (MvPolynomial ι K)] (j : ι) (k : ℕ) :
    upperChooseProd K (Finsupp.single j k) = Ring.choose (X j + (k : MvPolynomial ι K)) k := by
  rw [upperChooseProd_def]; exact Finsupp.prod_single_index (by simp)

/-- Over a finite variable type `ι`, `upperChooseProd K i` factors over `Finset.univ`. -/
theorem upperChooseProd_eq_prod_univ (K : Type*) {ι : Type*} [Fintype ι] [CommRing K]
    [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) :
    upperChooseProd K i = ∏ j : ι, Ring.choose (X j + (i j : MvPolynomial ι K)) (i j) := by
  rw [upperChooseProd_def]; exact Finsupp.prod_fintype _ _ (fun _ ↦ by simp)

/-- Evaluating `upperChooseProd K i` at an integer point `z : ι → ℤ` gives the cast of
`i.prod fun j k ↦ Ring.choose (z j + k) k`. -/
theorem eval_intCast_upperChooseProd (K : Type*) {ι : Type*} [CommRing K] [BinomialRing K]
    [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) (z : ι → ℤ) :
    eval (Int.cast ∘ z) (upperChooseProd K i) =
      ((i.prod fun j k ↦ Ring.choose (z j + (k : ℤ)) k : ℤ) : K) := by
  rw [upperChooseProd_def, Finsupp.prod, Finsupp.prod, map_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Ring.map_choose (eval (Int.cast ∘ z : ι → K)), show eval (Int.cast ∘ z : ι → K)
    (X j + (i j : MvPolynomial ι K)) = ((z j + (i j : ℤ) : ℤ) : K) by simp [Function.comp_def],
    TauCeti.Ring.choose_intCast]

/-- Evaluating `upperChooseProd K i` at a natural-number point `u : ι → ℕ` gives the cast of
`i.prod fun j k ↦ Nat.choose (u j + k) k`. -/
theorem eval_natCast_upperChooseProd (K : Type*) {ι : Type*} [CommRing K] [BinomialRing K]
    [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) (u : ι → ℕ) :
    eval (Nat.cast ∘ u) (upperChooseProd K i) =
      ((i.prod fun j k ↦ Nat.choose (u j + k) k : ℕ) : K) := by
  rw [upperChooseProd_def, Finsupp.prod, Finsupp.prod, map_prod, Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Ring.map_choose (eval (Nat.cast ∘ u : ι → K)), show eval (Nat.cast ∘ u : ι → K)
    (X j + (i j : MvPolynomial ι K)) = ((u j + i j : ℕ) : K) by simp [Function.comp_def],
    Ring.choose_natCast]

/-- Every shifted upper-binomial product `upperChooseProd K i` belongs to `mvIntValued ℤ ι K`. -/
theorem upperChooseProd_mem_mvIntValued_int (K : Type*) {ι : Type*} [CommRing K] [BinomialRing K]
    [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) :
    upperChooseProd K i ∈ mvIntValued ℤ ι K := fun z ↦
  ⟨i.prod fun j k ↦ Ring.choose (z j + (k : ℤ)) k, by
    rw [show (algebraMap ℤ K ∘ z) = (Int.cast ∘ z) from _root_.funext fun j ↦ eq_intCast _ _,
      eq_intCast, ← eval_intCast_upperChooseProd]⟩

/-- Every `upperChooseProd ℚ i` is a numerical polynomial. -/
theorem isNumericalPoly_upperChooseProd {ι : Type*} (i : ι →₀ ℕ) :
    IsNumericalPoly (upperChooseProd ℚ i) :=
  isNumericalPoly_iff_mem_mvIntValuedInt.mpr (upperChooseProd_mem_mvIntValued_int ℚ i)

private lemma descPochhammer_smeval_eq_prod {R : Type*} [CommRing R] (r : R) (k : ℕ) :
    (descPochhammer ℤ k).smeval r = ∏ t ∈ Finset.range k, (r - (t : R)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

private lemma ringChoose_X_add_support_subset {K ι : Type*} [CommRing K]
    [BinomialRing (MvPolynomial ι K)] (j : ι) (c : MvPolynomial ι K) (k : ℕ) :
    (Ring.choose (X j + c) k).support ⊆ ((descPochhammer ℤ k).smeval (X j + c)).support := by
  let _ := BinomialRing.toHasUniqueDiv (R := MvPolynomial ι K)
  intro m hm; rw [mem_support_iff] at hm ⊢; intro h0; apply hm
  apply C_injective ι K; rw [map_zero]
  have h1 : k.factorial • (C ((Ring.choose (X j + c) k).coeff m) : MvPolynomial ι K) =
      C (((descPochhammer ℤ k).smeval (X j + c)).coeff m) := by
    rw [← map_nsmul, ← lcoeff_apply, ← map_nsmul (lcoeff K m),
      ← Ring.descPochhammer_eq_factorial_smul_choose, lcoeff_apply]
  exact nsmul_right_injective k.factorial_ne_zero (by dsimp; rw [h1, h0, map_zero, nsmul_zero])

private lemma degreeOf_descPochhammer_smeval_X_add_le {K ι : Type*} [CommRing K] [DecidableEq ι]
    (j' j : ι) (c : MvPolynomial ι K) (hc : ∀ i, c.degreeOf i = 0) (k : ℕ) :
    ((descPochhammer ℤ k).smeval (X j' + c)).degreeOf j ≤ if j = j' then k else 0 := by
  rw [descPochhammer_smeval_eq_prod]; refine (degreeOf_prod_le _ _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ if j = j' then 1 else 0) fun t _ ↦ ?_).trans (by
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; split_ifs <;> simp)
  refine (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans
    (max_le ?_ (by simp [hc j]))) (by rw [← C_eq_natCast, degreeOf_C]; exact Nat.zero_le _))
  cases subsingleton_or_nontrivial K with
  | inl _ => simp [Subsingleton.elim (X j' : MvPolynomial ι K) 0]
  | inr _ => simp [degreeOf_X]

private lemma degreeOf_finsuppProd_ringChoose_X_add_nat_le {K ι : Type*} [CommRing K]
    [BinomialRing (MvPolynomial ι K)] (i c : ι →₀ ℕ) (j : ι) :
    (i.prod fun x k ↦ Ring.choose (X x + (c x : MvPolynomial ι K)) k).degreeOf j ≤ i j := by
  classical
  rw [Finsupp.prod]; refine (degreeOf_prod_le _ _ _).trans ((Finset.sum_le_sum
    (g := fun x ↦ if j = x then i x else 0) fun x _ ↦ ?_).trans_eq ?_)
  · rw [degreeOf_le_iff]; intro m hm
    exact (monomial_le_degreeOf j (ringChoose_X_add_support_subset x _ (i x) hm)).trans
      (degreeOf_descPochhammer_smeval_X_add_le x j (c x : MvPolynomial ι K)
        (fun r ↦ by rw [← C_eq_natCast, degreeOf_C]) (i x))
  · by_cases hj : j ∈ i.support
    · rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [Ne.symm hxj])
        (fun h ↦ (h hj).elim)]; simp
    · rw [Finsupp.notMem_support_iff.mp hj, Finset.sum_eq_zero]
      exact fun x hx ↦ by simp [show j ≠ x from fun heq ↦ hj (heq ▸ hx)]

/-- The `j`-th coordinate degree of `upperChooseProd K i` is at most `i j`. -/
theorem degreeOf_upperChooseProd_le (K : Type*) {ι : Type*} [CommRing K]
    [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) (j : ι) :
    (upperChooseProd K i).degreeOf j ≤ i j :=
  degreeOf_finsuppProd_ringChoose_X_add_nat_le i i j

/-- The total degree of `upperChooseProd K i` is at most `i.degree`. -/
theorem totalDegree_upperChooseProd_le (K : Type*) {ι : Type*} [CommRing K]
    [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) :
    (upperChooseProd K i).totalDegree ≤ i.degree := by
  rw [upperChooseProd_def, Finsupp.prod, Finsupp.degree_apply]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine Finset.sup_le fun m hm ↦ (le_totalDegree (ringChoose_X_add_support_subset j _ (i j)
    hm)).trans ?_
  rw [descPochhammer_smeval_eq_prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 1) fun t _ ↦
    (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_
      (by rw [← C_eq_natCast, totalDegree_C]; exact Nat.zero_le 1)))
      (by rw [← C_eq_natCast, totalDegree_C]; exact Nat.zero_le 1))).trans_eq (by simp))
  cases subsingleton_or_nontrivial K with
  | inl _ => simp [Subsingleton.elim (X j : MvPolynomial ι K) 0]
  | inr _ => simp

/-- Univariate Chu–Vandermonde expansion of `Ring.choose (r + k) k` in terms of `Ring.choose r l`.
-/
theorem ringChoose_add_natCast_eq_sum {R : Type*} [CommRing R] [BinomialRing R]
    (r : R) (k : ℕ) :
    Ring.choose (r + (k : R)) k =
      ∑ l ∈ Finset.range (k + 1), (Nat.choose k l : ℤ) • Ring.choose r l := by
  rw [Ring.add_choose_eq k (Commute.all r (k : R)), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ Ring.choose r x * Ring.choose (k : R) y)]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Ring.choose_natCast, Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)),
    mul_comm, ← nsmul_eq_mul, natCast_zsmul]

/-- Univariate binomial inversion expressing `Ring.choose r k` as an alternating integral
combination of `Ring.choose (r + l) l` (`0 ≤ l ≤ k`). -/
theorem ringChoose_eq_sum_add_natCast {R : Type*} [CommRing R] [BinomialRing R]
    (r : R) (k : ℕ) :
    Ring.choose r k =
      ∑ l ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ (k - l) * (Nat.choose k l : ℤ)) • Ring.choose (r + (l : R)) l := by
  have h1 : ∑ l ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ (k - l) * (Nat.choose k l : ℤ)) • Ring.choose (r + (l : R)) l =
      ∑ l ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ (k - l) * k.choose l * l.choose m) • Ring.choose r m := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [ringChoose_add_natCast_eq_sum, Finset.smul_sum, ← Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))))
      fun m _ hnm ↦ by rw [Finset.mem_range, not_lt] at hnm
                       rw [Nat.choose_eq_zero_of_lt hnm, Nat.cast_zero, mul_zero, zero_smul]]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [mul_smul, mul_assoc]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ m ∈ Finset.range (k + 1),
      (∑ l ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - l) * k.choose l * l.choose m) =
        if m = k then 1 else 0 := fun m hm ↦ by
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsum : (∑ l ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - l) * k.choose l * l.choose m) =
        (k.choose m : ℤ) * (0 : ℤ) ^ (k - m) := by
      rw [show k + 1 = m + (k - m + 1) by omega, Finset.sum_range_add, Finset.sum_eq_zero
          (fun l hl ↦ by
            rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hl), Nat.cast_zero, mul_zero]),
        zero_add, ← add_neg_cancel (1 : ℤ), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hcm : (k.choose (m + t) : ℤ) * (m + t).choose m = k.choose m * (k - m).choose t := by
        exact_mod_cast by simpa [add_tsub_cancel_left] using Nat.choose_mul (Nat.le_add_right m t)
      rw [mul_assoc, hcm, show k - (m + t) = k - m - t by omega]; simp [mul_comm, mul_assoc]
    rw [hsum]; by_cases hmeq : m = k
    · subst hmeq; simp
    · rw [zero_pow (by omega), mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hmeq]
  rw [Finset.sum_congr rfl fun m hm ↦ by rw [← Finset.sum_smul, h2 m hm]]; simp

private lemma prod_sum_Iic_mul {ι R : Type*} [DecidableEq ι] [CommRing R]
    (i : ι →₀ ℕ) (c : ι → ℕ → ℤ) (f : ι → ℕ → R) (hf0 : ∀ j, f j 0 = 1) :
    (i.prod fun j k ↦ ∑ l ∈ Finset.Iic k, c j l • f j l) =
      ∑ m ∈ Finset.Iic i, (i.prod fun j _ ↦ c j (m j)) • (m.prod fun j l ↦ f j l) := by
  rw [Finsupp.prod, Finset.prod_sum]
  refine Finset.sum_bij (fun p _ ↦ Finsupp.indicator i.support (fun j hj ↦ p j hj))
    (fun p hp ↦ Finset.mem_Iic.mpr fun j ↦ by
      by_cases hj : j ∈ i.support
      · rw [Finsupp.indicator_of_mem hj]; exact Finset.mem_Iic.mp (Finset.mem_pi.mp hp j hj)
      · rw [Finsupp.indicator_of_notMem hj, Finsupp.notMem_support_iff.mp hj])
    (fun _ _ _ _ heq ↦ by
      ext j hj; simpa [Finsupp.indicator_of_mem hj] using congrFun (congrArg DFunLike.coe heq) j)
    (fun m hm ↦ by
      have hm_le := Finset.mem_Iic.mp hm
      refine ⟨fun j _ ↦ m j, Finset.mem_pi.mpr fun j _ ↦ Finset.mem_Iic.mpr (hm_le j), ?_⟩
      ext j; by_cases hj : j ∈ i.support
      · simp [Finsupp.indicator_of_mem hj]
      · simp [Finsupp.indicator_of_notMem hj, Nat.eq_zero_of_le_zero ((hm_le j).trans
          (le_of_eq (Finsupp.notMem_support_iff.mp hj)))])
    (fun p _ ↦ by
      let m := Finsupp.indicator i.support fun j hj ↦ p j hj
      rw [show (∏ x ∈ i.support.attach,
            c x.val (p x.val x.property) • f x.val (p x.val x.property)) =
          ∏ j ∈ i.support, c j (m j) • f j (m j) by
        rw [← Finset.prod_coe_sort i.support]
        exact Finset.prod_congr rfl fun x _ ↦ by simp [m, Finsupp.indicator_of_mem x.property],
        show (∏ j ∈ i.support, c j (m j) • f j (m j)) =
            ((∏ j ∈ i.support, c j (m j) : ℤ) : R) * (∏ j ∈ i.support, f j (m j)) by
          simp only [zsmul_eq_mul, Finset.prod_mul_distrib, Int.cast_prod],
        ← Finsupp.prod_of_support_subset m (Finsupp.support_indicator_subset _ _)
          (fun j l ↦ f j l) (fun j _ ↦ hf0 j), ← zsmul_eq_mul]; rfl)

/-- Triangular Chu–Vandermonde expansion of `upperChooseProd K i` in the standard toral binomial
products `m.prod fun j k ↦ Ring.choose (X j) k` over `m ∈ Finset.Iic i`. -/
theorem upperChooseProd_eq_sum_prodRingChoose (K : Type*) {ι : Type*} [DecidableEq ι]
    [CommRing K] [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) :
    upperChooseProd K i =
      ∑ m ∈ Finset.Iic i,
        (i.prod fun j k ↦ (Nat.choose k (m j) : ℤ)) •
          m.prod fun j k ↦ Ring.choose (X j : MvPolynomial ι K) k := by
  rw [upperChooseProd_def, show (i.prod fun j k ↦ Ring.choose (X j + (k : MvPolynomial ι K)) k) =
      i.prod fun j k ↦ ∑ l ∈ Finset.Iic k,
        (Nat.choose (i j) l : ℤ) • Ring.choose (X j : MvPolynomial ι K) l from
    Finsupp.prod_congr fun j _ ↦ by rw [ringChoose_add_natCast_eq_sum, Nat.range_succ_eq_Iic]]
  exact prod_sum_Iic_mul i (fun j l ↦ (Nat.choose (i j) l : ℤ))
    (fun j l ↦ Ring.choose (X j : MvPolynomial ι K) l) (fun _ ↦ Ring.choose_zero_right _)

/-- Triangular binomial-inversion expansion of `i.prod fun j k ↦ Ring.choose (X j) k` in terms
of `upperChooseProd K m` over `m ∈ Finset.Iic i`. -/
theorem prodRingChoose_eq_sum_upperChooseProd (K : Type*) {ι : Type*} [DecidableEq ι]
    [CommRing K] [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) :
    (i.prod fun j k ↦ Ring.choose (X j : MvPolynomial ι K) k) =
      ∑ m ∈ Finset.Iic i,
        (i.prod fun j k ↦ (-1 : ℤ) ^ (k - m j) * (Nat.choose k (m j) : ℤ)) •
          upperChooseProd K m := by
  rw [show (i.prod fun j k ↦ Ring.choose (X j : MvPolynomial ι K) k) =
      i.prod fun j k ↦ ∑ l ∈ Finset.Iic k,
        ((-1 : ℤ) ^ (i j - l) * (Nat.choose (i j) l : ℤ)) •
          Ring.choose (X j + (l : MvPolynomial ι K)) l from
    Finsupp.prod_congr fun j _ ↦ by rw [ringChoose_eq_sum_add_natCast, Nat.range_succ_eq_Iic]]
  exact prod_sum_Iic_mul i (fun j l ↦ (-1 : ℤ) ^ (i j - l) * (Nat.choose (i j) l : ℤ))
    (fun j l ↦ Ring.choose (X j + (l : MvPolynomial ι K)) l) (fun _ ↦ by simp)

end UpperChooseProd

/-! ### Coordinatewise difference lowering and shifted binomial bases -/

section BasesAndDegree

attribute [local instance] TauCeti.moduleNNRat
attribute [local instance] BinomialRing.toHasUniqueDiv

private lemma upperChooseProd_congr_binomialRing {K ι : Type*} [CommRing K]
    (b₁ b₂ : BinomialRing (MvPolynomial ι K)) (i : ι →₀ ℕ) :
    @upperChooseProd K ι _ b₁ i = @upperChooseProd K ι _ b₂ i := by
  simp only [upperChooseProd_def]
  exact Finsupp.prod_congr fun _ _ ↦ ringChoose_eq_of_binomialRing b₁ b₂ _ _

/-- Differencing along `Pi.single j a` annihilates any polynomial `p` of `j`-degree `0`. -/
theorem fwdDiff_piSingle_eq_zero_of_degreeOf_zero {K ι : Type*} [CommRing K] [DecidableEq ι]
    {j : ι} (a : K) {p : MvPolynomial ι K} (hp : p.degreeOf j = 0) :
    fwdDiff (Pi.single j a) p = 0 :=
  fwdDiff_piSingle_of_notMem_vars a (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hp)

/-- Coordinate forward differences along `Pi.single j a` never increase any coordinate degree. -/
theorem degreeOf_fwdDiff_piSingle_le {K ι : Type*} [CommRing K] [DecidableEq ι]
    (j j' : ι) (a : K) (p : MvPolynomial ι K) :
    (fwdDiff (Pi.single j a) p).degreeOf j' ≤ p.degreeOf j' :=
  (degreeOf_sub_le _ _ _).trans (max_le (degreeOf_taylor_le _ _ _) le_rfl)

/-- Coordinate forward difference along `Pi.single j 1` strictly lowers the `j`-th coordinate
degree by at least `1` (clamped at `0`). -/
theorem degreeOf_fwdDiff_piSingle_one_le {K ι : Type*} [CommRing K] [DecidableEq ι]
    (j : ι) (p : MvPolynomial ι K) :
    (fwdDiff (Pi.single j (1 : K)) p).degreeOf j ≤ p.degreeOf j - 1 := by
  rw [degreeOf_le_iff]; intro m hm; by_contra! hgt
  have hj : j ∉ (hasseDeriv m p).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero]
    exact not_not.mpr (Nat.eq_zero_of_le_zero ((degreeOf_hasseDeriv_le m p j).trans (by omega)))
  have hev : eval (Pi.single j (1 : K)) (hasseDeriv m p) = p.coeff m := by
    rw [eval, eval₂Hom_eq_constantCoeff_of_vars _
        (fun i hi ↦ Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj) _),
      RingHom.id_apply, constantCoeff_eq, hasseDeriv_coeff]
    simp [Finsupp.prod]
  rw [mem_support_iff, fwdDiff_apply, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_taylor,
    hev, sub_self] at hm
  exact hm rfl

/-- Applying `iterCoordFwdDiff ι K m` reduces the `j`-th coordinate degree by at least `m j`. -/
theorem degreeOf_iterCoordFwdDiff_le {K ι : Type*} [CommRing K]
    (m : ι →₀ ℕ) (p : MvPolynomial ι K) (j : ι) :
    (iterCoordFwdDiff ι K m p).degreeOf j ≤ p.degreeOf j - m j := by
  classical
  induction m using Finsupp.induction_linear generalizing p with
  | zero => simp
  | add m₁ m₂ ih₁ ih₂ =>
    rw [iterCoordFwdDiff_add_apply, add_apply]
    exact (ih₁ _).trans ((Nat.sub_le_sub_right (ih₂ p) (m₁ j)).trans (by omega))
  | single i k =>
    rw [iterCoordFwdDiff_single_apply]; induction k generalizing p with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply]; have hih := ih (fwdDiff (Pi.single i (1 : K)) p)
      by_cases hij : i = j
      · subst hij; have := degreeOf_fwdDiff_piSingle_one_le i p; simp at hih ⊢; omega
      · have := degreeOf_fwdDiff_piSingle_le i j (1 : K) p
        simp [Finsupp.single_eq_of_ne (Ne.symm hij)] at hih ⊢; omega

/-- If `p.degreeOf j < m j`, then `iterCoordFwdDiff ι K m p = 0`. -/
theorem iterCoordFwdDiff_eq_zero_of_degreeOf_lt {K ι : Type*} [CommRing K]
    {m : ι →₀ ℕ} {p : MvPolynomial ι K} {j : ι} (hdeg : p.degreeOf j < m j) :
    iterCoordFwdDiff ι K m p = 0 := by
  classical
  rw [show m = Finsupp.single j (m j) + m.erase j from by ext x; by_cases h : x = j <;> simp [h],
    iterCoordFwdDiff_add_apply, iterCoordFwdDiff_single_apply]
  let q := iterCoordFwdDiff ι K (m.erase j) p
  have hqlt : q.degreeOf j < m j :=
    lt_of_le_of_lt ((degreeOf_iterCoordFwdDiff_le (m.erase j) p j).trans (by simp)) hdeg
  have hnext : (fwdDiff (Pi.single j (1 : K)))^[q.degreeOf j + 1] q = 0 := by
    rw [Function.iterate_succ_apply']; refine fwdDiff_piSingle_eq_zero_of_degreeOf_zero (1 : K) ?_
    have h := degreeOf_iterCoordFwdDiff_le (Finsupp.single j (q.degreeOf j)) q j
    rw [iterCoordFwdDiff_single_apply, Finsupp.single_eq_same, Nat.sub_self] at h
    exact Nat.eq_zero_of_le_zero h
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hqlt
  rw [show m j = r + (q.degreeOf j + 1) by omega, Function.iterate_add_apply, hnext,
    Function.iterate_fixed (map_zero _)]

/-- Every multi-index `m` in the support of `(TauCeti.mvBinomialPolynomialBasis K ι).repr p`
satisfies `m j ≤ p.degreeOf j` for every coordinate `j : ι`. -/
theorem le_degreeOf_of_mem_support_mvBinomialPolynomialBasis_repr {K ι : Type*}
    [CommRing K] [Algebra ℚ K] [Nontrivial K] {p : MvPolynomial ι K} {m : ι →₀ ℕ}
    (hm : m ∈ ((TauCeti.mvBinomialPolynomialBasis K ι).repr p).support) (j : ι) :
    m j ≤ p.degreeOf j := by
  by_contra! hlt; refine Finsupp.mem_support_iff.mp hm ?_
  rw [mvBinomialPolynomialBasis_repr_apply, iterCoordFwdDiff_eq_zero_of_degreeOf_lt hlt, map_zero]

private lemma eq_of_le_of_degree_le {ι : Type*} {m₁ m₂ : ι →₀ ℕ}
    (hle : m₁ ≤ m₂) (hdeg : m₂.degree ≤ m₁.degree) : m₁ = m₂ := by
  have hsub : m₁ + (m₂ - m₁) = m₂ := add_tsub_cancel_of_le hle
  have h0 : (m₂ - m₁).degree = 0 := by
    have := congrArg Finsupp.degree hsub; rw [map_add] at this; omega
  rw [← hsub, (Finsupp.degree_eq_zero_iff _).mp h0, add_zero]

private lemma mvBinomialPolynomialBasis_repr_upperChooseProd_aux {K ι : Type*} [CommRing K]
    [Algebra ℚ K] [Nontrivial K] (m m₀ : ι →₀ ℕ) :
    (TauCeti.mvBinomialPolynomialBasis K ι).repr (upperChooseProd K m) m₀ =
      if m₀ ≤ m then (m.prod fun j k ↦ (Nat.choose k (m₀ j) : ℤ) : K) else 0 := by
  classical
  rw [upperChooseProd_eq_sum_prodRingChoose, map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
  have hterm : ∀ r, FunLike.evalAddMonoidHom ((ι →₀ ℕ) →₀ K) m₀
      ((TauCeti.mvBinomialPolynomialBasis K ι).repr
        ((m.prod fun j k ↦ (Nat.choose k (r j) : ℤ)) •
          r.prod fun j k ↦ Ring.choose (X j : MvPolynomial ι K) k)) =
      if r = m₀ then (m.prod fun j k ↦ (Nat.choose k (m₀ j) : ℤ) : K) else 0 := fun r ↦ by
    rw [FunLike.evalAddMonoidHom_apply, ← Int.cast_smul_eq_zsmul K, LinearEquiv.map_smul,
      smul_apply, smul_eq_mul, mvBinomialPolynomialBasis_repr_apply,
      eval_zero_iterCoordFwdDiff_prod_ringChoose_X]
    by_cases h : r = m₀
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]; by_cases hm₀ : m₀ ∈ Finset.Iic m
  · rw [Finset.sum_ite_eq' _ m₀]; simp [hm₀, Finset.mem_Iic.mp hm₀]
  · rw [Finset.sum_ite_eq' _ m₀]; simp [hm₀, Finset.mem_Iic.not.mp hm₀]

private lemma mvBinomialPolynomialBasis_repr_upperChooseProd {K ι : Type*} [CommRing K]
    [Algebra ℚ K] [Nontrivial K] [BinomialRing (MvPolynomial ι K)] (m m₀ : ι →₀ ℕ) :
    (TauCeti.mvBinomialPolynomialBasis K ι).repr (upperChooseProd K m) m₀ =
      if m₀ ≤ m then (m.prod fun j k ↦ (Nat.choose k (m₀ j) : ℤ) : K) else 0 := by
  rw [upperChooseProd_congr_binomialRing _ _ m]
  exact mvBinomialPolynomialBasis_repr_upperChooseProd_aux m m₀

private lemma mvBinomial_repr_eq_of_degree_maximal {K ι : Type*} [CommRing K] [Algebra ℚ K]
    [Nontrivial K] [BinomialRing (MvPolynomial ι K)] {S : Finset (ι →₀ ℕ)} {c : (ι →₀ ℕ) → K}
    {m₀ : ι →₀ ℕ} (hm₀ : m₀ ∈ S) (hmax : ∀ m ∈ S, m ≠ m₀ → ¬ (m₀ ≤ m)) :
    (TauCeti.mvBinomialPolynomialBasis K ι).repr (∑ m ∈ S, c m • upperChooseProd K m) m₀ =
      c m₀ := by
  classical
  rw [map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum,
    Finset.sum_eq_single m₀ (fun m hm hmm₀ ↦ by
      rw [FunLike.evalAddMonoidHom_apply, LinearEquiv.map_smul, smul_apply, smul_eq_mul,
        mvBinomialPolynomialBasis_repr_upperChooseProd]; simp [hmax m hm hmm₀])
    (fun h ↦ (h hm₀).elim), FunLike.evalAddMonoidHom_apply, LinearEquiv.map_smul, smul_apply,
    smul_eq_mul, mvBinomialPolynomialBasis_repr_upperChooseProd]
  simp [Finsupp.prod]

/-- Over any nontrivial `ℚ`-algebra `K`, the `j`-th coordinate degree of `upperChooseProd K i`
equals `i j`. -/
theorem degreeOf_upperChooseProd (K : Type*) {ι : Type*} [CommRing K] [Algebra ℚ K]
    [Nontrivial K] [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) (j : ι) :
    (upperChooseProd K i).degreeOf j = i j := by
  classical
  refine le_antisymm (degreeOf_upperChooseProd_le K i j) ?_
  have hc : (TauCeti.mvBinomialPolynomialBasis K ι).repr (upperChooseProd K i) i = 1 := by
    rw [mvBinomialPolynomialBasis_repr_upperChooseProd]; simp [Finsupp.prod]
  exact le_degreeOf_of_mem_support_mvBinomialPolynomialBasis_repr
    (Finsupp.mem_support_iff.mpr (hc ▸ one_ne_zero)) j

/-- Linear independence of `upperChooseProd K` over any nontrivial `ℚ`-algebra `K`. -/
theorem linearIndependent_upperChooseProd (K : Type*) {ι : Type*} [CommRing K] [Algebra ℚ K]
    [Nontrivial K] [BinomialRing (MvPolynomial ι K)] :
    LinearIndependent K (upperChooseProd K : (ι →₀ ℕ) → MvPolynomial ι K) := by
  classical
  rw [linearIndependent_iff']; intro s g hg i hi; by_contra hgi
  let s' := s.filter (fun m ↦ g m ≠ 0)
  obtain ⟨m₀, hm₀, hm₀max⟩ :=
    Finset.exists_max_image s' Finsupp.degree ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hsum : (∑ m ∈ s', g m • upperChooseProd K m) = 0 := by
    rw [← hg]; exact Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnm ↦ by
      rw [not_not.mp fun hne ↦ hnm (Finset.mem_filter.mpr ⟨hm, hne⟩), zero_smul]
  have hrepr := mvBinomial_repr_eq_of_degree_maximal (c := g) hm₀ fun m hm hne hle ↦
    hne (eq_of_le_of_degree_le hle (hm₀max m hm)).symm
  rw [hsum, map_zero, zero_apply] at hrepr; exact (Finset.mem_filter.mp hm₀).2 hrepr.symm

private lemma span_range_upperChooseProd_aux (K : Type*) {ι : Type*} [CommRing K] [Algebra ℚ K]
    [Nontrivial K] (b : BinomialRing (MvPolynomial ι K)) :
    Submodule.span K (Set.range (@upperChooseProd K ι _ b)) = ⊤ := by
  classical
  refine top_le_iff.mp fun p _ ↦ ?_
  rw [← (TauCeti.mvBinomialPolynomialBasis K ι).linearCombination_repr p,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  have hbas : TauCeti.mvBinomialPolynomialBasis K ι i =
      i.prod fun j k ↦ Ring.choose (X j : MvPolynomial ι K) k := by
    rw [TauCeti.mvBinomialPolynomialBasis_apply K ι i]
    exact Finsupp.prod_congr fun _ _ ↦ ringChoose_eq_of_binomialRing _ _ _ _
  rw [hbas, prodRingChoose_eq_sum_upperChooseProd K i]; refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul K, upperChooseProd_congr_binomialRing _ b m]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- Spanning of `MvPolynomial ι K` by `upperChooseProd K` over any nontrivial `ℚ`-algebra `K`. -/
theorem span_range_upperChooseProd (K : Type*) {ι : Type*} [CommRing K] [Algebra ℚ K]
    [Nontrivial K] [BinomialRing (MvPolynomial ι K)] :
    Submodule.span K (Set.range (upperChooseProd K : (ι →₀ ℕ) → MvPolynomial ι K)) = ⊤ :=
  span_range_upperChooseProd_aux K inferInstance

/-- The shifted upper-binomial `K`-basis of `MvPolynomial ι K` for any nontrivial commutative
`ℚ`-algebra `K`. -/
noncomputable def upperChoosePolynomialBasis (K ι : Type*) [CommRing K] [Algebra ℚ K]
    [Nontrivial K] : Module.Basis (ι →₀ ℕ) K (MvPolynomial ι K) :=
  Module.Basis.mk (linearIndependent_upperChooseProd K) (span_range_upperChooseProd K).ge

/-- Definitional unfolding of `MvPolynomial.upperChoosePolynomialBasis`. -/
theorem upperChoosePolynomialBasis_def (K ι : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K] :
    upperChoosePolynomialBasis K ι =
      Module.Basis.mk (linearIndependent_upperChooseProd K) (span_range_upperChooseProd K).ge :=
  (rfl)

/-- Applying `upperChoosePolynomialBasis K ι` to `i : ι →₀ ℕ` yields `upperChooseProd K i`. -/
@[simp]
theorem upperChoosePolynomialBasis_apply (K ι : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K]
    [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) :
    upperChoosePolynomialBasis K ι i = upperChooseProd K i := by
  rw [upperChoosePolynomialBasis_def, Module.Basis.mk_apply]
  exact upperChooseProd_congr_binomialRing _ _ i

/-- The shifted upper-binomial products span `mvIntValued ℤ ι K` over `ℤ`. -/
theorem span_range_upperChooseProd_int (K ι : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K] :
    Submodule.span ℤ (Set.range (fun i : ι →₀ ℕ ↦
      (⟨upperChooseProd K i, upperChooseProd_mem_mvIntValued_int K i⟩ : mvIntValued ℤ ι K))) =
      ⊤ := by
  classical
  refine top_le_iff.mp fun f _ ↦ ?_
  rw [← (mvIntValuedIntBasis K ι).linearCombination_repr f,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [show mvIntValuedIntBasis K ι i = ∑ m ∈ Finset.Iic i,
      (i.prod fun j k ↦ (-1 : ℤ) ^ (k - m j) * (Nat.choose k (m j) : ℤ)) •
        (⟨upperChooseProd K m, upperChooseProd_mem_mvIntValued_int K m⟩ :
          mvIntValued ℤ ι K) from by
    apply Subtype.ext
    rw [coe_mvIntValuedIntBasis_apply, prodRingChoose_eq_sum_upperChooseProd K i]
    change _ = (mvIntValued ℤ ι K).val.toAddMonoidHom (∑ m ∈ Finset.Iic i, _); rw [map_sum]; rfl]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- The shifted upper-binomial products are `ℤ`-linearly independent in `mvIntValued ℤ ι K`. -/
theorem linearIndependent_upperChooseProd_int (K ι : Type*) [CommRing K] [Algebra ℚ K]
    [Nontrivial K] :
    LinearIndependent ℤ (fun i : ι →₀ ℕ ↦
      (⟨upperChooseProd K i, upperChooseProd_mem_mvIntValued_int K i⟩ : mvIntValued ℤ ι K)) :=
  LinearIndependent.of_comp ((mvIntValued ℤ ι K).val.toLinearMap.restrictScalars ℤ)
    ((linearIndependent_upperChooseProd K).restrict_scalars' ℤ)

/-- **Shifted binomial `ℤ`-basis of `mvIntValued ℤ ι K`**: the shifted upper-binomial products
`upperChooseProd K i` form a free `ℤ`-module basis of `mvIntValued ℤ ι K`. -/
noncomputable def upperChooseIntBasis (K ι : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K] :
    Module.Basis (ι →₀ ℕ) ℤ (mvIntValued ℤ ι K) :=
  Module.Basis.mk (linearIndependent_upperChooseProd_int K ι)
    (span_range_upperChooseProd_int K ι).ge

/-- Definitional unfolding of `MvPolynomial.upperChooseIntBasis`. -/
theorem upperChooseIntBasis_def (K ι : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K] :
    upperChooseIntBasis K ι =
      Module.Basis.mk (linearIndependent_upperChooseProd_int K ι)
        (span_range_upperChooseProd_int K ι).ge := (rfl)

/-- Underlying polynomial of the `i`-th element of `upperChooseIntBasis K ι`. -/
@[simp]
theorem coe_upperChooseIntBasis_apply (K ι : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K]
    [BinomialRing (MvPolynomial ι K)] (i : ι →₀ ℕ) :
    (upperChooseIntBasis K ι i : MvPolynomial ι K) = upperChooseProd K i := by
  rw [upperChooseIntBasis_def, Module.Basis.coe_mk]
  exact upperChooseProd_congr_binomialRing _ _ i

/-- The `i`-th coordinate of `f : mvIntValued ℤ ι K` in `upperChooseIntBasis K ι`, cast to `K`,
coincides with its coordinate in `upperChoosePolynomialBasis K ι`. -/
@[simp]
theorem intCast_upperChooseIntBasis_repr_apply {K ι : Type*} [CommRing K] [Algebra ℚ K]
    [Nontrivial K] (f : mvIntValued ℤ ι K) (i : ι →₀ ℕ) :
    ((upperChooseIntBasis K ι).repr f i : K) =
      (upperChoosePolynomialBasis K ι).repr (f : MvPolynomial ι K) i := by
  classical
  let c := (upperChooseIntBasis K ι).repr f
  have h0 := congrArg (mvIntValued ℤ ι K).val.toAddMonoidHom
    ((upperChooseIntBasis K ι).linearCombination_repr f)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h0
  have hlin : (f : MvPolynomial ι K) =
      ∑ m ∈ c.support, (c m : K) • upperChoosePolynomialBasis K ι m := by
    change (mvIntValued ℤ ι K).val.toAddMonoidHom f = _; rw [← h0]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change ((c m • upperChooseIntBasis K ι m : mvIntValued ℤ ι K) : MvPolynomial ι K) = _
    rw [SetLike.val_smul, coe_upperChooseIntBasis_apply, upperChoosePolynomialBasis_apply,
      Int.cast_smul_eq_zsmul]
  rw [hlin, map_sum]; conv_rhs => rw [← FunLike.evalAddMonoidHom_apply, map_sum]
  rw [Finset.sum_eq_single i (fun m _ hmi ↦ by
      rw [FunLike.evalAddMonoidHom_apply, LinearEquiv.map_smul, smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hmi), mul_zero])
    (fun hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]), FunLike.evalAddMonoidHom_apply,
    LinearEquiv.map_smul, smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_eq_same, mul_one]

/-- Every multi-index `i` in the support of `(upperChoosePolynomialBasis K ι).repr p` satisfies
`i j ≤ p.degreeOf j` for every coordinate `j : ι`. -/
theorem le_degreeOf_of_mem_support_upperChoosePolynomialBasis_repr {K ι : Type*}
    [CommRing K] [Algebra ℚ K] [Nontrivial K] {p : MvPolynomial ι K} {i : ι →₀ ℕ}
    (hi : i ∈ ((upperChoosePolynomialBasis K ι).repr p).support) (j : ι) :
    i j ≤ p.degreeOf j := by
  classical
  let c := (upperChoosePolynomialBasis K ι).repr p; by_contra! hgt
  obtain ⟨m₀, hm₀, hm₀_max⟩ := Finset.exists_max_image
    (c.support.filter (fun m ↦ ¬ ∀ x, m x ≤ p.degreeOf x)) Finsupp.degree
    ⟨i, Finset.mem_filter.mpr ⟨hi, fun h ↦ absurd (h j) (not_le_of_gt hgt)⟩⟩
  have hm₀_mem := Finset.mem_filter.mp hm₀
  have hp0 : (TauCeti.mvBinomialPolynomialBasis K ι).repr p m₀ = 0 := by
    by_contra hne; exact hm₀_mem.2 (le_degreeOf_of_mem_support_mvBinomialPolynomialBasis_repr
      (Finsupp.mem_support_iff.mpr hne))
  have hlin : p = ∑ m ∈ c.support, c m • upperChooseProd K m := by
    simpa [c, Finsupp.linearCombination_apply, Finsupp.sum] using
      ((upperChoosePolynomialBasis K ι).linearCombination_repr p).symm
  have hrepr := mvBinomial_repr_eq_of_degree_maximal (c := c) hm₀_mem.1 fun m hm hne hle ↦
    hne (eq_of_le_of_degree_le hle (hm₀_max m (Finset.mem_filter.mpr
      ⟨hm, fun hle' ↦ hm₀_mem.2 fun x ↦ (hle x).trans (hle' x)⟩))).symm
  rw [← hlin, hp0] at hrepr; exact Finsupp.mem_support_iff.mp hm₀_mem.1 hrepr.symm

/-- Every multi-index `i` in the support of `(upperChooseIntBasis K ι).repr f` satisfies
`i j ≤ (f : MvPolynomial ι K).degreeOf j` for every coordinate `j : ι`. -/
theorem le_degreeOf_of_mem_support_upperChooseIntBasis_repr {K ι : Type*}
    [CommRing K] [Algebra ℚ K] [Nontrivial K] {f : mvIntValued ℤ ι K} {i : ι →₀ ℕ}
    (hi : i ∈ ((upperChooseIntBasis K ι).repr f).support) (j : ι) :
    i j ≤ (f : MvPolynomial ι K).degreeOf j := by
  have : CharZero K := algebraRat.charZero K
  refine le_degreeOf_of_mem_support_upperChoosePolynomialBasis_repr ?_ j
  rw [Finsupp.mem_support_iff, ← intCast_upperChooseIntBasis_repr_apply, Int.cast_ne_zero]
  exact Finsupp.mem_support_iff.mp hi

end BasesAndDegree

section CanonicalRepresentation

private lemma finite_sub_Iic {ι : Type*} [Finite ι] (n : ι → ℕ) :
    Finite {i : ι → ℕ // ∀ j, i j ≤ n j} := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  exact Finite.of_injective
    (fun i ↦ (⟨i.val, Finset.mem_Iic.mpr i.property⟩ : (Finset.Iic n : Finset (ι → ℕ))))
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : Finset.Iic n ↦ z.val) h)

/-- **Canonical coordinate-degree-bounded numerical representation** (`Finset.Iic` form): every
numerical polynomial `f : MvPolynomial ι ℚ` over a finite index type `ι` with
`∀ j, f.degreeOf j ≤ n j` has a unique integer coefficient function `a : (ι → ℕ) → ℤ` supported on
`Finset.Iic n` such that
`f = ∑ i ∈ Finset.Iic n, (a i : ℚ) • ∏ j : ι, Ring.choose (X j + i j) (i j)`. -/
theorem IsNumericalPoly.existsUnique_upperChooseProd_sum_Iic {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : MvPolynomial ι ℚ} (hf : IsNumericalPoly f) {n : ι → ℕ}
    (hn : ∀ j, f.degreeOf j ≤ n j) :
    ∃! a : (ι → ℕ) → ℤ, (∀ i, i ∉ Finset.Iic n → a i = 0) ∧
      f = ∑ i ∈ Finset.Iic n,
        (a i : ℚ) • ∏ j : ι, Ring.choose (X j + (i j : MvPolynomial ι ℚ)) (i j) := by
  let f' : mvIntValuedInt ι := ⟨f, isNumericalPoly_iff_mem_mvIntValuedInt.mp hf⟩
  let c := (upperChooseIntBasis ℚ ι).repr f'; let e := Finsupp.equivFunOnFinite (α := ι) (M := ℕ)
  let a₀ : (ι → ℕ) → ℤ := fun i ↦ if i ∈ Finset.Iic n then c (e.symm i) else 0
  have ha₀_supp : ∀ i, i ∉ Finset.Iic n → a₀ i = 0 :=
    fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have ha₀_eq : f = ∑ i ∈ Finset.Iic n,
      (a₀ i : ℚ) • ∏ j : ι, Ring.choose (X j + (i j : MvPolynomial ι ℚ)) (i j) := by
    have hlin := congrArg (mvIntValuedInt ι).val.toAddMonoidHom
      ((upperChooseIntBasis ℚ ι).linearCombination_repr f')
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hlin
    change ∑ x ∈ c.support, (c x • upperChooseIntBasis ℚ ι x : MvPolynomial ι ℚ) = f at hlin
    let emb : (ι → ℕ) ↪ (ι →₀ ℕ) := ⟨e.symm, e.symm.injective⟩
    have hsub : c.support ⊆ (Finset.Iic n).map emb := fun x hx ↦ Finset.mem_map.mpr
      ⟨e x, Finset.mem_Iic.mpr fun j ↦ (le_degreeOf_of_mem_support_upperChooseIntBasis_repr
        hx j).trans (hn j), e.symm_apply_apply x⟩
    rw [← hlin, Finset.sum_subset hsub (fun x _ hnx ↦ by
      simp [Finsupp.notMem_support_iff.mp hnx]), Finset.sum_map]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have he_app : ∀ j, (e.symm i) j = i j := fun j ↦ congrFun (e.apply_symm_apply i) j
    simp [a₀, Finset.mem_Iic.mp hi, emb, coe_upperChooseIntBasis_apply,
      upperChooseProd_eq_prod_univ, Int.cast_smul_eq_zsmul, he_app]
  refine ⟨a₀, ⟨ha₀_supp, ha₀_eq⟩, fun a ⟨ha_supp, ha_eq⟩ ↦ ?_⟩; ext i
  by_cases hi : i ∈ Finset.Iic n
  · have hrep := congrArg (fun p ↦ (upperChoosePolynomialBasis ℚ ι).repr p (e.symm i)) ha_eq
    have hleft : (upperChoosePolynomialBasis ℚ ι).repr f (e.symm i) = (a₀ i : ℚ) := by
      change (upperChoosePolynomialBasis ℚ ι).repr (f' : MvPolynomial ι ℚ) (e.symm i) = (a₀ i : ℚ)
      rw [← intCast_upperChooseIntBasis_repr_apply f' (e.symm i)]
      dsimp only [a₀, c]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hi hn]
    have hprod : ∀ x : ι → ℕ, (∏ j : ι, Ring.choose (X j + (x j : MvPolynomial ι ℚ)) (x j)) =
        upperChoosePolynomialBasis ℚ ι (e.symm x) := fun x ↦ by
      rw [upperChoosePolynomialBasis_apply, upperChooseProd_eq_prod_univ]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [show (e.symm x) j = x j from congrFun (e.apply_symm_apply x) j]
    have hright : (upperChoosePolynomialBasis ℚ ι).repr (∑ x ∈ Finset.Iic n, (a x : ℚ) •
        ∏ j : ι, Ring.choose (X j + (x j : MvPolynomial ι ℚ)) (x j)) (e.symm i) = (a i : ℚ) := by
      rw [map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum,
        Finset.sum_eq_single i (fun x _ hxi ↦ by
          rw [FunLike.evalAddMonoidHom_apply, hprod, LinearEquiv.map_smul, smul_apply,
            smul_eq_mul, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm (e.symm.injective.ne hxi)), mul_zero])
        (fun h ↦ (h hi).elim), FunLike.evalAddMonoidHom_apply, hprod, LinearEquiv.map_smul,
        smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    exact Int.cast_injective (hright.symm.trans (hrep.symm.trans hleft))
  · rw [ha_supp i hi, ha₀_supp i hi]

/-- **Canonical coordinate-degree-bounded numerical representation** (subtype `finsum` form):
every numerical polynomial `f : MvPolynomial ι ℚ` over a finite index type `ι` satisfying
`∀ j, f.degreeOf j ≤ n j` has a unique integer expansion in the shifted binomial products
`∏ j : ι, Ring.choose (X j + i j) (i j)` over `{i : ι → ℕ // ∀ j, i j ≤ n j}`. -/
theorem IsNumericalPoly.existsUnique_upperChooseProd_sum {ι : Type*} [Fintype ι]
    {f : MvPolynomial ι ℚ} (hf : IsNumericalPoly f) {n : ι → ℕ} (hn : ∀ j, f.degreeOf j ≤ n j) :
    ∃! a : {i : ι → ℕ // ∀ j, i j ≤ n j} → ℤ,
      f = ∑ᶠ i : {i : ι → ℕ // ∀ j, i j ≤ n j},
        (a i : ℚ) • ∏ j : ι, Ring.choose (X j + (i.val j : MvPolynomial ι ℚ)) (i.val j) := by
  classical
  have := finite_sub_Iic n; let _ : Fintype {i : ι → ℕ // ∀ j, i j ≤ n j} := Fintype.ofFinite _
  obtain ⟨a₀, ⟨_, ha₀_eq⟩, ha₀_uniq⟩ := hf.existsUnique_upperChooseProd_sum_Iic hn
  have hbij : ∀ g : {i : ι → ℕ // ∀ j, i j ≤ n j} → ℤ,
      (∑ᶠ i, (g i : ℚ) • ∏ j : ι, Ring.choose (X j + (i.val j : MvPolynomial ι ℚ)) (i.val j)) =
      ∑ i ∈ Finset.Iic n, ((if hi : ∀ j, i j ≤ n j then g ⟨i, hi⟩ else 0 : ℤ) : ℚ) •
        ∏ j : ι, Ring.choose (X j + (i j : MvPolynomial ι ℚ)) (i j) := fun g ↦ by
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_Iic.mpr i.property)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, Finset.mem_Iic.mp hi⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp [i.property])
  refine ⟨fun i ↦ a₀ i.val, ?_, fun a ha ↦ ?_⟩
  · dsimp only; rw [hbij]; conv_lhs => rw [ha₀_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hdite : (if hle : ∀ j, i j ≤ n j then a₀ (⟨i, hle⟩ : {x : ι → ℕ // ∀ j, x j ≤ n j}).val
        else 0) = a₀ i := by
      split_ifs with hle
      · rfl
      · exact absurd (Finset.mem_Iic.mp hi) hle
    rw [hdite]
  · have hsub := ha₀_uniq (fun i ↦ if hi : ∀ j, i j ≤ n j then a ⟨i, hi⟩ else 0)
      ⟨fun i hi ↦ dite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Iic.mpr h) hi,
        by rw [← hbij, ← ha]⟩
    ext i; simpa [i.property] using congrFun hsub i.val

end CanonicalRepresentation

/-! ### Eventually coordinatewise monotone polynomials -/

section EventuallyMono

private lemma eq_zero_of_eval_nat_ge {ι : Type*} {P : MvPolynomial ι ℚ} (r₀ : ι → ℕ)
    (h : ∀ q : ι → ℕ, r₀ ≤ q → eval (Nat.cast ∘ q) P = 0) : P = 0 := by
  let S : ι → Set ℚ := fun j ↦ {x : ℚ | ∃ n : ℕ, r₀ j ≤ n ∧ x = (n : ℚ)}
  refine funext_set S (fun j ↦ Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((r₀ j + n : ℕ) : ℚ))
    (fun a b hab ↦ by have := Nat.cast_injective (R := ℚ) hab; omega)
    fun n ↦ ⟨r₀ j + n, Nat.le_add_right _ _, rfl⟩) fun x hx ↦ ?_
  rw [map_zero]; choose q hq using fun j ↦ hx j (Set.mem_univ j)
  rw [show x = Nat.cast ∘ q from _root_.funext fun j ↦ (hq j).2]; exact h q fun j ↦ (hq j).1

/-- Every nonzero polynomial `P : MvPolynomial ι ℚ` is nonzero at some positive integer tuple
`q : ι → ℕ` with `∀ j, 1 ≤ q j`. -/
theorem eval_ne_zero_of_ne_zero_nat_pos {ι : Type*} (P : MvPolynomial ι ℚ) (hP : P ≠ 0) :
    ∃ q : ι → ℕ, (∀ j, 1 ≤ q j) ∧ eval (Nat.cast ∘ q) P ≠ 0 := by
  by_contra! hzero; exact hP (eq_zero_of_eval_nat_ge (fun _ ↦ 1) hzero)

private lemma eval_aeval_linear_eq {ι : Type*} (r q : ι → ℕ) (P : MvPolynomial ι ℚ) (t : ℕ) :
    (aeval (fun j ↦ Polynomial.C (r j : ℚ) + (q j : ℚ) • Polynomial.X) P).eval (t : ℚ) =
      eval (Nat.cast ∘ fun j ↦ r j + t * q j) P := by
  change ((Polynomial.evalRingHom (t : ℚ)).comp (aeval (fun j ↦ Polynomial.C (r j : ℚ) +
    (q j : ℚ) • Polynomial.X)).toRingHom) P = eval (Nat.cast ∘ fun j ↦ r j + t * q j) P
  congr 1; apply MvPolynomial.ringHom_ext <;> simp [Algebra.smul_def, mul_comm]

private lemma natDegree_aeval_linear_le {ι : Type*} (r q : ι → ℕ) (P : MvPolynomial ι ℚ) :
    (aeval (fun j ↦ Polynomial.C (r j : ℚ) + (q j : ℚ) • Polynomial.X) P).natDegree ≤
      P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [monomial_eq, map_mul, aeval_C, ← Polynomial.C_eq_algebraMap]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_; rw [Finsupp.prod, map_prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
    (by rw [← Finsupp.degree_apply]; exact le_totalDegree hm))
  rw [map_pow, aeval_X]
  refine Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left (m j) ?_).trans_eq (mul_one _))
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by
    rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)))

private lemma homogeneousComponent_totalDegree_taylor {ι : Type*} (a : ι → ℚ)
    (P : MvPolynomial ι ℚ) :
    (taylor a P).homogeneousComponent P.totalDegree = P.homogeneousComponent P.totalDegree := by
  ext m; rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
  split_ifs with hm <;> [exact coeff_taylor_eq_coeff_of_totalDegree_le a hm.symm.le; rfl]

private lemma coeff_aeval_linear_totalDegree {ι : Type*} (r q : ι → ℕ) (P : MvPolynomial ι ℚ) :
    (aeval (fun j ↦ Polynomial.C (r j : ℚ) + (q j : ℚ) • Polynomial.X) P).coeff P.totalDegree =
      eval (Nat.cast ∘ q) (P.homogeneousComponent P.totalDegree) := by
  let Q := taylor (Nat.cast ∘ r : ι → ℚ) P
  have haev : aeval (fun j ↦ Polynomial.C (r j : ℚ) + (q j : ℚ) • Polynomial.X) P =
      aeval (fun j ↦ (q j : ℚ) • Polynomial.X) Q := by
    change _ = ((aeval (fun j ↦ (q j : ℚ) • Polynomial.X)).comp (taylor (Nat.cast ∘ r))) P
    congr 1; apply MvPolynomial.algHom_ext; intro j; simp [taylor_X, Algebra.smul_def, add_comm]
  rw [haev, show Q = ∑ k ∈ Finset.range (P.totalDegree + 1), Q.homogeneousComponent k from by
    rw [← totalDegree_taylor (Nat.cast ∘ r : ι → ℚ) P]; exact (sum_homogeneousComponent Q).symm,
    map_sum, ← Polynomial.lcoeff_apply, map_sum]
  have hsmul : ∀ k : ℕ, aeval (fun j ↦ (q j : ℚ) • (Polynomial.X : Polynomial ℚ))
        (Q.homogeneousComponent k) =
      Polynomial.C (eval (Nat.cast ∘ q) (Q.homogeneousComponent k)) * Polynomial.X ^ k := by
    intro k
    have hcomp : ∀ p : MvPolynomial ι ℚ,
        Polynomial.C (eval (Nat.cast ∘ q : ι → ℚ) p) =
          aeval (fun j : ι ↦ Polynomial.C (q j : ℚ)) p := fun p ↦ by
      change ((Polynomial.C (R := ℚ)).comp
        (aeval (R := ℚ) (Nat.cast ∘ q : ι → ℚ)).toRingHom) p =
        (aeval (R := ℚ) (fun j : ι ↦ Polynomial.C (q j : ℚ))).toRingHom p
      congr 1; apply MvPolynomial.ringHom_ext <;> simp
    rw [show (fun j : ι ↦ (q j : ℚ) • (Polynomial.X : Polynomial ℚ)) =
        (Polynomial.X : Polynomial ℚ) • (fun j : ι ↦ Polynomial.C (q j : ℚ)) from
        _root_.funext fun j ↦ by simp [Algebra.smul_def, mul_comm],
      (homogeneousComponent_isHomogeneous k Q).aeval_smul_of_algebra,
      ← hcomp, smul_eq_mul, mul_comm]
  rw [Finset.sum_eq_single P.totalDegree (fun k _ hkd ↦ by
      rw [Polynomial.lcoeff_apply, hsmul, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkd])
    (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim),
    Polynomial.lcoeff_apply, hsmul, Polynomial.coeff_C_mul_X_pow]
  simp [Q, homogeneousComponent_totalDegree_taylor]

private lemma exists_forall_nat_eval_pos_of_leadingCoeff_pos {w : Polynomial ℚ}
    (hlc : 0 < w.leadingCoeff) (R₀ : ℕ) : ∃ R ≥ R₀, 0 < w.eval (R : ℚ) := by
  by_cases hd : w.natDegree = 0
  · refine ⟨R₀, le_rfl, ?_⟩; rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hlc ⊢; simpa using hlc
  · have hd_pos : 0 < w.natDegree := Nat.pos_of_ne_zero hd
    let Csum := ∑ k ∈ Finset.range w.natDegree, |w.coeff k|
    obtain ⟨M, hM⟩ := exists_nat_gt (Csum / w.leadingCoeff); let R := max (max R₀ 1) M
    have hR1 : (1 : ℚ) ≤ R := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    have hR_pos : (0 : ℚ) < R := lt_of_lt_of_le one_pos hR1
    have hR_gt : Csum < w.leadingCoeff * R := by
      rw [mul_comm]; exact (div_lt_iff₀ hlc).mp (hM.trans_le (Nat.cast_le.mpr (le_max_right _ _)))
    have htail : |∑ k ∈ Finset.range w.natDegree, w.coeff k * (R : ℚ) ^ k| ≤
        Csum * (R : ℚ) ^ (w.natDegree - 1) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [abs_mul, abs_pow, abs_of_nonneg hR_pos.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1
          (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (abs_nonneg _))
    have hdom : Csum * (R : ℚ) ^ (w.natDegree - 1) < w.leadingCoeff * (R : ℚ) ^ w.natDegree := by
      rw [show (R : ℚ) ^ w.natDegree = R * (R : ℚ) ^ (w.natDegree - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hd_pos], ← mul_assoc]
      exact mul_lt_mul_of_pos_right hR_gt (pow_pos hR_pos _)
    refine ⟨R, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
    linarith [neg_le_of_abs_le htail]

private lemma leadingCoeff_nonneg_of_eventually_nonneg {w : Polynomial ℚ} (R₀ : ℕ)
    (hw : ∀ R : ℕ, R₀ ≤ R → 0 ≤ w.eval (R : ℚ)) : 0 ≤ w.leadingCoeff := by
  by_contra! hneg
  obtain ⟨R, hR0, hR⟩ := exists_forall_nat_eval_pos_of_leadingCoeff_pos
    (by rw [Polynomial.leadingCoeff_neg]; exact neg_pos.mpr hneg) R₀
  rw [Polynomial.eval_neg, neg_pos] at hR; exact absurd (hw R hR0) (not_le_of_gt hR)

private lemma natDegree_le_and_leadingCoeff_le_of_eventually_le {u v : Polynomial ℚ} (R₀ : ℕ)
    (hu : 0 < u.leadingCoeff) (hv : 0 < v.leadingCoeff)
    (huv : ∀ R : ℕ, R₀ ≤ R → u.eval (R : ℚ) ≤ v.eval (R : ℚ)) :
    u.natDegree ≤ v.natDegree ∧
      (u.natDegree = v.natDegree → u.leadingCoeff ≤ v.leadingCoeff) := by
  have hdeg : u.natDegree ≤ v.natDegree := by
    by_contra! hlt
    obtain ⟨R, hR0, hR⟩ := exists_forall_nat_eval_pos_of_leadingCoeff_pos
      ((Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt)).symm ▸ hu) R₀
    simp only [Polynomial.eval_sub, sub_pos] at hR; exact absurd (huv R hR0) (not_le_of_gt hR)
  refine ⟨hdeg, fun heq ↦ ?_⟩; by_contra! hlc
  have hw_lc : (u - v).leadingCoeff = u.leadingCoeff - v.leadingCoeff :=
    Polynomial.leadingCoeff_sub_of_degree_eq (by
      rw [Polynomial.degree_eq_natDegree (Polynomial.leadingCoeff_ne_zero.mp hu.ne'),
        Polynomial.degree_eq_natDegree (Polynomial.leadingCoeff_ne_zero.mp hv.ne'), heq]) hlc.ne'
  obtain ⟨R, hR0, hR⟩ :=
    exists_forall_nat_eval_pos_of_leadingCoeff_pos (by rw [hw_lc]; linarith) R₀
  simp only [Polynomial.eval_sub, sub_pos] at hR; exact absurd (huv R hR0) (not_le_of_gt hR)

private lemma coeff_le_of_natDegree_le_of_eventually_le {u v : Polynomial ℚ} {d : ℕ} (R₀ : ℕ)
    (hu : u.natDegree ≤ d) (hv : v.natDegree ≤ d)
    (huv : ∀ R : ℕ, R₀ ≤ R → u.eval (R : ℚ) ≤ v.eval (R : ℚ)) : u.coeff d ≤ v.coeff d := by
  let w := v - u
  have hw_deg : w.natDegree ≤ d := (Polynomial.natDegree_sub_le v u).trans (max_le hv hu)
  have hw_lc : 0 ≤ w.leadingCoeff := leadingCoeff_nonneg_of_eventually_nonneg R₀ fun R hR ↦ by
    simp only [w, Polynomial.eval_sub, sub_nonneg]; exact huv R hR
  have hw_coeff : 0 ≤ w.coeff d := by
    by_cases hlt : w.natDegree < d
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    · rwa [← le_antisymm hw_deg (not_lt.mp hlt), ← Polynomial.leadingCoeff]
  simpa [w, Polynomial.coeff_sub, sub_nonneg] using hw_coeff

private lemma eval_diag_homogeneousComponent_le {ι : Type*} {P : MvPolynomial ι ℚ}
    (hP : ∃ r₀ : ι → ℕ, ∀ r s : ι → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) P ∧ eval (Nat.cast ∘ r) P ≤ eval (Nat.cast ∘ s) P) :
    (∀ q : ι → ℕ, 0 ≤ eval (Nat.cast ∘ q) (P.homogeneousComponent P.totalDegree)) ∧
      (∀ q₁ q₂ : ι → ℕ, q₁ ≤ q₂ →
        eval (Nat.cast ∘ q₁) (P.homogeneousComponent P.totalDegree) ≤
          eval (Nat.cast ∘ q₂) (P.homogeneousComponent P.totalDegree)) := by
  obtain ⟨r₀, hr₀⟩ := hP; refine ⟨fun q ↦ ?_, fun q₁ q₂ hq ↦ ?_⟩
  · have hc := coeff_le_of_natDegree_le_of_eventually_le 0
      (by simp : (0 : Polynomial ℚ).natDegree ≤ P.totalDegree) (natDegree_aeval_linear_le r₀ q P)
      (fun t _ ↦ by
        rw [Polynomial.eval_zero, eval_aeval_linear_eq]
        exact (hr₀ _ _ (fun j ↦ Nat.le_add_right _ _) le_rfl).1)
    simpa using coeff_aeval_linear_totalDegree r₀ q P ▸ hc
  · have hc := coeff_le_of_natDegree_le_of_eventually_le 0 (natDegree_aeval_linear_le r₀ q₁ P)
      (natDegree_aeval_linear_le r₀ q₂ P) (fun t _ ↦ by
        rw [eval_aeval_linear_eq, eval_aeval_linear_eq]
        exact (hr₀ _ _ (fun j ↦ Nat.le_add_right _ _)
          (fun j ↦ Nat.add_le_add_left (Nat.mul_le_mul_left t (hq j)) _)).2)
    rwa [coeff_aeval_linear_totalDegree, coeff_aeval_linear_totalDegree] at hc

private lemma eval_ones_homogeneousComponent_pos {ι : Type*} {P : MvPolynomial ι ℚ} (hP0 : P ≠ 0)
    (hP : ∃ r₀ : ι → ℕ, ∀ r s : ι → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) P ∧ eval (Nat.cast ∘ r) P ≤ eval (Nat.cast ∘ s) P) :
    0 < eval (fun _ ↦ (1 : ℚ)) (P.homogeneousComponent P.totalDegree) := by
  classical
  have ⟨hnonneg, hmono⟩ := eval_diag_homogeneousComponent_le hP
  let Pd := P.homogeneousComponent P.totalDegree; by_contra! hle0
  have hc0 : eval (fun _ ↦ (1 : ℚ)) Pd = 0 :=
    le_antisymm hle0 (by simpa [Pd, Function.comp_def] using hnonneg (fun _ ↦ 1))
  obtain ⟨q, _, hqne⟩ :=
    eval_ne_zero_of_ne_zero_nat_pos Pd (homogeneousComponent_totalDegree_ne_zero P hP0)
  apply hqne; let M := Pd.vars.sup q; let q' : ι → ℕ := fun j ↦ if j ∈ Pd.vars then q j else 0
  have hle_M := hmono q' (fun _ ↦ M) fun j ↦ by
    dsimp only [q', M]; split_ifs with hj <;> [exact Finset.le_sup hj; exact Nat.zero_le _]
  rw [show (Nat.cast ∘ fun _ : ι ↦ M : ι → ℚ) = (M : ℚ) • fun _ : ι ↦ (1 : ℚ) from
      _root_.funext fun _ ↦ by simp,
    (homogeneousComponent_isHomogeneous P.totalDegree P).eval_smul, hc0, mul_zero] at hle_M
  exact le_antisymm ((eval₂Hom_congr' rfl (fun j hj _ ↦ by simp [q', hj]) rfl).trans_le hle_M)
    (hnonneg q)

/-- **Diagonal degree theorem for eventually coordinatewise monotone polynomials**: if
`P : MvPolynomial ι ℚ` is eventually nonnegative and eventually coordinatewise monotone on
`ι → ℕ`, then `P(X, …, X)` has `natDegree` equal to `P.totalDegree`. -/
theorem totalDegree_eval_diag_eq_of_eventually_mono {ι : Type*} (P : MvPolynomial ι ℚ)
    (hP : ∃ r₀ : ι → ℕ, ∀ r s : ι → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) P ∧ eval (Nat.cast ∘ r) P ≤ eval (Nat.cast ∘ s) P) :
    (aeval (fun _ ↦ (Polynomial.X : Polynomial ℚ)) P).natDegree = P.totalDegree := by
  by_cases hP0 : P = 0; · subst hP0; simp
  refine le_antisymm (by simpa using natDegree_aeval_linear_le (fun _ ↦ 0) (fun _ ↦ 1) P)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [show (aeval (fun _ ↦ (Polynomial.X : Polynomial ℚ)) P).coeff P.totalDegree =
      eval (fun _ ↦ (1 : ℚ)) (P.homogeneousComponent P.totalDegree) by
    simpa [Function.comp_def] using coeff_aeval_linear_totalDegree (fun _ ↦ 0) (fun _ ↦ 1) P]
  exact (eval_ones_homogeneousComponent_pos hP0 hP).ne'

private lemma eq_zero_of_shift_le_zero {ι : Type*} {P Q : MvPolynomial ι ℚ} (hP0 : P = 0)
    (hQ : ∃ r₀ : ι → ℕ, ∀ r s : ι → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) Q ∧ eval (Nat.cast ∘ r) Q ≤ eval (Nat.cast ∘ s) Q)
    (hshift : ∃ s r₀ : ι → ℕ, ∀ r, r₀ ≤ r →
      eval (Nat.cast ∘ r) P ≤ eval (Nat.cast ∘ (r + s)) Q ∧
      eval (Nat.cast ∘ r) Q ≤ eval (Nat.cast ∘ (r + s)) P) : Q = 0 := by
  obtain ⟨rQ, hrQ⟩ := hQ; obtain ⟨s, rS, hrS⟩ := hshift
  refine eq_zero_of_eval_nat_ge (fun j ↦ max (rQ j) (rS j)) fun q hq ↦ le_antisymm ?_ ?_
  · simpa [hP0] using (hrS q (fun j ↦ le_trans (le_max_right _ _) (hq j))).2
  · exact (hrQ q q (fun j ↦ le_trans (le_max_left _ _) (hq j)) le_rfl).1

private lemma totalDegree_le_of_eventually_shift_le {ι : Type*} {P Q : MvPolynomial ι ℚ}
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hP : ∃ r₀ : ι → ℕ, ∀ r s : ι → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) P ∧ eval (Nat.cast ∘ r) P ≤ eval (Nat.cast ∘ s) P)
    (hQ : ∃ r₀ : ι → ℕ, ∀ r s : ι → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) Q ∧ eval (Nat.cast ∘ r) Q ≤ eval (Nat.cast ∘ s) Q)
    {s r₀ : ι → ℕ}
    (hPQ : ∀ r, r₀ ≤ r → eval (Nat.cast ∘ r) P ≤ eval (Nat.cast ∘ (r + s)) Q) :
    P.totalDegree ≤ Q.totalDegree := by
  let ones : ι → ℕ := fun _ ↦ 1
  have hlin : ∀ (F : MvPolynomial ι ℚ) (hc : 0 < eval (fun _ ↦ (1 : ℚ))
      (F.homogeneousComponent F.totalDegree)) (a : ι → ℕ),
      (aeval (fun j ↦ Polynomial.C (a j : ℚ) + (ones j : ℚ) • Polynomial.X) F).natDegree =
        F.totalDegree ∧ 0 <
      (aeval (fun j ↦ Polynomial.C (a j : ℚ) + (ones j : ℚ) • Polynomial.X) F).leadingCoeff :=
    fun F hc a ↦ by
      have hcf : (aeval (fun j ↦ Polynomial.C (a j : ℚ) +
          (ones j : ℚ) • Polynomial.X) F).coeff F.totalDegree =
          eval (fun _ ↦ (1 : ℚ)) (F.homogeneousComponent F.totalDegree) := by
        rw [coeff_aeval_linear_totalDegree]; simp [ones, Function.comp_def]
      have hd : (aeval (fun j ↦ Polynomial.C (a j : ℚ) +
          (ones j : ℚ) • Polynomial.X) F).natDegree = F.totalDegree :=
        le_antisymm (natDegree_aeval_linear_le _ _ _) (Polynomial.le_natDegree_of_ne_zero
          (hcf ▸ hc.ne'))
      exact ⟨hd, by rwa [Polynomial.leadingCoeff, hd, hcf]⟩
  obtain ⟨huP_deg, huP_lc⟩ := hlin P (eval_ones_homogeneousComponent_pos hP0 hP) r₀
  obtain ⟨hvQ_deg, hvQ_lc⟩ := hlin Q (eval_ones_homogeneousComponent_pos hQ0 hQ) (r₀ + s)
  rw [← huP_deg, ← hvQ_deg]
  refine (natDegree_le_and_leadingCoeff_le_of_eventually_le 0 huP_lc hvQ_lc fun t _ ↦ ?_).1
  rw [eval_aeval_linear_eq, eval_aeval_linear_eq, show (fun j ↦ (r₀ + s) j + t * ones j) =
    (fun j ↦ r₀ j + t * ones j) + s from _root_.funext fun j ↦ by dsimp; omega]
  exact hPQ _ (fun j ↦ Nat.le_add_right _ _)

/-- **Shift-equivalence invariance of total degree and top homogeneous component**: if
`P Q : MvPolynomial ι ℚ` are eventually nonnegative, eventually coordinatewise monotone, and
mutually shift-bounded (`P(r) ≤ Q(r + s)` and `Q(r) ≤ P(r + s)` for all sufficiently large
`r : ι → ℕ`), then `P.totalDegree = Q.totalDegree` and
`P.homogeneousComponent P.totalDegree = Q.homogeneousComponent Q.totalDegree`. -/
theorem totalDegree_eq_and_homogeneousComponent_eq_of_eventually_shift_le {ι : Type*}
    {P Q : MvPolynomial ι ℚ}
    (hP : ∃ r₀ : ι → ℕ, ∀ r s : ι → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) P ∧ eval (Nat.cast ∘ r) P ≤ eval (Nat.cast ∘ s) P)
    (hQ : ∃ r₀ : ι → ℕ, ∀ r s : ι → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) Q ∧ eval (Nat.cast ∘ r) Q ≤ eval (Nat.cast ∘ s) Q)
    (hshift : ∃ s r₀ : ι → ℕ, ∀ r, r₀ ≤ r →
      eval (Nat.cast ∘ r) P ≤ eval (Nat.cast ∘ (r + s)) Q ∧
      eval (Nat.cast ∘ r) Q ≤ eval (Nat.cast ∘ (r + s)) P) :
    P.totalDegree = Q.totalDegree ∧
      P.homogeneousComponent P.totalDegree = Q.homogeneousComponent Q.totalDegree := by
  by_cases hP0 : P = 0; · have hQ0 := eq_zero_of_shift_le_zero hP0 hQ hshift; subst hP0 hQ0; simp
  obtain ⟨s, r₀, hrs⟩ := hshift
  by_cases hQ0 : Q = 0
  · exact absurd (eq_zero_of_shift_le_zero hQ0 hP
      ⟨s, r₀, fun r hr ↦ ⟨(hrs r hr).2, (hrs r hr).1⟩⟩) hP0
  have hd : P.totalDegree = Q.totalDegree := le_antisymm
    (totalDegree_le_of_eventually_shift_le hP0 hQ0 hP hQ fun r hr ↦ (hrs r hr).1)
    (totalDegree_le_of_eventually_shift_le hQ0 hP0 hQ hP fun r hr ↦ (hrs r hr).2)
  refine ⟨hd, ?_⟩; rw [← sub_eq_zero]
  refine eq_zero_of_eval_nat_ge (0 : ι → ℕ) fun q _ ↦ ?_; rw [eval_sub, sub_eq_zero]
  have hone : ∀ (F G : MvPolynomial ι ℚ) (hFG : ∀ r, r₀ ≤ r →
      eval (Nat.cast ∘ r) F ≤ eval (Nat.cast ∘ (r + s)) G) (hdFG : F.totalDegree = G.totalDegree),
      eval (Nat.cast ∘ q) (F.homogeneousComponent F.totalDegree) ≤
        eval (Nat.cast ∘ q) (G.homogeneousComponent G.totalDegree) := fun F G hFG hdFG ↦ by
    have hc := coeff_le_of_natDegree_le_of_eventually_le 0 (natDegree_aeval_linear_le r₀ q F)
      (hdFG ▸ natDegree_aeval_linear_le (r₀ + s) q G) fun t _ ↦ by
        rw [eval_aeval_linear_eq, eval_aeval_linear_eq, show (fun j ↦ (r₀ + s) j + t * q j) =
          (fun j ↦ r₀ j + t * q j) + s from _root_.funext fun j ↦ by dsimp; omega]
        exact hFG _ (fun j ↦ Nat.le_add_right _ _)
    rw [coeff_aeval_linear_totalDegree] at hc
    conv_rhs at hc => rw [hdFG, coeff_aeval_linear_totalDegree]
    exact hc
  exact le_antisymm (hone P Q (fun r hr ↦ (hrs r hr).1) hd)
    (hone Q P (fun r hr ↦ (hrs r hr).2) hd.symm)

private noncomputable def permLexWeight {p : ℕ} (π : Equiv.Perm (Fin p)) (B : ℕ)
    (i : Fin p → ℕ) : ℕ := ∑ j : Fin p, i (π j) * B ^ (p - 1 - j.val)

private lemma permLexWeight_strictMono {p : ℕ} (π : Equiv.Perm (Fin p)) {n : Fin p → ℕ}
    {B : ℕ} (hB : 1 + ∑ j : Fin p, n j ≤ B) {i₁ i₂ : Fin p → ℕ}
    (hi₁ : ∀ j, i₁ j ≤ n j) (hlt : toLex (i₁ ∘ π) < toLex (i₂ ∘ π)) :
    permLexWeight π B i₁ < permLexWeight π B i₂ := by
  dsimp only [permLexWeight]; obtain ⟨j₀, hj₀_eq, hj₀_lt⟩ := hlt
  have hsplit : ∀ f : Fin p → ℕ, ∑ j : Fin p, f j =
      (∑ j ∈ Finset.univ.filter (· < j₀), f j) + f j₀ +
        ∑ j ∈ Finset.univ.filter (j₀ < ·), f j := fun f ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      show Finset.univ.erase j₀ = Finset.univ.filter (· < j₀) ∪ Finset.univ.filter (j₀ < ·) from
        by ext j; simp [Finset.mem_erase, Finset.mem_union, Finset.mem_filter],
      Finset.sum_union (Finset.disjoint_left.mpr fun j h₁ h₂ ↦
        lt_irrefl j (lt_trans (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2))]; omega
  rw [hsplit (fun j ↦ i₁ (π j) * B ^ (p - 1 - j.val)),
    hsplit (fun j ↦ i₂ (π j) * B ^ (p - 1 - j.val))]
  have hpre : (∑ j ∈ Finset.univ.filter (· < j₀), i₁ (π j) * B ^ (p - 1 - j.val)) =
      ∑ j ∈ Finset.univ.filter (· < j₀), i₂ (π j) * B ^ (p - 1 - j.val) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have heq : i₁ (π j) = i₂ (π j) := hj₀_eq j (Finset.mem_filter.mp hj).2
      rw [heq]
  have htail_lt : (∑ j ∈ Finset.univ.filter (j₀ < ·), i₁ (π j) * B ^ (p - 1 - j.val)) <
      B ^ (p - 1 - j₀.val) := by
    by_cases hp : j₀.val = p - 1
    · rw [Finset.filter_eq_empty_iff.mpr fun j _ ↦ by simp only [Fin.lt_def, not_lt]; omega,
        Finset.sum_empty, hp, Nat.sub_self, pow_zero]; exact Nat.zero_lt_one
    · have hj₀_lt_p : j₀.val < p - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt j₀.isLt) hp
      have hB_pos : 0 < B := by omega
      have hterm : ∑ j ∈ Finset.univ.filter (j₀ < ·), i₁ (π j) * B ^ (p - 1 - j.val) ≤
          (∑ j : Fin p, n j) * B ^ (p - 2 - j₀.val) :=
        (Finset.sum_le_sum (g := fun j ↦ i₁ (π j) * B ^ (p - 2 - j₀.val)) fun j hj ↦
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_pos
            (by have := (Finset.mem_filter.mp hj).2; omega))).trans (by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ ((Finset.sum_le_sum fun j _ ↦
            hi₁ (π j)).trans ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦
              Nat.zero_le _).trans_eq (Equiv.sum_comp π n))))
      exact lt_of_le_of_lt hterm (by
        rw [show B ^ (p - 1 - j₀.val) = B * B ^ (p - 2 - j₀.val) by
          rw [← pow_succ', show p - 2 - j₀.val + 1 = p - 1 - j₀.val by omega]]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hB_pos _))
  have hmid : i₁ (π j₀) * B ^ (p - 1 - j₀.val) + B ^ (p - 1 - j₀.val) ≤
      i₂ (π j₀) * B ^ (p - 1 - j₀.val) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj₀_lt)
  rw [hpre]; omega

private lemma natDegree_and_leadingCoeff_ringChoose_poly {e : ℕ} (he : 1 ≤ e) (c : ℚ) (m : ℕ) :
    (Ring.choose ((Polynomial.X : Polynomial ℚ) ^ e + Polynomial.C c) m).natDegree = m * e ∧
      (Ring.choose ((Polynomial.X : Polynomial ℚ) ^ e + Polynomial.C c) m).leadingCoeff =
        (m.factorial : ℚ)⁻¹ := by
  let q : Polynomial ℚ := Polynomial.X ^ e + Polynomial.C c
  let P : Polynomial ℚ := ∏ t ∈ Finset.range m, (q - Polynomial.C (t : ℚ))
  have hm : ∀ t : ℕ, (q - Polynomial.C (t : ℚ)).Monic := fun t ↦ by
    rw [show q - Polynomial.C (t : ℚ) = Polynomial.X ^ e + Polynomial.C (c - t) by
      simp [q, add_sub_assoc]]; exact Polynomial.monic_X_pow_add_C (c - t) (Nat.ne_of_gt he)
  have hpm : ∀ k : ℕ, (∏ t ∈ Finset.range k, (q - Polynomial.C (t : ℚ))).Monic := fun k ↦
    Polynomial.monic_prod_of_monic _ _ (fun t _ ↦ hm t)
  have hP_deg : P.natDegree = m * e := by
    dsimp only [P]; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Polynomial.Monic.natDegree_mul (hpm m) (hm m), ih,
        show q - Polynomial.C (m : ℚ) = Polynomial.X ^ e + Polynomial.C (c - m) by
          simp [q, add_sub_assoc], Polynomial.natDegree_X_pow_add_C, Nat.succ_mul]
  have hch_eq : Ring.choose q m = Polynomial.C ((m.factorial : ℚ)⁻¹) * P := by
    rw [← Polynomial.smul_eq_C_mul, ← show (m.factorial : ℚ) • Ring.choose q m = P by
      rw [show (m.factorial : ℚ) • Ring.choose q m = m.factorial • Ring.choose q m by
        simp [Algebra.smul_def], ← Ring.descPochhammer_eq_factorial_smul_choose,
        descPochhammer_smeval_eq_prod]; rfl,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  have hu : IsUnit ((m.factorial : ℚ)⁻¹) :=
    isUnit_iff_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero))
  rw [hch_eq, Polynomial.natDegree_C_mul_of_isUnit hu, Polynomial.leadingCoeff_C_mul_of_isUnit hu,
    hP_deg, (hpm m).leadingCoeff, mul_one]; exact ⟨rfl, rfl⟩

private lemma natDegree_and_leadingCoeff_prod_ringChoose_poly {ι : Type*} (s : Finset ι)
    {e : ι → ℕ} (he : ∀ j ∈ s, 1 ≤ e j) (c : ι → ℚ) (i : ι → ℕ) :
    (∏ j ∈ s, Ring.choose ((Polynomial.X : Polynomial ℚ) ^ e j + Polynomial.C (c j))
        (i j)).natDegree = (∑ j ∈ s, i j * e j) ∧
      (∏ j ∈ s, Ring.choose ((Polynomial.X : Polynomial ℚ) ^ e j + Polynomial.C (c j))
        (i j)).leadingCoeff = ∏ j ∈ s, ((i j).factorial : ℚ)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih_deg, ih_lc⟩ := ih fun j hj ↦ he j (Finset.mem_insert_of_mem hj)
    obtain ⟨ha_deg, ha_lc⟩ :=
      natDegree_and_leadingCoeff_ringChoose_poly (he a (Finset.mem_insert_self a s)) (c a) (i a)
    have hmul0 : (Ring.choose ((Polynomial.X : Polynomial ℚ) ^ e a + Polynomial.C (c a))
        (i a)).leadingCoeff * (∏ j ∈ s, Ring.choose ((Polynomial.X : Polynomial ℚ) ^ e j +
        Polynomial.C (c j)) (i j)).leadingCoeff ≠ 0 := by
      rw [ha_lc, ih_lc]; exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr
        (i a).factorial_ne_zero)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        inv_ne_zero (Nat.cast_ne_zero.mpr (i j).factorial_ne_zero))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      Polynomial.natDegree_mul' hmul0, Polynomial.leadingCoeff_mul' hmul0,
      ha_deg, ih_deg, ha_lc, ih_lc]; exact ⟨rfl, rfl⟩

private lemma nonempty_filter_ne_zero_of_sum_ne_zero {α M : Type*} [AddCommMonoid M]
    {S : Finset α} {a : α → ℚ} {b : α → M} [Module ℚ M] (hF0 : (∑ i ∈ S, a i • b i) ≠ 0) :
    (S.filter (fun i ↦ a i ≠ 0)).Nonempty := by
  by_contra h; refine hF0 (Finset.sum_eq_zero fun i hi ↦ ?_)
  rw [not_not.mp (Finset.filter_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp h) hi),
    zero_smul]

private noncomputable def shiftCurve {p : ℕ} (e d : Fin p → ℕ)
    (F : MvPolynomial (Fin p) ℚ) : Polynomial ℚ :=
  aeval (R := ℚ) (fun j ↦ (Polynomial.X : Polynomial ℚ) ^ e j + Polynomial.C (d j : ℚ)) F

private lemma eval_shiftCurve {p : ℕ} (e d : Fin p → ℕ) (F : MvPolynomial (Fin p) ℚ) (R : ℕ) :
    (shiftCurve e d F).eval (R : ℚ) = eval (Nat.cast ∘ fun j ↦ R ^ e j + d j) F := by
  change ((Polynomial.evalRingHom (R : ℚ)).comp (aeval (R := ℚ)
    (fun j ↦ (Polynomial.X : Polynomial ℚ) ^ e j + Polynomial.C (d j : ℚ))).toRingHom) F =
    eval (Nat.cast ∘ fun j ↦ R ^ e j + d j) F
  congr 1; apply MvPolynomial.ringHom_ext <;> simp

private lemma evalCurve_natDegree_leadingCoeff {p : ℕ} (π : Equiv.Perm (Fin p)) {n : Fin p → ℕ}
    {B : ℕ} (hB : 1 + ∑ j : Fin p, n j ≤ B) {e : Fin p → ℕ} (he_pos : ∀ j, 1 ≤ e j)
    (he_wt : ∀ i, (∑ j : Fin p, i j * e j) = permLexWeight π B i)
    {F : MvPolynomial (Fin p) ℚ} {a : (Fin p → ℕ) → ℚ}
    (hF : F = ∑ i ∈ Finset.Iic n,
      a i • ∏ j : Fin p, Ring.choose (X j + (i j : MvPolynomial (Fin p) ℚ)) (i j))
    {i₀ : Fin p → ℕ} (hi₀ : i₀ ∈ (Finset.Iic n).filter (fun i ↦ a i ≠ 0))
    (hmax : ∀ i ∈ (Finset.Iic n).filter (fun i ↦ a i ≠ 0), toLex (i ∘ π) ≤ toLex (i₀ ∘ π))
    (d : Fin p → ℕ) : (shiftCurve e d F).natDegree = permLexWeight π B i₀ ∧
      (shiftCurve e d F).leadingCoeff = a i₀ * ∏ j : Fin p, ((i₀ j).factorial : ℚ)⁻¹ := by
  let S := (Finset.Iic n).filter (fun i ↦ a i ≠ 0)
  let term : (Fin p → ℕ) → Polynomial ℚ := fun i ↦ a i • ∏ j : Fin p,
    Ring.choose ((Polynomial.X : Polynomial ℚ) ^ e j + Polynomial.C ((d j + i j : ℕ) : ℚ)) (i j)
  let φ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] Polynomial ℚ :=
    aeval (fun k ↦ (Polynomial.X : Polynomial ℚ) ^ e k + Polynomial.C (d k : ℚ))
  have hF_eval : shiftCurve e d F = ∑ i ∈ S, term i := by
    rw [hF, Finset.sum_filter]; simp only [shiftCurve, map_sum, map_smul, map_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hai
    · exact congrArg (a i • ·) (Finset.prod_congr rfl fun j _ ↦ by
        rw [Ring.map_choose φ, show φ (X j + (i j : MvPolynomial (Fin p) ℚ)) =
          (Polynomial.X : Polynomial ℚ) ^ e j + Polynomial.C ((d j + i j : ℕ) : ℚ) by
          simp [φ, map_add, map_natCast, add_assoc]])
    · simp [not_not.mp hai]
  have hterm : ∀ i : Fin p → ℕ, a i ≠ 0 → (term i).natDegree = permLexWeight π B i ∧
      (term i).leadingCoeff = a i * ∏ j : Fin p, ((i j).factorial : ℚ)⁻¹ := fun i hai ↦ by
    obtain ⟨hpd, hplc⟩ := natDegree_and_leadingCoeff_prod_ringChoose_poly Finset.univ
      (fun j _ ↦ he_pos j) (fun j ↦ ((d j + i j : ℕ) : ℚ)) i
    have hu : IsUnit (a i) := isUnit_iff_ne_zero.mpr hai; dsimp only [term]
    rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, Polynomial.natDegree_C_mul_of_isUnit hu,
      Polynomial.leadingCoeff_C_mul_of_isUnit hu, hpd, hplc, he_wt]; exact ⟨rfl, rfl⟩
  obtain ⟨hi₀_deg, hi₀_lc⟩ := hterm i₀ (Finset.mem_filter.mp hi₀).2
  have hi₀_ne : term i₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by
    rw [hi₀_lc]; exact mul_ne_zero (Finset.mem_filter.mp hi₀).2 (Finset.prod_ne_zero_iff.mpr
      fun j _ ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (i₀ j).factorial_ne_zero)))
  rw [hF_eval, ← Finset.add_sum_erase S term hi₀]
  have hdeg_lt : (∑ i ∈ S.erase i₀, term i).degree < (term i₀).degree := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff
      (bot_lt_iff_ne_bot.mpr (Polynomial.degree_eq_bot.not.mpr hi₀_ne))).mpr fun i hi ↦ ?_)
    have hm := Finset.mem_erase.mp hi; refine Polynomial.degree_lt_degree ?_
    rw [(hterm i (Finset.mem_filter.mp hm.2).2).1, hi₀_deg]
    exact permLexWeight_strictMono π hB (Finset.mem_Iic.mp (Finset.mem_filter.mp hm.2).1)
      (lt_of_le_of_ne (hmax i hm.2) fun heq ↦ hm.1
        (by ext j; simpa using congrFun (congrArg ofLex heq) (π.symm j)))
  exact ⟨(Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt).trans hi₀_deg,
    (Polynomial.leadingCoeff_add_of_degree_lt' hdeg_lt).trans hi₀_lc⟩

private lemma shiftCurve_leadingCoeff_pos {p : ℕ} {e rH : Fin p → ℕ}
    {H : MvPolynomial (Fin p) ℚ} {c : ℚ} (hc : ∀ d, (shiftCurve e d H).leadingCoeff = c)
    (hc0 : c ≠ 0) (hrH : ∀ r s : Fin p → ℕ, rH ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) H ∧ eval (Nat.cast ∘ r) H ≤ eval (Nat.cast ∘ s) H)
    (d : Fin p → ℕ) : 0 < (shiftCurve e d H).leadingCoeff := by
  have hnn : 0 ≤ (shiftCurve e (fun j ↦ max (rH j) (d j)) H).leadingCoeff :=
    leadingCoeff_nonneg_of_eventually_nonneg 0 fun R _ ↦ by
      rw [eval_shiftCurve]
      exact (hrH _ _ (fun j ↦ le_trans (le_max_left _ _) (Nat.le_add_left _ _)) le_rfl).1
  rw [hc]; rw [hc] at hnn; exact lt_of_le_of_ne hnn hc0.symm

private lemma permLex_degree_coeff_le {p : ℕ} {π : Equiv.Perm (Fin p)} {B : ℕ}
    {e s rS : Fin p → ℕ} {F G : MvPolynomial (Fin p) ℚ} {iF iG : Fin p → ℕ} {cF cG : ℚ}
    (hF : (shiftCurve e rS F).natDegree = permLexWeight π B iF ∧
      (shiftCurve e rS F).leadingCoeff = cF ∧ 0 < (shiftCurve e rS F).leadingCoeff)
    (hG : (shiftCurve e (rS + s) G).natDegree = permLexWeight π B iG ∧
      (shiftCurve e (rS + s) G).leadingCoeff = cG ∧ 0 < (shiftCurve e (rS + s) G).leadingCoeff)
    (hFG : ∀ r, rS ≤ r → eval (Nat.cast ∘ r) F ≤ eval (Nat.cast ∘ (r + s)) G) :
    permLexWeight π B iF ≤ permLexWeight π B iG ∧ (iF = iG → cF ≤ cG) := by
  obtain ⟨hdeg, hlc⟩ := natDegree_le_and_leadingCoeff_le_of_eventually_le 0 hF.2.2 hG.2.2
    fun R _ ↦ by
      rw [eval_shiftCurve, eval_shiftCurve, show (fun j ↦ R ^ e j + (rS + s) j) =
        (fun j ↦ R ^ e j + rS j) + s from _root_.funext fun j ↦ by dsimp; omega]
      exact hFG _ (fun j ↦ Nat.le_add_left _ _)
  exact ⟨hF.1 ▸ hG.1 ▸ hdeg, fun heq ↦ hF.2.1 ▸ hG.2.1 ▸ hlc (by rw [hF.1, hG.1, heq])⟩

/-- **Permuted-lexicographic leading shifted-binomial invariance** (explicit expansion form):
suppose `P Q : MvPolynomial (Fin p) ℚ` are eventually nonnegative, eventually coordinatewise
monotone, and mutually shift-bounded (`P(r) ≤ Q(r + s)` and `Q(r) ≤ P(r + s)` for sufficiently
large `r : Fin p → ℕ`), with `P ≠ 0`. Given `upperChooseProd` expansions of `P` and `Q` over
`Finset.Iic n` and a permutation `π : Equiv.Perm (Fin p)`, the `<_π`-maximal nonzero multi-indices
of `P` and `Q` coincide and have the same positive coefficient. -/
theorem permLex_max_upperChoose_eq_of_eventually_shift_le {p : ℕ} (π : Equiv.Perm (Fin p))
    {P Q : MvPolynomial (Fin p) ℚ} (hP0 : P ≠ 0) {n : Fin p → ℕ} {aP aQ : (Fin p → ℕ) → ℚ}
    (hP_eq : P = ∑ i ∈ Finset.Iic n,
      aP i • ∏ j : Fin p, Ring.choose (X j + (i j : MvPolynomial (Fin p) ℚ)) (i j))
    (hQ_eq : Q = ∑ i ∈ Finset.Iic n,
      aQ i • ∏ j : Fin p, Ring.choose (X j + (i j : MvPolynomial (Fin p) ℚ)) (i j))
    (hP : ∃ r₀ : Fin p → ℕ, ∀ r s : Fin p → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) P ∧ eval (Nat.cast ∘ r) P ≤ eval (Nat.cast ∘ s) P)
    (hQ : ∃ r₀ : Fin p → ℕ, ∀ r s : Fin p → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) Q ∧ eval (Nat.cast ∘ r) Q ≤ eval (Nat.cast ∘ s) Q)
    (hshift : ∃ s r₀ : Fin p → ℕ, ∀ r, r₀ ≤ r →
      eval (Nat.cast ∘ r) P ≤ eval (Nat.cast ∘ (r + s)) Q ∧
      eval (Nat.cast ∘ r) Q ≤ eval (Nat.cast ∘ (r + s)) P) :
    ∃ i₀ ∈ Finset.Iic n, aP i₀ ≠ 0 ∧ aP i₀ = aQ i₀ ∧
      (∀ i ∈ Finset.Iic n, aP i ≠ 0 → toLex (i ∘ π) ≤ toLex (i₀ ∘ π)) ∧
      (∀ i ∈ Finset.Iic n, aQ i ≠ 0 → toLex (i ∘ π) ≤ toLex (i₀ ∘ π)) := by
  obtain ⟨rP, hrP⟩ := hP; obtain ⟨rQ, hrQ⟩ := hQ; obtain ⟨s, rS, hrS⟩ := hshift
  have hQ0 : Q ≠ 0 := fun h0 ↦ hP0 (eq_zero_of_shift_le_zero h0 ⟨rP, hrP⟩
    ⟨s, rS, fun r hr ↦ ⟨(hrS r hr).2, (hrS r hr).1⟩⟩)
  obtain ⟨iP, hiP_mem, hiP_max⟩ := Finset.exists_max_image
    ((Finset.Iic n).filter (fun i ↦ aP i ≠ 0)) (fun i ↦ toLex (i ∘ π))
    (nonempty_filter_ne_zero_of_sum_ne_zero (hP_eq ▸ hP0))
  obtain ⟨iQ, hiQ_mem, hiQ_max⟩ := Finset.exists_max_image
    ((Finset.Iic n).filter (fun i ↦ aQ i ≠ 0)) (fun i ↦ toLex (i ∘ π))
    (nonempty_filter_ne_zero_of_sum_ne_zero (hQ_eq ▸ hQ0))
  let B := 1 + ∑ j : Fin p, n j; let e : Fin p → ℕ := fun j ↦ B ^ (p - 1 - (π.symm j).val)
  have he_pos : ∀ j : Fin p, 1 ≤ e j := fun j ↦ Nat.one_le_pow _ B (by omega)
  have he_wt : ∀ i : Fin p → ℕ, (∑ j : Fin p, i j * e j) = permLexWeight π B i := fun i ↦ by
    dsimp only [permLexWeight, e]; simpa only [Equiv.symm_apply_apply] using
      (Equiv.sum_comp π (fun j ↦ i j * B ^ (p - 1 - (π.symm j).val))).symm
  have hP_ev := evalCurve_natDegree_leadingCoeff π le_rfl he_pos he_wt hP_eq hiP_mem hiP_max
  have hQ_ev := evalCurve_natDegree_leadingCoeff π le_rfl he_pos he_wt hQ_eq hiQ_mem hiQ_max
  have hfac_pos : ∀ i : Fin p → ℕ, (0 : ℚ) < ∏ j : Fin p, ((i j).factorial : ℚ)⁻¹ := fun i ↦
    Finset.prod_pos fun j _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (i j).factorial_pos)
  have hposP := shiftCurve_leadingCoeff_pos (fun d ↦ (hP_ev d).2)
    (mul_ne_zero (Finset.mem_filter.mp hiP_mem).2 (hfac_pos iP).ne') hrP
  have hposQ := shiftCurve_leadingCoeff_pos (fun d ↦ (hQ_ev d).2)
    (mul_ne_zero (Finset.mem_filter.mp hiQ_mem).2 (hfac_pos iQ).ne') hrQ
  obtain ⟨hwtPQ, hlcPQ⟩ := permLex_degree_coeff_le ⟨(hP_ev rS).1, (hP_ev rS).2, hposP rS⟩
    ⟨(hQ_ev (rS + s)).1, (hQ_ev (rS + s)).2, hposQ (rS + s)⟩ fun r hr ↦ (hrS r hr).1
  obtain ⟨hwtQP, hlcQP⟩ := permLex_degree_coeff_le ⟨(hQ_ev rS).1, (hQ_ev rS).2, hposQ rS⟩
    ⟨(hP_ev (rS + s)).1, (hP_ev (rS + s)).2, hposP (rS + s)⟩ fun r hr ↦ (hrS r hr).2
  have hwt_eq : permLexWeight π B iP = permLexWeight π B iQ := le_antisymm hwtPQ hwtQP
  have hiPQ : iP = iQ := by
    rcases lt_trichotomy (toLex (iP ∘ π)) (toLex (iQ ∘ π)) with hlt | heq | hgt
    · exact absurd (permLexWeight_strictMono π le_rfl
        (Finset.mem_Iic.mp (Finset.mem_filter.mp hiP_mem).1) hlt) (by omega)
    · ext j; simpa using congrFun (congrArg ofLex heq) (π.symm j)
    · exact absurd (permLexWeight_strictMono π le_rfl
        (Finset.mem_Iic.mp (Finset.mem_filter.mp hiQ_mem).1) hgt) (by omega)
  subst hiPQ
  exact ⟨iP, (Finset.mem_filter.mp hiP_mem).1, (Finset.mem_filter.mp hiP_mem).2,
    mul_right_cancel₀ (hfac_pos iP).ne' (le_antisymm (hlcPQ rfl) (hlcQP rfl)),
    fun i hi hai ↦ hiP_max i (Finset.mem_filter.mpr ⟨hi, hai⟩),
    fun i hi hai ↦ hiQ_max i (Finset.mem_filter.mpr ⟨hi, hai⟩)⟩

/-- **Permuted-lexicographic leading shifted-binomial invariance for numerical polynomials**:
under the hypotheses of `permLex_max_upperChoose_eq_of_eventually_shift_le`, when `P` and `Q` are
numerical polynomials with `∀ j, P.degreeOf j ≤ n j` and `∀ j, Q.degreeOf j ≤ n j`, their unique
integer `upperChooseProd` expansions over `Finset.Iic n` share the same `<_π`-maximal nonzero
multi-index `i₀` and the same nonzero integer coefficient `aP i₀ = aQ i₀`. -/
theorem exists_permLex_max_upperChoose_eq_of_eventually_shift_le {p : ℕ} (π : Equiv.Perm (Fin p))
    {P Q : MvPolynomial (Fin p) ℚ} (hP0 : P ≠ 0)
    (hPnum : IsNumericalPoly P) (hQnum : IsNumericalPoly Q)
    {n : Fin p → ℕ} (hPn : ∀ j, P.degreeOf j ≤ n j) (hQn : ∀ j, Q.degreeOf j ≤ n j)
    (hP : ∃ r₀ : Fin p → ℕ, ∀ r s : Fin p → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) P ∧ eval (Nat.cast ∘ r) P ≤ eval (Nat.cast ∘ s) P)
    (hQ : ∃ r₀ : Fin p → ℕ, ∀ r s : Fin p → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ eval (Nat.cast ∘ r) Q ∧ eval (Nat.cast ∘ r) Q ≤ eval (Nat.cast ∘ s) Q)
    (hshift : ∃ s r₀ : Fin p → ℕ, ∀ r, r₀ ≤ r →
      eval (Nat.cast ∘ r) P ≤ eval (Nat.cast ∘ (r + s)) Q ∧
      eval (Nat.cast ∘ r) Q ≤ eval (Nat.cast ∘ (r + s)) P) :
    ∃ (aP aQ : (Fin p → ℕ) → ℤ) (i₀ : Fin p → ℕ),
      (∀ i, i ∉ Finset.Iic n → aP i = 0) ∧ (∀ i, i ∉ Finset.Iic n → aQ i = 0) ∧
      P = ∑ i ∈ Finset.Iic n,
        (aP i : ℚ) • ∏ j : Fin p, Ring.choose (X j + (i j : MvPolynomial (Fin p) ℚ)) (i j) ∧
      Q = ∑ i ∈ Finset.Iic n,
        (aQ i : ℚ) • ∏ j : Fin p, Ring.choose (X j + (i j : MvPolynomial (Fin p) ℚ)) (i j) ∧
      i₀ ∈ Finset.Iic n ∧ aP i₀ ≠ 0 ∧ aP i₀ = aQ i₀ ∧
      (∀ i ∈ Finset.Iic n, aP i ≠ 0 → toLex (i ∘ π) ≤ toLex (i₀ ∘ π)) ∧
      (∀ i ∈ Finset.Iic n, aQ i ≠ 0 → toLex (i ∘ π) ≤ toLex (i₀ ∘ π)) := by
  obtain ⟨aP, ⟨haP_supp, haP_eq⟩, _⟩ := hPnum.existsUnique_upperChooseProd_sum_Iic hPn
  obtain ⟨aQ, ⟨haQ_supp, haQ_eq⟩, _⟩ := hQnum.existsUnique_upperChooseProd_sum_Iic hQn
  obtain ⟨i₀, hi₀_mem, hi₀_ne, hi₀_eq, hmaxP, hmaxQ⟩ :=
    permLex_max_upperChoose_eq_of_eventually_shift_le π hP0 haP_eq haQ_eq hP hQ hshift
  exact ⟨aP, aQ, i₀, haP_supp, haQ_supp, haP_eq, haQ_eq, hi₀_mem,
    by exact_mod_cast hi₀_ne, by exact_mod_cast hi₀_eq,
    fun i hi hai ↦ hmaxP i hi (by exact_mod_cast hai),
    fun i hi hai ↦ hmaxQ i hi (by exact_mod_cast hai)⟩

end EventuallyMono

/-! ### Non-vacuity and sharpness witnesses -/
section Witnesses
/-- Positive numerical polynomial witness in `MvPolynomial (Fin 2) ℚ`:
`upperChooseProd ℚ (Finsupp.single 0 2) = Ring.choose (X 0 + 2) 2`. -/
theorem isNumericalPoly_upperChooseProd_single_witness :
    IsNumericalPoly (upperChooseProd ℚ (Finsupp.single (0 : Fin 2) 2)) :=
  isNumericalPoly_upperChooseProd _

/-- Negative numerical polynomial witness: `C (2⁻¹ : ℚ)` is not numerical. -/
theorem not_isNumericalPoly_C_inv_two {ι : Type*} :
    ¬ IsNumericalPoly (C (2⁻¹ : ℚ) : MvPolynomial ι ℚ) :=
  isNumericalPoly_iff_mem_mvIntValuedInt.not.mpr (C_inv_two_notMem_mvIntValued ι)

/-- Sharpness witness for `totalDegree_eval_diag_eq_of_eventually_mono`: without eventual
coordinatewise monotonicity, `(X 0 - X 1) ^ 2` vanishes identically on the diagonal. -/
theorem eval_diag_natDegree_lt_totalDegree_witness :
    let P : MvPolynomial (Fin 2) ℚ := (X 0 - X 1) ^ 2
    (aeval (fun _ ↦ (Polynomial.X : Polynomial ℚ)) P).natDegree < P.totalDegree := by
  intro P; have hlb := natDegree_aeval_linear_le ![0, 0] ![1, 0] P
  have heval : aeval (fun j : Fin 2 ↦
      Polynomial.C ((![0, 0] j : ℕ) : ℚ) + ((![1, 0] j : ℕ) : ℚ) • Polynomial.X) P =
      Polynomial.X ^ 2 := by simp [P, map_pow, map_sub, aeval_X]
  rw [heval, Polynomial.natDegree_X_pow] at hlb
  rw [show aeval (fun _ ↦ (Polynomial.X : Polynomial ℚ)) P = 0 by simp [P]]
  simp only [Polynomial.natDegree_zero]; omega

/-- Concrete shift-equivalence witness for
`totalDegree_eq_and_homogeneousComponent_eq_of_eventually_shift_le`: `(X 0 + 1) * (X 1 + 1)` and
`X 0 * X 1` in `MvPolynomial (Fin 2) ℚ`. -/
theorem shift_equiv_totalDegree_and_topHomogeneous_witness :
    let P : MvPolynomial (Fin 2) ℚ := (X 0 + 1) * (X 1 + 1)
    let Q : MvPolynomial (Fin 2) ℚ := X 0 * X 1
    P.totalDegree = Q.totalDegree ∧
      P.homogeneousComponent P.totalDegree = Q.homogeneousComponent Q.totalDegree := by
  intro P Q; refine totalDegree_eq_and_homogeneousComponent_eq_of_eventually_shift_le ?_ ?_ ?_
  · refine ⟨0, fun r s _ hrs ↦ ?_⟩; have hr1 : (0 : ℚ) ≤ r 1 + 1 := by positivity
    simpa [P] using ⟨mul_nonneg (by positivity) hr1, mul_le_mul
      (by exact_mod_cast Nat.add_le_add_right (hrs 0) 1)
      (by exact_mod_cast Nat.add_le_add_right (hrs 1) 1) hr1 (by positivity)⟩
  · refine ⟨0, fun r s _ hrs ↦ ?_⟩; have hr1 : (0 : ℚ) ≤ r 1 := Nat.cast_nonneg _
    simpa [Q] using ⟨mul_nonneg (Nat.cast_nonneg _) hr1,
      mul_le_mul (Nat.cast_le.mpr (hrs 0)) (Nat.cast_le.mpr (hrs 1)) hr1 (Nat.cast_nonneg _)⟩
  · refine ⟨fun _ ↦ 1, 0, fun r _ ↦ ?_⟩
    have hr0 : (0 : ℚ) ≤ r 0 := Nat.cast_nonneg _; have hr1 : (0 : ℚ) ≤ r 1 := Nat.cast_nonneg _
    simp only [P, Q, map_mul, map_add, map_one, eval_X, Function.comp_def, Pi.add_apply,
      Nat.cast_add, Nat.cast_one]; exact ⟨le_rfl, by nlinarith⟩
end Witnesses
end MvPolynomial
