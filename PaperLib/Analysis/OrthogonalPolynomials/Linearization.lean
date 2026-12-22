module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Mathlib.Algebra.Polynomial.Sequence

/-!
# Degree-Graded Polynomial Linearization and Dougall's Gegenbauer Formula

Develops product linearization for degree-graded univariate polynomial bases and Dougall's
closed-form linearization formula for Gegenbauer (ultraspherical) polynomials under standard Lean
axioms:
1. `Polynomial.DegreeGradedBasis` and `Polynomial.linearizationCoeff` over an arbitrary field `K`:
   linear independence, finite bases of `Polynomial.degreeLE K d`, unique product expansion,
   commutativity symmetry, unit laws, associativity, and evaluation-at-`1` sum-to-`1` and exact
   `ℓ¹`-normalization identities.
2. Real rising factorials `Polynomial.realPochhammer` and Dougall's (1919) Gegenbauer linearization
   formula `Polynomial.gegenbauerPoly_mul_eq_sum_dougall` for all `-1 / 2 < lam` with `lam ≠ 0`,
   together with coefficient nonnegativity for `0 < lam` and the three-term recurrence
   `Polynomial.gegenbauerDougallCoeff_recurrence`.

## Main declarations

* `Polynomial.DegreeGradedBasis`, `Polynomial.DegreeGradedBasis.basisDegreeLE`,
  `Polynomial.linearizationCoeff`, `Polynomial.mul_eq_sum_linearizationCoeff`,
  `Polynomial.eval_mul_eq_sum_linearizationCoeff`,
  `Polynomial.linearizationCoeff_eq_of_mul_eq_sum`, `Polynomial.linearizationCoeff_symm`,
  `Polynomial.sum_linearizationCoeff_assoc`, `Polynomial.sum_linearizationCoeff_eq_one`,
  `Polynomial.sum_abs_linearizationCoeff_eq_one`.
* `Polynomial.realPochhammer`, `Polynomial.gegenbauerDougallCoeff`,
  `Polynomial.gegenbauerDougallCoeff_nonneg`, `Polynomial.gegenbauerDougallCoeff_recurrence`,
  `Polynomial.gegenbauerPoly_mul_eq_sum_dougall`.

## References

* Maxime Breden, *A posteriori validation of generalized polynomial chaos expansions*,
  arXiv:2203.02404 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset

namespace Polynomial

/-! ### Section 1: Degree-Graded Polynomial Bases and Linearization Coefficients -/

section DegreeGradedBasis

/-- A sequence `φ : ℕ → K[X]` over a field `K` with each `φ n ≠ 0` of exact natural degree `n`. -/
structure DegreeGradedBasis (K : Type*) [Field K] (φ : ℕ → K[X]) : Prop where
  /-- Every basis polynomial `φ n` is nonzero. -/
  ne_zero : ∀ n : ℕ, φ n ≠ 0
  /-- The `n`-th basis polynomial `φ n` has exact natural degree `n`. -/
  natDegree_eq : ∀ n : ℕ, (φ n).natDegree = n

/-- Characterization of `DegreeGradedBasis` by nonvanishing and exact degree. -/
theorem degreeGradedBasis_iff {K : Type*} [Field K] {φ : ℕ → K[X]} :
    DegreeGradedBasis K φ ↔ (∀ n : ℕ, φ n ≠ 0) ∧ ∀ n : ℕ, (φ n).natDegree = n :=
  ⟨fun h ↦ ⟨h.ne_zero, h.natDegree_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

section FieldAPI

variable {K : Type*} [Field K] {φ : ℕ → K[X]}

/-- Every `φ n` in a `DegreeGradedBasis` has `WithBot ℕ`-valued degree `n`. -/
theorem DegreeGradedBasis.degree_eq (hφ : DegreeGradedBasis K φ) (n : ℕ) :
    (φ n).degree = (n : WithBot ℕ) := by
  rw [degree_eq_natDegree (hφ.ne_zero n), hφ.natDegree_eq]

/-- Membership of `φ n` in `Polynomial.degreeLE K d` for `n ≤ d`. -/
theorem DegreeGradedBasis.mem_degreeLE (hφ : DegreeGradedBasis K φ) {n d : ℕ} (hnd : n ≤ d) :
    φ n ∈ Polynomial.degreeLE K d := by
  rw [Polynomial.mem_degreeLE, hφ.degree_eq]; exact WithBot.coe_le_coe.mpr hnd

/-- The product `φ m * φ n` lies in `Polynomial.degreeLE K (m + n)`. -/
theorem DegreeGradedBasis.mul_mem_degreeLE (hφ : DegreeGradedBasis K φ) (m n : ℕ) :
    φ m * φ n ∈ Polynomial.degreeLE K (m + n) := by
  rw [Polynomial.mem_degreeLE]; exact (degree_mul_le _ _).trans (by rw [hφ.degree_eq, hφ.degree_eq])

/-- Viewing a `DegreeGradedBasis` as a `Polynomial.Sequence`. -/
def DegreeGradedBasis.toSequence (hφ : DegreeGradedBasis K φ) : Polynomial.Sequence K where
  elems' := φ
  degree_eq' := hφ.degree_eq

/-- A degree-graded polynomial family over a field `K` is `K`-linearly independent. -/
theorem linearIndependent_degreeGradedBasis (hφ : DegreeGradedBasis K φ) :
    LinearIndependent K φ := hφ.toSequence.linearIndependent

private lemma linearIndependent_degreeGradedBasis_fin (hφ : DegreeGradedBasis K φ) (d : ℕ) :
    LinearIndependent K (fun i : Fin (d + 1) ↦
      (⟨φ i.val, hφ.mem_degreeLE (Nat.le_of_lt_succ i.isLt)⟩ : Polynomial.degreeLE K d)) := by
  rw [linearIndependent_iff']; intro s g hg i hi
  have hg' : ∑ j ∈ s.map ⟨Fin.val, Fin.val_injective⟩,
      (fun n ↦ if h : n < d + 1 then g ⟨n, h⟩ else 0) j • φ j = 0 := by
    have hval := congrArg Subtype.val hg
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at hval
    rw [sum_map]
    exact (sum_congr rfl fun j _ ↦ by simp [j.isLt]).trans hval
  have h0 := linearIndependent_iff'.mp (linearIndependent_degreeGradedBasis hφ) _ _ hg' i.val
    (mem_map.mpr ⟨i, hi, rfl⟩)
  simp only [i.isLt, ↓reduceDIte] at h0; exact h0

private lemma top_le_span_degreeGradedBasis_fin (hφ : DegreeGradedBasis K φ) (d : ℕ) :
    ⊤ ≤ Submodule.span K (Set.range fun i : Fin (d + 1) ↦
      (⟨φ i.val, hφ.mem_degreeLE (Nat.le_of_lt_succ i.isLt)⟩ : Polynomial.degreeLE K d)) := by
  have hspan := hφ.toSequence.span_degreeLE (m := d) fun i _ ↦
    IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr (hφ.ne_zero i))
  intro x _
  have hx : (x : K[X]) ∈ Submodule.span K (φ '' Set.Iic d) := hspan.symm ▸ x.property
  have himg : φ '' Set.Iic d = (Polynomial.degreeLE K d).subtype '' Set.range
      (fun i : Fin (d + 1) ↦
        (⟨φ i.val, hφ.mem_degreeLE (Nat.le_of_lt_succ i.isLt)⟩ : Polynomial.degreeLE K d)) := by
    ext p; simp only [Set.mem_image, Set.mem_Iic, Set.mem_range, Submodule.coe_subtype,
      exists_exists_eq_and]
    exact ⟨fun ⟨i, hi, hp⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, hp⟩,
      fun ⟨i, hp⟩ ↦ ⟨i.val, Nat.le_of_lt_succ i.isLt, hp⟩⟩
  rw [himg, ← Submodule.map_span] at hx; rcases hx with ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy

/-- Finite basis `{φ 0, …, φ d}` of `Polynomial.degreeLE K d` induced by a `DegreeGradedBasis`. -/
def DegreeGradedBasis.basisDegreeLE (hφ : DegreeGradedBasis K φ) (d : ℕ) :
    Module.Basis (Fin (d + 1)) K (Polynomial.degreeLE K d) :=
  Module.Basis.mk (linearIndependent_degreeGradedBasis_fin hφ d)
    (top_le_span_degreeGradedBasis_fin hφ d)

@[simp, grind =]
theorem DegreeGradedBasis.coe_basisDegreeLE_apply (hφ : DegreeGradedBasis K φ) (d : ℕ)
    (i : Fin (d + 1)) : ((hφ.basisDegreeLE d i : Polynomial.degreeLE K d) : K[X]) = φ i.val := by
  simp [DegreeGradedBasis.basisDegreeLE]

/-- The `k`-th linearization coefficient in `φ m * φ n = ∑ k, c(m, n, k) • φ k`, `0` for
`m + n < k`. -/
def linearizationCoeff (φ : ℕ → K[X]) (hφ : DegreeGradedBasis K φ) (m n k : ℕ) : K :=
  if hk : k ≤ m + n then
    (hφ.basisDegreeLE (m + n)).repr ⟨φ m * φ n, hφ.mul_mem_degreeLE m n⟩ ⟨k, Nat.lt_succ_of_le hk⟩
  else 0

theorem linearizationCoeff_def (φ : ℕ → K[X]) (hφ : DegreeGradedBasis K φ) (m n k : ℕ) :
    linearizationCoeff φ hφ m n k =
      if hk : k ≤ m + n then
        (hφ.basisDegreeLE (m + n)).repr ⟨φ m * φ n, hφ.mul_mem_degreeLE m n⟩
          ⟨k, Nat.lt_succ_of_le hk⟩
      else 0 := by rfl

/-- Coordinate expression for `linearizationCoeff` when `k ≤ m + n`. -/
theorem linearizationCoeff_of_le (hφ : DegreeGradedBasis K φ) {m n k : ℕ} (hk : k ≤ m + n) :
    linearizationCoeff φ hφ m n k =
      (hφ.basisDegreeLE (m + n)).repr ⟨φ m * φ n, hφ.mul_mem_degreeLE m n⟩
        ⟨k, Nat.lt_succ_of_le hk⟩ := by simp [linearizationCoeff_def, hk]

@[simp, grind =]
theorem linearizationCoeff_of_gt (hφ : DegreeGradedBasis K φ) {m n k : ℕ} (hk : m + n < k) :
    linearizationCoeff φ hφ m n k = 0 := by simp [linearizationCoeff_def, Nat.not_le_of_gt hk]

/-- Product expansion `φ m * φ n = ∑ k ∈ range (m + n + 1), C (linearizationCoeff ...) * φ k`. -/
theorem mul_eq_sum_linearizationCoeff (hφ : DegreeGradedBasis K φ) (m n : ℕ) :
    φ m * φ n = ∑ k ∈ range (m + n + 1), C (linearizationCoeff φ hφ m n k) * φ k := by
  have h := congrArg Subtype.val
    ((hφ.basisDegreeLE (m + n)).sum_repr ⟨φ m * φ n, hφ.mul_mem_degreeLE m n⟩)
  rw [Submodule.coe_sum] at h
  have hcongr : ∑ i : Fin (m + n + 1),
      (((hφ.basisDegreeLE (m + n)).repr ⟨φ m * φ n, hφ.mul_mem_degreeLE m n⟩ i •
        hφ.basisDegreeLE (m + n) i : Polynomial.degreeLE K (m + n)) : K[X]) =
      ∑ i : Fin (m + n + 1), C (linearizationCoeff φ hφ m n i.val) * φ i.val :=
    sum_congr rfl fun i _ ↦ by
      simp [smul_eq_C_mul, linearizationCoeff_of_le hφ (Nat.le_of_lt_succ i.isLt)]
  exact h.symm.trans (hcongr.trans
    (Fin.sum_univ_eq_sum_range (fun k ↦ C (linearizationCoeff φ hφ m n k) * φ k) (m + n + 1)))

/-- Pointwise evaluation form of `mul_eq_sum_linearizationCoeff`. -/
theorem eval_mul_eq_sum_linearizationCoeff (hφ : DegreeGradedBasis K φ) (m n : ℕ) (x : K) :
    (φ m).eval x * (φ n).eval x =
      ∑ k ∈ range (m + n + 1), linearizationCoeff φ hφ m n k * (φ k).eval x := by
  simpa using congrArg (evalRingHom x) (mul_eq_sum_linearizationCoeff hφ m n)

private lemma mul_eq_sum_linearizationCoeff_of_le (hφ : DegreeGradedBasis K φ) {m n d : ℕ}
    (hd : m + n ≤ d) :
    φ m * φ n = ∑ k ∈ range (d + 1), C (linearizationCoeff φ hφ m n k) * φ k := by
  rw [mul_eq_sum_linearizationCoeff hφ m n]
  refine sum_subset (range_mono (Nat.succ_le_succ hd)) fun k _ hknot ↦ ?_
  have hgt : m + n < k := by simp only [mem_range, not_lt] at hknot; omega
  simp [linearizationCoeff_of_gt hφ hgt]

/-- Uniqueness of linearization coefficients from any expansion of `φ m * φ n`. -/
theorem linearizationCoeff_eq_of_mul_eq_sum (hφ : DegreeGradedBasis K φ) {c : ℕ → K} {m n : ℕ}
    (hsum : φ m * φ n = ∑ k ∈ range (m + n + 1), C (c k) * φ k) {k : ℕ} (hk : k ≤ m + n) :
    linearizationCoeff φ hφ m n k = c k := by
  have hdiff : ∑ j ∈ range (m + n + 1), (linearizationCoeff φ hφ m n j - c j) • φ j = 0 := by
    simp only [sub_smul, sum_sub_distrib, smul_eq_C_mul, ← mul_eq_sum_linearizationCoeff hφ m n,
      ← hsum, sub_self]
  exact sub_eq_zero.mp (linearIndependent_iff'.mp (linearIndependent_degreeGradedBasis hφ)
    (range (m + n + 1)) _ hdiff k (mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- Commutativity symmetry `linearizationCoeff φ hφ m n k = linearizationCoeff φ hφ n m k`. -/
theorem linearizationCoeff_symm (hφ : DegreeGradedBasis K φ) (m n k : ℕ) :
    linearizationCoeff φ hφ m n k = linearizationCoeff φ hφ n m k := by
  by_cases hk : k ≤ m + n
  · exact linearizationCoeff_eq_of_mul_eq_sum hφ
      (by rw [mul_comm, mul_eq_sum_linearizationCoeff hφ n m, add_comm n m]) hk
  · rw [linearizationCoeff_of_gt hφ (by omega), linearizationCoeff_of_gt hφ (by omega)]

/-- Left unit law for linearization coefficients when `φ 0 = 1`. -/
theorem linearizationCoeff_zero_left (hφ : DegreeGradedBasis K φ) (h0 : φ 0 = 1) (n k : ℕ) :
    linearizationCoeff φ hφ 0 n k = if n = k then 1 else 0 := by
  by_cases hk : k ≤ n
  · refine linearizationCoeff_eq_of_mul_eq_sum hφ (c := fun j ↦ if n = j then 1 else 0) ?_
      (show k ≤ 0 + n by omega)
    rw [h0, one_mul, zero_add, sum_eq_single n]
    · simp
    · intro j _ hjn; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjn]; simp
    · intro hn; exact absurd (mem_range.mpr (Nat.lt_succ_self n)) hn
  · rw [ite_eq_right_iff.mpr (by omega), linearizationCoeff_of_gt hφ (by omega)]

/-- Right unit law for linearization coefficients when `φ 0 = 1`. -/
theorem linearizationCoeff_zero_right (hφ : DegreeGradedBasis K φ) (h0 : φ 0 = 1) (m k : ℕ) :
    linearizationCoeff φ hφ m 0 k = if m = k then 1 else 0 := by
  rw [linearizationCoeff_symm, linearizationCoeff_zero_left hφ h0]

private lemma mul_three_eq_sum_linearizationCoeff (hφ : DegreeGradedBasis K φ) {a b c d : ℕ}
    (hd : a + b + c ≤ d) :
    (φ a * φ b) * φ c = ∑ r ∈ range (d + 1),
      C (∑ k ∈ range (a + b + 1), linearizationCoeff φ hφ a b k * linearizationCoeff φ hφ k c r) *
        φ r := by
  rw [mul_eq_sum_linearizationCoeff hφ a b, sum_mul]
  refine (sum_congr rfl fun k hk ↦ ?_).trans (sum_comm.trans (sum_congr rfl fun r _ ↦ by
    rw [← sum_mul, map_sum]))
  have hkle : k + c ≤ d := by have := mem_range.mp hk; omega
  rw [mul_assoc, mul_eq_sum_linearizationCoeff_of_le hφ hkle, mul_sum]
  exact sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← C_mul]

/-- Associativity identity for linearization coefficients from
`(φ m * φ n) * φ p = φ m * (φ n * φ p)`. -/
theorem sum_linearizationCoeff_assoc (hφ : DegreeGradedBasis K φ) (m n p l : ℕ) :
    ∑ k ∈ range (m + n + 1), linearizationCoeff φ hφ m n k * linearizationCoeff φ hφ k p l =
      ∑ j ∈ range (n + p + 1), linearizationCoeff φ hφ m j l * linearizationCoeff φ hφ n p j := by
  by_cases hl : l ≤ m + n + p
  · have hL := mul_three_eq_sum_linearizationCoeff hφ (le_rfl : m + n + p ≤ m + n + p)
    have hR := mul_three_eq_sum_linearizationCoeff hφ (show n + p + m ≤ m + n + p by omega)
    have heq : ∑ r ∈ range (m + n + p + 1),
        ((∑ k ∈ range (m + n + 1), linearizationCoeff φ hφ m n k * linearizationCoeff φ hφ k p r) -
          (∑ j ∈ range (n + p + 1),
            linearizationCoeff φ hφ n p j * linearizationCoeff φ hφ j m r)) • φ r = 0 := by
      simp only [sub_smul, sum_sub_distrib, smul_eq_C_mul, ← hL, ← hR]
      rw [mul_assoc, mul_comm (φ m), sub_self]
    have h0 := sub_eq_zero.mp (linearIndependent_iff'.mp (linearIndependent_degreeGradedBasis hφ)
      (range (m + n + p + 1)) _ heq l (mem_range.mpr (Nat.lt_succ_of_le hl)))
    exact h0.trans (sum_congr rfl fun j _ ↦ by rw [linearizationCoeff_symm hφ j m l, mul_comm])
  · rw [sum_eq_zero fun k hk ↦ by
        have := mem_range.mp hk
        rw [linearizationCoeff_of_gt hφ (m := k) (n := p) (by omega), mul_zero],
      sum_eq_zero fun j hj ↦ by
        have := mem_range.mp hj
        rw [linearizationCoeff_of_gt hφ (m := m) (n := j) (by omega), zero_mul]]

/-- Evaluation-at-`1` sum-to-`1` law when `∀ n, (φ n).eval 1 = 1`. -/
theorem sum_linearizationCoeff_eq_one (hφ : DegreeGradedBasis K φ)
    (hone : ∀ n : ℕ, (φ n).eval 1 = 1) (m n : ℕ) :
    ∑ k ∈ range (m + n + 1), linearizationCoeff φ hφ m n k = 1 := by
  simpa [hone] using (eval_mul_eq_sum_linearizationCoeff hφ m n 1).symm

end FieldAPI

/-- Exact `ℓ¹`-normalization of nonnegative real linearization coefficients when
`(φ n).eval 1 = 1`. -/
theorem sum_abs_linearizationCoeff_eq_one {φ : ℕ → ℝ[X]} (hφ : DegreeGradedBasis ℝ φ)
    (hone : ∀ n : ℕ, (φ n).eval 1 = 1) {m n : ℕ}
    (hnonneg : ∀ k ≤ m + n, 0 ≤ linearizationCoeff φ hφ m n k) :
    ∑ k ∈ range (m + n + 1), |linearizationCoeff φ hφ m n k| = 1 := by
  rw [sum_congr rfl fun k hk ↦ abs_of_nonneg (hnonneg k (Nat.lt_succ_iff.mp (mem_range.mp hk))),
    sum_linearizationCoeff_eq_one hφ hone]

end DegreeGradedBasis

/-! ### Section 2: Rising Factorials and Dougall's Gegenbauer Linearization Formula -/

section DougallLinearization

/-- Real rising factorial (ascending Pochhammer symbol) `(a)_k = ∏ j ∈ range k, (a + j)`. -/
def realPochhammer (a : ℝ) (k : ℕ) : ℝ := ∏ j ∈ range k, (a + (j : ℝ))

theorem realPochhammer_def (a : ℝ) (k : ℕ) :
    realPochhammer a k = ∏ j ∈ range k, (a + (j : ℝ)) := by rfl

@[simp, grind =] theorem realPochhammer_zero (a : ℝ) : realPochhammer a 0 = 1 := by rfl

@[simp, grind =] theorem realPochhammer_succ (a : ℝ) (k : ℕ) :
    realPochhammer a (k + 1) = realPochhammer a k * (a + (k : ℝ)) := prod_range_succ _ k

/-- Value of `realPochhammer a 1`. -/
theorem realPochhammer_one (a : ℝ) : realPochhammer a 1 = a := by simp

/-- Agreement between `realPochhammer a k` and `(ascPochhammer ℝ k).eval a`. -/
theorem realPochhammer_eq_ascPochhammer_eval (a : ℝ) (k : ℕ) :
    realPochhammer a k = (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih => rw [realPochhammer_succ, ih, ascPochhammer_succ_eval]

/-- Strict positivity of `realPochhammer a k` for `0 < a`. -/
theorem realPochhammer_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < realPochhammer a k := by
  induction k with
  | zero => simp
  | succ k ih => rw [realPochhammer_succ]; exact mul_pos ih (by positivity)

/-- Nonvanishing of `realPochhammer a k` whenever `a ≠ 0` and `-1 < a`. -/
theorem realPochhammer_ne_zero {a : ℝ} (ha0 : a ≠ 0) (ha1 : -1 < a) (k : ℕ) :
    realPochhammer a k ≠ 0 := by
  rw [realPochhammer_def, prod_ne_zero_iff]; intro j _
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using ha0
  · linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj]

private lemma nat_add_param_ne_zero {a : ℝ} (ha0 : a ≠ 0) (ha1 : -1 < a) (j : ℕ) :
    (j : ℝ) + a ≠ 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using ha0
  · linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj]

private lemma dougallDenom_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0)
    (s r a b k : ℕ) :
    ((s : ℝ) + lam) * (r.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) *
      realPochhammer lam s * realPochhammer (2 * lam) k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (nat_add_param_ne_zero hlam0 (by linarith) s) (Nat.cast_ne_zero.mpr r.factorial_ne_zero))
    (Nat.cast_ne_zero.mpr a.factorial_ne_zero)) (Nat.cast_ne_zero.mpr b.factorial_ne_zero))
    (realPochhammer_ne_zero hlam0 (by linarith) s))
    (realPochhammer_ne_zero (mul_ne_zero two_ne_zero hlam0) (by linarith) k)

/-- Dougall's (1919) closed-form coefficient for
`C_m^λ * C_n^λ = ∑ r ∈ range (min m n + 1), d_λ(m, n, r) C_{m + n - 2r}^λ`. -/
def gegenbauerDougallCoeff (lam : ℝ) (m n r : ℕ) : ℝ :=
  if r ≤ min m n then
    let k := m + n - 2 * r
    ((k : ℝ) + lam) * realPochhammer lam r * realPochhammer lam (m - r) *
        realPochhammer lam (n - r) * realPochhammer (2 * lam) (m + n - r) * (k.factorial : ℝ) /
      (((m + n - r : ℕ) + lam) * (r.factorial : ℝ) * ((m - r).factorial : ℝ) *
        ((n - r).factorial : ℝ) * realPochhammer lam (m + n - r) * realPochhammer (2 * lam) k)
  else 0

theorem gegenbauerDougallCoeff_def (lam : ℝ) (m n r : ℕ) :
    gegenbauerDougallCoeff lam m n r =
      if r ≤ min m n then
        let k := m + n - 2 * r
        ((k : ℝ) + lam) * realPochhammer lam r * realPochhammer lam (m - r) *
            realPochhammer lam (n - r) * realPochhammer (2 * lam) (m + n - r) * (k.factorial : ℝ) /
          (((m + n - r : ℕ) + lam) * (r.factorial : ℝ) * ((m - r).factorial : ℝ) *
            ((n - r).factorial : ℝ) * realPochhammer lam (m + n - r) *
            realPochhammer (2 * lam) k)
      else 0 := by rfl

/-- Closed-form expression for `gegenbauerDougallCoeff` when `r ≤ min m n`. -/
theorem gegenbauerDougallCoeff_of_le (lam : ℝ) {m n r : ℕ} (hr : r ≤ min m n) :
    gegenbauerDougallCoeff lam m n r =
      ((m + n - 2 * r : ℕ) + lam) * realPochhammer lam r * realPochhammer lam (m - r) *
          realPochhammer lam (n - r) * realPochhammer (2 * lam) (m + n - r) *
          ((m + n - 2 * r).factorial : ℝ) /
        (((m + n - r : ℕ) + lam) * (r.factorial : ℝ) * ((m - r).factorial : ℝ) *
          ((n - r).factorial : ℝ) * realPochhammer lam (m + n - r) *
          realPochhammer (2 * lam) (m + n - 2 * r)) := by
  rw [gegenbauerDougallCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

@[simp, grind =]
theorem gegenbauerDougallCoeff_of_lt (lam : ℝ) {m n r : ℕ} (hr : min m n < r) :
    gegenbauerDougallCoeff lam m n r = 0 := by
  rw [gegenbauerDougallCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le_of_gt hr)]

/-- Base value `gegenbauerDougallCoeff lam 0 n 0 = 1` for `-1 / 2 < lam` and `lam ≠ 0`. -/
theorem gegenbauerDougallCoeff_zero_left {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0)
    (n : ℕ) : gegenbauerDougallCoeff lam 0 n 0 = 1 := by
  rw [gegenbauerDougallCoeff_of_le lam (Nat.zero_le _)]
  have hd := dougallDenom_ne_zero hlam hlam0 n 0 0 n n
  simp only [Nat.zero_add, mul_zero, Nat.sub_zero] at hd ⊢
  rw [div_eq_one_iff_eq hd, realPochhammer_zero, Nat.factorial_zero, Nat.cast_one]
  generalize realPochhammer lam n = pn, realPochhammer (2 * lam) n = p2n, (n.factorial : ℝ) = nf
  ring

/-- Nonnegativity of Dougall's Gegenbauer linearization coefficients for `0 < lam`. -/
theorem gegenbauerDougallCoeff_nonneg {lam : ℝ} (hlam : 0 < lam) (m n r : ℕ) :
    0 ≤ gegenbauerDougallCoeff lam m n r := by
  by_cases hr : r ≤ min m n
  · rw [gegenbauerDougallCoeff_of_le lam hr]
    have hp := fun k ↦ (realPochhammer_pos hlam k).le
    have hp2 := fun k ↦ (realPochhammer_pos (by positivity : 0 < 2 * lam) k).le
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hp _)) (hp _))
        (hp _)) (hp2 _)) (by positivity))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (by positivity)) (by positivity)) (hp _)) (hp2 _))
  · rw [gegenbauerDougallCoeff_of_lt lam (Nat.lt_of_not_ge hr)]

private def dougallBaseRatio (lam : ℝ) (r a b s k : ℕ) : ℝ :=
  (realPochhammer lam r * realPochhammer lam a * realPochhammer lam b *
      realPochhammer (2 * lam) s * (k.factorial : ℝ)) /
    ((r.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) *
      realPochhammer lam s * realPochhammer (2 * lam) k)

private lemma gegenbauerDougallCoeff_eq_baseRatio (lam : ℝ) {m n r : ℕ} (hr : r ≤ min m n) :
    gegenbauerDougallCoeff lam m n r =
      (((m + n - 2 * r : ℕ) + lam) / ((m + n - r : ℕ) + lam)) *
        dougallBaseRatio lam r (m - r) (n - r) (m + n - r) (m + n - 2 * r) := by
  rw [gegenbauerDougallCoeff_of_le lam hr, dougallBaseRatio, div_mul_div_comm]
  congr 1 <;> ring

private lemma dougallBaseRatio_succ_r (lam : ℝ) (r a b s k : ℕ) :
    dougallBaseRatio lam (r + 1) a b s k =
      ((lam + (r : ℝ)) / ((r : ℝ) + 1)) * dougallBaseRatio lam r a b s k := by
  unfold dougallBaseRatio
  rw [div_mul_div_comm, realPochhammer_succ, Nat.factorial_succ]; push_cast; congr 1 <;> ring

private lemma dougallBaseRatio_succ_a (lam : ℝ) (r a b s k : ℕ) :
    dougallBaseRatio lam r (a + 1) b s k =
      ((lam + (a : ℝ)) / ((a : ℝ) + 1)) * dougallBaseRatio lam r a b s k := by
  unfold dougallBaseRatio
  rw [div_mul_div_comm, realPochhammer_succ, Nat.factorial_succ]; push_cast; congr 1 <;> ring

private lemma dougallBaseRatio_succ_b (lam : ℝ) (r a b s k : ℕ) :
    dougallBaseRatio lam r a (b + 1) s k =
      ((lam + (b : ℝ)) / ((b : ℝ) + 1)) * dougallBaseRatio lam r a b s k := by
  unfold dougallBaseRatio
  rw [div_mul_div_comm, realPochhammer_succ, Nat.factorial_succ]; push_cast; congr 1 <;> ring

private lemma dougallBaseRatio_succ_s (lam : ℝ) (r a b s k : ℕ) :
    dougallBaseRatio lam r a b (s + 1) k =
      ((2 * lam + (s : ℝ)) / (lam + (s : ℝ))) * dougallBaseRatio lam r a b s k := by
  unfold dougallBaseRatio
  rw [div_mul_div_comm, realPochhammer_succ, realPochhammer_succ]; congr 1 <;> ring

private lemma dougallBaseRatio_succ_k (lam : ℝ) (r a b s k : ℕ) :
    dougallBaseRatio lam r a b s (k + 1) =
      (((k : ℝ) + 1) / (2 * lam + (k : ℝ))) * dougallBaseRatio lam r a b s k := by
  unfold dougallBaseRatio
  rw [div_mul_div_comm, realPochhammer_succ, Nat.factorial_succ]; push_cast; congr 1 <;> ring

private lemma gegenbauerDougallCoeff_recurrence_succ {lam : ℝ} (hlam : -1 / 2 < lam)
    (hlam0 : lam ≠ 0) (r' a b s k : ℕ) (hs : r' + a + b + 1 = s) (hk : a + b = k) :
    (((r' + a : ℕ) : ℝ) + 2) *
        gegenbauerDougallCoeff lam (r' + a + 2) (r' + b + 1) (r' + 1) =
      (((r' + a : ℕ) : ℝ) + 1 + lam) *
          ((((r' + a : ℕ) : ℝ) + ((r' + b + 1 : ℕ) : ℝ) - 2 * ((r' + 1 : ℕ) : ℝ) + 2) /
            (((r' + a : ℕ) : ℝ) + ((r' + b + 1 : ℕ) : ℝ) - 2 * ((r' + 1 : ℕ) : ℝ) + 1 + lam)) *
          gegenbauerDougallCoeff lam (r' + a + 1) (r' + b + 1) (r' + 1) +
        ((((r' + a : ℕ) : ℝ) + 1 + lam) *
            ((((r' + a : ℕ) : ℝ) + ((r' + b + 1 : ℕ) : ℝ) - 2 * ((r' + 1 : ℕ) : ℝ) + 2 +
                2 * lam) /
              (((r' + a : ℕ) : ℝ) + ((r' + b + 1 : ℕ) : ℝ) - 2 * ((r' + 1 : ℕ) : ℝ) + 3 + lam)) *
            gegenbauerDougallCoeff lam (r' + a + 1) (r' + b + 1) r' -
          (((r' + a : ℕ) : ℝ) + 2 * lam) *
            gegenbauerDougallCoeff lam (r' + a) (r' + b + 1) r') := by
  rw [gegenbauerDougallCoeff_eq_baseRatio lam (m := r' + a + 2) (by omega),
    gegenbauerDougallCoeff_eq_baseRatio lam (m := r' + a + 1) (r := r' + 1) (by omega),
    gegenbauerDougallCoeff_eq_baseRatio lam (m := r' + a + 1) (r := r') (by omega),
    gegenbauerDougallCoeff_eq_baseRatio lam (m := r' + a) (by omega),
    show r' + a + 2 + (r' + b + 1) - 2 * (r' + 1) = k + 1 by omega,
    show r' + a + 2 - (r' + 1) = a + 1 by omega, show r' + b + 1 - (r' + 1) = b by omega,
    show r' + a + 2 + (r' + b + 1) - (r' + 1) = s + 1 by omega,
    show r' + a + 1 + (r' + b + 1) - 2 * (r' + 1) = k by omega,
    show r' + a + 1 - (r' + 1) = a by omega,
    show r' + a + 1 + (r' + b + 1) - (r' + 1) = s by omega,
    show r' + a + 1 + (r' + b + 1) - 2 * r' = k + 1 + 1 by omega,
    show r' + a + 1 - r' = a + 1 by omega, show r' + b + 1 - r' = b + 1 by omega,
    show r' + a + 1 + (r' + b + 1) - r' = s + 1 by omega,
    show r' + a + (r' + b + 1) - 2 * r' = k + 1 by omega,
    show r' + a - r' = a by omega, show r' + a + (r' + b + 1) - r' = s by omega]
  simp only [dougallBaseRatio_succ_r, dougallBaseRatio_succ_a, dougallBaseRatio_succ_b,
    dougallBaseRatio_succ_s, dougallBaseRatio_succ_k]
  set B0 := dougallBaseRatio lam r' a b s k
  rw [show ((r' + a : ℕ) : ℝ) + ((r' + b + 1 : ℕ) : ℝ) - 2 * ((r' + 1 : ℕ) : ℝ) + 1 + lam =
      (k : ℝ) + lam by subst hk; push_cast; ring,
    show ((r' + a : ℕ) : ℝ) + ((r' + b + 1 : ℕ) : ℝ) - 2 * ((r' + 1 : ℕ) : ℝ) + 2 =
      (k : ℝ) + 1 by subst hk; push_cast; ring,
    show ((r' + a : ℕ) : ℝ) + ((r' + b + 1 : ℕ) : ℝ) - 2 * ((r' + 1 : ℕ) : ℝ) + 3 + lam =
      ((k + 1 + 1 : ℕ) : ℝ) + lam by subst hk; push_cast; ring]
  have hr1 : (r' : ℝ) + 1 ≠ 0 := by positivity
  have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
  have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
  have hls : lam + (s : ℝ) ≠ 0 := by subst hs; push_cast; linarith
  have hls' : (s : ℝ) + lam ≠ 0 := by subst hs; push_cast; linarith
  have hs1l : ((s + 1 : ℕ) : ℝ) + lam ≠ 0 := by subst hs; push_cast; linarith
  have hkl : (k : ℝ) + lam ≠ 0 := nat_add_param_ne_zero hlam0 (by linarith) k
  have hk1l : ((k + 1 : ℕ) : ℝ) + lam ≠ 0 := by push_cast; linarith
  have hk2l : ((k + 1 + 1 : ℕ) : ℝ) + lam ≠ 0 := by push_cast; linarith
  have h2lk : 2 * lam + (k : ℝ) ≠ 0 := by
    rw [add_comm]; exact nat_add_param_ne_zero (mul_ne_zero two_ne_zero hlam0) (by linarith) k
  have h2lk1 : 2 * lam + ((k + 1 : ℕ) : ℝ) ≠ 0 := by push_cast; linarith
  have h2lk1' : (k : ℝ) + 1 + 2 * lam ≠ 0 := by linarith
  field_simp
  subst hs; subst hk; push_cast; ring

/-- Algebraic three-term recurrence satisfied by Dougall's Gegenbauer linearization coefficients
`gegenbauerDougallCoeff lam` for all `-1 / 2 < lam` with `lam ≠ 0` and `r ≤ min (m + 2) n`.
At the upper boundary `r = m + 2`, the factor `gegenbauerDougallCoeff lam (m + 1) n r` vanishes,
so the first term on the right-hand side is `0`. -/
theorem gegenbauerDougallCoeff_recurrence {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0)
    {m n r : ℕ} (hr : r ≤ min (m + 2) n) :
    ((m : ℝ) + 2) * gegenbauerDougallCoeff lam (m + 2) n r =
      ((m : ℝ) + 1 + lam) *
          (((m : ℝ) + (n : ℝ) - 2 * (r : ℝ) + 2) /
            ((m : ℝ) + (n : ℝ) - 2 * (r : ℝ) + 1 + lam)) *
          gegenbauerDougallCoeff lam (m + 1) n r +
        (if r = 0 then 0
        else
          ((m : ℝ) + 1 + lam) *
              (((m : ℝ) + (n : ℝ) - 2 * (r : ℝ) + 2 + 2 * lam) /
                ((m : ℝ) + (n : ℝ) - 2 * (r : ℝ) + 3 + lam)) *
              gegenbauerDougallCoeff lam (m + 1) n (r - 1) -
            ((m : ℝ) + 2 * lam) * gegenbauerDougallCoeff lam m n (r - 1)) := by
  rcases r with _ | r'
  · simp only [↓reduceIte, add_zero, Nat.cast_zero, mul_zero, sub_zero]
    rw [gegenbauerDougallCoeff_of_le lam (Nat.zero_le _),
      gegenbauerDougallCoeff_of_le lam (Nat.zero_le _), ← mul_div_assoc,
      mul_assoc ((m : ℝ) + 1 + lam), div_mul_div_comm, ← mul_div_assoc]
    have hdL := dougallDenom_ne_zero hlam hlam0 (m + 2 + n) 0 (m + 2) n (m + 2 + n)
    have hd1 : (m : ℝ) + (n : ℝ) + 1 + lam ≠ 0 := by
      have := nat_add_param_ne_zero hlam0 (by linarith) (m + 1 + n); push_cast at this; linarith
    have hdR := mul_ne_zero hd1
      (dougallDenom_ne_zero hlam hlam0 (m + 1 + n) 0 (m + 1) n (m + 1 + n))
    simp only [mul_zero, Nat.sub_zero] at hdL hdR ⊢
    rw [div_eq_div_iff hdL hdR]
    simp only [show m + 2 + n = m + 1 + n + 1 by omega, show m + 2 = m + 1 + 1 by omega,
      realPochhammer_zero, realPochhammer_succ, Nat.factorial_zero, Nat.factorial_succ]; push_cast
    generalize realPochhammer lam (m + 1) = pm1, realPochhammer lam n = pn,
      realPochhammer (2 * lam) (m + 1 + n) = p2s, realPochhammer lam (m + 1 + n) = pls,
      ((m + 1).factorial : ℝ) = mf, (n.factorial : ℝ) = nf, ((m + 1 + n).factorial : ℝ) = sf
    ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rcases Nat.eq_or_lt_of_le ((le_min_iff.mp hr).1) with htop | hlt
    · have hr' : r' = m + 1 := by omega
      subst hr'
      rw [gegenbauerDougallCoeff_of_lt lam (show min (m + 1) n < m + 1 + 1 by omega),
        gegenbauerDougallCoeff_of_lt lam (show min m n < m + 1 by omega)]
      simp only [mul_zero, zero_add, sub_zero]
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show m + 2 ≤ n by
        have := (le_min_iff.mp hr).2; omega)
      rw [gegenbauerDougallCoeff_of_le lam (by omega),
        gegenbauerDougallCoeff_of_le lam (by omega), ← mul_div_assoc,
        mul_assoc ((m : ℝ) + 1 + lam), div_mul_div_comm, ← mul_div_assoc]
      have hdL := dougallDenom_ne_zero hlam hlam0 (m + 2 + b) (m + 2) 0 b b
      have hd1 : (m : ℝ) + (((m + 2 + b : ℕ) : ℝ)) - 2 * (((m + 1 + 1 : ℕ) : ℝ)) + 3 + lam ≠ 0 := by
        have := nat_add_param_ne_zero hlam0 (by linarith) (b + 1); push_cast at this ⊢; linarith
      have hdR := mul_ne_zero hd1
        (dougallDenom_ne_zero hlam hlam0 (m + 2 + b) (m + 1) 0 (b + 1) (b + 1))
      rw [show m + 2 + (m + 2 + b) - 2 * (m + 1 + 1) = b by omega,
        show m + 1 + 1 = m + 2 by omega, Nat.sub_self, show m + 2 + b - (m + 2) = b by omega,
        show m + 2 + (m + 2 + b) - (m + 2) = m + 2 + b by omega,
        show m + 1 + (m + 2 + b) - 2 * (m + 1) = b + 1 by omega,
        show m + 2 + b - (m + 1) = b + 1 by omega,
        show m + 1 + (m + 2 + b) - (m + 1) = m + 2 + b by omega,
        div_eq_div_iff hdL (by simpa [show m + 1 + 1 = m + 2 by omega] using hdR)]
      simp only [show m + 2 = m + 1 + 1 by omega, Nat.sub_self, realPochhammer_zero,
        realPochhammer_succ, Nat.factorial_zero, Nat.factorial_succ]; push_cast
      generalize realPochhammer lam (m + 1) = pm1, realPochhammer lam b = pb,
        realPochhammer (2 * lam) (m + 1 + 1 + b) = p2s, realPochhammer lam (m + 1 + 1 + b) = pls,
        realPochhammer (2 * lam) b = p2b, ((m + 1).factorial : ℝ) = mf, (b.factorial : ℝ) = bf
      ring
    · have hm : m = r' + (m - r') := by omega
      have hn : n = r' + (n - (r' + 1)) + 1 := by have := (le_min_iff.mp hr).2; omega
      simpa only [← hm, ← hn] using
        gegenbauerDougallCoeff_recurrence_succ hlam hlam0 r' (m - r') (n - (r' + 1)) _ _ rfl rfl

private lemma gegenbauerDougallCoeff_cancel_top {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0)
    {m n : ℕ} (hnm : n ≤ m) :
    ((m : ℝ) + 1 + lam) * ((((m - n : ℕ) : ℝ) + 2 * lam) / (((m - n : ℕ) : ℝ) + 1 + lam)) *
        gegenbauerDougallCoeff lam (m + 1) n n -
      ((m : ℝ) + 2 * lam) * gegenbauerDougallCoeff lam m n n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [sub_eq_zero, gegenbauerDougallCoeff_of_le lam (by omega),
    gegenbauerDougallCoeff_of_le lam (by omega), mul_assoc (((n + k : ℕ) : ℝ) + 1 + lam),
    div_mul_div_comm, ← mul_div_assoc, ← mul_div_assoc, show n + k - n = k by omega,
    show n + k + 1 + n - 2 * n = k + 1 by omega, show n + k + 1 - n = k + 1 by omega,
    show n + k + 1 + n - n = n + k + 1 by omega, show n + k + n - 2 * n = k by omega,
    show n + k + n - n = n + k by omega, Nat.sub_self,
    div_eq_div_iff (mul_ne_zero (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (dougallDenom_ne_zero hlam hlam0 (n + k + 1) n (k + 1) 0 (k + 1)))
      (dougallDenom_ne_zero hlam hlam0 (n + k) n k 0 k)]
  simp only [realPochhammer_zero, realPochhammer_succ, Nat.factorial_zero, Nat.factorial_succ]
  push_cast
  generalize realPochhammer lam n = pn, realPochhammer lam k = pk,
    realPochhammer (2 * lam) (n + k) = p2s, realPochhammer lam (n + k) = pls,
    realPochhammer (2 * lam) k = p2k, (n.factorial : ℝ) = nf, (k.factorial : ℝ) = kf
  ring

private lemma two_mul_X_mul_gegenbauerPoly {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0)
    (k : ℕ) :
    C 2 * X * gegenbauerPoly ℝ lam k =
      C (((k : ℝ) + 1) / ((k : ℝ) + lam)) * gegenbauerPoly ℝ lam (k + 1) +
        if k = 0 then 0
        else C (((k : ℝ) - 1 + 2 * lam) / ((k : ℝ) + lam)) * gegenbauerPoly ℝ lam (k - 1) := by
  rcases k with _ | k'
  · simp only [↓reduceIte, add_zero, Nat.cast_zero, zero_add, gegenbauerPoly_zero,
      gegenbauerPoly_one, mul_one, ← mul_assoc, ← C_mul]
    congr 2; field_simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hrec := gegenbauerPoly_recurrence ℝ lam k'
    rw [smul_eq_C_mul] at hrec
    have hd : ((k' : ℝ) + 1 + lam) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k']
    apply mul_left_cancel₀ (show (C ((k' : ℝ) + 1 + lam) : ℝ[X]) ≠ 0 by rwa [Ne, C_eq_zero])
    rw [show ((k' + 1 : ℕ) : ℝ) = (k' : ℝ) + 1 by push_cast; ring, mul_add,
      show C ((k' : ℝ) + 1 + lam) * (C (((k' : ℝ) + 1 + 1) / ((k' : ℝ) + 1 + lam)) *
          gegenbauerPoly ℝ lam (k' + 2)) = C ((k' : ℝ) + 2) * gegenbauerPoly ℝ lam (k' + 2) by
        rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hd]; congr 2; ring,
      show C ((k' : ℝ) + 1 + lam) * (C (((k' : ℝ) + 1 - 1 + 2 * lam) / ((k' : ℝ) + 1 + lam)) *
          gegenbauerPoly ℝ lam k') = C ((k' : ℝ) + 2 * lam) * gegenbauerPoly ℝ lam k' by
        rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hd]; congr 2; ring, hrec]
    simp only [map_mul, map_add, map_ofNat, map_one]; ring

private lemma gegenbauerPoly_one_mul_eq_sum_dougall {lam : ℝ} (hlam : -1 / 2 < lam)
    (hlam0 : lam ≠ 0) (n : ℕ) :
    gegenbauerPoly ℝ lam 1 * gegenbauerPoly ℝ lam n =
      ∑ r ∈ range (min 1 n + 1),
        C (gegenbauerDougallCoeff lam 1 n r) * gegenbauerPoly ℝ lam (1 + n - 2 * r) := by
  rcases n with _ | n'
  · simp only [Nat.min_zero, zero_add, range_one, sum_singleton, mul_zero, Nat.sub_zero,
      gegenbauerPoly_zero, mul_one]
    have hd := dougallDenom_ne_zero hlam hlam0 1 0 1 0 1
    rw [gegenbauerDougallCoeff_of_le lam (Nat.zero_le _)]
    simp only [Nat.add_zero, mul_zero, Nat.sub_zero] at hd ⊢
    rw [show ((1 : ℕ) + lam) * realPochhammer lam 0 * realPochhammer lam 1 *
        realPochhammer lam 0 * realPochhammer (2 * lam) 1 * ((1 : ℕ).factorial : ℝ) /
        (((1 : ℕ) + lam) * ((0 : ℕ).factorial : ℝ) * ((1 : ℕ).factorial : ℝ) *
          ((0 : ℕ).factorial : ℝ) * realPochhammer lam 1 * realPochhammer (2 * lam) 1) = 1 by
      rw [div_eq_one_iff_eq hd]; simp only [realPochhammer_zero, realPochhammer_one,
        Nat.factorial_zero, Nat.factorial_one]; ring, map_one, one_mul]
  · rw [show min 1 (n' + 1) = 1 by omega, sum_range_succ, sum_range_one]
    have hd3 : (n' : ℝ) + 1 + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n']
    have h0 : gegenbauerDougallCoeff lam 1 (n' + 1) 0 =
        lam * ((n' : ℝ) + 2) / ((n' : ℝ) + 1 + lam) := by
      rw [gegenbauerDougallCoeff_of_le lam (Nat.zero_le _)]
      have hdL := dougallDenom_ne_zero hlam hlam0 (n' + 2) 0 1 (n' + 1) (n' + 2)
      simp only [mul_zero, Nat.sub_zero, show 1 + (n' + 1) = n' + 2 by omega] at hdL ⊢
      rw [div_eq_div_iff hdL hd3]
      simp only [show n' + 2 = n' + 1 + 1 by omega, realPochhammer_zero, realPochhammer_succ,
        Nat.factorial_zero, Nat.factorial_succ]; push_cast
      generalize realPochhammer lam (n' + 1) = pn, realPochhammer (2 * lam) (n' + 1) = p2n,
        ((n' + 1).factorial : ℝ) = nf
      ring
    have h1 : gegenbauerDougallCoeff lam 1 (n' + 1) 1 =
        lam * ((n' : ℝ) + 2 * lam) / ((n' : ℝ) + 1 + lam) := by
      rw [gegenbauerDougallCoeff_of_le lam (by omega)]
      have hdL := dougallDenom_ne_zero hlam hlam0 (n' + 1) 1 0 n' n'
      simp only [mul_one, show 1 + (n' + 1) - 2 = n' by omega, Nat.sub_self,
        show n' + 1 - 1 = n' by omega, show 1 + (n' + 1) - 1 = n' + 1 by omega]
      rw [div_eq_div_iff hdL hd3]
      simp only [realPochhammer_zero, realPochhammer_succ, Nat.factorial_zero, Nat.factorial_one]
      push_cast
      generalize realPochhammer lam n' = pn, realPochhammer (2 * lam) n' = p2n,
        (n'.factorial : ℝ) = nf
      ring
    rw [h0, h1, show 1 + (n' + 1) - 2 * 0 = n' + 2 by omega,
      show 1 + (n' + 1) - 2 * 1 = n' by omega, gegenbauerPoly_one]
    have hshift := two_mul_X_mul_gegenbauerPoly hlam hlam0 (n' + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hshift
    calc C (2 * lam) * X * gegenbauerPoly ℝ lam (n' + 1)
        = C lam * (C 2 * X * gegenbauerPoly ℝ lam (n' + 1)) := by
          simp only [map_mul, map_ofNat]; ring
      _ = _ := by
          rw [hshift, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
          congr 2 <;> [skip; congr 1] <;> push_cast <;> ring_nf

/-- **Dougall's Gegenbauer Linearization Formula** (1919): for all `-1 / 2 < lam` with `lam ≠ 0`,
`C_m^λ * C_n^λ = ∑ r ∈ range (min m n + 1), C (gegenbauerDougallCoeff lam m n r) *
  C_{m + n - 2r}^λ`. -/
theorem gegenbauerPoly_mul_eq_sum_dougall {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0)
    (m n : ℕ) :
    gegenbauerPoly ℝ lam m * gegenbauerPoly ℝ lam n =
      ∑ r ∈ range (min m n + 1),
        C (gegenbauerDougallCoeff lam m n r) * gegenbauerPoly ℝ lam (m + n - 2 * r) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [gegenbauerDougallCoeff_zero_left hlam hlam0]
  | one => exact gegenbauerPoly_one_mul_eq_sum_dougall hlam hlam0 n
  | more m ih0 ih1 =>
    apply mul_left_cancel₀ (show (C ((m : ℝ) + 2) : ℝ[X]) ≠ 0 by rw [Ne, C_eq_zero]; positivity)
    have hrec := gegenbauerPoly_recurrence ℝ lam m; rw [smul_eq_C_mul] at hrec
    have hlhs : C ((m : ℝ) + 2) * (gegenbauerPoly ℝ lam (m + 2) * gegenbauerPoly ℝ lam n) =
        C ((m : ℝ) + 1 + lam) *
            (C 2 * X * (gegenbauerPoly ℝ lam (m + 1) * gegenbauerPoly ℝ lam n)) -
          C ((m : ℝ) + 2 * lam) * (gegenbauerPoly ℝ lam m * gegenbauerPoly ℝ lam n) := by
      rw [← mul_assoc, hrec]; simp only [map_mul, map_ofNat]; ring
    rw [hlhs, ih1, ih0]; simp only [mul_sum]
    let upTerm (s : ℕ) : ℝ[X] :=
      C (((m : ℝ) + 1 + lam) * (((m : ℝ) + (n : ℝ) - 2 * (s : ℝ) + 2) /
          ((m : ℝ) + (n : ℝ) - 2 * (s : ℝ) + 1 + lam)) *
        gegenbauerDougallCoeff lam (m + 1) n s) * gegenbauerPoly ℝ lam (m + 2 + n - 2 * s)
    let downTerm (s : ℕ) : ℝ[X] :=
      if m + 1 + n - 2 * s = 0 then 0
      else C (((m : ℝ) + 1 + lam) *
          (((m : ℝ) + (n : ℝ) - 2 * ((s + 1 : ℕ) : ℝ) + 2 + 2 * lam) /
            ((m : ℝ) + (n : ℝ) - 2 * ((s + 1 : ℕ) : ℝ) + 3 + lam)) *
        gegenbauerDougallCoeff lam (m + 1) n s) * gegenbauerPoly ℝ lam (m + 2 + n - 2 * (s + 1))
    let subTerm (t : ℕ) : ℝ[X] := C ((m : ℝ) + 2 * lam) *
      (C (gegenbauerDougallCoeff lam m n t) * gegenbauerPoly ℝ lam (m + n - 2 * t))
    have hterm : ∀ s ∈ range (min (m + 1) n + 1),
        C ((m : ℝ) + 1 + lam) * (C 2 * X * (C (gegenbauerDougallCoeff lam (m + 1) n s) *
          gegenbauerPoly ℝ lam (m + 1 + n - 2 * s))) = upTerm s + downTerm s := by
      intro s hs
      have hsle : s ≤ min (m + 1) n := Nat.lt_succ_iff.mp (mem_range.mp hs)
      have hcastK : ((m + 1 + n - 2 * s : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) - 2 * (s : ℝ) + 1 := by
        have hR : ((m + 1 + n - 2 * s : ℕ) : ℝ) + 2 * (s : ℝ) = (m : ℝ) + 1 + (n : ℝ) := by
          exact_mod_cast (show m + 1 + n - 2 * s + 2 * s = m + 1 + n by omega)
        linarith
      dsimp only [upTerm, downTerm]
      rw [← mul_assoc (C 2 * X), mul_comm (C 2 * X), mul_assoc (C _),
        two_mul_X_mul_gegenbauerPoly hlam hlam0 (m + 1 + n - 2 * s), mul_add, mul_add,
        ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
        show m + 1 + n - 2 * s + 1 = m + 2 + n - 2 * s by omega, hcastK]
      congr 1
      · congr 2; ring
      · split_ifs with hk0
        · simp
        · rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
            show m + 1 + n - 2 * s - 1 = m + 2 + n - 2 * (s + 1) by omega]; congr 2; push_cast; ring
    rw [sum_congr rfl hterm, sum_add_distrib]
    have hup : ∑ s ∈ range (min (m + 1) n + 1), upTerm s =
        ∑ r ∈ range (min (m + 2) n + 1), upTerm r :=
      sum_subset (range_mono (by omega)) fun r _ hrnot ↦ by
        simp [upTerm, gegenbauerDougallCoeff_of_lt lam
          (show min (m + 1) n < r by simp only [mem_range, not_lt] at hrnot; omega)]
    have hpair : ∀ s : ℕ, m + 1 + n - 2 * s ≠ 0 → downTerm s - subTerm s =
        C (((m : ℝ) + 1 + lam) * (((m : ℝ) + (n : ℝ) - 2 * ((s + 1 : ℕ) : ℝ) + 2 + 2 * lam) /
            ((m : ℝ) + (n : ℝ) - 2 * ((s + 1 : ℕ) : ℝ) + 3 + lam)) *
          gegenbauerDougallCoeff lam (m + 1) n s -
          ((m : ℝ) + 2 * lam) * gegenbauerDougallCoeff lam m n s) *
          gegenbauerPoly ℝ lam (m + 2 + n - 2 * (s + 1)) := fun s hk0 ↦ by
      dsimp only [downTerm, subTerm]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
        show m + n - 2 * s = m + 2 + n - 2 * (s + 1) by omega,
        ← mul_assoc, ← C_mul, ← sub_mul, ← C_sub]
    have hdown_sub :
        (∑ s ∈ range (min (m + 1) n + 1), downTerm s) - (∑ t ∈ range (min m n + 1), subTerm t) =
        ∑ r ∈ range (min (m + 2) n + 1),
          (if r = 0 then 0
          else C (((m : ℝ) + 1 + lam) * (((m : ℝ) + (n : ℝ) - 2 * (r : ℝ) + 2 + 2 * lam) /
              ((m : ℝ) + (n : ℝ) - 2 * (r : ℝ) + 3 + lam)) *
              gegenbauerDougallCoeff lam (m + 1) n (r - 1) -
            ((m : ℝ) + 2 * lam) * gegenbauerDougallCoeff lam m n (r - 1)) *
            gegenbauerPoly ℝ lam (m + 2 + n - 2 * r)) := by
      rcases lt_trichotomy n (m + 1) with hnlt | rfl | hngt
      · have hnm : n ≤ m := by omega
        rw [show min (m + 1) n = n by omega, show min m n = n by omega,
          show min (m + 2) n = n by omega, sum_range_succ _ n, sum_range_succ _ n,
          sum_range_succ' _ n]
        simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        have htop_cancel : downTerm n - subTerm n = 0 := by
          rw [hpair n (by omega), show m + 2 + n - 2 * (n + 1) = m - n by omega,
            show (m : ℝ) + (n : ℝ) - 2 * ((n + 1 : ℕ) : ℝ) + 2 + 2 * lam =
              ((m - n : ℕ) : ℝ) + 2 * lam by rw [Nat.cast_sub hnm]; push_cast; ring,
            show (m : ℝ) + (n : ℝ) - 2 * ((n + 1 : ℕ) : ℝ) + 3 + lam =
              ((m - n : ℕ) : ℝ) + 1 + lam by rw [Nat.cast_sub hnm]; push_cast; ring,
            gegenbauerDougallCoeff_cancel_top hlam hlam0 hnm, map_zero, zero_mul]
        rw [show (∑ s ∈ range n, downTerm s + downTerm n) - (∑ t ∈ range n, subTerm t + subTerm n) =
            ∑ s ∈ range n, (downTerm s - subTerm s) + (downTerm n - subTerm n) by
          rw [sum_sub_distrib]; abel, htop_cancel, add_zero]
        exact sum_congr rfl fun s hs ↦ by have := mem_range.mp hs; exact hpair s (by omega)
      · rw [show min (m + 1) (m + 1) = m + 1 by omega, show min m (m + 1) = m by omega,
          show min (m + 2) (m + 1) = m + 1 by omega, sum_range_succ _ (m + 1),
          sum_range_succ' _ (m + 1), show downTerm (m + 1) = 0 by
            simp [downTerm, show m + 1 + (m + 1) - 2 * (m + 1) = 0 by omega],
          add_zero, ← sum_sub_distrib]
        simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        exact sum_congr rfl fun s hs ↦ by have := mem_range.mp hs; exact hpair s (by omega)
      · rw [show min (m + 1) n = m + 1 by omega, show min m n = m by omega,
          show min (m + 2) n = m + 2 by omega, sum_range_succ' _ (m + 2),
          show ∑ t ∈ range (m + 1), subTerm t = ∑ t ∈ range (m + 2), subTerm t by
            rw [sum_range_succ _ (m + 1)]; have hgt : min m n < m + 1 := by omega
            simp [subTerm, hgt], ← sum_sub_distrib]
        simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        exact sum_congr rfl fun s hs ↦ by have := mem_range.mp hs; exact hpair s (by omega)
    change ∑ s ∈ range (min (m + 1) n + 1), upTerm s +
        ∑ s ∈ range (min (m + 1) n + 1), downTerm s - ∑ t ∈ range (min m n + 1), subTerm t = _
    rw [hup, add_sub_assoc, hdown_sub, ← sum_add_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    dsimp only [upTerm]
    rw [← mul_assoc, ← C_mul,
      gegenbauerDougallCoeff_recurrence hlam hlam0 (Nat.lt_succ_iff.mp (mem_range.mp hr))]
    split_ifs with hr0
    · simp
    · rw [← add_mul, ← C_add]

end DougallLinearization

end Polynomial
