/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import PaperLib.RingTheory.MvPolynomial.ProjectiveHomogenization

import Mathlib.RingTheory.Polynomial.Basic
import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.Composition
import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.ZeroLocus

/-!
# Projective Bézout Inequality via the Macaulay U-Resultant

Establishes the projective and affine Bézout upper bounds for zero-dimensional polynomial systems
over algebraically closed fields using the Macaulay multivariate resultant:

1. Linear-form avoidance and projective point separation over infinite fields
   (`exists_sum_mul_ne_zero_of_finite`, `exists_separating_linearForms_of_finite`).
2. Coordinate-zero evaluation of projective homogenization (`eval_projHomogenize_cons_zero`) and
   finiteness of lines in the zero locus of a nonzero bivariate homogeneous form
   (`exists_finite_lines_of_homogeneous_ne_zero`).
3. The projective Bézout bound (`card_projectiveCommonZeros_le`) via the Macaulay U-resultant
   and its multihomogeneity (`isWeightedHomogeneous_row_univResultant`).
4. The affine Bézout bound (`ncard_affineCommonZeros_le_of_finite_at_infinity`) for affine systems
   with finite zero locus and finitely many directions at infinity.

All results are proved under standard Lean axioms.

## Main results

* `MvPolynomial.exists_sum_mul_ne_zero_of_finite`
* `MvPolynomial.exists_separating_linearForms_of_finite`
* `MvPolynomial.eval_projHomogenize_cons_zero`
* `MvPolynomial.exists_finite_lines_of_homogeneous_ne_zero`
* `MvPolynomial.card_projectiveCommonZeros_le`
* `MvPolynomial.ncard_affineCommonZeros_le_of_finite_at_infinity`

## References

* D. A. Cox, J. Little, and D. O'Shea, *Using Algebraic Geometry*, 2nd ed., Graduate Texts in
  Mathematics 185, Springer, 2005, doi:10.1007/b138611.
* I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, doi:10.1007/978-0-8176-4771-1.
* J. P. Jouanolou, *Le formalisme du résultant*, Adv. Math. 90 (1991), 117–263,
  doi:10.1016/0001-8708(91)90031-2.
* F. S. Macaulay, *The Algebraic Theory of Modular Systems*, Cambridge University Press, 1916,
  doi:10.3792/chmm/1263317740.
* Francesco Colangelo, *Configurations in the Euclidean plane associated to a system of
  equations*, arXiv:2506.14773 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

open PaperLib.MvPolynomial

/-! ### 1. Linear-form avoidance and projective separation -/

section LinearFormAvoidance

/-- Over an infinite field `K`, given finitely many nonzero vectors in `K^n`, there exists a
linear form `u` that does not vanish on any of them. -/
theorem exists_sum_mul_ne_zero_of_finite {n : ℕ} {K : Type*} [Field K] [Infinite K]
    (S : Finset (Fin n → K)) (hS : ∀ p ∈ S, p ≠ 0) :
    ∃ u : Fin n → K, ∀ p ∈ S, ∑ j : Fin n, u j * p j ≠ 0 := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun p hp ↦ ?_⟩
    exact absurd (_root_.funext fun j ↦ Fin.elim0 j) (hS p hp)
  | succ n ih =>
    let S₀ : Finset (Fin (n + 1) → K) := S.filter (fun p ↦ p 0 = 0)
    let S₁ : Finset (Fin (n + 1) → K) := S.filter (fun p ↦ p 0 ≠ 0)
    let S₀' : Finset (Fin n → K) := S₀.image (fun p j ↦ p j.succ)
    have hS₀' : ∀ q ∈ S₀', q ≠ 0 := by
      rintro q hq hq0
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hpS, hp0⟩ := Finset.mem_filter.mp hp
      apply hS p hpS
      ext j
      refine Fin.cases hp0 (fun k ↦ congrFun hq0 k) j
    obtain ⟨u', hu'⟩ := ih S₀' hS₀'
    let bad : Finset K := S₁.image (fun p ↦ -(∑ j : Fin n, u' j * p j.succ) / p 0)
    obtain ⟨u₀, hu₀⟩ := Infinite.exists_notMem_finset bad
    refine ⟨Fin.cons u₀ u', fun p hp hsum ↦ ?_⟩
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    by_cases hp0 : p 0 = 0
    · have hpS₀ : (fun j : Fin n ↦ p j.succ) ∈ S₀' :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hp0⟩)
      rw [hp0, mul_zero, zero_add] at hsum
      exact hu' _ hpS₀ hsum
    · have hpS₁ : p ∈ S₁ := Finset.mem_filter.mpr ⟨hp, hp0⟩
      apply hu₀
      refine Finset.mem_image.mpr ⟨p, hpS₁, ?_⟩
      exact (eq_div_of_mul_eq hp0 (eq_neg_of_add_eq_zero_left hsum)).symm

/-- Over an infinite field `K`, given finitely many nonzero pairwise non-proportional vectors in
`K^n`, there exist two linear forms `u, v` that vanish on none of the vectors and whose ratio
separates all vectors in `S`. -/
theorem exists_separating_linearForms_of_finite {n : ℕ} {K : Type*} [Field K] [Infinite K]
    (S : Finset (Fin n → K)) (hS_ne : ∀ p ∈ S, p ≠ 0)
    (hS_nonprop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ c : K, p ≠ c • q) :
    ∃ u v : Fin n → K,
      (∀ p ∈ S, ∑ j : Fin n, u j * p j ≠ 0) ∧
      (∀ p ∈ S, ∑ j : Fin n, v j * p j ≠ 0) ∧
      Function.Injective
        (fun p : S ↦ (∑ j : Fin n, u j * p.val j) / (∑ j : Fin n, v j * p.val j)) := by
  classical
  obtain ⟨u, hu⟩ := exists_sum_mul_ne_zero_of_finite S hS_ne
  let w : (Fin n → K) → (Fin n → K) → (Fin n → K) := fun p q j ↦
    (∑ m : Fin n, u m * p m) * q j - (∑ m : Fin n, u m * q m) * p j
  have hw_ne : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → w p q ≠ 0 := by
    intro p hp q hq hpq hw0
    have huq : ∑ m : Fin n, u m * q m ≠ 0 := hu q hq
    refine hS_nonprop p hp q hq hpq ((∑ m : Fin n, u m * p m) / (∑ m : Fin n, u m * q m)) ?_
    ext j
    have hj := sub_eq_zero.mp (congrFun hw0 j)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff huq, mul_comm, hj]
  let pairs : Finset ((Fin n → K) × (Fin n → K)) := (S ×ˢ S).filter (fun pq ↦ pq.1 ≠ pq.2)
  let T : Finset (Fin n → K) := S ∪ pairs.image (fun pq ↦ w pq.1 pq.2)
  have hT : ∀ z ∈ T, z ≠ 0 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzS | hzImg
    · exact hS_ne z hzS
    · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hzImg
      obtain ⟨hpqS, hpq_ne⟩ := Finset.mem_filter.mp hpq
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqS
      exact hw_ne p hp q hq hpq_ne
  obtain ⟨v, hv⟩ := exists_sum_mul_ne_zero_of_finite T hT
  have hvS : ∀ p ∈ S, ∑ j : Fin n, v j * p j ≠ 0 :=
    fun p hp ↦ hv p (Finset.mem_union_left _ hp)
  refine ⟨u, v, hu, hvS, fun p₁ p₂ heq ↦ ?_⟩
  by_contra hpne
  have hpne' : p₁.val ≠ p₂.val := fun h ↦ hpne (Subtype.ext h)
  have hwT : w p₁.val p₂.val ∈ T := by
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p₁.val, p₂.val), ?_, rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p₁.property, p₂.property⟩, hpne'⟩
  apply hv _ hwT
  have hlin : (∑ j : Fin n, v j * w p₁.val p₂.val j) =
      (∑ m : Fin n, u m * p₁.val m) * (∑ j : Fin n, v j * p₂.val j) -
        (∑ m : Fin n, u m * p₂.val m) * (∑ j : Fin n, v j * p₁.val j) := by
    simp only [w, mul_sub, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ ?_ <;>
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  rw [hlin, sub_eq_zero]
  exact (div_eq_div_iff (hvS p₁.val p₁.property) (hvS p₂.val p₂.property)).mp heq

end LinearFormAvoidance

/-! ### 2. Homogenization at infinity and bivariate homogeneous zero loci -/

section HomogenizationAndBivariate

private lemma homogeneousComponent_rename_succ {R : Type*} [CommSemiring R] (n m : ℕ)
    (p : MvPolynomial (Fin n) R) :
    homogeneousComponent m (rename Fin.succ p) = rename Fin.succ (homogeneousComponent m p) := by
  conv_lhs => rw [← p.sum_homogeneousComponent, map_sum, map_sum]
  by_cases hm : m < p.totalDegree + 1
  · rw [Finset.sum_eq_single m]
    · rw [homogeneousComponent_of_mem ((IsHomogeneous.rename_isHomogeneous_iff
        (Fin.succ_injective n)).mpr (homogeneousComponent_isHomogeneous m p)), ite_eq_left rfl]
    · intro j _ hjm
      rw [homogeneousComponent_of_mem ((IsHomogeneous.rename_isHomogeneous_iff
        (Fin.succ_injective n)).mpr (homogeneousComponent_isHomogeneous j p)),
        ite_eq_right (Ne.symm hjm)]
    · intro h
      exact absurd (Finset.mem_range.mpr hm) h
  · rw [homogeneousComponent_eq_zero m p (by omega), map_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [homogeneousComponent_of_mem ((IsHomogeneous.rename_isHomogeneous_iff
        (Fin.succ_injective n)).mpr (homogeneousComponent_isHomogeneous j p)),
        ite_eq_right (by have := Finset.mem_range.mp hj; omega)]

/-- Evaluating the degree-`m` projective homogenization of `p` at `(0, y)` extracts the value of
the degree-`m` homogeneous component of `p` at `y`. -/
theorem eval_projHomogenize_cons_zero {R : Type*} [CommRing R] (n m : ℕ)
    (p : MvPolynomial (Fin n) R) (y : Fin n → R) :
    eval (Fin.cons 0 y) (projHomogenize n m p) = eval y (homogeneousComponent m p) := by
  rw [projHomogenize_def, map_sum, Finset.sum_eq_single m]
  · simp only [Nat.sub_self, pow_zero, mul_one, homogeneousComponent_rename_succ, eval_rename]
    rfl
  · intro j hj hjm
    have hlt : j < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjm
    simp [Nat.sub_ne_zero_of_lt hlt]
  · intro hm
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

/-- Over a field `K`, the zero locus in `K^2` of any nonzero homogeneous polynomial `P`
is covered by scalar multiples of finitely many nonzero vectors. -/
theorem exists_finite_lines_of_homogeneous_ne_zero {K : Type*} [Field K]
    {m : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous m) (hP0 : P ≠ 0) :
    ∃ L : Finset (Fin 2 → K),
      (∀ q ∈ L, q ≠ 0) ∧ ∀ z : Fin 2 → K, eval z P = 0 → ∃ q ∈ L, ∃ c : K, z = c • q := by
  classical
  let q₁ : MvPolynomial (Fin 1) K := TauCeti.dehomogenize 0 P
  have hrec : projHomogenize 1 m q₁ = P := projHomogenize_dehomogenize_zero hP
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hP0 (by rw [← hrec, h0, projHomogenize_zero])
  let φ : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K := aeval (fun _ : Fin 1 ↦ Polynomial.X)
  let ψ : Polynomial K →ₐ[K] MvPolynomial (Fin 1) K := Polynomial.aeval (MvPolynomial.X 0)
  have hinv : ∀ p : MvPolynomial (Fin 1) K, ψ (φ p) = p := by
    have hcomp : ψ.comp φ = AlgHom.id K (MvPolynomial (Fin 1) K) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      simp [φ, ψ]
    intro p
    exact AlgHom.congr_fun hcomp p
  let qPoly : Polynomial K := φ q₁
  have hqPoly_ne : qPoly ≠ 0 := fun h0 ↦ hq₁_ne (by rw [← hinv q₁, show φ q₁ = 0 from h0, map_zero])
  have heval_poly : ∀ (t : K) (p : MvPolynomial (Fin 1) K),
      (φ p).eval t = eval (fun _ : Fin 1 ↦ t) p := by
    intro t p
    change (Polynomial.evalRingHom t).comp φ.toRingHom p = eval (fun _ : Fin 1 ↦ t) p
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)) p
    · simp [φ]
    · simp [φ]
  let L : Finset (Fin 2 → K) := insert ![0, 1] (qPoly.roots.toFinset.image (fun t ↦ ![1, t]))
  refine ⟨L, fun q hq ↦ ?_, fun z hz ↦ ?_⟩
  · rcases Finset.mem_insert.mp hq with rfl | hqImg
    · intro h0
      exact one_ne_zero (congrFun h0 1)
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hqImg
      intro h0
      exact one_ne_zero (congrFun h0 0)
  · rw [← hrec] at hz
    by_cases hz0 : z 0 = 0
    · refine ⟨![0, 1], Finset.mem_insert_self _ _, z 1, ?_⟩
      ext i
      fin_cases i
      · simp [hz0]
      · simp
    · have hq₁_deg : q₁.totalDegree ≤ m :=
        (TauCeti.totalDegree_dehomogenize_le 0 P).trans hP.totalDegree_le
      rw [eval_projHomogenize_of_ne_zero hq₁_deg hz0] at hz
      have hev0 : eval (fun i : Fin 1 ↦ z i.succ / z 0) q₁ = 0 :=
        (mul_eq_zero.mp hz).resolve_left (pow_ne_zero m hz0)
      have hroot : z 1 / z 0 ∈ qPoly.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hqPoly_ne, Polynomial.IsRoot.def,
          heval_poly, show (fun _ : Fin 1 ↦ z 1 / z 0) = fun i : Fin 1 ↦ z i.succ / z 0 from
            _root_.funext fun i ↦ by fin_cases i; rfl]
        exact hev0
      refine ⟨![1, z 1 / z 0],
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hroot), z 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp [mul_div_cancel₀ _ hz0]

end HomogenizationAndBivariate

/-! ### 3. Projective Bézout bound via the Macaulay U-resultant -/

section ProjectiveBezout

private lemma uResultant_natDegree_le {n : ℕ} (hn : 1 ≤ n) {d' : Fin n → ℕ}
    (hd' : ∀ i, 1 ≤ d' i) {K : Type*} [Field K]
    (Fpoly : Fin n → MvPolynomial (Fin n) (Polynomial K))
    (iLast : Fin n) (hcoeff : ∀ v : ResultantVar n d',
      ((Fpoly v.1).coeff v.2.val).natDegree ≤ resultantRowWeight iLast v) :
    (multivariateResultant hn hd' Fpoly).natDegree ≤ ∏ j ∈ Finset.univ.erase iLast, d' j := by
  classical
  rw [multivariateResultant_def]
  let U := MvPolynomial.map (Int.castRingHom (Polynomial K)) (univResultant hn hd')
  change (evalResultantCoeffs (d := d') Fpoly U).natDegree ≤ _
  rw [U.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hs_Z : s ∈ (univResultant hn hd').support := by
    have hc := mem_support_iff.mp hs
    rw [coeff_map] at hc
    exact mem_support_iff.mpr fun h0 ↦ hc (by rw [h0, map_zero])
  change (evalResultantCoeffs (d := d') Fpoly (monomial s (U.coeff s))).natDegree ≤ _
  rw [evalResultantCoeffs_def, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    Finsupp.prod]
  refine Polynomial.natDegree_mul_le.trans ?_
  have hU_deg : (U.coeff s).natDegree = 0 := by
    dsimp only [U]
    rw [coeff_map, show (Int.castRingHom (Polynomial K) ((univResultant hn hd').coeff s)) =
      Polynomial.C (((univResultant hn hd').coeff s : ℤ) : K) from by simp,
      Polynomial.natDegree_C]
  rw [hU_deg, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hw := isWeightedHomogeneous_row_univResultant hn hd' iLast (mem_support_iff.mp hs_Z)
  calc ∑ v ∈ s.support, (((Fpoly v.1).coeff v.2.val) ^ s v).natDegree
      ≤ ∑ v ∈ s.support, s v * resultantRowWeight iLast v :=
        Finset.sum_le_sum fun v _ ↦
          Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hcoeff v))
    _ = Finsupp.weight (resultantRowWeight iLast) s := by
        simp [Finsupp.weight_apply, Finsupp.sum]
    _ = ∏ j ∈ Finset.univ.erase iLast, d' j := hw

/-- **Projective Bézout Inequality**: over an algebraically closed field `K`, a system of `n - 1`
homogeneous polynomials `F_0, …, F_{n - 2}` of degrees `d_0, …, d_{n - 2} ≥ 1` in `n ≥ 1`
variables whose common nonzero zero locus is covered by finitely many pairwise non-proportional
points `S` has at most `∏ i, d_i` projective common zeros. -/
theorem card_projectiveCommonZeros_le {n : ℕ} (hn : 1 ≤ n) {d : Fin (n - 1) → ℕ}
    (hd : ∀ i, 1 ≤ d i) {K : Type*} [Field K] [IsAlgClosed K]
    {F : Fin (n - 1) → MvPolynomial (Fin n) K} (hF : ∀ i, (F i).IsHomogeneous (d i))
    {S : Finset (Fin n → K)} (hS_ne : ∀ p ∈ S, p ≠ 0)
    (hS_nonprop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ c : K, p ≠ c • q)
    (hS_root : ∀ p ∈ S, ∀ i, eval p (F i) = 0)
    (hS_cover : ∀ x : Fin n → K, x ≠ 0 → (∀ i, eval x (F i) = 0) →
      ∃ p ∈ S, ∃ c : K, x = c • p) :
    S.card ≤ ∏ i : Fin (n - 1), d i := by
  classical
  -- Step 1: Choose separating linear forms `u, v` on `S` and build `P`.
  obtain ⟨u, v, hu, hv, huv_inj⟩ := exists_separating_linearForms_of_finite S hS_ne hS_nonprop
  let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let d' : Fin n → ℕ := fun i ↦ if h : i.val < n - 1 then d ⟨i.val, h⟩ else 1
  have hd' : ∀ i : Fin n, 1 ≤ d' i := fun i ↦ by
    dsimp only [d']
    split_ifs with h
    · exact hd ⟨i.val, h⟩
    · exact le_rfl
  let linForm : MvPolynomial (Fin n) (Polynomial K) :=
    ∑ j : Fin n,
      MvPolynomial.C (Polynomial.C (u j) - Polynomial.C (v j) * Polynomial.X) * MvPolynomial.X j
  let Fpoly : Fin n → MvPolynomial (Fin n) (Polynomial K) := fun i ↦
    if h : i.val < n - 1 then MvPolynomial.map Polynomial.C (F ⟨i.val, h⟩) else linForm
  let P : Polynomial K := multivariateResultant hn hd' Fpoly
  -- Step 2: Characterize roots of `P` via base-change and the projective zero-locus theorem.
  have hP_eval : ∀ c : K, P.eval c = 0 ↔
      ∃ x : Fin n → K, x ≠ 0 ∧ (∀ i : Fin (n - 1), eval x (F i) = 0) ∧
        (∑ j : Fin n, u j * x j) - c * (∑ j : Fin n, v j * x j) = 0 := by
    intro c
    have hmap_C (p : MvPolynomial (Fin n) K) :
        MvPolynomial.map (Polynomial.evalRingHom c) (MvPolynomial.map Polynomial.C p) = p := by
      rw [MvPolynomial.map_map]
      have hid : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id K :=
        RingHom.ext fun r ↦ by simp
      rw [hid, MvPolynomial.map_id]
    have heval_lin (x : Fin n → K) :
        eval x (MvPolynomial.map (Polynomial.evalRingHom c) linForm) =
          (∑ j : Fin n, u j * x j) - c * (∑ j : Fin n, v j * x j) := by
      simp only [linForm, map_sum, map_mul, map_C, map_X, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        eval_C, eval_X, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ ↦ by ring)
    let Fc : Fin n → MvPolynomial (Fin n) K :=
      fun i ↦ MvPolynomial.map (Polynomial.evalRingHom c) (Fpoly i)
    have hFc_hom : ∀ i : Fin n, (Fc i).IsHomogeneous (d' i) := fun i ↦ by
      dsimp only [Fc, Fpoly, d']
      split_ifs with h
      · rw [hmap_C]
        exact hF ⟨i.val, h⟩
      · simp only [linForm, map_sum]
        exact IsHomogeneous.sum _ _ _ fun j _ ↦ by
          rw [map_mul, map_C, map_X]
          exact (isHomogeneous_X K j).C_mul _
    have hPc : P.eval c = multivariateResultant hn hd' Fc :=
      map_multivariateResultant hn hd' (Polynomial.evalRingHom c) Fpoly
    rw [hPc, multivariateResultant_eq_zero_iff hn hd' hFc_hom]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ⟨fun hx ↦ ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · have hxi := hx ⟨i.val, by omega⟩
      dsimp only [Fc, Fpoly] at hxi
      rw [dite_eq_left i.isLt, hmap_C] at hxi
      exact hxi
    · have hxi := hx iLast
      have hnot : ¬ (iLast.val < n - 1) := by dsimp [iLast]; omega
      dsimp only [Fc, Fpoly] at hxi
      rw [dite_eq_right hnot, heval_lin] at hxi
      exact hxi
    · rintro ⟨hxF, hxlin⟩ i
      by_cases hi : i.val < n - 1
      · dsimp only [Fc, Fpoly]
        rw [dite_eq_left hi, hmap_C]
        exact hxF ⟨i.val, hi⟩
      · dsimp only [Fc, Fpoly]
        rw [dite_eq_right hi, heval_lin]
        exact hxlin
  -- Step 3: Show `P ≠ 0` by checking `P(0) ≠ 0`, and embed `S` injectively into `P.roots`.
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hev0 : P.eval 0 = 0 := by rw [hP0, Polynomial.eval_zero]
    obtain ⟨x, hx_ne, hxF, hxlin⟩ := (hP_eval 0).mp hev0
    rw [zero_mul, sub_zero] at hxlin
    obtain ⟨p, hpS, a, rfl⟩ := hS_cover x hx_ne hxF
    have ha : a ≠ 0 := fun ha0 ↦ hx_ne (by rw [ha0, zero_smul])
    have hux : (∑ j : Fin n, u j * (a • p) j) = a * ∑ j : Fin n, u j * p j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]; ring
    rw [hux] at hxlin
    exact hu p hpS ((mul_eq_zero.mp hxlin).resolve_left ha)
  let t : S → K := fun p ↦ (∑ j : Fin n, u j * p.val j) / (∑ j : Fin n, v j * p.val j)
  have ht_root : ∀ p : S, t p ∈ P.roots.toFinset := by
    intro p
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
    refine ⟨p.val, hS_ne p.val p.property, hS_root p.val p.property, ?_⟩
    rw [div_mul_cancel₀ _ (hv p.val p.property), sub_self]
  -- Step 4: Bound `P.natDegree` by `∏ i, d i` via row-wise weighted homogeneity.
  have hdeg_le : P.natDegree ≤ ∏ i : Fin (n - 1), d i := by
    have hcoeff : ∀ w : ResultantVar n d',
        ((Fpoly w.1).coeff w.2.val).natDegree ≤ resultantRowWeight iLast w := by
      rintro ⟨k, β⟩
      by_cases hk : k.val < n - 1
      · have hkne : k ≠ iLast := Fin.ne_of_val_ne (by dsimp [iLast]; omega)
        rw [resultantRowWeight_of_ne hkne]
        dsimp only [Fpoly]
        rw [dite_eq_left hk, coeff_map, Polynomial.natDegree_C]
      · have hkeq : k = iLast := Fin.ext (by dsimp [iLast]; omega)
        subst hkeq
        rw [resultantRowWeight_eq_one]
        dsimp only [Fpoly]
        rw [dite_eq_right hk, coeff_sum]
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [coeff_C_mul, coeff_X]
        split_ifs
        · rw [mul_one]
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · simp
          · refine Polynomial.natDegree_mul_le.trans ?_
            simp
        · simp
    have hprod_eq : (∏ j ∈ Finset.univ.erase iLast, d' j) = ∏ i : Fin (n - 1), d i := by
      rw [← Finset.prod_coe_sort (Finset.univ.erase iLast)]
      refine Fintype.prod_equiv
        { toFun := fun j ↦ ⟨j.val.val, by
            have h1 : j.val ≠ iLast := (Finset.mem_erase.mp j.property).1
            have h2 := j.val.isLt
            have h3 : j.val.val ≠ n - 1 := fun h ↦ h1 (Fin.ext h)
            omega⟩
          invFun := fun i ↦ ⟨⟨i.val, by omega⟩, Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by dsimp [iLast]; omega), Finset.mem_univ _⟩⟩
          left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
          right_inv := fun _ ↦ Fin.ext rfl } _ _ fun j ↦ ?_
      dsimp only [d']
      have hj_lt : j.val.val < n - 1 := by
        have h1 : j.val ≠ iLast := (Finset.mem_erase.mp j.property).1
        have h2 := j.val.isLt
        have h3 : j.val.val ≠ n - 1 := fun h ↦ h1 (Fin.ext h)
        omega
      rw [dite_eq_left hj_lt]
      rfl
    exact (uResultant_natDegree_le hn hd' Fpoly iLast hcoeff).trans hprod_eq.le
  calc S.card
      = Fintype.card S := (Fintype.card_coe S).symm
    _ = (Finset.univ (α := S)).card := (Finset.card_univ).symm
    _ = ((Finset.univ (α := S)).image t).card := (Finset.card_image_of_injective _ huv_inj).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card fun a ha ↦ by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
        exact ht_root p
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ ∏ i : Fin (n - 1), d i := hdeg_le

end ProjectiveBezout

/-! ### 4. Affine Bézout bound with finitely many points at infinity -/

section AffineBezout

private lemma exists_nonprop_sub_finset {k : ℕ} {K : Type*} [Field K]
    (A : Finset (Fin k → K)) (hA : ∀ x ∈ A, x ≠ 0) :
    ∃ B ⊆ A, (∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∀ c : K, p ≠ c • q) ∧
      ∀ a ∈ A, ∃ b ∈ B, ∃ c : K, a = c • b := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a A' ha ih =>
    have hA' : ∀ x ∈ A', x ≠ 0 := fun x hx ↦ hA x (Finset.mem_insert_of_mem hx)
    obtain ⟨B', hB'sub, hB'nonprop, hB'cov⟩ := ih hA'
    by_cases hcov : ∃ b ∈ B', ∃ c : K, a = c • b
    · refine ⟨B', hB'sub.trans (Finset.subset_insert a A'), hB'nonprop, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxA'
      · exact hcov
      · exact hB'cov x hxA'
    · refine ⟨insert a B', Finset.insert_subset_insert a hB'sub, ?_, fun x hx ↦ ?_⟩
      · intro p hp q hq hpq c hpcq
        rcases Finset.mem_insert.mp hp with rfl | hpB' <;>
          rcases Finset.mem_insert.mp hq with rfl | hqB'
        · exact hpq rfl
        · exact hcov ⟨q, hqB', c, hpcq⟩
        · have hp_ne : p ≠ 0 := hA p (Finset.mem_insert_of_mem (hB'sub hpB'))
          have hc : c ≠ 0 := fun hc0 ↦ hp_ne (by rw [hpcq, hc0, zero_smul])
          refine hcov ⟨p, hpB', c⁻¹, ?_⟩
          rw [hpcq, smul_smul, inv_mul_cancel₀ hc, one_smul]
        · exact hB'nonprop p hpB' q hqB' hpq c hpcq
      · rcases Finset.mem_insert.mp hx with rfl | hxA'
        · exact ⟨x, Finset.mem_insert_self x B', 1, (one_smul K x).symm⟩
        · obtain ⟨b, hbB', c, hxb⟩ := hB'cov x hxA'
          exact ⟨b, Finset.mem_insert_of_mem hbB', c, hxb⟩

/-- **Affine Bézout Inequality**: over an algebraically closed field `K`, if a system
`f_0, …, f_{m - 1}` of polynomials of total degrees `totalDegree (f_i) ≤ d_i` (`1 ≤ d_i`) in
`m` variables has a finite affine common zero set and the leading homogeneous components
`homogeneousComponent (d_i) (f_i)` have only finitely many projective common zeros at infinity,
then the affine common zero locus has cardinality at most `∏ i, d_i`. -/
theorem ncard_affineCommonZeros_le_of_finite_at_infinity {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ i, 1 ≤ d i) {K : Type*} [Field K] [IsAlgClosed K]
    {f : Fin m → MvPolynomial (Fin m) K} (hf : ∀ i, (f i).totalDegree ≤ d i)
    (hfin : {x : Fin m → K | ∀ i, eval x (f i) = 0}.Finite)
    (hinf : ∃ S_inf : Finset (Fin m → K), ∀ y : Fin m → K, y ≠ 0 →
      (∀ i, eval y (homogeneousComponent (d i) (f i)) = 0) →
      ∃ q ∈ S_inf, ∃ c : K, y = c • q) :
    {x : Fin m → K | ∀ i, eval x (f i) = 0}.ncard ≤ ∏ i : Fin m, d i := by
  classical
  -- Step 1: Embed affine zeros as `S₁ = (1, x)` and select representatives `S₂` at infinity.
  let Z_aff : Set (Fin m → K) := {x : Fin m → K | ∀ i, eval x (f i) = 0}
  let S_aff : Finset (Fin m → K) := hfin.toFinset
  let S₁ : Finset (Fin (m + 1) → K) := S_aff.image (Fin.cons 1)
  obtain ⟨S_inf, hS_inf⟩ := hinf
  let S_inf' : Finset (Fin m → K) :=
    S_inf.filter (fun q ↦ q ≠ 0 ∧ ∀ i, eval q (homogeneousComponent (d i) (f i)) = 0)
  let A₂ : Finset (Fin (m + 1) → K) := S_inf'.image (Fin.cons 0)
  have hA₂_ne : ∀ p ∈ A₂, p ≠ 0 := by
    intro p hp hp0
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hq_ne : q ≠ 0 := (Finset.mem_filter.mp hq).2.1
    apply hq_ne
    ext i
    simpa using congrFun hp0 i.succ
  obtain ⟨S₂, hS₂sub, hS₂nonprop, hS₂cov⟩ := exists_nonprop_sub_finset A₂ hA₂_ne
  let S : Finset (Fin (m + 1) → K) := S₁ ∪ S₂
  -- Step 2: Homogenize `f` and verify `S` consists of pairwise non-proportional common zeros.
  let F : Fin m → MvPolynomial (Fin (m + 1)) K := fun i ↦ projHomogenize m (d i) (f i)
  have hF_hom : ∀ i : Fin m, (F i).IsHomogeneous (d i) :=
    fun i ↦ isHomogeneous_projHomogenize m (d i) (f i)
  have hS_ne : ∀ p ∈ S, p ≠ 0 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp1
      intro h0
      exact one_ne_zero (congrFun h0 0)
    · exact hA₂_ne p (hS₂sub hp2)
  have hS_nonprop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ c : K, p ≠ c • q := by
    intro p hp q hq hpq c hpcq
    rcases Finset.mem_union.mp hp with hp1 | hp2 <;>
      rcases Finset.mem_union.mp hq with hq1 | hq2
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq1
      have hc1 : (1 : K) = c := by simpa using congrFun hpcq 0
      subst hc1
      rw [one_smul] at hpcq
      exact hpq hpcq
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp (hS₂sub hq2)
      have h0 : (1 : K) = 0 := by simpa using congrFun hpcq 0
      exact one_ne_zero h0
    · obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp (hS₂sub hp2)
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq1
      have hc0 : (0 : K) = c := by simpa using congrFun hpcq 0
      subst hc0
      rw [zero_smul] at hpcq
      exact hS_ne _ hp hpcq
    · exact hS₂nonprop p hp2 q hq2 hpq c hpcq
  have hS_root : ∀ p ∈ S, ∀ i : Fin m, eval p (F i) = 0 := by
    intro p hp i
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp1
      rw [eval_projHomogenize_cons_one (hf i)]
      exact (hfin.mem_toFinset.mp hx) i
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hS₂sub hp2)
      rw [eval_projHomogenize_cons_zero]
      exact (Finset.mem_filter.mp hq).2.2 i
  -- Step 3: Show every nonzero projective common zero of `F` is a multiple of some `p ∈ S`.
  have hS_cover : ∀ z : Fin (m + 1) → K, z ≠ 0 → (∀ i : Fin m, eval z (F i) = 0) →
      ∃ p ∈ S, ∃ c : K, z = c • p := by
    intro z hz_ne hzF
    by_cases hz0 : z 0 = 0
    · let y : Fin m → K := fun i ↦ z i.succ
      have hy_ne : y ≠ 0 := by
        intro hy0
        apply hz_ne
        ext j
        refine Fin.cases hz0 (fun i ↦ congrFun hy0 i) j
      have hz_eq : z = Fin.cons 0 y := by
        ext j
        refine Fin.cases hz0 (fun i ↦ rfl) j
      have hy_hom : ∀ i : Fin m, eval y (homogeneousComponent (d i) (f i)) = 0 := fun i ↦ by
        rw [← eval_projHomogenize_cons_zero, ← hz_eq]
        exact hzF i
      obtain ⟨q, hq_inf, c₁, hy_eq⟩ := hS_inf y hy_ne hy_hom
      have hc₁ : c₁ ≠ 0 := fun hc0 ↦ hy_ne (by rw [hy_eq, hc0, zero_smul])
      have hq_mem : q ∈ S_inf' := by
        refine Finset.mem_filter.mpr ⟨hq_inf, fun hq0 ↦ hy_ne (by rw [hy_eq, hq0, smul_zero]),
          fun i ↦ ?_⟩
        have hhom := IsHomogeneous.eval_smul (homogeneousComponent_isHomogeneous (d i) (f i)) c₁ q
        rw [← hy_eq, hy_hom i] at hhom
        exact (mul_eq_zero.mp hhom.symm).resolve_left (pow_ne_zero (d i) hc₁)
      obtain ⟨p, hpS₂, c₂, hp_eq⟩ := hS₂cov (Fin.cons 0 q) (Finset.mem_image_of_mem _ hq_mem)
      refine ⟨p, Finset.mem_union_right _ hpS₂, c₁ * c₂, ?_⟩
      rw [hz_eq, hy_eq, show Fin.cons (0 : K) (c₁ • q) = c₁ • Fin.cons 0 q by
        ext j; refine Fin.cases (by simp) (fun i ↦ by simp) j, hp_eq, smul_smul]
    · let x : Fin m → K := fun i ↦ z i.succ / z 0
      have hx_aff : x ∈ S_aff := by
        rw [hfin.mem_toFinset]
        intro i
        have hFi := hzF i
        rw [eval_projHomogenize_of_ne_zero (hf i) hz0] at hFi
        exact (mul_eq_zero.mp hFi).resolve_left (pow_ne_zero (d i) hz0)
      refine ⟨Fin.cons 1 x, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx_aff), z 0, ?_⟩
      ext j
      refine Fin.cases (by simp) (fun i ↦ by simp [x, mul_div_cancel₀ _ hz0]) j
  -- Step 4: Apply the projective Bézout inequality and conclude via `S₁.card = Z_aff.ncard`.
  have hbez := card_projectiveCommonZeros_le (n := m + 1) (Nat.succ_pos m) hd hF_hom
    hS_ne hS_nonprop hS_root hS_cover
  have hncard : Z_aff.ncard = S₁.card := by
    have hZ_eq : Z_aff = ↑S_aff := hfin.coe_toFinset.symm
    rw [hZ_eq, Set.ncard_coe_finset]
    exact (Finset.card_image_of_injective S_aff (Fin.cons_right_injective 1)).symm
  exact hncard ▸ (Finset.card_le_card (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))).trans hbez

end AffineBezout

end MvPolynomial
