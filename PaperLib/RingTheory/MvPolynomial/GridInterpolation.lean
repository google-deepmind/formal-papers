module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Multivariate Lagrange Interpolation and Subcube Reduction on Cartesian Grids

This module develops multivariate Lagrange interpolation over finite Cartesian product grids
`∏ i : σ, S i` over an arbitrary field `K`, coordinate monic-remainder degree reduction, uniform
support-size lower bounds, and two-point Boolean subcube multilinear extraction under standard Lean
axioms:

1. **Product-grid vanishing and univariate nodal basis polynomials**: vanishing and uniqueness on
   Cartesian grids over integral domains via Alon's Combinatorial Nullstellensatz, and
   `PaperLib.Polynomial.gridNodalPoly s a` wrapping `Lagrange.basis s id a` (returning `0` when
   `a ∉ s`) without requiring `[DecidableEq K]`.
2. **Multivariate Cartesian-grid Lagrange interpolation**: over `[Fintype σ] [Field K]` and
   `S : σ → Finset K`, `PaperLib.MvPolynomial.gridBasisPoly S u` and
   `PaperLib.MvPolynomial.gridInterpPoly S f` interpolate `f : (∀ i, S i) → K` with coordinatewise
   degree `< (S i).card`, full `K`-linearity, uniqueness, and total-degree minimality.
3. **Uniform-grid support bound and two-point Boolean subcube extraction**: on a uniform grid
   `S = fun _ ↦ A`, `exists_mem_support_gridInterpPoly_mul_card_ge` produces a support monomial
   `μ` with `totalDegree ≤ (A.card - 1) * μ.support.card`; for any grid `S` and any
   `μ ∈ (gridInterpPoly S f).support`, `exists_boolSubcube_multilinear_top_coeff_ne_zero` extracts
   grid points `x₀, x₁ : ∀ i, S i` distinct on `I = μ.support` and a multilinear polynomial
   `q : MvPolynomial I K` agreeing with `f ∘ boolSubcubeEmb I x₀ x₁` on `{0, 1}^I` with nonzero
   top multilinear coefficient and `q.totalDegree = I.card`.

## Main definitions

* `PaperLib.Polynomial.gridNodalPoly`: univariate Lagrange nodal basis polynomial on a finite set.
* `PaperLib.MvPolynomial.gridBasisPoly`, `PaperLib.MvPolynomial.gridInterpPoly`: multivariate
  Cartesian-grid Lagrange basis and interpolating polynomials.
* `PaperLib.MvPolynomial.boolSubcubeEmb`: two-point Boolean subcube embedding into `∀ i, β i`.

## Main results

* `PaperLib.MvPolynomial.eq_zero_of_degreeOf_lt_card_of_eval_eq_zero`,
  `PaperLib.MvPolynomial.eq_of_degreeOf_lt_card_of_eval_eq`: Cartesian product-grid vanishing and
  uniqueness over integral domains.
* `PaperLib.Polynomial.eval_gridNodalPoly`, `PaperLib.Polynomial.natDegree_gridNodalPoly`,
  `PaperLib.Polynomial.sum_gridNodalPoly`: Kronecker-delta evaluation, degree, and partition of
  unity for `gridNodalPoly`.
* `PaperLib.MvPolynomial.eval_gridInterpPoly`, `PaperLib.MvPolynomial.degreeOf_gridInterpPoly_le`,
  `PaperLib.MvPolynomial.eq_gridInterpPoly_of_degreeOf_lt_of_eval_eq`,
  `PaperLib.MvPolynomial.totalDegree_gridInterpPoly_le`: evaluation, partial-degree bounds,
  uniqueness, and total-degree minimality of `gridInterpPoly`.
* `PaperLib.MvPolynomial.exists_mem_support_gridInterpPoly_mul_card_ge`,
  `PaperLib.MvPolynomial.exists_boolSubcube_multilinear_top_coeff_ne_zero`: uniform-grid support
  cardinality lower bound and two-point Boolean subcube multilinear extraction.

## References

* N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. 8 (1999), no. 1–2, 7–29,
  doi:10.1017/S0963548398003411.
* S. Jukna, *Extremal Combinatorics: With Applications in Computer Science*, 2nd ed., Springer,
  Heidelberg, 2011, ISBN 978-3-642-17363-9.
* Sara Asensio, Yuval Filmus, Ignacio García-Marco, Kolja Knauer, *Sensitivity and Hamming
  graphs*, arXiv:2505.08951 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section GridNodalPoly

variable {K : Type*} [Field K]

/-- Univariate Lagrange nodal basis polynomial for `a : K` on a finite node set `s : Finset K`:
equals `Lagrange.basis s id a` when `a ∈ s`, and `0` when `a ∉ s`. -/
noncomputable def gridNodalPoly (s : Finset K) (a : K) : K[X] := by
  classical
  exact if a ∈ s then Lagrange.basis s id a else 0

private lemma gridNodalPoly_eq_ite [DecidableEq K] (s : Finset K) (a : K) :
    gridNodalPoly s a = if a ∈ s then Lagrange.basis s id a else 0 := by
  unfold gridNodalPoly; convert rfl

/-- On `a ∈ s`, `gridNodalPoly s a` coincides with `Lagrange.basis s id a`. -/
theorem gridNodalPoly_eq_lagrange_basis [DecidableEq K] {s : Finset K} {a : K} (ha : a ∈ s) :
    gridNodalPoly s a = Lagrange.basis s id a := by
  simp [gridNodalPoly_eq_ite, ha]

/-- Explicit product formula for `gridNodalPoly s a` when `a ∈ s`. -/
theorem gridNodalPoly_eq_prod [DecidableEq K] {s : Finset K} {a : K} (ha : a ∈ s) :
    gridNodalPoly s a = ∏ b ∈ s.erase a, C (a - b)⁻¹ * (X - C b) :=
  gridNodalPoly_eq_lagrange_basis ha

@[simp]
theorem gridNodalPoly_of_notMem {s : Finset K} {a : K} (ha : a ∉ s) :
    gridNodalPoly s a = 0 := by
  classical
  simp [gridNodalPoly_eq_ite, ha]

@[simp]
theorem gridNodalPoly_singleton (a : K) : gridNodalPoly ({a} : Finset K) a = 1 := by
  classical
  rw [gridNodalPoly_eq_lagrange_basis (Finset.mem_singleton_self a), Lagrange.basis_singleton]

@[simp]
theorem eval_gridNodalPoly_self {s : Finset K} {a : K} (ha : a ∈ s) :
    (gridNodalPoly s a).eval a = 1 := by
  classical
  rw [gridNodalPoly_eq_lagrange_basis ha]
  exact Lagrange.eval_basis_self Function.injective_id.injOn ha

@[simp]
theorem eval_gridNodalPoly_of_ne {s : Finset K} {a b : K} (hab : a ≠ b) (hb : b ∈ s) :
    (gridNodalPoly s a).eval b = 0 := by
  classical
  by_cases ha : a ∈ s
  · rw [gridNodalPoly_eq_lagrange_basis ha]
    exact Lagrange.eval_basis_of_ne (v := id) hab hb
  · rw [gridNodalPoly_of_notMem ha, eval_zero]

/-- Kronecker-delta evaluation of `gridNodalPoly s a` on `s`. -/
theorem eval_gridNodalPoly {s : Finset K} {a b : K} (ha : a ∈ s) (hb : b ∈ s)
    [Decidable (b = a)] :
    (gridNodalPoly s a).eval b = if b = a then 1 else 0 := by
  split_ifs with hba
  · subst hba
    exact eval_gridNodalPoly_self ha
  · exact eval_gridNodalPoly_of_ne (Ne.symm hba) hb

@[simp]
theorem natDegree_gridNodalPoly {s : Finset K} {a : K} (ha : a ∈ s) :
    (gridNodalPoly s a).natDegree = s.card - 1 := by
  classical
  rw [gridNodalPoly_eq_lagrange_basis ha]
  exact Lagrange.natDegree_basis Function.injective_id.injOn ha

/-- Unconditional degree bound `(gridNodalPoly s a).natDegree ≤ s.card - 1` for every `a : K`. -/
theorem natDegree_gridNodalPoly_le (s : Finset K) (a : K) :
    (gridNodalPoly s a).natDegree ≤ s.card - 1 := by
  by_cases ha : a ∈ s
  · exact (natDegree_gridNodalPoly ha).le
  · rw [gridNodalPoly_of_notMem ha, natDegree_zero]
    exact Nat.zero_le _

/-- For `a ∈ s`, `gridNodalPoly s a` is nonzero. -/
theorem gridNodalPoly_ne_zero {s : Finset K} {a : K} (ha : a ∈ s) :
    gridNodalPoly s a ≠ 0 := by
  classical
  rw [gridNodalPoly_eq_lagrange_basis ha]
  exact Lagrange.basis_ne_zero Function.injective_id.injOn ha

/-- Partition of unity for `gridNodalPoly` over a nonempty finite set `s`. -/
theorem sum_gridNodalPoly {s : Finset K} (hs : s.Nonempty) :
    ∑ a ∈ s, gridNodalPoly s a = 1 := by
  classical
  calc
    ∑ a ∈ s, gridNodalPoly s a = ∑ a ∈ s, Lagrange.basis s id a :=
      Finset.sum_congr rfl fun a ha ↦ gridNodalPoly_eq_lagrange_basis ha
    _ = 1 := Lagrange.sum_basis Function.injective_id.injOn hs

end GridNodalPoly

end PaperLib.Polynomial

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open PaperLib.Polynomial

/-! ### 1. Cartesian Product-Grid Vanishing and Uniqueness -/

section ProductVanishing

variable {R σ : Type*} [CommRing R] [IsDomain R]

/-- **Cartesian Product-Grid Vanishing**: over an integral domain `R`, a polynomial
`p : MvPolynomial σ R` satisfying `p.degreeOf i < (S i).card` for every coordinate `i` that
vanishes at every point of `∏ i, S i` is identically `0`. -/
theorem eq_zero_of_degreeOf_lt_card_of_eval_eq_zero {S : σ → Finset R} {p : MvPolynomial σ R}
    (hdeg : ∀ i, p.degreeOf i < (S i).card)
    (heval : ∀ x : σ → R, (∀ i, x i ∈ S i) → p.eval x = 0) :
    p = 0 := by
  classical
  by_contra hp
  obtain ⟨s, q, rfl⟩ := exists_finset_rename p
  have hq : q ≠ 0 := by rintro rfl; exact hp (map_zero _)
  have hx₀ : ∀ i, (S i).Nonempty := fun i ↦ Finset.card_pos.mp ((Nat.zero_le _).trans_lt (hdeg i))
  choose x₀ hx₀ using hx₀
  obtain ⟨t, ht_mem, ht_max⟩ :=
    Finset.exists_mem_eq_sup q.support (support_nonempty.mpr hq) fun u ↦ u.sum fun _ e ↦ e
  have ht_deg : q.totalDegree = t.degree := by
    rw [totalDegree, ht_max]; rfl
  have hmap_mem : t.mapDomain (Subtype.val : s → σ) ∈ (rename Subtype.val q).support := by
    rw [mem_support_iff, coeff_rename_mapDomain _ Subtype.val_injective]
    exact mem_support_iff.mp ht_mem
  have ht_lt : ∀ j : s, t j < (S j.val).card := fun j ↦ by
    have hle : t j ≤ (rename Subtype.val q).degreeOf j.val := by
      have happ : (t.mapDomain (Subtype.val : s → σ)) j.val = t j := by
        rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
        simp only [Finsupp.single_apply, Subtype.val_injective.eq_iff, Finset.sum_ite_eq]
        split_ifs with h
        · rfl
        · exact (Finsupp.notMem_support_iff.mp h).symm
      exact happ ▸ le_degreeOf_of_mem_support j.val hmap_mem
    exact hle.trans_lt (hdeg j.val)
  obtain ⟨y, hy, hne⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero q t
    (mem_support_iff.mp ht_mem) ht_deg (fun j : s ↦ S j.val) ht_lt
  let x : σ → R := fun i ↦ if hi : i ∈ s then y ⟨i, hi⟩ else x₀ i
  have hx : ∀ i, x i ∈ S i := fun i ↦ by
    by_cases hi : i ∈ s
    · simpa [x, hi] using hy ⟨i, hi⟩
    · simp [x, hi, hx₀]
  have hcomp : x ∘ (Subtype.val : s → σ) = y := by
    ext ⟨i, hi⟩; simp [x, hi]
  exact hne (by simpa [eval_rename, hcomp] using heval x hx)

/-- **Cartesian Product-Grid Uniqueness**: over an integral domain `R`, two polynomials
`p, q : MvPolynomial σ R` of coordinatewise degree `< (S i).card` that agree on `∏ i, S i` are
equal. -/
theorem eq_of_degreeOf_lt_card_of_eval_eq {S : σ → Finset R} {p q : MvPolynomial σ R}
    (hp : ∀ i, p.degreeOf i < (S i).card) (hq : ∀ i, q.degreeOf i < (S i).card)
    (heval : ∀ x : σ → R, (∀ i, x i ∈ S i) → p.eval x = q.eval x) :
    p = q := by
  refine sub_eq_zero.mp (eq_zero_of_degreeOf_lt_card_of_eval_eq_zero (S := S) (fun i ↦ ?_) ?_)
  · have hneg : (-q).degreeOf i = q.degreeOf i := by simp only [degreeOf_eq_sup, support_neg]
    rw [sub_eq_add_neg]
    exact (degreeOf_add_le i p (-q)).trans_lt (max_lt (hp i) (hneg.trans_lt (hq i)))
  · intro x hx
    rw [eval_sub, heval x hx, sub_self]

end ProductVanishing

/-! ### 2. Helper Degree and Monomial-Expansion Lemmas -/

section Helpers

private lemma degreeOf_monomial_le {R σ : Type*} [CommSemiring R] (m : σ →₀ ℕ) (c : R) (i : σ) :
    (monomial m c).degreeOf i ≤ m i := by
  classical
  refine degreeOf_le_iff.mpr fun s hs ↦ ?_
  rcases eq_or_ne s m with rfl | hne
  · exact le_rfl
  · exact absurd hs (notMem_support_iff.mpr (by simp [coeff_monomial, hne]))

private lemma degreeOf_monomial_eq_of_ne_zero {R σ : Type*} [CommSemiring R] (m : σ →₀ ℕ) {c : R}
    (hc : c ≠ 0) (i : σ) : (monomial m c).degreeOf i = m i := by
  classical
  refine le_antisymm (degreeOf_monomial_le m c i) ?_
  exact le_degreeOf_of_mem_support i (mem_support_iff.mpr (by simpa [coeff_monomial] using hc))

private lemma eval_aeval_eq {R σ τ : Type*} [CommSemiring R] (w : τ → R)
    (g : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    eval w (aeval g p) = eval (fun k ↦ eval w (g k)) p := by
  rw [← aeval_eq_eval, comp_aeval_apply]
  rfl

private lemma degreeOf_aeval_X_le {R σ : Type*} [CommSemiring R] (i : σ) (P : _root_.Polynomial R) :
    (_root_.Polynomial.aeval (X i : MvPolynomial σ R) P).degreeOf i ≤ P.natDegree := by
  conv_lhs => rw [P.as_sum_range' (P.natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  rw [_root_.Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one,
    C_mul_X_pow_eq_monomial]
  exact (degreeOf_monomial_le _ _ i).trans
    (by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)])

private lemma degreeOf_aeval_X_of_ne {R σ : Type*} [CommSemiring R] {i j : σ} (h : j ≠ i)
    (P : _root_.Polynomial R) :
    (_root_.Polynomial.aeval (X i : MvPolynomial σ R) P).degreeOf j = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rw [P.as_sum_range' (P.natDegree + 1) (Nat.lt_succ_self _), map_sum]
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun k _hk ↦ ?_)
  rw [_root_.Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one]
  exact (degreeOf_C_mul_le _ j _).trans (by rw [degreeOf_X_pow_of_ne k h])

private lemma eval_aeval_X_eq {R σ : Type*} [CommSemiring R] (x : σ → R) (i : σ)
    (P : _root_.Polynomial R) :
    eval x (_root_.Polynomial.aeval (X i : MvPolynomial σ R) P) = P.eval (x i) := by
  induction P using _root_.Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [_root_.Polynomial.eval_monomial]

private lemma monomial_erase_mul_aeval_X {R σ : Type*} [CommSemiring R]
    (m : σ →₀ ℕ) (c : R) (i : σ) (P : _root_.Polynomial R) :
    monomial (m.erase i) c * _root_.Polynomial.aeval (X i : MvPolynomial σ R) P =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        monomial (m.erase i + Finsupp.single i k) (c * P.coeff k) := by
  conv_lhs => rw [P.as_sum_range' (P.natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _hk ↦ ?_
  rw [_root_.Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one,
    X_pow_eq_monomial, C_mul_monomial, mul_one, monomial_mul_monomial]

private lemma erase_add_single_self {σ : Type*} (m : σ →₀ ℕ) (i : σ) :
    m.erase i + Finsupp.single i (m i) = m := by
  classical
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma sum_erase_add_single_eq {σ : Type*} (m : σ →₀ ℕ) (i : σ) (k : ℕ) :
    ((m.erase i + Finsupp.single i k).sum fun _ e ↦ e) = (m.erase i).sum (fun _ e ↦ e) + k := by
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]

private lemma sum_erase_add_apply {σ : Type*} (m : σ →₀ ℕ) (i : σ) :
    (m.erase i).sum (fun _ e ↦ e) + m i = m.sum fun _ e ↦ e := by
  simpa [erase_add_single_self m i] using (sum_erase_add_single_eq m i (m i)).symm

private lemma coeff_eq_zero_of_degreeOf_lt {R σ : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (i : σ) {m : σ →₀ ℕ} (h : p.degreeOf i < m i) : p.coeff m = 0 :=
  notMem_support_iff.mp (notMem_support_of_degreeOf_lt i h)

private lemma coeff_add_apply {R σ : Type*} [CommSemiring R] (p q : MvPolynomial σ R)
    (m : σ →₀ ℕ) : (p + q).coeff m = p.coeff m + q.coeff m := by simp

end Helpers

/-! ### 3. Multivariate Cartesian-Grid Lagrange Interpolation -/

section GridInterp

variable {σ K : Type*} [Fintype σ] [Field K]

/-- Multivariate Lagrange basis polynomial `∏ i : σ, L_{S i, u i}(X i)` at a Cartesian grid point
`u : ∀ i, S i`. -/
noncomputable def gridBasisPoly (S : σ → Finset K) (u : ∀ i, S i) : MvPolynomial σ K :=
  ∏ i : σ, _root_.Polynomial.aeval (X i) (gridNodalPoly (S i) (u i))

/-- Multivariate Lagrange interpolating polynomial `∑ u : ∀ i, S i, C (f u) * gridBasisPoly S u`
representing `f : (∀ i, S i) → K` on the Cartesian grid `∏ i, S i`. -/
noncomputable def gridInterpPoly (S : σ → Finset K) (f : (∀ i, S i) → K) : MvPolynomial σ K := by
  classical
  exact ∑ u : ∀ i, S i, C (f u) * gridBasisPoly S u

private lemma gridInterpPoly_eq_sum [DecidableEq σ] (S : σ → Finset K) (f : (∀ i, S i) → K) :
    gridInterpPoly S f = ∑ u : ∀ i, S i, C (f u) * gridBasisPoly S u := by
  unfold gridInterpPoly; convert rfl

/-- On an empty Cartesian grid `IsEmpty (∀ i, S i)`, `gridInterpPoly S f = 0`. -/
@[simp]
theorem gridInterpPoly_of_isEmpty (S : σ → Finset K) [IsEmpty (∀ i, S i)]
    (f : (∀ i, S i) → K) : gridInterpPoly S f = 0 := by
  classical
  simp [gridInterpPoly_eq_sum]

@[simp]
theorem eval_gridBasisPoly_self (S : σ → Finset K) (u : ∀ i, S i) :
    eval (fun i ↦ (u i : K)) (gridBasisPoly S u) = 1 := by
  rw [gridBasisPoly, map_prod]
  refine Finset.prod_eq_one fun i _hi ↦ ?_
  rw [eval_aeval_X_eq]
  exact eval_gridNodalPoly_self (u i).property

/-- Evaluation of `gridBasisPoly S u` vanishes at any distinct grid point `x ≠ u`. -/
theorem eval_gridBasisPoly_of_ne {S : σ → Finset K} {u x : ∀ i, S i} (hx : x ≠ u) :
    eval (fun i ↦ (x i : K)) (gridBasisPoly S u) = 0 := by
  have hex : ∃ i, x i ≠ u i := by
    by_contra! hall
    exact hx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [gridBasisPoly, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rw [eval_aeval_X_eq]
  exact eval_gridNodalPoly_of_ne (fun h ↦ hi₀ (Subtype.ext h.symm)) (x i₀).property

/-- Kronecker-delta evaluation of `gridBasisPoly` on `∀ i, S i`. -/
theorem eval_gridBasisPoly (S : σ → Finset K) (u x : ∀ i, S i) [Decidable (x = u)] :
    eval (fun i ↦ (x i : K)) (gridBasisPoly S u) = if x = u then 1 else 0 := by
  split_ifs with hxu
  · subst x; exact eval_gridBasisPoly_self S u
  · exact eval_gridBasisPoly_of_ne hxu

@[simp]
theorem eval_gridInterpPoly (S : σ → Finset K) (f : (∀ i, S i) → K) (x : ∀ i, S i) :
    eval (fun i ↦ (x i : K)) (gridInterpPoly S f) = f x := by
  classical
  rw [gridInterpPoly_eq_sum, map_sum]
  simp [eval_gridBasisPoly]

/-- Partial degree bound `(gridBasisPoly S u).degreeOf i ≤ (S i).card - 1`. -/
theorem degreeOf_gridBasisPoly_le (S : σ → Finset K) (u : ∀ i, S i) (i : σ) :
    (gridBasisPoly S u).degreeOf i ≤ (S i).card - 1 := by
  classical
  rw [gridBasisPoly]
  refine (degreeOf_prod_le i Finset.univ _).trans ?_
  rw [Finset.sum_eq_single i
    (fun j _hj hne ↦ degreeOf_aeval_X_of_ne hne.symm _)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  exact (degreeOf_aeval_X_le i _).trans (natDegree_gridNodalPoly_le (S i) (u i))

/-- Strict partial degree bound `(gridBasisPoly S u).degreeOf i < (S i).card`. -/
theorem degreeOf_gridBasisPoly_lt (S : σ → Finset K) (u : ∀ i, S i) (i : σ) :
    (gridBasisPoly S u).degreeOf i < (S i).card :=
  (degreeOf_gridBasisPoly_le S u i).trans_lt
    (Nat.sub_lt (Finset.card_pos.mpr ⟨u i, (u i).property⟩) Nat.zero_lt_one)

/-- Partial degree bound `(gridInterpPoly S f).degreeOf i ≤ (S i).card - 1`. -/
theorem degreeOf_gridInterpPoly_le (S : σ → Finset K) (f : (∀ i, S i) → K) (i : σ) :
    (gridInterpPoly S f).degreeOf i ≤ (S i).card - 1 := by
  classical
  rw [gridInterpPoly_eq_sum]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun u _hu ↦ ?_)
  exact (degreeOf_C_mul_le _ i _).trans (degreeOf_gridBasisPoly_le S u i)

/-- Strict partial degree bound `(gridInterpPoly S f).degreeOf i < (S i).card` when
`(S i).Nonempty`. -/
theorem degreeOf_gridInterpPoly_lt {S : σ → Finset K} (f : (∀ i, S i) → K) {i : σ}
    (hSi : (S i).Nonempty) :
    (gridInterpPoly S f).degreeOf i < (S i).card :=
  (degreeOf_gridInterpPoly_le S f i).trans_lt (Nat.sub_lt (Finset.card_pos.mpr hSi) Nat.zero_lt_one)

@[simp]
theorem gridInterpPoly_zero (S : σ → Finset K) :
    gridInterpPoly S (0 : (∀ i, S i) → K) = 0 := by
  classical
  simp [gridInterpPoly_eq_sum]

@[simp]
theorem gridInterpPoly_eq_zero_iff (S : σ → Finset K) (f : (∀ i, S i) → K) :
    gridInterpPoly S f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ h ▸ gridInterpPoly_zero S⟩
  rw [← eval_gridInterpPoly S f x, h, map_zero]
  rfl

/-- Linearity of `gridInterpPoly` under addition of value functions. -/
theorem gridInterpPoly_add (S : σ → Finset K) (f g : (∀ i, S i) → K) :
    gridInterpPoly S (f + g) = gridInterpPoly S f + gridInterpPoly S g := by
  classical
  simp [gridInterpPoly_eq_sum, add_mul, Finset.sum_add_distrib]

/-- Linearity of `gridInterpPoly` under scalar multiplication. -/
theorem gridInterpPoly_smul (S : σ → Finset K) (c : K) (f : (∀ i, S i) → K) :
    gridInterpPoly S (c • f) = c • gridInterpPoly S f := by
  classical
  simp [gridInterpPoly_eq_sum, Algebra.smul_def, Finset.mul_sum, mul_assoc]

/-- Linearity of `gridInterpPoly` over finite sums. -/
theorem gridInterpPoly_sum {ι : Type*} (S : σ → Finset K) (t : Finset ι)
    (f : ι → (∀ i, S i) → K) :
    gridInterpPoly S (∑ b ∈ t, f b) = ∑ b ∈ t, gridInterpPoly S (f b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [gridInterpPoly_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gridInterpPoly_add, ih]

/-- **Uniqueness of Cartesian-grid Lagrange interpolation**: any polynomial `p` with
`∀ i, p.degreeOf i < (S i).card` agreeing with `f` on `∏ i, S i` equals `gridInterpPoly S f`. -/
theorem eq_gridInterpPoly_of_degreeOf_lt_of_eval_eq {S : σ → Finset K} {p : MvPolynomial σ K}
    {f : (∀ i, S i) → K} (hdeg : ∀ i, p.degreeOf i < (S i).card)
    (heval : ∀ x : ∀ i, S i, p.eval (fun i ↦ (x i : K)) = f x) :
    p = gridInterpPoly S f := by
  have hS : ∀ i, (S i).Nonempty := fun i ↦
    Finset.card_pos.mp ((Nat.zero_le _).trans_lt (hdeg i))
  refine eq_of_degreeOf_lt_card_of_eval_eq hdeg (fun i ↦ degreeOf_gridInterpPoly_lt f (hS i))
    fun x hx ↦ ?_
  let u : ∀ i, S i := fun i ↦ ⟨x i, hx i⟩
  change p.eval (fun i ↦ (u i : K)) = eval (fun i ↦ (u i : K)) (gridInterpPoly S f)
  rw [heval u, eval_gridInterpPoly]

/-- Interpolating a constant function `fun _ ↦ c` on a nonempty Cartesian grid yields `C c`. -/
theorem gridInterpPoly_const {S : σ → Finset K} (hS : ∀ i, (S i).Nonempty) (c : K) :
    gridInterpPoly S (fun _ ↦ c) = C c :=
  (eq_gridInterpPoly_of_degreeOf_lt_of_eval_eq
    (fun i ↦ by simpa using Finset.card_pos.mpr (hS i))
    fun _x ↦ eval_C c).symm

end GridInterp

/-! ### 4. Coordinate Monic Remainder Reduction and Total-Degree Minimality -/

section ReduceCoord

variable {σ K : Type*} [Field K]

private noncomputable def reduceCoord (S : σ → Finset K) (i : σ)
    (p : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ m ∈ p.support,
    monomial (m.erase i) (p.coeff m) *
      _root_.Polynomial.aeval (X i) ((_root_.Polynomial.X ^ (m i)) %ₘ Lagrange.nodal (S i) id)

private lemma eval_reduceCoord (S : σ → Finset K) (i : σ) (p : MvPolynomial σ K)
    {x : σ → K} (hxi : x i ∈ S i) :
    eval x (reduceCoord S i p) = eval x p := by
  let H : _root_.Polynomial K := Lagrange.nodal (S i) id
  have hHeval : H.eval (x i) = 0 := Lagrange.eval_nodal_at_node (v := id) hxi
  conv_rhs => rw [p.as_sum]
  rw [reduceCoord, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _hm ↦ ?_
  have hrem : ((_root_.Polynomial.X ^ (m i)) %ₘ H).eval (x i) = x i ^ (m i) := by
    rw [_root_.Polynomial.modByMonic_eq_sub_mul_div, _root_.Polynomial.eval_sub,
      _root_.Polynomial.eval_mul, hHeval, zero_mul, sub_zero, _root_.Polynomial.eval_pow,
      _root_.Polynomial.eval_X]
  have hm_eq : monomial (m.erase i) (p.coeff m) * X i ^ (m i) = monomial m (p.coeff m) := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, erase_add_single_self]
  rw [map_mul, eval_aeval_X_eq, hrem, ← hm_eq, map_mul, map_pow, eval_X]

private lemma totalDegree_reduceCoord_le (S : σ → Finset K) (i : σ)
    (p : MvPolynomial σ K) :
    (reduceCoord S i p).totalDegree ≤ p.totalDegree := by
  rw [reduceCoord]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  let R_m : _root_.Polynomial K := (_root_.Polynomial.X ^ (m i)) %ₘ Lagrange.nodal (S i) id
  change (monomial (m.erase i) (p.coeff m) *
    _root_.Polynomial.aeval (X i) R_m).totalDegree ≤ p.totalDegree
  rw [monomial_erase_mul_aeval_X]
  refine totalDegree_finsetSum_le fun k hk ↦ ?_
  have hk_le : k ≤ m i :=
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans
      (_root_.Polynomial.natDegree_modByMonic_le_left.trans
        (_root_.Polynomial.natDegree_X_pow_le _))
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((m.erase i + Finsupp.single i k).sum fun _ e ↦ e) ≤ p.totalDegree
  rw [sum_erase_add_single_eq]
  exact (Nat.add_le_add_left hk_le _).trans
    ((sum_erase_add_apply m i).le.trans (le_totalDegree hm))

private lemma degreeOf_reduceCoord_self_lt {S : σ → Finset K} {i : σ}
    (hSi : (S i).Nonempty) (p : MvPolynomial σ K) :
    (reduceCoord S i p).degreeOf i < (S i).card := by
  classical
  let H : _root_.Polynomial K := Lagrange.nodal (S i) id
  have hH_monic : H.Monic := Lagrange.nodal_monic
  have hH_deg : H.natDegree = (S i).card := Lagrange.natDegree_nodal
  have hH_pos : 0 < (S i).card := Finset.card_pos.mpr hSi
  have hH_ne_one : H ≠ 1 := fun h1 ↦ by
    have h0 : H.natDegree = 0 := by rw [h1, _root_.Polynomial.natDegree_one]
    omega
  rw [reduceCoord]
  refine (degreeOf_sum_le i _ _).trans_lt ((Finset.sup_lt_iff hH_pos).mpr fun m _hm ↦ ?_)
  let R_m : _root_.Polynomial K := (_root_.Polynomial.X ^ (m i)) %ₘ H
  have hR_lt : R_m.natDegree < (S i).card :=
    hH_deg ▸ _root_.Polynomial.natDegree_modByMonic_lt _ hH_monic hH_ne_one
  change (monomial (m.erase i) (p.coeff m) *
    _root_.Polynomial.aeval (X i) R_m).degreeOf i < (S i).card
  rw [monomial_erase_mul_aeval_X]
  refine (degreeOf_sum_le i _ _).trans_lt ((Finset.sup_lt_iff hH_pos).mpr fun k hk ↦ ?_)
  exact (degreeOf_monomial_le _ _ i).trans_lt
    (lt_of_le_of_lt (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hR_lt)

private lemma degreeOf_reduceCoord_of_ne (S : σ → Finset K) {i j : σ}
    (hij : j ≠ i) (p : MvPolynomial σ K) :
    (reduceCoord S i p).degreeOf j ≤ p.degreeOf j := by
  classical
  rw [reduceCoord]
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [monomial_erase_mul_aeval_X]
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun k _hk ↦ ?_)
  exact (degreeOf_monomial_le _ _ j).trans (by simpa [hij] using le_degreeOf_of_mem_support j hm)

private lemma exists_reduced_of_list {S : σ → Finset K}
    (hS : ∀ i, (S i).Nonempty) (p : MvPolynomial σ K) :
    ∀ L : List σ, ∃ q : MvPolynomial σ K,
      (∀ x : σ → K, (∀ i, x i ∈ S i) → q.eval x = p.eval x) ∧
      q.totalDegree ≤ p.totalDegree ∧
      (∀ j ∈ L, q.degreeOf j < (S j).card)
  | [] => ⟨p, fun _ _ ↦ rfl, le_rfl, fun _ hj ↦ absurd hj List.not_mem_nil⟩
  | i :: L => by
    obtain ⟨q₀, hq₀_eval, hq₀_tot, hq₀_deg⟩ := exists_reduced_of_list hS p L
    refine ⟨reduceCoord S i q₀, fun x hx ↦ ?_,
      (totalDegree_reduceCoord_le S i q₀).trans hq₀_tot, fun j hj ↦ ?_⟩
    · rw [eval_reduceCoord S i q₀ (hx i), hq₀_eval x hx]
    · rcases List.mem_cons.mp hj with rfl | hjL
      · exact degreeOf_reduceCoord_self_lt (hS j) q₀
      · by_cases hji : j = i
        · subst hji; exact degreeOf_reduceCoord_self_lt (hS j) q₀
        · exact (degreeOf_reduceCoord_of_ne S hji q₀).trans_lt (hq₀_deg j hjL)

end ReduceCoord

section TotalDegreeAndSupport

variable {σ K : Type*} [Fintype σ] [Field K]

/-- **Total-degree minimality of Cartesian-grid Lagrange interpolation**: on a nonempty Cartesian
grid `∏ i, S i`, `gridInterpPoly S f` has total degree at most `p.totalDegree` for every
polynomial `p : MvPolynomial σ K` agreeing with `f` on `∏ i, S i`. -/
theorem totalDegree_gridInterpPoly_le {S : σ → Finset K} (hS : ∀ i, (S i).Nonempty)
    {p : MvPolynomial σ K} {f : (∀ i, S i) → K}
    (heval : ∀ x : ∀ i, S i, p.eval (fun i ↦ (x i : K)) = f x) :
    (gridInterpPoly S f).totalDegree ≤ p.totalDegree := by
  obtain ⟨q, hq_eval, hq_tot, hq_deg⟩ := exists_reduced_of_list hS p Finset.univ.toList
  have hq_eq : q = gridInterpPoly S f :=
    eq_gridInterpPoly_of_degreeOf_lt_of_eval_eq
      (fun j ↦ hq_deg j (Finset.mem_toList.mpr (Finset.mem_univ j)))
      fun x ↦ (hq_eval (fun i ↦ (x i : K)) fun i ↦ (x i).property).trans (heval x)
  exact hq_eq ▸ hq_tot

/-- Every exponent `μ` in the support of `gridInterpPoly (fun _ ↦ A) f` satisfies
`(μ.sum fun _ e ↦ e) ≤ (A.card - 1) * μ.support.card`. -/
theorem sum_le_card_sub_one_mul_support_card_of_mem_support_gridInterpPoly
    {A : Finset K} {f : (σ → A) → K} {μ : σ →₀ ℕ}
    (hμ : μ ∈ (gridInterpPoly (fun _ ↦ A) f).support) :
    (μ.sum fun _ e ↦ e) ≤ (A.card - 1) * μ.support.card := by
  have hle : ∀ i ∈ μ.support, μ i ≤ A.card - 1 := fun i _hi ↦
    (le_degreeOf_of_mem_support i hμ).trans (degreeOf_gridInterpPoly_le (fun _ ↦ A) f i)
  calc
    (μ.sum fun _ e ↦ e) = ∑ i ∈ μ.support, μ i := rfl
    _ ≤ ∑ _i ∈ μ.support, (A.card - 1) := Finset.sum_le_sum hle
    _ = (A.card - 1) * μ.support.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- For any nonzero function `f : (σ → A) → K`, some support monomial `μ` of
`gridInterpPoly (fun _ ↦ A) f` attains `totalDegree` and satisfies
`totalDegree ≤ (A.card - 1) * μ.support.card`. -/
theorem exists_mem_support_of_gridInterpPoly_ne_zero {A : Finset K} {f : (σ → A) → K}
    (hf : f ≠ 0) :
    ∃ μ ∈ (gridInterpPoly (fun _ ↦ A) f).support,
      (gridInterpPoly (fun _ ↦ A) f).totalDegree = (μ.sum fun _ e ↦ e) ∧
        (gridInterpPoly (fun _ ↦ A) f).totalDegree ≤ (A.card - 1) * μ.support.card := by
  let p := gridInterpPoly (fun _ ↦ A) f
  have hp : p ≠ 0 := mt (gridInterpPoly_eq_zero_iff (fun _ ↦ A) f).mp hf
  obtain ⟨μ, hμ, hmax⟩ :=
    Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
      fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e
  have htot : p.totalDegree = (μ.sum fun _ e ↦ e) := hmax
  exact ⟨μ, hμ, htot,
    htot ▸ sum_le_card_sub_one_mul_support_card_of_mem_support_gridInterpPoly hμ⟩

/-- When `1 ≤ (gridInterpPoly (fun _ ↦ A) f).totalDegree`, the alphabet satisfies `2 ≤ A.card`
and there exists `μ ∈ (gridInterpPoly (fun _ ↦ A) f).support` with `1 ≤ μ.support.card`,
`totalDegree = μ.sum fun _ e ↦ e`, and `totalDegree ≤ (A.card - 1) * μ.support.card`. -/
theorem exists_mem_support_gridInterpPoly_mul_card_ge {A : Finset K} {f : (σ → A) → K}
    (hd : 1 ≤ (gridInterpPoly (fun _ ↦ A) f).totalDegree) :
    2 ≤ A.card ∧
      ∃ μ ∈ (gridInterpPoly (fun _ ↦ A) f).support,
        1 ≤ μ.support.card ∧
          (gridInterpPoly (fun _ ↦ A) f).totalDegree = (μ.sum fun _ e ↦ e) ∧
          (gridInterpPoly (fun _ ↦ A) f).totalDegree ≤ (A.card - 1) * μ.support.card := by
  have hp : gridInterpPoly (fun _ ↦ A) f ≠ 0 := fun h0 ↦ by
    rw [h0, totalDegree_zero] at hd; omega
  obtain ⟨μ, hμ, htot, hbound⟩ :=
    exists_mem_support_of_gridInterpPoly_ne_zero
      (mt (gridInterpPoly_eq_zero_iff (fun _ ↦ A) f).mpr hp)
  have hpos : 1 ≤ (A.card - 1) * μ.support.card := hd.trans hbound
  have hA : 2 ≤ A.card := by
    rcases Nat.eq_zero_or_pos (A.card - 1) with hz | hgt
    · simp [hz] at hpos
    · omega
  have hcard : 1 ≤ μ.support.card := by
    rcases Nat.eq_zero_or_pos μ.support.card with hz | hgt
    · simp [hz] at hpos
    · exact hgt
  exact ⟨hA, μ, hμ, hcard, htot, hbound⟩

end TotalDegreeAndSupport

/-! ### 5. Two-Point Boolean Subcube Embedding and Multilinear Extraction -/

section SubcubeExtraction

/-- Embedding of the Boolean hypercube `I → Bool` into `∀ i, β i` anchored at `x₀, x₁ : ∀ i, β i`:
selects `x₁ i` when `i ∈ I` and `z ⟨i, hi⟩ = true`, and `x₀ i` otherwise. -/
noncomputable def boolSubcubeEmb {σ : Type*} {β : σ → Type*} (I : Finset σ)
    (x₀ x₁ : ∀ i, β i) (z : I → Bool) (i : σ) : β i := by
  classical
  exact if hi : i ∈ I then (if z ⟨i, hi⟩ then x₁ i else x₀ i) else x₀ i

private lemma boolSubcubeEmb_eq_dite {σ : Type*} [DecidableEq σ] {β : σ → Type*} (I : Finset σ)
    (x₀ x₁ : ∀ i, β i) (z : I → Bool) (i : σ) :
    boolSubcubeEmb I x₀ x₁ z i =
      if hi : i ∈ I then (if z ⟨i, hi⟩ then x₁ i else x₀ i) else x₀ i := by
  unfold boolSubcubeEmb; convert rfl

@[simp]
theorem boolSubcubeEmb_of_mem {σ : Type*} {β : σ → Type*} (I : Finset σ)
    (x₀ x₁ : ∀ i, β i) (z : I → Bool) {i : σ} (hi : i ∈ I) :
    boolSubcubeEmb I x₀ x₁ z i = if z ⟨i, hi⟩ then x₁ i else x₀ i := by
  classical
  simp [boolSubcubeEmb_eq_dite, hi]

@[simp]
theorem boolSubcubeEmb_of_notMem {σ : Type*} {β : σ → Type*} (I : Finset σ)
    (x₀ x₁ : ∀ i, β i) (z : I → Bool) {i : σ} (hi : i ∉ I) :
    boolSubcubeEmb I x₀ x₁ z i = x₀ i := by
  classical
  simp [boolSubcubeEmb_eq_dite, hi]

/-- Flipping coordinate `j : I` in `z` updates `boolSubcubeEmb I x₀ x₁ z` only at `j.1`. -/
theorem boolSubcubeEmb_update {σ : Type*} [DecidableEq σ] {β : σ → Type*}
    (I : Finset σ) (x₀ x₁ : ∀ i, β i) (z : I → Bool) (j : I) (b : Bool) :
    boolSubcubeEmb I x₀ x₁ (Function.update z j b) =
      Function.update (boolSubcubeEmb I x₀ x₁ z) j.val (if b then x₁ j.val else x₀ j.val) := by
  ext i
  by_cases hij : i = j.val
  · subst hij
    rw [boolSubcubeEmb_of_mem I x₀ x₁ _ j.property, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hij]
    by_cases hi : i ∈ I
    · have hne : (⟨i, hi⟩ : I) ≠ j := fun h ↦ hij (congrArg Subtype.val h)
      rw [boolSubcubeEmb_of_mem I x₀ x₁ _ hi, boolSubcubeEmb_of_mem I x₀ x₁ _ hi,
        Function.update_of_ne hne]
    · rw [boolSubcubeEmb_of_notMem I x₀ x₁ _ hi, boolSubcubeEmb_of_notMem I x₀ x₁ _ hi]

section PrivateCoordHelpers

variable {σ K : Type*} [Field K]

private lemma aeval_update_X_C_eq_sum [DecidableEq σ] (p : MvPolynomial σ K) (i : σ) (c : K) :
    aeval (Function.update (X : σ → MvPolynomial σ K) i (C c)) p =
      ∑ m ∈ p.support, monomial (m.erase i) (p.coeff m * c ^ (m i)) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _hm ↦ ?_
  have hm_split : monomial m (p.coeff m) = monomial (m.erase i) (p.coeff m) * X i ^ (m i) := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, erase_add_single_self]
  have herase_aeval :
      aeval (Function.update (X : σ → MvPolynomial σ K) i (C c))
          (monomial (m.erase i) (p.coeff m)) =
        monomial (m.erase i) (p.coeff m) := by
    rw [monomial_eq, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one,
      Finsupp.prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := fun h ↦ by
      subst h
      exact absurd (Finsupp.erase_same (f := m) (a := k)) (Finsupp.mem_support_iff.mp hk)
    simp [Function.update_of_ne hki]
  rw [hm_split, map_mul, herase_aeval, map_pow, aeval_X, Function.update_self, ← map_pow,
    C_apply, monomial_mul_monomial, add_zero]

private lemma degreeOf_aeval_update_X_C_self [DecidableEq σ] (p : MvPolynomial σ K) (i : σ)
    (c : K) :
    (aeval (Function.update (X : σ → MvPolynomial σ K) i (C c)) p).degreeOf i = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rw [aeval_update_X_C_eq_sum]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun m _hm ↦ ?_)
  exact (degreeOf_monomial_le _ _ i).trans (by simp)

private lemma degreeOf_aeval_update_X_C_le [DecidableEq σ] (p : MvPolynomial σ K) (i j : σ)
    (c : K) :
    (aeval (Function.update (X : σ → MvPolynomial σ K) i (C c)) p).degreeOf j ≤
      p.degreeOf j := by
  rw [aeval_update_X_C_eq_sum]
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  refine (degreeOf_monomial_le _ _ j).trans ?_
  by_cases hji : j = i
  · subst hji; simp
  · simpa [hji] using le_degreeOf_of_mem_support j hm

private lemma eval_aeval_update_X_C [DecidableEq σ] (p : MvPolynomial σ K) (i : σ) (c : K)
    (x : σ → K) :
    eval x (aeval (Function.update (X : σ → MvPolynomial σ K) i (C c)) p) =
      eval (Function.update x i c) p := by
  have hfun :
      (fun k ↦ eval x (Function.update (X : σ → MvPolynomial σ K) i (C c) k)) =
        Function.update x i c := by
    ext k
    by_cases hki : k = i
    · subst hki; simp
    · rw [Function.update_of_ne hki, Function.update_of_ne hki, eval_X]
  rw [eval_aeval_eq, hfun]

private lemma coeff_erase_aeval_update_X_C [DecidableEq σ] {p : MvPolynomial σ K} {i : σ}
    {N : ℕ} (hdeg : p.degreeOf i < N) (ν : σ →₀ ℕ) (c : K) :
    (aeval (Function.update (X : σ → MvPolynomial σ K) i (C c)) p).coeff (ν.erase i) =
      (∑ d ∈ Finset.range N,
        _root_.Polynomial.C (p.coeff (ν.erase i + Finsupp.single i d)) *
          _root_.Polynomial.X ^ d).eval c := by
  rw [aeval_update_X_C_eq_sum, coeff_sum, _root_.Polynomial.eval_finsetSum]
  simp only [coeff_monomial, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
    _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X, ← Finset.sum_filter]
  have hrhs :
      ∑ d ∈ Finset.range N, p.coeff (ν.erase i + Finsupp.single i d) * c ^ d =
        ∑ d ∈ Finset.range N with ν.erase i + Finsupp.single i d ∈ p.support,
          p.coeff (ν.erase i + Finsupp.single i d) * c ^ d :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun d _hd hnot ↦ by
      rw [notMem_support_iff.mp fun hm ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, hm⟩), zero_mul]).symm
  rw [hrhs]
  refine Finset.sum_bij' (fun m _hm ↦ m i) (fun d _hd ↦ ν.erase i + Finsupp.single i d)
    (fun m hm ↦ ?_) (fun d hd ↦ ?_) (fun m hm ↦ ?_) (fun _ _ ↦ by simp) (fun m hm ↦ ?_)
  · rcases Finset.mem_filter.mp hm with ⟨hms, hmeq⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((le_degreeOf_of_mem_support i hms).trans_lt hdeg),
        by rwa [hmeq, erase_add_single_self]⟩
  · rcases Finset.mem_filter.mp hd with ⟨_, hms⟩
    refine Finset.mem_filter.mpr ⟨hms, ?_⟩
    ext k; by_cases hki : k = i <;> [subst hki; skip] <;> simp [*]
  · rw [(Finset.mem_filter.mp hm).2, erase_add_single_self]
  · rw [(Finset.mem_filter.mp hm).2, erase_add_single_self]

private lemma coeff_mul_basisDivisor_aeval {r : MvPolynomial σ K} {i : σ}
    (hr : r.degreeOf i = 0) {m₀ : σ →₀ ℕ} (hm₀ : m₀ i = 0) (a b : K) :
    (r * _root_.Polynomial.aeval (X i) (Lagrange.basisDivisor a b)).coeff
        (m₀ + Finsupp.single i 1) =
      (a - b)⁻¹ * r.coeff m₀ := by
  classical
  have hexp : _root_.Polynomial.aeval (X i : MvPolynomial σ K) (Lagrange.basisDivisor a b) =
      C (a - b)⁻¹ * X i - C ((a - b)⁻¹ * b) := by
    simp [Lagrange.basisDivisor, mul_sub]
  rw [hexp, mul_sub, AddMonoidAlgebra.coeff_sub_apply]
  have hconst_zero : (r * C ((a - b)⁻¹ * b)).coeff (m₀ + Finsupp.single i 1) = 0 := by
    refine coeff_eq_zero_of_degreeOf_lt i ?_
    rw [Nat.eq_zero_of_le_zero ((degreeOf_mul_C_le r i _).trans hr.le)]
    simp [hm₀]
  have hmul : r * (C (a - b)⁻¹ * X i) = C (a - b)⁻¹ * (r * X i) := by ring
  rw [hmul, coeff_C_mul, coeff_mul_X, hconst_zero, sub_zero]

private lemma support_erase_add_single_one {ν : σ →₀ ℕ} {i : σ} (hi : i ∈ ν.support) :
    (ν.erase i + Finsupp.single i 1).support = ν.support := by
  classical
  ext k; by_cases hki : k = i <;> [subst hki; skip] <;> simp [*]

private lemma degreeOf_and_coeff_prod_affine_X {τ : Type*} (s : Finset τ) (α β : τ → K) :
    (∀ t ∉ s,
      (∏ j ∈ s, (C (α j) + C (β j) * (X j : MvPolynomial τ K))).degreeOf t = 0) ∧
      (∏ j ∈ s, (C (α j) + C (β j) * (X j : MvPolynomial τ K))).coeff
          (∑ j ∈ s, Finsupp.single j 1) =
        ∏ j ∈ s, β j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rcases ih with ⟨hdeg_s, hcoeff_s⟩
    let P_s : MvPolynomial τ K := ∏ j ∈ s, (C (α j) + C (β j) * X j)
    have hlin_deg (t : τ) (hta : t ≠ a) :
        (C (α a) + C (β a) * (X a : MvPolynomial τ K)).degreeOf t = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_add_le t _ _).trans
        (max_le (by simp) ((degreeOf_C_mul_le _ t _).trans (by rw [degreeOf_X_of_ne hta]))))
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · rw [Finset.prod_insert ha]
      exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le t _ _).trans (by
        rw [hlin_deg t (fun h ↦ ht (h ▸ Finset.mem_insert_self a s)),
          hdeg_s t (fun h ↦ ht (Finset.mem_insert_of_mem h))]))
    · rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      change ((C (α a) + C (β a) * X a) * P_s).coeff
          (Finsupp.single a 1 + ∑ j ∈ s, Finsupp.single j 1) = β a * ∏ j ∈ s, β j
      have hsplit : (C (α a) + C (β a) * X a) * P_s =
          C (α a) * P_s + C (β a) * (P_s * X a) := by ring
      have hzero_a :
          (C (α a) * P_s).coeff ((∑ j ∈ s, Finsupp.single j 1) + Finsupp.single a 1) = 0 := by
        refine coeff_eq_zero_of_degreeOf_lt a ?_
        have hP_a : (C (α a) * P_s).degreeOf a = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le P_s a _).trans (hdeg_s a ha).le)
        have hsum_a : (∑ j ∈ s, Finsupp.single j (1 : ℕ)) a = 0 := by
          simp [Finsupp.single_apply, ha]
        rw [hP_a, add_apply, hsum_a]; simp
      rw [hsplit, add_comm (Finsupp.single a 1), coeff_add_apply, hzero_a, zero_add, coeff_C_mul,
        coeff_mul_X, hcoeff_s]

private lemma aeval_boolSubcube_affine_props [DecidableEq σ] (I : Finset σ) (x₀ x₁ : σ → K)
    (hx_ne : ∀ i ∈ I, x₁ i ≠ x₀ i) (p' : MvPolynomial σ K)
    (hp'_deg : ∀ i ∈ I, p'.degreeOf i < 2) {ν : σ →₀ ℕ} (hν_supp : ν.support = I)
    (hν_val : ∀ k, ν k = if k ∈ I then 1 else 0)
    (hsub_zero : ∀ {m : σ →₀ ℕ}, m ∈ p'.support → ν ≤ m → ∀ i ∈ I, (m - ν) i = 0)
    (hQx₀ : (∑ m ∈ p'.support with ν ≤ m, monomial (m - ν) (p'.coeff m)).eval x₀ ≠ 0) :
    let ψ : σ → MvPolynomial I K := fun k ↦
      if hk : k ∈ I then C (x₀ k) + C (x₁ k - x₀ k) * X ⟨k, hk⟩ else C (x₀ k)
    let q : MvPolynomial I K := aeval (R := K) ψ p'
    (∀ j : I, q.degreeOf j ≤ 1) ∧
      q.coeff (∑ j : I, Finsupp.single j 1) ≠ 0 ∧
      q.totalDegree = I.card := by
  intro ψ q
  have hψ_deg_other {k : σ} (j : I) (hkj : k ≠ j.val) : (ψ k).degreeOf j = 0 := by
    by_cases hk : k ∈ I
    · have hne : (⟨k, hk⟩ : I) ≠ j := fun h ↦ hkj (congrArg Subtype.val h)
      simp only [ψ, hk, ↓reduceDIte]
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le j _ _).trans
        (max_le (by simp) ((degreeOf_C_mul_le _ j _).trans (by rw [degreeOf_X_of_ne hne.symm]))))
    · simp [ψ, hk]
  have hψ_deg_self (j : I) : (ψ j.val).degreeOf j ≤ 1 := by
    simp only [ψ, j.property, ↓reduceDIte]
    exact (degreeOf_add_le j _ _).trans
      (max_le (by simp) ((degreeOf_C_mul_le _ j _).trans (by simp)))
  have hdeg_mon (m : σ →₀ ℕ) (c : K) (j : I) :
      (aeval (R := K) ψ (monomial m c)).degreeOf j ≤ m j.val := by
    rw [monomial_eq, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one,
      Finsupp.prod, map_prod]
    refine (degreeOf_C_mul_le _ j _).trans ((degreeOf_prod_le j _ _).trans ?_)
    by_cases hjm : j.val ∈ m.support
    · rw [Finset.sum_eq_single j.val]
      · rw [map_pow, aeval_X]
        exact (degreeOf_pow_le j (ψ j.val) (m j.val)).trans
          ((Nat.mul_le_mul_left (m j.val) (hψ_deg_self j)).trans (by simp))
      · intro k _hk hkj; rw [map_pow, aeval_X]
        exact Nat.eq_zero_of_le_zero
          ((degreeOf_pow_le j (ψ k) (m k)).trans (by rw [hψ_deg_other j hkj, mul_zero]))
      · exact fun hnot ↦ absurd hjm hnot
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro k hk; rw [map_pow, aeval_X]
        exact Nat.eq_zero_of_le_zero ((degreeOf_pow_le j (ψ k) (m k)).trans
          (by rw [hψ_deg_other j (fun h ↦ hjm (h ▸ hk)), mul_zero]))
  have hq_multilin : ∀ j : I, q.degreeOf j ≤ 1 := fun j ↦ by
    change (aeval (R := K) ψ p').degreeOf j ≤ 1
    conv_lhs => rw [p'.as_sum]
    rw [map_sum]
    exact (degreeOf_sum_le j _ _).trans (Finset.sup_le fun m hm ↦ (hdeg_mon m _ j).trans
      (Nat.lt_succ_iff.mp ((le_degreeOf_of_mem_support j.val hm).trans_lt
        (hp'_deg j.val j.property))))
  let topMon : I →₀ ℕ := ∑ j : I, Finsupp.single j 1
  have htopMon_apply (j : I) : topMon j = 1 := by classical simp [topMon, Finsupp.single_apply]
  have hq_top : q.coeff topMon ≠ 0 := by
    let R_I : MvPolynomial I K :=
      ∏ j : I, (C (x₀ j.val) + C (x₁ j.val - x₀ j.val) * X j)
    have hν_mon : aeval (R := K) ψ (monomial ν (1 : K)) = R_I := by
      have hν_prod : (monomial ν (1 : K) : MvPolynomial σ K) = ∏ i ∈ I, X i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod, hν_supp]
        exact Finset.prod_congr rfl fun i hi ↦ by simp [hν_val i, hi]
      rw [hν_prod, map_prod, ← Finset.prod_coe_sort I]
      exact Finset.prod_congr rfl fun j _hj ↦ by simp [ψ, j.property]
    have hsplit_p' :
        p' = (∑ m ∈ p'.support with ν ≤ m, monomial m (p'.coeff m)) +
          (∑ m ∈ p'.support with ¬ ν ≤ m, monomial m (p'.coeff m)) := by
      classical conv_lhs => rw [p'.as_sum]
      exact (Finset.sum_filter_add_sum_filter_not p'.support (fun m ↦ ν ≤ m) _).symm
    have hsecond_zero :
        (aeval (R := K) ψ
          (∑ m ∈ p'.support with ¬ ν ≤ m, monomial m (p'.coeff m))).coeff topMon = 0 := by
      rw [map_sum (aeval (R := K) ψ), coeff_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hex_i0 : ∃ i₀ ∈ I, m i₀ = 0 := by
        by_contra! hall_pos
        refine (Finset.mem_filter.mp hm).2 fun k ↦ ?_
        by_cases hk : k ∈ I
        · simp only [hν_val k, hk, ↓reduceIte]; exact Nat.pos_of_ne_zero (hall_pos k hk)
        · simp [hν_val k, hk]
      obtain ⟨i₀, hi₀, hmi₀⟩ := hex_i0
      refine coeff_eq_zero_of_degreeOf_lt ⟨i₀, hi₀⟩ ?_
      rw [Nat.eq_zero_of_le_zero ((hdeg_mon m _ ⟨i₀, hi₀⟩).trans hmi₀.le), htopMon_apply]
      exact Nat.zero_lt_one
    have hfirst_eq :
        aeval (R := K) ψ (∑ m ∈ p'.support with ν ≤ m, monomial m (p'.coeff m)) =
          C ((∑ m ∈ p'.support with ν ≤ m, monomial (m - ν) (p'.coeff m)).eval x₀) * R_I := by
      rw [map_sum (aeval (R := K) ψ)]
      have hterm : ∀ m ∈ {m ∈ p'.support | ν ≤ m},
          aeval (R := K) ψ (monomial m (p'.coeff m)) =
            C (eval x₀ (monomial (m - ν) (p'.coeff m))) * R_I := fun m hm ↦ by
        rcases Finset.mem_filter.mp hm with ⟨hms, hνm⟩
        have hm_fac :
            monomial m (p'.coeff m) = monomial (m - ν) (p'.coeff m) * monomial ν (1 : K) := by
          rw [monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hνm]
        have hrem_C : aeval (R := K) ψ (monomial (m - ν) (p'.coeff m)) =
            C (eval x₀ (monomial (m - ν) (p'.coeff m))) := by
          rw [eval_monomial, monomial_eq, map_mul, map_mul, aeval_C,
            Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one, Finsupp.prod, Finsupp.prod,
            map_prod, map_prod]
          congr 1
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hkI : k ∉ I := fun hk_in ↦
            (Finsupp.mem_support_iff.mp hk) (hsub_zero hms hνm k hk_in)
          simp [ψ, hkI]
        rw [hm_fac, map_mul, hrem_C, hν_mon]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, ← map_sum]
    have hRI_ne : R_I.coeff topMon ≠ 0 := by
      rw [(degreeOf_and_coeff_prod_affine_X Finset.univ (fun j : I ↦ x₀ j.val)
        (fun j : I ↦ x₁ j.val - x₀ j.val)).2]
      exact Finset.prod_ne_zero_iff.mpr fun j _hj ↦ sub_ne_zero.mpr (hx_ne j.val j.property)
    change (aeval (R := K) ψ p').coeff topMon ≠ 0
    rw [hsplit_p', map_add, coeff_add_apply, hsecond_zero, add_zero, hfirst_eq, coeff_C_mul]
    exact mul_ne_zero hQx₀ hRI_ne
  have hq_tot : q.totalDegree = I.card := by
    refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) ?_
    · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact (Finset.sum_le_sum fun j _ ↦
        (le_degreeOf_of_mem_support j hm).trans (hq_multilin j)).trans (by simp)
    · have htop_sum : (topMon.sum fun _ e ↦ e) = I.card := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [htopMon_apply]
      exact htop_sum ▸ le_totalDegree (mem_support_iff.mpr hq_top)
  exact ⟨hq_multilin, hq_top, hq_tot⟩

end PrivateCoordHelpers

section PrivateSubgridHelpers

variable {σ K : Type*} [Fintype σ] [Field K]

private lemma exists_pair_subgrid_step [DecidableEq σ] [DecidableEq K]
    {S : σ → Finset K} (hS : ∀ k, (S k).Nonempty) (g : (∀ k, S k) → K)
    {ν : σ →₀ ℕ} (hν : ν ∈ (gridInterpPoly S g).support) {i : σ} (hi : i ∈ ν.support) :
    ∃ (a : K) (ha : a ∈ S i) (b : K) (hb : b ∈ S i), a ≠ b ∧
      let S' : σ → Finset K := Function.update S i {a, b}
      have hsub : ∀ k, S' k ⊆ S k := fun k ↦ by
        by_cases hk : k = i <;> [subst k; skip] <;> simp [S', Finset.insert_subset_iff, *]
      ν.erase i + Finsupp.single i 1 ∈
        (gridInterpPoly S' (fun x ↦ g fun k ↦ ⟨(x k : K), hsub k (x k).property⟩)).support := by
  let p := gridInterpPoly S g
  have hdeg_i : p.degreeOf i < (S i).card := degreeOf_gridInterpPoly_lt g (hS i)
  have hν_lt : ν i < (S i).card := (le_degreeOf_of_mem_support i hν).trans_lt hdeg_i
  have hν_pos : 0 < ν i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  let P₀ : _root_.Polynomial K :=
    ∑ d ∈ Finset.range (S i).card,
      _root_.Polynomial.C (p.coeff (ν.erase i + Finsupp.single i d)) * _root_.Polynomial.X ^ d
  have hP₀_deg : P₀.natDegree < (S i).card :=
    (_root_.Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦
      (_root_.Polynomial.natDegree_C_mul_X_pow_le _ d).trans
        (Nat.le_sub_one_of_lt (Finset.mem_range.mp hd))).trans_lt
      (Nat.sub_lt (by omega) Nat.zero_lt_one)
  have hP₀_coeff : P₀.coeff (ν i) = p.coeff ν := by
    simp only [P₀, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul,
      _root_.Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range.mpr hν_lt, ↓reduceIte, erase_add_single_self]
  obtain ⟨a, ha⟩ := hS i
  have hex_b : ∃ b ∈ S i, P₀.eval a ≠ P₀.eval b := by
    by_contra! hall
    have hQ0 : P₀ - _root_.Polynomial.C (P₀.eval a) = 0 :=
      _root_.Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S i)
        (fun b hb ↦ by
          rw [_root_.Polynomial.eval_sub, _root_.Polynomial.eval_C, hall b hb, sub_self])
        ((_root_.Polynomial.natDegree_sub_le _ _).trans_lt (by
          rw [_root_.Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]; exact hP₀_deg))
    have hc0 : P₀.coeff (ν i) = 0 := by
      rw [sub_eq_zero.mp hQ0, _root_.Polynomial.coeff_C_of_ne_zero hν_pos.ne']
    exact (mem_support_iff.mp hν) (hP₀_coeff ▸ hc0)
  obtain ⟨b, hb, hab_eval⟩ := hex_b
  have hab : a ≠ b := fun h ↦ hab_eval (h ▸ rfl)
  refine ⟨a, ha, b, hb, hab, ?_⟩
  intro S' hsub
  let p_a := aeval (Function.update (X : σ → MvPolynomial σ K) i (C a)) p
  let p_b := aeval (Function.update (X : σ → MvPolynomial σ K) i (C b)) p
  let q_step : MvPolynomial σ K :=
    p_a * _root_.Polynomial.aeval (X i) (Lagrange.basisDivisor a b) +
      p_b * _root_.Polynomial.aeval (X i) (Lagrange.basisDivisor b a)
  have hS'_card : (S' i).card = 2 := by simp [S', Finset.card_pair hab]
  have hq_term_deg {c d : K} (hcd : c ≠ d) (k : σ) :
      (aeval (Function.update (X : σ → MvPolynomial σ K) i (C c)) p *
        _root_.Polynomial.aeval (X i) (Lagrange.basisDivisor c d)).degreeOf k <
          (S' k).card := by
    by_cases hki : k = i
    · subst hki; rw [hS'_card]
      refine (degreeOf_mul_le k _ _).trans_lt ?_
      rw [degreeOf_aeval_update_X_C_self, zero_add]
      exact ((degreeOf_aeval_X_le k _).trans
        (Lagrange.natDegree_basisDivisor_of_ne hcd).le).trans_lt (by decide)
    · rw [show S' k = S k by simp [S', hki]]
      refine (degreeOf_mul_le k _ _).trans_lt ?_
      rw [degreeOf_aeval_X_of_ne hki, add_zero]
      exact (degreeOf_aeval_update_X_C_le p i k c).trans_lt (degreeOf_gridInterpPoly_lt g (hS k))
  have hq_deg : ∀ k, q_step.degreeOf k < (S' k).card := fun k ↦
    (degreeOf_add_le k _ _).trans_lt (max_lt (hq_term_deg hab k) (hq_term_deg hab.symm k))
  have hq_eval : ∀ x : ∀ k, S' k,
      q_step.eval (fun k ↦ (x k : K)) = g (fun k ↦ ⟨(x k : K), hsub k (x k).property⟩) := fun x ↦ by
    have hxi : (x i : K) ∈ ({a, b} : Finset K) := by simpa [S'] using (x i).property
    have hupd {c : K} (hc : (x i : K) = c) :
        Function.update (fun k ↦ (x k : K)) i c = fun k ↦ (x k : K) := by
      ext k; by_cases hk : k = i
      · subst hk; rw [Function.update_self, hc]
      · rw [Function.update_of_ne hk]
    rw [map_add, map_mul, map_mul, eval_aeval_update_X_C, eval_aeval_update_X_C,
      eval_aeval_X_eq, eval_aeval_X_eq]
    rcases Finset.mem_insert.mp hxi with hva | hvb
    · rw [hva, Lagrange.eval_basisDivisor_left_of_ne hab, Lagrange.eval_basisDivisor_right,
        mul_one, mul_zero, add_zero, hupd hva]
      exact eval_gridInterpPoly S g fun k ↦ ⟨(x k : K), hsub k (x k).property⟩
    · have hvbeq : (x i : K) = b := Finset.mem_singleton.mp hvb
      rw [hvbeq, Lagrange.eval_basisDivisor_right, Lagrange.eval_basisDivisor_left_of_ne hab.symm,
        mul_zero, mul_one, zero_add, hupd hvbeq]
      exact eval_gridInterpPoly S g fun k ↦ ⟨(x k : K), hsub k (x k).property⟩
  rw [← eq_gridInterpPoly_of_degreeOf_lt_of_eval_eq hq_deg hq_eval, mem_support_iff]
  change (p_a * _root_.Polynomial.aeval (X i) (Lagrange.basisDivisor a b) +
    p_b * _root_.Polynomial.aeval (X i) (Lagrange.basisDivisor b a)).coeff
      (ν.erase i + Finsupp.single i 1) ≠ 0
  rw [coeff_add_apply,
    coeff_mul_basisDivisor_aeval (degreeOf_aeval_update_X_C_self p i a) Finsupp.erase_same a b,
    coeff_mul_basisDivisor_aeval (degreeOf_aeval_update_X_C_self p i b) Finsupp.erase_same b a,
    coeff_erase_aeval_update_X_C hdeg_i ν a, coeff_erase_aeval_update_X_C hdeg_i ν b]
  change (a - b)⁻¹ * P₀.eval a + (b - a)⁻¹ * P₀.eval b ≠ 0
  have hlin_comb : (a - b)⁻¹ * P₀.eval a + (b - a)⁻¹ * P₀.eval b =
      (P₀.eval a - P₀.eval b) * (a - b)⁻¹ := by
    rw [show b - a = -(a - b) by ring, inv_neg]; ring
  rw [hlin_comb]
  exact mul_ne_zero (sub_ne_zero.mpr hab_eval) (inv_ne_zero (sub_ne_zero.mpr hab))

private lemma exists_twoPoint_subgrid_aux [DecidableEq σ]
    {S : σ → Finset K} (f : (∀ k, S k) → K) (I : Finset σ) :
    ∀ (J : Finset σ), J ⊆ I →
      ∀ (S' : σ → Finset K) (hsub : ∀ k, S' k ⊆ S k) (_hS' : ∀ k, (S' k).Nonempty)
        (_hOut : ∀ k ∉ I, S' k = S k) (_hCard : ∀ k ∈ I \ J, (S' k).card = 2)
        (ν : σ →₀ ℕ) (_hsupp : ν.support = I)
        (_hmem : ν ∈ (gridInterpPoly S' (fun x ↦ f fun k ↦ ⟨(x k : K),
          hsub k (x k).property⟩)).support),
        ∃ (S'' : σ → Finset K) (hsub'' : ∀ k, S'' k ⊆ S k),
          (∀ k, (S'' k).Nonempty) ∧
          (∀ k ∉ I, S'' k = S k) ∧
          (∀ k ∈ I, (S'' k).card = 2) ∧
          ∃ ν'' : σ →₀ ℕ, ν''.support = I ∧
            ν'' ∈ (gridInterpPoly S''
              (fun x ↦ f fun k ↦ ⟨(x k : K), hsub'' k (x k).property⟩)).support := by
  classical
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro _hJI S' hsub hS' hOut hCard ν hsupp hmem
    exact ⟨S', hsub, hS', hOut, fun k hk ↦ hCard k (by simpa using hk), ν, hsupp, hmem⟩
  | insert i J hiJ ih =>
    intro hJI S' hsub hS' hOut hCard ν hsupp hmem
    have hiI : i ∈ I := hJI (Finset.mem_insert_self i J)
    have hi_ν : i ∈ ν.support := hsupp ▸ hiI
    obtain ⟨a, ha, b, hb, hab, hstep⟩ := exists_pair_subgrid_step hS' _ hmem hi_ν
    let S₁ : σ → Finset K := Function.update S' i {a, b}
    have hsub₁ : ∀ k, S₁ k ⊆ S k := fun k ↦
      (by by_cases hk : k = i <;> [subst k; skip] <;>
        simp [S₁, Finset.insert_subset_iff, *] : S₁ k ⊆ S' k).trans (hsub k)
    have hS₁ : ∀ k, (S₁ k).Nonempty := fun k ↦ by
      by_cases hk : k = i
      · subst k; simp [S₁]
      · simpa [S₁, hk] using hS' k
    have hOut₁ : ∀ k ∉ I, S₁ k = S k := fun k hkI ↦ by
      simpa [S₁, show k ≠ i from fun h ↦ hkI (h ▸ hiI)] using hOut k hkI
    have hCard₁ : ∀ k ∈ I \ J, (S₁ k).card = 2 := fun k hk ↦ by
      by_cases hki : k = i
      · subst k; simp [S₁, Finset.card_pair hab]
      · rcases Finset.mem_sdiff.mp hk with ⟨hkI, hkJ⟩
        simpa [S₁, hki] using hCard k (Finset.mem_sdiff.mpr ⟨hkI, by simp [hki, hkJ]⟩)
    exact ih ((Finset.subset_insert i J).trans hJI) S₁ hsub₁ hS₁ hOut₁ hCard₁
      (ν.erase i + Finsupp.single i 1) ((support_erase_add_single_one hi_ν).trans hsupp) hstep

end PrivateSubgridHelpers

/-- **Two-point Boolean subcube extraction**: for any Cartesian grid `S : σ → Finset K` with
nonempty fibers and any `μ ∈ (gridInterpPoly S f).support`, letting `I := μ.support`, there exist
two grid points `x₀, x₁ : ∀ i, S i` distinct on `I` and a multilinear polynomial
`q : MvPolynomial I K` agreeing with `f ∘ boolSubcubeEmb I x₀ x₁` on `{0, 1}^I`, having nonzero
top multilinear coefficient at `∑ j : I, Finsupp.single j 1`, and achieving
`q.totalDegree = I.card`. -/
theorem exists_boolSubcube_multilinear_top_coeff_ne_zero
    {σ K : Type*} [Fintype σ] [Field K] {S : σ → Finset K} (hS : ∀ i, (S i).Nonempty)
    (f : (∀ i, S i) → K) {μ : σ →₀ ℕ} (hμ : μ ∈ (gridInterpPoly S f).support) :
    ∃ x₀ x₁ : ∀ i, S i,
      (∀ i ∈ μ.support, (x₁ i : K) ≠ (x₀ i : K)) ∧
      ∃ q : MvPolynomial μ.support K,
        (∀ j : μ.support, q.degreeOf j ≤ 1) ∧
        (∀ z : μ.support → Bool,
          q.eval (fun j ↦ if z j then (1 : K) else 0) =
            f (boolSubcubeEmb μ.support x₀ x₁ z)) ∧
        q.coeff (∑ j : μ.support, Finsupp.single j 1) ≠ 0 ∧
        q.totalDegree = μ.support.card := by
  classical
  -- Step 1: iteratively reduce each coordinate in `I = μ.support` to a two-point subset.
  let I : Finset σ := μ.support
  obtain ⟨S', hsub, hS', hOut, hCard, ν, hν_supp, hν_mem⟩ :=
    exists_twoPoint_subgrid_aux f I I Finset.Subset.rfl S (fun _ ↦ Finset.Subset.rfl) hS
      (fun _ _ ↦ rfl) (fun k hk ↦ by simp at hk) μ rfl hμ
  let g' : (∀ k, S' k) → K := fun x ↦ f fun k ↦ ⟨(x k : K), hsub k (x k).property⟩
  let p' : MvPolynomial σ K := gridInterpPoly S' g'
  have hp'_deg_I : ∀ i ∈ I, p'.degreeOf i < 2 := fun i hi ↦
    hCard i hi ▸ degreeOf_gridInterpPoly_lt g' (hS' i)
  have hν_val : ∀ k, ν k = if k ∈ I then 1 else 0 := fun k ↦ by
    by_cases hk : k ∈ I
    · have hk_pos : 1 ≤ ν k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hν_supp.symm ▸ hk))
      have hk_lt : ν k < 2 := (le_degreeOf_of_mem_support k hν_mem).trans_lt (hp'_deg_I k hk)
      simp only [hk, ↓reduceIte]; omega
    · simp only [hk, ↓reduceIte]; exact Finsupp.notMem_support_iff.mp (hν_supp.symm ▸ hk)
  -- Step 2: pick an assignment `y` outside `I` where the complementary cofactor of `X^ν` is `≠ 0`.
  let Q : MvPolynomial σ K := ∑ m ∈ p'.support with ν ≤ m, monomial (m - ν) (p'.coeff m)
  have hQ_coeff0 : Q.coeff 0 = p'.coeff ν := by
    simp only [Q, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro m hm hm_ne
      have hne0 : m - ν ≠ 0 := fun h0 ↦
        hm_ne (by rw [← tsub_add_cancel_of_le (Finset.mem_filter.mp hm).2, h0, zero_add])
      simp [hne0.symm]
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨hν_mem, le_rfl⟩) hnot
  have hQ_ne : Q ≠ 0 := fun h0 ↦ (mem_support_iff.mp hν_mem) (by rw [← hQ_coeff0, h0]; simp)
  have hsub_zero_on_I {m : σ →₀ ℕ} (hm : m ∈ p'.support) (hνm : ν ≤ m) (i : I) :
      (m - ν) i.val = 0 := by
    have hmi_lt : m i.val < 2 :=
      (le_degreeOf_of_mem_support i.val hm).trans_lt (hp'_deg_I i.val i.property)
    have hνi : ν i.val = 1 := by simp [hν_val i.val, i.property]
    have hmi_ge : 1 ≤ m i.val := hνi ▸ hνm i.val
    simp only [Finsupp.tsub_apply, hνi]; omega
  have hQ_deg : ∀ k, Q.degreeOf k < (S k).card := fun k ↦ by
    have hSk_pos : 0 < (S k).card := Finset.card_pos.mpr (hS k)
    refine (degreeOf_sum_le k _ _).trans_lt ((Finset.sup_lt_iff hSk_pos).mpr fun m hm ↦ ?_)
    rcases Finset.mem_filter.mp hm with ⟨hms, hνm⟩
    refine (degreeOf_monomial_le _ _ k).trans_lt ?_
    by_cases hkI : k ∈ I
    · rw [hsub_zero_on_I hms hνm ⟨k, hkI⟩]; exact hSk_pos
    · have hm_lt : m k < (S k).card :=
        hOut k hkI ▸ (le_degreeOf_of_mem_support k hms).trans_lt
          (degreeOf_gridInterpPoly_lt g' (hS' k))
      simpa [show ν k = 0 by simp [hν_val k, hkI]] using hm_lt
  have hex_y : ∃ y : σ → K, (∀ k, y k ∈ S k) ∧ Q.eval y ≠ 0 := by
    by_contra! hall
    exact hQ_ne (eq_zero_of_degreeOf_lt_card_of_eval_eq_zero hQ_deg hall)
  obtain ⟨y, hy, hQy⟩ := hex_y
  choose a_fun b_fun hab_fun hS'_pair using fun i : I ↦
    Finset.card_eq_two.mp (hCard i.val i.property)
  let x₀ : ∀ k, S k := fun k ↦
    if hk : k ∈ I then ⟨a_fun ⟨k, hk⟩, hsub k (by rw [hS'_pair ⟨k, hk⟩]; simp)⟩ else ⟨y k, hy k⟩
  let x₁ : ∀ k, S k := fun k ↦
    if hk : k ∈ I then ⟨b_fun ⟨k, hk⟩, hsub k (by rw [hS'_pair ⟨k, hk⟩]; simp)⟩ else ⟨y k, hy k⟩
  have hx_ne : ∀ i ∈ I, (x₁ i : K) ≠ (x₀ i : K) := fun i hi ↦ by
    simp only [x₀, x₁, hi, ↓reduceDIte]; exact (hab_fun ⟨i, hi⟩).symm
  have hQ_eval_x₀ : Q.eval (fun k ↦ (x₀ k : K)) = Q.eval y := by
    simp only [Q, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Finset.mem_filter.mp hm with ⟨hms, hνm⟩
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun k hk ↦ ?_
    have hkI : k ∉ I := fun hk_in ↦
      (Finsupp.mem_support_iff.mp hk) (hsub_zero_on_I hms hνm ⟨k, hk_in⟩)
    simp [x₀, hkI]
  -- Step 3: pull `p'` back along the affine substitution `{0, 1}^I → ∏ k, S' k`.
  let ψ : σ → MvPolynomial I K := fun k ↦
    if hk : k ∈ I then C (x₀ k : K) + C ((x₁ k : K) - (x₀ k : K)) * X ⟨k, hk⟩ else C (x₀ k : K)
  let q : MvPolynomial I K := aeval (R := K) ψ p'
  obtain ⟨hq_multilin, hq_top, hq_tot⟩ :=
    aeval_boolSubcube_affine_props I (fun k ↦ (x₀ k : K)) (fun k ↦ (x₁ k : K)) hx_ne p'
      hp'_deg_I hν_supp hν_val (fun hm hνm i hi ↦ hsub_zero_on_I hm hνm ⟨i, hi⟩)
      (hQ_eval_x₀.symm ▸ hQy)
  have hq_eval : ∀ z : I → Bool,
      q.eval (fun j ↦ if z j then (1 : K) else 0) = f (boolSubcubeEmb I x₀ x₁ z) := fun z ↦ by
    let w : I → K := fun j ↦ if z j then 1 else 0
    have hw_ψ : ∀ k : σ, eval w (ψ k) = (boolSubcubeEmb I x₀ x₁ z k : K) := fun k ↦ by
      by_cases hk : k ∈ I
      · simp only [ψ, hk, ↓reduceDIte, boolSubcubeEmb_of_mem I x₀ x₁ z hk, map_add, map_mul,
          eval_C, eval_X, w]
        cases z ⟨k, hk⟩ <;> simp
      · simp [ψ, hk]
    have hmem_S' : ∀ k : σ, (boolSubcubeEmb I x₀ x₁ z k : K) ∈ S' k := fun k ↦ by
      by_cases hk : k ∈ I
      · rw [boolSubcubeEmb_of_mem I x₀ x₁ z hk, hS'_pair ⟨k, hk⟩]
        cases z ⟨k, hk⟩ <;> simp [x₀, x₁, hk]
      · rw [boolSubcubeEmb_of_notMem I x₀ x₁ z hk, hOut k hk]; exact (x₀ k).property
    let u_z : ∀ k, S' k := fun k ↦ ⟨(boolSubcubeEmb I x₀ x₁ z k : K), hmem_S' k⟩
    change eval w (aeval (R := K) ψ p') = f (boolSubcubeEmb I x₀ x₁ z)
    rw [eval_aeval_eq, show (fun k ↦ eval w (ψ k)) = fun k ↦ (u_z k : K) from funext hw_ψ]
    exact eval_gridInterpPoly S' g' u_z
  exact ⟨x₀, x₁, hx_ne, q, hq_multilin, hq_eval, hq_top, hq_tot⟩

end SubcubeExtraction

/-! ### 6. Private Tightness Checks over `ℚ` -/

section SanityChecks

private theorem gridInterpPoly_fin_two_quadratic_witness :
    let S : Fin 2 → Finset ℚ := fun _ ↦ {0, 1, 2}
    let f : (∀ i, S i) → ℚ := fun x ↦ (x 0 : ℚ) ^ 2 * (x 1 : ℚ) ^ 2
    gridInterpPoly S f = X 0 ^ 2 * X 1 ^ 2 ∧
      (gridInterpPoly S f).degreeOf 0 = 2 ∧
      (gridInterpPoly S f).degreeOf 1 = 2 ∧
      (gridInterpPoly S f).totalDegree = 4 := by
  intro S f
  let P : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 * X 1 ^ 2
  have hP_mon : P = monomial (Finsupp.single 0 2 + Finsupp.single 1 2) 1 := by
    simp [P, X_pow_eq_monomial]
  have hdeg0 : P.degreeOf 0 = 2 := by
    rw [hP_mon, degreeOf_monomial_eq_of_ne_zero _ one_ne_zero]; simp
  have hdeg1 : P.degreeOf 1 = 2 := by
    rw [hP_mon, degreeOf_monomial_eq_of_ne_zero _ one_ne_zero]; simp
  have htot : P.totalDegree = 4 := by
    rw [hP_mon, totalDegree_monomial _ one_ne_zero,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hcard : ∀ i : Fin 2, (S i).card = 3 := fun _ ↦ by decide
  have heq : gridInterpPoly S f = P :=
    (eq_gridInterpPoly_of_degreeOf_lt_of_eval_eq
      (fun i ↦ by fin_cases i <;> simp [hdeg0, hdeg1, hcard])
      fun x ↦ by simp [P, f]).symm
  exact ⟨heq, heq ▸ hdeg0, heq ▸ hdeg1, heq ▸ htot⟩

private theorem totalDegree_strict_gt_gridInterpPoly_witness :
    let S : Fin 2 → Finset ℚ := fun _ ↦ {0, 1, 2}
    let P : MvPolynomial (Fin 2) ℚ := X 0 * (X 0 - 1) * (X 0 - 2)
    (∀ x : ∀ i, S i, P.eval (fun i ↦ (x i : ℚ)) = 0) ∧
      (gridInterpPoly S 0).totalDegree = 0 ∧
      P.totalDegree = 3 := by
  intro S P
  have heval : ∀ x : ∀ i, S i, P.eval (fun i ↦ (x i : ℚ)) = 0 := fun x ↦ by
    have hx0 : (x 0 : ℚ) ∈ ({0, 1, 2} : Finset ℚ) := (x 0).property
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
    rcases hx0 with h | h | h <;> simp [P, h]
  have hP_exp : P = X 0 ^ 3 + (C (-3) * X 0 ^ 2 + C 2 * X 0) := by
    simp only [P, map_neg, map_ofNat]; ring
  have hlow_tot :
      (C (-3 : ℚ) * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 + C (2 : ℚ) * X 0).totalDegree ≤
        2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [C_mul_X_pow_eq_monomial]; exact (totalDegree_monomial_le _ _).trans (by simp)
    · rw [C_mul_X_eq_monomial]; exact (totalDegree_monomial_le _ _).trans (by simp)
  have hP_tot : P.totalDegree = 3 := by
    rw [hP_exp, totalDegree_add_eq_left_of_totalDegree_lt]
    · exact totalDegree_X_pow (0 : Fin 2) 3
    · rw [totalDegree_X_pow]; exact Nat.lt_succ_of_le hlow_tot
  exact ⟨heval, by simp, hP_tot⟩

end SanityChecks

end PaperLib.MvPolynomial
