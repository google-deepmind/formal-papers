/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.Tuple.Finset
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Multiplicity Schwartz–Zippel Lemma and Determinant Vanishing Orders

This module proves the **multiplicity Schwartz–Zippel lemma** of Dvir, Kopparty, Saraf, and Sudan
over any commutative integral domain `R`, together with a **determinant vanishing-order lower
bound** for polynomial matrices whose columns vanish at a point, using `MvPolynomial.orderAt`
from `TauCeti.RingTheory.MvPolynomial.OrderAt`:

1. **Determinant vanishing-order lower bound**: over any commutative ring `R`, if `M` is a square
   matrix over `MvPolynomial σ R` whose columns indexed by `S : Finset ι` vanish at `a : σ → R`,
   then `(S.card : ℕ∞) ≤ M.det.orderAt a`
   (`PaperLib.MvPolynomial.le_orderAt_det_of_eval_col_eq_zero`), and whenever `M.det ≠ 0`,
   `S.card ≤ (M.det.orderAt a).toNat`
   (`PaperLib.MvPolynomial.card_le_toNat_orderAt_det_of_eval_col_eq_zero`).
2. **Multiplicity Schwartz–Zippel lemma**: for every nonzero `n`-variate polynomial
   `p : MvPolynomial (Fin n) R` over an integral domain `R` and every finite product grid
   `Fintype.piFinset T` (`T : Fin n → Finset R`) with uniform factor size `∀ i, #(T i) = q`, the
   sum of vanishing orders `(p.orderAt x).toNat` over `x ∈ Fintype.piFinset T` is at most
   `p.totalDegree * q ^ (n - 1)`, with specializations to uniform power grids `S ^ n`,
   degree-bounded corollaries `p.totalDegree ≤ D`, multiplicity-threshold count bounds, and
   existence of points of low vanishing order.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.MvPolynomial.lastDegreeSlice`: leading coefficient polynomial of
  `f : MvPolynomial (Fin (n + 1)) R` with respect to the last variable `X (Fin.last n)`.

## Main results

* `PaperLib.MvPolynomial.le_orderAt_det_of_eval_col_eq_zero`,
  `PaperLib.MvPolynomial.card_le_toNat_orderAt_det_of_eval_col_eq_zero`: determinant vanishing-order
  lower bounds (`ℕ∞` and `ℕ` forms) when `S` columns vanish at a point.
* `PaperLib.MvPolynomial.coeff_lastDegreeSlice`,
  `PaperLib.MvPolynomial.lastDegreeSlice_ne_zero`,
  `PaperLib.MvPolynomial.totalDegree_lastDegreeSlice_add_le`: coefficient formula, nonvanishing, and
  total degree bound for `PaperLib.MvPolynomial.lastDegreeSlice`.
* `PaperLib.MvPolynomial.sum_orderAt_snoc_le`: fiber multiplicity upper bound along the last
  coordinate on finite subsets `T_last : Finset R`.
* `PaperLib.MvPolynomial.sum_orderAt_le_totalDegree_mul`,
  `PaperLib.MvPolynomial.sum_orderAt_le_totalDegree_mul_uniform`: multiplicity Schwartz–Zippel
  inequality on uniform-factor product grids and power grids `S ^ n`.
* `PaperLib.MvPolynomial.sum_orderAt_le_mul_of_totalDegree_le`,
  `PaperLib.MvPolynomial.sum_orderAt_le_mul_uniform_of_totalDegree_le`: degree-bounded
  corollaries (`p.totalDegree ≤ D`) on product grids and power grids `S ^ n`.
* `PaperLib.MvPolynomial.card_filter_le_orderAt_mul_le`: multiplicity-threshold count bound
  `#{x ∈ Fintype.piFinset T | (s : ℕ∞) ≤ p.orderAt x} * s ≤ p.totalDegree * q ^ (n - 1)`.
* `PaperLib.MvPolynomial.exists_orderAt_lt_of_totalDegree_lt`: existence of a grid point of order
  `< s` when `p.totalDegree < s * q`.

## References

* Z. Dvir, S. Kopparty, S. Saraf, and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers*, SIAM J. Comput. **42** (2013), no. 6, 2305–2328,
  `doi:10.1137/100783704`.
* J. T. Schwartz, *Fast Probabilistic Algorithms for Verification of Polynomial Identities*,
  J. ACM **27** (1980), no. 4, 701–717, `doi:10.1145/322217.322225`.
* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, Springer, 2007,
  `doi:10.1007/978-0-387-35651-8`.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996.
* S. Lang, *Algebra*, Graduate Texts in Mathematics 211, rev. 3rd ed., Springer, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
* Siddharth Bhandari, Prahladh Harsha, Mrinal Kumar, Ashutosh Shankar, *Algorithmizing the
  Multiplicity Schwartz-Zippel Lemma*, arXiv:2111.11072 (2021) (source licensed under CC BY
  4.0).

## Tags

multivariate polynomial, vanishing order, multiplicity, determinant, Schwartz-Zippel lemma
-/

public section

open MvPolynomial Finset Finsupp

namespace PaperLib.MvPolynomial

/-! ### 1. Determinant vanishing-order lower bound -/

section DeterminantOrder

variable {σ R : Type*} [CommRing R]

private lemma natCast_le_orderAt_sum {ι : Type*} (T : Finset ι) (f : ι → MvPolynomial σ R)
    (a : σ → R) {m : ℕ} (h : ∀ x ∈ T, (m : ℕ∞) ≤ (f x).orderAt a) :
    (m : ℕ∞) ≤ (∑ x ∈ T, f x).orderAt a := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    refine (le_min (h x (Finset.mem_insert_self x s)) ?_).trans
      (min_orderAt_le_orderAt_add _ _ _)
    exact ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy)

private lemma natCast_inter_card_le_orderAt_prod {ι : Type*} [DecidableEq ι] (T S : Finset ι)
    (g : ι → MvPolynomial σ R) (a : σ → R) (hg : ∀ j ∈ S, eval a (g j) = 0) :
    ((T ∩ S).card : ℕ∞) ≤ (∏ j ∈ T, g j).orderAt a := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    by_cases hjs : j ∈ S
    · have hj_ord : (1 : ℕ∞) ≤ (g j).orderAt a := by
        rw [Order.one_le_iff_pos, orderAt_pos_iff]
        exact hg j hjs
      have hcard : (insert j s ∩ S).card = (s ∩ S).card + 1 := by
        rw [Finset.insert_inter_of_mem hjs, Finset.card_insert_of_notMem]
        intro hmem
        exact hj (Finset.mem_inter.mp hmem).1
      rw [hcard, Nat.cast_add, Nat.cast_one, add_comm]
      exact (add_le_add hj_ord ih).trans (le_orderAt_mul _ _ _)
    · have hcard : (insert j s ∩ S).card = (s ∩ S).card := by
        rw [Finset.insert_inter_of_notMem hjs]
      rw [hcard]
      exact (zero_add _).symm.le.trans ((add_le_add zero_le ih).trans (le_orderAt_mul _ _ _))

/-- **Determinant vanishing-order lower bound (`ℕ∞` form)**: if `M` is a square matrix over
`MvPolynomial σ R` whose columns indexed by `S` vanish identically at `a : σ → R`, then
`(S.card : ℕ∞) ≤ M.det.orderAt a`. -/
theorem le_orderAt_det_of_eval_col_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ R)) (a : σ → R) (S : Finset ι)
    (hcol : ∀ j ∈ S, ∀ i, eval a (M i j) = 0) :
    (S.card : ℕ∞) ≤ M.det.orderAt a := by
  rw [Matrix.det_apply]
  refine natCast_le_orderAt_sum Finset.univ _ a fun τ _ ↦ ?_
  have hprod : (S.card : ℕ∞) ≤ (∏ i : ι, M (τ i) i).orderAt a := by
    simpa using natCast_inter_card_le_orderAt_prod Finset.univ S (fun i ↦ M (τ i) i) a
      fun j hj ↦ hcol j hj (τ j)
  rw [Units.smul_def, zsmul_eq_mul]
  exact (zero_add _).symm.le.trans ((add_le_add zero_le hprod).trans (le_orderAt_mul _ _ _))

/-- **Determinant vanishing-order lower bound (`ℕ` form)**: if `M` is a square matrix over
`MvPolynomial σ R` whose columns indexed by `S` vanish identically at `a : σ → R` and `M.det ≠ 0`,
then `S.card ≤ (M.det.orderAt a).toNat`. -/
theorem card_le_toNat_orderAt_det_of_eval_col_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ R)) (a : σ → R) (S : Finset ι)
    (hcol : ∀ j ∈ S, ∀ i, eval a (M i j) = 0) (hdet : M.det ≠ 0) :
    S.card ≤ (M.det.orderAt a).toNat := by
  have hne : M.det.orderAt a ≠ ⊤ := orderAt_eq_top_iff.not.mpr hdet
  have hle := le_orderAt_det_of_eval_col_eq_zero M a S hcol
  rwa [← ENat.natCast_toNat hne, ENat.natCast_le_natCast] at hle

end DeterminantOrder

/-! ### 2. The Multiplicity Schwartz–Zippel lemma -/

section MultiplicitySchwartzZippel

private lemma degree_snoc_eq {n : ℕ} (u : Fin n →₀ ℕ) (k : ℕ) :
    (u.snoc k).degree = u.degree + k := by
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc, Finsupp.coe_snoc,
    Fin.snoc_castSucc, Fin.snoc_last]

private lemma card_piFinset_of_card_eq {R : Type*} {n q : ℕ}
    (T : Fin n → Finset R) (hT : ∀ i, #(T i) = q) :
    #(Fintype.piFinset T) = q ^ n := by
  rw [Fintype.card_piFinset]
  calc
    ∏ i : Fin n, #(T i) = ∏ _i : Fin n, q := Finset.prod_congr rfl fun i _ ↦ hT i
    _ = q ^ n := by simp

private lemma orderAt_eq_zero_of_isEmpty {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 0) R} (hp : p ≠ 0) (x : Fin 0 → R) :
    p.orderAt x = 0 := by
  have hc : constantCoeff p ≠ 0 := by
    intro hc0
    apply hp
    rw [p.eq_C_of_isEmpty, C_eq_zero]
    exact hc0
  rw [p.eq_C_of_isEmpty]
  exact orderAt_C_of_ne_zero hc x

private lemma sum_piFinset_snoc {R : Type*} {n : ℕ}
    (T : Fin (n + 1) → Finset R) (g : (Fin (n + 1) → R) → ℕ) :
    ∑ x ∈ Fintype.piFinset T, g x =
      ∑ α ∈ Fintype.piFinset (Fin.init T), ∑ β ∈ T (Fin.last n), g (Fin.snoc α β) := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ ↦ (Fin.init x, x (Fin.last n))) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product, Fintype.mem_piFinset]
    rw [Fintype.mem_piFinset] at hx
    exact ⟨fun i ↦ hx i.castSucc, hx (Fin.last n)⟩
  · intro x _ y _ hxy
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact congrArg Prod.snd hxy
    · exact congrArg (fun p ↦ p.fst j) hxy
  · rintro ⟨α, β⟩ hab
    rw [Finset.mem_product, Fintype.mem_piFinset] at hab
    refine ⟨Fin.snoc α β, Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hab.2
      | cast j => rw [Fin.snoc_castSucc]; exact hab.1 j
    · refine Prod.ext ?_ (by simp)
      ext j
      simp [Fin.init]
  · intro x _
    congr 1
    ext i
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simp [Fin.init]

private noncomputable def polyCoeffAt {σ R : Type*} [CommRing R]
    (t : ℕ) (F : MvPolynomial σ (Polynomial R)) : MvPolynomial σ R :=
  ∑ u ∈ F.support, monomial u ((F.coeff u).coeff t)

private lemma coeff_polyCoeffAt {σ R : Type*} [CommRing R]
    (t : ℕ) (F : MvPolynomial σ (Polynomial R)) (w : σ →₀ ℕ) :
    (polyCoeffAt t F).coeff w = (F.coeff w).coeff t := by
  classical
  simp only [polyCoeffAt, coeff_sum, coeff_monomial, Finset.sum_ite_eq]
  split_ifs with hw
  · rfl
  · simp [MvPolynomial.notMem_support_iff.mp hw]

private lemma coeff_taylor_polyCoeffAt {σ R : Type*} [CommRing R]
    (α : σ → R) (t : ℕ) (F : MvPolynomial σ (Polynomial R)) (u : σ →₀ ℕ) :
    ((taylor (Polynomial.C ∘ α) F).coeff u).coeff t =
      (taylor α (polyCoeffAt t F)).coeff u := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have hadd : polyCoeffAt t (p + q) = polyCoeffAt t p + polyCoeffAt t q := by
      ext w
      simp [coeff_polyCoeffAt]
    rw [map_add, hadd, map_add]
    simp [hp, hq]
  | monomial v p =>
    have hmon : (monomial v p : MvPolynomial σ (Polynomial R)) =
        C p * map Polynomial.C (monomial v (1 : R)) := by
      rw [map_monomial, map_one, C_mul_monomial, mul_one]
    have hpc : polyCoeffAt t (monomial v p) = C (p.coeff t) * monomial v 1 := by
      ext w
      classical
      simp only [coeff_polyCoeffAt, coeff_C_mul, coeff_monomial]
      split_ifs <;> simp
    conv_lhs =>
      rw [hmon, map_mul, taylor_C,
        show (Polynomial.C ∘ α) = fun i ↦ Polynomial.C (α i) from rfl, ← map_taylor]
    rw [hpc, map_mul, taylor_C]
    simp only [coeff_C_mul, coeff_map, Polynomial.coeff_mul_C]

/-- Leading coefficient polynomial of `f : MvPolynomial (Fin (n + 1)) R` with respect to the
last variable `X (Fin.last n)`. -/
noncomputable def lastDegreeSlice {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Fin n) R :=
  let F := optionEquivRight R (Fin n) (rename finSuccEquivLast f)
  ∑ u ∈ F.support, monomial u ((F.coeff u).coeff (f.degreeOf (Fin.last n)))

private lemma lastDegreeSlice_eq_polyCoeffAt {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    lastDegreeSlice f = polyCoeffAt (f.degreeOf (Fin.last n))
      (optionEquivRight R (Fin n) (rename finSuccEquivLast f)) :=
  rfl

/-- The `u`-th coefficient of `lastDegreeSlice f` equals the coefficient of
`u.snoc (f.degreeOf (Fin.last n))` in `f`. -/
@[simp]
theorem coeff_lastDegreeSlice {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (u : Fin n →₀ ℕ) :
    (lastDegreeSlice f).coeff u = f.coeff (u.snoc (f.degreeOf (Fin.last n))) := by
  rw [lastDegreeSlice_eq_polyCoeffAt, coeff_polyCoeffAt,
    optionEquivRight_rename_finSuccEquivLast_coeff_coeff]

/-- The leading coefficient polynomial `lastDegreeSlice f` of a nonzero polynomial is nonzero. -/
theorem lastDegreeSlice_ne_zero {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f ≠ 0) :
    lastDegreeSlice f ≠ 0 := by
  classical
  let t := f.degreeOf (Fin.last n)
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support hne fun d ↦ d (Fin.last n)
  have hmt : m (Fin.last n) = t := by
    have hdeg : t = f.support.sup fun d ↦ d (Fin.last n) := MvPolynomial.degreeOf_eq_sup _ _
    exact hmax.symm.trans hdeg.symm
  intro hQ0
  have hc : (lastDegreeSlice f).coeff (Finsupp.init m) = 0 := by simp [hQ0]
  rw [coeff_lastDegreeSlice] at hc
  change f.coeff ((Finsupp.init m).snoc t) = 0 at hc
  rw [← hmt, Finsupp.snoc_init_self] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

/-- Total degree plus last-variable degree bound for `lastDegreeSlice f`. -/
theorem totalDegree_lastDegreeSlice_add_le {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    (lastDegreeSlice f).totalDegree + f.degreeOf (Fin.last n) ≤ f.totalDegree := by
  classical
  let t := f.degreeOf (Fin.last n)
  have hdeg_le : (lastDegreeSlice f).totalDegree ≤ f.totalDegree - t := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun u hu ↦ ?_
    have hfu : f.coeff (u.snoc t) ≠ 0 := by
      have h := MvPolynomial.mem_support_iff.mp hu
      rwa [coeff_lastDegreeSlice] at h
    have hmem : u.snoc t ∈ f.support := MvPolynomial.mem_support_iff.mpr hfu
    have hle := MvPolynomial.le_totalDegree hmem
    change (u.snoc t).degree ≤ f.totalDegree at hle
    rw [degree_snoc_eq] at hle
    change u.degree ≤ f.totalDegree - t
    omega
  have ht_le : t ≤ f.totalDegree := MvPolynomial.degreeOf_le_totalDegree f (Fin.last n)
  omega

/-- Fiber multiplicity projection along the last coordinate: for nonzero
`f : MvPolynomial (Fin (n + 1)) R` over an integral domain `R`, finite `T_last : Finset R`,
and `α : Fin n → R`, the sum of `(f.orderAt (Fin.snoc α β)).toNat` over `β ∈ T_last` is at most
`#T_last * ((lastDegreeSlice f).orderAt α).toNat + f.degreeOf (Fin.last n)`. -/
theorem sum_orderAt_snoc_le {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {f : MvPolynomial (Fin (n + 1)) R} (hf : f ≠ 0)
    (T_last : Finset R) (α : Fin n → R) :
    ∑ β ∈ T_last, (f.orderAt (Fin.snoc α β)).toNat ≤
      #T_last * ((lastDegreeSlice f).orderAt α).toNat + f.degreeOf (Fin.last n) := by
  classical
  -- Step 1: Extract a minimal-degree multi-index `u` in `taylor α (lastDegreeSlice f)` and form
  -- the corresponding univariate slice `g : Polynomial R` of degree at most `t`.
  let t := f.degreeOf (Fin.last n)
  let F := optionEquivRight R (Fin n) (rename finSuccEquivLast f)
  let Q := lastDegreeSlice f
  have hQ_ne : Q ≠ 0 := lastDegreeSlice_ne_zero hf
  have hQ_ord_ne : Q.orderAt α ≠ ⊤ := MvPolynomial.orderAt_eq_top_iff.not.mpr hQ_ne
  obtain ⟨s₀, hs₀⟩ := ENat.ne_top_iff_exists.mp hQ_ord_ne
  have hs₀_toNat : (Q.orderAt α).toNat = s₀ := by simp [← hs₀]
  obtain ⟨⟨u, hu_coeff, hu_deg⟩, _⟩ := MvPolynomial.orderAt_eq_coe_iff.mp hs₀.symm
  let g : Polynomial R := (taylor (Polynomial.C ∘ α) F).coeff u
  have hg_coeff_t : g.coeff t = (taylor α Q).coeff u := by
    dsimp [g, Q]
    rw [lastDegreeSlice_eq_polyCoeffAt]
    exact coeff_taylor_polyCoeffAt α t F u
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, Polynomial.coeff_zero] at hg_coeff_t
    exact hu_coeff hg_coeff_t.symm
  have hg_natDeg : g.natDegree ≤ t := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    have hk' : g.coeff k = (taylor (Fin.snoc α 0) f).coeff (u.snoc k) := by
      rw [coeff_taylor_snoc]
      simp only [Polynomial.taylor_zero]
      rfl
    rw [hk']
    refine MvPolynomial.notMem_support_iff.mp
      (MvPolynomial.notMem_support_of_degreeOf_lt (Fin.last n) ?_)
    rw [MvPolynomial.degreeOf_taylor, Finsupp.snoc_last]
    exact hk
  -- Step 2: Bound the vanishing order at each fiber point `(α, β)` by `s₀ + g.rootMultiplicity β`.
  have hbeta (β : R) : (f.orderAt (Fin.snoc α β)).toNat ≤ s₀ + g.rootMultiplicity β := by
    let k := g.rootMultiplicity β
    have hk_ne : (Polynomial.taylor β g).coeff k ≠ 0 := by
      have hk_eq : (Polynomial.taylor β g).natTrailingDegree = k :=
        Polynomial.natTrailingDegree_taylor g β
      rw [← hk_eq]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr
        ((Polynomial.taylor_eq_zero β g).not.mpr hg_ne)
    have hf_coeff_ne : (taylor (Fin.snoc α β) f).coeff (u.snoc k) ≠ 0 := by
      rw [coeff_taylor_snoc]
      exact hk_ne
    have hle : f.orderAt (Fin.snoc α β) ≤ ((u.snoc k).degree : ℕ∞) :=
      MvPolynomial.orderAt_le hf_coeff_ne
    have hdeg_snoc : (u.snoc k).degree = s₀ + k := by
      rw [degree_snoc_eq, hu_deg]
    rw [hdeg_snoc] at hle
    have hf_ne_top : f.orderAt (Fin.snoc α β) ≠ ⊤ :=
      MvPolynomial.orderAt_eq_top_iff.not.mpr hf
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hf_ne_top
    rw [← hm] at hle ⊢
    simp only [ENat.toNat_natCast]
    exact Nat.cast_le.mp hle
  -- Step 3: Sum over `β ∈ T_last` and bound the root-multiplicity sum by `g.natDegree ≤ t`.
  calc
    ∑ β ∈ T_last, (f.orderAt (Fin.snoc α β)).toNat
      ≤ ∑ β ∈ T_last, (s₀ + g.rootMultiplicity β) :=
        Finset.sum_le_sum fun β _ ↦ hbeta β
    _ = #T_last * s₀ + ∑ β ∈ T_last, g.rootMultiplicity β := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ #T_last * (Q.orderAt α).toNat + t := by
        rw [hs₀_toNat]
        gcongr
        exact (Polynomial.sum_rootMultiplicity_le_natDegree g T_last).trans hg_natDeg

/-- **Multiplicity Schwartz–Zippel lemma** (Dvir–Kopparty–Saraf–Sudan):
for a nonzero polynomial `p : MvPolynomial (Fin n) R` over an integral domain `R` and a product
grid `Fintype.piFinset T` whose factors `T i` all have cardinality `q`, the sum of vanishing orders
`(p.orderAt x).toNat` over `x ∈ Fintype.piFinset T` is at most `p.totalDegree * q ^ (n - 1)`. -/
theorem sum_orderAt_le_totalDegree_mul {R : Type*} [CommRing R] [IsDomain R] :
    ∀ {n : ℕ} {p : MvPolynomial (Fin n) R}, p ≠ 0 →
      ∀ (T : Fin n → Finset R) {q : ℕ}, (∀ i, #(T i) = q) →
        ∑ x ∈ Fintype.piFinset T, (p.orderAt x).toNat ≤ p.totalDegree * q ^ (n - 1)
  | 0, p, hp, T, q, _ => by
    simp [orderAt_eq_zero_of_isEmpty hp]
  | n + 1, p, hp, T, q, hT => by
    rw [sum_piFinset_snoc]
    let Q := lastDegreeSlice p
    let t := p.degreeOf (Fin.last n)
    have hQ_ne : Q ≠ 0 := lastDegreeSlice_ne_zero hp
    have hQ_deg : Q.totalDegree + t ≤ p.totalDegree := totalDegree_lastDegreeSlice_add_le p
    have hT_last : #(T (Fin.last n)) = q := hT (Fin.last n)
    have hcard_init : #(Fintype.piFinset (Fin.init T)) = q ^ n :=
      card_piFinset_of_card_eq (Fin.init T) fun i ↦ hT i.castSucc
    have hih : ∑ α ∈ Fintype.piFinset (Fin.init T), (Q.orderAt α).toNat ≤
        Q.totalDegree * q ^ (n - 1) :=
      sum_orderAt_le_totalDegree_mul hQ_ne (Fin.init T) fun i ↦ hT i.castSucc
    calc
      ∑ α ∈ Fintype.piFinset (Fin.init T),
          ∑ β ∈ T (Fin.last n), (p.orderAt (Fin.snoc α β)).toNat
        ≤ ∑ α ∈ Fintype.piFinset (Fin.init T), (#(T (Fin.last n)) * (Q.orderAt α).toNat + t) :=
          Finset.sum_le_sum fun α _ ↦ sum_orderAt_snoc_le hp (T (Fin.last n)) α
      _ = q * (∑ α ∈ Fintype.piFinset (Fin.init T), (Q.orderAt α).toNat) + t * q ^ n := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hT_last,
            hcard_init, mul_comm (q ^ n) t]
      _ ≤ q * (Q.totalDegree * q ^ (n - 1)) + t * q ^ n := by
          gcongr
      _ ≤ p.totalDegree * q ^ n := by
          rcases n with _ | m
          · have hQ0 : Q.totalDegree = 0 := by
              rw [Q.eq_C_of_isEmpty]
              simp
            simp only [hQ0, pow_zero, zero_mul, mul_zero, mul_one]
            omega
          · have hq_pow : q * (Q.totalDegree * q ^ m) = Q.totalDegree * q ^ (m + 1) := by
              rw [pow_succ']
              ring
            rw [Nat.add_sub_cancel, hq_pow, ← add_mul]
            exact Nat.mul_le_mul_right _ hQ_deg

/-- Specialization of `PaperLib.MvPolynomial.sum_orderAt_le_totalDegree_mul` to a uniform power
grid `S ^ n`. -/
theorem sum_orderAt_le_totalDegree_mul_uniform {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Finset R) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), (p.orderAt x).toNat ≤
      p.totalDegree * (#S) ^ (n - 1) :=
  sum_orderAt_le_totalDegree_mul hp (fun _ ↦ S) fun _ ↦ rfl

/-- Degree-bounded corollary of `PaperLib.MvPolynomial.sum_orderAt_le_totalDegree_mul`: if
`p.totalDegree ≤ D` on a uniform-factor product grid of factor size `q`, then
`∑ x ∈ Fintype.piFinset T, (p.orderAt x).toNat ≤ D * q ^ (n - 1)`. -/
theorem sum_orderAt_le_mul_of_totalDegree_le {R : Type*} [CommRing R] [IsDomain R]
    {n D : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (hD : p.totalDegree ≤ D)
    (T : Fin n → Finset R) {q : ℕ} (hT : ∀ i, #(T i) = q) :
    ∑ x ∈ Fintype.piFinset T, (p.orderAt x).toNat ≤ D * q ^ (n - 1) :=
  (sum_orderAt_le_totalDegree_mul hp T hT).trans (Nat.mul_le_mul_right _ hD)

/-- Degree-bounded corollary of `PaperLib.MvPolynomial.sum_orderAt_le_totalDegree_mul_uniform`: if
`p.totalDegree ≤ D`, then
`∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), (p.orderAt x).toNat ≤ D * (#S) ^ (n - 1)`. -/
theorem sum_orderAt_le_mul_uniform_of_totalDegree_le {R : Type*} [CommRing R] [IsDomain R]
    {n D : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (hD : p.totalDegree ≤ D) (S : Finset R) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), (p.orderAt x).toNat ≤ D * (#S) ^ (n - 1) :=
  sum_orderAt_le_mul_of_totalDegree_le hp hD (fun _ ↦ S) fun _ ↦ rfl

/-- On a uniform-factor product grid `Fintype.piFinset T` with factor size `q`, the number of
grid points where a nonzero polynomial `p : MvPolynomial (Fin n) R` vanishes to order at least `s`
satisfies `#{x ∈ Fintype.piFinset T | (s : ℕ∞) ≤ p.orderAt x} * s ≤ p.totalDegree * q ^ (n - 1)`.
-/
theorem card_filter_le_orderAt_mul_le {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0)
    (T : Fin n → Finset R) {q : ℕ} (hT : ∀ i, #(T i) = q) (s : ℕ) :
    #{x ∈ Fintype.piFinset T | (s : ℕ∞) ≤ p.orderAt x} * s ≤ p.totalDegree * q ^ (n - 1) := by
  classical
  have hle : #{x ∈ Fintype.piFinset T | (s : ℕ∞) ≤ p.orderAt x} * s ≤
      ∑ x ∈ Fintype.piFinset T with (s : ℕ∞) ≤ p.orderAt x, (p.orderAt x).toNat := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hord : (s : ℕ∞) ≤ p.orderAt x := (Finset.mem_filter.mp hx).2
    have hne : p.orderAt x ≠ ⊤ := orderAt_eq_top_iff.not.mpr hp
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hm] at hord ⊢
    exact Nat.cast_le.mp hord
  have hsub : ∑ x ∈ Fintype.piFinset T with (s : ℕ∞) ≤ p.orderAt x, (p.orderAt x).toNat ≤
      ∑ x ∈ Fintype.piFinset T, (p.orderAt x).toNat :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact (hle.trans hsub).trans (sum_orderAt_le_totalDegree_mul hp T hT)

/-- If `p : MvPolynomial (Fin n) R` is nonzero with `p.totalDegree < s * q` on a nonempty
uniform-size product grid `Fintype.piFinset T` (`∀ i, #(T i) = q`), then some grid point has
vanishing order strictly less than `s`. -/
theorem exists_orderAt_lt_of_totalDegree_lt {R : Type*} [CommRing R] [IsDomain R]
    {n s q : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0)
    (T : Fin n → Finset R) (hT : ∀ i, #(T i) = q) (hq : 0 < q)
    (hdeg : p.totalDegree < s * q) :
    ∃ x ∈ Fintype.piFinset T, p.orderAt x < s := by
  classical
  by_contra hnone
  push Not at hnone
  have hfilt : (Fintype.piFinset T).filter (fun x ↦ (s : ℕ∞) ≤ p.orderAt x) =
      Fintype.piFinset T := by
    ext x
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact hnone x
  have hcard : #(Fintype.piFinset T) = q ^ n := card_piFinset_of_card_eq T hT
  have hbound := card_filter_le_orderAt_mul_le hp T hT s
  rw [hfilt, hcard] at hbound
  rcases n with _ | m
  · have hs : 0 < s := by
      by_contra hs0
      have : s = 0 := by omega
      simp [this] at hdeg
    have hge := hnone Fin.elim0 (Fintype.mem_piFinset.mpr fun i ↦ i.elim0)
    rw [orderAt_eq_zero_of_isEmpty hp Fin.elim0] at hge
    exact (Nat.cast_pos.mpr hs).not_ge hge
  · have hmul : q ^ (m + 1) * s = (s * q) * q ^ m := by
      rw [pow_succ']
      ring
    rw [Nat.add_sub_cancel, hmul] at hbound
    have hpow_pos : 0 < q ^ m := pow_pos hq m
    have hlt : p.totalDegree * q ^ m < (s * q) * q ^ m := Nat.mul_lt_mul_of_pos_right hdeg hpow_pos
    exact hlt.not_ge hbound

end MultiplicitySchwartzZippel

/-! ### 3. Concrete tightness, determinant, and sharpness checks -/

section Witnesses

-- Tight non-degenerate bivariate witness over `ZMod 5`: `(X 0 - 1) ^ 2 * (X 1 - 2)` attains
-- equality `15 = 3 * 5 ^ 1` in `sum_orderAt_le_totalDegree_mul_uniform`.
private theorem orderAt_sum_witness_zmod_five :
    let p : MvPolynomial (Fin 2) (ZMod 5) := (X 0 - 1) ^ 2 * (X 1 - 2)
    p ≠ 0 ∧ p.totalDegree = 3 ∧
      ∑ x ∈ Fintype.piFinset (fun _ : Fin 2 ↦ (Finset.univ : Finset (ZMod 5))),
        (p.orderAt x).toNat = 15 := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  set p : MvPolynomial (Fin 2) (ZMod 5) := (X 0 - 1) ^ 2 * (X 1 - 2)
  have h1 : (X 0 - 1 : MvPolynomial (Fin 2) (ZMod 5)) ≠ 0 := by
    intro h
    have := congrArg (eval ![0, 0]) h
    norm_num at this
  have h2 : (X 1 - 2 : MvPolynomial (Fin 2) (ZMod 5)) ≠ 0 := by
    intro h
    have := congrArg (eval ![0, 0]) h
    revert this
    norm_num
    decide
  have hp : p ≠ 0 := mul_ne_zero (pow_ne_zero 2 h1) h2
  have hlin (i : Fin 2) (c : ZMod 5) (x : Fin 2 → ZMod 5) :
      (X i - C c : MvPolynomial (Fin 2) (ZMod 5)).orderAt x =
        if x i = c then 1 else 0 := by
    split_ifs with h
    · rw [show x = fun j ↦ if j = i then c else x j by ext j; split_ifs with hji <;> simp [hji, h]]
      simpa using orderAt_X_sub_C (fun j : Fin 2 ↦ if j = i then c else x j) i
    · exact orderAt_eq_zero_iff.mpr (by simpa [sub_eq_zero] using h)
  have htoNat (x : Fin 2 → ZMod 5) :
      (p.orderAt x).toNat = (if x 0 = 1 then 2 else 0) + (if x 1 = 2 then 1 else 0) := by
    have hord : p.orderAt x =
        (if x 0 = 1 then (2 : ℕ∞) else 0) + (if x 1 = 2 then (1 : ℕ∞) else 0) := by
      rw [show p = (X 0 - C (1 : ZMod 5)) ^ 2 * (X 1 - C (2 : ZMod 5)) by
        dsimp [p]
        rw [show (C (2 : ZMod 5) : MvPolynomial (Fin 2) (ZMod 5)) = 2 from map_ofNat C 2]]
      rw [orderAt_mul, orderAt_pow, hlin 0 1 x, hlin 1 2 x]
      split_ifs <;> simp
    rw [hord]
    split_ifs <;> rfl
  have hsum :
      ∑ x ∈ Fintype.piFinset (fun _ : Fin 2 ↦ (Finset.univ : Finset (ZMod 5))),
        (p.orderAt x).toNat = 15 := by
    simp_rw [htoNat]
    rw [Finset.sum_add_distrib]
    have hu : Fintype.piFinset (fun _ : Fin 2 ↦ (Finset.univ : Finset (ZMod 5))) = Finset.univ := by
      ext x
      simp
    rw [hu]
    decide
  have hdeg : p.totalDegree = 3 := by
    have ht1 : (X 0 - 1 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
    have ht2 : (X 1 - 2 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 1 := by
      have htwo : (2 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 1 := by
        rw [show (2 : MvPolynomial (Fin 2) (ZMod 5)) = C 2 from (map_ofNat C 2).symm,
          totalDegree_C]
        omega
      exact (totalDegree_sub _ _).trans (max_le (by simp) (by omega))
    have hle : p.totalDegree ≤ 3 := by
      calc
        p.totalDegree ≤ ((X 0 - 1 : MvPolynomial (Fin 2) (ZMod 5)) ^ 2).totalDegree +
            (X 1 - 2 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree := totalDegree_mul _ _
        _ ≤ 2 * 1 + 1 := add_le_add ((totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 ht1)) ht2
        _ = 3 := by norm_num
    have hge_bound := sum_orderAt_le_totalDegree_mul_uniform hp (Finset.univ : Finset (ZMod 5))
    rw [hsum, Finset.card_univ, ZMod.card] at hge_bound
    omega
  exact ⟨hp, hdeg, hsum⟩

-- Tightness check over `ZMod 3`: `f = X 0 * X 1` on `S = {0, 1}` attains `4 = 2 * 2 ^ 1`.
example :
    let f : MvPolynomial (Fin 2) (ZMod 3) := X 0 * X 1
    let S : Finset (ZMod 3) := {0, 1}
    f ≠ 0 ∧ f.totalDegree = 2 ∧
      ∑ a ∈ Fintype.piFinset (fun _ : Fin 2 ↦ S), (f.orderAt a).toNat =
        f.totalDegree * S.card ^ (2 - 1) ∧
      ∑ a ∈ Fintype.piFinset (fun _ : Fin 2 ↦ S), (f.orderAt a).toNat = 4 := by
  intro f S
  have hf : f ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  have hXdeg (i : Fin 2) : (X i : MvPolynomial (Fin 2) (ZMod 3)).totalDegree = 1 := totalDegree_X i
  have hdeg : f.totalDegree = 2 := by
    have hf_mon : f = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ZMod 3) := by
      simp [f, X, monomial_mul_monomial]
    rw [hf_mon, totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_two]
  have hmult_X (i : Fin 2) (a : Fin 2 → ZMod 3) :
      ((X i : MvPolynomial (Fin 2) (ZMod 3)).orderAt a).toNat = if a i = 0 then 1 else 0 := by
    have hX_ne : (X i : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 := X_ne_zero i
    split_ifs with ha
    · have h_ge_one : (1 : ℕ∞) ≤ (X i : MvPolynomial (Fin 2) (ZMod 3)).orderAt a :=
        Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr (by simp [ha]))
      have h_le_one : (X i : MvPolynomial (Fin 2) (ZMod 3)).orderAt a ≤ 1 := by
        simpa [hXdeg i] using orderAt_le_totalDegree hX_ne a
      rw [le_antisymm h_le_one h_ge_one]
      rfl
    · have h_eq_zero : (X i : MvPolynomial (Fin 2) (ZMod 3)).orderAt a = 0 :=
        orderAt_eq_zero_iff.mpr (by simpa using ha)
      rw [h_eq_zero]
      rfl
  have hmult (a : Fin 2 → ZMod 3) :
      (f.orderAt a).toNat = (if a 0 = 0 then 1 else 0) + (if a 1 = 0 then 1 else 0) := by
    change ((X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 3)).orderAt a).toNat = _
    rw [orderAt_mul (X 0) (X 1) a,
      ENat.toNat_add (orderAt_eq_top_iff.not.mpr (X_ne_zero 0))
        (orderAt_eq_top_iff.not.mpr (X_ne_zero 1)),
      hmult_X 0 a, hmult_X 1 a]
  have hcardS : S.card = 2 := by decide
  have hsum : ∑ a ∈ Fintype.piFinset (fun _ : Fin 2 ↦ S), (f.orderAt a).toNat = 4 := by
    rw [sum_piFinset_snoc, sum_piFinset_snoc]
    have hpi0 : Fintype.piFinset (Fin.init (Fin.init (fun _ : Fin 2 ↦ S))) = {Fin.elim0} := by
      ext x
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim x Fin.elim0, fun _ i ↦ i.elim0⟩
    have hS : S = {0, 1} := rfl
    rw [hpi0, Finset.sum_singleton]
    simp only [Fin.init_def, hS, Finset.sum_pair (zero_ne_one : (0 : ZMod 3) ≠ 1), hmult]
    decide
  refine ⟨hf, hdeg, ?_, hsum⟩
  rw [hsum, hdeg, hcardS]
  norm_num

-- 2 × 2 polynomial matrix determinant vanishing-order check over `ℚ`.
example :
    let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![X 0, 1], ![X 1, X 0]]
    let a : Fin 2 → ℚ := ![0, 0]
    (∀ j ∈ ({0} : Finset (Fin 2)), ∀ i, eval a (M i j) = 0) ∧
      M.det ≠ 0 ∧ ({0} : Finset (Fin 2)).card ≤ (M.det.orderAt a).toNat ∧
      M.det.orderAt a = 1 := by
  intro M a
  have hcol : ∀ j ∈ ({0} : Finset (Fin 2)), ∀ i, eval a (M i j) = 0 := by
    intro j hj i
    rw [Finset.mem_singleton] at hj
    subst hj
    fin_cases i <;> simp [M, a]
  have hdet_eq : M.det = X 0 ^ 2 - X 1 := by
    rw [Matrix.det_fin_two]
    simp [M, sq]
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    have hval := congrArg (eval ![0, 1]) h0
    simp [hdet_eq] at hval
  have hle : ({0} : Finset (Fin 2)).card ≤ (M.det.orderAt a).toNat :=
    card_le_toNat_orderAt_det_of_eval_col_eq_zero M a {0} hcol hdet_ne
  have hle_enat : (1 : ℕ∞) ≤ M.det.orderAt a := by
    simpa using le_orderAt_det_of_eval_col_eq_zero M a {0} hcol
  have hcoeff1 : (taylor a M.det).coeff (Finsupp.single 1 1) ≠ 0 := by
    have ha0 : a = (0 : Fin 2 → ℚ) := by
      ext i; fin_cases i <;> rfl
    have hshift : taylor a M.det = X 0 ^ 2 - X 1 := by
      rw [ha0, taylor_zero, hdet_eq]
    rw [hshift]
    simp only [AddMonoidAlgebra.coeff_sub, sub_apply]
    have hcoeff_sq : (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 1 1) = 0 := by
      rw [X_pow_eq_monomial, coeff_monomial]
      split_ifs with h
      · have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
        simp at this
      · rfl
    have hcoeff_X1 : (X 1 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 1 1) = 1 := by
      simp [X, coeff_monomial]
    rw [hcoeff_sq, hcoeff_X1]
    norm_num
  have hup_enat : M.det.orderAt a ≤ 1 := by
    have hord := orderAt_le hcoeff1
    have hdeg1 : (Finsupp.single (1 : Fin 2) 1).degree = 1 := by simp
    simpa [hdeg1] using hord
  exact ⟨hcol, hdet_ne, hle, le_antisymm hup_enat hle_enat⟩

-- Sharpness check showing `p ≠ 0` and `M.det ≠ 0` are essential for finiteness / `.toNat` bounds.
example :
    let a : Fin 1 → ℚ := ![0]
    let M : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 1) ℚ) := Matrix.of ![![X 0]]
    let N : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![X 0, 0], ![X 1, 1]]
    (eval a (0 : MvPolynomial (Fin 1) ℚ) = 0 ∧
      (0 : MvPolynomial (Fin 1) ℚ).orderAt a = ⊤ ∧
      ((0 : MvPolynomial (Fin 1) ℚ).orderAt a).toNat = 0) ∧
      (eval (![0, 0] : Fin 2 → ℚ) N.det = 0 ∧
        N.det ≠ 0 ∧ 1 ≤ (N.det.orderAt (![0, 0] : Fin 2 → ℚ)).toNat) ∧
      (∀ i, eval a (M i 0) = 0) ∧
      (∀ (K : Type*) [Field K],
        let Z : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K) :=
          Matrix.of ![![X 0, 0], ![X 1, 0]]
        Z.det = 0 ∧
          (Z.det.orderAt (![0, 0] : Fin 2 → K)).toNat < ({0} : Finset (Fin 2)).card) := by
  intro a M N
  have hN_det : N.det = X 0 := by
    rw [Matrix.det_fin_two]
    simp [N]
  have hN_ne : N.det ≠ 0 := by rw [hN_det]; exact X_ne_zero 0
  have hN_ord : 1 ≤ (N.det.orderAt (![0, 0] : Fin 2 → ℚ)).toNat :=
    card_le_toNat_orderAt_det_of_eval_col_eq_zero N ![0, 0] {0}
      (fun j hj i ↦ by rw [Finset.mem_singleton.mp hj]; fin_cases i <;> simp [N]) hN_ne
  refine ⟨⟨map_zero (eval a), orderAt_zero a, by simp⟩, ⟨by simp [hN_det], hN_ne, hN_ord⟩,
    fun i ↦ by fin_cases i; simp [M, a], ?_⟩
  intro K _ Z
  have hZ : Z.det = 0 := by rw [Matrix.det_fin_two]; simp [Z]
  rw [hZ, orderAt_zero, ENat.toNat_top, Finset.card_singleton]
  exact ⟨rfl, Nat.zero_lt_one⟩

end Witnesses

end PaperLib.MvPolynomial

