module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Ring.GeomSum

/-!
# Univariate Simple-Pole Vanishing, Product-Grid Vanishing, Polydisk Identity, and Cofactors

This module develops multivariate product-grid vanishing criteria, complex polydisk identity
theorems, and geometric-series cofactor polynomials on top of `Mathlib` and `TauCeti`:

1. **Univariate root-count and simple-pole vanishing
**:
   over an integral domain `R`, nonzero `P` has at most `P.natDegree` roots in any `Finset R`,
   squarefree polynomials have `Nodup` roots, and split squarefree `H` kills any `P` with
   `P.natDegree < H.natDegree` vanishing on all roots of `H`. Over a field `K`, separable split
   `H` guards `H.derivative.eval u ≠ 0`, so vanishing of `P.eval u / H.derivative.eval u` at all
   roots forces `P = 0` and `P.eval z / H.eval z = 0` for all `z`, with `[IsAlgClosed K]` forms.
2. **Multivariate Cartesian-product vanishing**:
   over an integral domain `R` and arbitrary `σ`, `∀ k, P.degreeOf k < (S k).card` and vanishing
   on `∀ k, x k ∈ S k` force `P = 0`, yielding vanishing on squarefree/separable/algebraically
   closed split root grids and a simple-pole multivariate quotient corollary.
3. **Complex polydisk and open unit polydisk identity
**: a polynomial `P: MvPolynomial σ ℂ` vanishing on
   `{z | ∀ k, ‖z k - c k‖ < r k}` (`∀ k, 0 < r k`) or on the open unit polydisk
   `{z | ∀ k, ‖z k‖ < 1}` is identically zero.
4. **Geometric-series cofactor polynomials (
 )**: `MvPolynomial.geomCofactorPoly` and
   `MvPolynomial.geomCofactor` satisfy denominator-clearing identities, coordinatewise degree
   bounds, and root-of-unity evaluations.
5. **Sharpness and concrete witnesses**:
   non-separability over `𝔽₂[X]`, degree-equality sharpness on `{0, 1}²`, unit-polydisk
   nonvanishing, and bivariate cofactor evaluations.

## Main declarations

* `Polynomial.Separable.eval_derivative_ne_zero`, `Polynomial.nodup_roots_of_squarefree`,
  `Polynomial.card_le_natDegree_of_forall_eval_eq_zero`,
  `Polynomial.card_toFinset_roots_eq_natDegree`,
  `Polynomial.eq_zero_of_natDegree_lt_of_card_roots_eq`,
  `Polynomial.eq_zero_of_natDegree_lt_of_eval_roots_eq_zero`,
  `Polynomial.eq_of_natDegree_lt_of_eval_roots_eq`,
  `Polynomial.eq_zero_of_natDegree_lt_of_eval_div_derivative_eq_zero`,
  `Polynomial.div_eq_zero_of_natDegree_lt_of_eval_div_derivative_eq_zero`,
  `Polynomial.eq_zero_of_natDegree_lt_of_isAlgClosed_of_eval_roots_eq_zero`,
  `Polynomial.eq_zero_of_natDegree_lt_of_isAlgClosed_of_eval_div_derivative_eq_zero`,
  `Polynomial.div_eq_zero_of_natDegree_lt_of_isAlgClosed_of_eval_div_derivative_eq_zero`.
* `MvPolynomial.eq_zero_of_degreeOf_lt_card_of_eval_eq_zero`,
  `MvPolynomial.eq_of_degreeOf_lt_card_of_eval_eq`,
  `MvPolynomial.eq_zero_of_degreeOf_lt_natDegree_of_squarefree_of_eval_roots_eq_zero`,
  `MvPolynomial.eq_zero_of_degreeOf_lt_natDegree_of_separable_of_eval_roots_eq_zero`,
  `MvPolynomial.eq_zero_of_degreeOf_lt_natDegree_of_isAlgClosed_of_eval_roots_eq_zero`,
  `MvPolynomial.eq_zero_of_degreeOf_lt_natDegree_of_eval_div_prod_derivative_eq_zero`,
  `MvPolynomial.eq_zero_of_eval_eq_zero_on_polydisk`, `MvPolynomial.eq_of_eval_eq_on_polydisk`,
  `MvPolynomial.eq_zero_of_eval_eq_zero_on_unitPolydisk`,
  `MvPolynomial.eq_of_eval_eq_on_unitPolydisk`.
* `MvPolynomial.geomCofactorPoly`, `MvPolynomial.geomCofactor`,
  `MvPolynomial.geomCofactorPoly_mul_one_sub_X_pow`,
  `MvPolynomial.geomCofactor_mul_prod_one_sub_X_pow`,
  `MvPolynomial.eval_geomCofactor_mul_one_sub_pow`,
  `MvPolynomial.div_eq_eval_mul_geomCofactor_div`, `MvPolynomial.degreeOf_geomCofactor_le`,
  `MvPolynomial.degreeOf_geomCofactor_lt`, `MvPolynomial.degreeOf_geomCofactor_one_lt`,
  `MvPolynomial.eval_geomCofactor_of_forall_pow_eq_one`,
  `MvPolynomial.eval_geomCofactor_eq_prod_of_forall_pow_eq_one`,
  `MvPolynomial.eval_geomCofactor_eq_zero_of_exists_pow_ne_one`,
  `MvPolynomial.eval_geomCofactor_ne_zero_iff_of_forall_pow_eq_one`.
-/

@[expose] public section

namespace Polynomial

/-! ### Univariate root-count and simple-pole derivative vanishing -/

/-- A separable polynomial over a nontrivial commutative ring has nonzero derivative at every
root. -/
theorem Separable.eval_derivative_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {H : R[X]}
    (hH : H.Separable) {u : R} (hu : H.IsRoot u) : H.derivative.eval u ≠ 0 :=
  hH.eval₂_derivative_ne_zero (RingHom.id R) hu

/-- Over an integral domain, a squarefree polynomial has no repeated roots in `roots`. -/
theorem nodup_roots_of_squarefree {R : Type*} [CommRing R] [IsDomain R] {H : R[X]}
    (hsq : Squarefree H) : H.roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra! hgt
  have hle : Multiset.replicate 2 a ≤ H.roots :=
    Multiset.le_iff_count.mpr fun x ↦ by
      by_cases hx : x = a
      · rw [hx, Multiset.count_replicate_self]
        exact Nat.succ_le_of_lt hgt
      · simp [hx]
  have hdvd : (X - C a) * (X - C a) ∣ H := by
    have hmul := (Multiset.prod_X_sub_C_dvd_iff_le_roots hsq.ne_zero _).mpr hle
    simpa [Multiset.replicate_succ] using hmul
  exact not_isUnit_X_sub_C a (hsq (X - C a) hdvd)

/-- Over an integral domain, a nonzero polynomial `P` vanishes on at most `P.natDegree` distinct
elements of any finite set `S`. -/
theorem card_le_natDegree_of_forall_eval_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {P : R[X]} (hP : P ≠ 0) {S : Finset R} (hS : ∀ u ∈ S, P.eval u = 0) :
    S.card ≤ P.natDegree := by
  classical
  have hsub : S ⊆ P.roots.toFinset := fun u hu ↦
    Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (hS u hu))
  exact ((Finset.card_le_card hsub).trans P.roots.toFinset_card_le).trans P.card_roots'

/-- A polynomial over an integral domain that splits with no repeated roots has `H.natDegree`
distinct roots in `R`. -/
theorem card_toFinset_roots_eq_natDegree {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {H : R[X]} (hsplit : H.Splits) (hnodup : H.roots.Nodup) :
    H.roots.toFinset.card = H.natDegree := by
  rw [Multiset.toFinset_card_of_nodup hnodup, hsplit.natDegree_eq_card_roots]

/-- Over an integral domain, if `H` has as many roots in `R` as its degree without multiplicity,
and `P` has strictly smaller degree and vanishes at every root of `H`, then `P = 0`. -/
theorem eq_zero_of_natDegree_lt_of_card_roots_eq {R : Type*} [CommRing R] [IsDomain R]
    {P H : R[X]} (hcard : H.roots.card = H.natDegree) (hnodup : H.roots.Nodup)
    (hdeg : P.natDegree < H.natDegree) (heval : ∀ u : R, H.IsRoot u → P.eval u = 0) :
    P = 0 := by
  classical
  have hlt : P.natDegree < H.roots.toFinset.card := by
    rwa [Multiset.toFinset_card_of_nodup hnodup, hcard]
  exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P H.roots.toFinset
    (fun u hu ↦ heval u (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hu))) hlt

/-- Over an integral domain, if `H` splits and is squarefree, and `P` satisfies
`P.natDegree < H.natDegree` and vanishes at every root of `H`, then `P = 0`. -/
theorem eq_zero_of_natDegree_lt_of_eval_roots_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {P H : R[X]} (hsplit : H.Splits) (hsq : Squarefree H)
    (hdeg : P.natDegree < H.natDegree) (heval : ∀ u : R, H.IsRoot u → P.eval u = 0) :
    P = 0 :=
  eq_zero_of_natDegree_lt_of_card_roots_eq hsplit.natDegree_eq_card_roots.symm
    (nodup_roots_of_squarefree hsq) hdeg heval

/-- Over an integral domain, if `H` splits and is squarefree, and `P, Q` have degree strictly less
than `H.natDegree` and agree on every root of `H`, then `P = Q`. -/
theorem eq_of_natDegree_lt_of_eval_roots_eq {R : Type*} [CommRing R] [IsDomain R]
    {P Q H : R[X]} (hsplit : H.Splits) (hsq : Squarefree H)
    (hdegP : P.natDegree < H.natDegree) (hdegQ : Q.natDegree < H.natDegree)
    (heval : ∀ u : R, H.IsRoot u → P.eval u = Q.eval u) : P = Q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_of_eval_roots_eq_zero hsplit hsq
    ((natDegree_sub_le P Q).trans_lt (max_lt hdegP hdegQ)) fun u hu ↦ ?_
  rw [eval_sub, sub_eq_zero, heval u hu]

/-- Over a field, if `H` is separable and splits, `P.natDegree < H.natDegree`, and
`P.eval u / H.derivative.eval u = 0` at every root `u` of `H`, then `P = 0`. The denominator
`H.derivative.eval u` is explicitly guarded nonzero via `Separable.eval_derivative_ne_zero`. -/
theorem eq_zero_of_natDegree_lt_of_eval_div_derivative_eq_zero {K : Type*} [Field K]
    {P H : K[X]} (hsep : H.Separable) (hsplit : H.Splits) (hdeg : P.natDegree < H.natDegree)
    (hdiv : ∀ u : K, H.IsRoot u → P.eval u / H.derivative.eval u = 0) : P = 0 := by
  refine eq_zero_of_natDegree_lt_of_eval_roots_eq_zero hsplit hsep.squarefree hdeg fun u hu ↦ ?_
  have hder : H.derivative.eval u ≠ 0 := hsep.eval_derivative_ne_zero hu
  exact (div_eq_zero_iff.mp (hdiv u hu)).resolve_right hder

/-- Over a field, under the hypotheses of `eq_zero_of_natDegree_lt_of_eval_div_derivative_eq_zero`,
the rational quotient `P.eval z / H.eval z` vanishes at every `z : K`. -/
theorem div_eq_zero_of_natDegree_lt_of_eval_div_derivative_eq_zero {K : Type*} [Field K]
    {P H : K[X]} (hsep : H.Separable) (hsplit : H.Splits) (hdeg : P.natDegree < H.natDegree)
    (hdiv : ∀ u : K, H.IsRoot u → P.eval u / H.derivative.eval u = 0) (z : K) :
    P.eval z / H.eval z = 0 := by
  rw [eq_zero_of_natDegree_lt_of_eval_div_derivative_eq_zero hsep hsplit hdeg hdiv, eval_zero,
    zero_div]

/-- Over an algebraically closed field, if `H` is squarefree, `P.natDegree < H.natDegree`, and
`P` vanishes at every root of `H`, then `P = 0`. -/
theorem eq_zero_of_natDegree_lt_of_isAlgClosed_of_eval_roots_eq_zero {K : Type*} [Field K]
    [IsAlgClosed K] {P H : K[X]} (hsq : Squarefree H) (hdeg : P.natDegree < H.natDegree)
    (heval : ∀ u : K, H.IsRoot u → P.eval u = 0) : P = 0 :=
  eq_zero_of_natDegree_lt_of_eval_roots_eq_zero (IsAlgClosed.splits H) hsq hdeg heval

/-- Over an algebraically closed field, if `H` is squarefree, `P.natDegree < H.natDegree`, and
`P.eval u / H.derivative.eval u = 0` at every root `u` of `H`, then `P = 0`. -/
theorem eq_zero_of_natDegree_lt_of_isAlgClosed_of_eval_div_derivative_eq_zero {K : Type*} [Field K]
    [IsAlgClosed K] {P H : K[X]} (hsq : Squarefree H) (hdeg : P.natDegree < H.natDegree)
    (hdiv : ∀ u : K, H.IsRoot u → P.eval u / H.derivative.eval u = 0) : P = 0 :=
  eq_zero_of_natDegree_lt_of_eval_div_derivative_eq_zero
    (PerfectField.separable_iff_squarefree.mpr hsq) (IsAlgClosed.splits H) hdeg hdiv

/-- Over an algebraically closed field, if `H` is squarefree, `P.natDegree < H.natDegree`, and
`P.eval u / H.derivative.eval u = 0` at every root `u` of `H`, then `P.eval z / H.eval z = 0` for
every `z : K`. -/
theorem div_eq_zero_of_natDegree_lt_of_isAlgClosed_of_eval_div_derivative_eq_zero {K : Type*}
    [Field K] [IsAlgClosed K] {P H : K[X]} (hsq : Squarefree H) (hdeg : P.natDegree < H.natDegree)
    (hdiv : ∀ u : K, H.IsRoot u → P.eval u / H.derivative.eval u = 0) (z : K) :
    P.eval z / H.eval z = 0 := by
  rw [eq_zero_of_natDegree_lt_of_isAlgClosed_of_eval_div_derivative_eq_zero hsq hdeg hdiv,
    eval_zero, zero_div]

end Polynomial

namespace MvPolynomial

open Finset

/-! ### Multivariate Cartesian-product and squarefree product-grid vanishing -/

private lemma degreeOf_neg_le {R σ : Type*} [CommRing R] (P : MvPolynomial σ R) (k : σ) :
    (-P).degreeOf k ≤ P.degreeOf k := by
  have hneg : (-P : MvPolynomial σ R) = C (-1) * P := by simp
  rw [hneg]
  exact degreeOf_C_mul_le P k (-1)

private lemma eq_zero_fin_of_degreeOf_lt_card {R : Type*} [CommRing R] [IsDomain R] :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) R} {S : Fin n → Finset R},
      (∀ k, P.degreeOf k < (S k).card) →
      (∀ x : Fin n → R, (∀ k, x k ∈ S k) → P.eval x = 0) → P = 0
  | 0, P, _, _, heval => by
    have hc : P.coeff 0 = 0 := by
      have h0 := heval Fin.elim0 fun k ↦ Fin.elim0 k
      rw [P.eq_C_of_isEmpty, eval_C] at h0
      exact h0
    rw [P.eq_C_of_isEmpty, hc, map_zero]
  | n + 1, P, S, hdeg, heval => by
    let Q : Polynomial (MvPolynomial (Fin n) R) := finSuccEquiv R n P
    suffices hQ : ∀ j : ℕ, Q.coeff j = 0 from
      (finSuccEquiv R n).injective (AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ by
        simpa [Q] using hQ j))
    have hcoeff_deg (j : ℕ) (i : Fin n) : (Q.coeff j).degreeOf i ≤ P.degreeOf i.succ := by
      refine degreeOf_le_iff.mpr fun m hm ↦ ?_
      have hm' : m.cons j ∈ P.support := mem_support_coeff_finSuccEquiv.mp hm
      simpa using monomial_le_degreeOf i.succ hm'
    have hcoeff_eval (x' : Fin n → R) (hx' : ∀ i, x' i ∈ S i.succ) (j : ℕ) :
        (Q.coeff j).eval x' = 0 := by
      let q : Polynomial R := Q.map (eval x')
      have hq_deg : q.natDegree < (S 0).card :=
        Polynomial.natDegree_map_le.trans_lt (by simpa [Q, natDegree_finSuccEquiv] using hdeg 0)
      have hq_eval : ∀ a ∈ S 0, q.eval a = 0 := fun a ha ↦ by
        rw [← eval_eq_eval_mv_eval']
        exact heval (Fin.cons a x') (Fin.cases ha hx')
      have hq0 : q = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q (S 0)
        hq_eval hq_deg
      simpa [q] using congrArg (fun r : Polynomial R ↦ r.coeff j) hq0
    intro j
    exact eq_zero_fin_of_degreeOf_lt_card (S := fun i ↦ S i.succ)
      (fun i ↦ (hcoeff_deg j i).trans_lt (hdeg i.succ))
      (fun x' hx' ↦ hcoeff_eval x' hx' j)

/-- **Multivariate Cartesian-product vanishing**: over an integral domain `R` and arbitrary
variable index type `σ`, if `P.degreeOf k < (S k).card` for every `k` and `P.eval x = 0` on the
entire product grid `∀ k, x k ∈ S k`, then `P = 0`. -/
theorem eq_zero_of_degreeOf_lt_card_of_eval_eq_zero {R σ : Type*} [CommRing R] [IsDomain R]
    {P : MvPolynomial σ R} {S : σ → Finset R} (hdeg : ∀ k, P.degreeOf k < (S k).card)
    (heval : ∀ x : σ → R, (∀ k, x k ∈ S k) → P.eval x = 0) : P = 0 := by
  classical
  have hne : ∀ k : σ, (S k).Nonempty := fun k ↦
    Finset.card_pos.mp ((Nat.zero_le _).trans_lt (hdeg k))
  let g : σ → R := fun k ↦ Classical.choose (hne k)
  have hg : ∀ k, g k ∈ S k := fun k ↦ Classical.choose_spec (hne k)
  obtain ⟨n, f, hf, q, rfl⟩ := P.exists_fin_rename
  have hq_deg : ∀ i : Fin n, q.degreeOf i < (S (f i)).card := fun i ↦ by
    simpa [degreeOf_rename_of_injective hf i] using hdeg (f i)
  have hq_eval : ∀ y : Fin n → R, (∀ i, y i ∈ S (f i)) → q.eval y = 0 := fun y hy ↦ by
    let x : σ → R := Function.extend f y g
    have hx_mem : ∀ k : σ, x k ∈ S k := fun k ↦ by
      by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        simpa [x, hf.extend_apply] using hy i
      · rw [show x k = g k from Function.extend_apply' _ _ _ hk]
        exact hg k
    have hxy : x ∘ f = y := funext fun i ↦ hf.extend_apply y g i
    calc
      q.eval y = q.eval (x ∘ f) := by rw [hxy]
      _ = (rename f q).eval x := (eval_rename f x q).symm
      _ = 0 := heval x hx_mem
  rw [eq_zero_fin_of_degreeOf_lt_card hq_deg hq_eval, map_zero]

/-- Two multivariate polynomials over an integral domain whose coordinatewise degrees are strictly
below `(S k).card` and that agree on the product grid `∀ k, x k ∈ S k` are equal. -/
theorem eq_of_degreeOf_lt_card_of_eval_eq {R σ : Type*} [CommRing R] [IsDomain R]
    {P Q : MvPolynomial σ R} {S : σ → Finset R}
    (hdegP : ∀ k, P.degreeOf k < (S k).card) (hdegQ : ∀ k, Q.degreeOf k < (S k).card)
    (heval : ∀ x : σ → R, (∀ k, x k ∈ S k) → P.eval x = Q.eval x) : P = Q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_degreeOf_lt_card_of_eval_eq_zero (S := S) (fun k ↦ ?_) fun x hx ↦ ?_
  · rw [sub_eq_add_neg]
    exact (degreeOf_add_le k P (-Q)).trans_lt
      (max_lt (hdegP k) ((degreeOf_neg_le Q k).trans_lt (hdegQ k)))
  · rw [map_sub, sub_eq_zero, heval x hx]

/-- Over an integral domain `R`, if each `H k : R[X]` splits and is squarefree, `P` satisfies
`P.degreeOf k < (H k).natDegree` for every `k`, and `P` vanishes at every product root tuple
`u : σ → R` with `(H k).IsRoot (u k)`, then `P = 0`. -/
theorem eq_zero_of_degreeOf_lt_natDegree_of_squarefree_of_eval_roots_eq_zero
    {R σ : Type*} [CommRing R] [IsDomain R] {P : MvPolynomial σ R} {H : σ → Polynomial R}
    (hsplit : ∀ k, (H k).Splits) (hsq : ∀ k, Squarefree (H k))
    (hdeg : ∀ k, P.degreeOf k < (H k).natDegree)
    (heval : ∀ u : σ → R, (∀ k, (H k).IsRoot (u k)) → P.eval u = 0) : P = 0 := by
  classical
  refine eq_zero_of_degreeOf_lt_card_of_eval_eq_zero
    (S := fun k ↦ (H k).roots.toFinset) (fun k ↦ ?_) fun u hu ↦ ?_
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots_of_squarefree (hsq k)),
      ← (hsplit k).natDegree_eq_card_roots]
    exact hdeg k
  · exact heval u fun k ↦
      Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp (hu k))

/-- Separable product-grid vanishing over an integral domain `R`. -/
theorem eq_zero_of_degreeOf_lt_natDegree_of_separable_of_eval_roots_eq_zero
    {R σ : Type*} [CommRing R] [IsDomain R] {P : MvPolynomial σ R} {H : σ → Polynomial R}
    (hsep : ∀ k, (H k).Separable) (hsplit : ∀ k, (H k).Splits)
    (hdeg : ∀ k, P.degreeOf k < (H k).natDegree)
    (heval : ∀ u : σ → R, (∀ k, (H k).IsRoot (u k)) → P.eval u = 0) : P = 0 :=
  eq_zero_of_degreeOf_lt_natDegree_of_squarefree_of_eval_roots_eq_zero hsplit
    (fun k ↦ (hsep k).squarefree) hdeg heval

/-- Algebraically closed product-grid vanishing: over `[Field K] [IsAlgClosed K]`, any `P`
bounded below `(H k).natDegree` in each coordinate and vanishing on the root grid of squarefree
polynomials `H k` is zero. -/
theorem eq_zero_of_degreeOf_lt_natDegree_of_isAlgClosed_of_eval_roots_eq_zero
    {K σ : Type*} [Field K] [IsAlgClosed K] {P : MvPolynomial σ K} {H : σ → Polynomial K}
    (hsq : ∀ k, Squarefree (H k)) (hdeg : ∀ k, P.degreeOf k < (H k).natDegree)
    (heval : ∀ u : σ → K, (∀ k, (H k).IsRoot (u k)) → P.eval u = 0) : P = 0 :=
  eq_zero_of_degreeOf_lt_natDegree_of_squarefree_of_eval_roots_eq_zero
    (fun k ↦ IsAlgClosed.splits (H k)) hsq hdeg heval

/-- Multivariate simple-pole quotient vanishing on a finite separable split root grid: the
product denominator `∏ k, (H k).derivative.eval (u k)` is explicitly guarded nonzero via
`Polynomial.Separable.eval_derivative_ne_zero`. -/
theorem eq_zero_of_degreeOf_lt_natDegree_of_eval_div_prod_derivative_eq_zero
    {K σ : Type*} [Field K] [Fintype σ] {P : MvPolynomial σ K} {H : σ → Polynomial K}
    (hsep : ∀ k, (H k).Separable) (hsplit : ∀ k, (H k).Splits)
    (hdeg : ∀ k, P.degreeOf k < (H k).natDegree)
    (hdiv : ∀ u : σ → K, (∀ k, (H k).IsRoot (u k)) →
      P.eval u / ∏ k : σ, (H k).derivative.eval (u k) = 0) : P = 0 := by
  refine eq_zero_of_degreeOf_lt_natDegree_of_separable_of_eval_roots_eq_zero
    hsep hsplit hdeg fun u hu ↦ ?_
  have hprod : ∏ k : σ, (H k).derivative.eval (u k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _hk ↦ (hsep k).eval_derivative_ne_zero (hu k)
  exact (div_eq_zero_iff.mp (hdiv u hu)).resolve_right hprod

/-! ### Complex polydisk and open unit polydisk identity theorems -/

/-- **Complex open polydisk identity theorem (vanishing)**: if `P : MvPolynomial σ ℂ` vanishes on
an open polydisk `{z | ∀ k, ‖z k - c k‖ < r k}` with positive radii `r k > 0`, then `P = 0`. -/
theorem eq_zero_of_eval_eq_zero_on_polydisk {σ : Type*} {P : MvPolynomial σ ℂ}
    (c : σ → ℂ) {r : σ → ℝ} (hr : ∀ k, 0 < r k)
    (h : ∀ z : σ → ℂ, (∀ k, ‖z k - c k‖ < r k) → P.eval z = 0) : P = 0 := by
  let S : σ → Finset ℂ := fun k ↦
    (Finset.range (P.degreeOf k + 1)).image fun i : ℕ ↦
      c k + ((r k * (i : ℝ) / (P.degreeOf k + 1 : ℝ) : ℝ) : ℂ)
  refine eq_zero_of_degreeOf_lt_card_of_eval_eq_zero (S := S) (fun k ↦ ?_) fun z hz ↦ ?_
  · have hinj : Function.Injective fun i : ℕ ↦
        c k + ((r k * (i : ℝ) / (P.degreeOf k + 1 : ℝ) : ℝ) : ℂ) := by
      intro i j hij
      have hre : r k * (i : ℝ) / (P.degreeOf k + 1 : ℝ) =
          r k * (j : ℝ) / (P.degreeOf k + 1 : ℝ) :=
        Complex.ofReal_injective (add_left_cancel hij)
      have hmul : r k * (i : ℝ) = r k * (j : ℝ) :=
        (div_left_inj₀ (by positivity)).mp hre
      exact Nat.cast_injective (mul_left_cancel₀ (hr k).ne' hmul)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    exact Nat.lt_succ_self _
  · refine h z fun k ↦ ?_
    obtain ⟨i, hi, hzi⟩ := Finset.mem_image.mp (hz k)
    have hrk : 0 ≤ r k := (hr k).le
    have hi_lt : (i : ℝ) < (P.degreeOf k + 1 : ℝ) := by
      exact_mod_cast Finset.mem_range.mp hi
    rw [← hzi, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith [hr k]

/-- If two polynomials `P, Q : MvPolynomial σ ℂ` agree on a nondegenerate open polydisk
`{z | ∀ k, ‖z k - c k‖ < r k}` (`∀ k, 0 < r k`), then `P = Q`. -/
theorem eq_of_eval_eq_on_polydisk {σ : Type*} {P Q : MvPolynomial σ ℂ}
    (c : σ → ℂ) {r : σ → ℝ} (hr : ∀ k, 0 < r k)
    (h : ∀ z : σ → ℂ, (∀ k, ‖z k - c k‖ < r k) → P.eval z = Q.eval z) : P = Q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_eq_zero_on_polydisk c hr fun z hz ↦ ?_
  rw [map_sub, sub_eq_zero, h z hz]

/-- **Open unit polydisk identity theorem (vanishing)**: if `P : MvPolynomial σ ℂ` vanishes for
every `z : σ → ℂ` with `∀ k, ‖z k‖ < 1`, then `P = 0`. -/
theorem eq_zero_of_eval_eq_zero_on_unitPolydisk {σ : Type*} {P : MvPolynomial σ ℂ}
    (h : ∀ z : σ → ℂ, (∀ k, ‖z k‖ < 1) → P.eval z = 0) : P = 0 :=
  eq_zero_of_eval_eq_zero_on_polydisk 0 (fun _k ↦ zero_lt_one) fun z hz ↦
    h z fun k ↦ by simpa using hz k

/-- **Open unit polydisk identity theorem (uniqueness)**: if `P.eval z = Q.eval z` for every
`z : σ → ℂ` in the open unit polydisk `{z | ∀ k, ‖z k‖ < 1}`, then `P = Q`. -/
theorem eq_of_eval_eq_on_unitPolydisk {σ : Type*} {P Q : MvPolynomial σ ℂ}
    (h : ∀ z : σ → ℂ, (∀ k, ‖z k‖ < 1) → P.eval z = Q.eval z) : P = Q :=
  eq_of_eval_eq_on_polydisk 0 (fun _k ↦ zero_lt_one) fun z hz ↦
    h z fun k ↦ by simpa using hz k

/-! ### Geometric-series cofactor polynomials -/

section GeomCofactor

/-- Univariate geometric-series cofactor polynomial `∑ i < M / m, X ^ (m * i)` over `R`. -/
noncomputable def geomCofactorPoly {R : Type*} [CommSemiring R] (m M : ℕ) : Polynomial R :=
  ∑ i ∈ Finset.range (M / m), Polynomial.X ^ (m * i)

/-- Multivariate geometric-series cofactor polynomial `∏ k, ∑ i < T k / t k, X k ^ (t k * i)`
over a finite index type `σ` (in particular `Fin d`). -/
noncomputable def geomCofactor {R σ : Type*} [CommSemiring R] [Fintype σ]
    (t T : σ → ℕ) : MvPolynomial σ R :=
  ∏ k : σ, ∑ i ∈ Finset.range (T k / t k), X k ^ (t k * i)

/-- Definitional unfolding of `MvPolynomial.geomCofactorPoly`. -/
theorem geomCofactorPoly_def {R : Type*} [CommSemiring R] (m M : ℕ) :
    geomCofactorPoly (R := R) m M = ∑ i ∈ Finset.range (M / m), Polynomial.X ^ (m * i) := rfl

/-- Definitional unfolding of `MvPolynomial.geomCofactor`. -/
theorem geomCofactor_def {R σ : Type*} [CommSemiring R] [Fintype σ] (t T : σ → ℕ) :
    geomCofactor (R := R) t T = ∏ k : σ, ∑ i ∈ Finset.range (T k / t k), X k ^ (t k * i) := rfl

/-- The univariate geometric-series cofactor polynomial vanishes when the target exponent is `0`. -/
@[simp]
theorem geomCofactorPoly_zero_right {R : Type*} [CommSemiring R] (m : ℕ) :
    geomCofactorPoly (R := R) m 0 = 0 := by
  simp [geomCofactorPoly_def]

/-- For positive `m`, the univariate geometric-series cofactor `geomCofactorPoly m m` equals `1`. -/
@[simp]
theorem geomCofactorPoly_self {R : Type*} [CommSemiring R] {m : ℕ} (hm : 0 < m) :
    geomCofactorPoly (R := R) m m = 1 := by
  simp [geomCofactorPoly_def, Nat.div_self hm]

/-- When the base exponent is `1`, `geomCofactorPoly 1 M = ∑ i ∈ Finset.range M, X ^ i`. -/
theorem geomCofactorPoly_one_left {R : Type*} [CommSemiring R] (M : ℕ) :
    geomCofactorPoly (R := R) 1 M = ∑ i ∈ Finset.range M, Polynomial.X ^ i := by
  simp [geomCofactorPoly_def]

/-- Evaluation of `MvPolynomial.geomCofactorPoly m M` at `z : R`. -/
@[simp]
theorem eval_geomCofactorPoly {R : Type*} [CommSemiring R] (m M : ℕ) (z : R) :
    (geomCofactorPoly m M).eval z = ∑ i ∈ Finset.range (M / m), (z ^ m) ^ i := by
  rw [geomCofactorPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp [pow_mul]

/-- Mapping `MvPolynomial.geomCofactorPoly m M` along any semiring homomorphism `φ : R →+* S`
yields `geomCofactorPoly m M` over `S`. -/
@[simp]
theorem map_geomCofactorPoly {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (m M : ℕ) : Polynomial.map φ (geomCofactorPoly m M) = geomCofactorPoly m M := by
  simp [geomCofactorPoly_def, Polynomial.map_sum]

/-- Factorization of `MvPolynomial.geomCofactor t T` as the coordinatewise product of univariate
cofactors `Polynomial.aeval (X k) (geomCofactorPoly (t k) (T k))`. -/
theorem geomCofactor_eq_prod_aeval {R σ : Type*} [CommSemiring R] [Fintype σ] (t T : σ → ℕ) :
    geomCofactor (R := R) t T =
      ∏ k : σ, Polynomial.aeval (X k : MvPolynomial σ R)
        (geomCofactorPoly (R := R) (t k) (T k)) := by
  simp [geomCofactor_def, geomCofactorPoly_def]

/-- When `∀ k, 0 < t k`, the multivariate geometric-series cofactor `geomCofactor t t` is `1`. -/
@[simp]
theorem geomCofactor_self {R σ : Type*} [CommSemiring R] [Fintype σ] {t : σ → ℕ}
    (ht : ∀ k, 0 < t k) : geomCofactor (R := R) t t = 1 := by
  simp [geomCofactor_eq_prod_aeval, ht]

/-- Over a nonempty finite index type `σ`, `geomCofactor t 0 = 0`. -/
@[simp]
theorem geomCofactor_zero_right {R σ : Type*} [CommSemiring R] [Fintype σ] [Nonempty σ]
    (t : σ → ℕ) : geomCofactor (R := R) t 0 = 0 := by
  obtain ⟨k₀⟩ := ‹Nonempty σ›
  rw [geomCofactor_def]
  exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp)

/-- Mapping `MvPolynomial.geomCofactor t T` along any semiring homomorphism `φ : R →+* S` yields
`geomCofactor t T` over `S`. -/
@[simp]
theorem map_geomCofactor {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Fintype σ]
    (φ : R →+* S) (t T : σ → ℕ) :
    map φ (geomCofactor t T) = geomCofactor (R := S) t T := by
  simp [geomCofactor_def]

/-- Evaluation of `MvPolynomial.geomCofactor t T` at `z : σ → R`. -/
@[simp]
theorem eval_geomCofactor {R σ : Type*} [CommSemiring R] [Fintype σ] (t T : σ → ℕ) (z : σ → R) :
    eval z (geomCofactor t T) = ∏ k : σ, ∑ i ∈ Finset.range (T k / t k), (z k ^ t k) ^ i := by
  simp [geomCofactor_def, pow_mul]

/-- Univariate polynomial clearing identity: when `m ∣ M`,
`geomCofactorPoly m M * (1 - X ^ m) = 1 - X ^ M`. -/
theorem geomCofactorPoly_mul_one_sub_X_pow {R : Type*} [CommRing R] {m M : ℕ} (hdvd : m ∣ M) :
    geomCofactorPoly (R := R) m M * (1 - Polynomial.X ^ m) = 1 - Polynomial.X ^ M := by
  have hsum :
      (∑ i ∈ Finset.range (M / m), (Polynomial.X : Polynomial R) ^ (m * i)) =
        ∑ i ∈ Finset.range (M / m), ((Polynomial.X : Polynomial R) ^ m) ^ i :=
    Finset.sum_congr rfl fun i _hi ↦ pow_mul Polynomial.X m i
  rw [geomCofactorPoly_def, hsum, geom_sum_mul_neg, ← pow_mul, Nat.mul_div_cancel' hdvd]

/-- Multivariate polynomial clearing identity: when `∀ k, t k ∣ T k`, multiplying
`geomCofactor t T` by `∏ k, (1 - X k ^ t k)` yields `∏ k, (1 - X k ^ T k)`. -/
theorem geomCofactor_mul_prod_one_sub_X_pow {R σ : Type*} [CommRing R] [Fintype σ]
    {t T : σ → ℕ} (hdvd : ∀ k, t k ∣ T k) :
    geomCofactor (R := R) t T * ∏ k : σ, (1 - X k ^ t k) = ∏ k : σ, (1 - X k ^ T k) := by
  rw [geomCofactor_eq_prod_aeval, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _hk ↦ ?_
  have hk := congrArg (Polynomial.aeval (X k : MvPolynomial σ R))
    (geomCofactorPoly_mul_one_sub_X_pow (R := R) (hdvd k))
  simpa using hk

/-- Pointwise clearing identity for `geomCofactor`: when `∀ k, t k ∣ T k`,
`eval z (P * geomCofactor t T) * ∏ k, (1 - z k ^ t k) = eval z P * ∏ k, (1 - z k ^ T k)`. -/
theorem eval_geomCofactor_mul_one_sub_pow {R σ : Type*} [CommRing R] [Fintype σ]
    (P : MvPolynomial σ R) {t T : σ → ℕ} (hdvd : ∀ k, t k ∣ T k) (z : σ → R) :
    eval z (P * geomCofactor t T) * ∏ k : σ, (1 - z k ^ t k) =
      eval z P * ∏ k : σ, (1 - z k ^ T k) := by
  have hpoly := congrArg (fun q ↦ eval z (P * q)) (geomCofactor_mul_prod_one_sub_X_pow hdvd)
  simpa [mul_assoc] using hpoly

/-- Quotient identity for `geomCofactor` over a field `K`: when `∀ k, t k ∣ T k` and
`∀ k, z k ^ T k ≠ 1`, both denominators are nonzero and
`eval z P / ∏ k, (1 - z k ^ t k) = eval z (P * geomCofactor t T) / ∏ k, (1 - z k ^ T k)`. -/
theorem div_eq_eval_mul_geomCofactor_div {K σ : Type*} [Field K] [Fintype σ]
    (P : MvPolynomial σ K) {t T : σ → ℕ} (hdvd : ∀ k, t k ∣ T k) {z : σ → K}
    (hz : ∀ k, z k ^ T k ≠ 1) :
    eval z P / ∏ k : σ, (1 - z k ^ t k) =
      eval z (P * geomCofactor t T) / ∏ k : σ, (1 - z k ^ T k) := by
  have hdenT : ∏ k : σ, (1 - z k ^ T k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _hk ↦ sub_ne_zero.mpr (Ne.symm (hz k))
  have hzt : ∀ k, z k ^ t k ≠ 1 := fun k hkt ↦ by
    obtain ⟨q, hq⟩ := hdvd k
    exact hz k (by rw [hq, pow_mul, hkt, one_pow])
  have hdent : ∏ k : σ, (1 - z k ^ t k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _hk ↦ sub_ne_zero.mpr (Ne.symm (hzt k))
  rw [div_eq_div_iff hdent hdenT]
  exact (eval_geomCofactor_mul_one_sub_pow P hdvd z).symm

/-- Univariate degree bound for `geomCofactorPoly`: when `m ∣ M`,
`(geomCofactorPoly m M).natDegree ≤ M - m`. -/
theorem natDegree_geomCofactorPoly_le {R : Type*} [CommSemiring R] {m M : ℕ} (hdvd : m ∣ M) :
    (geomCofactorPoly (R := R) m M).natDegree ≤ M - m := by
  rw [geomCofactorPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
  refine (Polynomial.natDegree_X_pow_le (m * i)).trans ?_
  have hi_lt : i + 1 ≤ M / m := Finset.mem_range.mp hi
  have hmul : m * i + m ≤ M := by
    calc
      m * i + m = m * (i + 1) := by ring
      _ ≤ m * (M / m) := Nat.mul_le_mul_left m hi_lt
      _ = M := Nat.mul_div_cancel' hdvd
  omega

/-- Coordinatewise partial degree bound for `geomCofactor`: when `t k ∣ T k`,
`(geomCofactor t T).degreeOf k ≤ T k - t k`. -/
theorem degreeOf_geomCofactor_le {R σ : Type*} [CommSemiring R] [Fintype σ]
    {t T : σ → ℕ} {k : σ} (hdvd : t k ∣ T k) :
    (geomCofactor (R := R) t T).degreeOf k ≤ T k - t k := by
  classical
  rw [geomCofactor_def]
  refine (degreeOf_prod_le k Finset.univ _).trans ?_
  have hzero (j : σ) (hj : j ≠ k) :
      (∑ i ∈ Finset.range (T j / t j), (X j : MvPolynomial σ R) ^ (t j * i)).degreeOf k = 0 :=
    Nat.eq_zero_of_le_zero <| (degreeOf_sum_le k _ _).trans <|
      Finset.sup_le fun i _hi ↦ by rw [degreeOf_X_pow_of_ne (t j * i) hj.symm]
  rw [Finset.sum_eq_single k (fun j _hj hne ↦ hzero j hne) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  refine (degreeOf_sum_le k _ _).trans (Finset.sup_le fun i hi ↦ ?_)
  have hdeg_pow : ((X k : MvPolynomial σ R) ^ (t k * i)).degreeOf k ≤ t k * i := by
    rw [X_pow_eq_monomial, degreeOf_def]
    exact (Multiset.count_le_of_le k (degrees_monomial _ _)).trans_eq (by simp)
  refine hdeg_pow.trans ?_
  have hi_lt : i + 1 ≤ T k / t k := Finset.mem_range.mp hi
  have hmul : t k * i + t k ≤ T k := by
    calc
      t k * i + t k = t k * (i + 1) := by ring
      _ ≤ t k * (T k / t k) := Nat.mul_le_mul_left (t k) hi_lt
      _ = T k := Nat.mul_div_cancel' hdvd
  omega

/-- Strict coordinatewise partial degree bound for `geomCofactor` when `t k ∣ T k` and
`0 < T k` (which forces `0 < t k`). -/
theorem degreeOf_geomCofactor_lt {R σ : Type*} [CommSemiring R] [Fintype σ]
    {t T : σ → ℕ} {k : σ} (hdvd : t k ∣ T k) (hT : 0 < T k) :
    (geomCofactor (R := R) t T).degreeOf k < T k :=
  (degreeOf_geomCofactor_le hdvd).trans_lt (Nat.sub_lt hT (Nat.pos_of_dvd_of_pos hdvd hT))

/-- Strict coordinatewise partial degree bound for `geomCofactor (fun _ ↦ 1) T` when `0 < T k`. -/
theorem degreeOf_geomCofactor_one_lt {R σ : Type*} [CommSemiring R] [Fintype σ]
    (T : σ → ℕ) {k : σ} (hT : 0 < T k) :
    (geomCofactor (R := R) (fun _j ↦ 1) T).degreeOf k < T k :=
  degreeOf_geomCofactor_lt (one_dvd _) hT

/-- Root-of-unity evaluation of `geomCofactor` over an integral domain `R`: if `t k ∣ T k` and
`z k ^ T k = 1` for every `k`, then `eval z (geomCofactor t T)` equals
`∏ k, ((T k / t k : ℕ) : R)` when `∀ k, z k ^ t k = 1`, and `0` otherwise. -/
theorem eval_geomCofactor_of_forall_pow_eq_one {R σ : Type*} [CommRing R] [IsDomain R] [Fintype σ]
    {t T : σ → ℕ} (hdvd : ∀ k, t k ∣ T k) {z : σ → R} (hz : ∀ k, z k ^ T k = 1)
    [Decidable (∀ k, z k ^ t k = 1)] :
    eval z (geomCofactor t T) =
      if ∀ k, z k ^ t k = 1 then ∏ k : σ, ((T k / t k : ℕ) : R) else 0 := by
  classical
  rw [eval_geomCofactor]
  have hfac (k : σ) :
      ∑ i ∈ Finset.range (T k / t k), (z k ^ t k) ^ i =
        if z k ^ t k = 1 then ((T k / t k : ℕ) : R) else 0 := by
    split_ifs with hk
    · simp [hk]
    · refine (TauCeti.geom_sum_eq_zero_iff_pow_eq_one hk (T k / t k)).mpr ?_
      rw [← pow_mul, Nat.mul_div_cancel' (hdvd k), hz k]
  split_ifs with h_all
  · exact Finset.prod_congr rfl fun k _hk ↦ by simp [h_all k]
  · push Not at h_all
    obtain ⟨k₀, hk₀⟩ := h_all
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hfac k₀, hk₀])

/-- If `∀ k, z k ^ t k = 1`, then `eval z (geomCofactor t T) = ∏ k, ((T k / t k : ℕ) : R)`. -/
theorem eval_geomCofactor_eq_prod_of_forall_pow_eq_one {R σ : Type*} [CommSemiring R] [Fintype σ]
    (t T : σ → ℕ) {z : σ → R} (hz : ∀ k, z k ^ t k = 1) :
    eval z (geomCofactor t T) = ∏ k : σ, ((T k / t k : ℕ) : R) := by
  rw [eval_geomCofactor]
  exact Finset.prod_congr rfl fun k _hk ↦ by simp [hz k]

/-- If `z k ^ T k = 1` for all `k` while `z k₀ ^ t k₀ ≠ 1` for some `k₀` (for instance when `z k₀`
is a primitive `T k₀`-th root of unity with `t k₀ < T k₀`), then `eval z (geomCofactor t T) = 0`. -/
theorem eval_geomCofactor_eq_zero_of_exists_pow_ne_one {R σ : Type*} [CommRing R] [IsDomain R]
    [Fintype σ] {t T : σ → ℕ} (hdvd : ∀ k, t k ∣ T k) {z : σ → R}
    (hz : ∀ k, z k ^ T k = 1) (hne : ∃ k, z k ^ t k ≠ 1) :
    eval z (geomCofactor t T) = 0 := by
  classical
  rw [eval_geomCofactor_of_forall_pow_eq_one hdvd hz]
  split_ifs with h_all
  · obtain ⟨k, hk⟩ := hne
    exact absurd (h_all k) hk
  · rfl

/-- Over an additively torsion-free integral domain `R` with `t k ∣ T k` and `0 < T k` (which
forces `0 < t k`), a root-of-unity point `z` with `∀ k, z k ^ T k = 1` gives nonzero cofactor
evaluation if and only if `∀ k, z k ^ t k = 1`. -/
theorem eval_geomCofactor_ne_zero_iff_of_forall_pow_eq_one {R σ : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Fintype σ] {t T : σ → ℕ} (hdvd : ∀ k, t k ∣ T k) (hT : ∀ k, 0 < T k)
    {z : σ → R} (hz : ∀ k, z k ^ T k = 1) :
    eval z (geomCofactor t T) ≠ 0 ↔ ∀ k, z k ^ t k = 1 := by
  classical
  rw [eval_geomCofactor_of_forall_pow_eq_one hdvd hz]
  split_ifs with hall
  · refine iff_of_true (Finset.prod_ne_zero_iff.mpr fun k _hk ↦ ?_) hall
    have ht : 0 < t k := Nat.pos_of_dvd_of_pos (hdvd k) (hT k)
    exact Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (hT k) (hdvd k)) ht).ne'
  · exact iff_of_false (not_not.mpr rfl) hall

end GeomCofactor

/-! ### Sharpness and concrete witnesses -/

end MvPolynomial

namespace Polynomial

/-- **Separability sharpness over `𝔽₂[X]`**: over `ZMod 2`, `H = X ^ 2 + 1 = (X - 1) ^ 2` splits
and `P = X + 1` has `P.natDegree = 1 < 2 = H.natDegree` and vanishes at every root of `H`, yet
`P ≠ 0` because `H` is neither squarefree nor separable. -/
theorem exists_splits_natDegree_lt_eval_roots_eq_zero_ne_zero :
    ∃ (K : Type) (_ : Field K) (P H : K[X]),
      H.Splits ∧ ¬ Squarefree H ∧ ¬ H.Separable ∧
        P.natDegree < H.natDegree ∧ (∀ u : K, H.IsRoot u → P.eval u = 0) ∧ P ≠ 0 := by
  have htwoC : (C (2 : ZMod 2) : (ZMod 2)[X]) = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  have htwo : (2 : (ZMod 2)[X]) = 0 := by rw [← C_ofNat, htwoC]
  have hfac_eq : (X ^ 2 + 1 : (ZMod 2)[X]) = (X - C (1 : ZMod 2)) ^ 2 := by
    calc
      (X ^ 2 + 1 : (ZMod 2)[X]) = X ^ 2 - 2 * X + 1 := by rw [htwo, zero_mul, sub_zero]
      _ = (X - C (1 : ZMod 2)) ^ 2 := by rw [C_1]; ring
  refine ⟨ZMod 2, inferInstance, X + 1, X ^ 2 + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfac_eq]
    exact (Splits.X_sub_C (1 : ZMod 2)).pow 2
  · intro hsq
    exact not_isUnit_X_sub_C (1 : ZMod 2)
      (hsq (X - C 1) ⟨1, by rw [hfac_eq, sq, mul_one]⟩)
  · intro hsep
    have hder := hsep.eval_derivative_ne_zero (u := (1 : ZMod 2))
      (by rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]; decide)
    have hderiv : (X ^ 2 + 1 : (ZMod 2)[X]).derivative = 0 := by
      rw [derivative_add, derivative_pow, derivative_X, derivative_one]
      simp [htwoC]
    rw [hderiv, eval_zero] at hder
    exact hder rfl
  · compute_degree!
  · intro u hu
    rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hu
    rw [eval_add, eval_X, eval_one]
    revert u hu
    decide
  · intro h0
    have hc := congrArg (eval (0 : ZMod 2)) h0
    simp at hc

/-- **Degree sharpness witness**: over `ℚ`, `H = X ^ 2 - X` splits and is squarefree, and
`P = X ^ 2 - X` satisfies `P.natDegree = H.natDegree` and vanishes at all roots of `H`, while
`P ≠ 0`. -/
theorem natDegree_eq_splits_squarefree_ne_zero_witness :
    let H : ℚ[X] := X ^ 2 - X
    H.Splits ∧ Squarefree H ∧ H.natDegree = 2 ∧
      (∀ u : ℚ, H.IsRoot u → H.eval u = 0) ∧ H ≠ 0 := by
  intro H
  have hfac : H = X * (X - C 1) := by dsimp [H]; rw [C_1]; ring
  have hsep : H.Separable := by
    rw [hfac]
    exact separable_X.mul (separable_X_sub_C (x := (1 : ℚ))) ⟨1, -1, by rw [C_1]; ring⟩
  refine ⟨by rw [hfac]; exact Splits.X.mul (Splits.X_sub_C 1), hsep.squarefree,
    by dsimp [H]; compute_degree!, fun u hu ↦ hu, fun h0 ↦ ?_⟩
  have h2 := congrArg (eval (2 : ℚ)) h0
  dsimp [H] at h2
  norm_num at h2

end Polynomial

namespace MvPolynomial

/-- **Bivariate product-grid sharpness witness**: over `ℤ` on `Fin 2`, `P = X 0 * (X 0 - 1)`
vanishes on `{0, 1} × {0, 1}`, has `P.degreeOf 1 = 0 < 2`, and attains the boundary equality
`P.degreeOf 0 = 2 = ({0, 1} : Finset ℤ).card`, yet `P ≠ 0`. -/
theorem degreeOf_eq_card_grid_ne_zero_witness :
    let P : MvPolynomial (Fin 2) ℤ := X 0 * (X 0 - 1)
    let S : Fin 2 → Finset ℤ := fun _k ↦ {0, 1}
    P.degreeOf 0 = (S 0).card ∧ P.degreeOf 1 < (S 1).card ∧
      (∀ x : Fin 2 → ℤ, (∀ k, x k ∈ S k) → P.eval x = 0) ∧ P ≠ 0 := by
  intro P S
  have hP0 : P = X 0 ^ 2 - X 0 := by dsimp [P]; ring
  have hneg : (-X 0 : MvPolynomial (Fin 2) ℤ).degreeOf 0 <
      ((X 0 : MvPolynomial (Fin 2) ℤ) ^ 2).degreeOf 0 :=
    (degreeOf_neg_le (X 0) 0).trans_lt (by simp)
  have hdeg0 : P.degreeOf 0 = (S 0).card := by
    rw [hP0, sub_eq_add_neg, degreeOf_add_eq_of_degreeOf_lt hneg, degreeOf_X_self_pow]; decide
  have hdeg1 : P.degreeOf 1 < (S 1).card := by
    have hsub : (X 0 - 1 : MvPolynomial (Fin 2) ℤ).degreeOf 1 = 0 :=
      Nat.eq_zero_of_le_zero <| (sub_eq_add_neg (X 0 : MvPolynomial (Fin 2) ℤ) 1 ▸
        degreeOf_add_le 1 (X 0) (-1)).trans <| by
        have hm1 : (-1 : MvPolynomial (Fin 2) ℤ).degreeOf 1 = 0 :=
          Nat.eq_zero_of_le_zero <| (degreeOf_neg_le 1 1).trans (by simp)
        simp [degreeOf_X_of_ne (by decide : (1 : Fin 2) ≠ 0), hm1]
    have h0 : P.degreeOf 1 = 0 :=
      Nat.eq_zero_of_le_zero <| (degreeOf_mul_le 1 (X 0) (X 0 - 1)).trans <| by
        rw [degreeOf_X_of_ne (by decide : (1 : Fin 2) ≠ 0), hsub]
    rw [h0]; decide
  refine ⟨hdeg0, hdeg1, fun x hx ↦ ?_, fun h0 ↦ ?_⟩
  · have hx0 := hx 0
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx0
    rcases hx0 with h | h <;> simp [P, h]
  · have h2 := congrArg (eval ![2, 0]) h0
    simp only [P, map_mul, map_sub, map_one, eval_X, Matrix.cons_val_zero, map_zero] at h2
    norm_num at h2

/-- **Unit-polydisk nonvanishing witness**: over `ℂ` on `Fin 2`, `P = X 0 * X 1 - X 0` is nonzero
and is witnessed nonzero inside the open unit polydisk at `![((2⁻¹ : ℝ) : ℂ), 0]`. -/
theorem unitPolydisk_nonvanishing_fin_two_witness :
    let P : MvPolynomial (Fin 2) ℂ := X 0 * X 1 - X 0
    let z : Fin 2 → ℂ := ![((2⁻¹ : ℝ) : ℂ), 0]
    (∀ k, ‖z k‖ < 1) ∧ P.eval z ≠ 0 ∧ P ≠ 0 := by
  intro P z
  have hnorm : ∀ k, ‖z k‖ < 1 := fun k ↦ by
    fin_cases k
    · change ‖((2⁻¹ : ℝ) : ℂ)‖ < 1
      rw [Complex.norm_real, Real.norm_eq_abs]
      norm_num
    · simp [z]
  have heval : P.eval z ≠ 0 := by
    simp only [P, z, map_sub, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hnorm, heval, fun h0 ↦ heval (by rw [h0, map_zero])⟩

/-- **Bivariate geometric-cofactor positive and zero witnesses**: on `Fin 2` over `ℚ` with
`t = ![1, 2]` and `T = ![2, 4]`, `geomCofactor t T` satisfies coordinate degree bounds `≤ 1` and
`≤ 2`, evaluates to `4 ≠ 0` at `![1, -1]`, evaluates to `0` at `![-1, 1]`, and clears denominators
at `![2, 3]`. -/
theorem geomCofactor_fin_two_eval_witness :
    let t : Fin 2 → ℕ := ![1, 2]
    let T : Fin 2 → ℕ := ![2, 4]
    let G : MvPolynomial (Fin 2) ℚ := geomCofactor t T
    G.degreeOf 0 ≤ 1 ∧ G.degreeOf 1 ≤ 2 ∧
      eval ![1, -1] G = 4 ∧ eval ![-1, 1] G = 0 ∧
      eval ![2, 3] (X 0) / ∏ k : Fin 2, (1 - (![2, 3] : Fin 2 → ℚ) k ^ t k) =
        eval ![2, 3] (X 0 * G) / ∏ k : Fin 2, (1 - (![2, 3] : Fin 2 → ℚ) k ^ T k) := by
  intro t T G
  have hdvd : ∀ k, t k ∣ T k := fun k ↦ by fin_cases k <;> decide
  refine ⟨degreeOf_geomCofactor_le (hdvd 0), degreeOf_geomCofactor_le (hdvd 1), ?_, ?_, ?_⟩
  · rw [eval_geomCofactor_eq_prod_of_forall_pow_eq_one t T
      (fun k ↦ by fin_cases k <;> norm_num [t])]
    simp only [Fin.prod_univ_two, t, T, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · exact eval_geomCofactor_eq_zero_of_exists_pow_ne_one hdvd
      (fun k ↦ by fin_cases k <;> norm_num [T]) ⟨0, by norm_num [t]⟩
  · exact div_eq_eval_mul_geomCofactor_div (X 0) hdvd (fun k ↦ by fin_cases k <;> norm_num [T])

end MvPolynomial
