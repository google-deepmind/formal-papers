module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Analysis.Polynomial.SymmetricPower

/-!
# Ordered Roots of Monic Complex Polynomials and Monodromy Obstructions

This module develops the theory of monic polynomials parameterized by their lower coefficients,
order-statistic stability for finite real tuples, continuous ordered root moduli and real parts
over $\mathbb{C}$, odd-degree real-coefficient root realization, and the topological monodromy
obstruction to global continuous complex root selection in degree $n \ge 2$:

1. **Coefficient-parameterized monic polynomials (`Polynomial.monicCoeffPoly`)**:
   the monic degree-$n$ polynomial $X^n + \sum_{i=0}^{n-1} a_i X^i$ attached to a coefficient tuple
   $a : \mathrm{Fin}\, n \to K$, its degree, coefficients, evaluation, ring-homomorphism
   functoriality, and full root factorization over algebraically closed fields.
2. **Order-statistic stability (`Tuple.sortedFun`)**:
   the nondecreasing rearrangement $v \circ \mathrm{sort}(v)$ of a finite tuple into a linear
   order, its permutation invariance, order monotonicity, and sharp $\ell^\infty$ perturbation
   bounds (`Tuple.abs_sortedFun_sub_sortedFun_lt` and `Tuple.abs_sortedFun_sub_sortedFun_le`).
3. **Continuous ordered root moduli and real parts**:
   `Complex.orderedRootModulus` and `Complex.orderedRootRe`, proved independent of the choice of
   root enumeration, monotone in the rank index, realized by actual roots, and globally continuous
   in the coefficient tuple via `Sym.eventually_exists_ofFn_eq_coeffEquiv_symm` and order-statistic
   perturbation stability.
4. **Odd-degree real-coefficient root realization**:
   `Complex.exists_isRoot_orderedRootRe_of_odd` and
   `Complex.prod_eval_orderedRootRe_eq_zero_of_odd`, showing that for odd $n$ and real
   coefficients $a : \mathrm{Fin}\, n \to \mathbb{R}$, at least one ordered root real part is a
   real root of `Polynomial.monicCoeffPoly a`.
5. **Monodromy obstruction and explicit witnesses**:
   degree-$1$ global continuous root selection (`Complex.exists_continuous_rootSelector_one`), the
   monodromy obstruction refuting global continuous complex root selection for all $n \ge 2$
   (`Complex.not_exists_continuous_rootSelector`), and concrete evaluations in degrees $1$ and $2$.

## Main declarations

* `Polynomial.monicCoeffPoly`, `Polynomial.monicCoeffPoly_monic`,
  `Polynomial.natDegree_monicCoeffPoly`, `Polynomial.card_roots_monicCoeffPoly`,
  `Polynomial.monicCoeffPoly_eq_prod_roots`: monic polynomials parameterized by lower coefficients
  and their root factorization.
* `Tuple.sortedFun`, `Tuple.monotone_sortedFun`, `Tuple.sortedFun_comp_equiv`,
  `Tuple.abs_sortedFun_sub_sortedFun_lt`, `Tuple.abs_sortedFun_sub_sortedFun_le`:
  permutation-invariant sorting and sharp perturbation bounds for order statistics.
* `Complex.orderedRootModulus`, `Complex.orderedRootRe`,
  `Complex.continuous_orderedRootModulus`, `Complex.continuous_orderedRootRe`:
  continuous ordered root moduli and real parts of monic complex polynomials.
* `Complex.exists_isRoot_orderedRootRe_of_odd`,
  `Complex.prod_eval_orderedRootRe_eq_zero_of_odd`: odd-degree real-coefficient root realization.
* `Complex.exists_continuous_rootSelector_one`,
  `Complex.not_exists_continuous_rootSelector`: degree-$1$ positive witness and monodromy
  obstruction for $n \ge 2$.
-/

public section

namespace Polynomial

section MonicCoeffPoly

variable {K : Type*} [CommSemiring K] {n : ℕ}

/-- The monic polynomial of degree `n` with prescribed lower coefficients `a : Fin n → K`,
given by `X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)`. -/
noncomputable def monicCoeffPoly (a : Fin n → K) : K[X] :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

theorem monicCoeffPoly_def (a : Fin n → K) :
    monicCoeffPoly a = X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ) := by
  rfl

/-- `Polynomial.monicCoeffPoly a` is monic. -/
@[simp]
theorem monicCoeffPoly_monic (a : Fin n → K) : (monicCoeffPoly a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

/-- Over a nontrivial commutative semiring, `Polynomial.monicCoeffPoly a` is nonzero. -/
@[simp]
theorem monicCoeffPoly_ne_zero [Nontrivial K] (a : Fin n → K) : monicCoeffPoly a ≠ 0 :=
  (monicCoeffPoly_monic a).ne_zero

/-- Over a nontrivial commutative semiring, `Polynomial.monicCoeffPoly a` has natural degree `n`. -/
@[simp]
theorem natDegree_monicCoeffPoly [Nontrivial K] (a : Fin n → K) :
    (monicCoeffPoly a).natDegree = n := by
  have hlt : degree (∑ i : Fin n, C (a i) * X ^ (i : ℕ)) < degree (X ^ n : K[X]) := by
    rw [degree_X_pow]
    exact degree_sum_fin_lt a
  rw [monicCoeffPoly_def, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

/-- Over a nontrivial commutative semiring, `Polynomial.monicCoeffPoly a` has degree `n`. -/
@[simp]
theorem degree_monicCoeffPoly [Nontrivial K] (a : Fin n → K) :
    (monicCoeffPoly a).degree = n := by
  rw [degree_eq_natDegree (monicCoeffPoly_ne_zero a), natDegree_monicCoeffPoly]

/-- For `k < n`, the `k`-th coefficient of `Polynomial.monicCoeffPoly a` is `a ⟨k, hk⟩`. -/
@[simp]
theorem coeff_monicCoeffPoly_of_lt (a : Fin n → K) {k : ℕ} (hk : k < n) :
    (monicCoeffPoly a).coeff k = a ⟨k, hk⟩ := by
  rw [monicCoeffPoly_def, coeff_add, coeff_X_pow]
  simp only [hk.ne, ↓reduceIte, zero_add]
  rw [← lcoeff_apply, map_sum, Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
  · simp
  · intro i _ hi
    have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
    simp [hne.symm]
  · intro h
    exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin n)) h

/-- The `n`-th coefficient of `Polynomial.monicCoeffPoly a` is `1`. -/
@[simp]
theorem coeff_monicCoeffPoly_self (a : Fin n → K) :
    (monicCoeffPoly a).coeff n = 1 := by
  rw [monicCoeffPoly_def, coeff_add, coeff_X_pow]
  simp only [↓reduceIte]
  rw [← lcoeff_apply, map_sum]
  have hsum : (∑ i : Fin n, lcoeff K n (C (a i) * X ^ (i : ℕ))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [i.isLt.ne']
  rw [hsum, add_zero]

/-- Evaluation formula for `Polynomial.monicCoeffPoly a`. -/
@[simp]
theorem eval_monicCoeffPoly (a : Fin n → K) (x : K) :
    (monicCoeffPoly a).eval x = x ^ n + ∑ i : Fin n, a i * x ^ (i : ℕ) := by
  simp [monicCoeffPoly_def, eval_finsetSum]

/-- Mapping coefficients along a ring homomorphism commutes with `Polynomial.monicCoeffPoly`. -/
@[simp]
theorem map_monicCoeffPoly {L : Type*} [CommSemiring L] (φ : K →+* L) (a : Fin n → K) :
    (monicCoeffPoly a).map φ = monicCoeffPoly (fun i ↦ φ (a i)) := by
  simp [monicCoeffPoly_def, Polynomial.map_sum]

/-- Bridge to `TauCeti.Polynomial.monicOfCoeff` over any nontrivial commutative semiring. -/
private theorem monicCoeffPoly_eq_monicOfCoeff [Nontrivial K] (a : Fin n → K) :
    monicCoeffPoly a = TauCeti.Polynomial.monicOfCoeff a := by
  have h := TauCeti.Polynomial.monicOfCoeff_coeff (monicCoeffPoly_monic a)
    (natDegree_monicCoeffPoly a)
  rw [← h]
  congr 1
  ext i
  exact coeff_monicCoeffPoly_of_lt a i.isLt

end MonicCoeffPoly

section AlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}

/-- Over an algebraically closed field, `Polynomial.monicCoeffPoly a` has exactly `n` roots counted
with multiplicity. -/
@[simp]
theorem card_roots_monicCoeffPoly (a : Fin n → K) : (monicCoeffPoly a).roots.card = n :=
  (splits_iff_card_roots.mp (IsAlgClosed.splits (monicCoeffPoly a))).trans
    (natDegree_monicCoeffPoly a)

/-- Over an algebraically closed field, `Polynomial.monicCoeffPoly a` factors as the product of
linear factors over its root multiset. -/
theorem monicCoeffPoly_eq_prod_roots (a : Fin n → K) :
    monicCoeffPoly a = ((monicCoeffPoly a).roots.map fun z ↦ X - C z).prod := by
  have hcard : (monicCoeffPoly a).roots.card = (monicCoeffPoly a).natDegree := by
    rw [card_roots_monicCoeffPoly, natDegree_monicCoeffPoly]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monicCoeffPoly_monic a) hcard).symm

/-- Over an algebraically closed field, the root multiset of `Polynomial.monicCoeffPoly a` admits
an ordered enumeration `r : Fin n → K`. -/
theorem exists_ofFn_eq_roots_monicCoeffPoly (a : Fin n → K) :
    ∃ r : Fin n → K, Multiset.ofList (List.ofFn r) = (monicCoeffPoly a).roots := by
  obtain ⟨r, hr⟩ := Sym.ofFn_surjective ((Sym.coeffEquiv K n).symm a)
  refine ⟨r, ?_⟩
  have hcoe := congrArg (fun s : Sym K n ↦ (s : Multiset K)) hr
  simpa only [Sym.coe_ofFn, Sym.coeffEquiv_symm_apply, monicCoeffPoly_eq_monicOfCoeff] using hcoe

end AlgClosed

end Polynomial

namespace Tuple

section CardPerm

/-- Counting indices where a predicate holds is invariant under reindexing by a permutation. -/
private theorem card_filter_comp_perm {α : Type*} {n : ℕ} (p : α → Prop) [DecidablePred p]
    (v : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun i : Fin n ↦ p (v (σ i))).card =
      (Finset.univ.filter fun i : Fin n ↦ p (v i)).card := by
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h) ?_
  · simpa using hi
  · intro j hj
    exact ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩

end CardPerm

section LinearOrder

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The nondecreasing rearrangement of a finite tuple `v : Fin n → α`, given by
`v ∘ Tuple.sort v`. -/
def sortedFun (v : Fin n → α) : Fin n → α :=
  v ∘ Tuple.sort v

theorem sortedFun_def (v : Fin n → α) : sortedFun v = v ∘ Tuple.sort v := by
  rfl

/-- `Tuple.sortedFun v` is monotone (nondecreasing). -/
theorem monotone_sortedFun (v : Fin n → α) : Monotone (sortedFun v) :=
  monotone_sort v

/-- Reindexing a tuple by any permutation leaves `Tuple.sortedFun` unchanged. -/
@[simp]
theorem sortedFun_comp_equiv (v : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    sortedFun (v ∘ σ) = sortedFun v :=
  comp_perm_comp_sort_eq_comp_sort

/-- A monotone tuple is fixed by `Tuple.sortedFun`. -/
theorem sortedFun_eq_self_of_monotone {v : Fin n → α} (hv : Monotone v) :
    sortedFun v = v := by
  rw [sortedFun_def, sort_eq_refl_iff_monotone.mpr hv]
  rfl

/-- Every entry of `Tuple.sortedFun v` is attained at some index of `v`. -/
theorem exists_eq_sortedFun (v : Fin n → α) (k : Fin n) :
    ∃ i : Fin n, v i = sortedFun v k :=
  ⟨Tuple.sort v k, rfl⟩

/-- Every entry of `v` appears at some rank in `Tuple.sortedFun v`. -/
theorem exists_sortedFun_eq (v : Fin n → α) (i : Fin n) :
    ∃ k : Fin n, sortedFun v k = v i :=
  ⟨(Tuple.sort v).symm i, by simp [sortedFun_def]⟩

/-- Order-statistic monotonicity: if `v i ≤ w (σ i)` for all `i` and some permutation `σ`, then
`sortedFun v k ≤ sortedFun w k` for every rank `k`. -/
theorem sortedFun_le_sortedFun_of_perm {v w : Fin n → α} {σ : Equiv.Perm (Fin n)}
    (h : ∀ i, v i ≤ w (σ i)) (k : Fin n) :
    sortedFun v k ≤ sortedFun w k := by
  classical
  set c : α := sortedFun w k
  have h1 : (k : ℕ) < (Finset.univ.filter fun i : Fin n ↦ sortedFun w i ≤ c).card :=
    (lt_card_le_iff_apply_le_of_monotone (monotone_sortedFun w)).2 le_rfl
  have h2 : (Finset.univ.filter fun i : Fin n ↦ sortedFun w i ≤ c).card =
      (Finset.univ.filter fun i : Fin n ↦ w (σ i) ≤ c).card := by
    simpa only [sortedFun_def, Function.comp_apply] using
      (card_filter_comp_perm (· ≤ c) w (Tuple.sort w)).trans
        (card_filter_comp_perm (· ≤ c) w σ).symm
  have h3 : (Finset.univ.filter fun i : Fin n ↦ w (σ i) ≤ c).card ≤
      (Finset.univ.filter fun i : Fin n ↦ v i ≤ c).card :=
    Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (h i).trans hi
  have h4 : (Finset.univ.filter fun i : Fin n ↦ v i ≤ c).card =
      (Finset.univ.filter fun i : Fin n ↦ sortedFun v i ≤ c).card := by
    simpa only [sortedFun_def, Function.comp_apply] using
      (card_filter_comp_perm (· ≤ c) v (Tuple.sort v)).symm
  exact (lt_card_le_iff_apply_le_of_monotone (monotone_sortedFun v)).1 (by omega)

/-- Strict order-statistic monotonicity: if `v i < w (σ i)` for all `i` and some permutation `σ`,
then `sortedFun v k < sortedFun w k` for every rank `k`. -/
theorem sortedFun_lt_sortedFun_of_perm {v w : Fin n → α} {σ : Equiv.Perm (Fin n)}
    (h : ∀ i, v i < w (σ i)) (k : Fin n) :
    sortedFun v k < sortedFun w k := by
  classical
  set c : α := sortedFun w k
  have h1 : (k : ℕ) < (Finset.univ.filter fun i : Fin n ↦ sortedFun w i ≤ c).card :=
    (lt_card_le_iff_apply_le_of_monotone (monotone_sortedFun w)).2 le_rfl
  have h2 : (Finset.univ.filter fun i : Fin n ↦ sortedFun w i ≤ c).card =
      (Finset.univ.filter fun i : Fin n ↦ w (σ i) ≤ c).card := by
    simpa only [sortedFun_def, Function.comp_apply] using
      (card_filter_comp_perm (· ≤ c) w (Tuple.sort w)).trans
        (card_filter_comp_perm (· ≤ c) w σ).symm
  have h3 : (Finset.univ.filter fun i : Fin n ↦ w (σ i) ≤ c).card ≤
      (Finset.univ.filter fun i : Fin n ↦ v i < c).card :=
    Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (h i).trans_le hi
  have h4 : (Finset.univ.filter fun i : Fin n ↦ v i < c).card =
      (Finset.univ.filter fun i : Fin n ↦ sortedFun v i < c).card := by
    simpa only [sortedFun_def, Function.comp_apply] using
      (card_filter_comp_perm (· < c) v (Tuple.sort v)).symm
  exact (lt_card_lt_iff_apply_lt_of_monotone (monotone_sortedFun v)).1 (by omega)

end LinearOrder

section RealStability

variable {n : ℕ}

/-- Adding a constant commutes with `Tuple.sortedFun`. -/
private theorem sortedFun_add_const (v : Fin n → ℝ) (c : ℝ) (k : Fin n) :
    sortedFun (fun i ↦ v i + c) k = sortedFun v k + c := by
  have hmono : Monotone (fun i ↦ v (Tuple.sort v i) + c) := by
    intro i j hij
    have hle := monotone_sortedFun v hij
    rw [sortedFun_def] at hle
    exact add_le_add_left hle c
  have hcomp : sortedFun (fun i ↦ v i + c) = fun i ↦ v (Tuple.sort v i) + c := by
    have h1 := sortedFun_comp_equiv (fun i ↦ v i + c) (Tuple.sort v)
    have h2 := sortedFun_eq_self_of_monotone hmono
    exact h1.symm.trans h2
  exact congrFun hcomp k

/-- Sharp strict perturbation bound for order statistics: if `|v i - w (σ i)| < ε` for all `i`
and some permutation `σ`, then `|sortedFun v k - sortedFun w k| < ε` for every rank `k`. -/
theorem abs_sortedFun_sub_sortedFun_lt {v w : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} {ε : ℝ}
    (h : ∀ i, |v i - w (σ i)| < ε) (k : Fin n) :
    |sortedFun v k - sortedFun w k| < ε := by
  have hupper : sortedFun v k < sortedFun w k + ε := by
    have hlt : ∀ i, v i < (fun j ↦ w j + ε) (σ i) := fun i ↦ by
      linarith [(abs_sub_lt_iff.mp (h i)).1]
    have hst := sortedFun_lt_sortedFun_of_perm (v := v) (w := fun j ↦ w j + ε) (σ := σ) hlt k
    rwa [sortedFun_add_const] at hst
  have hlower : sortedFun w k < sortedFun v k + ε := by
    have hlt : ∀ i, w i < (fun j ↦ v j + ε) (σ.symm i) := fun i ↦ by
      have hi := (abs_sub_lt_iff.mp (h (σ.symm i))).2
      rw [σ.apply_symm_apply] at hi
      linarith
    have hst :=
      sortedFun_lt_sortedFun_of_perm (v := w) (w := fun j ↦ v j + ε) (σ := σ.symm) hlt k
    rwa [sortedFun_add_const] at hst
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Sharp non-strict perturbation bound for order statistics: if `|v i - w (σ i)| ≤ ε` for all `i`
and some permutation `σ`, then `|sortedFun v k - sortedFun w k| ≤ ε` for every rank `k`. -/
theorem abs_sortedFun_sub_sortedFun_le {v w : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} {ε : ℝ}
    (h : ∀ i, |v i - w (σ i)| ≤ ε) (k : Fin n) :
    |sortedFun v k - sortedFun w k| ≤ ε := by
  have hupper : sortedFun v k ≤ sortedFun w k + ε := by
    have hle : ∀ i, v i ≤ (fun j ↦ w j + ε) (σ i) := fun i ↦ by
      linarith [(abs_sub_le_iff.mp (h i)).1]
    have hst := sortedFun_le_sortedFun_of_perm (v := v) (w := fun j ↦ w j + ε) (σ := σ) hle k
    rwa [sortedFun_add_const] at hst
  have hlower : sortedFun w k ≤ sortedFun v k + ε := by
    have hle : ∀ i, w i ≤ (fun j ↦ v j + ε) (σ.symm i) := fun i ↦ by
      have hi := (abs_sub_le_iff.mp (h (σ.symm i))).2
      rw [σ.apply_symm_apply] at hi
      linarith
    have hst :=
      sortedFun_le_sortedFun_of_perm (v := w) (w := fun j ↦ v j + ε) (σ := σ.symm) hle k
    rwa [sortedFun_add_const] at hst
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end RealStability

end Tuple

namespace Complex

section OrderedRoots

/-- Two ordered enumerations of the same root multiset yield the same sorted `φ`-values. -/
private theorem sortedFun_comp_eq_of_ofFn_eq {n : ℕ} (φ : ℂ → ℝ) {r₁ r₂ : Fin n → ℂ}
    (h : Multiset.ofList (List.ofFn r₁) = Multiset.ofList (List.ofFn r₂)) :
    Tuple.sortedFun (fun i ↦ φ (r₁ i)) = Tuple.sortedFun (fun i ↦ φ (r₂ i)) := by
  have hsym : Sym.ofFn r₁ = Sym.ofFn r₂ := Sym.coe_injective (by simpa only [Sym.coe_ofFn] using h)
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym
  rw [← hσ]
  exact (Tuple.sortedFun_comp_equiv (fun i ↦ φ (r₁ i)) σ).symm

/-- If `Polynomial.monicCoeffPoly a = ∏ i, (X - C (r i))`, then `List.ofFn r` enumerates the root
multiset of `Polynomial.monicCoeffPoly a`. -/
private theorem ofFn_eq_roots_of_monicCoeffPoly_eq_prod {n : ℕ} {a r : Fin n → ℂ}
    (hr : Polynomial.monicCoeffPoly a = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))) :
    Multiset.ofList (List.ofFn r) = (Polynomial.monicCoeffPoly a).roots := by
  have hsym : (Sym.toMonic (Sym.ofFn r) : Polynomial ℂ) = Polynomial.monicCoeffPoly a := by
    rw [Sym.toMonic_ofFn, hr]
  rw [← hsym, Sym.roots_toMonic, Sym.coe_ofFn]

/-- The `k`-th smallest modulus among the `n` complex roots (counted with multiplicity) of
`Polynomial.monicCoeffPoly a`. -/
noncomputable def orderedRootModulus (n : ℕ) (k : Fin n) (a : Fin n → ℂ) : ℝ :=
  Tuple.sortedFun (fun i ↦ ‖(Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose i‖) k

theorem orderedRootModulus_def (n : ℕ) (k : Fin n) (a : Fin n → ℂ) :
    orderedRootModulus n k a =
      Tuple.sortedFun
        (fun i ↦ ‖(Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose i‖) k := by
  rfl

/-- The `k`-th smallest real part among the `n` complex roots (counted with multiplicity) of
`Polynomial.monicCoeffPoly a`. -/
noncomputable def orderedRootRe (n : ℕ) (k : Fin n) (a : Fin n → ℂ) : ℝ :=
  Tuple.sortedFun (fun i ↦ ((Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose i).re) k

theorem orderedRootRe_def (n : ℕ) (k : Fin n) (a : Fin n → ℂ) :
    orderedRootRe n k a =
      Tuple.sortedFun
        (fun i ↦ ((Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose i).re) k := by
  rfl

/-- `Complex.orderedRootModulus` is independent of the choice of root enumeration. -/
theorem orderedRootModulus_eq_sortedFun {n : ℕ} (k : Fin n) {a r : Fin n → ℂ}
    (hr : Multiset.ofList (List.ofFn r) = (Polynomial.monicCoeffPoly a).roots) :
    orderedRootModulus n k a = Tuple.sortedFun (fun i ↦ ‖r i‖) k := by
  rw [orderedRootModulus_def]
  exact congrFun (sortedFun_comp_eq_of_ofFn_eq norm
    ((Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose_spec.trans hr.symm)) k

/-- `Complex.orderedRootRe` is independent of the choice of root enumeration. -/
theorem orderedRootRe_eq_sortedFun {n : ℕ} (k : Fin n) {a r : Fin n → ℂ}
    (hr : Multiset.ofList (List.ofFn r) = (Polynomial.monicCoeffPoly a).roots) :
    orderedRootRe n k a = Tuple.sortedFun (fun i ↦ (r i).re) k := by
  rw [orderedRootRe_def]
  exact congrFun (sortedFun_comp_eq_of_ofFn_eq Complex.re
    ((Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose_spec.trans hr.symm)) k

/-- `Complex.orderedRootModulus` computed from a linear factorization of
`Polynomial.monicCoeffPoly a`. -/
theorem orderedRootModulus_eq_sortedFun_of_eq_prod {n : ℕ} (k : Fin n) {a r : Fin n → ℂ}
    (hr : Polynomial.monicCoeffPoly a = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))) :
    orderedRootModulus n k a = Tuple.sortedFun (fun i ↦ ‖r i‖) k :=
  orderedRootModulus_eq_sortedFun k (ofFn_eq_roots_of_monicCoeffPoly_eq_prod hr)

/-- `Complex.orderedRootRe` computed from a linear factorization of
`Polynomial.monicCoeffPoly a`. -/
theorem orderedRootRe_eq_sortedFun_of_eq_prod {n : ℕ} (k : Fin n) {a r : Fin n → ℂ}
    (hr : Polynomial.monicCoeffPoly a = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))) :
    orderedRootRe n k a = Tuple.sortedFun (fun i ↦ (r i).re) k :=
  orderedRootRe_eq_sortedFun k (ofFn_eq_roots_of_monicCoeffPoly_eq_prod hr)

/-- For fixed coefficients `a`, `Complex.orderedRootModulus n · a` is nondecreasing in the rank
index. -/
theorem monotone_orderedRootModulus {n : ℕ} (a : Fin n → ℂ) :
    Monotone fun k : Fin n ↦ orderedRootModulus n k a :=
  Tuple.monotone_sortedFun _

/-- For fixed coefficients `a`, `Complex.orderedRootRe n · a` is nondecreasing in the rank index. -/
theorem monotone_orderedRootRe {n : ℕ} (a : Fin n → ℂ) :
    Monotone fun k : Fin n ↦ orderedRootRe n k a :=
  Tuple.monotone_sortedFun _

/-- Every ordered root modulus is nonnegative. -/
theorem orderedRootModulus_nonneg (n : ℕ) (k : Fin n) (a : Fin n → ℂ) :
    0 ≤ orderedRootModulus n k a := by
  rw [orderedRootModulus_def, Tuple.sortedFun_def]
  exact norm_nonneg _

/-- Every ordered root modulus is attained as the modulus of an actual root of
`Polynomial.monicCoeffPoly a`. -/
theorem exists_isRoot_norm_eq_orderedRootModulus (n : ℕ) (k : Fin n) (a : Fin n → ℂ) :
    ∃ z : ℂ, (Polynomial.monicCoeffPoly a).IsRoot z ∧ ‖z‖ = orderedRootModulus n k a := by
  set r := (Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose
  have hr : Multiset.ofList (List.ofFn r) = (Polynomial.monicCoeffPoly a).roots :=
    (Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose_spec
  obtain ⟨i, hi⟩ := Tuple.exists_eq_sortedFun (fun j ↦ ‖r j‖) k
  refine ⟨r i, ?_, hi⟩
  have hmem : r i ∈ (Polynomial.monicCoeffPoly a).roots := by
    rw [← hr]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact (Polynomial.mem_roots (Polynomial.monicCoeffPoly_ne_zero a)).mp hmem

/-- Every ordered root real part is attained as the real part of an actual root of
`Polynomial.monicCoeffPoly a`. -/
theorem exists_isRoot_re_eq_orderedRootRe (n : ℕ) (k : Fin n) (a : Fin n → ℂ) :
    ∃ z : ℂ, (Polynomial.monicCoeffPoly a).IsRoot z ∧ z.re = orderedRootRe n k a := by
  set r := (Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose
  have hr : Multiset.ofList (List.ofFn r) = (Polynomial.monicCoeffPoly a).roots :=
    (Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose_spec
  obtain ⟨i, hi⟩ := Tuple.exists_eq_sortedFun (fun j ↦ (r j).re) k
  refine ⟨r i, ?_, hi⟩
  have hmem : r i ∈ (Polynomial.monicCoeffPoly a).roots := by
    rw [← hr]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact (Polynomial.mem_roots (Polynomial.monicCoeffPoly_ne_zero a)).mp hmem

/-- General continuity engine: for any `1`-Lipschitz functional `φ : ℂ → ℝ`, the `k`-th order
statistic of `φ` evaluated on the roots of `Polynomial.monicCoeffPoly a` depends continuously on
`a`. -/
private theorem continuous_orderedRootStat {n : ℕ} (k : Fin n) (φ : ℂ → ℝ)
    (hφ : ∀ z w : ℂ, |φ z - φ w| ≤ ‖z - w‖) :
    Continuous fun a : Fin n → ℂ ↦
      Tuple.sortedFun
        (fun i ↦ φ ((Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose i)) k := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨r₀, hr₀⟩ := Sym.ofFn_surjective ((Sym.coeffEquiv ℂ n).symm a₀)
  have hc : Sym.coeffEquiv ℂ n (Sym.ofFn r₀) = a₀ := by
    rw [hr₀, Equiv.apply_symm_apply]
  have hev := Sym.eventually_exists_ofFn_eq_coeffEquiv_symm r₀ hε
  rw [hc] at hev
  have hroots₀ : Multiset.ofList (List.ofFn r₀) = (Polynomial.monicCoeffPoly a₀).roots := by
    have hcoe := congrArg (fun s : Sym ℂ n ↦ (s : Multiset ℂ)) hr₀
    simpa only [Sym.coe_ofFn, Sym.coeffEquiv_symm_apply,
      Polynomial.monicCoeffPoly_eq_monicOfCoeff] using hcoe
  filter_upwards [hev] with a ⟨r, hr, hdist⟩
  have hroots : Multiset.ofList (List.ofFn r) = (Polynomial.monicCoeffPoly a).roots := by
    have hcoe := congrArg (fun s : Sym ℂ n ↦ (s : Multiset ℂ)) hr
    simpa only [Sym.coe_ofFn, Sym.coeffEquiv_symm_apply,
      Polynomial.monicCoeffPoly_eq_monicOfCoeff] using hcoe
  have heq₀ :
      Tuple.sortedFun
        (fun i ↦ φ ((Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a₀).choose i)) k =
      Tuple.sortedFun (fun i ↦ φ (r₀ i)) k :=
    congrFun (sortedFun_comp_eq_of_ofFn_eq φ
      ((Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a₀).choose_spec.trans hroots₀.symm)) k
  have heq :
      Tuple.sortedFun
        (fun i ↦ φ ((Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose i)) k =
      Tuple.sortedFun (fun i ↦ φ (r i)) k :=
    congrFun (sortedFun_comp_eq_of_ofFn_eq φ
      ((Polynomial.exists_ofFn_eq_roots_monicCoeffPoly a).choose_spec.trans hroots.symm)) k
  rw [Real.dist_eq, heq₀, heq, abs_sub_comm]
  exact Tuple.abs_sortedFun_sub_sortedFun_lt (σ := Equiv.refl (Fin n))
    (fun i ↦ (hφ (r₀ i) (r i)).trans_lt (hdist i)) k

/-- The `k`-th ordered root modulus depends continuously on the lower coefficients
`a : Fin n → ℂ`. -/
theorem continuous_orderedRootModulus (n : ℕ) (k : Fin n) :
    Continuous (orderedRootModulus n k) :=
  continuous_orderedRootStat k norm fun z w ↦ abs_norm_sub_norm_le z w

/-- The `k`-th ordered root real part depends continuously on the lower coefficients
`a : Fin n → ℂ`. -/
theorem continuous_orderedRootRe (n : ℕ) (k : Fin n) :
    Continuous (orderedRootRe n k) :=
  continuous_orderedRootStat k Complex.re fun z w ↦ by
    simpa only [← Complex.sub_re] using Complex.abs_re_le_norm (z - w)

end OrderedRoots

section OddDegreeReal

/-- For an odd degree `n` and real lower coefficients `a : Fin n → ℝ`, at least one ordered root
real part of `Polynomial.monicCoeffPoly (fun i ↦ (a i : ℂ))` is a real root of
`Polynomial.monicCoeffPoly a`. -/
theorem exists_isRoot_orderedRootRe_of_odd {n : ℕ} (hn : Odd n) (a : Fin n → ℝ) :
    ∃ k : Fin n,
      (Polynomial.monicCoeffPoly a).IsRoot (orderedRootRe n k (fun i ↦ (a i : ℂ))) := by
  have hdeg : Odd (Polynomial.monicCoeffPoly a).natDegree := by
    rwa [Polynomial.natDegree_monicCoeffPoly]
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hdeg
  have hrootC : (Polynomial.monicCoeffPoly (fun i ↦ (a i : ℂ))).IsRoot (x : ℂ) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_monicCoeffPoly]
    have hx' : x ^ n + ∑ i : Fin n, a i * x ^ (i : ℕ) = 0 := by
      simpa only [Polynomial.IsRoot.def, Polynomial.eval_monicCoeffPoly] using hx
    exact_mod_cast hx'
  have hmem : (x : ℂ) ∈ (Polynomial.monicCoeffPoly (fun i ↦ (a i : ℂ))).roots :=
    (Polynomial.mem_roots (Polynomial.monicCoeffPoly_ne_zero _)).mpr hrootC
  set r := (Polynomial.exists_ofFn_eq_roots_monicCoeffPoly (fun i ↦ (a i : ℂ))).choose
  have hr : Multiset.ofList (List.ofFn r) =
      (Polynomial.monicCoeffPoly (fun i ↦ (a i : ℂ))).roots :=
    (Polynomial.exists_ofFn_eq_roots_monicCoeffPoly (fun i ↦ (a i : ℂ))).choose_spec
  rw [← hr] at hmem
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
  obtain ⟨k, hk⟩ := Tuple.exists_sortedFun_eq (fun j ↦ (r j).re) i
  refine ⟨k, ?_⟩
  have hre : orderedRootRe n k (fun j ↦ (a j : ℂ)) = x := by
    rw [orderedRootRe_def, hk, hi, Complex.ofReal_re]
  rwa [hre]

/-- For an odd degree `n` and real lower coefficients `a : Fin n → ℝ`, the product of the values
of `Polynomial.monicCoeffPoly a` at all ordered root real parts vanishes. -/
theorem prod_eval_orderedRootRe_eq_zero_of_odd {n : ℕ} (hn : Odd n) (a : Fin n → ℝ) :
    (∏ k : Fin n,
      (Polynomial.monicCoeffPoly a).eval (orderedRootRe n k (fun i ↦ (a i : ℂ)))) = 0 := by
  obtain ⟨k, hk⟩ := exists_isRoot_orderedRootRe_of_odd hn a
  exact Finset.prod_eq_zero (Finset.mem_univ k) hk

end OddDegreeReal

section MonodromyObstruction

/-- In degree `1`, there exists a global continuous complex root selector `a ↦ -a 0` for
`Polynomial.monicCoeffPoly a`. -/
theorem exists_continuous_rootSelector_one :
    ∃ s : (Fin 1 → ℂ) → ℂ, Continuous s ∧ ∀ a, (Polynomial.monicCoeffPoly a).IsRoot (s a) := by
  refine ⟨fun a ↦ -a 0, (continuous_apply 0).neg, fun a ↦ ?_⟩
  simp [Polynomial.IsRoot.def, Polynomial.eval_monicCoeffPoly]

/-- **Monodromy obstruction to continuous global complex root selection**: for every degree
`n ≥ 2`, there is no continuous map `s : (Fin n → ℂ) → ℂ` assigning to every monic complex
polynomial `Polynomial.monicCoeffPoly a` one of its roots. -/
theorem not_exists_continuous_rootSelector {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ s : (Fin n → ℂ) → ℂ, Continuous s ∧ ∀ a, (Polynomial.monicCoeffPoly a).IsRoot (s a) := by
  rintro ⟨s, hs_cont, hs_root⟩
  have hn0 : 0 < n := by omega
  let i0 : Fin n := ⟨0, hn0⟩
  let γ : ℝ → (Fin n → ℂ) := fun t i ↦
    if i.val = 0 then -Complex.exp (Complex.I * (t : ℂ)) else 0
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i.val = 0
    · simp only [γ, hi, ↓reduceIte]
      fun_prop
    · simp only [γ, hi, ↓reduceIte]
      exact continuous_const
  have hpow : ∀ t : ℝ, (s (γ t)) ^ n = Complex.exp (Complex.I * (t : ℂ)) := by
    intro t
    have hroot := hs_root (γ t)
    rw [Polynomial.IsRoot.def, Polynomial.eval_monicCoeffPoly] at hroot
    have hsum : (∑ i : Fin n, γ t i * (s (γ t)) ^ (i : ℕ)) =
        -Complex.exp (Complex.I * (t : ℂ)) := by
      rw [Finset.sum_eq_single i0]
      · simp [γ, i0]
      · intro i _ hi
        have hne : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
        simp [γ, hne]
      · intro h
        exact absurd (Finset.mem_univ i0) h
    rw [hsum] at hroot
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hroot)
  let q : ℝ → ℂ := fun t ↦ s (γ t) * Complex.exp (-(Complex.I * (t : ℂ) / (n : ℂ)))
  have hq_cont : Continuous q := by
    refine (hs_cont.comp hγ_cont).mul ?_
    fun_prop
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_pow : ∀ t : ℝ, (q t) ^ n = 1 := by
    intro t
    simp only [q, mul_pow, hpow t, ← exp_natCast_mul]
    have hmul : (n : ℂ) * -(Complex.I * (t : ℂ) / (n : ℂ)) = -(Complex.I * (t : ℂ)) := by
      rw [mul_neg, mul_div_cancel₀ _ hnC]
    rw [hmul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hpoly_ne : (Polynomial.X ^ n - 1 : Polynomial ℂ) ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) hzero
    have hne0 : n ≠ 0 := by omega
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hne0] at hcoeff
  have hfin : {z : ℂ | z ^ n = 1}.Finite := by
    refine (((Polynomial.X ^ n - 1 : Polynomial ℂ).roots.toFinset : Set ℂ)).toFinite.subset ?_
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, hz, sub_self]
  have hpre : IsPreconnected (Set.range q) :=
    Set.image_univ ▸ isPreconnected_univ.image q hq_cont.continuousOn
  have hsub : (Set.range q).Subsingleton :=
    hfin.countable.isTotallyDisconnected (Set.range q) (Set.range_subset_iff.mpr hq_pow) hpre
  have hq_eq : q (2 * Real.pi) = q 0 :=
    hsub ⟨2 * Real.pi, rfl⟩ ⟨0, rfl⟩
  have hγ_per : γ (2 * Real.pi) = γ 0 := by
    ext i
    by_cases hi : i.val = 0
    · simp only [γ, hi, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero]
      have hexp : Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I := by ring
      rw [hexp, Complex.exp_two_pi_mul_I]
    · simp only [γ, hi, ↓reduceIte]
  have hs0_ne : s (γ 0) ≠ 0 := by
    intro h0
    have h1 := hpow 0
    rw [h0, zero_pow (by omega), Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h1
    exact zero_ne_one h1
  have hexp_eq : Complex.exp (-(Complex.I * ((2 * Real.pi : ℝ) : ℂ) / (n : ℂ))) = 1 := by
    have hq0 : q 0 = s (γ 0) := by
      simp [q]
    have hq2pi : q (2 * Real.pi) =
        s (γ 0) * Complex.exp (-(Complex.I * ((2 * Real.pi : ℝ) : ℂ) / (n : ℂ))) := by
      simp [q, hγ_per]
    rw [hq2pi, hq0] at hq_eq
    exact mul_left_cancel₀ hs0_ne (by simpa only [mul_one] using hq_eq)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_eq
  have him := congrArg Complex.im hk
  have him_lhs : (-(Complex.I * ((2 * Real.pi : ℝ) : ℂ) / (n : ℂ))).im = -(2 * Real.pi / n) := by
    have hrew : -(Complex.I * ((2 * Real.pi : ℝ) : ℂ) / (n : ℂ)) =
        ((( -(2 * Real.pi / (n : ℝ)) : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [hrew, Complex.mul_I_im, Complex.ofReal_re]
  have him_rhs : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
    have hrew : (k : ℂ) * (2 * Real.pi * Complex.I) =
        ((( (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [hrew, Complex.mul_I_im, Complex.ofReal_re]
  rw [him_lhs, him_rhs] at him
  have hreal : -(1 : ℝ) = (k : ℝ) * (n : ℝ) := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hnR] at him
    linarith
  have hint : (-1 : ℤ) = k * (n : ℤ) := by exact_mod_cast hreal
  have habs : (1 : ℕ) = k.natAbs * n := by
    have h := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul] using h
  have hle : n ≤ 1 := by
    rcases Nat.eq_zero_or_pos k.natAbs with hk0 | hkpos
    · simp [hk0] at habs
    · nlinarith
  omega

end MonodromyObstruction

section Examples

/-- In degree `1`, the monic polynomial `X + c` factors as a single linear factor. -/
private theorem monicCoeffPoly_one_eq_prod (c : ℂ) :
    Polynomial.monicCoeffPoly ![c] = ∏ _ : Fin 1, (Polynomial.X - Polynomial.C ((-c : ℂ))) := by
  simp [Polynomial.monicCoeffPoly_def, sub_neg_eq_add]

/-- In degree `1`, the unique ordered root modulus of `X + c` is `‖c‖`. -/
theorem orderedRootModulus_one (c : ℂ) :
    orderedRootModulus 1 0 ![c] = ‖c‖ := by
  rw [orderedRootModulus_eq_sortedFun_of_eq_prod 0 (monicCoeffPoly_one_eq_prod c),
    Tuple.sortedFun_eq_self_of_monotone (fun _ _ _ ↦ le_rfl), norm_neg]

/-- In degree `1`, the unique ordered root real part of `X + c` is `-c.re`. -/
theorem orderedRootRe_one (c : ℂ) :
    orderedRootRe 1 0 ![c] = -c.re := by
  rw [orderedRootRe_eq_sortedFun_of_eq_prod 0 (monicCoeffPoly_one_eq_prod c),
    Tuple.sortedFun_eq_self_of_monotone (fun _ _ _ ↦ le_rfl), Complex.neg_re]

/-- Linear factorization witness for the concrete quadratic `X ^ 2 - X - 2 = (X + 1)(X - 2)`. -/
private theorem monicCoeffPoly_two_example_eq_prod :
    Polynomial.monicCoeffPoly ![-2, (-1 : ℂ)] =
      ∏ i : Fin 2, (Polynomial.X - Polynomial.C (![-1, (2 : ℂ)] i)) := by
  rw [Polynomial.monicCoeffPoly_def, Fin.sum_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, pow_zero,
    mul_one, pow_one, map_neg, map_ofNat, map_one]
  ring

private theorem monotone_two_example_norm : Monotone fun i : Fin 2 ↦ ‖![-1, (2 : ℂ)] i‖ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private theorem monotone_two_example_re : Monotone fun i : Fin 2 ↦ (![-1, (2 : ℂ)] i).re := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num

/-- Non-vacuity witness in degree `2`: the smaller ordered root modulus of `X ^ 2 - X - 2` is
`1`. -/
theorem orderedRootModulus_two_example_zero :
    orderedRootModulus 2 0 ![-2, (-1 : ℂ)] = 1 := by
  rw [orderedRootModulus_eq_sortedFun_of_eq_prod 0 monicCoeffPoly_two_example_eq_prod,
    Tuple.sortedFun_eq_self_of_monotone monotone_two_example_norm]
  simp

/-- Non-vacuity witness in degree `2`: the larger ordered root modulus of `X ^ 2 - X - 2` is
`2`. -/
theorem orderedRootModulus_two_example_one :
    orderedRootModulus 2 1 ![-2, (-1 : ℂ)] = 2 := by
  rw [orderedRootModulus_eq_sortedFun_of_eq_prod 1 monicCoeffPoly_two_example_eq_prod,
    Tuple.sortedFun_eq_self_of_monotone monotone_two_example_norm]
  simp

/-- Non-vacuity witness in degree `2`: the smaller ordered root real part of `X ^ 2 - X - 2` is
`-1`. -/
theorem orderedRootRe_two_example_zero :
    orderedRootRe 2 0 ![-2, (-1 : ℂ)] = -1 := by
  rw [orderedRootRe_eq_sortedFun_of_eq_prod 0 monicCoeffPoly_two_example_eq_prod,
    Tuple.sortedFun_eq_self_of_monotone monotone_two_example_re]
  simp

/-- Non-vacuity witness in degree `2`: the larger ordered root real part of `X ^ 2 - X - 2` is
`2`. -/
theorem orderedRootRe_two_example_one :
    orderedRootRe 2 1 ![-2, (-1 : ℂ)] = 2 := by
  rw [orderedRootRe_eq_sortedFun_of_eq_prod 1 monicCoeffPoly_two_example_eq_prod,
    Tuple.sortedFun_eq_self_of_monotone monotone_two_example_re]
  simp

end Examples

end Complex
