module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div

/-!
# Symmetric Polynomial Lagrange Interpolation

This module develops the Chen--Louck Lagrange interpolation theorem for symmetric multivariate
polynomials (W. Y. C. Chen and J. D. Louck, *Interpolation for symmetric functions*, Adv. Math.
117 (1996), 147--156), proved unconditionally under standard Lean axioms over an arbitrary field
(without any characteristic assumption).

## Main definitions

* `MvPolynomial.evalOnSortedFinset`: evaluates an `n`-variable polynomial
  `f : MvPolynomial (Fin n) R` at the `n`-tuple of node values indexed in increasing order by a
  subset `S` of cardinality `n` (and returns `0` when `S.card ≠ n`).
* `MvPolynomial.symmLagrangeBasis`: the symmetric Lagrange basis polynomial associated to a node
  family `a : ι → K` and a finite subset `S : Finset ι`,
  `∏ i ∈ univ \ S, ∏ j : Fin n, (X j - C (a i))` divided by
  `∏ i ∈ univ \ S, ∏ s ∈ S, (a s - a i)`.

## Main results

* `MvPolynomial.IsSymmetric.evalOnSortedFinset_eq_eval_equiv`: evaluating a symmetric polynomial
  via any bijection `Fin n ≃ S` agrees with `MvPolynomial.evalOnSortedFinset`.
* `MvPolynomial.isSymmetric_symmLagrangeBasis`, `MvPolynomial.degreeOf_symmLagrangeBasis_le`,
  `MvPolynomial.eval_symmLagrangeBasis_eq_ite`: symmetry, individual variable degree bound `≤ d`,
  and Kronecker delta evaluation property of the basis polynomials.
* `MvPolynomial.IsSymmetric.eq_zero_of_eval_finset_eq_zero`: uniqueness of a symmetric polynomial
  of degree at most `d` in each variable over an integral domain determined by its values on all
  `n`-subsets of `n + d` distinct nodes.
* `MvPolynomial.symmetric_lagrange_interpolation` and
  `MvPolynomial.eval_eq_sum_symmetric_lagrange_interpolation`: the Chen--Louck symmetric Lagrange
  interpolation identity as an equality of polynomials and upon evaluation at any `x : Fin n → K`.
* `MvPolynomial.symmetric_lagrange_interpolation_one`: specialization to `n = 1`, recovering
  classical univariate Lagrange interpolation.

## References

* Gabriel Frieden, Florian Schreier-Aigner, *$qt$RSK${}^*$: A probabilistic dual RSK
  correspondence for Macdonald polynomials*, arXiv:2403.16243 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace MvPolynomial

section SymmetricDegree

/-- A symmetric polynomial has the same partial degree in every variable. -/
theorem IsSymmetric.degreeOf_eq {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R}
    (hf : f.IsSymmetric) (i j : σ) :
    f.degreeOf i = f.degreeOf j := by
  classical
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap i j).injective i
  rw [Equiv.swap_apply_left, hf (Equiv.swap i j)] at h
  exact h.symm

/-- For a symmetric polynomial in `n > 0` variables, a bound on the degree in variable `0`
yields the same bound in every variable. -/
theorem IsSymmetric.degreeOf_le_of_degreeOf_zero {n d : ℕ} {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin n) R} (hf : f.IsSymmetric) (hn : 0 < n)
    (h0 : f.degreeOf ⟨0, hn⟩ ≤ d) (j : Fin n) :
    f.degreeOf j ≤ d := by
  rw [hf.degreeOf_eq j ⟨0, hn⟩]
  exact h0

end SymmetricDegree

section EvalOnFinset

variable {n : ℕ} {ι R : Type*} [LinearOrder ι]

section CommSemiring

variable [CommSemiring R]

/-- Evaluate an `n`-variable polynomial on the `n`-element subset `S` of a linearly ordered index
type, ordered increasingly via `Finset.orderEmbOfFin`. Returns `0` when `S.card ≠ n`. -/
noncomputable def evalOnSortedFinset (f : MvPolynomial (Fin n) R) (a : ι → R) (S : Finset ι) : R :=
  if hS : S.card = n then
    eval (fun j : Fin n ↦ a (S.orderEmbOfFin hS j)) f
  else 0

/-- Definitional unfolding lemma for `MvPolynomial.evalOnSortedFinset`. -/
theorem evalOnSortedFinset_def (f : MvPolynomial (Fin n) R) (a : ι → R) (S : Finset ι) :
    evalOnSortedFinset f a S =
      if hS : S.card = n then
        eval (fun j : Fin n ↦ a (S.orderEmbOfFin hS j)) f
      else 0 := by
  rw [evalOnSortedFinset]

/-- On a subset `S` of cardinality `n`, `evalOnSortedFinset` evaluates `f` at the sorted tuple of
nodes indexed by `S`. -/
theorem evalOnSortedFinset_of_card_eq (f : MvPolynomial (Fin n) R) (a : ι → R) {S : Finset ι}
    (hS : S.card = n) :
    evalOnSortedFinset f a S = eval (fun j : Fin n ↦ a (S.orderEmbOfFin hS j)) f := by
  simp [evalOnSortedFinset, hS]

/-- On a subset `S` of cardinality different from `n`, `evalOnSortedFinset` returns `0`. -/
@[simp]
theorem evalOnSortedFinset_of_card_ne (f : MvPolynomial (Fin n) R) (a : ι → R) {S : Finset ι}
    (hS : S.card ≠ n) :
    evalOnSortedFinset f a S = 0 := by
  simp [evalOnSortedFinset, hS]

/-- Evaluating the zero polynomial on any finite subset yields `0`. -/
@[simp]
theorem evalOnSortedFinset_zero (a : ι → R) (S : Finset ι) :
    evalOnSortedFinset (0 : MvPolynomial (Fin n) R) a S = 0 := by
  by_cases hS : S.card = n <;> simp [evalOnSortedFinset, hS]

/-- Evaluating the constant polynomial `1` on an `n`-element subset yields `1`. -/
@[simp]
theorem evalOnSortedFinset_one (a : ι → R) {S : Finset ι} (hS : S.card = n) :
    evalOnSortedFinset (1 : MvPolynomial (Fin n) R) a S = 1 := by
  simp [evalOnSortedFinset, hS]

/-- Evaluating a constant polynomial `C c` on an `n`-element subset yields `c`. -/
@[simp]
theorem evalOnSortedFinset_C (c : R) (a : ι → R) {S : Finset ι} (hS : S.card = n) :
    evalOnSortedFinset (C c : MvPolynomial (Fin n) R) a S = c := by
  simp [evalOnSortedFinset, hS]

/-- `evalOnSortedFinset` preserves addition. -/
@[simp]
theorem evalOnSortedFinset_add (f g : MvPolynomial (Fin n) R) (a : ι → R) (S : Finset ι) :
    evalOnSortedFinset (f + g) a S = evalOnSortedFinset f a S + evalOnSortedFinset g a S := by
  by_cases hS : S.card = n <;> simp [evalOnSortedFinset, hS]

/-- `evalOnSortedFinset` preserves multiplication. -/
@[simp]
theorem evalOnSortedFinset_mul (f g : MvPolynomial (Fin n) R) (a : ι → R) (S : Finset ι) :
    evalOnSortedFinset (f * g) a S = evalOnSortedFinset f a S * evalOnSortedFinset g a S := by
  by_cases hS : S.card = n <;> simp [evalOnSortedFinset, hS]

/-- `evalOnSortedFinset` preserves scalar multiplication. -/
@[simp]
theorem evalOnSortedFinset_smul (c : R) (f : MvPolynomial (Fin n) R) (a : ι → R) (S : Finset ι) :
    evalOnSortedFinset (c • f) a S = c • evalOnSortedFinset f a S := by
  by_cases hS : S.card = n <;> simp [evalOnSortedFinset, hS, smul_eq_C_mul]

/-- `evalOnSortedFinset` preserves finite sums. -/
@[simp]
theorem evalOnSortedFinset_sum {κ : Type*} (t : Finset κ) (g : κ → MvPolynomial (Fin n) R)
    (a : ι → R) (S : Finset ι) :
    evalOnSortedFinset (∑ k ∈ t, g k) a S = ∑ k ∈ t, evalOnSortedFinset (g k) a S := by
  by_cases hS : S.card = n <;> simp [evalOnSortedFinset, hS]

/-- Evaluating a symmetric polynomial along any bijection `e : Fin n ≃ S` agrees with
`evalOnSortedFinset`. -/
theorem IsSymmetric.evalOnSortedFinset_eq_eval_equiv {f : MvPolynomial (Fin n) R}
    (hf : f.IsSymmetric) (a : ι → R) (S : Finset ι) (e : Fin n ≃ S) :
    eval (fun j : Fin n ↦ a (e j)) f = evalOnSortedFinset f a S := by
  have hS : S.card = n := by
    simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
  let f₀ : Fin n → S := fun j ↦ ⟨S.orderEmbOfFin hS j, S.orderEmbOfFin_mem hS j⟩
  have hf₀_inj : Function.Injective f₀ := fun i j hij ↦
    (S.orderEmbOfFin hS).injective (congrArg Subtype.val hij)
  let e₀ : Fin n ≃ S :=
    Equiv.ofBijective f₀
      ((Fintype.bijective_iff_injective_and_card f₀).mpr ⟨hf₀_inj, by simp [hS]⟩)
  let σ : Equiv.Perm (Fin n) := e.trans e₀.symm
  have hcomp : (fun j : Fin n ↦ a (e j)) = (fun j : Fin n ↦ a (S.orderEmbOfFin hS j)) ∘ σ := by
    funext j
    have hval : (e₀ (σ j) : ι) = (e j : ι) := by
      simp [σ]
    simpa [e₀, f₀] using congrArg a hval.symm
  rw [evalOnSortedFinset_of_card_eq _ _ hS, hcomp, ← eval_rename, hf σ]

end CommSemiring

section CommRing

variable [CommRing R]

/-- `evalOnSortedFinset` preserves negation. -/
@[simp]
theorem evalOnSortedFinset_neg (f : MvPolynomial (Fin n) R) (a : ι → R) (S : Finset ι) :
    evalOnSortedFinset (-f) a S = -evalOnSortedFinset f a S := by
  by_cases hS : S.card = n <;> simp [evalOnSortedFinset, hS]

/-- `evalOnSortedFinset` preserves subtraction. -/
@[simp]
theorem evalOnSortedFinset_sub (f g : MvPolynomial (Fin n) R) (a : ι → R) (S : Finset ι) :
    evalOnSortedFinset (f - g) a S = evalOnSortedFinset f a S - evalOnSortedFinset g a S := by
  by_cases hS : S.card = n <;> simp [evalOnSortedFinset, hS]

end CommRing

end EvalOnFinset

section SymmLagrangeBasis

variable {n : ℕ} {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The Chen--Louck symmetric Lagrange basis polynomial associated to a node family `a : ι → K`
and a subset `S : Finset ι`. -/
noncomputable def symmLagrangeBasis (a : ι → K) (S : Finset ι) : MvPolynomial (Fin n) K :=
  (∏ i ∈ Finset.univ \ S, ∏ j : Fin n, (X j - C (a i))) *
    C (∏ i ∈ Finset.univ \ S, ∏ s ∈ S, (a s - a i))⁻¹

/-- Definitional unfolding lemma for `MvPolynomial.symmLagrangeBasis`. -/
theorem symmLagrangeBasis_def (a : ι → K) (S : Finset ι) :
    symmLagrangeBasis (n := n) a S =
      (∏ i ∈ Finset.univ \ S, ∏ j : Fin n, (X j - C (a i))) *
        C (∏ i ∈ Finset.univ \ S, ∏ s ∈ S, (a s - a i))⁻¹ := by
  rw [symmLagrangeBasis]

/-- Every symmetric Lagrange basis polynomial is symmetric in its variables. -/
theorem isSymmetric_symmLagrangeBasis (a : ι → K) (S : Finset ι) :
    (symmLagrangeBasis (n := n) a S).IsSymmetric := by
  intro σ
  simp only [symmLagrangeBasis, map_mul, map_prod, map_sub, rename_X, rename_C]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Equiv.prod_comp σ (fun j : Fin n ↦ X j - C (a i))

private lemma degreeOf_X_sub_C_le {σ R : Type*} [CommRing R] [Nontrivial R] [DecidableEq σ]
    (i j : σ) (c : R) :
    (X j - C c : MvPolynomial σ R).degreeOf i ≤ if i = j then 1 else 0 := by
  have hsub : (X j - C c : MvPolynomial σ R) = X j + C (-c) := by
    rw [sub_eq_add_neg, map_neg]
  rw [hsub]
  refine (degreeOf_add_le i (X j) (C (-c))).trans ?_
  simp [degreeOf_X]

/-- The partial degree of `symmLagrangeBasis a S` in each variable is at most `|univ \ S|`. -/
theorem degreeOf_symmLagrangeBasis_le_card_sdiff (a : ι → K) (S : Finset ι) (j : Fin n) :
    (symmLagrangeBasis (n := n) a S).degreeOf j ≤ (Finset.univ \ S).card := by
  rw [symmLagrangeBasis]
  refine (degreeOf_mul_le j _ _).trans ?_
  rw [degreeOf_C, add_zero]
  refine (degreeOf_prod_le j (Finset.univ \ S) _).trans ?_
  calc
    ∑ i ∈ Finset.univ \ S, (∏ k : Fin n, (X k - C (a i))).degreeOf j
      ≤ ∑ i ∈ Finset.univ \ S, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (degreeOf_prod_le j Finset.univ _).trans ?_
        calc
          ∑ k : Fin n, (X k - C (a i)).degreeOf j
            ≤ ∑ k : Fin n, (if j = k then 1 else 0) :=
              Finset.sum_le_sum (f := fun k : Fin n ↦ (X k - C (a i)).degreeOf j)
                fun k _ ↦ degreeOf_X_sub_C_le j k (a i)
          _ = 1 := by simp
    _ = (Finset.univ \ S).card := by simp

/-- For `a : Fin (n + d) → K` and an `n`-element subset `S`, each partial degree of
`symmLagrangeBasis a S` is at most `d`. -/
theorem degreeOf_symmLagrangeBasis_le {d : ℕ} (a : Fin (n + d) → K)
    {S : Finset (Fin (n + d))} (hS : S.card = n) (j : Fin n) :
    (symmLagrangeBasis (n := n) a S).degreeOf j ≤ d := by
  refine (degreeOf_symmLagrangeBasis_le_card_sdiff a S j).trans ?_
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
    Fintype.card_fin, hS]
  omega

/-- Kronecker delta property of `symmLagrangeBasis` along any bijection `e : Fin n ≃ T`. -/
theorem eval_symmLagrangeBasis_eq_ite {a : ι → K} (ha : Function.Injective a)
    {S T : Finset ι} (hS : S.card = n) (e : Fin n ≃ T) :
    eval (fun j : Fin n ↦ a (e j)) (symmLagrangeBasis (n := n) a S) =
      if S = T then 1 else 0 := by
  have hT : T.card = n := by
    simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
  simp only [symmLagrangeBasis, map_mul, map_prod, map_sub, eval_X, eval_C]
  split_ifs with hST
  · subst hST
    have hnum :
        (∏ i ∈ Finset.univ \ S, ∏ j : Fin n, (a (e j) - a i)) =
          ∏ i ∈ Finset.univ \ S, ∏ s ∈ S, (a s - a i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_coe_sort S (fun s ↦ a s - a i)]
      exact Equiv.prod_comp e (fun s : S ↦ a s - a i)
    rw [hnum]
    refine mul_inv_cancel₀ ?_
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.prod_ne_zero_iff]
    intro s hs
    have hne : s ≠ i := by
      intro hsi
      rw [hsi] at hs
      exact (Finset.mem_sdiff.mp hi).2 hs
    exact sub_ne_zero.mpr fun h ↦ hne (ha h)
  · have hnot : ¬ T ⊆ S := fun hsub ↦
      hST (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨t, htT, htS⟩ := Finset.not_subset.mp hnot
    have hprod_zero :
        (∏ i ∈ Finset.univ \ S, ∏ j : Fin n, (a (e j) - a i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htS⟩) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (e.symm ⟨t, htT⟩)) ?_
      simp
    rw [hprod_zero, zero_mul]

/-- Kronecker delta property of `symmLagrangeBasis` for `evalOnSortedFinset`. -/
theorem evalOnSortedFinset_symmLagrangeBasis_eq_ite [LinearOrder ι] {a : ι → K}
    (ha : Function.Injective a) {S T : Finset ι} (hS : S.card = n) (hT : T.card = n) :
    evalOnSortedFinset (symmLagrangeBasis (n := n) a S) a T = if S = T then 1 else 0 := by
  let f₀ : Fin n → T := fun j ↦ ⟨T.orderEmbOfFin hT j, T.orderEmbOfFin_mem hT j⟩
  have hf₀_inj : Function.Injective f₀ := fun i j hij ↦
    (T.orderEmbOfFin hT).injective (congrArg Subtype.val hij)
  let e : Fin n ≃ T :=
    Equiv.ofBijective f₀
      ((Fintype.bijective_iff_injective_and_card f₀).mpr ⟨hf₀_inj, by simp [hT]⟩)
  rw [evalOnSortedFinset_of_card_eq _ _ hT]
  exact eval_symmLagrangeBasis_eq_ite ha hS e

end SymmLagrangeBasis

section Uniqueness

private lemma eval_finSuccEquiv_C_eq_zero_iff_dvd {n : ℕ} {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin (n + 1)) K) (c : K) :
    Polynomial.eval (C c) (finSuccEquiv K n f) = 0 ↔ X 0 - C c ∣ f := by
  have hC : finSuccEquiv K n (C c) = Polynomial.C (C c) := by
    simp [finSuccEquiv_apply]
  rw [← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(finSuccEquiv K n).symm q, ?_⟩
    apply (finSuccEquiv K n).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, map_sub, finSuccEquiv_X_zero, hC, hq]
  · rintro ⟨q, hq⟩
    refine ⟨finSuccEquiv K n q, ?_⟩
    rw [hq, map_mul, map_sub, finSuccEquiv_X_zero, hC]

private lemma eval_eval_finSuccEquiv_C {n : ℕ} {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin (n + 1)) K) (c : K) (x : Fin n → K) :
    eval x (Polynomial.eval (C c) (finSuccEquiv K n f)) = eval (Fin.cons c x) f := by
  rw [eval_eq_eval_mv_eval']
  have h := Polynomial.eval_map_apply (f := eval x) (p := finSuccEquiv K n f) (x := C c)
  rw [eval_C] at h
  exact h.symm

private lemma isSymmetric_eval_finSuccEquiv_C {n : ℕ} {K : Type*} [CommRing K]
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsSymmetric) (c : K) :
    (Polynomial.eval (C c) (finSuccEquiv K n f)).IsSymmetric := by
  intro σ
  let σ' : Equiv.Perm (Fin (n + 1)) :=
    { toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
      invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
      left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
      right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
  have hmap :
      Polynomial.map (rename (R := K) σ).toRingHom (finSuccEquiv K n f) =
        finSuccEquiv K n (rename σ' f) := by
    have hhom :
        (Polynomial.mapRingHom (rename (R := K) σ).toRingHom).comp
            (finSuccEquiv K n).toRingHom =
          (finSuccEquiv K n).toRingHom.comp (rename (R := K) σ').toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
      · simp [finSuccEquiv_apply]
      · refine Fin.cases ?_ ?_ i
        · simp [σ', finSuccEquiv_X_zero]
        · intro j
          simp [σ', finSuccEquiv_X_succ]
    exact RingHom.congr_fun hhom f
  have hev := Polynomial.eval_map_apply
    (f := (rename (R := K) σ).toRingHom) (p := finSuccEquiv K n f) (x := C c)
  change (rename (R := K) σ).toRingHom (Polynomial.eval (C c) (finSuccEquiv K n f)) = _
  rw [← hev, hmap, hf σ']
  simp

private lemma degreeOf_eval_finSuccEquiv_C_le {n d : ℕ} {K : Type*} [CommRing K]
    {f : MvPolynomial (Fin (n + 1)) K} (hdeg : ∀ j : Fin (n + 1), f.degreeOf j ≤ d)
    (c : K) (j : Fin n) :
    (Polynomial.eval (C c) (finSuccEquiv K n f)).degreeOf j ≤ d := by
  rw [Polynomial.eval_eq_sum]
  refine (degreeOf_sum_le j _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro i _
  refine (degreeOf_mul_le j _ _).trans ?_
  rw [← map_pow, degreeOf_C, add_zero]
  exact (degreeOf_coeff_finSuccEquiv f j i).trans (hdeg j.succ)

private lemma X_sub_C_dvd_of_subst_eq_zero {n : ℕ} {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin (n + 1)) K) (j₀ : Fin (n + 1)) (c : K)
    (h : eval₂Hom C (fun j ↦ if j = j₀ then C c else X j) p = 0) :
    X j₀ - C c ∣ p := by
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
  have hcomp :
      rename Fin.succ (Polynomial.eval (C c) (finSuccEquiv K n (rename τ p))) =
        rename τ (eval₂Hom C (fun j ↦ if j = j₀ then C c else X j) p) := by
    let lhsHom : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin (n + 1)) K :=
      ((rename (R := K) Fin.succ).toRingHom.comp (Polynomial.evalRingHom (C c))).comp
        ((finSuccEquiv K n).toRingHom.comp (rename (R := K) τ).toRingHom)
    let rhsHom : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin (n + 1)) K :=
      (rename (R := K) τ).toRingHom.comp (eval₂Hom C (fun j ↦ if j = j₀ then C c else X j))
    suffices hhom : lhsHom = rhsHom from RingHom.congr_fun hhom p
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · simp [lhsHom, rhsHom, finSuccEquiv_apply]
    · by_cases hj : j = j₀
      · subst hj
        simp [lhsHom, rhsHom, τ, finSuccEquiv_X_zero]
      · have hτ0 : τ j ≠ 0 := by
          intro h0
          apply hj
          have := τ.injective (h0.trans (Equiv.swap_apply_right 0 j₀).symm)
          exact this
        obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hτ0
        simp [lhsHom, rhsHom, hj, ← hk, finSuccEquiv_X_succ]
  rw [h, map_zero] at hcomp
  have heval0 : Polynomial.eval (C c) (finSuccEquiv K n (rename τ p)) = 0 := by
    apply rename_injective Fin.succ (Fin.succ_injective n)
    simpa using hcomp
  have hdvd : X 0 - C c ∣ rename τ p :=
    (eval_finSuccEquiv_C_eq_zero_iff_dvd (rename τ p) c).mp heval0
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨rename τ q, ?_⟩
  have hτp := congrArg (rename (R := K) τ) hq
  rw [rename_rename, map_mul, map_sub, rename_X, rename_C] at hτp
  have hτ2 : (τ : Fin (n + 1) → Fin (n + 1)) ∘ τ = id := by
    funext i
    simp [τ]
  rw [hτ2, rename_id_apply, Equiv.swap_apply_left] at hτp
  exact hτp

private lemma X_sub_C_ne_zero {σ K : Type*} [CommRing K] [Nontrivial K] (j : σ) (c : K) :
    (X j - C c : MvPolynomial σ K) ≠ 0 := by
  intro h
  have hev := congrArg (eval (fun _ : σ ↦ c + 1)) h
  simp at hev

private lemma prod_X_sub_C_dvd {n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (s : Finset (Fin (n + 1))) (c : K) {f : MvPolynomial (Fin (n + 1)) K}
    (hf : ∀ j ∈ s, X j - C c ∣ f) :
    (∏ j ∈ s, (X j - C c)) ∣ f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j₀ s hj₀ ih =>
    obtain ⟨q, hq⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have hj₀_dvd : X j₀ - C c ∣ (∏ j ∈ s, (X j - C c)) * q := by
      rw [← hq]
      exact hf j₀ (Finset.mem_insert_self j₀ s)
    let φ : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin (n + 1)) K :=
      eval₂Hom C (fun j ↦ if j = j₀ then C c else X j)
    have hφ_zero : φ ((∏ j ∈ s, (X j - C c)) * q) = 0 := by
      obtain ⟨r, hr⟩ := hj₀_dvd
      rw [hr, map_mul, map_sub]
      simp [φ]
    have hφ_prod : φ (∏ j ∈ s, (X j - C c)) = ∏ j ∈ s, (X j - C c) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
      simp [φ, hne]
    rw [map_mul, hφ_prod] at hφ_zero
    have hprod_ne : (∏ j ∈ s, (X j - C c)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      exact fun j _ ↦ X_sub_C_ne_zero j c
    have hφq : φ q = 0 := (mul_eq_zero.mp hφ_zero).resolve_left hprod_ne
    obtain ⟨q', hq'⟩ := X_sub_C_dvd_of_subst_eq_zero q j₀ c hφq
    refine ⟨q', ?_⟩
    rw [hq, hq', Finset.prod_insert hj₀]
    ring

private lemma degreeOf_X_sub_C_self {σ K : Type*} [CommRing K] [Nontrivial K] (j : σ) (c : K) :
    (X j - C c : MvPolynomial σ K).degreeOf j = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · simpa using degreeOf_X_sub_C_le j j c
  · have hmem : Finsupp.single j 1 ∈ (X j - C c : MvPolynomial σ K).support := by
      rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_X, coeff_C]
      simp
    simpa using monomial_le_degreeOf j hmem

private lemma eq_zero_of_eval_finset_eq_zero_aux {K : Type*} [CommRing K] [IsDomain K] :
    ∀ n d : ℕ, ∀ {f : MvPolynomial (Fin n) K},
      f.IsSymmetric →
      (∀ j : Fin n, f.degreeOf j ≤ d) →
      ∀ {a : Fin (n + d) → K}, Function.Injective a →
      (∀ S : Finset (Fin (n + d)), S.card = n → evalOnSortedFinset f a S = 0) →
      f = 0 := by
  intro n
  induction n with
  | zero =>
    intro d f _ _ a _ heval
    have h0 := heval ∅ Finset.card_empty
    rw [evalOnSortedFinset_of_card_eq _ _ Finset.card_empty] at h0
    have hfC : f = C (isEmptyRingEquiv K (Fin 0) f) := by
      rw [← isEmptyRingEquiv_symm_apply, RingEquiv.symm_apply_apply]
    rw [hfC] at h0 ⊢
    rw [eval_C] at h0
    rw [h0, map_zero]
  | succ n ihn =>
    intro d
    induction d with
    | zero =>
      intro f _ hdeg a _ heval
      have hfC : f = C (f.coeff 0) := by
        ext m
        by_cases hm : m = 0
        · simp [hm]
        · have hnot : m ∉ f.support := by
            intro hmem
            apply hm
            ext j
            have hle := (monomial_le_degreeOf j hmem).trans (hdeg j)
            simp [Nat.le_zero.mp hle]
          rw [mem_support_iff, not_not] at hnot
          simp [hnot, coeff_C, hm]
      have huniv : evalOnSortedFinset f a Finset.univ = 0 :=
        heval Finset.univ (by simp)
      rw [hfC, evalOnSortedFinset_C _ _ (by simp)] at huniv
      rw [hfC, huniv, map_zero]
    | succ d ihd =>
      intro f hf hdeg a ha heval
      let c : K := a 0
      let g : MvPolynomial (Fin n) K := Polynomial.eval (C c) (finSuccEquiv K n f)
      have hg_sym : g.IsSymmetric := isSymmetric_eval_finSuccEquiv_C hf c
      have hg_deg : ∀ j : Fin n, g.degreeOf j ≤ d + 1 :=
        degreeOf_eval_finSuccEquiv_C_le hdeg c
      let emb₁ : Fin (n + (d + 1)) ↪ Fin ((n + 1) + (d + 1)) :=
        (finCongr (by omega : n + (d + 1) = (n + 1) + d)).toEmbedding.trans
          (Fin.succEmb ((n + 1) + d))
      let a₁ : Fin (n + (d + 1)) → K := a ∘ emb₁
      have ha₁ : Function.Injective a₁ := ha.comp emb₁.injective
      have hg_eval : ∀ S' : Finset (Fin (n + (d + 1))), S'.card = n →
          evalOnSortedFinset g a₁ S' = 0 := by
        intro S' hS'
        let S : Finset (Fin ((n + 1) + (d + 1))) := insert 0 (S'.map emb₁)
        have h0_not_mem : (0 : Fin ((n + 1) + (d + 1))) ∉ S'.map emb₁ := by
          simp [emb₁]
        have hS_card : S.card = n + 1 := by
          simp [S, Finset.card_insert_of_notMem h0_not_mem, hS']
        let f₀ : Fin (n + 1) → S :=
          Fin.cases ⟨0, Finset.mem_insert_self 0 _⟩
            (fun j ↦ ⟨emb₁ (S'.orderEmbOfFin hS' j),
              Finset.mem_insert_of_mem
                (Finset.mem_map_of_mem emb₁ (S'.orderEmbOfFin_mem hS' j))⟩)
        have hf₀_inj : Function.Injective f₀ := by
          intro i j
          refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
          · intro _
            rfl
          · intro j' hij
            exfalso
            have hv := congrArg Subtype.val hij
            simp [f₀, emb₁] at hv
            exact Fin.succ_ne_zero _ hv.symm
          · intro i' hij
            exfalso
            have hv := congrArg Subtype.val hij
            simp [f₀, emb₁] at hv
          · intro i' j' hij
            have hv := congrArg Subtype.val hij
            simp only [f₀, Fin.cases_succ] at hv
            exact congrArg Fin.succ
              ((S'.orderEmbOfFin hS').injective (emb₁.injective hv))
        let e : Fin (n + 1) ≃ S :=
          Equiv.ofBijective f₀
            ((Fintype.bijective_iff_injective_and_card f₀).mpr ⟨hf₀_inj, by simp [hS_card]⟩)
        rw [evalOnSortedFinset_of_card_eq _ _ hS', eval_eval_finSuccEquiv_C]
        have hvec : Fin.cons c (fun j : Fin n ↦ a₁ (S'.orderEmbOfFin hS' j)) =
            fun j : Fin (n + 1) ↦ a (e j) := by
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [e, f₀, c]
          · intro j'
            simp [e, f₀, a₁]
        rw [hvec, hf.evalOnSortedFinset_eq_eval_equiv a S e]
        exact heval S hS_card
      have hg_zero : g = 0 := ihn (d + 1) hg_sym hg_deg ha₁ hg_eval
      have hdvd0 : X 0 - C c ∣ f := (eval_finSuccEquiv_C_eq_zero_iff_dvd f c).mp hg_zero
      have hdvd_all : ∀ j : Fin (n + 1), X j - C c ∣ f := by
        intro j
        obtain ⟨q, hq⟩ := hdvd0
        refine ⟨rename (Equiv.swap 0 j) q, ?_⟩
        have hswap := congrArg (rename (R := K) (Equiv.swap 0 j)) hq
        rw [hf (Equiv.swap 0 j), map_mul, map_sub, rename_X, rename_C,
          Equiv.swap_apply_left] at hswap
        exact hswap
      obtain ⟨h, hf_eq⟩ := prod_X_sub_C_dvd Finset.univ c (fun j _ ↦ hdvd_all j)
      let P : MvPolynomial (Fin (n + 1)) K := ∏ j : Fin (n + 1), (X j - C c)
      have hP_ne : P ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        exact fun j _ ↦ X_sub_C_ne_zero j c
      have hP_sym : P.IsSymmetric := by
        intro σ
        simp only [P, map_prod, map_sub, rename_X, rename_C]
        exact Equiv.prod_comp σ (fun j : Fin (n + 1) ↦ X j - C c)
      have hh_sym : h.IsSymmetric := by
        intro σ
        apply mul_left_cancel₀ hP_ne
        calc
          P * rename σ h = rename σ P * rename σ h := by rw [hP_sym σ]
          _ = rename σ (P * h) := (map_mul _ _ _).symm
          _ = rename σ f := by rw [← hf_eq]
          _ = f := hf σ
          _ = P * h := hf_eq
      have hh_deg : ∀ j : Fin (n + 1), h.degreeOf j ≤ d := by
        intro j
        by_cases hh0 : h = 0
        · simp [hh0]
        · have hmul_deg : f.degreeOf j = P.degreeOf j + h.degreeOf j := by
            rw [hf_eq]
            exact degreeOf_mul_eq hP_ne hh0
          have hP_deg : 1 ≤ P.degreeOf j := by
            rw [degreeOf_prod_eq Finset.univ _ (fun i _ ↦ X_sub_C_ne_zero i c)]
            have hle : (X j - C c : MvPolynomial (Fin (n + 1)) K).degreeOf j ≤
                ∑ i : Fin (n + 1), (X i - C c).degreeOf j :=
              Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ (X i - C c).degreeOf j)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            rw [degreeOf_X_sub_C_self] at hle
            exact hle
          have hf_deg := hdeg j
          omega
      let a₂ : Fin ((n + 1) + d) → K := a ∘ Fin.succ
      have ha₂ : Function.Injective a₂ := ha.comp (Fin.succ_injective _)
      have hh_eval : ∀ S : Finset (Fin ((n + 1) + d)), S.card = n + 1 →
          evalOnSortedFinset h a₂ S = 0 := by
        intro S hS
        let T : Finset (Fin ((n + 1) + (d + 1))) := S.map (Fin.succEmb ((n + 1) + d))
        have hT : T.card = n + 1 := by simp [T, hS]
        have hord :
            (fun j : Fin (n + 1) ↦ Fin.succ (S.orderEmbOfFin hS j)) =
              T.orderEmbOfFin hT := by
          refine Finset.orderEmbOfFin_unique hT ?_ ?_
          · intro j
            exact Finset.mem_map_of_mem (Fin.succEmb ((n + 1) + d)) (S.orderEmbOfFin_mem hS j)
          · exact (Fin.strictMono_succ (n := (n + 1) + d)).comp (S.orderEmbOfFin hS).strictMono
        have hfT : evalOnSortedFinset f a T = 0 := heval T hT
        rw [hf_eq, evalOnSortedFinset_mul] at hfT
        have hPT_ne : evalOnSortedFinset P a T ≠ 0 := by
          rw [evalOnSortedFinset_of_card_eq _ _ hT]
          simp only [P, map_prod, map_sub, eval_X, eval_C]
          rw [Finset.prod_ne_zero_iff]
          intro j _
          rw [← hord]
          refine sub_ne_zero.mpr fun heq ↦ ?_
          have h0 : Fin.succ (S.orderEmbOfFin hS j) = 0 := ha heq
          exact Fin.succ_ne_zero _ h0
        have hhT : evalOnSortedFinset h a T = 0 := (mul_eq_zero.mp hfT).resolve_left hPT_ne
        rw [evalOnSortedFinset_of_card_eq _ _ hT, ← hord] at hhT
        rw [evalOnSortedFinset_of_card_eq _ _ hS]
        exact hhT
      have hh_zero : h = 0 := ihd hh_sym hh_deg ha₂ hh_eval
      rw [hf_eq, hh_zero, mul_zero]

/-- **Uniqueness theorem for symmetric polynomial interpolation**: over an integral domain `K`,
a symmetric polynomial in `n` variables of partial degree at most `d` in each variable that
vanishes on all `n`-element subsets of `n + d` distinct nodes must be identically zero. -/
theorem IsSymmetric.eq_zero_of_eval_finset_eq_zero {n d : ℕ} {K : Type*}
    [CommRing K] [IsDomain K] {f : MvPolynomial (Fin n) K}
    (hf : f.IsSymmetric) (hdeg : ∀ j : Fin n, f.degreeOf j ≤ d)
    {a : Fin (n + d) → K} (ha : Function.Injective a)
    (heval : ∀ S : Finset (Fin (n + d)), S.card = n → evalOnSortedFinset f a S = 0) :
    f = 0 :=
  eq_zero_of_eval_finset_eq_zero_aux n d hf hdeg ha heval

end Uniqueness

section Interpolation

/-- **Chen--Louck Lagrange interpolation for symmetric polynomials**: over any field `K`,
a symmetric polynomial `f` in `n` variables of partial degree at most `d` in each variable is
uniquely reconstructed from its evaluations on all `n`-element subsets of `n + d` distinct
nodes `a 0, ..., a (n + d - 1)`. -/
theorem symmetric_lagrange_interpolation {n d : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin n) K} (hf : f.IsSymmetric)
    (hdeg : ∀ j : Fin n, f.degreeOf j ≤ d)
    {a : Fin (n + d) → K} (ha : Function.Injective a) :
    f = ∑ S ∈ (Finset.univ : Finset (Fin (n + d))).powersetCard n,
      C (evalOnSortedFinset f a S) * symmLagrangeBasis a S := by
  set g : MvPolynomial (Fin n) K :=
    ∑ S ∈ (Finset.univ : Finset (Fin (n + d))).powersetCard n,
      C (evalOnSortedFinset f a S) * symmLagrangeBasis a S
  have hg_sym : g.IsSymmetric := by
    rw [← mem_symmetricSubalgebra]
    refine Subalgebra.sum_mem _ fun S _ ↦ Subalgebra.mul_mem _ ?_ ?_
    · exact IsSymmetric.C _
    · exact isSymmetric_symmLagrangeBasis a S
  have hg_deg : ∀ j : Fin n, g.degreeOf j ≤ d := by
    intro j
    refine (degreeOf_sum_le j _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro S hS
    refine (degreeOf_mul_le j _ _).trans ?_
    rw [degreeOf_C, zero_add]
    exact degreeOf_symmLagrangeBasis_le a (Finset.mem_powersetCard.mp hS).2 j
  have hdiff_deg : ∀ j : Fin n, (f - g).degreeOf j ≤ d := by
    intro j
    rw [sub_eq_add_neg]
    refine (degreeOf_add_le j f (-g)).trans (max_le (hdeg j) ?_)
    have hneg : (-g).degreeOf j = g.degreeOf j := by
      simp [degreeOf_eq_sup]
    rw [hneg]
    exact hg_deg j
  have hdiff_eval : ∀ T : Finset (Fin (n + d)), T.card = n →
      evalOnSortedFinset (f - g) a T = 0 := by
    intro T hT
    rw [evalOnSortedFinset_sub, evalOnSortedFinset_sum]
    have hsum :
        (∑ S ∈ (Finset.univ : Finset (Fin (n + d))).powersetCard n,
          evalOnSortedFinset (C (evalOnSortedFinset f a S) * symmLagrangeBasis (n := n) a S) a T) =
        evalOnSortedFinset f a T := by
      have hcongr :
          (∑ S ∈ (Finset.univ : Finset (Fin (n + d))).powersetCard n,
            evalOnSortedFinset
              (C (evalOnSortedFinset f a S) * symmLagrangeBasis (n := n) a S) a T) =
          ∑ S ∈ (Finset.univ : Finset (Fin (n + d))).powersetCard n,
            if S = T then evalOnSortedFinset f a S else 0 := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [evalOnSortedFinset_mul, evalOnSortedFinset_C _ _ hT,
          evalOnSortedFinset_symmLagrangeBasis_eq_ite ha (Finset.mem_powersetCard.mp hS).2 hT]
        split_ifs <;> simp
      rw [hcongr, Finset.sum_ite_eq']
      have hmem : T ∈ (Finset.univ : Finset (Fin (n + d))).powersetCard n :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩
      simp [hmem]
    rw [hsum, sub_self]
  exact sub_eq_zero.mp
    ((hf.sub hg_sym).eq_zero_of_eval_finset_eq_zero hdiff_deg ha hdiff_eval)

/-- Pointwise evaluation form of the Chen--Louck symmetric Lagrange interpolation identity. -/
theorem eval_eq_sum_symmetric_lagrange_interpolation {n d : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin n) K} (hf : f.IsSymmetric)
    (hdeg : ∀ j : Fin n, f.degreeOf j ≤ d)
    {a : Fin (n + d) → K} (ha : Function.Injective a) (x : Fin n → K) :
    eval x f = ∑ S ∈ (Finset.univ : Finset (Fin (n + d))).powersetCard n,
      evalOnSortedFinset f a S *
        ∏ i ∈ Finset.univ \ S, (∏ j : Fin n, (x j - a i)) / (∏ s ∈ S, (a s - a i)) := by
  conv_lhs => rw [symmetric_lagrange_interpolation hf hdeg ha]
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [symmLagrangeBasis, map_mul, map_prod, map_sub, eval_C, eval_X]
  rw [← div_eq_mul_inv, Finset.prod_div_distrib]

/-- Specialization of `eval_eq_sum_symmetric_lagrange_interpolation` to `n = 1`, recovering
classical univariate Lagrange interpolation at `1 + d` distinct nodes. -/
theorem symmetric_lagrange_interpolation_one {d : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin 1) K} (hdeg : f.degreeOf 0 ≤ d)
    {a : Fin (1 + d) → K} (ha : Function.Injective a) (x : K) :
    eval (fun _ ↦ x) f = ∑ k : Fin (1 + d),
      eval (fun _ ↦ a k) f * ∏ i ∈ Finset.univ.erase k, (x - a i) / (a k - a i) := by
  have hf : f.IsSymmetric := fun e ↦ by
    have he : e = 1 := Subsingleton.elim e 1
    simp [he]
  have hdeg' : ∀ j : Fin 1, f.degreeOf j ≤ d := fun j ↦ by
    simpa [Subsingleton.elim j 0] using hdeg
  rw [eval_eq_sum_symmetric_lagrange_interpolation hf hdeg' ha (fun _ ↦ x)]
  rw [Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcard : ({k} : Finset (Fin (1 + d))).card = 1 := Finset.card_singleton k
  have hev : evalOnSortedFinset f a {k} = eval (fun _ : Fin 1 ↦ a k) f := by
    rw [evalOnSortedFinset_of_card_eq _ _ hcard]
    simp [Finset.orderEmbOfFin_singleton]
  have hsdiff : (Finset.univ : Finset (Fin (1 + d))) \ {k} = Finset.univ.erase k := by
    ext i
    simp [and_comm]
  simp only [Function.Embedding.coeFn_mk, hev, hsdiff, Finset.prod_singleton,
    Fin.prod_univ_one]

end Interpolation

end MvPolynomial
