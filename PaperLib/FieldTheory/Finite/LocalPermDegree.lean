module

public import PaperLib.FieldTheory.Finite.MultivariatePerm

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# Reduced Multivariate Vanishing and Degree Bounds for Local Permutation Polynomials

This module establishes the reduced vanishing principle for multivariate polynomials over finite
fields and the Gutierrez–Jiménez Urroz coordinate and total-degree bounds for reduced local
permutation polynomials (`MvPolynomial.IsLocalPermutation`):

1. **Multivariate reduced vanishing (`MvPolynomial.eq_zero_of_degreeOf_lt_of_eval_eq_zero`)**:
   any $f \in F[\sigma]$ over a finite field $F$ with $\deg_i(f) < |F|$ for all $i \in \sigma$
   that vanishes identically on $F^\sigma$ is the zero polynomial.
2. **Coordinate and total-degree bounds**:
   - `MvPolynomial.degreeOf_le_card_sub_two`: for $|F| \ge 3$, every reduced local permutation
     polynomial $f \in F[\sigma]$ satisfies $\deg_i(f) \le |F| - 2$ for every $i \in \sigma$.
   - `MvPolynomial.totalDegree_le_one_of_isLocalPermutation`: for $|F| \in \{2, 3\}$, every
     reduced local permutation polynomial $f \in F[\sigma]$ is affine linear
     ($\mathrm{totalDegree}(f) \le 1$).
   - `MvPolynomial.totalDegree_le_of_isLocalPermutation`: for $|F| \ge 3$ and finite $\sigma$,
     every reduced local permutation polynomial $f \in F[\sigma]$ satisfies
     $\mathrm{totalDegree}(f) \le |\sigma| (|F| - 2)$.
3. **Sharpness of reducedness**:
   - `MvPolynomial.isLocalPermutation_X_pow_card` and `MvPolynomial.totalDegree_X_pow_card`:
     $X_0^{|F|} \in F[X_0]$ is an unreduced local permutation polynomial of total degree $|F|$.

## Main declarations

- `MvPolynomial.eq_zero_of_degreeOf_lt_of_eval_eq_zero`
- `MvPolynomial.degreeOf_le_card_sub_two`
- `MvPolynomial.totalDegree_le_one_of_isLocalPermutation`
- `MvPolynomial.totalDegree_le_of_isLocalPermutation`
- `MvPolynomial.isLocalPermutation_X_pow_card`, `MvPolynomial.totalDegree_X_pow_card`

## References

* Neranga Fernando, Bhitali Kousik, *A further study of polynomial $g_{n,q}$ over finite
  fields*, arXiv:2606.01037 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

open scoped Polynomial

namespace MvPolynomial

section DegreeBounds

private lemma eval_fin_cons_eq_cases {F : Type*} [CommSemiring F] {n : ℕ}
    (r : F) (y : Fin n → F) (P : Polynomial (MvPolynomial (Fin n) F)) :
    MvPolynomial.eval (Fin.cons r y) ((MvPolynomial.finSuccEquiv F n).symm P) =
      MvPolynomial.eval y (Polynomial.eval (MvPolynomial.C r) P) := by
  have hcons : Fin.cons r y =
      @Fin.cases n (fun _ ↦ F) (MvPolynomial.eval y (MvPolynomial.C r)) y := by
    ext i; refine Fin.cases (by simp) (fun _ ↦ rfl) i
  rw [hcons, ← MvPolynomial.eval_polynomial_eval_finSuccEquiv, AlgEquiv.apply_symm_apply]

private lemma fin_eq_zero_of_degreeOf_lt_of_eval_eq_zero {F : Type*} [Field F] [Fintype F] :
    ∀ {n : ℕ} {f : MvPolynomial (Fin n) F},
      (∀ i, f.degreeOf i < Fintype.card F) →
      (∀ x : Fin n → F, MvPolynomial.eval x f = 0) →
      f = 0
  | 0, f, _, heval => by
    have hf0 : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.eq_C_of_isEmpty f
    have h0 : f.coeff 0 = 0 := by
      have h1 := heval 0
      rw [hf0] at h1
      simpa using h1
    rw [hf0, h0, map_zero]
  | n + 1, f, hdeg, heval => by
    apply (MvPolynomial.finSuccEquiv F n).injective
    rw [map_zero]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [Polynomial.coeff_zero]
    refine fin_eq_zero_of_degreeOf_lt_of_eval_eq_zero (fun j ↦ ?_) (fun x ↦ ?_)
    · rw [MvPolynomial.degreeOf_lt_iff Fintype.card_pos]
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.finSuccEquiv_coeff_coeff,
        ← MvPolynomial.mem_support_iff] at hm
      have hlt := (MvPolynomial.degreeOf_lt_iff Fintype.card_pos).mp (hdeg j.succ) _ hm
      simpa using hlt
    · let P : F[X] := (MvPolynomial.finSuccEquiv F n f).map (MvPolynomial.eval x)
      have hPdeg : P.degree < #(Finset.univ : Finset F) := by
        rw [Finset.card_univ]
        by_cases hP0 : P = 0
        · rw [hP0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt]
          exact Polynomial.natDegree_map_le.trans_lt
            ((MvPolynomial.natDegree_finSuccEquiv f).symm ▸ hdeg 0)
      have hPzero : P = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
        Finset.univ hPdeg fun r _ ↦ by
          have h2 : P.eval r = P.eval (MvPolynomial.eval x (MvPolynomial.C r)) := by simp
          rw [h2]
          dsimp only [P]
          rw [Polynomial.eval_map_apply,
            ← eval_fin_cons_eq_cases r x (MvPolynomial.finSuccEquiv F n f),
            (MvPolynomial.finSuccEquiv F n).symm_apply_apply]
          exact heval (Fin.cons r x)
      have hcoeff := congrArg (fun q : F[X] ↦ q.coeff k) hPzero
      simpa [P] using hcoeff

private lemma degreeOf_rename_le_of_injective {σ τ F : Type*} [CommSemiring F]
    {φ : σ → τ} (hφ : Function.Injective φ) (g : MvPolynomial σ F) (i : σ) :
    g.degreeOf i ≤ (MvPolynomial.rename φ g).degreeOf (φ i) := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hm' : m.mapDomain φ ∈ (MvPolynomial.rename φ g).support := by
    rw [MvPolynomial.support_rename_of_injective hφ]; exact Finset.mem_image_of_mem _ hm
  have hle := MvPolynomial.monomial_le_degreeOf (φ i) hm'
  rwa [Finsupp.mapDomain_apply_of_injective hφ m i] at hle

private lemma eval_extend_eq {σ τ F : Type*} [CommSemiring F]
    {φ : σ → τ} (hφ : Function.Injective φ) (g : MvPolynomial σ F) (x : σ → F) :
    MvPolynomial.eval (Function.extend φ x (fun _ ↦ 0)) (MvPolynomial.rename φ g) =
      MvPolynomial.eval x g := by
  have hx : (fun i ↦ Function.extend φ x (fun _ ↦ 0) (φ i)) = x :=
    _root_.funext fun i ↦ hφ.extend_apply x (fun _ ↦ 0) i
  rw [MvPolynomial.eval_rename, Function.comp_def, hx]

/-- **Multivariate reduced vanishing lemma**: over a finite field $F$ of cardinality $q$, any
polynomial $f \in F[\sigma]$ with $\deg_i(f) < q$ for every $i \in \sigma$ that vanishes at every
point of $F^\sigma$ is identically zero. -/
theorem eq_zero_of_degreeOf_lt_of_eval_eq_zero {σ F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial σ F} (hdeg : ∀ i, f.degreeOf i < Fintype.card F)
    (heval : ∀ x : σ → F, MvPolynomial.eval x f = 0) : f = 0 := by
  obtain ⟨n, φ, hφ, g, rfl⟩ := MvPolynomial.exists_fin_rename f
  suffices g = 0 by rw [this, map_zero]
  exact fin_eq_zero_of_degreeOf_lt_of_eval_eq_zero
    (fun i ↦ (degreeOf_rename_le_of_injective hφ g i).trans_lt (hdeg (φ i)))
    (fun x ↦ (eval_extend_eq hφ g x).symm.trans (heval _))

private def optionRemoveEquiv {σ : Type*} [DecidableEq σ] (i : σ) :
    Option {j : σ // j ≠ i} ≃ σ where
  toFun o := o.elim i Subtype.val
  invFun j := if h : j = i then none else some ⟨j, h⟩
  left_inv o := by cases o with | none => simp | some j => simp [j.property]
  right_inv j := by
    dsimp only
    split_ifs with h
    · exact h.symm
    · rfl

private lemma optionRemoveEquiv_symm_self {σ : Type*} [DecidableEq σ] (i : σ) :
    (optionRemoveEquiv i).symm i = none :=
  dite_eq_left rfl

private lemma optionRemoveEquiv_symm_ne {σ : Type*} [DecidableEq σ] {i j : σ} (h : j ≠ i) :
    (optionRemoveEquiv i).symm j = some ⟨j, h⟩ :=
  dite_eq_right h

private lemma map_eval_optionEquivLeft_eq_slicePoly {σ F : Type*} [DecidableEq σ] [Field F]
    (f : MvPolynomial σ F) (i : σ) (b : {j : σ // j ≠ i} → F) (x : F) :
    Polynomial.eval x
        ((MvPolynomial.optionEquivLeft F {j : σ // j ≠ i}
          (MvPolynomial.rename (optionRemoveEquiv i).symm f)).map (MvPolynomial.eval b)) =
      (slicePoly f i (fun k ↦ Option.elim ((optionRemoveEquiv i).symm k) 0 b)).eval x := by
  rw [← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, eval_slicePoly]
  exact congrArg (fun φ : σ → F ↦ MvPolynomial.eval φ f)
    (_root_.funext fun k ↦ by
      dsimp only [Function.comp_def]
      by_cases hk : k = i
      · subst hk; simp [optionRemoveEquiv_symm_self]
      · simp [optionRemoveEquiv_symm_ne hk, hk])

private lemma degreeOf_coeff_optionEquivLeft_le {σ F : Type*} [DecidableEq σ] [Field F]
    (f : MvPolynomial σ F) (i : σ) (d : ℕ) (j : {k : σ // k ≠ i}) :
    ((MvPolynomial.optionEquivLeft F {k : σ // k ≠ i}
      (MvPolynomial.rename (optionRemoveEquiv i).symm f)).coeff d).degreeOf j ≤
      f.degreeOf j.val := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_coeff_optionEquivLeft,
    MvPolynomial.support_rename_of_injective (optionRemoveEquiv i).symm.injective,
    Finset.mem_image] at hm
  obtain ⟨d', hd', hd'_eq⟩ := hm
  have hle := MvPolynomial.monomial_le_degreeOf j.val hd'
  have hdj : d' j.val = m j := by
    calc d' j.val
        = (d'.mapDomain (optionRemoveEquiv i).symm) ((optionRemoveEquiv i).symm j.val) :=
          (Finsupp.mapDomain_apply_of_injective (optionRemoveEquiv i).symm.injective d' j.val).symm
      _ = (m.optionElim d) (some j) := by rw [hd'_eq, optionRemoveEquiv_symm_ne j.property]
      _ = m j := Finsupp.optionElim_apply_some d m j
  rwa [hdj] at hle

private lemma natDegree_optionEquivLeft_rename_le {σ F : Type*} [DecidableEq σ] [Field F]
    (f : MvPolynomial σ F) (i : σ) :
    (MvPolynomial.optionEquivLeft F {j : σ // j ≠ i}
      (MvPolynomial.rename (optionRemoveEquiv i).symm f)).natDegree ≤ f.degreeOf i := by
  rw [MvPolynomial.natDegree_optionEquivLeft, MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.support_rename_of_injective (optionRemoveEquiv i).symm.injective,
    Finset.mem_image] at hm
  obtain ⟨d', hd', rfl⟩ := hm
  have hle := MvPolynomial.monomial_le_degreeOf i hd'
  rwa [← optionRemoveEquiv_symm_self i,
    Finsupp.mapDomain_apply_of_injective (optionRemoveEquiv i).symm.injective d' i]

private lemma comapDomain_mem_support_coeff_optionEquivLeft {σ F : Type*} [DecidableEq σ] [Field F]
    (f : MvPolynomial σ F) (i : σ) (k : ℕ) {d : σ →₀ ℕ} (hd : d ∈ f.support) (hdk : d i = k) :
    d.comapDomain Subtype.val Subtype.val_injective.injOn ∈
      ((MvPolynomial.optionEquivLeft F {j : σ // j ≠ i}
        (MvPolynomial.rename (optionRemoveEquiv i).symm f)).coeff k).support := by
  let m : {j : σ // j ≠ i} →₀ ℕ := d.comapDomain Subtype.val Subtype.val_injective.injOn
  have hm_eq : m.optionElim k = d.mapDomain (optionRemoveEquiv i).symm := by
    ext o
    cases o with
    | none =>
      rw [← optionRemoveEquiv_symm_self i,
        Finsupp.mapDomain_apply_of_injective (optionRemoveEquiv i).symm.injective d i,
        optionRemoveEquiv_symm_self i]
      simp [hdk]
    | some j =>
      rw [← optionRemoveEquiv_symm_ne j.property,
        Finsupp.mapDomain_apply_of_injective (optionRemoveEquiv i).symm.injective d j.val,
        optionRemoveEquiv_symm_ne j.property]
      simp [m]
  rw [MvPolynomial.mem_support_coeff_optionEquivLeft, hm_eq]
  change d.mapDomain (optionRemoveEquiv i).symm ∈
    (MvPolynomial.rename (optionRemoveEquiv i).symm f).support
  rw [MvPolynomial.support_rename_of_injective (optionRemoveEquiv i).symm.injective]
  exact Finset.mem_image_of_mem _ hd

/-- Over a finite field $F$ of cardinality $q \ge 3$, every reduced local permutation polynomial
$f \in F[\sigma]$ ($\forall i, \deg_i(f) < q$) satisfies $\deg_i(f) \le q - 2$ for every
$i \in \sigma$. -/
theorem degreeOf_le_card_sub_two {σ F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) {f : MvPolynomial σ F}
    (hred : ∀ i, f.degreeOf i < Fintype.card F) (hf : f.IsLocalPermutation) (i : σ) :
    f.degreeOf i ≤ Fintype.card F - 2 := by
  classical
  let q := Fintype.card F
  let τ := {j : σ // j ≠ i}
  let P := MvPolynomial.optionEquivLeft F τ (MvPolynomial.rename (optionRemoveEquiv i).symm f)
  have hP_deg : P.natDegree < q :=
    (natDegree_optionEquivLeft_rename_le f i).trans_lt (hred i)
  have hcoeff0 : P.coeff (q - 1) = 0 := by
    refine eq_zero_of_degreeOf_lt_of_eval_eq_zero (fun j ↦
      (degreeOf_coeff_optionEquivLeft_le f i (q - 1) j).trans_lt (hred j.val)) fun b ↦ ?_
    let a : σ → F := fun k ↦ Option.elim ((optionRemoveEquiv i).symm k) 0 b
    let Q : F[X] := P.map (MvPolynomial.eval b)
    have hQ_deg : Q.degree < (Polynomial.X ^ q - Polynomial.X : F[X]).degree := by
      have h1 : 1 < q := by omega
      rw [Polynomial.degree_X_pow_sub_X h1]
      by_cases hQ0 : Q = 0
      · rw [hQ0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hQ0, Nat.cast_lt]
        exact Polynomial.natDegree_map_le.trans_lt hP_deg
    have hmonic : (Polynomial.X ^ q - Polynomial.X : F[X]).Monic := by
      have h1 : (1 : WithBot ℕ) < q := by exact_mod_cast (by omega : 1 < q)
      exact Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt h1)
    have hmod : Q %ₘ (Polynomial.X ^ q - Polynomial.X) = Q :=
      (Polynomial.modByMonic_eq_self_iff hmonic).mpr hQ_deg
    have hsum_zero : ∑ x : F, Q.eval x = 0 := by
      have heq : ∑ x : F, Q.eval x = ∑ x : F, (slicePoly f i a).eval x ^ 1 :=
        Finset.sum_congr rfl fun x _ ↦ by
          simpa [Q, a] using map_eval_optionEquivLeft_eq_slicePoly f i b x
      rw [heq]
      exact (FiniteField.isPermutation_iff_sum_eval_pow.mp (hf i a)).1 1 le_rfl (by omega)
    rw [FiniteField.sum_eval_eq_neg_coeff_modByMonic, hmod, neg_eq_zero] at hsum_zero
    simpa [Q] using hsum_zero
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  have hd_lt : d i < q := (MvPolynomial.degreeOf_lt_iff Fintype.card_pos).mp (hred i) d hd
  by_contra! hgt
  have hdi : d i = q - 1 := by omega
  have hm_supp := comapDomain_mem_support_coeff_optionEquivLeft f i (q - 1) hd hdi
  change _ ∈ (P.coeff (q - 1)).support at hm_supp
  rw [hcoeff0, MvPolynomial.support_zero] at hm_supp
  exact Finset.notMem_empty _ hm_supp

private lemma fin_totalDegree_eq_zero_of_degreeOf_le_one_of_eval_ne_zero
    {F : Type*} [Field F] [Finite F] :
    ∀ {n : ℕ} {A : MvPolynomial (Fin n) F},
      (∀ j, A.degreeOf j ≤ 1) →
      (∀ y : Fin n → F, MvPolynomial.eval y A ≠ 0) →
      A.totalDegree = 0
  | 0, A, _, _ => by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C]; exact MvPolynomial.eq_C_of_isEmpty A
  | n + 1, A, hdeg, hne => by
    let _ := Fintype.ofFinite F
    let P := MvPolynomial.finSuccEquiv F n A
    let U := P.coeff 1
    let V := P.coeff 0
    have hPdeg : P.natDegree ≤ 1 := (MvPolynomial.natDegree_finSuccEquiv A).symm ▸ hdeg 0
    have hcoeff_le : ∀ (c : ℕ) (j : Fin n), (P.coeff c).degreeOf j ≤ 1 := fun c j ↦ by
      rw [MvPolynomial.degreeOf_le_iff]
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.finSuccEquiv_coeff_coeff,
        ← MvPolynomial.mem_support_iff] at hm
      simpa using (MvPolynomial.monomial_le_degreeOf j.succ hm).trans (hdeg j.succ)
    have hP_eq : P = Polynomial.C V + Polynomial.C U * Polynomial.X := by
      ext k
      rcases k with _ | _ | k
      · simp [V]
      · simp [U]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 2)]
    have hU0 : U = 0 := by
      refine eq_zero_of_degreeOf_lt_of_eval_eq_zero
        (fun j ↦ (hcoeff_le 1 j).trans_lt Fintype.one_lt_card) fun y ↦ ?_
      by_contra hu
      let r : F := -(MvPolynomial.eval y V) * (MvPolynomial.eval y U)⁻¹
      apply hne (Fin.cons r y)
      rw [← (MvPolynomial.finSuccEquiv F n).symm_apply_apply A,
        eval_fin_cons_eq_cases r y P, hP_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        map_add, map_mul, MvPolynomial.eval_C, r]
      field_simp [hu]; ring
    have hVne : ∀ y : Fin n → F, MvPolynomial.eval y V ≠ 0 := fun y ↦ by
      have h := hne (Fin.cons 0 y)
      rw [← (MvPolynomial.finSuccEquiv F n).symm_apply_apply A,
        eval_fin_cons_eq_cases 0 y P, hP_eq, hU0] at h
      simpa using h
    have hVtd : V.totalDegree = 0 :=
      fin_totalDegree_eq_zero_of_degreeOf_le_one_of_eval_ne_zero (hcoeff_le 0) hVne
    have hc : V = MvPolynomial.C (V.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hVtd
    have hA : A = MvPolynomial.C (V.coeff 0) := by
      apply (MvPolynomial.finSuccEquiv F n).injective
      change P = MvPolynomial.finSuccEquiv F n (MvPolynomial.C (V.coeff 0))
      rw [hP_eq, hU0, hc]
      simpa [MvPolynomial.algebraMap_eq] using
        ((MvPolynomial.finSuccEquiv F n).commutes (V.coeff 0)).symm
    rw [hA, MvPolynomial.totalDegree_C]

private lemma totalDegree_eq_zero_of_degreeOf_le_one_of_eval_ne_zero
    {σ F : Type*} [Field F] [Finite F] {A : MvPolynomial σ F}
    (hdeg : ∀ j, A.degreeOf j ≤ 1) (hne : ∀ y : σ → F, MvPolynomial.eval y A ≠ 0) :
    A.totalDegree = 0 := by
  obtain ⟨n, φ, hφ, A₀, rfl⟩ := MvPolynomial.exists_fin_rename A
  refine le_antisymm ((MvPolynomial.totalDegree_rename_le φ A₀).trans_eq ?_) (Nat.zero_le _)
  exact fin_totalDegree_eq_zero_of_degreeOf_le_one_of_eval_ne_zero
    (fun j ↦ (degreeOf_rename_le_of_injective hφ A₀ j).trans (hdeg (φ j)))
    (fun y ↦ by rw [← eval_extend_eq hφ A₀ y]; exact hne _)

/-- **Linear LPP bound for $q \in \{2, 3\}$**: over a finite field $F$ with $|F| = 2$ or $|F| = 3$,
every reduced local permutation polynomial $f \in F[\sigma]$ ($\forall i, \deg_i(f) < |F|$) has
total degree at most $1$. -/
theorem totalDegree_le_one_of_isLocalPermutation {σ F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 2 ∨ Fintype.card F = 3) {f : MvPolynomial σ F}
    (hred : ∀ i, f.degreeOf i < Fintype.card F) (hf : f.IsLocalPermutation) :
    f.totalDegree ≤ 1 := by
  classical
  have hdeg1 : ∀ i, f.degreeOf i ≤ 1 := fun i ↦ by
    rcases hq with h2 | h3
    · have := hred i; omega
    · have := degreeOf_le_card_sub_two (by omega) hred hf i; omega
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd ↦ ?_
  by_contra! hgt
  have hd_one : ∀ i ∈ d.support, d i = 1 := fun i hi ↦ by
    have hle := (MvPolynomial.monomial_le_degreeOf i hd).trans (hdeg1 i)
    have hne : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    omega
  have hcard : 1 < #d.support := by
    by_contra! hle1
    have hle_sum : d.sum (fun _ e ↦ e) ≤ 1 := by
      rw [Finsupp.sum, Finset.sum_congr rfl fun i hi ↦ hd_one i hi, Finset.sum_const, smul_eq_mul,
        mul_one]
      exact hle1
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := Finset.one_lt_card.mp hcard
  let τ := {j : σ // j ≠ i₁}
  let P := MvPolynomial.optionEquivLeft F τ (MvPolynomial.rename (optionRemoveEquiv i₁).symm f)
  let U := P.coeff 1
  have hP_deg : P.natDegree ≤ 1 :=
    (natDegree_optionEquivLeft_rename_le f i₁).trans (hdeg1 i₁)
  have hU_td : U.totalDegree = 0 := by
    refine totalDegree_eq_zero_of_degreeOf_le_one_of_eval_ne_zero
      (fun j ↦ (degreeOf_coeff_optionEquivLeft_le f i₁ 1 j).trans (hdeg1 j.val)) fun b ↦ ?_
    intro hb0
    let a : σ → F := fun k ↦ Option.elim ((optionRemoveEquiv i₁).symm k) 0 b
    let Q : F[X] := P.map (MvPolynomial.eval b)
    have hQ_deg : Q.natDegree ≤ 1 := Polynomial.natDegree_map_le.trans hP_deg
    have hQ1 : Q.coeff 1 = 0 := by simpa [Q, U] using hb0
    have hQ_const : ∀ x : F, Q.eval x = Q.coeff 0 := fun x ↦ by
      rw [Polynomial.eval_eq_sum_range' (by omega : Q.natDegree < 2),
        Finset.sum_range_succ, Finset.sum_range_one]
      simp [hQ1]
    have hslice_eq : (slicePoly f i₁ a).eval 0 = (slicePoly f i₁ a).eval 1 := by
      rw [← map_eval_optionEquivLeft_eq_slicePoly f i₁ b 0,
        ← map_eval_optionEquivLeft_eq_slicePoly f i₁ b 1]
      change Q.eval 0 = Q.eval 1
      rw [hQ_const 0, hQ_const 1]
    exact zero_ne_one ((hf i₁ a).1 hslice_eq)
  let m : τ →₀ ℕ := d.comapDomain Subtype.val Subtype.val_injective.injOn
  have hm_supp : m ∈ U.support :=
    comapDomain_mem_support_coeff_optionEquivLeft f i₁ 1 hd (hd_one i₁ hi₁)
  have hm_pos : 1 ≤ U.totalDegree := by
    have hm1 : 1 ≤ m ⟨i₂, hi₁₂.symm⟩ := by simp [m, hd_one i₂ hi₂]
    have hle_m : m ⟨i₂, hi₁₂.symm⟩ ≤ m.sum (fun _ e ↦ e) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr (by omega))
    exact hm1.trans (hle_m.trans (MvPolynomial.le_totalDegree hm_supp))
  omega

/-- **General LPP degree bound** for $q \ge 3$: over a finite field $F$ of cardinality $q \ge 3$ and
a finite variable type $\sigma$, every reduced local permutation polynomial $f \in F[\sigma]$
($\forall i, \deg_i(f) < q$) satisfies $\mathrm{totalDegree}(f) \le |\sigma| (q - 2)$. -/
theorem totalDegree_le_of_isLocalPermutation {σ F : Type*} [Field F] [Fintype F] [Fintype σ]
    (hq : 3 ≤ Fintype.card F) {f : MvPolynomial σ F}
    (hred : ∀ i, f.degreeOf i < Fintype.card F) (hf : f.IsLocalPermutation) :
    f.totalDegree ≤ Fintype.card σ * (Fintype.card F - 2) := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  calc ∑ i : σ, d i
      ≤ ∑ _i : σ, (Fintype.card F - 2) := Finset.sum_le_sum fun i _ ↦
        (MvPolynomial.monomial_le_degreeOf i hd).trans (degreeOf_le_card_sub_two hq hred hf i)
    _ = Fintype.card σ * (Fintype.card F - 2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end DegreeBounds

section SharpnessWitnesses

/-- Sharpness of the reducedness hypothesis $\deg_i(f) < q$ in the LPP degree bounds: over any
finite field $F$, $X_0^{|F|} \in F[X_0]$ is a local permutation polynomial of total degree $|F|$. -/
theorem isLocalPermutation_X_pow_card {F : Type*} [Field F] [Fintype F] :
    (MvPolynomial.X 0 ^ Fintype.card F : MvPolynomial (Fin 1) F).IsLocalPermutation := by
  rw [← isLocalPermutation_fin_one_iff, Polynomial.isPermutation_iff]
  have heval : (fun x : F ↦
      (MvPolynomial.uniqueAlgEquiv F (Fin 1) (MvPolynomial.X 0 ^ Fintype.card F)).eval x) = id := by
    ext x
    have h1 : (MvPolynomial.uniqueAlgEquiv F (Fin 1) (MvPolynomial.X 0 ^ Fintype.card F)).eval x =
        MvPolynomial.eval (fun _ : Fin 1 ↦ x) (MvPolynomial.X 0 ^ Fintype.card F) :=
      MvPolynomial.eval₂_uniqueAlgEquiv
        (R := F) (S := F) (σ := Fin 1) (φ := RingHom.id F) (a := fun _ ↦ x)
    rw [h1]; simp [FiniteField.pow_card]
  rw [heval]
  exact Function.bijective_id

/-- The univariate monomial $X_0^{|F|} \in F[X_0]$ has total degree $|F|$. -/
theorem totalDegree_X_pow_card {F : Type*} [Field F] [Fintype F] :
    (MvPolynomial.X 0 ^ Fintype.card F : MvPolynomial (Fin 1) F).totalDegree = Fintype.card F :=
  MvPolynomial.totalDegree_X_pow 0 (Fintype.card F)


end SharpnessWitnesses

end MvPolynomial
