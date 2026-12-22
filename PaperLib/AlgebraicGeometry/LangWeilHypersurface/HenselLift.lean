module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.MvPolynomial.Fin.Two

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Explicit Polynomial-Recursive Hensel Lifting for 2-Plane Slices

This module provides the power-series Hensel lifting machinery used in the effective Bertini
irreducibility criterion (`EffectiveBertini`):

1. **Bivariate equivalence with `X_0` outer** (`mvToBivX`): identifies `A[X_0, X_1]` with
   `A[Y][X]` (`X = X_0`, `Y = X_1`), with exact coefficient and degree bounds.
2. **2-plane slices** (`sliceMv`, `sliceXY`, `fiberPoly`): restricts a hypersurface polynomial
   `f ∈ K[X_0, …, X_m]` along the affine 2-plane `(x, w + y · u)`, preserving monicity, degree,
   and functoriality under arbitrary `K`-algebra homomorphisms.
3. **Diagonal homogeneity** (`IsDiagHomog`, `IsSeriesDiagHomog`): tracks homogeneity of degree `t`
   in the direction parameters `U = (U_0, …, U_{m-1})` for the `Y^t`-coefficient of polynomials and
   formal power series over `K[U]`.
4. **Explicit polynomial-recursive Hensel lift** (`henselPoly`, `henselSeries`): lifts any simple
   root `α` of `P(X, 0)` to a formal power series root `α(Y) ∈ A⟦Y⟧` of `P(X, Y)` via structural
   recursion on `ℕ`, yielding functoriality under arbitrary ring homomorphisms and diagonal
   homogeneity in `U` automatically.
5. **Linear factorization over domains** (`eq_prod_X_sub_C_of_monic_of_roots`): any monic degree-`d`
   polynomial over an integral domain `D` with `d` distinct roots factors as `∏ r, (X - C (s r))`.
-/

public section

open scoped Polynomial

namespace MvPolynomial

/-! ### 1. Bivariate equivalence `A[X_0, X_1] ≃ₐ[A] A[Y][X]` -/

section BivEquiv

/-- Algebra equivalence `A[X_0, X_1] ≃ₐ[A] A[Y][X]` sending `X_0 ↦ X` (outer) and `X_1 ↦ C Y`
(inner). -/
noncomputable def mvToBivX (A : Type*) [CommSemiring A] :
    MvPolynomial (Fin 2) A ≃ₐ[A] Polynomial (Polynomial A) :=
  (MvPolynomial.renameEquiv A (Equiv.swap (0 : Fin 2) 1)).trans
    (Polynomial.Bivariate.equivMvPolynomial A).symm

@[simp]
lemma mvToBivX_C {A : Type*} [CommSemiring A] (a : A) :
    mvToBivX A (C a) = Polynomial.C (Polynomial.C a) := by
  simp [mvToBivX, Polynomial.Bivariate.equivMvPolynomial_symm_C]

@[simp]
lemma mvToBivX_X_zero {A : Type*} [CommSemiring A] :
    mvToBivX A (X 0) = Polynomial.X := by
  simp [mvToBivX, Polynomial.Bivariate.equivMvPolynomial_symm_X_1]

@[simp]
lemma mvToBivX_X_one {A : Type*} [CommSemiring A] :
    mvToBivX A (X 1) = Polynomial.C Polynomial.X := by
  simp [mvToBivX, Polynomial.Bivariate.equivMvPolynomial_symm_X_0]

lemma mvToBivX_monomial {A : Type*} [CommSemiring A] (s : Fin 2 →₀ ℕ) (a : A) :
    mvToBivX A (monomial s a) =
      Polynomial.C (Polynomial.C a * Polynomial.X ^ (s 1)) * Polynomial.X ^ (s 0) := by
  have hprod : monomial s a = C a * X 0 ^ (s 0) * X 1 ^ (s 1) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, mul_assoc]
  rw [hprod, map_mul, map_mul, map_pow, map_pow, mvToBivX_C, mvToBivX_X_zero, mvToBivX_X_one]
  rw [← Polynomial.C_pow, mul_right_comm, ← Polynomial.C_mul]

lemma coeff_coeff_mvToBivX {A : Type*} [CommSemiring A] (p : MvPolynomial (Fin 2) A) (i j : ℕ) :
    ((mvToBivX A p).coeff i).coeff j =
      p.coeff (Finsupp.single 0 i + Finsupp.single 1 j) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [mvToBivX_monomial, Polynomial.coeff_C_mul_X_pow, coeff_monomial]
    by_cases hi : i = s 0
    · subst hi
      simp only [↓reduceIte, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j = s 1
      · subst hj
        have hEq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
          ext k; fin_cases k <;> simp
        rw [← hEq]; simp
      · have hne : Finsupp.single 0 (s 0) + Finsupp.single 1 j ≠ s := fun h ↦
          hj (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)
        simp [hj, hne]
    · have hne : Finsupp.single 0 i + Finsupp.single 1 j ≠ s := fun h ↦
        hi (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h)
      simp [hi, hne]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]
    have h := Finsupp.ext_iff.mp (AddMonoidAlgebra.coeff_add p q)
      (Finsupp.single 0 i + Finsupp.single 1 j)
    rw [add_apply] at h
    exact h.symm

lemma mvToBivX_map {A B : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B)
    (p : MvPolynomial (Fin 2) A) :
    mvToBivX B (p.map φ) = (mvToBivX A p).map (Polynomial.mapRingHom φ) := by
  ext i j
  rw [coeff_coeff_mvToBivX, coeff_map, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map, coeff_coeff_mvToBivX]

lemma mvToBivX_natDegree_le {A : Type*} [CommSemiring A] (p : MvPolynomial (Fin 2) A) :
    (mvToBivX A p).natDegree ≤ p.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  ext j
  rw [coeff_coeff_mvToBivX, Polynomial.coeff_zero]
  by_contra hne
  have hmem : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j ∈ p.support :=
    mem_support_iff.mpr hne
  have hle := le_totalDegree hmem
  have hdeg : ((Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j).sum fun _ e ↦ e) = i + j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp
  omega

lemma mvToBivX_coeff_natDegree_le {A : Type*} [CommSemiring A] (p : MvPolynomial (Fin 2) A)
    (i : ℕ) : ((mvToBivX A p).coeff i).natDegree ≤ p.totalDegree - i := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_coeff_mvToBivX]
  by_contra hne
  have hmem : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j ∈ p.support :=
    mem_support_iff.mpr hne
  have hle := le_totalDegree hmem
  have hdeg : ((Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j).sum fun _ e ↦ e) = i + j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp
  omega

lemma mvToBivX_eval_zero_eq {A : Type*} [CommSemiring A] (p : MvPolynomial (Fin 2) A) :
    (mvToBivX A p).map (Polynomial.evalRingHom 0) =
      eval₂ Polynomial.C (Fin.cases Polynomial.X (fun _ ↦ 0)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Polynomial.map_mul, hp, eval₂_mul]
    cases k using Fin.cases with
    | zero => simp
    | succ j =>
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      rw [eval₂_X, Fin.cases_succ, mul_zero,
        show (Fin.succ (0 : Fin 1) : Fin 2) = 1 from rfl, mvToBivX_X_one]
      simp

end BivEquiv

/-! ### 2. Affine 2-plane slices `sliceMv`, `sliceXY`, and `fiberPoly` -/

section Slice

/-- Restrict `f ∈ K[X_0, …, X_m]` to the affine 2-plane `X_0 ↦ X_0`, `X_{j+1} ↦ w_j + u_j · X_1`
as a bivariate polynomial in `A[X_0, X_1]`. -/
noncomputable def sliceMv {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) K) (w u : Fin m → A) : MvPolynomial (Fin 2) A :=
  eval₂ (C.comp (algebraMap K A))
    (Fin.cases (X 0) (fun j ↦ C (w j) + C (u j) * X 1)) f

/-- Restrict `f ∈ K[X_0, …, X_m]` to the affine 2-plane `X_0 ↦ X`, `X_{j+1} ↦ w_j + u_j · Y`
as a polynomial in `A[Y][X]`. -/
noncomputable def sliceXY {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) K) (w u : Fin m → A) : Polynomial (Polynomial A) :=
  eval₂ (Polynomial.C.comp (Polynomial.C.comp (algebraMap K A)))
    (Fin.cases Polynomial.X
      (fun j ↦ Polynomial.C (Polynomial.C (w j) + Polynomial.C (u j) * Polynomial.X))) f

/-- Fiber polynomial `f(X, w_0, …, w_{m-1}) ∈ A[X]` obtained by setting `Y = 0` in `sliceXY`. -/
noncomputable def fiberPoly {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) K) (w : Fin m → A) : Polynomial A :=
  eval₂ (Polynomial.C.comp (algebraMap K A))
    (Fin.cases Polynomial.X (fun j ↦ Polynomial.C (w j))) f

lemma sliceXY_eq_eval₂ {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) K) (w u : Fin m → A) :
    sliceXY f w u =
      eval₂ (Polynomial.C.comp (Polynomial.C.comp (algebraMap K A)))
        (Fin.cases Polynomial.X
          (fun j ↦ Polynomial.C (Polynomial.C (w j) + Polynomial.C (u j) * Polynomial.X))) f := by
  rfl

lemma fiberPoly_eq_eval₂ {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) K) (w : Fin m → A) :
    fiberPoly f w =
      eval₂ (Polynomial.C.comp (algebraMap K A))
        (Fin.cases Polynomial.X (fun j ↦ Polynomial.C (w j))) f := by
  rfl

lemma mvToBivX_sliceMv {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) K) (w u : Fin m → A) :
    mvToBivX A (sliceMv f w u) = sliceXY f w u := by
  unfold sliceMv sliceXY
  change (mvToBivX A).toRingHom _ = _
  rw [hom_eval₂]
  congr 1
  · ext c; simp
  · ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [map_add, map_mul]

lemma eval_sliceMv {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) K) (w u : Fin m → A) (x y : A) :
    eval ![x, y] (sliceMv f w u) =
      aeval (Fin.cases x (fun j ↦ w j + u j * y)) f := by
  unfold sliceMv
  rw [aeval_def, hom_eval₂]
  congr 1
  · ext c; simp
  · ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp

lemma sliceMv_map {K A B : Type*} [CommSemiring K] [CommSemiring A] [CommSemiring B]
    [Algebra K A] [Algebra K B] {m : ℕ} (φ : A →ₐ[K] B)
    (f : MvPolynomial (Fin (m + 1)) K) (w u : Fin m → A) :
    (sliceMv f w u).map φ.toRingHom = sliceMv f (φ ∘ w) (φ ∘ u) := by
  unfold sliceMv
  rw [hom_eval₂]
  congr 1
  · ext c; simp
  · ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [map_add, map_mul]

lemma sliceXY_map {K A B : Type*} [CommSemiring K] [CommSemiring A] [CommSemiring B]
    [Algebra K A] [Algebra K B] {m : ℕ} (φ : A →ₐ[K] B)
    (f : MvPolynomial (Fin (m + 1)) K) (w u : Fin m → A) :
    (sliceXY f w u).map (Polynomial.mapRingHom φ.toRingHom) = sliceXY f (φ ∘ w) (φ ∘ u) := by
  rw [← mvToBivX_sliceMv, ← mvToBivX_map, sliceMv_map, mvToBivX_sliceMv]

lemma fiberPoly_map {K A B : Type*} [CommSemiring K] [CommSemiring A] [CommSemiring B]
    [Algebra K A] [Algebra K B] {m : ℕ} (φ : A →ₐ[K] B)
    (f : MvPolynomial (Fin (m + 1)) K) (w : Fin m → A) :
    (fiberPoly f w).map φ.toRingHom = fiberPoly f (φ ∘ w) := by
  unfold fiberPoly
  rw [← Polynomial.coe_mapRingHom, hom_eval₂]
  congr 1
  · ext c; simp
  · ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp

lemma sliceXY_map_eval_zero {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) K) (w u : Fin m → A) :
    (sliceXY f w u).map (Polynomial.evalRingHom 0) = fiberPoly f w := by
  unfold sliceXY fiberPoly
  rw [← Polynomial.coe_mapRingHom, hom_eval₂]
  congr 1
  · ext c; simp
  · ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp

private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (g : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
  have h := map_sum (Polynomial.lcoeff R n) g s
  simpa only [Polynomial.lcoeff_apply] using h

private lemma sliceXY_monomial {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {m : ℕ} (s : Fin (m + 1) →₀ ℕ) (c : K) (w u : Fin m → A) :
    sliceXY (monomial s c) w u =
      Polynomial.C (Polynomial.C (algebraMap K A c) *
        ∏ j : Fin m, (Polynomial.C (w j) + Polynomial.C (u j) * Polynomial.X) ^ (s j.succ)) *
        Polynomial.X ^ (s 0) := by
  unfold sliceXY
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, RingHom.comp_apply]
  simp_rw [← Polynomial.C_pow]
  rw [← map_prod Polynomial.C, mul_left_comm, ← Polynomial.C_mul, mul_comm (Polynomial.X ^ s 0)]

private lemma fin_succ_sum_eq_sum {m : ℕ} (s : Fin (m + 1) →₀ ℕ) :
    s 0 + ∑ j : Fin m, s j.succ = s.sum fun _ e ↦ e := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ]

lemma sliceXY_coeff_eq_zero_of_gt {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {m d : ℕ} {f : MvPolynomial (Fin (m + 1)) K} (hdeg : f.totalDegree ≤ d)
    (w u : Fin m → A) {k : ℕ} (hk : d < k) :
    (sliceXY f w u).coeff k = 0 := by
  conv_lhs => rw [f.as_sum]
  rw [sliceXY, eval₂_sum, poly_finset_sum_coeff]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  change (sliceXY (monomial s (f.coeff s)) w u).coeff k = 0
  rw [sliceXY_monomial, Polynomial.coeff_C_mul_X_pow]
  have hle : s 0 ≤ d := by
    have h1 := fin_succ_sum_eq_sum s
    have h2 : (s.sum fun _ e ↦ e) ≤ d := (le_totalDegree hs).trans hdeg
    omega
  simp [show k ≠ s 0 by omega]

lemma sliceXY_coeff_eq_one_of_monic {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {m d : ℕ} {f : MvPolynomial (Fin (m + 1)) K} (hdeg : f.totalDegree ≤ d)
    (hlead : f.coeff (Finsupp.single 0 d) = 1) (w u : Fin m → A) :
    (sliceXY f w u).coeff d = 1 := by
  conv_lhs => rw [f.as_sum]
  rw [sliceXY, eval₂_sum, poly_finset_sum_coeff]
  have hsingle : ∀ s ∈ f.support, s 0 = d → s = Finsupp.single 0 d := fun s hs hs0 ↦ by
    have h1 := fin_succ_sum_eq_sum s
    have h2 : (s.sum fun _ e ↦ e) ≤ d := (le_totalDegree hs).trans hdeg
    have hsum0 : ∑ j : Fin m, s j.succ = 0 := by omega
    ext i
    cases i using Fin.cases with
    | zero => simpa using hs0
    | succ j =>
      have hj0 : s j.succ = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_univ j)
      simpa using hj0
  by_cases hmem : Finsupp.single (0 : Fin (m + 1)) d ∈ f.support
  · rw [Finset.sum_eq_single (Finsupp.single 0 d)]
    · change (sliceXY (monomial (Finsupp.single 0 d) (f.coeff (Finsupp.single 0 d))) w u).coeff d
        = 1
      rw [sliceXY_monomial, Polynomial.coeff_C_mul_X_pow]
      simp [hlead]
    · intro s hs hne
      change (sliceXY (monomial s (f.coeff s)) w u).coeff d = 0
      rw [sliceXY_monomial, Polynomial.coeff_C_mul_X_pow]
      have hne0 : d ≠ s 0 := fun hd ↦ hne (hsingle s hs hd.symm)
      simp [hne0]
    · intro habs; exact absurd hmem habs
  · have h10 : (1 : K) = 0 := hlead.symm.trans (notMem_support_iff.mp hmem)
    have h10A : (1 : A) = 0 := by
      simpa using congrArg (algebraMap K A) h10
    have hsub : Subsingleton A := subsingleton_of_zero_eq_one h10A.symm
    exact Subsingleton.elim _ _

lemma sliceXY_natDegree_le {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {m d : ℕ} {f : MvPolynomial (Fin (m + 1)) K} (hdeg : f.totalDegree ≤ d) (w u : Fin m → A) :
    (sliceXY f w u).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦
    sliceXY_coeff_eq_zero_of_gt hdeg w u hk

lemma sliceXY_monic {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {m d : ℕ} {f : MvPolynomial (Fin (m + 1)) K} (hdeg : f.totalDegree ≤ d)
    (hlead : f.coeff (Finsupp.single 0 d) = 1) (w u : Fin m → A) :
    (sliceXY f w u).Monic := by
  nontriviality A
  have hle := sliceXY_natDegree_le hdeg w u
  have hge : d ≤ (sliceXY f w u).natDegree :=
    Polynomial.le_natDegree_of_ne_zero
      (by rw [sliceXY_coeff_eq_one_of_monic hdeg hlead]; exact one_ne_zero)
  have heq : (sliceXY f w u).natDegree = d := le_antisymm hle hge
  rw [Polynomial.Monic, Polynomial.leadingCoeff, heq]
  exact sliceXY_coeff_eq_one_of_monic hdeg hlead w u

lemma sliceXY_natDegree {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    [Nontrivial A] {m d : ℕ} {f : MvPolynomial (Fin (m + 1)) K} (hdeg : f.totalDegree ≤ d)
    (hlead : f.coeff (Finsupp.single 0 d) = 1) (w u : Fin m → A) :
    (sliceXY f w u).natDegree = d :=
  le_antisymm (sliceXY_natDegree_le hdeg w u)
    (Polynomial.le_natDegree_of_ne_zero
      (by rw [sliceXY_coeff_eq_one_of_monic hdeg hlead]; exact one_ne_zero))

lemma sliceXY_coeff_natDegree_le {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {m d : ℕ} {f : MvPolynomial (Fin (m + 1)) K} (hdeg : f.totalDegree ≤ d)
    (w u : Fin m → A) (k : ℕ) :
    ((sliceXY f w u).coeff k).natDegree ≤ d - k := by
  conv_lhs => rw [f.as_sum]
  rw [sliceXY, eval₂_sum, poly_finset_sum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  change ((sliceXY (monomial s (f.coeff s)) w u).coeff k).natDegree ≤ d - k
  rw [sliceXY_monomial, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · have hlin : ∀ j : Fin m,
        ((Polynomial.C (w j) + Polynomial.C (u j) * Polynomial.X) ^ (s j.succ)).natDegree ≤
          s j.succ := fun j ↦ by
      refine Polynomial.natDegree_pow_le.trans ?_
      have h1 : (Polynomial.C (w j) + Polynomial.C (u j) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      nlinarith
    have hprod : (∏ j : Fin m,
        (Polynomial.C (w j) + Polynomial.C (u j) * Polynomial.X) ^ (s j.succ)).natDegree ≤
          ∑ j : Fin m, s j.succ :=
      (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hlin j)
    have hmul : (Polynomial.C (algebraMap K A (f.coeff s)) *
        ∏ j : Fin m,
          (Polynomial.C (w j) + Polynomial.C (u j) * Polynomial.X) ^ (s j.succ)).natDegree
        ≤ ∑ j : Fin m, s j.succ :=
      (Polynomial.natDegree_C_mul_le _ _).trans hprod
    have h1 := fin_succ_sum_eq_sum s
    have h2 : (s.sum fun _ e ↦ e) ≤ d := (le_totalDegree hs).trans hdeg
    omega
  · simp

lemma fiberPoly_monic {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {m d : ℕ} {f : MvPolynomial (Fin (m + 1)) K} (hdeg : f.totalDegree ≤ d)
    (hlead : f.coeff (Finsupp.single 0 d) = 1) (w : Fin m → A) :
    (fiberPoly f w).Monic := by
  rw [← sliceXY_map_eval_zero f w (fun _ ↦ 0)]
  exact (sliceXY_monic hdeg hlead w (fun _ ↦ 0)).map _

lemma fiberPoly_natDegree {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    [Nontrivial A] {m d : ℕ} {f : MvPolynomial (Fin (m + 1)) K} (hdeg : f.totalDegree ≤ d)
    (hlead : f.coeff (Finsupp.single 0 d) = 1) (w : Fin m → A) :
    (fiberPoly f w).natDegree = d := by
  rw [← sliceXY_map_eval_zero f w (fun _ ↦ 0),
    (sliceXY_monic hdeg hlead w (fun _ ↦ 0)).natDegree_map]
  exact sliceXY_natDegree hdeg hlead w (fun _ ↦ 0)

lemma sliceMv_totalDegree_eq {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    [Nontrivial A] {m d : ℕ} {f : MvPolynomial (Fin (m + 1)) K} (hdeg : f.totalDegree ≤ d)
    (hlead : f.coeff (Finsupp.single 0 d) = 1) (w u : Fin m → A) :
    (sliceMv f w u).totalDegree = d := by
  apply le_antisymm
  · rw [totalDegree]
    refine Finset.sup_le fun s hs ↦ ?_
    by_contra hgt
    have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext k; fin_cases k <;> simp
    have hsum : s 0 + s 1 = s.sum fun _ e ↦ e := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    have h0 : (sliceMv f w u).coeff s = 0 := by
      rw [hs_eq, ← coeff_coeff_mvToBivX, mvToBivX_sliceMv]
      by_cases hc : d < s 0
      · rw [sliceXY_coeff_eq_zero_of_gt hdeg w u hc, Polynomial.coeff_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt
          ((sliceXY_coeff_natDegree_le hdeg w u (s 0)).trans_lt (by omega))
    exact (mem_support_iff.mp hs) h0
  · have hcoeff : (sliceMv f w u).coeff (Finsupp.single 0 d) = 1 := by
      have h0 : Finsupp.single (0 : Fin 2) d = Finsupp.single 0 d + Finsupp.single 1 0 := by
        simp
      rw [h0, ← coeff_coeff_mvToBivX, mvToBivX_sliceMv,
        sliceXY_coeff_eq_one_of_monic hdeg hlead w u, AddMonoidAlgebra.coeff_one_zero]
    have hmem : Finsupp.single (0 : Fin 2) d ∈ (sliceMv f w u).support :=
      mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    simpa using le_totalDegree hmem

end Slice

/-! ### 3. Diagonal homogeneity for polynomials and power series over `K[U]` -/

section DiagHomog

/-- A polynomial `q ∈ K[U][Y]` is *diagonally homogeneous* if for every `t : ℕ`, the `Y^t`-coeff
of `q` is homogeneous of degree `t` in `U`. -/
def IsDiagHomog {σ K : Type*} [CommSemiring K] (q : Polynomial (MvPolynomial σ K)) : Prop :=
  ∀ t : ℕ, (q.coeff t).IsHomogeneous t

/-- A formal power series `s ∈ K[U]⟦Y⟧` is *diagonally homogeneous* if for every `t : ℕ`, the
`Y^t`-coeff of `s` is homogeneous of degree `t` in `U`. -/
def IsSeriesDiagHomog {σ K : Type*} [CommSemiring K] (s : PowerSeries (MvPolynomial σ K)) : Prop :=
  ∀ t : ℕ, (PowerSeries.coeff t s).IsHomogeneous t

lemma IsSeriesDiagHomog.coeff_isHomogeneous {σ K : Type*} [CommSemiring K]
    {s : PowerSeries (MvPolynomial σ K)} (hs : IsSeriesDiagHomog s) (t : ℕ) :
    (PowerSeries.coeff t s).IsHomogeneous t := hs t

lemma isDiagHomog_zero {σ K : Type*} [CommSemiring K] :
    IsDiagHomog (0 : Polynomial (MvPolynomial σ K)) := fun t ↦ by
  simpa using isHomogeneous_zero σ K t

lemma isDiagHomog_C_C {σ K : Type*} [CommSemiring K] (c : K) :
    IsDiagHomog (Polynomial.C (C c : MvPolynomial σ K)) := fun t ↦ by
  cases t with
  | zero => simpa using isHomogeneous_C σ c
  | succ t => simpa using isHomogeneous_zero σ K (t + 1)

lemma isDiagHomog_one {σ K : Type*} [CommSemiring K] :
    IsDiagHomog (1 : Polynomial (MvPolynomial σ K)) := by
  simpa using isDiagHomog_C_C (σ := σ) (1 : K)

lemma isDiagHomog_C_mul_X_pow {σ K : Type*} [CommSemiring K] {p : MvPolynomial σ K} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    IsDiagHomog (Polynomial.C p * Polynomial.X ^ n) := fun t ↦ by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · exact h ▸ hp
  · exact isHomogeneous_zero σ K t

lemma isDiagHomog_add {σ K : Type*} [CommSemiring K] {p q : Polynomial (MvPolynomial σ K)}
    (hp : IsDiagHomog p) (hq : IsDiagHomog q) : IsDiagHomog (p + q) := fun t ↦ by
  rw [Polynomial.coeff_add]
  exact (hp t).add (hq t)

lemma isDiagHomog_sum {σ K ι : Type*} [CommSemiring K] (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ K)) (hf : ∀ i ∈ s, IsDiagHomog (f i)) :
    IsDiagHomog (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiagHomog_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isDiagHomog_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma isDiagHomog_mul {σ K : Type*} [CommSemiring K] {p q : Polynomial (MvPolynomial σ K)}
    (hp : IsDiagHomog p) (hq : IsDiagHomog q) : IsDiagHomog (p * q) := fun t ↦ by
  rw [Polynomial.coeff_mul]
  exact IsHomogeneous.sum _ _ _ fun x hx ↦ by
    have hsum : x.1 + x.2 = t := Finset.mem_antidiagonal.mp hx
    exact hsum ▸ (hp x.1).mul (hq x.2)

lemma isDiagHomog_pow {σ K : Type*} [CommSemiring K] {p : Polynomial (MvPolynomial σ K)}
    (hp : IsDiagHomog p) (n : ℕ) : IsDiagHomog (p ^ n) := by
  induction n with
  | zero => simpa using isDiagHomog_one
  | succ n ih =>
    rw [pow_succ]
    exact isDiagHomog_mul ih hp

lemma isDiagHomog_prod {σ K ι : Type*} [CommSemiring K] (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ K)) (hf : ∀ i ∈ s, IsDiagHomog (f i)) :
    IsDiagHomog (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiagHomog_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isDiagHomog_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma isDiagHomog_linear {σ K : Type*} [CommSemiring K] (c : K) (j : σ) :
    IsDiagHomog (Polynomial.C (C c : MvPolynomial σ K) +
      Polynomial.C (X j) * Polynomial.X) := by
  refine isDiagHomog_add (isDiagHomog_C_C c) ?_
  simpa using isDiagHomog_C_mul_X_pow (isHomogeneous_X K j)

lemma isDiagHomog_eval {σ K : Type*} [CommSemiring K]
    {Q : Polynomial (Polynomial (MvPolynomial σ K))} (hQ : ∀ i, IsDiagHomog (Q.coeff i))
    {S : Polynomial (MvPolynomial σ K)} (hS : IsDiagHomog S) :
    IsDiagHomog (Q.eval S) := by
  rw [Polynomial.eval_eq_sum_range]
  exact isDiagHomog_sum _ _ fun i _ ↦ isDiagHomog_mul (hQ i) (isDiagHomog_pow hS i)

lemma isDiagHomog_sliceXY_coeff {K : Type*} [CommSemiring K] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) K) (w : Fin m → K) (i : ℕ) :
    IsDiagHomog ((sliceXY f (C ∘ w) X).coeff i) := by
  have hsum : sliceXY f (C ∘ w) X =
      ∑ s ∈ f.support, sliceXY (monomial s (f.coeff s)) (C ∘ w) X := by
    conv_lhs => rw [f.as_sum]
    rw [sliceXY, eval₂_sum]
    rfl
  rw [hsum, poly_finset_sum_coeff]
  refine isDiagHomog_sum _ _ fun s _ ↦ ?_
  rw [sliceXY_monomial, Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · refine isDiagHomog_mul (isDiagHomog_C_C (f.coeff s))
      (isDiagHomog_prod _ _ fun j _ ↦ isDiagHomog_pow (isDiagHomog_linear (w j) j) _)
  · exact isDiagHomog_zero

lemma isDiagHomog_mul_coeff {σ K : Type*} [CommSemiring K]
    {A B : Polynomial (Polynomial (MvPolynomial σ K))}
    (hA : ∀ i, IsDiagHomog (A.coeff i)) (hB : ∀ i, IsDiagHomog (B.coeff i)) (k : ℕ) :
    IsDiagHomog ((A * B).coeff k) := by
  rw [Polynomial.coeff_mul]
  exact isDiagHomog_sum _ _ fun x _ ↦ isDiagHomog_mul (hA x.1) (hB x.2)

lemma isDiagHomog_pow_coeff {σ K : Type*} [CommSemiring K]
    {A : Polynomial (Polynomial (MvPolynomial σ K))}
    (hA : ∀ i, IsDiagHomog (A.coeff i)) (n k : ℕ) :
    IsDiagHomog ((A ^ n).coeff k) := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact isDiagHomog_one
    · exact isDiagHomog_zero
  | succ n ih =>
    rw [pow_succ]
    exact isDiagHomog_mul_coeff ih hA k

lemma isDiagHomog_comp_coeff {σ K : Type*} [CommSemiring K]
    {P A : Polynomial (Polynomial (MvPolynomial σ K))}
    (hP : ∀ i, IsDiagHomog (P.coeff i)) (hA : ∀ i, IsDiagHomog (A.coeff i)) (k : ℕ) :
    IsDiagHomog ((P.comp A).coeff k) := by
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, poly_finset_sum_coeff]
  refine isDiagHomog_sum _ _ fun i _ ↦ ?_
  rw [Polynomial.coeff_C_mul]
  exact isDiagHomog_mul (hP i) (isDiagHomog_pow_coeff hA i k)

lemma isDiagHomog_comp_X_add_C_coeff {σ K : Type*} [CommSemiring K]
    {P : Polynomial (Polynomial (MvPolynomial σ K))} (hP : ∀ i, IsDiagHomog (P.coeff i))
    (α₀ : K) (k : ℕ) :
    IsDiagHomog ((P.comp (Polynomial.X + Polynomial.C (Polynomial.C (C α₀)))).coeff k) := by
  refine isDiagHomog_comp_coeff hP (fun i ↦ ?_) k
  rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  cases i with
  | zero => simpa using isDiagHomog_C_C α₀
  | succ i =>
    cases i with
    | zero => simpa using isDiagHomog_one
    | succ i => simpa using isDiagHomog_zero

lemma isSeriesDiagHomog_zero {σ K : Type*} [CommSemiring K] :
    IsSeriesDiagHomog (0 : PowerSeries (MvPolynomial σ K)) := fun t ↦ by
  simpa using isHomogeneous_zero σ K t

lemma isSeriesDiagHomog_C_C {σ K : Type*} [CommSemiring K] (c : K) :
    IsSeriesDiagHomog (PowerSeries.C (C c : MvPolynomial σ K)) := fun t ↦ by
  cases t with
  | zero => simpa using isHomogeneous_C σ c
  | succ t => simpa using isHomogeneous_zero σ K (t + 1)

lemma isSeriesDiagHomog_one {σ K : Type*} [CommSemiring K] :
    IsSeriesDiagHomog (1 : PowerSeries (MvPolynomial σ K)) := by
  simpa using isSeriesDiagHomog_C_C (σ := σ) (1 : K)

lemma isSeriesDiagHomog_add {σ K : Type*} [CommSemiring K]
    {s₁ s₂ : PowerSeries (MvPolynomial σ K)}
    (h₁ : IsSeriesDiagHomog s₁) (h₂ : IsSeriesDiagHomog s₂) :
    IsSeriesDiagHomog (s₁ + s₂) := fun t ↦ by
  rw [map_add]
  exact (h₁ t).add (h₂ t)

lemma isSeriesDiagHomog_mul {σ K : Type*} [CommSemiring K]
    {s₁ s₂ : PowerSeries (MvPolynomial σ K)}
    (h₁ : IsSeriesDiagHomog s₁) (h₂ : IsSeriesDiagHomog s₂) :
    IsSeriesDiagHomog (s₁ * s₂) := fun t ↦ by
  rw [PowerSeries.coeff_mul]
  exact IsHomogeneous.sum _ _ _ fun x hx ↦ by
    have hsum : x.1 + x.2 = t := Finset.mem_antidiagonal.mp hx
    exact hsum ▸ (h₁ x.1).mul (h₂ x.2)

lemma isSeriesDiagHomog_pow {σ K : Type*} [CommSemiring K]
    {s : PowerSeries (MvPolynomial σ K)} (hs : IsSeriesDiagHomog s) (n : ℕ) :
    IsSeriesDiagHomog (s ^ n) := by
  induction n with
  | zero => simpa using isSeriesDiagHomog_one
  | succ n ih =>
    rw [pow_succ]
    exact isSeriesDiagHomog_mul ih hs

end DiagHomog

/-! ### 4. Explicit polynomial-recursive Hensel lifting -/

section Hensel

/-- Truncated polynomial Hensel lift of degree `≤ N` for a shifted polynomial `Q ∈ A[Y][X]` with
`(Q.coeff 0).coeff 0 = 0` and `(Q.coeff 1).coeff 0 * lam = 1`. Defined by pure structural
recursion on `N`, making functoriality and homogeneity immediate. -/
noncomputable def henselPoly {A : Type*} [CommRing A]
    (Q : Polynomial (Polynomial A)) (lam : A) : ℕ → Polynomial A
  | 0 => 0
  | N + 1 =>
    let S := henselPoly Q lam N
    S + Polynomial.C (-lam * (Q.eval S).coeff (N + 1)) * Polynomial.X ^ (N + 1)

lemma henselPoly_zero {A : Type*} [CommRing A] (Q : Polynomial (Polynomial A)) (lam : A) :
    henselPoly Q lam 0 = 0 := by rfl

lemma henselPoly_succ {A : Type*} [CommRing A] (Q : Polynomial (Polynomial A)) (lam : A) (N : ℕ) :
    henselPoly Q lam (N + 1) =
      henselPoly Q lam N +
        Polynomial.C (-lam * (Q.eval (henselPoly Q lam N)).coeff (N + 1)) *
          Polynomial.X ^ (N + 1) := by rfl

lemma henselPoly_coeff_zero {A : Type*} [CommRing A]
    (Q : Polynomial (Polynomial A)) (lam : A) (N : ℕ) :
    (henselPoly Q lam N).coeff 0 = 0 := by
  induction N with
  | zero => simp [henselPoly_zero]
  | succ N ih =>
    rw [henselPoly_succ, Polynomial.coeff_add, ih, Polynomial.coeff_C_mul_X_pow]
    simp

lemma henselPoly_coeff_of_gt {A : Type*} [CommRing A]
    (Q : Polynomial (Polynomial A)) (lam : A) {N k : ℕ} (hk : N < k) :
    (henselPoly Q lam N).coeff k = 0 := by
  induction N with
  | zero => simp [henselPoly_zero]
  | succ N ih =>
    rw [henselPoly_succ, Polynomial.coeff_add, ih (by omega), Polynomial.coeff_C_mul_X_pow]
    simp [show k ≠ N + 1 by omega]

lemma henselPoly_coeff_of_le {A : Type*} [CommRing A]
    (Q : Polynomial (Polynomial A)) (lam : A) {N k : ℕ} (hk : k ≤ N) :
    (henselPoly Q lam N).coeff k = (henselPoly Q lam k).coeff k := by
  induction N with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ N ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · rw [henselPoly_succ, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
      simp [show k ≠ N + 1 by omega, ih (by omega)]

lemma henselPoly_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (Q : Polynomial (Polynomial A)) (lam : A) (N : ℕ) :
    (henselPoly Q lam N).map φ =
      henselPoly (Q.map (Polynomial.mapRingHom φ)) (φ lam) N := by
  induction N with
  | zero => simp [henselPoly_zero]
  | succ N ih =>
    rw [henselPoly_succ, henselPoly_succ, Polynomial.map_add, ih, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul, map_neg]
    congr 3
    have hev : (Q.eval (henselPoly Q lam N)).map φ =
        (Q.map (Polynomial.mapRingHom φ)).eval ((henselPoly Q lam N).map φ) := by
      rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range,
        Polynomial.map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.coe_mapRingHom]
    rw [← Polynomial.coeff_map, hev, ih]

lemma isDiagHomog_henselPoly {σ K : Type*} [CommRing K]
    {Q : Polynomial (Polynomial (MvPolynomial σ K))} (hQ : ∀ i, IsDiagHomog (Q.coeff i))
    (lam₀ : K) (N : ℕ) :
    IsDiagHomog (henselPoly Q (C lam₀) N) := by
  induction N with
  | zero => simpa [henselPoly_zero] using isDiagHomog_zero
  | succ N ih =>
    rw [henselPoly_succ]
    refine isDiagHomog_add ih (isDiagHomog_C_mul_X_pow ?_)
    have hcoeff : ((Q.eval (henselPoly Q (C lam₀) N)).coeff (N + 1)).IsHomogeneous (N + 1) :=
      isDiagHomog_eval hQ ih (N + 1)
    rw [← map_neg]
    exact hcoeff.C_mul (-lam₀)

private lemma poly_pow_sub_pow_dvd {A : Type*} [CommRing A] {S T : Polynomial A} {N i : ℕ}
    (hS0 : S.coeff 0 = 0) (hT : Polynomial.X ^ (N + 1) ∣ T) (hi : 2 ≤ i) :
    Polynomial.X ^ (N + 2) ∣ (S + T) ^ i - S ^ i := by
  have hXS : Polynomial.X ∣ S := by
    rw [← pow_one Polynomial.X, Polynomial.X_pow_dvd_iff]
    intro d hd
    have hd0 : d = 0 := by omega
    subst hd0; exact hS0
  have hXT : Polynomial.X ∣ T :=
    dvd_trans (dvd_pow_self (Polynomial.X : Polynomial A) (Nat.succ_ne_zero N)) hT
  have hXST : Polynomial.X ∣ S + T := dvd_add hXS hXT
  have hgeom : (S + T) ^ i - S ^ i =
      T * ∑ j ∈ Finset.range i, (S + T) ^ j * S ^ (i - 1 - j) := by
    have h := geom_sum₂_mul (S + T) S i
    rw [add_sub_cancel_left] at h
    rw [← h, mul_comm]
  rw [hgeom, pow_succ]
  refine mul_dvd_mul hT ?_
  refine Finset.dvd_sum fun j hj ↦ ?_
  have hj_lt : j < i := Finset.mem_range.mp hj
  by_cases hj0 : j = 0
  · subst hj0
    rw [pow_zero, one_mul, Nat.sub_zero]
    exact dvd_pow hXS (by omega : i - 1 ≠ 0)
  · exact dvd_mul_of_dvd_left (dvd_pow hXST hj0) _

lemma henselPoly_eval_coeff_eq_zero {A : Type*} [CommRing A]
    {Q : Polynomial (Polynomial A)} {lam : A}
    (h0 : (Q.coeff 0).coeff 0 = 0) (h1 : (Q.coeff 1).coeff 0 * lam = 1) :
    ∀ N k : ℕ, k ≤ N → (Q.eval (henselPoly Q lam N)).coeff k = 0 := by
  intro N
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [henselPoly_zero, ← Polynomial.coeff_zero_eq_eval_zero]
    exact h0
  | succ N ih =>
    set S := henselPoly Q lam N
    set c : A := -lam * (Q.eval S).coeff (N + 1)
    set T : Polynomial A := Polynomial.C c * Polynomial.X ^ (N + 1)
    have hS0 : S.coeff 0 = 0 := henselPoly_coeff_zero Q lam N
    have hXT : Polynomial.X ^ (N + 1) ∣ T := ⟨Polynomial.C c, mul_comm _ _⟩
    have hdiff : ∀ k ≤ N + 1,
        (Q.eval (S + T)).coeff k =
          (Q.eval S).coeff k + (Q.coeff 1 * T).coeff k := by
      intro k hk
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      set M := max (Q.natDegree + 1) 2
      have hsum_eq : ∀ x : Polynomial A,
          ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * x ^ i =
            ∑ i ∈ Finset.range M, Q.coeff i * x ^ i := fun x ↦ by
        refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi ↦ ?_
        have hgt : Q.natDegree < i := by
          rw [Finset.mem_range] at hi; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      rw [hsum_eq (S + T), hsum_eq S, poly_finset_sum_coeff, poly_finset_sum_coeff]
      have hM2 : 2 ≤ M := le_max_right _ _
      have hsplit : ∀ f : ℕ → A,
          ∑ i ∈ Finset.range M, f i =
            f 0 + f 1 + ∑ i ∈ Finset.Ico 2 M, f i := fun f ↦ by
        have h12 : ∑ i ∈ Finset.range 2, f i + ∑ i ∈ Finset.Ico 2 M, f i =
            ∑ i ∈ Finset.range M, f i := by
          rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
          exact Finset.sum_Ico_consecutive f (Nat.zero_le 2) hM2
        rw [← h12, Finset.sum_range_succ, Finset.sum_range_one]
      rw [hsplit, hsplit]
      have htail : ∑ i ∈ Finset.Ico 2 M, (Q.coeff i * (S + T) ^ i).coeff k =
          ∑ i ∈ Finset.Ico 2 M, (Q.coeff i * S ^ i).coeff k := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
        have hdvd : Polynomial.X ^ (N + 2) ∣ Q.coeff i * ((S + T) ^ i - S ^ i) :=
          dvd_mul_of_dvd_right (poly_pow_sub_pow_dvd hS0 hXT hi2) _
        have hcoeff0 : (Q.coeff i * ((S + T) ^ i - S ^ i)).coeff k = 0 :=
          (Polynomial.X_pow_dvd_iff.mp hdvd) k (by omega)
        rw [mul_sub, Polynomial.coeff_sub] at hcoeff0
        exact sub_eq_zero.mp hcoeff0
      simp only [htail, pow_zero, pow_one, mul_add, Polynomial.coeff_add]
      ring
    have hTcoeff : ∀ k ≤ N + 1,
        (Q.coeff 1 * T).coeff k = if k = N + 1 then (Q.coeff 1).coeff 0 * c else 0 := fun k hk ↦ by
      rw [show Q.coeff 1 * T = (Q.coeff 1 * Polynomial.C c) * Polynomial.X ^ (N + 1) by
        simp [T, mul_assoc]]
      rw [Polynomial.coeff_mul_X_pow']
      split_ifs with hge hEq
      · have heq : k = N + 1 := by omega
        subst heq
        simp
      · omega
      · omega
      · rfl
    intro k hk
    rw [henselPoly_succ, hdiff k hk, hTcoeff k hk]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp only [↓reduceIte]
      have hcalc : (Q.eval S).coeff (N + 1) + (Q.coeff 1).coeff 0 * c =
          (1 - (Q.coeff 1).coeff 0 * lam) * (Q.eval S).coeff (N + 1) := by
        dsimp only [c]; ring
      rw [hcalc, h1, sub_self, zero_mul]
    · simp only [show k ≠ N + 1 by omega, ↓reduceIte, add_zero]
      exact ih k (by omega)

/-- Explicit formal power series Hensel lift `α(Y) ∈ A⟦Y⟧` of a simple root `α ∈ A` of `P(X, 0)`
with derivative inverse `lam ∈ A`. -/
noncomputable def henselSeries {A : Type*} [CommRing A]
    (P : Polynomial (Polynomial A)) (α lam : A) : PowerSeries A :=
  PowerSeries.C α +
    PowerSeries.mk fun k ↦
      (henselPoly (P.comp (Polynomial.X + Polynomial.C (Polynomial.C α))) lam k).coeff k

lemma constantCoeff_henselSeries {A : Type*} [CommRing A]
    (P : Polynomial (Polynomial A)) (α lam : A) :
    PowerSeries.constantCoeff (henselSeries P α lam) = α := by
  simp [henselSeries, henselPoly_zero]

lemma coeff_henselSeries_succ {A : Type*} [CommRing A]
    (P : Polynomial (Polynomial A)) (α lam : A) (k : ℕ) :
    PowerSeries.coeff (k + 1) (henselSeries P α lam) =
      (henselPoly (P.comp (Polynomial.X + Polynomial.C (Polynomial.C α))) lam (k + 1)).coeff
        (k + 1) := by
  simp [henselSeries, PowerSeries.coeff_mk]

lemma henselSeries_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (P : Polynomial (Polynomial A)) (α lam : A) :
    PowerSeries.map φ (henselSeries P α lam) =
      henselSeries (P.map (Polynomial.mapRingHom φ)) (φ α) (φ lam) := by
  ext k
  rw [PowerSeries.coeff_map]
  simp only [henselSeries, map_add, PowerSeries.coeff_C, PowerSeries.coeff_mk]
  have hQmap : (P.comp (Polynomial.X + Polynomial.C (Polynomial.C α))).map
      (Polynomial.mapRingHom φ) =
      (P.map (Polynomial.mapRingHom φ)).comp
        (Polynomial.X + Polynomial.C (Polynomial.C (φ α))) := by
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      Polynomial.coe_mapRingHom, Polynomial.map_C]
  have hpoly := henselPoly_map φ (P.comp (Polynomial.X + Polynomial.C (Polynomial.C α))) lam k
  have hc := congrArg (fun p : Polynomial B ↦ p.coeff k) hpoly
  rw [Polynomial.coeff_map, hQmap] at hc
  split_ifs <;> simp [hc]

lemma isSeriesDiagHomog_henselSeries {σ K : Type*} [CommRing K]
    {P : Polynomial (Polynomial (MvPolynomial σ K))} (hP : ∀ i, IsDiagHomog (P.coeff i))
    (α₀ lam₀ : K) :
    IsSeriesDiagHomog (henselSeries P (C α₀) (C lam₀)) := by
  refine isSeriesDiagHomog_add (isSeriesDiagHomog_C_C α₀) fun t ↦ ?_
  rw [PowerSeries.coeff_mk]
  exact isDiagHomog_henselPoly (isDiagHomog_comp_X_add_C_coeff hP α₀) lam₀ t t

private lemma eval_deriv_zero_eq_coeff_one {A : Type*} [CommRing A] (p : Polynomial A) :
    p.derivative.eval 0 = p.coeff 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp

private lemma hensel_shifted_hyp {A : Type*} [CommRing A]
    {P : Polynomial (Polynomial A)} {α lam : A}
    (hroot : (P.map (Polynomial.evalRingHom 0)).eval α = 0)
    (hder : (P.map (Polynomial.evalRingHom 0)).derivative.eval α * lam = 1) :
    let Q := P.comp (Polynomial.X + Polynomial.C (Polynomial.C α))
    (Q.coeff 0).coeff 0 = 0 ∧ (Q.coeff 1).coeff 0 * lam = 1 := by
  intro Q
  have hQ0 : Q.map (Polynomial.evalRingHom 0) =
      (P.map (Polynomial.evalRingHom 0)).comp (Polynomial.X + Polynomial.C α) := by
    dsimp only [Q]
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    simp
  constructor
  · have h := congrArg (fun p : Polynomial A ↦ p.coeff 0) hQ0
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero] at h
    rw [h, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simpa using hroot
  · have h := congrArg (fun p : Polynomial A ↦ p.coeff 1) hQ0
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero] at h
    rw [h, ← eval_deriv_zero_eq_coeff_one, Polynomial.derivative_comp, Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul, Polynomial.eval_comp]
    simpa using hder

lemma eval₂_henselSeries_eq_zero {A : Type*} [CommRing A]
    {P : Polynomial (Polynomial A)} {α lam : A}
    (hroot : (P.map (Polynomial.evalRingHom 0)).eval α = 0)
    (hder : (P.map (Polynomial.evalRingHom 0)).derivative.eval α * lam = 1) :
    P.eval₂ Polynomial.coeToPowerSeries.ringHom (henselSeries P α lam) = 0 := by
  set Q := P.comp (Polynomial.X + Polynomial.C (Polynomial.C α))
  set tail : PowerSeries A := PowerSeries.mk fun k ↦ (henselPoly Q lam k).coeff k
  have hshift := hensel_shifted_hyp hroot hder
  have heq : P.eval₂ Polynomial.coeToPowerSeries.ringHom (henselSeries P α lam) =
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom tail := by
    have h1 : henselSeries P α lam =
        (Polynomial.X + Polynomial.C (Polynomial.C α)).eval₂
          Polynomial.coeToPowerSeries.ringHom tail := by
      simp [henselSeries, tail, Q, add_comm]
    rw [h1, ← Polynomial.eval₂_comp]
  rw [heq]
  ext N
  rw [map_zero]
  set S := henselPoly Q lam N
  have hdvd_s : PowerSeries.X ^ (N + 1) ∣ tail - (S : PowerSeries A) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, PowerSeries.coeff_mk, Polynomial.coeff_coe,
      henselPoly_coeff_of_le Q lam (by omega : k ≤ N), sub_self]
  have hdvd_ev : PowerSeries.X ^ (N + 1) ∣
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom tail -
        ((Q.eval S : Polynomial A) : PowerSeries A) := by
    have hcoe_eval : ((Q.eval S : Polynomial A) : PowerSeries A) =
        Q.eval₂ Polynomial.coeToPowerSeries.ringHom (S : PowerSeries A) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range,
        ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply]
    rw [hcoe_eval, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range,
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    exact dvd_trans hdvd_s (sub_dvd_pow_sub_pow tail (S : PowerSeries A) i)
  have hdiff0 : PowerSeries.coeff N
      (Q.eval₂ Polynomial.coeToPowerSeries.ringHom tail -
        ((Q.eval S : Polynomial A) : PowerSeries A)) = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp hdvd_ev) N (Nat.lt_succ_self N)
  rw [map_sub, Polynomial.coeff_coe,
    henselPoly_eval_coeff_eq_zero hshift.1 hshift.2 N N le_rfl, sub_zero] at hdiff0
  exact hdiff0

lemma eval_map_coeToPowerSeries_henselSeries {A : Type*} [CommRing A]
    {P : Polynomial (Polynomial A)} {α lam : A}
    (hroot : (P.map (Polynomial.evalRingHom 0)).eval α = 0)
    (hder : (P.map (Polynomial.evalRingHom 0)).derivative.eval α * lam = 1) :
    (P.map Polynomial.coeToPowerSeries.ringHom).eval (henselSeries P α lam) = 0 := by
  rw [← Polynomial.eval₂_eq_eval_map]
  exact eval₂_henselSeries_eq_zero hroot hder

end Hensel

/-! ### 5. Linear factorization of a monic polynomial with distinct roots over a domain -/

section LinearFactorization

/-- If `P ∈ D[X]` is monic of degree `d` over an integral domain `D` and `s : Fin d → D` is an
injective family of roots of `P`, then `P = ∏ r : Fin d, (X - C (s r))`. -/
theorem eq_prod_X_sub_C_of_monic_of_roots {D : Type*} [CommRing D] [IsDomain D] {d : ℕ}
    {P : Polynomial D} (hmon : P.Monic) (hdeg : P.natDegree = d) {s : Fin d → D}
    (hinj : Function.Injective s) (hroots : ∀ r : Fin d, P.eval (s r) = 0) :
    P = ∏ r : Fin d, (Polynomial.X - Polynomial.C (s r)) := by
  classical
  have hdiv : ∀ t : Finset (Fin d),
      ∃ Q : Polynomial D,
        Q.Monic ∧ P = (∏ r ∈ t, (Polynomial.X - Polynomial.C (s r))) * Q ∧
        ∀ r ∉ t, Q.eval (s r) = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨P, hmon, by simp, fun r _ ↦ hroots r⟩
    | insert a t ha ih =>
      obtain ⟨Q, hQ_mon, hPQ, hQ_roots⟩ := ih
      have hQa : Q.eval (s a) = 0 := hQ_roots a ha
      obtain ⟨Q', hQQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
      have hlin_mon : (Polynomial.X - Polynomial.C (s a)).Monic := Polynomial.monic_X_sub_C (s a)
      have hQ'_mon : Q'.Monic := hlin_mon.of_mul_monic_left (hQQ' ▸ hQ_mon)
      refine ⟨Q', hQ'_mon, ?_, ?_⟩
      · rw [Finset.prod_insert ha, hPQ, hQQ']
        ring
      · intro r hr
        have hra : r ≠ a := fun h ↦ hr (h ▸ Finset.mem_insert_self a t)
        have hrt : r ∉ t := fun h ↦ hr (Finset.mem_insert_of_mem h)
        have h0 : ((Polynomial.X - Polynomial.C (s a)) * Q').eval (s r) = 0 :=
          hQQ' ▸ hQ_roots r hrt
        rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          mul_eq_zero] at h0
        exact h0.resolve_left (sub_ne_zero.mpr (fun h ↦ hra (hinj h)))
  obtain ⟨Q, hQ_mon, hPQ, -⟩ := hdiv Finset.univ
  have hprod_mon : (∏ r : Fin d, (Polynomial.X - Polynomial.C (s r))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (s r)
  have hprod_deg : (∏ r : Fin d, (Polynomial.X - Polynomial.C (s r))).natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (s r)]
    simp
  have hQ_deg : Q.natDegree = 0 := by
    have hdeg_eq : P.natDegree =
        (∏ r : Fin d, (Polynomial.X - Polynomial.C (s r))).natDegree + Q.natDegree := by
      rw [hPQ, Polynomial.natDegree_mul' (by
        rw [hprod_mon.leadingCoeff, hQ_mon.leadingCoeff, mul_one]; exact one_ne_zero)]
    omega
  rw [hPQ, Polynomial.eq_one_of_monic_natDegree_zero hQ_mon hQ_deg, mul_one]

end LinearFactorization

end MvPolynomial

