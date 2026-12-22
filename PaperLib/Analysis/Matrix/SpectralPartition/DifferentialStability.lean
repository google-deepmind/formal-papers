/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv

import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Multivariate Differential Operators `(1 - ∂ᵢ)` and Real-Part Projection

Develops the commuting multivariate differential operators `1 - ∂ᵢ` and finite-set products
`∏ i ∈ s, (1 - ∂ᵢ)` together with the coefficientwise real-part projection on complex
multivariate polynomials, following Section 3 of Marcus, Spielman, and Srivastava
(*Ann. of Math.* (2) 182 (2015), 327–350):

* `MvPolynomial.oneSubPDeriv` (`f ↦ f - ∂ᵢ f`) and `MvPolynomial.finsetProdOneSubPDeriv`
  (`∏ i ∈ s, (1 - ∂ᵢ)`), commutation, injectivity, base-change and injective-renaming
  compatibility, diagonal translation intertwining (`X i ↦ X none + X (some i)`), and
  Lieb–Sokal half-plane stability preservation (`MvPolynomial.IsHalfPlaneStable.oneSubPDeriv`,
  `MvPolynomial.IsHalfPlaneStable.finsetProdOneSubPDeriv`).
* `MvPolynomial.realPartMvPoly`: coefficientwise real-part projection `MvPolynomial ι ℂ →
  MvPolynomial ι ℝ`, `ℝ`-linearity, real evaluation formula, recovery of polynomials real on
  `ℝ^ι`, and unconditional commutation with `pderiv`, `oneSubPDeriv`, and
  `finsetProdOneSubPDeriv`.
-/

public section

namespace MvPolynomial

/-! ### 1. Differential Operators `1 - ∂ᵢ` and `∏ i ∈ s, (1 - ∂ᵢ)` -/

section OneSubPDeriv

variable {ι R : Type*} [CommRing R]

/-- The `R`-linear differential operator `f ↦ f - ∂ᵢ f` on `MvPolynomial ι R`. -/
noncomputable def oneSubPDeriv (i : ι) : MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  LinearMap.id - (pderiv i).toLinearMap

/-- Definitional expansion of `MvPolynomial.oneSubPDeriv`. -/
theorem oneSubPDeriv_def (i : ι) :
    (oneSubPDeriv i : MvPolynomial ι R →ₗ[R] MvPolynomial ι R) =
      LinearMap.id - (pderiv i).toLinearMap := by rfl

/-- Evaluation formula for `MvPolynomial.oneSubPDeriv`. -/
@[simp, grind =]
theorem oneSubPDeriv_apply (i : ι) (f : MvPolynomial ι R) :
    oneSubPDeriv i f = f - pderiv i f := by rfl

private lemma pderiv_comm_apply (i j : ι) (f : MvPolynomial ι R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  simpa [multiPDeriv_single_one] using
    multiPDeriv_comm (Finsupp.single i 1) (Finsupp.single j 1) f

/-- The operators `oneSubPDeriv i` and `oneSubPDeriv j` commute as `R`-linear maps. -/
theorem oneSubPDeriv_commute (i j : ι) :
    Commute (oneSubPDeriv i : MvPolynomial ι R →ₗ[R] MvPolynomial ι R) (oneSubPDeriv j) := by
  refine LinearMap.ext fun f ↦ ?_
  change oneSubPDeriv i (oneSubPDeriv j f) = oneSubPDeriv j (oneSubPDeriv i f)
  simp only [oneSubPDeriv_apply, map_sub, pderiv_comm_apply]; ring

/-- `oneSubPDeriv i` is injective (`f - ∂ᵢ f = 0 ↔ f = 0`) over any commutative ring. -/
theorem oneSubPDeriv_eq_zero_iff (i : ι) (f : MvPolynomial ι R) :
    oneSubPDeriv i f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [oneSubPDeriv_apply, sub_eq_zero] at h
  have hiter (k : ℕ) : (pderiv i)^[k] f = f := by
    induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, ← h]
  have hz := iterate_pderiv_eq_zero_of_degreeOf_lt (Nat.lt_succ_self (f.degreeOf i))
  rwa [hiter] at hz

/-- Partial differentiation commutes with `oneSubPDeriv`. -/
theorem pderiv_oneSubPDeriv (i j : ι) (f : MvPolynomial ι R) :
    pderiv j (oneSubPDeriv i f) = oneSubPDeriv i (pderiv j f) := by
  simp only [oneSubPDeriv_apply, map_sub, pderiv_comm_apply]

/-- `oneSubPDeriv` commutes with coefficient ring homomorphisms. -/
theorem oneSubPDeriv_map {S : Type*} [CommRing S] (φ : R →+* S) (i : ι) (f : MvPolynomial ι R) :
    (oneSubPDeriv i f).map φ = oneSubPDeriv i (f.map φ) := by
  simp only [oneSubPDeriv_apply, map_sub, pderiv_map]

/-- `oneSubPDeriv` commutes with injective variable renamings. -/
theorem oneSubPDeriv_rename {κ : Type*} {φ : ι → κ} (hφ : Function.Injective φ) (i : ι)
    (f : MvPolynomial ι R) : oneSubPDeriv (φ i) (rename φ f) = rename φ (oneSubPDeriv i f) := by
  simp only [oneSubPDeriv_apply, map_sub, pderiv_rename hφ]

/-- **Lieb--Sokal preservation for `1 - ∂ᵢ`:** if `f : MvPolynomial ι ℂ` is half-plane stable,
then so is `oneSubPDeriv i f = f - ∂ᵢ f`. -/
theorem IsHalfPlaneStable.oneSubPDeriv {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable)
    (i : ι) : (oneSubPDeriv i f).IsHalfPlaneStable := by
  have h1X : (1 + X none : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable :=
    isHalfPlaneStable_iff_forall.mpr fun z hz h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith [hz none]
  have hstab : (MvPolynomial.rename some f + X none * MvPolynomial.rename some f :
      MvPolynomial (Option ι) ℂ).IsHalfPlaneStable := by
    rw [show MvPolynomial.rename some f + X none * MvPolynomial.rename some f =
      (1 + X none) * MvPolynomial.rename some f by ring]
    exact isHalfPlaneStable_mul_iff.mpr ⟨h1X, hf.rename some⟩
  exact (lieb_sokal hstab i).resolve_left (mt (oneSubPDeriv_eq_zero_iff i f).mp hf.ne_zero)

/-- The `R`-linear finite-set product operator `∏ i ∈ s, (1 - ∂ᵢ)` on `MvPolynomial ι R`. -/
noncomputable def finsetProdOneSubPDeriv (s : Finset ι) :
    MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  s.noncommProd (fun i ↦ (oneSubPDeriv i : MvPolynomial ι R →ₗ[R] MvPolynomial ι R))
    fun i _ j _ _ ↦ oneSubPDeriv_commute i j

/-- Definitional expansion of `MvPolynomial.finsetProdOneSubPDeriv`. -/
theorem finsetProdOneSubPDeriv_def (s : Finset ι) :
    (finsetProdOneSubPDeriv s : MvPolynomial ι R →ₗ[R] MvPolynomial ι R) =
      s.noncommProd (fun i ↦ (oneSubPDeriv i : MvPolynomial ι R →ₗ[R] MvPolynomial ι R))
        fun i _ j _ _ ↦ oneSubPDeriv_commute i j := by rfl

/-- Applying `finsetProdOneSubPDeriv ∅` is the identity. -/
@[simp, grind =]
theorem finsetProdOneSubPDeriv_empty (f : MvPolynomial ι R) :
    finsetProdOneSubPDeriv (∅ : Finset ι) f = f := by
  rw [finsetProdOneSubPDeriv_def]
  exact DFunLike.congr_fun (Finset.noncommProd_empty _ _) f

/-- Applying `finsetProdOneSubPDeriv {i}` reduces to `oneSubPDeriv i`. -/
@[simp, grind =]
theorem finsetProdOneSubPDeriv_singleton (i : ι) (f : MvPolynomial ι R) :
    finsetProdOneSubPDeriv ({i} : Finset ι) f = oneSubPDeriv i f := by
  rw [finsetProdOneSubPDeriv_def, Finset.noncommProd_singleton]

/-- Inserting a fresh variable `i ∉ s` composes `oneSubPDeriv i` on the outside. -/
theorem finsetProdOneSubPDeriv_insert [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s)
    (f : MvPolynomial ι R) :
    finsetProdOneSubPDeriv (insert i s) f = oneSubPDeriv i (finsetProdOneSubPDeriv s f) :=
  DFunLike.congr_fun (Finset.noncommProd_insert_of_notMem s i
    (fun j ↦ (oneSubPDeriv j : MvPolynomial ι R →ₗ[R] MvPolynomial ι R))
    (fun j _ k _ _ ↦ oneSubPDeriv_commute j k) hi) f

/-- Factoring out an element `i ∈ s` from `finsetProdOneSubPDeriv s`. -/
theorem finsetProdOneSubPDeriv_erase [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∈ s)
    (f : MvPolynomial ι R) :
    finsetProdOneSubPDeriv s f = oneSubPDeriv i (finsetProdOneSubPDeriv (s.erase i) f) := by
  rw [← finsetProdOneSubPDeriv_insert (Finset.notMem_erase i s), Finset.insert_erase hi]

/-- `finsetProdOneSubPDeriv s` commutes with `oneSubPDeriv i`. -/
theorem finsetProdOneSubPDeriv_commute_oneSubPDeriv (s : Finset ι) (i : ι)
    (f : MvPolynomial ι R) :
    finsetProdOneSubPDeriv s (oneSubPDeriv i f) =
      oneSubPDeriv i (finsetProdOneSubPDeriv s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [finsetProdOneSubPDeriv_insert hj, finsetProdOneSubPDeriv_insert hj, ih]
    exact DFunLike.congr_fun (oneSubPDeriv_commute j i).eq (finsetProdOneSubPDeriv s f)

/-- `finsetProdOneSubPDeriv s` commutes with multiplication by `X a` whenever `a ∉ s`. -/
theorem finsetProdOneSubPDeriv_X_mul_of_notMem {a : ι} (s : Finset ι) (ha : a ∉ s)
    (g : MvPolynomial ι R) :
    finsetProdOneSubPDeriv s (X a * g) = X a * finsetProdOneSubPDeriv s g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hai : i ≠ a := fun h ↦ ha (h ▸ Finset.mem_insert_self i s)
    rw [finsetProdOneSubPDeriv_insert hi, finsetProdOneSubPDeriv_insert hi,
      ih (fun h ↦ ha (Finset.mem_insert_of_mem h)), oneSubPDeriv_apply, oneSubPDeriv_apply,
      pderiv_mul, pderiv_X_of_ne hai.symm, zero_mul, zero_add]; ring

private lemma finsetProdOneSubPDeriv_toFinset_eq_foldr [DecidableEq ι] :
    ∀ (l : List ι), l.Nodup → ∀ f : MvPolynomial ι R,
      finsetProdOneSubPDeriv l.toFinset f = l.foldr (fun j g ↦ g - pderiv j g) f
  | [], _, f => by simp
  | j :: js, hnd, f => by
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, finsetProdOneSubPDeriv_insert (by simpa using hnd.1),
      List.foldr_cons, finsetProdOneSubPDeriv_toFinset_eq_foldr js hnd.2 f, oneSubPDeriv_apply]

/-- Fold representation of `finsetProdOneSubPDeriv Finset.univ` over `List.finRange m`. -/
theorem finsetProdOneSubPDeriv_univ_eq_foldr {m : ℕ} (f : MvPolynomial (Fin m) R) :
    finsetProdOneSubPDeriv Finset.univ f =
      (List.finRange m).foldr (fun j g ↦ g - pderiv j g) f := by
  simpa [List.toFinset_finRange] using
    finsetProdOneSubPDeriv_toFinset_eq_foldr (List.finRange m) (List.nodup_finRange m) f

/-- Iterated `∏ i ∈ s, (1 - ∂ᵢ)` preserves half-plane stability. -/
theorem IsHalfPlaneStable.finsetProdOneSubPDeriv {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable)
    (s : Finset ι) : (finsetProdOneSubPDeriv s f).IsHalfPlaneStable := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | insert i s hi ih => rw [finsetProdOneSubPDeriv_insert hi]; exact ih.oneSubPDeriv i

/-- Partial differentiation commutes with `finsetProdOneSubPDeriv`. -/
theorem pderiv_finsetProdOneSubPDeriv (s : Finset ι) (j : ι) (f : MvPolynomial ι R) :
    pderiv j (finsetProdOneSubPDeriv s f) = finsetProdOneSubPDeriv s (pderiv j f) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih =>
    rw [finsetProdOneSubPDeriv_insert hi, finsetProdOneSubPDeriv_insert hi,
      pderiv_oneSubPDeriv, ih]

/-- `finsetProdOneSubPDeriv` commutes with coefficient ring homomorphisms. -/
theorem finsetProdOneSubPDeriv_map {S : Type*} [CommRing S] (φ : R →+* S) (s : Finset ι)
    (f : MvPolynomial ι R) :
    (finsetProdOneSubPDeriv s f).map φ = finsetProdOneSubPDeriv s (f.map φ) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih =>
    rw [finsetProdOneSubPDeriv_insert hi, finsetProdOneSubPDeriv_insert hi, oneSubPDeriv_map, ih]

/-- `finsetProdOneSubPDeriv` commutes with injective variable renamings via `Finset.map`. -/
theorem finsetProdOneSubPDeriv_rename_map {κ : Type*} (φ : ι ↪ κ) (s : Finset ι)
    (f : MvPolynomial ι R) :
    finsetProdOneSubPDeriv (s.map φ) (rename φ f) = rename φ (finsetProdOneSubPDeriv s f) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih =>
    rw [Finset.map_insert, finsetProdOneSubPDeriv_insert (by simp [hi]),
      finsetProdOneSubPDeriv_insert hi, ih, oneSubPDeriv_rename φ.injective]

/-- `finsetProdOneSubPDeriv` commutes with injective variable renamings via `Finset.image`. -/
theorem finsetProdOneSubPDeriv_rename_image {κ : Type*} [DecidableEq κ] {φ : ι → κ}
    (hφ : Function.Injective φ) (s : Finset ι) (f : MvPolynomial ι R) :
    finsetProdOneSubPDeriv (s.image φ) (rename φ f) = rename φ (finsetProdOneSubPDeriv s f) := by
  simpa [Finset.map_eq_image] using finsetProdOneSubPDeriv_rename_map ⟨φ, hφ⟩ s f

/-- Diagonal translation `X i ↦ X none + X (some i)` intertwines `pderiv i` with
`pderiv (some i)`. -/
theorem pderiv_some_aeval_add_X_none (j : ι) (f : MvPolynomial ι R) :
    pderiv (some j)
        (aeval (fun i ↦ X none + X (some i) : ι → MvPolynomial (Option ι) R) f) =
      aeval (fun i ↦ X none + X (some i) : ι → MvPolynomial (Option ι) R) (pderiv j f) := by
  classical
  rw [pderiv_aeval_of_vars_subset _ _ Finset.Subset.rfl]
  by_cases hj : j ∈ f.vars
  · refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd hj h)).trans ?_
    · simp [pderiv_X_of_ne ((Option.some_injective ι).ne hij),
        pderiv_X_of_ne (Option.some_ne_none j).symm]
    · simp [pderiv_X_of_ne (Option.some_ne_none j).symm]
  · rw [pderiv_eq_zero_of_notMem_vars hj, map_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [pderiv_X_of_ne ((Option.some_injective ι).ne hij),
        pderiv_X_of_ne (Option.some_ne_none j).symm]

/-- Diagonal translation `X i ↦ X none + X (some i)` intertwines `finsetProdOneSubPDeriv` over
`s` with `finsetProdOneSubPDeriv (s.map some)`. -/
theorem finsetProdOneSubPDeriv_aeval_add_X_none (s : Finset ι) (f : MvPolynomial ι R) :
    finsetProdOneSubPDeriv (s.map ⟨some, Option.some_injective ι⟩)
        (aeval (fun i ↦ X none + X (some i) : ι → MvPolynomial (Option ι) R) f) =
      aeval (fun i ↦ X none + X (some i) : ι → MvPolynomial (Option ι) R)
        (finsetProdOneSubPDeriv s f) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert j s hj ih =>
    rw [Finset.map_insert, finsetProdOneSubPDeriv_insert (by simp [hj]),
      finsetProdOneSubPDeriv_insert hj, ih, oneSubPDeriv_apply, oneSubPDeriv_apply, map_sub]
    exact congrArg (_ - ·) (pderiv_some_aeval_add_X_none j _)

end OneSubPDeriv

/-! ### 2. Real-Part Coefficient Projection `realPartMvPoly` -/

section RealPart

variable {ι : Type*}

/-- Coefficientwise real-part projection of `MvPolynomial ι ℂ` to `MvPolynomial ι ℝ`. -/
noncomputable def realPartMvPoly (f : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ m ∈ f.support, monomial m (f.coeff m).re

/-- Definitional expansion of `MvPolynomial.realPartMvPoly`. -/
theorem realPartMvPoly_def (f : MvPolynomial ι ℂ) :
    realPartMvPoly f = ∑ m ∈ f.support, monomial m (f.coeff m).re := by rfl

/-- Coefficient formula for `MvPolynomial.realPartMvPoly`. -/
@[simp, grind =]
theorem coeff_realPartMvPoly (f : MvPolynomial ι ℂ) (m : ι →₀ ℕ) :
    (realPartMvPoly f).coeff m = (f.coeff m).re := by
  classical
  rw [realPartMvPoly_def, coeff_sum]; simp only [coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m (fun _ _ hne ↦ ite_eq_right hne.symm) (fun h ↦ absurd hm h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun s hs ↦ ite_eq_right fun (h : m = s) ↦ hm (h.symm ▸ hs),
      notMem_support_iff.mp hm, Complex.zero_re]

/-- `realPartMvPoly` sends `0` to `0`. -/
@[simp] theorem realPartMvPoly_zero : realPartMvPoly (0 : MvPolynomial ι ℂ) = 0 := by ext; simp

/-- `realPartMvPoly` sends `C c` to `C c.re`. -/
@[simp]
theorem realPartMvPoly_C (c : ℂ) : realPartMvPoly (C c : MvPolynomial ι ℂ) = C c.re := by
  classical
  ext; simp only [coeff_realPartMvPoly, coeff_C]; split_ifs <;> simp

/-- `realPartMvPoly` sends `1` to `1`. -/
@[simp] theorem realPartMvPoly_one : realPartMvPoly (1 : MvPolynomial ι ℂ) = 1 := by
  rw [← C_1, realPartMvPoly_C, Complex.one_re, C_1]

/-- `realPartMvPoly` fixes each indeterminate `X i`. -/
@[simp] theorem realPartMvPoly_X (i : ι) : realPartMvPoly (X i : MvPolynomial ι ℂ) = X i := by
  classical
  ext; simp only [coeff_realPartMvPoly, coeff_X]; split_ifs <;> simp

/-- `realPartMvPoly` distributes over addition. -/
@[simp] theorem realPartMvPoly_add (f g : MvPolynomial ι ℂ) :
    realPartMvPoly (f + g) = realPartMvPoly f + realPartMvPoly g := by ext; simp

/-- `realPartMvPoly` commutes with negation. -/
@[simp] theorem realPartMvPoly_neg (f : MvPolynomial ι ℂ) :
    realPartMvPoly (-f) = -realPartMvPoly f := by ext; simp

/-- `realPartMvPoly` distributes over subtraction. -/
@[simp] theorem realPartMvPoly_sub (f g : MvPolynomial ι ℂ) :
    realPartMvPoly (f - g) = realPartMvPoly f - realPartMvPoly g := by ext; simp

/-- `realPartMvPoly` commutes with real scalar multiplication. -/
@[simp] theorem realPartMvPoly_smul_real (r : ℝ) (f : MvPolynomial ι ℂ) :
    realPartMvPoly (r • f) = r • realPartMvPoly f := by ext; simp

/-- `realPartMvPoly` commutes with left multiplication by `C (r : ℂ)`. -/
@[simp] theorem realPartMvPoly_C_mul_real (r : ℝ) (f : MvPolynomial ι ℂ) :
    realPartMvPoly (C (r : ℂ) * f) = C r * realPartMvPoly f := by ext; simp [coeff_C_mul]

/-- `realPartMvPoly` distributes over finite sums. -/
theorem realPartMvPoly_sum {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℂ) :
    realPartMvPoly (∑ k ∈ s, f k) = ∑ k ∈ s, realPartMvPoly (f k) := by ext; simp

/-- `realPartMvPoly` is a left inverse to coefficient inclusion `ℝ →+* ℂ`. -/
@[simp] theorem realPartMvPoly_map_ofReal (p : MvPolynomial ι ℝ) :
    realPartMvPoly (p.map (algebraMap ℝ ℂ)) = p := by
  ext m; rw [coeff_realPartMvPoly, coeff_map, Complex.coe_algebraMap, Complex.ofReal_re]

/-- Evaluating `realPartMvPoly f` on any real input vector equals
`(eval (fun i ↦ (x i : ℂ)) f).re`. -/
@[simp]
theorem eval_realPartMvPoly (f : MvPolynomial ι ℂ) (x : ι → ℝ) :
    eval x (realPartMvPoly f) = (eval (fun i ↦ (x i : ℂ)) f).re := by
  rw [realPartMvPoly_def, map_sum]; conv_rhs => rw [f.as_sum, map_sum]
  rw [Complex.re_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hprod : (m.prod fun i e ↦ (x i : ℂ) ^ e) = ((m.prod fun i e ↦ x i ^ e : ℝ) : ℂ) := by
    simp [Finsupp.prod, Complex.ofReal_prod]
  rw [eval_monomial, eval_monomial, hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

/-- If `f : MvPolynomial ι ℂ` takes real values on all real inputs, then lifting
`realPartMvPoly f` back to `MvPolynomial ι ℂ` recovers `f`. -/
theorem map_realPartMvPoly_eq_self {f : MvPolynomial ι ℂ}
    (hf : ∀ x : ι → ℝ, (eval (fun i ↦ (x i : ℂ)) f).im = 0) :
    (realPartMvPoly f).map (algebraMap ℝ ℂ) = f := by
  refine funext_set (fun _ ↦ Set.range Complex.ofReal)
    (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective) fun y hy ↦ ?_
  choose x hx using fun i : ι ↦ (hy i trivial : ∃ r : ℝ, (r : ℂ) = y i)
  have hyx : y = fun i ↦ (x i : ℂ) := _root_.funext fun i ↦ (hx i).symm
  have hev : eval (fun i ↦ (x i : ℂ)) ((realPartMvPoly f).map (algebraMap ℝ ℂ)) =
      ((eval x (realPartMvPoly f) : ℝ) : ℂ) := by
    rw [eval_map]; exact (hom_eval₂ (realPartMvPoly f) (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm
  rw [hyx, hev, eval_realPartMvPoly]; exact Complex.ext rfl (hf x).symm

/-- `realPartMvPoly` commutes unconditionally with `pderiv`. -/
theorem pderiv_realPartMvPoly (i : ι) (f : MvPolynomial ι ℂ) :
    pderiv i (realPartMvPoly f) = realPartMvPoly (pderiv i f) := by ext; simp [coeff_pderiv]

/-- `realPartMvPoly` commutes unconditionally with `oneSubPDeriv`. -/
theorem oneSubPDeriv_realPartMvPoly (i : ι) (f : MvPolynomial ι ℂ) :
    oneSubPDeriv i (realPartMvPoly f) = realPartMvPoly (oneSubPDeriv i f) := by
  simp [oneSubPDeriv_apply, pderiv_realPartMvPoly]

/-- `realPartMvPoly` commutes unconditionally with `finsetProdOneSubPDeriv`. -/
theorem finsetProdOneSubPDeriv_realPartMvPoly (s : Finset ι) (f : MvPolynomial ι ℂ) :
    finsetProdOneSubPDeriv s (realPartMvPoly f) =
      realPartMvPoly (finsetProdOneSubPDeriv s f) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih =>
    rw [finsetProdOneSubPDeriv_insert hi, finsetProdOneSubPDeriv_insert hi, ih,
      oneSubPDeriv_realPartMvPoly]

end RealPart

end MvPolynomial

end
