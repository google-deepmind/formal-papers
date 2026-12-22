module

public import PaperLib.InformationTheory.Coding.BCHCode.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Defs

import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.InformationTheory.Coding.BCHBound
import PaperLib.InformationTheory.Coding.CyclicEvaluation
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Primitive Narrow-Sense BCH Codes, Nodal Vanishing, and Cyclotomic Dimension Formulas

This module develops nodal polynomial separability and Euler--Jacobi barycentric vanishing (over
Mathlib's `Lagrange.nodal`), splitting descent, primitive narrow-sense BCH codes, base-$q$
cyclotomic coset dimension formulas, and finite-field Artin--Schreier and Kummer root-fiber
decompositions:

1. **Nodal polynomial separability, splitting descent, and Euler--Jacobi vanishing**:
   separability of `Lagrange.nodal s v` for distinct nodes (`Lagrange.separable_nodal`),
   descent of complete splitting from field extensions (`Polynomial.splits_of_splits_map`), and the
   Euler--Jacobi vanishing identity `Lagrange.sum_pow_div_eval_derivative_nodal_eq_zero`.
2. **Primitive narrow-sense BCH codes (`InformationTheory.bchGenPoly`,
   `InformationTheory.bchCode`)**: factored onto `Coding.bchGenPolyOfOffset`,
   `Coding.bchCodeOfOffset` (`PaperLib.InformationTheory.Coding.BCHCode.Basic`), and
   `PaperLib.InformationTheory.Coding.BCHBound`, with canonical bridges to `Coding.bchGenPoly` and
   `Coding.bchCode`, generator divisibility against `X ^ n - 1`, nontriviality for `δ ≤ n`,
   multiplicative parity-check characterizations (`InformationTheory.mem_bchCode_iff_aeval_eq_zero`,
   `InformationTheory.mem_bchCode_iff_sum_pow_eq_zero`), the BCH minimum-distance bound
   `InformationTheory.le_hammingMinDist_bchCode`, and permutation equivalence across primitive
   elements and splitting fields (`InformationTheory.isPermutationEquivalent_bchCode`,
   `InformationTheory.hammingMinDist_bchCode_eq_of_card_eq`,
   `InformationTheory.finrank_bchCode_eq_of_card_eq`).
3. **Cyclotomic dimension theorem (`InformationTheory.finrank_bchCode_mul_add_one`)**: exact
   $F$-dimension $(q - k)^m - 1$ for primitive narrow-sense BCH codes of designed distance
   $\delta = k \frac{q^m - 1}{q - 1} + 1$ ($1 \le k \le q - 2$) via base-$q$ cyclotomic orbits.
4. **Finite-field splitting and Kummer fibers**: complete splitting of `X ^ p - X - C a` when
   `Algebra.trace (ZMod p) L a = 0` (`FiniteField.splits_X_pow_sub_X_sub_C_of_trace_eq_zero`),
   $v$-th-power root fiber cardinalities in extensions (`FiniteField.card_roots_X_pow_sub_C`),
   and concrete binary `[7, 4, 3]_2` and ternary `[8, 3, 5]_3` witnesses.

## Main declarations

* `Lagrange.separable_nodal`, `Lagrange.sum_pow_div_eval_derivative_nodal_eq_zero`,
  `Polynomial.splits_of_splits_map`: nodal polynomial separability, Euler--Jacobi vanishing, and
  splitting descent.
* `InformationTheory.bchGenPoly`, `InformationTheory.bchCode`,
  `InformationTheory.bchGenPoly_eq_coding_bchGenPoly`,
  `InformationTheory.bchCode_eq_coding_bchCode`,
  `InformationTheory.bchGenPoly_dvd_X_pow_sub_one`, `InformationTheory.bchCode_ne_bot`,
  `InformationTheory.mem_bchCode_iff_aeval_eq_zero`,
  `InformationTheory.mem_bchCode_iff_sum_pow_eq_zero`,
  `InformationTheory.le_hammingMinDist_bchCode`,
  `InformationTheory.primRootEquivUnits`, `InformationTheory.isPermutationEquivalent_bchCode`,
  `InformationTheory.hammingMinDist_bchCode_eq_of_card_eq`,
  `InformationTheory.finrank_bchCode_eq_of_card_eq`: primitive narrow-sense BCH codes,
  parity-check criteria, BCH bound, and invariance across primitive elements.
* `InformationTheory.finrank_bchCode_mul_add_one`: exact dimension `(q - k) ^ m - 1` when
  `δ = k * ((q ^ m - 1) / (q - 1)) + 1` and `1 ≤ k ≤ q - 2`.
* `FiniteField.splits_X_pow_sub_X_sub_C_of_trace_eq_zero`,
  `FiniteField.card_roots_X_pow_sub_C`: finite-field Artin--Schreier splitting and Kummer
  $v$-th-power root fibers.

## References

* Run Zheng, *Minimum distances of primitive narrow-sense BCH codes via good zero-sets*,
  arXiv:2609.21994 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Polynomial

/-! ### Nodal polynomial separability, Euler--Jacobi vanishing, and splitting descent -/

namespace Lagrange

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, the nodal polynomial `Lagrange.nodal s v` is separable whenever `v` is
injective on `s`. -/
theorem separable_nodal {ι : Type*} {s : Finset ι} {v : ι → K} (hv : Set.InjOn v s) :
    (Lagrange.nodal s v).Separable := by
  rw [Lagrange.nodal_eq]
  refine separable_prod' (fun i hi j hj hij ↦ ?_) fun _ _ ↦ separable_X_sub_C
  refine (irreducible_X_sub_C (v i)).coprime_iff_not_dvd.mpr fun h ↦ hij (hv hi hj ?_)
  rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero] at h
  exact h

/-- **Euler--Jacobi Vanishing Identity**: for nodes `v : ι → K` injective on a finite set
`s : Finset ι` with `2 ≤ s.card` and any `j ≤ s.card - 2`,
`∑ i ∈ s, v i ^ j / (Lagrange.nodal s v).derivative.eval (v i) = 0`. -/
theorem sum_pow_div_eval_derivative_nodal_eq_zero {ι : Type*} {s : Finset ι}
    {v : ι → K} (hv : Set.InjOn v s) (hs : 2 ≤ s.card) {j : ℕ} (hj : j ≤ s.card - 2) :
    ∑ i ∈ s, v i ^ j / (Lagrange.nodal s v).derivative.eval (v i) = 0 := by
  classical
  have hdeg : (X ^ j : K[X]).degree < s.card :=
    lt_of_le_of_lt (degree_X_pow_le j) (Nat.cast_lt.mpr (by omega))
  have hsum := Lagrange.coeff_eq_sum hv hdeg
  rw [coeff_X_pow, ite_eq_right (by omega)] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [eval_X_pow, Lagrange.eval_nodal_derivative_eval_node_eq hi, Lagrange.eval_nodal]

end Field

end Lagrange

namespace Polynomial

section Field

variable {K : Type*} [Field K]

/-- If `f : K →+* L` is a field homomorphism and `p : K[X]` splits over `L` with all roots in `L`
lying in the image of `f`, then `p` splits over `K`. -/
theorem splits_of_splits_map {L : Type*} [Field L] (f : K →+* L) {p : K[X]}
    (hs : (p.map f).Splits) (hr : ∀ α : L, (p.map f).eval α = 0 → α ∈ Set.range f) :
    p.Splits := by
  suffices h : ∀ n : ℕ, ∀ q : K[X], q.natDegree = n → (q.map f).Splits →
      (∀ α : L, (q.map f).eval α = 0 → α ∈ Set.range f) → q.Splits from
    h p.natDegree p rfl hs hr
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hdeg hqs hqr
    by_cases hq0 : q = 0
    · rw [hq0]; exact Splits.zero
    · cases n with
      | zero => exact Splits.of_natDegree_le_one (by omega)
      | succ m =>
        have hmap_deg : (q.map f).degree ≠ 0 := by
          rw [degree_eq_natDegree (map_ne_zero hq0), natDegree_map, hdeg]
          exact_mod_cast Nat.succ_ne_zero m
        obtain ⟨α, hα⟩ := hqs.exists_eval_eq_zero hmap_deg
        obtain ⟨β, rfl⟩ := hqr α hα
        have hqβ : q.eval β = 0 := f.injective (by simpa [eval_map] using hα)
        obtain ⟨r, hr_eq⟩ := dvd_iff_isRoot.mpr hqβ
        have hr0 : r ≠ 0 := fun h ↦ hq0 (by simp [hr_eq, h])
        have hr_deg : r.natDegree < m + 1 := by
          have hd := congrArg natDegree hr_eq
          rw [natDegree_mul (X_sub_C_ne_zero β) hr0, natDegree_X_sub_C, hdeg] at hd
          omega
        have hrs : (r.map f).Splits := Splits.of_dvd hqs (map_ne_zero hq0)
          (by rw [hr_eq, Polynomial.map_mul]; exact dvd_mul_left _ _)
        have hrr : ∀ γ : L, (r.map f).eval γ = 0 → γ ∈ Set.range f := fun γ hγ ↦
          hqr γ (by rw [hr_eq, Polynomial.map_mul, eval_mul, hγ, mul_zero])
        rw [hr_eq]
        exact (Splits.X_sub_C β).mul (ih r.natDegree hr_deg r rfl hrs hrr)

end Field

end Polynomial

/-! ### Primitive narrow-sense BCH codes -/

namespace InformationTheory

open TauCeti

section BCHDefinition

variable (F : Type*) [Field F] [DecidableEq F] {K : Type*} [Field K] [Algebra F K]

/-- The generator polynomial `lcm_{1 ≤ i < δ} minpoly F (α ^ i)` of the primitive narrow-sense
BCH code over `F` associated to `α : K` and designed distance `δ`. -/
@[expose] def bchGenPoly (F : Type*) [Field F] [DecidableEq F] {K : Type*} [Field K] [Algebra F K]
    (α : K) (δ : ℕ) : F[X] :=
  let _ := ‹DecidableEq F›
  Coding.bchGenPolyOfOffset F α δ 1

/-- Defining formula for `InformationTheory.bchGenPoly`. -/
theorem bchGenPoly_def (α : K) (δ : ℕ) :
    bchGenPoly F α δ = (Finset.Ico 1 δ).lcm fun i ↦ minpoly F (α ^ i) := by
  rw [bchGenPoly, Coding.bchGenPolyOfOffset_eq_lcm, Nat.add_sub_cancel_left]

/-- Bridge to canonical `Coding.bchGenPolyOfOffset`:
`InformationTheory.bchGenPoly F α δ = Coding.bchGenPolyOfOffset F α δ 1`. -/
theorem bchGenPoly_eq_bchGenPolyOfOffset (α : K) (δ : ℕ) :
    bchGenPoly F α δ = Coding.bchGenPolyOfOffset F α δ 1 := rfl

/-- For every `1 ≤ i < δ`, `minpoly F (α ^ i)` divides `bchGenPoly F α δ`. -/
theorem minpoly_dvd_bchGenPoly (α : K) {δ i : ℕ} (hi1 : 1 ≤ i) (hiδ : i < δ) :
    minpoly F (α ^ i) ∣ bchGenPoly F α δ := by
  rw [bchGenPoly_def]
  exact Finset.dvd_lcm (Finset.mem_Ico.mpr ⟨hi1, hiδ⟩)

/-- Divisibility characterization of `bchGenPoly F α δ`. -/
theorem bchGenPoly_dvd_iff (α : K) (δ : ℕ) (p : F[X]) :
    bchGenPoly F α δ ∣ p ↔ ∀ i : ℕ, 1 ≤ i → i < δ → minpoly F (α ^ i) ∣ p := by
  rw [bchGenPoly_def, Finset.lcm_dvd_iff]
  simp only [Finset.mem_Ico, and_imp]

/-- For any primitive `n`-th root of unity `α : K`, `bchGenPoly F α δ` divides `X ^ n - 1`. -/
theorem bchGenPoly_dvd_X_pow_sub_one {α : K} {n : ℕ} (hα : IsPrimitiveRoot α n) (δ : ℕ) :
    bchGenPoly F α δ ∣ X ^ n - 1 :=
  Coding.bchGenPolyOfOffset_dvd_X_pow_sub_one hα.pow_eq_one δ 1

/-- For a primitive `n`-th root of unity `α : K` (`n ≠ 0`), `bchGenPoly F α δ ≠ 0`. -/
theorem bchGenPoly_ne_zero {α : K} {n : ℕ} [NeZero n] (hα : IsPrimitiveRoot α n) (δ : ℕ) :
    bchGenPoly F α δ ≠ 0 :=
  ne_zero_of_dvd_ne_zero (X_pow_sub_C_ne_zero (NeZero.pos n) (1 : F))
    (bchGenPoly_dvd_X_pow_sub_one F hα δ)

/-- Canonical bridge: over a finite field `F` with `hα : IsPrimitiveRoot α n` (`n ≠ 0`),
`InformationTheory.bchGenPoly F α δ` equals `Coding.bchGenPoly F n α δ 1`. -/
theorem bchGenPoly_eq_coding_bchGenPoly [Fintype F] {α : K} {n : ℕ} [NeZero n]
    (hα : IsPrimitiveRoot α n) (δ : ℕ) :
    bchGenPoly F α δ = Coding.bchGenPoly F n α δ 1 :=
  Coding.bchGenPolyOfOffset_eq_bchGenPoly F hα δ 1

private lemma not_dvd_lcm_of_prime {R : Type*} [CommMonoidWithZero R] [NormalizedGCDMonoid R]
    {p : R} (hp : Prime p) (s : Finset ℕ) (f : ℕ → R) (h : ∀ i ∈ s, ¬ p ∣ f i) :
    ¬ p ∣ s.lcm f := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.lcm_empty]
    exact hp.not_dvd_one
  | insert a t _ ih =>
    rw [Finset.lcm_insert]
    intro hdvd
    have hmul : lcm (f a) (t.lcm f) ∣ f a * t.lcm f :=
      lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    rcases hp.dvd_mul.mp (hdvd.trans hmul) with hfa | ht
    · exact h a (Finset.mem_insert_self a t) hfa
    · exact ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) ht

/-- When `δ ≤ n` (`n ≠ 0`) and `α` is a primitive `n`-th root of unity, `bchGenPoly F α δ` has
degree strictly less than `n`. -/
theorem natDegree_bchGenPoly_lt {α : K} {n : ℕ} [NeZero n] (hα : IsPrimitiveRoot α n)
    {δ : ℕ} (hδ : δ ≤ n) :
    (bchGenPoly F α δ).natDegree < n := by
  have hp : Prime (X - 1 : F[X]) := (irreducible_X_sub_C (1 : F)).prime
  have hnot_dvd : ¬ (X - 1 : F[X]) ∣ bchGenPoly F α δ := by
    rw [bchGenPoly_def]
    refine not_dvd_lcm_of_prime hp _ _ fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hint : IsIntegral F (α ^ i) := by
      refine ⟨X ^ n - 1, monic_X_pow_sub_C (1 : F) (NeZero.ne n), ?_⟩
      rw [eval₂_sub, eval₂_X_pow, eval₂_one, pow_right_comm, hα.pow_eq_one, one_pow, sub_self]
    intro hdvd
    have heq_mp : (X - 1 : F[X]) = minpoly F (α ^ i) :=
      eq_of_monic_of_associated (monic_X_sub_C (1 : F)) (minpoly.monic hint)
        ((irreducible_X_sub_C (1 : F)).associated_of_dvd (minpoly.irreducible hint) hdvd)
    have hev : aeval (α ^ i) (X - 1 : F[X]) = 0 := by
      rw [heq_mp]
      exact minpoly.aeval F (α ^ i)
    rw [map_sub, aeval_X, map_one, sub_eq_zero] at hev
    exact hα.pow_ne_one_of_pos_of_lt (by omega) (hi.2.trans_le hδ) hev
  obtain ⟨q, hq⟩ := bchGenPoly_dvd_X_pow_sub_one F hα δ
  have hq0 : q ≠ 0 := fun h ↦ X_pow_sub_C_ne_zero (NeZero.pos n) (1 : F) (by simp [hq, h])
  have hq_eval : q.eval 1 = 0 := by
    have h1 : (X ^ n - 1 : F[X]).eval 1 = 0 := by simp
    rw [hq, eval_mul, mul_eq_zero] at h1
    exact h1.resolve_left fun hg1 ↦ hnot_dvd (dvd_iff_isRoot.mpr hg1)
  obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr hq_eval
  have hq'0 : q' ≠ 0 := fun h ↦ hq0 (by simp [hq', h])
  have hq_deg : 0 < q.natDegree := by
    rw [hq', natDegree_mul (X_sub_C_ne_zero (1 : F)) hq'0, natDegree_X_sub_C]
    omega
  have hdeg := congrArg natDegree hq
  rw [show (X ^ n - 1 : F[X]) = X ^ n - C 1 from rfl, natDegree_X_pow_sub_C,
    natDegree_mul (bchGenPoly_ne_zero F hα δ) hq0] at hdeg
  omega

end BCHDefinition

section BCHCodeDef

/-- The **primitive narrow-sense BCH code** `bchCode F α δ` of length `n = Fintype.card K - 1`
over `F` associated to a primitive element `α : K` and designed distance `δ`. -/
@[expose] def bchCode (F : Type*) [Field F] [DecidableEq F] {K : Type*} [Field K] [Fintype K]
    [Algebra F K] (α : K) (δ : ℕ) : LinearCode F (Fin (Fintype.card K - 1)) :=
  let _ := ‹DecidableEq F›
  Coding.bchCodeOfOffset F (Fintype.card K - 1) α δ 1

/-- Defining formula for `InformationTheory.bchCode`. -/
theorem bchCode_def (F : Type*) [Field F] [DecidableEq F] {K : Type*} [Field K] [Fintype K]
    [Algebra F K] (α : K) (δ : ℕ) :
    bchCode F α δ = cyclicCodeOfGenPoly (Fintype.card K - 1) (bchGenPoly F α δ) :=
  Coding.bchCodeOfOffset_def F (Fintype.card K - 1) α δ 1

end BCHCodeDef

section BCHProperties

variable {F K : Type*} [Field F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]

omit [Field F] [DecidableEq F] [Field K] [Algebra F K] in
private lemma neZero_card_sub_one (hK : 2 ≤ Fintype.card K) :
    NeZero (Fintype.card K - 1) :=
  ⟨by omega⟩

/-- Bridge to `Coding.bchCodeOfOffset`:
`InformationTheory.bchCode F α δ = Coding.bchCodeOfOffset F (Fintype.card K - 1) α δ 1`. -/
theorem bchCode_eq_bchCodeOfOffset (α : K) (δ : ℕ) :
    bchCode F α δ = Coding.bchCodeOfOffset F (Fintype.card K - 1) α δ 1 := rfl

/-- Canonical bridge: over a finite field `F`, when `NeZero (Fintype.card K - 1)` and
`hα : IsPrimitiveRoot α (Fintype.card K - 1)`, `InformationTheory.bchCode F α δ` equals
`Coding.bchCode F (Fintype.card K - 1) α δ 1`. -/
theorem bchCode_eq_coding_bchCode [Fintype F] [NeZero (Fintype.card K - 1)] {α : K}
    (hα : IsPrimitiveRoot α (Fintype.card K - 1)) (δ : ℕ) :
    bchCode F α δ = Coding.bchCode F (Fintype.card K - 1) α δ 1 :=
  Coding.bchCodeOfOffset_eq_bchCode F hα δ 1

/-- Every primitive narrow-sense BCH code is cyclic. -/
theorem isCyclicCode_bchCode (hK : 2 ≤ Fintype.card K) {α : K}
    (hα : IsPrimitiveRoot α (Fintype.card K - 1)) (δ : ℕ) :
    IsCyclicCode (bchCode F α δ) := by
  have := neZero_card_sub_one hK
  exact isCyclicCode_cyclicCodeOfGenPoly (bchGenPoly_dvd_X_pow_sub_one F hα δ)

/-- When `2 ≤ Fintype.card K` and `δ ≤ Fintype.card K - 1`, `bchCode F α δ` has positive
dimension and is therefore nonzero (`≠ ⊥`). -/
theorem bchCode_ne_bot (hK : 2 ≤ Fintype.card K) {α : K}
    (hα : IsPrimitiveRoot α (Fintype.card K - 1)) {δ : ℕ} (hδ : δ ≤ Fintype.card K - 1) :
    bchCode F α δ ≠ ⊥ := by
  have := neZero_card_sub_one hK
  have hdim : Module.finrank F (bchCode F α δ) =
      (Fintype.card K - 1) - (bchGenPoly F α δ).natDegree := by
    rw [bchCode_def]
    exact finrank_cyclicCodeOfGenPoly (bchGenPoly_dvd_X_pow_sub_one F hα δ)
  have hlt : (bchGenPoly F α δ).natDegree < Fintype.card K - 1 :=
    natDegree_bchGenPoly_lt F hα hδ
  intro hbot
  rw [hbot, finrank_bot] at hdim
  omega

/-- Polynomial root characterization of `bchCode F α δ`: `c ∈ bchCode F α δ` if and only if
`aeval (α ^ i) (codewordToPoly c) = 0` for all `1 ≤ i < δ`. -/
theorem mem_bchCode_iff_aeval_eq_zero (α : K) (δ : ℕ)
    (c : Fin (Fintype.card K - 1) → F) :
    c ∈ bchCode F α δ ↔ ∀ i : ℕ, 1 ≤ i → i < δ → aeval (α ^ i) (codewordToPoly c) = 0 := by
  rw [bchCode_def, mem_cyclicCodeOfGenPoly, bchGenPoly_dvd_iff]
  refine forall_congr' fun i ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  exact minpoly.dvd_iff

/-- **Multiplicative parity-check characterization of `bchCode F α δ`**: `c ∈ bchCode F α δ` if
and only if `∑ j : Fin (Fintype.card K - 1), algebraMap F K (c j) * (α ^ (j : ℕ)) ^ i = 0` for
all `1 ≤ i < δ`. -/
theorem mem_bchCode_iff_sum_pow_eq_zero (α : K) (δ : ℕ)
    (c : Fin (Fintype.card K - 1) → F) :
    c ∈ bchCode F α δ ↔
      ∀ i : ℕ, 1 ≤ i → i < δ →
        ∑ j : Fin (Fintype.card K - 1), algebraMap F K (c j) * (α ^ (j : ℕ)) ^ i = 0 := by
  rw [mem_bchCode_iff_aeval_eq_zero]
  simp_rw [aeval_codewordToPoly, pow_right_comm]

/-- **BCH Minimum-Distance Bound**: for `2 ≤ Fintype.card K` and `1 ≤ δ ≤ Fintype.card K - 1`,
`δ ≤ (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist`. -/
theorem le_hammingMinDist_bchCode (hK : 2 ≤ Fintype.card K) {α : K}
    (hα : IsPrimitiveRoot α (Fintype.card K - 1)) {δ : ℕ} (hδ1 : 1 ≤ δ)
    (hδn : δ ≤ Fintype.card K - 1) :
    δ ≤ (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist := by
  let _ := hδ1
  have := neZero_card_sub_one hK
  rw [bchCode_def]
  refine TauCeti.le_hammingMinDist_cyclicCodeOfGenPoly_of_pow_inj (b := 1)
    (hα.ne_zero (NeZero.ne _)) (fun i j hij ↦ Fin.ext (hα.pow_inj i.isLt j.isLt hij))
    (by rw [← bchCode_def]; exact bchCode_ne_bot hK hα hδn) fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  exact minpoly.dvd_iff.mp (minpoly_dvd_bchGenPoly F α (by omega) (by omega))

omit [Field F] [DecidableEq F] [Algebra F K] in
/-- Bijection `Fin (Fintype.card K - 1) ≃ Kˣ` induced by `j ↦ α ^ (j : ℕ)` for a primitive
`(Fintype.card K - 1)`-th root of unity `α : K`. -/
@[expose] def primRootEquivUnits {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    Fin (Fintype.card K - 1) ≃ Kˣ :=
  Equiv.ofBijective
    (fun j ↦ Units.mk0 (α ^ (j : ℕ)) (pow_ne_zero _ (hα.ne_zero (by
      have := Fintype.one_lt_card (α := K)
      omega))))
    (by
      classical
      exact (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun j₁ j₂ hj ↦ Fin.ext (hα.injOn_pow (Finset.mem_range.mpr j₁.isLt)
          (Finset.mem_range.mpr j₂.isLt) (congrArg Units.val hj)),
        by rw [Fintype.card_fin, Fintype.card_units]⟩)

omit [Field F] [DecidableEq F] [Algebra F K] in
/-- Evaluation of `primRootEquivUnits hα`. -/
@[simp, grind =]
theorem coe_primRootEquivUnits_apply {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1))
    (j : Fin (Fintype.card K - 1)) :
    ((primRootEquivUnits hα j : Kˣ) : K) = α ^ (j : ℕ) := by rfl

omit [Field F] [DecidableEq F] [Algebra F K] in
/-- Bijection `Fin (Fintype.card K - 1) ≃ {x : K // x ≠ 0}` induced by `j ↦ α ^ (j : ℕ)` for a
primitive `(Fintype.card K - 1)`-th root of unity `α : K`. -/
@[expose] def primRootEquivNonzero {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) :
    Fin (Fintype.card K - 1) ≃ {x : K // x ≠ 0} :=
  (primRootEquivUnits hα).trans
    { toFun := fun u ↦ ⟨u.val, u.ne_zero⟩
      invFun := fun x ↦ Units.mk0 x.val x.property
      left_inv := fun _ ↦ Units.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

omit [Field F] [DecidableEq F] [Algebra F K] in
/-- Evaluation of `primRootEquivNonzero hα`. -/
@[simp, grind =]
theorem coe_primRootEquivNonzero_apply {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1))
    (j : Fin (Fintype.card K - 1)) :
    ((primRootEquivNonzero hα j : {x : K // x ≠ 0}) : K) = α ^ (j : ℕ) := by rfl

private lemma isPermutationEquivalent_bchCode_same_field {α₁ α₂ : K}
    (hα₁ : IsPrimitiveRoot α₁ (Fintype.card K - 1))
    (hα₂ : IsPrimitiveRoot α₂ (Fintype.card K - 1)) (δ : ℕ) :
    IsPermutationEquivalent (bchCode F α₁ δ) (bchCode F α₂ δ) := by
  classical
  set n := Fintype.card K - 1
  obtain ⟨j, hj⟩ := (primRootEquivUnits hα₁).surjective
    (Units.mk0 α₂ (hα₂.ne_zero (by have := Fintype.one_lt_card (α := K); omega)))
  have hα₂_eq : α₂ = α₁ ^ (j : ℕ) := by
    have hval := congrArg Units.val hj
    simpa [coe_primRootEquivUnits_apply] using hval.symm
  have hn_pos : 0 < n := by have := Fintype.one_lt_card (α := K); omega
  have hcop : Nat.Coprime (j : ℕ) n := (hα₁.pow_iff_coprime hn_pos (j : ℕ)).mp (hα₂_eq ▸ hα₂)
  have hinj : Function.Injective (fun k : Fin n ↦ (⟨((j : ℕ) * (k : ℕ)) % n,
      Nat.mod_lt _ hn_pos⟩ : Fin n)) := by
    intro k₁ k₂ hk
    have hmod : (k₁ : ℕ) % n = (k₂ : ℕ) % n :=
      Nat.ModEq.cancel_left_of_coprime hcop.symm (congrArg Fin.val hk)
    rw [Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at hmod
    exact Fin.ext hmod
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  have hpow : ∀ k : Fin n, α₂ ^ (k : ℕ) = α₁ ^ ((σ k : ℕ)) := fun k ↦ by
    rw [hα₂_eq, ← pow_mul]
    change α₁ ^ ((j : ℕ) * (k : ℕ)) = α₁ ^ (((j : ℕ) * (k : ℕ)) % n)
    conv_lhs => rw [← Nat.div_add_mod ((j : ℕ) * (k : ℕ)) n]
    rw [pow_add, pow_mul, hα₁.pow_eq_one, one_pow, one_mul]
  refine isPermutationEquivalent_iff.mpr ⟨σ.symm, ?_⟩
  ext c
  simp only [Equiv.symm_symm]
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_bchCode_iff_sum_pow_eq_zero] at hw ⊢
    intro i hi1 hiδ
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    have hsum_eq : ∑ k : Fin n, algebraMap F K (w (σ k)) * (α₂ ^ (k : ℕ)) ^ i =
        ∑ k : Fin n, algebraMap F K (w (σ k)) * (α₁ ^ ((σ k : ℕ))) ^ i :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hpow k]
    rw [hsum_eq, Equiv.sum_comp σ fun x ↦ algebraMap F K (w x) * (α₁ ^ (x : ℕ)) ^ i]
    exact hw i hi1 hiδ
  · intro hc
    rw [mem_bchCode_iff_sum_pow_eq_zero] at hc
    refine ⟨LinearEquiv.funCongrLeft F F σ.symm c, ?_, by ext k; simp⟩
    rw [mem_bchCode_iff_sum_pow_eq_zero]
    intro i hi1 hiδ
    simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    rw [← Equiv.sum_comp σ fun x ↦
      algebraMap F K (c (σ.symm x)) * (α₁ ^ (x : ℕ)) ^ i]
    have hsum_eq : ∑ k : Fin n, algebraMap F K (c (σ.symm (σ k))) * (α₁ ^ ((σ k : ℕ))) ^ i =
        ∑ k : Fin n, algebraMap F K (c k) * (α₂ ^ (k : ℕ)) ^ i :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Equiv.symm_apply_apply, hpow k]
    rw [hsum_eq]
    exact hc i hi1 hiδ

/-- **Primitive-root and splitting-field invariance**: for any two finite extension fields
`K₁` and `K₂` of a field `F` of equal cardinality and any primitive roots `α₁ : K₁` and
`α₂ : K₂`, the primitive narrow-sense BCH codes `bchCode F α₁ δ` and `bchCode F α₂ δ` are
permutation-equivalent. -/
theorem isPermutationEquivalent_bchCode {K₁ K₂ : Type*} [Field K₁] [Fintype K₁]
    [Algebra F K₁] [Field K₂] [Fintype K₂] [Algebra F K₂]
    (hcard : Fintype.card K₁ = Fintype.card K₂)
    {α₁ : K₁} (hα₁ : IsPrimitiveRoot α₁ (Fintype.card K₁ - 1))
    {α₂ : K₂} (hα₂ : IsPrimitiveRoot α₂ (Fintype.card K₂ - 1)) (δ : ℕ) :
    IsPermutationEquivalent (bchCode F α₁ δ) (bchCode F α₂ δ) := by
  have instSplit₁ : IsSplittingField F K₁ (X ^ Fintype.card K₁ - X) :=
    FiniteField.isSplittingField_sub K₁ F
  have instSplit₂ : IsSplittingField F K₂ (X ^ Fintype.card K₁ - X) := by
    rw [hcard]
    exact FiniteField.isSplittingField_sub K₂ F
  have instSF : IsSplittingField F (Polynomial.SplittingField (X ^ Fintype.card K₁ - X))
      (X ^ Fintype.card K₁ - X) :=
    Polynomial.IsSplittingField.splittingField (X ^ Fintype.card K₁ - X)
  let e₁ : K₁ ≃ₐ[F] Polynomial.SplittingField (X ^ Fintype.card K₁ - X) :=
    IsSplittingField.algEquiv K₁ (X ^ Fintype.card K₁ - X)
  let e₂ : K₂ ≃ₐ[F] Polynomial.SplittingField (X ^ Fintype.card K₁ - X) :=
    IsSplittingField.algEquiv K₂ (X ^ Fintype.card K₁ - X)
  let e : K₁ ≃ₐ[F] K₂ := e₁.trans e₂.symm
  have hα₁' : IsPrimitiveRoot (e α₁) (Fintype.card K₂ - 1) := by
    rw [← hcard]
    exact hα₁.map_of_injective e.injective
  let castEquiv : Fin (Fintype.card K₁ - 1) ≃ Fin (Fintype.card K₂ - 1) :=
    Fin.castOrderIso (by rw [hcard]) |>.toEquiv
  have hpeq₁ : IsPermutationEquivalent (bchCode F α₁ δ) (bchCode F (e α₁) δ) := by
    refine isPermutationEquivalent_iff.mpr ⟨castEquiv, ?_⟩
    ext c
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_bchCode_iff_sum_pow_eq_zero] at hw ⊢
      intro i hi1 hiδ
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply,
          LinearMap.funLeft_apply]
      have hsum : ∑ j : Fin (Fintype.card K₂ - 1),
          algebraMap F K₂ (w (castEquiv.symm j)) * ((e α₁) ^ (j : ℕ)) ^ i =
          e (∑ j : Fin (Fintype.card K₁ - 1),
            algebraMap F K₁ (w j) * (α₁ ^ (j : ℕ)) ^ i) := by
        rw [map_sum, ← Equiv.sum_comp castEquiv fun j ↦
          algebraMap F K₂ (w (castEquiv.symm j)) * ((e α₁) ^ (j : ℕ)) ^ i]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Equiv.symm_apply_apply, map_mul, AlgEquiv.commutes, map_pow]
        rfl
      rw [hsum, hw i hi1 hiδ, map_zero]
    · intro hc
      rw [mem_bchCode_iff_sum_pow_eq_zero] at hc
      refine ⟨LinearEquiv.funCongrLeft F F castEquiv c, ?_, by ext j; simp⟩
      rw [mem_bchCode_iff_sum_pow_eq_zero]
      intro i hi1 hiδ
      simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
      apply e.injective
      rw [map_zero, map_sum, ← Equiv.sum_comp castEquiv.symm fun j ↦
        e (algebraMap F K₁ (c (castEquiv j)) * (α₁ ^ (j : ℕ)) ^ i)]
      have hsum : ∑ j : Fin (Fintype.card K₂ - 1),
          e (algebraMap F K₁ (c (castEquiv (castEquiv.symm j))) *
            (α₁ ^ ((castEquiv.symm j : ℕ))) ^ i) =
          ∑ j : Fin (Fintype.card K₂ - 1),
            algebraMap F K₂ (c j) * ((e α₁) ^ (j : ℕ)) ^ i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Equiv.apply_symm_apply, map_mul, AlgEquiv.commutes, map_pow]
        rfl
      rw [hsum, hc i hi1 hiδ]
  exact hpeq₁.trans (isPermutationEquivalent_bchCode_same_field hα₁' hα₂ δ)

/-- Minimum Hamming distance of `bchCode F α δ` is independent of the choice of primitive root `α`
and extension field `K` of fixed cardinality. -/
theorem hammingMinDist_bchCode_eq_of_card_eq {K₁ K₂ : Type*}
    [Field K₁] [Fintype K₁] [Algebra F K₁] [Field K₂] [Fintype K₂] [Algebra F K₂]
    (hcard : Fintype.card K₁ = Fintype.card K₂)
    {α₁ : K₁} (hα₁ : IsPrimitiveRoot α₁ (Fintype.card K₁ - 1))
    {α₂ : K₂} (hα₂ : IsPrimitiveRoot α₂ (Fintype.card K₂ - 1)) (δ : ℕ) :
    (bchCode F α₁ δ : Set (Fin (Fintype.card K₁ - 1) → F)).hammingMinDist =
      (bchCode F α₂ δ : Set (Fin (Fintype.card K₂ - 1) → F)).hammingMinDist :=
  (isPermutationEquivalent_bchCode hcard hα₁ hα₂ δ).hammingMinDist_eq

/-- Dimension of `bchCode F α δ` is independent of the choice of primitive root `α` and extension
field `K` of fixed cardinality. -/
theorem finrank_bchCode_eq_of_card_eq {K₁ K₂ : Type*}
    [Field K₁] [Fintype K₁] [Algebra F K₁] [Field K₂] [Fintype K₂] [Algebra F K₂]
    (hcard : Fintype.card K₁ = Fintype.card K₂)
    {α₁ : K₁} (hα₁ : IsPrimitiveRoot α₁ (Fintype.card K₁ - 1))
    {α₂ : K₂} (hα₂ : IsPrimitiveRoot α₂ (Fintype.card K₂ - 1)) (δ : ℕ) :
    Module.finrank F (bchCode F α₁ δ) = Module.finrank F (bchCode F α₂ δ) :=
  (isPermutationEquivalent_bchCode hcard hα₁ hα₂ δ).finrank_eq

end BCHProperties

/-! ### Cyclotomic dimension formula for `δ = k * ((q ^ m - 1) / (q - 1)) + 1` -/

section CyclotomicDimension

private lemma geom_sum_mul_pred_nat (q m : ℕ) (hq : 1 ≤ q) :
    (∑ s ∈ Finset.range m, q ^ s) * (q - 1) = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    zify [hq, Nat.one_le_pow m q hq, Nat.one_le_pow (m + 1) q hq]
    ring

private def baseQDigits (q m : ℕ) (hq : 0 < q) : (Fin m → Fin q) ≃ Fin (q ^ m) :=
  match m with
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun d ↦ by ext i; exact Fin.elim0 i
      right_inv := fun x ↦ Fin.ext (Nat.lt_one_iff.mp (by rw [← pow_zero q]; exact x.isLt)).symm }
  | m + 1 =>
    let ih := baseQDigits q m hq
    { toFun := fun d ↦
        ⟨(d 0 : ℕ) + q * (ih (fun i ↦ d i.succ) : ℕ), by
          calc (d 0 : ℕ) + q * (ih (fun i ↦ d i.succ) : ℕ)
              < q + q * (ih (fun i ↦ d i.succ) : ℕ) := Nat.add_lt_add_right (d 0).isLt _
            _ = q * ((ih (fun i ↦ d i.succ) : ℕ) + 1) := by ring
            _ ≤ q * q ^ m := Nat.mul_le_mul_left q (ih _).isLt
            _ = q ^ (m + 1) := (pow_succ' q m).symm⟩
      invFun := fun x ↦ Fin.cons ⟨x.val % q, Nat.mod_lt _ hq⟩
        (ih.symm ⟨x.val / q, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.isLt)⟩)
      left_inv := fun d ↦ by
        ext i
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          rw [add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (d 0).isLt]
        | succ j =>
          simp only [Fin.cons_succ]
          have hlt_mul : (d 0 : ℕ) + q * (ih (fun k ↦ d k.succ) : ℕ) < q * q ^ m := by
            calc
              (d 0 : ℕ) + q * (ih (fun k ↦ d k.succ) : ℕ)
                  < q + q * (ih (fun k ↦ d k.succ) : ℕ) := Nat.add_lt_add_right (d 0).isLt _
              _ = q * ((ih (fun k ↦ d k.succ) : ℕ) + 1) := by ring
              _ ≤ q * q ^ m := Nat.mul_le_mul_left q (ih _).isLt
          have hfin : (⟨((d 0 : ℕ) + q * (ih (fun k ↦ d k.succ) : ℕ)) / q,
              Nat.div_lt_of_lt_mul hlt_mul⟩ : Fin (q ^ m)) =
              ih (fun k ↦ d k.succ) := Fin.ext (by
            change ((d 0 : ℕ) + q * (ih (fun k ↦ d k.succ) : ℕ)) / q =
              (ih (fun k ↦ d k.succ) : ℕ)
            rw [add_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt (d 0).isLt, add_zero])
          rw [hfin, ih.symm_apply_apply]
      right_inv := fun x ↦ by
        ext
        simp only [Fin.cons_zero, Fin.cons_succ, ih.apply_symm_apply]
        exact Nat.mod_add_div x.val q }

private lemma val_baseQDigits (q m : ℕ) (hq : 0 < q) (d : Fin m → Fin q) :
    (baseQDigits q m hq d : ℕ) = ∑ s : Fin m, (d s : ℕ) * q ^ (s : ℕ) := by
  induction m with
  | zero => simp [baseQDigits]
  | succ m ih =>
    have hdef : (baseQDigits q (m + 1) hq d : ℕ) =
        (d 0 : ℕ) + q * (baseQDigits q m hq (fun i ↦ d i.succ) : ℕ) := rfl
    rw [hdef, ih, Finset.mul_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun (s : Fin m) _ ↦ ?_
    rw [Fin.val_succ, pow_succ']
    ring

private def shiftDigitsPerm (q m : ℕ) : Equiv.Perm (Fin (m + 1) → Fin q) :=
  Equiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Fin q) (cyclicShiftPerm (m + 1))

private lemma shiftDigitsPerm_apply (q m : ℕ) (f : Fin (m + 1) → Fin q) (x : Fin (m + 1)) :
    shiftDigitsPerm q m f x = f ((cyclicShiftPerm (m + 1)).symm x) := by
  simp [shiftDigitsPerm, Equiv.piCongrLeft_apply]

private lemma shiftDigitsPerm_pow_apply (q m t : ℕ) (f : Fin (m + 1) → Fin q)
    (x : Fin (m + 1)) :
    ((shiftDigitsPerm q m ^ t) f) x = f (((cyclicShiftPerm (m + 1)) ^ t).symm x) := by
  induction t generalizing f x with
  | zero => rfl
  | succ t iht =>
    rw [pow_succ, Equiv.Perm.mul_apply, iht, shiftDigitsPerm_apply]
    change f ((cyclicShiftPerm (m + 1))⁻¹ (((cyclicShiftPerm (m + 1)) ^ t)⁻¹ x)) =
      f (((cyclicShiftPerm (m + 1)) ^ (t + 1))⁻¹ x)
    rw [← Equiv.Perm.mul_apply, ← mul_inv_rev, ← pow_succ]

private lemma shiftDigitsPerm_pow_const (q m t : ℕ) (c : Fin q) :
    (shiftDigitsPerm q m ^ t) (fun _ ↦ c) = fun _ ↦ c := by
  ext x
  rw [shiftDigitsPerm_pow_apply]

private lemma cyclicShiftPerm_pow_apply_val (n t : ℕ) [NeZero n] (x : Fin n) :
    (((cyclicShiftPerm n) ^ t) x : ℕ) = ((x : ℕ) + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ t iht =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, iht, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma val_shiftDigitsPerm (q m : ℕ) (hq : 0 < q) (d : Fin (m + 1) → Fin q) :
    q * (baseQDigits q (m + 1) hq d : ℕ) =
      (baseQDigits q (m + 1) hq (shiftDigitsPerm q m d) : ℕ) +
        (d (Fin.last m) : ℕ) * (q ^ (m + 1) - 1) := by
  rw [val_baseQDigits, val_baseQDigits, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0 : shiftDigitsPerm q m d 0 = d (Fin.last m) := by
    rw [shiftDigitsPerm_apply]
    congr 1
    refine Fin.ext ?_
    rw [cyclicShiftPerm_symm_apply_val, Fin.val_zero, zero_add, Fin.val_last,
      Nat.add_sub_cancel, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
  have hsucc : ∀ i : Fin m, shiftDigitsPerm q m d i.succ = d i.castSucc := fun i ↦ by
    rw [shiftDigitsPerm_apply]
    congr 1
    refine Fin.ext ?_
    rw [cyclicShiftPerm_symm_apply_val, Fin.val_succ, Fin.val_castSucc]
    rw [show (i : ℕ) + 1 + (m + 1 - 1) = (i : ℕ) + (m + 1) from by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.isLt)
  rw [h0, Fin.val_zero, pow_zero, mul_one]
  have hsum : ∑ i : Fin m, q * ((d i.castSucc : ℕ) * q ^ (i.castSucc : ℕ)) =
      ∑ i : Fin m, (shiftDigitsPerm q m d i.succ : ℕ) * q ^ (i.succ : ℕ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hsucc i, Fin.val_castSucc, Fin.val_succ, pow_succ']; ring
  rw [mul_add, Finset.mul_sum, hsum, Fin.val_last, pow_succ']
  have h1 : 1 ≤ q * q ^ m := by rw [← pow_succ']; exact Nat.one_le_pow (m + 1) q hq
  zify [h1]
  ring

private lemma mod_pow_shiftDigitsPerm (q m : ℕ) (hq : 1 < q) (d : Fin (m + 1) → Fin q)
    (hd_top : d ≠ fun _ ↦ ⟨q - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) (r : ℕ) :
    ((baseQDigits q (m + 1) (by omega) d : ℕ) * q ^ r) % (q ^ (m + 1) - 1) =
      (baseQDigits q (m + 1) (by omega) ((shiftDigitsPerm q m ^ r) d) : ℕ) := by
  set n := q ^ (m + 1) - 1
  have hq0 : 0 < q := by omega
  let val : (Fin (m + 1) → Fin q) → ℕ := fun f ↦ (baseQDigits q (m + 1) hq0 f : ℕ)
  have htop_val : val (fun _ ↦ ⟨q - 1, Nat.sub_lt hq0 Nat.one_pos⟩) = n := by
    dsimp [val]
    rw [val_baseQDigits]
    change ∑ _s : Fin (m + 1), (q - 1) * q ^ (_s : ℕ) = q ^ (m + 1) - 1
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, mul_comm]
    exact geom_sum_mul_pred_nat q (m + 1) (by omega)
  have hlt_of_ne : ∀ d' : Fin (m + 1) → Fin q,
      d' ≠ (fun _ ↦ ⟨q - 1, Nat.sub_lt hq0 Nat.one_pos⟩) → val d' < n := fun d' hd' ↦ by
    have hle : val d' ≤ n := Nat.le_sub_one_of_lt (baseQDigits q (m + 1) hq0 d').isLt
    have hne : val d' ≠ n := fun heq ↦ hd'
      ((baseQDigits q (m + 1) hq0).injective (Fin.ext (heq.trans htop_val.symm)))
    omega
  change val d * q ^ r % n = val ((shiftDigitsPerm q m ^ r) d)
  induction r with
  | zero =>
    simp only [pow_zero, mul_one, Equiv.Perm.one_apply]
    exact Nat.mod_eq_of_lt (hlt_of_ne d hd_top)
  | succ r ih =>
    have h1 : (val d * q ^ r * q) % n = ((val d * q ^ r % n) * q) % n := by
      rw [Nat.mul_mod (val d * q ^ r) q n, Nat.mul_mod (val d * q ^ r % n) q n, Nat.mod_mod]
    rw [pow_succ, ← mul_assoc, h1, ih, mul_comm _ q, val_shiftDigitsPerm q m hq0]
    have hd'_ne : (shiftDigitsPerm q m ^ (r + 1)) d ≠
        fun _ ↦ ⟨q - 1, Nat.sub_lt hq0 Nat.one_pos⟩ := fun heq ↦
      hd_top ((shiftDigitsPerm q m ^ (r + 1)).injective
        (heq.trans (shiftDigitsPerm_pow_const q m (r + 1) _).symm))
    change (val (shiftDigitsPerm q m ((shiftDigitsPerm q m ^ r) d)) +
        ((shiftDigitsPerm q m ^ r) d (Fin.last m) : ℕ) * n) % n =
      val ((shiftDigitsPerm q m ^ (r + 1)) d)
    rw [Nat.add_mul_mod_self_right, ← Equiv.Perm.mul_apply, ← pow_succ']
    exact Nat.mod_eq_of_lt (hlt_of_ne _ hd'_ne)

private lemma pow_mul_mod_eq {K : Type*} [CommMonoid K] {α : K} {n : ℕ}
    (hα : α ^ n = 1) (j q r : ℕ) :
    (α ^ j) ^ (q ^ r) = α ^ ((j * q ^ r) % n) := by
  rw [← pow_mul]
  conv_lhs => rw [← Nat.div_add_mod (j * q ^ r) n]
  rw [pow_add, pow_mul, hα, one_pow, one_mul]

private lemma bchGenPoly_root_mem_iff {F K : Type*} [Field F] [DecidableEq F] [Fintype F]
    [Field K] [DecidableEq K] [Fintype K] [Algebra F K]
    {m₀ : ℕ} (hm : Module.finrank F K = m₀ + 1)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1))
    {δ : ℕ} (hδ_le : δ ≤ Fintype.card K - 1) (j : Fin (Fintype.card K - 1)) :
    α ^ (j : ℕ) ∈ ((bchGenPoly F α δ).map (algebraMap F K)).roots.toFinset ↔
      ∃ r : ℕ, 1 ≤ ((j : ℕ) * Fintype.card F ^ r) % (Fintype.card K - 1) ∧
        ((j : ℕ) * Fintype.card F ^ r) % (Fintype.card K - 1) < δ := by
  have hK_card : Fintype.card K = Fintype.card F ^ (m₀ + 1) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K), hm]
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hn_pos : 0 < Fintype.card K - 1 := by
    rw [hK_card]
    have : 2 ≤ Fintype.card F ^ (m₀ + 1) :=
      le_trans hq1 (Nat.le_self_pow (Nat.succ_ne_zero m₀) (Fintype.card F))
    omega
  have instNz : NeZero (Fintype.card K - 1) := ⟨hn_pos.ne'⟩
  rw [Multiset.mem_toFinset, mem_roots (map_ne_zero (bchGenPoly_ne_zero F hα δ)), IsRoot.def,
    eval_map, ← aeval_def, ← minpoly.dvd_iff, bchGenPoly_def]
  have hint_j : IsIntegral F (α ^ (j : ℕ)) := Algebra.IsIntegral.isIntegral _
  have hirr_j : Irreducible (minpoly F (α ^ (j : ℕ))) := minpoly.irreducible hint_j
  constructor
  · intro hdvd
    by_contra hnot
    refine not_dvd_lcm_of_prime hirr_j.prime (Finset.Ico 1 δ) (fun i ↦ minpoly F (α ^ i))
      (fun i hi hdvd_i ↦ hnot ?_) hdvd
    rw [Finset.mem_Ico] at hi
    have hint_i : IsIntegral F (α ^ i) := Algebra.IsIntegral.isIntegral _
    have heq_mp : minpoly F (α ^ (j : ℕ)) = minpoly F (α ^ i) :=
      eq_of_monic_of_associated (minpoly.monic hint_j) (minpoly.monic hint_i)
        (hirr_j.associated_of_dvd (minpoly.irreducible hint_i) hdvd_i)
    obtain ⟨r, hr⟩ := (TauCeti.FiniteField.mem_orbit_iff_exists_pow_card_pow F).mp
      ((TauCeti.FiniteField.mem_orbit_iff_minpoly_eq F).mpr heq_mp)
    have hqm_fix : ∀ x : K, x ^ (Fintype.card F ^ (m₀ + 1)) = x := fun x ↦ by
      rw [← hK_card]; exact FiniteField.pow_card x
    have hpow_iter : ∀ t : ℕ, ∀ x : K, x ^ (Fintype.card F ^ (t * (m₀ + 1))) = x := fun t x ↦ by
      induction t with
      | zero => simp
      | succ t iht => rw [add_mul, one_mul, pow_add, pow_mul, iht, hqm_fix]
    let s := (m₀ + 1) - r % (m₀ + 1)
    have hrs : r + s = (r / (m₀ + 1) + 1) * (m₀ + 1) := by
      have hdiv := Nat.div_add_mod r (m₀ + 1)
      have hmod : r % (m₀ + 1) < m₀ + 1 := Nat.mod_lt r (Nat.succ_pos m₀)
      rw [add_mul, one_mul, mul_comm (r / (m₀ + 1)) (m₀ + 1)]
      omega
    have hpow_s : (α ^ (j : ℕ)) ^ (Fintype.card F ^ s) = α ^ i := by
      rw [← hr, ← pow_mul, ← pow_add, hrs, hpow_iter]
    have hij : ((j : ℕ) * Fintype.card F ^ s) % (Fintype.card K - 1) = i := hα.injOn_pow
      (Finset.mem_range.mpr (Nat.mod_lt _ hn_pos))
      (Finset.mem_range.mpr (hi.2.trans_le hδ_le))
      ((pow_mul_mod_eq hα.pow_eq_one j (Fintype.card F) s).symm.trans hpow_s)
    exact ⟨s, hij ▸ hi.1, hij ▸ hi.2⟩
  · rintro ⟨r, hr1, hrδ⟩
    refine dvd_trans ?_ (Finset.dvd_lcm (Finset.mem_Ico.mpr ⟨hr1, hrδ⟩))
    have horb : α ^ (((j : ℕ) * Fintype.card F ^ r) % (Fintype.card K - 1)) ∈
        MulAction.orbit (Subgroup.zpowers (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic F K))
          (α ^ (j : ℕ)) := by
      rw [← pow_mul_mod_eq hα.pow_eq_one j (Fintype.card F) r]
      exact TauCeti.FiniteField.pow_card_pow_mem_orbit F (α ^ (j : ℕ)) r
    rw [(TauCeti.FiniteField.mem_orbit_iff_minpoly_eq F).mp horb]

private lemma card_baseQDigits_all_ge (q m k : ℕ) :
    (Finset.univ.filter fun d : Fin m → Fin q ↦ ∀ s : Fin m, k ≤ (d s : ℕ)).card =
      (q - k) ^ m := by
  have heq : (Finset.univ.filter fun d : Fin m → Fin q ↦ ∀ s : Fin m, k ≤ (d s : ℕ)).card =
      Fintype.card (Fin m → Fin (q - k)) := by
    refine Finset.card_bij
      (fun d hd s ↦ ⟨(d s : ℕ) -
          k, Nat.sub_lt_sub_right ((Finset.mem_filter.mp hd).2 s) (d s).isLt⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro d₁ hd₁ d₂ hd₂ h
      rw [Finset.mem_filter] at hd₁ hd₂
      ext s
      have hs := congrArg Fin.val (congrFun h s)
      dsimp only at hs
      have h1 : k ≤ (d₁ s : ℕ) := hd₁.2 s
      have h2 : k ≤ (d₂ s : ℕ) := hd₂.2 s
      omega
    · intro g _
      exact ⟨fun s ↦ ⟨k + (g s : ℕ), by have hgs := (g s).isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s ↦ by simp⟩, by ext s; simp⟩
  simpa only [Fintype.card_fun, Fintype.card_fin] using heq

private lemma exists_shift_lt_of_digit_lt {q m₀ k δ : ℕ} (hq1 : 1 < q) (hk1 : 1 ≤ k)
    (hδ_sub : δ - 1 = ∑ s : Fin (m₀ + 1), k * q ^ (s : ℕ))
    (d : Fin (m₀ + 1) → Fin q) (hd0 : d ≠ fun _ ↦ ⟨0, by omega⟩)
    (hd_top : d ≠ fun _ ↦ ⟨q - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
    {s₀ : Fin (m₀ + 1)} (hlt_k : (d s₀ : ℕ) < k) :
    ∃ r : ℕ, 1 ≤ ((baseQDigits q (m₀ + 1) (by omega) d : ℕ) * q ^ r) % (q ^ (m₀ + 1) - 1) ∧
      ((baseQDigits q (m₀ + 1) (by omega) d : ℕ) * q ^ r) % (q ^ (m₀ + 1) - 1) < δ := by
  have hq0 : 0 < q := by omega
  let r : ℕ := m₀ - (s₀ : ℕ)
  refine ⟨r, ?_⟩
  set d' := (shiftDigitsPerm q m₀ ^ r) d
  rw [mod_pow_shiftDigitsPerm q m₀ hq1 d hd_top r]
  have hr : d' (Fin.last m₀) = d s₀ := by
    dsimp [d']
    rw [shiftDigitsPerm_pow_apply]
    congr 1
    refine (Equiv.symm_apply_eq _).mpr (Fin.ext ?_)
    rw [cyclicShiftPerm_pow_apply_val, Fin.val_last]
    dsimp [r]
    have hs₀ : (s₀ : ℕ) ≤ m₀ := Nat.le_of_lt_succ s₀.isLt
    rw [Nat.add_sub_of_le hs₀, Nat.mod_eq_of_lt (Nat.lt_succ_self m₀)]
  have hd'_pos : 1 ≤ (baseQDigits q (m₀ + 1) hq0 d' : ℕ) := by
    by_contra h0
    have h0' : (baseQDigits q (m₀ + 1) hq0 d' : ℕ) = 0 := by omega
    have hd'0 : d' = fun _ ↦ ⟨0, hq0⟩ := (baseQDigits q (m₀ + 1) hq0).injective
      (Fin.ext (by rw [h0', val_baseQDigits]; simp))
    exact hd0 ((shiftDigitsPerm q m₀ ^ r).injective
      (hd'0.trans (shiftDigitsPerm_pow_const q m₀ r ⟨0, hq0⟩).symm))
  have hd'_lt : (baseQDigits q (m₀ + 1) hq0 d' : ℕ) < δ := by
    rw [val_baseQDigits, Fin.sum_univ_castSucc, Fin.val_last, hr]
    have hsum_cast : ∑ i : Fin m₀, (d' i.castSucc : ℕ) * q ^ (i.castSucc : ℕ) ≤ q ^ m₀ - 1 := by
      have hle_sum : ∑ i : Fin m₀, (d' i.castSucc : ℕ) * q ^ (i.castSucc : ℕ) ≤
          ∑ i : Fin m₀, (q - 1) * q ^ (i.castSucc : ℕ) :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (by have := (d' i.castSucc).isLt; omega)
      refine hle_sum.trans_eq ?_
      simp only [Fin.val_castSucc]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, mul_comm]
      exact geom_sum_mul_pred_nat q m₀ (by omega)
    have hlast_le : (d s₀ : ℕ) ≤ k - 1 := by omega
    have h1 : (d s₀ : ℕ) * q ^ m₀ ≤ (k - 1) * q ^ m₀ := Nat.mul_le_mul_right _ hlast_le
    have hqm₀ : 1 ≤ q ^ m₀ := Nat.one_le_pow m₀ q hq0
    have h2 : (q ^ m₀ - 1) + (k - 1) * q ^ m₀ = k * q ^ m₀ - 1 := by
      rw [Nat.mul_sub_right_distrib, one_mul]
      have : q ^ m₀ ≤ k * q ^ m₀ := Nat.le_mul_of_pos_left _ hk1
      omega
    have h3 : k * q ^ m₀ ≤ δ - 1 := by
      rw [hδ_sub, Fin.sum_univ_castSucc, Fin.val_last]
      exact Nat.le_add_left _ _
    have hkqm₀ : 1 ≤ k * q ^ m₀ := Nat.mul_pos hk1 hqm₀
    omega
  exact ⟨hd'_pos, hd'_lt⟩

private lemma all_digits_ge_not_shift_lt {q m₀ k δ : ℕ} (hq1 : 1 < q) (hk_lt : k < q)
    (hδ_sub : δ - 1 = ∑ s : Fin (m₀ + 1), k * q ^ (s : ℕ))
    (d : Fin (m₀ + 1) → Fin q) (hd_bot : d ≠ fun _ ↦ ⟨k, hk_lt⟩)
    (hd_top : d ≠ fun _ ↦ ⟨q - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
    (hd_ge : ∀ s : Fin (m₀ + 1), k ≤ (d s : ℕ)) (r : ℕ) :
    ¬ ((baseQDigits q (m₀ + 1) (by omega) d : ℕ) * q ^ r) % (q ^ (m₀ + 1) - 1) < δ := by
  have hq0 : 0 < q := by omega
  rw [mod_pow_shiftDigitsPerm q m₀ hq1 d hd_top r]
  set d_bot : Fin (m₀ + 1) → Fin q := fun _ ↦ ⟨k, hk_lt⟩
  set d' := (shiftDigitsPerm q m₀ ^ r) d
  have hd'_ge : ∀ s : Fin (m₀ + 1), k ≤ (d' s : ℕ) := fun s ↦ by
    dsimp [d']; rw [shiftDigitsPerm_pow_apply]; exact hd_ge _
  have hd'_ne_bot : d' ≠ d_bot := fun heq ↦ hd_bot ((shiftDigitsPerm q m₀ ^ r).injective
    (heq.trans (shiftDigitsPerm_pow_const q m₀ r ⟨k, hk_lt⟩).symm))
  have hbot_le : (baseQDigits q (m₀ + 1) hq0 d_bot : ℕ) ≤
      (baseQDigits q (m₀ + 1) hq0 d' : ℕ) := by
    rw [val_baseQDigits, val_baseQDigits]
    exact Finset.sum_le_sum fun s _ ↦ Nat.mul_le_mul_right _ (hd'_ge s)
  have hbot_ne : (baseQDigits q (m₀ + 1) hq0 d_bot : ℕ) ≠
      (baseQDigits q (m₀ + 1) hq0 d' : ℕ) := fun heq ↦ hd'_ne_bot
    ((baseQDigits q (m₀ + 1) hq0).injective (Fin.ext heq.symm))
  have hd_bot_val : (baseQDigits q (m₀ + 1) hq0 d_bot : ℕ) = δ - 1 := by
    rw [val_baseQDigits, hδ_sub]
  omega

private lemma bchGenPoly_compl_card_eq {F K : Type*} [Field F] [DecidableEq F] [Finite F]
    [Field K] [DecidableEq K] [Fintype K] [Algebra F K]
    {m₀ : ℕ} (hm : Module.finrank F K = m₀ + 1)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1)) (δ : ℕ) :
    (Fintype.card K - 1) - (bchGenPoly F α δ).natDegree =
      (Finset.univ.filter fun j : Fin (Fintype.card K - 1) ↦
        α ^ (j : ℕ) ∉ ((bchGenPoly F α δ).map (algebraMap F K)).roots.toFinset).card := by
  have instFintypeF : Fintype F := Fintype.ofFinite F
  set q := Fintype.card F
  set n := Fintype.card K - 1
  have hK_card : Fintype.card K = q ^ (m₀ + 1) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K), hm]
  have hn_eq : n = q ^ (m₀ + 1) - 1 := congrArg (· - 1) hK_card
  have hq1 : 1 < q := Fintype.one_lt_card
  have hq0 : 0 < q := by omega
  have hn_pos : 0 < n := by
    rw [hn_eq]; have : 2 ≤ q ^ (m₀ + 1) := le_trans hq1 (Nat.le_self_pow (Nat.succ_ne_zero m₀) q)
    omega
  have instNz : NeZero n := ⟨hn_pos.ne'⟩
  have hsep_xn : Separable (X ^ n - 1 : F[X]) := by
    have hn_cast : (n : F) ≠ 0 := by
      rw [hn_eq, Nat.cast_sub (Nat.one_le_pow (m₀ + 1) q hq0), Nat.cast_pow,
        Nat.cast_card_eq_zero F, zero_pow (Nat.succ_ne_zero m₀), Nat.cast_one, zero_sub,
        neg_ne_zero]
      exact one_ne_zero
    simpa only [map_one] using separable_X_pow_sub_C (1 : F) hn_cast one_ne_zero
  have hsplits_xn : (X ^ n - 1 : K[X]).Splits := by
    rw [splits_iff_card_roots, show (X ^ n - 1 : K[X]).natDegree = n from by
      rw [show (X ^ n - 1 : K[X]) = X ^ n - C 1 from rfl, natDegree_X_pow_sub_C]]
    have hinj : (Finset.univ : Finset (Fin n)).image (fun j : Fin n ↦ α ^ (j : ℕ)) ⊆
        (X ^ n - 1 : K[X]).roots.toFinset := fun x hx ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, show (X ^ n - 1 : K[X]) = X ^ n - C 1 from rfl,
        mem_roots (X_pow_sub_C_ne_zero hn_pos (1 : K)), IsRoot.def, eval_sub, eval_pow, eval_X,
        eval_C, pow_right_comm, hα.pow_eq_one, one_pow, sub_self]
    have hcard_le : n ≤ (X ^ n - 1 : K[X]).roots.card := calc
      n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ = ((Finset.univ : Finset (Fin n)).image (fun j : Fin n ↦ α ^ (j : ℕ))).card :=
        (Finset.card_image_of_injective _ fun j₁ j₂ hj ↦ Fin.ext (hα.injOn_pow
          (Finset.mem_range.mpr j₁.isLt) (Finset.mem_range.mpr j₂.isLt) hj)).symm
      _ ≤ (X ^ n - 1 : K[X]).roots.toFinset.card := Finset.card_le_card hinj
      _ ≤ (X ^ n - 1 : K[X]).roots.card := Multiset.toFinset_card_le _
    have hcr : (X ^ n - C (1 : K)).roots.card ≤ n :=
      (card_roots' _).trans_eq (natDegree_X_pow_sub_C (1 : K))
    exact le_antisymm (by simpa only [map_one] using hcr) hcard_le
  have hdvd_map : (bchGenPoly F α δ).map (algebraMap F K) ∣ (X ^ n - 1 : K[X]) := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      using Polynomial.map_dvd (algebraMap F K) (bchGenPoly_dvd_X_pow_sub_one F hα δ)
  have hsplits_g : ((bchGenPoly F α δ).map (algebraMap F K)).Splits :=
    Splits.of_dvd hsplits_xn (X_pow_sub_C_ne_zero hn_pos (1 : K)) hdvd_map
  have hdeg_g : (bchGenPoly F α δ).natDegree =
      ((bchGenPoly F α δ).map (algebraMap F K)).roots.toFinset.card := by
    rw [← natDegree_map (algebraMap F K), hsplits_g.natDegree_eq_card_roots,
      Multiset.toFinset_card_of_nodup (nodup_roots (hsep_xn.of_dvd
        (bchGenPoly_dvd_X_pow_sub_one F hα δ)).map)]
  have hroot_sub : ((bchGenPoly F α δ).map (algebraMap F K)).roots.toFinset ⊆
      (Finset.univ : Finset (Fin n)).image (fun j : Fin n ↦ α ^ (j : ℕ)) := fun β hβ ↦ by
    have hβ_xn := Multiset.mem_of_le
      (roots.le_of_dvd (X_pow_sub_C_ne_zero hn_pos (1 : K)) hdvd_map) (Multiset.mem_toFinset.mp hβ)
    rw [mem_roots (X_pow_sub_C_ne_zero hn_pos (1 : K)), IsRoot.def, eval_sub, eval_pow, eval_X,
      eval_C, sub_eq_zero] at hβ_xn
    have hβ0 : β ≠ 0 := fun h ↦ one_ne_zero (by
      rw [h, zero_pow hn_pos.ne'] at hβ_xn
      exact hβ_xn.symm)
    obtain ⟨j, hj⟩ := (primRootEquivNonzero hα).surjective ⟨β, hβ0⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
      (coe_primRootEquivNonzero_apply hα j).symm.trans (congrArg Subtype.val hj)⟩
  have himg_card : ((Finset.univ : Finset (Fin n)).image (fun j : Fin n ↦ α ^ (j : ℕ))).card =
      n := by
    rw [Finset.card_image_of_injective _ fun j₁ j₂ hj ↦ Fin.ext (hα.injOn_pow
      (Finset.mem_range.mpr j₁.isLt) (Finset.mem_range.mpr j₂.isLt) hj), Finset.card_fin]
  have hnon_eq : (Finset.univ.filter fun j : Fin n ↦
        α ^ (j : ℕ) ∉ ((bchGenPoly F α δ).map (algebraMap F K)).roots.toFinset).card =
      ((Finset.univ : Finset (Fin n)).image (fun j : Fin n ↦ α ^ (j : ℕ)) \
        ((bchGenPoly F α δ).map (algebraMap F K)).roots.toFinset).card :=
    Finset.card_bij (fun j _ ↦ α ^ (j : ℕ))
      (fun j hj ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), (Finset.mem_filter.mp hj).2⟩)
      (fun j₁ _ j₂ _ hj ↦ Fin.ext (hα.injOn_pow
        (Finset.mem_range.mpr j₁.isLt) (Finset.mem_range.mpr j₂.isLt) hj))
      (fun β hβ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hβ).1
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hβ).2⟩, rfl⟩)
  rw [hdeg_g, hnon_eq, Finset.card_sdiff_of_subset hroot_sub, himg_card]

/-- **Dimension of Primitive Narrow-Sense BCH Codes of Designed Distance
`k * ((q^m - 1)/(q - 1)) + 1`**:
for a finite field `F` of cardinality `q`, a finite extension `K / F` of degree `m = [K : F] ≥ 1`,
a primitive `(q^m - 1)`-th root of unity `α : K`, and `1 ≤ k ≤ q - 2`, the code `bchCode F α δ`
with `δ = k * ((q^m - 1) / (q - 1)) + 1` has `F`-dimension `(q - k) ^ m - 1`. -/
theorem finrank_bchCode_mul_add_one {F K : Type*} [Field F] [DecidableEq F] [Fintype F]
    [Field K] [Fintype K] [Algebra F K] {m : ℕ} (hm : Module.finrank F K = m) (hm_pos : 0 < m)
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card F - 2) :
    Module.finrank F (bchCode F α (k * ((Fintype.card K - 1) / (Fintype.card F - 1)) + 1)) =
      (Fintype.card F - k) ^ m - 1 := by
  classical
  set q := Fintype.card F
  set n := Fintype.card K - 1
  set δ := k * (n / (q - 1)) + 1
  have hq3 : 3 ≤ q := by omega
  have hq1 : 1 < q := by omega
  have hq0 : 0 < q := by omega
  have hk_lt : k < q := by omega
  have hK_card : Fintype.card K = q ^ m := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K), hm]
  have hn_eq : n = q ^ m - 1 := congrArg (· - 1) hK_card
  have hn_pos : 0 < n := by
    rw [hn_eq]; have : 2 ≤ q ^ m := le_trans (by omega) (Nat.le_self_pow hm_pos.ne' q); omega
  have instNz : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hdiv_eq : n / (q - 1) = ∑ s ∈ Finset.range (m₀ + 1), q ^ s := by
    rw [hn_eq, ← geom_sum_mul_pred_nat q (m₀ + 1) (by omega), Nat.mul_div_cancel _ (by omega)]
  have hδ_sub : δ - 1 = ∑ s : Fin (m₀ + 1), k * q ^ (s : ℕ) := by
    change k * (n / (q - 1)) + 1 - 1 = _
    rw [Nat.add_sub_cancel, hdiv_eq, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  have hδ_le : δ ≤ n := by
    have hlt : δ - 1 < n := by
      rw [hδ_sub, hn_eq, ← geom_sum_mul_pred_nat q (m₀ + 1) (by omega),
        Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_lt_sum
        (fun s _ ↦ (Nat.mul_le_mul_right (q ^ (s : ℕ)) (Nat.le_sub_one_of_lt hk_lt)).trans_eq
          (mul_comm _ _))
        ⟨⟨0, Nat.succ_pos m₀⟩, Finset.mem_univ _, ?_⟩
      simp only [pow_zero, mul_one, one_mul]
      omega
    omega
  have hdim_eq : Module.finrank F (bchCode F α δ) = n - (bchGenPoly F α δ).natDegree :=
    finrank_cyclicCodeOfGenPoly (bchGenPoly_dvd_X_pow_sub_one F hα δ)
  let nonRoots : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    α ^ (j : ℕ) ∉ ((bchGenPoly F α δ).map (algebraMap F K)).roots.toFinset
  let d_zero : Fin (m₀ + 1) → Fin q := fun _ ↦ ⟨0, hq0⟩
  let d_bot : Fin (m₀ + 1) → Fin q := fun _ ↦ ⟨k, hk_lt⟩
  let d_top : Fin (m₀ + 1) → Fin q := fun _ ↦ ⟨q - 1, Nat.sub_lt hq0 Nat.one_pos⟩
  have hd_zero_val : (baseQDigits q (m₀ + 1) hq0 d_zero : ℕ) = 0 := by
    rw [val_baseQDigits]; simp [d_zero]
  have hd_bot_val : (baseQDigits q (m₀ + 1) hq0 d_bot : ℕ) = δ - 1 := by
    rw [val_baseQDigits, hδ_sub]
  have hd_top_val : (baseQDigits q (m₀ + 1) hq0 d_top : ℕ) = n := by
    rw [val_baseQDigits, hn_eq, ← geom_sum_mul_pred_nat q (m₀ + 1) (by omega),
      Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    simp [d_top, mul_comm]
  have hd_bot_ne_top : d_bot ≠ d_top := fun h ↦ by
    have := congrArg (fun f ↦ (f 0 : ℕ)) h
    dsimp [d_bot, d_top] at this
    omega
  let goodDigits : Finset (Fin (m₀ + 1) → Fin q) :=
    Finset.univ.filter fun d ↦ ∀ s : Fin (m₀ + 1), k ≤ (d s : ℕ)
  have hnon_bij : nonRoots.card = (insert d_zero ((goodDigits.erase d_top).erase d_bot)).card := by
    refine Finset.card_bij
      (fun j _ ↦ (baseQDigits q (m₀ + 1) hq0).symm ⟨(j : ℕ), by omega⟩) ?_ ?_ ?_
    · intro j hj
      have hnot_root := (bchGenPoly_root_mem_iff hm hα hδ_le j).not.mp (Finset.mem_filter.mp hj).2
      set d := (baseQDigits q (m₀ + 1) hq0).symm ⟨(j : ℕ), by omega⟩
      have hd_val : (baseQDigits q (m₀ + 1) hq0 d : ℕ) = (j : ℕ) :=
        congrArg Fin.val ((baseQDigits q (m₀ + 1) hq0).apply_symm_apply ⟨(j : ℕ), by omega⟩)
      have hd_ne_top : d ≠ d_top := fun h ↦ by rw [h, hd_top_val] at hd_val; omega
      by_cases hj0 : (j : ℕ) = 0
      · have hd0 : d = d_zero := (baseQDigits q (m₀ + 1) hq0).injective
          (Fin.ext (by rw [hd_val, hj0, hd_zero_val]))
        rw [hd0]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        have hd0 : d ≠ d_zero := fun h ↦ hj0 (by rw [← hd_val, h, hd_zero_val])
        have hd_ne_bot : d ≠ d_bot := fun h ↦ hnot_root ⟨0,
          by rw [pow_zero, mul_one, Nat.mod_eq_of_lt j.isLt]; omega,
          by rw [pow_zero, mul_one, Nat.mod_eq_of_lt j.isLt, ← hd_val, h, hd_bot_val]; omega⟩
        refine Finset.mem_erase.mpr ⟨hd_ne_bot, Finset.mem_erase.mpr ⟨hd_ne_top,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s₀ ↦ ?_⟩⟩⟩
        by_contra hlt_k
        push Not at hlt_k
        obtain ⟨r, hr1, hrδ⟩ := exists_shift_lt_of_digit_lt hq1 hk1 hδ_sub d hd0 hd_ne_top hlt_k
        rw [hd_val, hn_eq.symm] at hr1 hrδ
        exact hnot_root ⟨r, hr1, hrδ⟩
    · intro j₁ _ j₂ _ h
      have hval := congrArg (fun d ↦ (baseQDigits q (m₀ + 1) hq0 d : ℕ)) h
      simp only [Equiv.apply_symm_apply] at hval
      exact Fin.ext hval
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (Equiv.symm_apply_eq _).mpr (Fin.ext hd_zero_val.symm)⟩
        rw [bchGenPoly_root_mem_iff hm hα hδ_le]
        rintro ⟨r, hr1, _⟩
        simp at hr1
      · rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_filter] at hd
        obtain ⟨hd_ne_bot, hd_ne_top, _, hd_ge⟩ := hd
        set x := (baseQDigits q (m₀ + 1) hq0 d : ℕ)
        have hx_lt_pow : x < q ^ (m₀ + 1) := (baseQDigits q (m₀ + 1) hq0 d).isLt
        have hx_ne : x ≠ n := fun heq ↦ hd_ne_top ((baseQDigits q (m₀ + 1) hq0).injective
          (Fin.ext (by change x = _; rw [heq, hd_top_val])))
        have hx_lt : x < n := by
          rw [hn_eq]
          exact Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hx_lt_pow) (hn_eq ▸ hx_ne)
        refine ⟨⟨x, hx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (Equiv.symm_apply_eq _).mpr (Fin.ext rfl)⟩
        rw [bchGenPoly_root_mem_iff hm hα hδ_le]
        rintro ⟨r, _, hrδ⟩
        have hrδ' : (x * q ^ r) % (q ^ (m₀ + 1) - 1) < δ := by
          have hrδ0 : ((⟨x, hx_lt⟩ : Fin n) : ℕ) * Fintype.card F ^ r % (Fintype.card K - 1) < δ :=
            hrδ
          simpa [q, n, hn_eq] using hrδ0
        exact all_digits_ge_not_shift_lt hq1 hk_lt hδ_sub d hd_ne_bot hd_ne_top hd_ge r hrδ'
  have hd_bot_mem : d_bot ∈ goodDigits :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ le_rfl⟩
  have hd_top_mem : d_top ∈ goodDigits :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ by dsimp [d_top]; omega⟩
  have hzero_notMem : d_zero ∉ (goodDigits.erase d_top).erase d_bot := fun h ↦ by
    have hmem := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).2 0
    simp [d_zero] at hmem
    omega
  rw [hdim_eq, bchGenPoly_compl_card_eq hm hα δ, hnon_bij,
    Finset.card_insert_of_notMem hzero_notMem,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hd_bot_ne_top, hd_bot_mem⟩),
    Finset.card_erase_of_mem hd_top_mem, card_baseQDigits_all_ge q (m₀ + 1) k]
  have hpow_ge : 2 ≤ (q - k) ^ (m₀ + 1) :=
    le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero m₀) (q - k))
  rw [Nat.succ_eq_add_one]
  omega

end CyclotomicDimension

end InformationTheory

/-! ### Finite-field Artin--Schreier splitting and Kummer power fibers -/

namespace FiniteField

/-- If `L` is a finite field of prime characteristic `p` and `a : L` has
`Algebra.trace (ZMod p) L a = 0`, then `X ^ p - X - C a` splits completely over `L`. -/
theorem splits_X_pow_sub_X_sub_C_of_trace_eq_zero {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    [Finite L] [Algebra (ZMod p) L] {a : L} (ha : Algebra.trace (ZMod p) L a = 0) :
    (X ^ p - X - C a : L[X]).Splits := by
  have instChar : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have htr := (FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub (K := ZMod p) (L := L) a).mp ha
  rw [Nat.card_zmod p] at htr
  obtain ⟨y, hy⟩ := htr
  simpa using TauCeti.ArtinSchreier.splits (K := L) (L := L) (p := p) (u := a)
    (y := y) (by simpa using hy)

/-- In a finite field extension `K / F` with intermediate field `E : IntermediateField F K`,
if `v ∣ (Nat.card K - 1) / (Nat.card E - 1)` (`0 < v`), then for every nonzero `a : K` with `a ∈ E`,
the set `{x : K | x ^ v = a}` has cardinality `v`. -/
theorem card_roots_X_pow_sub_C {F K : Type*} [Field F] [Field K] [Fintype K] [DecidableEq K]
    [Algebra F K] (E : IntermediateField F K) {v : ℕ} (hv_pos : 0 < v)
    (hv_dvd : v ∣ (Nat.card K - 1) / (Nat.card E - 1)) {a : K} (haE : a ∈ E) (ha0 : a ≠ 0) :
    (Finset.univ.filter fun x : K ↦ x ^ v = a).card = v := by
  classical
  have instFinE : Finite E := Subtype.finite
  have instFintypeE : Fintype E := Fintype.ofFinite E
  have instNz : NeZero v := ⟨hv_pos.ne'⟩
  have hE_sub : Nat.card E - 1 ∣ Nat.card K - 1 := by
    rw [Module.natCard_eq_pow_finrank (K := E) (V := K)]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card E) 1 (Module.finrank E K)
  have hvK : v ∣ Nat.card K - 1 := hv_dvd.trans (Nat.div_dvd_of_dvd hE_sub)
  have ha_pow : a ^ ((Nat.card K - 1) / v) = 1 := by
    obtain ⟨m, hm⟩ := hv_dvd
    have hdiv : (Nat.card K - 1) / v = m * (Nat.card E - 1) := by
      have hmul : Nat.card K - 1 = (v * m) * (Nat.card E - 1) := by
        rw [← hm, Nat.div_mul_cancel hE_sub]
      rw [hmul, mul_assoc, Nat.mul_div_cancel_left _ hv_pos]
    have haE0 : (⟨a, haE⟩ : E) ≠ 0 := fun h ↦ ha0 (congrArg Subtype.val h)
    have haE_pow : (⟨a, haE⟩ : E) ^ (Nat.card E - 1) = 1 := by
      have hu : (Units.mk0 (⟨a, haE⟩ : E) haE0) ^ (Nat.card E - 1) = 1 := by
        rw [Nat.card_eq_fintype_card (α := E), ← Fintype.card_units]
        exact pow_card_eq_one
      exact congrArg Units.val hu
    have ha_powE : a ^ (Nat.card E - 1) = 1 := congrArg Subtype.val haE_pow
    rw [hdiv, mul_comm, pow_mul, ha_powE, one_pow]
  obtain ⟨β, hβ⟩ :=
    (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hvK ha0).mpr ha_pow
  obtain ⟨η, hη⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one hvK
  have hβ0 : β ≠ 0 := fun h ↦ ha0 (by rw [← hβ, h, zero_pow hv_pos.ne'])
  have hset_eq : (Finset.univ.filter fun x : K ↦ x ^ v = a) =
      (Finset.univ : Finset (Fin v)).image (fun j : Fin v ↦ β * η ^ (j : ℕ)) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, hx⟩
      have hx_pow : (x / β) ^ v = 1 := by rw [div_pow, hx, hβ, div_self ha0]
      obtain ⟨j, hj_lt, hj_eq⟩ := hη.eq_pow_of_pow_eq_one hx_pow
      exact ⟨⟨j, hj_lt⟩, Finset.mem_univ _, by rw [hj_eq, mul_div_cancel₀ _ hβ0]⟩
    · rintro ⟨j, _, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mul_pow, hβ, pow_right_comm, hη.pow_eq_one, one_pow, mul_one]
  rw [hset_eq, Finset.card_image_of_injective]
  · exact Finset.card_fin v
  · intro j₁ j₂ hj
    exact Fin.ext (hη.injOn_pow (Finset.mem_range.mpr j₁.isLt) (Finset.mem_range.mpr j₂.isLt)
      (mul_left_cancel₀ hβ0 hj))

end FiniteField

/-! ### Concrete binary `[7, 4, 3]_2` and ternary `[8, 3, 5]_3` BCH witnesses -/

namespace InformationTheory

open TauCeti

section Witnesses

/-- Concrete binary `[7, 4, 3]_2` primitive narrow-sense BCH code witness over `ZMod 2`. -/
theorem exists_binary_bch_seven_four_three :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K)
      (α : K), Fintype.card K = 8 ∧ IsPrimitiveRoot α 7 ∧
      Module.finrank (ZMod 2) (bchCode (ZMod 2) α 3) = 4 ∧
      3 ≤ (bchCode (ZMod 2) α 3 : Set (Fin (Fintype.card K - 1) → ZMod 2)).hammingMinDist := by
  let instFin := Fintype.ofFinite (GaloisField 2 3)
  set K := GaloisField 2 3
  have h3 : (3 : ℕ) ≠ 0 := by decide
  have hK_card : Fintype.card K = 8 :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card 2 3 h3)
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := K)
    (by rw [Nat.card_eq_fintype_card])
  have hα7 : IsPrimitiveRoot α 7 := by rwa [hK_card] at hα
  have hdim4 : Module.finrank (ZMod 2) (bchCode (ZMod 2) α 3) = 4 := by
    have hsub : IntermediateField.adjoin (ZMod 2) ({α} : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      by_cases hx0 : x = 0
      · rw [hx0]; exact Subalgebra.zero_mem _
      · obtain ⟨j, hj⟩ := (primRootEquivNonzero hα).surjective ⟨x, hx0⟩
        have hx_eq : x = α ^ (j : ℕ) := by
          have hv := congrArg Subtype.val hj
          simpa [coe_primRootEquivNonzero_apply] using hv.symm
        rw [hx_eq]
        exact Subalgebra.pow_mem _ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton α)) _
    have hm1_deg : (minpoly (ZMod 2) α).natDegree = 3 := by
      have hfin := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ZMod 2) α)
      rw [hsub] at hfin
      change Module.finrank (ZMod 2) (⊤ : IntermediateField (ZMod 2) K) = _ at hfin
      rw [IntermediateField.finrank_top'] at hfin
      exact hfin.symm.trans (by dsimp only [K]; exact GaloisField.finrank 2 h3)
    have hm2_eq : minpoly (ZMod 2) (α ^ 2) = minpoly (ZMod 2) α := by
      refine (TauCeti.FiniteField.mem_orbit_iff_minpoly_eq (ZMod 2)).mp
        ((TauCeti.FiniteField.mem_orbit_iff_exists_pow_card_pow (ZMod 2)).mpr ⟨1, ?_⟩)
      rw [ZMod.card, pow_one]
    have hgen_eq : bchGenPoly (ZMod 2) α 3 = minpoly (ZMod 2) α := by
      rw [bchGenPoly_def, show Finset.Ico 1 3 = {1, 2} from rfl,
        Finset.lcm_insert, Finset.lcm_singleton, pow_one, hm2_eq]
      have hp_monic : (minpoly (ZMod 2) α).Monic :=
        minpoly.monic (Algebra.IsIntegral.isIntegral α)
      have hnorm : normalize (minpoly (ZMod 2) α) = minpoly (ZMod 2) α := by
        rw [normalize_apply, Polynomial.coe_normUnit, hp_monic.leadingCoeff,
          normUnit_one, Units.val_one, map_one, mul_one]
      rw [hnorm]
      exact dvd_antisymm_of_normalize_eq (normalize_lcm _ _) hnorm
        (lcm_dvd dvd_rfl dvd_rfl) (dvd_lcm_left _ _)
    have instNz : NeZero (Fintype.card K - 1) := ⟨by omega⟩
    have hfin := finrank_cyclicCodeOfGenPoly (n := Fintype.card K - 1)
      (bchGenPoly_dvd_X_pow_sub_one (ZMod 2) hα 3)
    rw [bchCode_def, hfin, hgen_eq, hm1_deg, hK_card]
  have hdist3 : 3 ≤ (bchCode (ZMod 2) α 3 :
      Set (Fin (Fintype.card K - 1) → ZMod 2)).hammingMinDist :=
    le_hammingMinDist_bchCode (by omega) hα (by decide) (by omega)
  exact ⟨K, inferInstance, inferInstance, inferInstance, α, hK_card, hα7, hdim4, hdist3⟩

/-- Concrete ternary `[8, 3, 5]_3` primitive narrow-sense BCH code witness over `ZMod 3`
instantiating `finrank_bchCode_mul_add_one`. -/
theorem exists_ternary_bch_eight_three_five :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 3) K)
      (α : K), Fintype.card K = 9 ∧ IsPrimitiveRoot α 8 ∧
      Module.finrank (ZMod 3) (bchCode (ZMod 3) α 5) = 3 ∧
      5 ≤ (bchCode (ZMod 3) α 5 : Set (Fin (Fintype.card K - 1) → ZMod 3)).hammingMinDist := by
  let instFin := Fintype.ofFinite (GaloisField 3 2)
  set K := GaloisField 3 2
  have h2 : (2 : ℕ) ≠ 0 := by decide
  have hK_card : Fintype.card K = 9 :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card 3 2 h2)
  have hm : Module.finrank (ZMod 3) K = 2 := by dsimp only [K]; exact GaloisField.finrank 3 h2
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := K)
    (by rw [Nat.card_eq_fintype_card])
  have hα8 : IsPrimitiveRoot α 8 := by rwa [hK_card] at hα
  have hk2 : 1 ≤ Fintype.card (ZMod 3) - 2 := by rw [ZMod.card]
  have hdim3 := finrank_bchCode_mul_add_one (F := ZMod 3) (K := K) hm (by decide) hα
    (k := 1) (by decide) hk2
  have h5 : 1 * ((Fintype.card K - 1) / (Fintype.card (ZMod 3) - 1)) + 1 = 5 := by
    rw [hK_card, ZMod.card]
  rw [h5] at hdim3
  have hdist5 := le_hammingMinDist_bchCode (F := ZMod 3) (K := K) (by omega) hα
    (δ := 5) (by decide) (by omega)
  exact ⟨K, inferInstance, inferInstance, inferInstance, α, hK_card, hα8, hdim3, hdist5⟩

end Witnesses

end InformationTheory
