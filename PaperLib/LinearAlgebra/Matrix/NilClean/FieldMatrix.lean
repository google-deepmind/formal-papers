module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.Matrix.NilClean.Ring

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Nil-Clean Companion Matrices over $\mathbb{F}_2$ and Field Matrix Characterization

Explicit nil-clean decompositions of companion matrices over $\mathbb{F}_2$, Frobenius rational
canonical reduction for finite-dimensional $\mathbb{F}_2$-endomorphisms, failure of strong
nil-cleanness in $M_2(\mathbb{F}_2)$, and the Breaz–Călugăreanu–Danchev–Micu characterization of
fields whose matrix rings are nil-clean.

## Main results

* `PaperLib.Matrix.isNilCleanElement_companion_zmod_two`: every Frobenius companion matrix over
  `ZMod 2` is nil-clean.
* `PaperLib.Module.instIsNilCleanRingEndZModTwo`: the endomorphism ring of any finite-dimensional
  `ZMod 2`-vector space is nil-clean.
* `PaperLib.Matrix.instIsNilCleanRingZModTwo`: every finite square matrix ring over `ZMod 2` is
  nil-clean.
* `PaperLib.Matrix.not_isStronglyNilCleanRing_fin_two_zmod_two`: `M_2(ZMod 2)` is not strongly
  nil-clean.
* `PaperLib.Field.isNilCleanRing_matrix_tfae`,
  `PaperLib.Field.isNilCleanRing_iff_nonempty_ringEquiv_zmod_two`: a field `K` has a nil-clean
  positive-size matrix ring (equivalently all positive-size matrix rings are nil-clean, or `K`
  itself is nil-clean) if and only if `K ≃+* ZMod 2`.

## References

* S. Breaz, G. Călugăreanu, P. Danchev, and T. Micu, *Nil-clean matrix rings*, Linear Algebra
  Appl. **439** (2013), 3115–3119, DOI: `10.1016/j.laa.2013.06.031`.
* A. J. Diesl, *Nil clean rings*, J. Algebra (2013), DOI: `10.1016/j.jalgebra.2013.02.020`.
* T. Koşan, Z. Wang, and Y. Zhou, *Nil-clean and strongly nil-clean rings*, J. Pure Appl. Algebra
  (2016), DOI: `10.1016/j.jpaa.2015.07.009`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics
  **131**, Springer, 2001, DOI: `10.1007/978-1-4419-8616-0`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  DOI: `10.1017/cbo9781139020411`.
* O. Bezushchak, *Derivations of rings of infinite matrices*, arXiv:2310.11509 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped Matrix DirectSum

namespace PaperLib

namespace Matrix

open _root_.Matrix

section CompanionZModTwo

private lemma zmod_two_neg (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod_two_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma pow_strictLowerTriangular_apply_eq_zero {R : Type*} [Ring R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : ∀ i j : Fin n, i.val ≤ j.val → M i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), i.val < j.val + k → (M ^ k) i j = 0
  | 0, i, j, hij => by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [Matrix.one_apply_ne hne]
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrj : r.val ≤ j.val
    · rw [hM r j hrj, mul_zero]
    · have hik : i.val < r.val + k := by omega
      rw [pow_strictLowerTriangular_apply_eq_zero hM k i r hik, zero_mul]

private lemma isNilpotent_of_strictLowerTriangular {R : Type*} [Ring R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : ∀ i j : Fin n, i.val ≤ j.val → M i j = 0) :
    IsNilpotent M :=
  ⟨n, Matrix.ext fun i j ↦ pow_strictLowerTriangular_apply_eq_zero hM n i j (by omega)⟩

private lemma pow_shiftBlock_apply_eq_zero {R : Type*} [Ring R] {n s m : ℕ} (hs : s < n)
    {M : Matrix (Fin n) (Fin n) R}
    (hshift : ∀ r j : Fin n, j.val < s → M r j = if r.val = j.val + 1 then 1 else 0)
    (hblock : ∀ r j : Fin n, s ≤ j.val → r.val < s → M r j = 0)
    (hbase : ∀ i j : Fin n, s ≤ j.val → (M ^ m) i j = 0) :
    ∀ (t : ℕ) (i j : Fin n), s ≤ j.val + t → (M ^ (m + t)) i j = 0
  | 0, i, j, hij => hbase i j (by omega)
  | t + 1, i, j, hij => by
    rw [Nat.add_succ, pow_succ, Matrix.mul_apply]
    by_cases hjs : s ≤ j.val
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hrs : r.val < s
      · rw [hblock r j hjs hrs, mul_zero]
      · rw [pow_shiftBlock_apply_eq_zero hs hshift hblock hbase t i r (by omega), zero_mul]
    · have hj_lt : j.val + 1 < n := by omega
      rw [Finset.sum_eq_single (⟨j.val + 1, hj_lt⟩ : Fin n)]
      · rw [hshift ⟨j.val + 1, hj_lt⟩ j (by omega), ite_eq_left rfl, mul_one]
        exact pow_shiftBlock_apply_eq_zero hs hshift hblock hbase t i ⟨j.val + 1, hj_lt⟩
          (by dsimp only; omega)
      · intro r _ hne
        have hval_ne : r.val ≠ j.val + 1 := fun hv ↦ hne (Fin.ext hv)
        rw [hshift r j (by omega), ite_eq_right hval_ne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ (⟨j.val + 1, hj_lt⟩ : Fin n)) hmem

private lemma isIdempotentElem_of_tail_two_rows {R : Type*} [Semiring R] {d : ℕ}
    {E : Matrix (Fin (d + 3)) (Fin (d + 3)) R}
    (hzero : ∀ i j : Fin (d + 3), j.val < d + 1 → E i j = 0)
    (hrow1 : ∀ j : Fin (d + 3), E ⟨d + 1, by omega⟩ j = if j.val = d + 1 then 1 else 0)
    (hrow2 : ∀ j : Fin (d + 3), E ⟨d + 2, by omega⟩ j = if j.val = d + 2 then 1 else 0) :
    IsIdempotentElem E := by
  rw [IsIdempotentElem]
  ext i j
  rw [Matrix.mul_apply]
  have hk_ne : (⟨d + 1, by omega⟩ : Fin (d + 3)) ≠ ⟨d + 2, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  have hsub : ∀ k : Fin (d + 3),
      k ∉ ({(⟨d + 1, by omega⟩ : Fin (d + 3)), ⟨d + 2, by omega⟩} : Finset (Fin (d + 3))) →
      E i k * E k j = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk_lt : k.val < d + 1 := by
      have h1 : k.val ≠ d + 1 := fun h ↦ hk.1 (Fin.ext h)
      have h2 : k.val ≠ d + 2 := fun h ↦ hk.2 (Fin.ext h)
      omega
    rw [hzero i k hk_lt, zero_mul]
  rw [← Finset.sum_subset
      (Finset.subset_univ ({(⟨d + 1, by omega⟩ : Fin (d + 3)), ⟨d + 2, by omega⟩} :
        Finset (Fin (d + 3))))
      (fun k _ hk ↦ hsub k hk),
    Finset.sum_pair hk_ne, hrow1 j, hrow2 j]
  rcases lt_trichotomy j.val (d + 1) with hj | hj | hj
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, mul_zero, add_zero,
      hzero i j hj]
  · have hj_eq : j = ⟨d + 1, by omega⟩ := Fin.ext hj
    rw [ite_eq_left hj, ite_eq_right (by omega), mul_one, mul_zero, add_zero, hj_eq]
  · have hj2 : j.val = d + 2 := by omega
    have hj_eq : j = ⟨d + 2, by omega⟩ := Fin.ext hj2
    rw [ite_eq_right (by omega), ite_eq_left hj2, mul_zero, mul_one, zero_add, hj_eq]

private lemma isNilCleanElement_companion_case_one (d : ℕ) (p : (ZMod 2)[X])
    (hc : p.coeff d = 1) :
    Ring.IsNilCleanElement (companion (d + 1) p) := by
  let E : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2) :=
    Matrix.of fun i j ↦ if j.val = d then p.coeff i.val else 0
  let N : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2) :=
    Matrix.of fun i j ↦ if j.val + 1 < d + 1 ∧ i.val = j.val + 1 then 1 else 0
  have hE : IsIdempotentElem E := by
    rw [IsIdempotentElem]
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_eq_single (Fin.last d)]
    · dsimp only [E]
      simp only [Matrix.of_apply, Fin.val_last, ↓reduceIte, hc, mul_ite, mul_one, mul_zero]
    · intro k hk
      have hkd : k.val ≠ d := fun h ↦ hk (Fin.ext h)
      simp [E, hkd]
  have hN : IsNilpotent N := isNilpotent_of_strictLowerTriangular fun i j hij ↦ by
    simp only [N, Matrix.of_apply, ite_eq_right_iff]
    omega
  refine ⟨E, N, hE, hN, ?_⟩
  ext i j
  dsimp only [E, N]
  rw [companion_apply, Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, zmod_two_neg]
  by_cases hj : j.val = d
  · rw [ite_eq_left hj, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · have hlt : j.val + 1 < d + 1 := by omega
    rw [ite_eq_right hj, ite_eq_left hlt, zero_add]
    by_cases hi : i.val = j.val + 1
    · simp only [hlt, hi, and_self, ↓reduceIte]
    · simp only [hlt, hi, and_false, ↓reduceIte]

private lemma isNilCleanElement_companion_two (p : (ZMod 2)[X]) :
    Ring.IsNilCleanElement (companion 2 p) := by
  rcases zmod_two_eq_zero_or_one (p.coeff 1) with hc1 | hc1
  · rcases zmod_two_eq_zero_or_one (p.coeff 0) with hc0 | hc0
    · refine ⟨0, companion 2 p, IsIdempotentElem.zero, ?_, (zero_add _).symm⟩
      refine isNilpotent_of_strictLowerTriangular fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;> simp_all [companion_apply]
    · let N : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun _ _ ↦ 1
      have hN : IsNilpotent N := ⟨2, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
      refine ⟨1, N, IsIdempotentElem.one, hN, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [companion_apply, N, hc0, hc1, zmod_two_add_self]
  · exact isNilCleanElement_companion_case_one 1 p hc1

private lemma isNilCleanElement_companion_case_two (d : ℕ) (p : (ZMod 2)[X])
    (hc2 : p.coeff (d + 2) = 0) (hc1 : p.coeff (d + 1) = 1) :
    Ring.IsNilCleanElement (companion (d + 3) p) := by
  let E : Matrix (Fin (d + 3)) (Fin (d + 3)) (ZMod 2) :=
    Matrix.of fun i j ↦
      if j.val = d + 1 then (if i.val = d + 1 then 1 else 0)
      else if j.val = d + 2 then (if i.val < d + 1 then p.coeff i.val else if i.val =
          d + 2 then 1 else 0)
      else 0
  let N : Matrix (Fin (d + 3)) (Fin (d + 3)) (ZMod 2) :=
    Matrix.of fun i j ↦
      if j.val < d + 1 then (if i.val = j.val + 1 then 1 else 0)
      else if d + 1 ≤ i.val then 1 else 0
  have hE : IsIdempotentElem E := isIdempotentElem_of_tail_two_rows
    (fun i j hj ↦ by
      dsimp only [E, Matrix.of_apply]
      split_ifs <;> first | rfl | omega)
    (fun j ↦ by
      dsimp only [E, Matrix.of_apply]
      split_ifs <;> first | rfl | omega)
    (fun j ↦ by
      dsimp only [E, Matrix.of_apply]
      split_ifs <;> first | rfl | omega)
  have hN_sq_tail : ∀ i j : Fin (d + 3), d + 1 ≤ j.val → (N ^ 2) i j = 0 := by
    intro i j hj
    rw [sq, Matrix.mul_apply]
    have hk_ne : (⟨d + 1, by omega⟩ : Fin (d + 3)) ≠ ⟨d + 2, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hsub : ∀ k : Fin (d + 3),
        k ∉ ({(⟨d + 1, by omega⟩ : Fin (d + 3)), ⟨d + 2, by omega⟩} : Finset (Fin (d + 3))) →
        N i k * N k j = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk_lt : k.val < d + 1 := by
        have h1 : k.val ≠ d + 1 := fun h ↦ hk.1 (Fin.ext h)
        have h2 : k.val ≠ d + 2 := fun h ↦ hk.2 (Fin.ext h)
        omega
      have hNkj : N k j = 0 := by
        dsimp only [N, Matrix.of_apply]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hNkj, mul_zero]
    rw [← Finset.sum_subset
        (Finset.subset_univ ({(⟨d + 1, by omega⟩ : Fin (d + 3)), ⟨d + 2, by omega⟩} :
          Finset (Fin (d + 3))))
        (fun k _ hk ↦ hsub k hk),
      Finset.sum_pair hk_ne]
    have h1 : N ⟨d + 1, by omega⟩ j = 1 := by
      dsimp only [N, Matrix.of_apply]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have h2 : N ⟨d + 2, by omega⟩ j = 1 := by
      dsimp only [N, Matrix.of_apply]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have h12 : N i ⟨d + 1, by omega⟩ = N i ⟨d + 2, by omega⟩ := by
      dsimp only [N, Matrix.of_apply]
      simp only [show ¬(d + 1 < d + 1) by omega, show ¬(d + 2 < d + 1) by omega, ↓reduceIte]
    rw [h1, h2, mul_one, mul_one, h12, zmod_two_add_self]
  have hN : IsNilpotent N := by
    refine ⟨2 + (d + 1), Matrix.ext fun i j ↦ ?_⟩
    exact pow_shiftBlock_apply_eq_zero (s := d + 1) (by omega)
      (fun r k hk ↦ by dsimp only [N, Matrix.of_apply]; rw [ite_eq_left hk])
      (fun r k hk hr ↦ by
        dsimp only [N, Matrix.of_apply]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      hN_sq_tail (d + 1) i j (by omega)
  refine ⟨E, N, hE, hN, ?_⟩
  ext i j
  dsimp only [E, N]
  rw [companion_apply, Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, zmod_two_neg]
  rcases lt_trichotomy j.val (d + 1) with hj | hj | hj
  · simp only [show j.val + 1 < d + 3 by omega, show j.val ≠ d + 1 by omega,
      show j.val ≠ d + 2 by omega, hj, ↓reduceIte, zero_add]
  · simp only [hj, show d + 1 + 1 < d + 3 by omega,
      show ¬(d + 1 < d + 1) by omega, ↓reduceIte]
    rcases lt_trichotomy i.val (d + 1) with hi | hi | hi
    · simp only [show i.val ≠ d + 2 by omega, show i.val ≠ d + 1 by omega,
        show ¬(d + 1 ≤ i.val) by omega, ↓reduceIte, add_zero]
    · simp only [hi, show d + 1 ≠ d + 2 by omega, le_refl, ↓reduceIte, zmod_two_add_self]
    · have hi2 : i.val = d + 2 := by omega
      simp only [hi2, show d + 2 ≠ d + 1 by omega, show d + 1 ≤ d + 2 by omega,
        ↓reduceIte, zero_add]
  · have hj2 : j.val = d + 2 := by omega
    simp only [hj2, show ¬(d + 2 + 1 < d + 3) by omega, show d + 2 ≠ d + 1 by omega,
      show ¬(d + 2 < d + 1) by omega, ↓reduceIte]
    rcases lt_trichotomy i.val (d + 1) with hi | hi | hi
    · simp only [hi, show ¬(d + 1 ≤ i.val) by omega, ↓reduceIte, add_zero]
    · simp only [hi, Nat.lt_irrefl, show d + 1 ≠ d + 2 by omega, le_refl, ↓reduceIte, hc1, zero_add]
    · have hi2 : i.val = d + 2 := by omega
      simp only [hi2, show ¬(d + 2 < d + 1) by omega, show d + 1 ≤ d + 2 by omega,
        ↓reduceIte, hc2, zmod_two_add_self]

private def caseThreeNilpotent (d : ℕ) : Matrix (Fin (d + 3)) (Fin (d + 3)) (ZMod 2) :=
  Matrix.of fun i j ↦
    if j.val < d then (if i.val = j.val + 1 then 1 else 0)
    else if j.val = d then (if i.val = d + 1 then 1 else 0)
    else if j.val = d + 1 then (if d ≤ i.val then 1 else 0)
    else (if i.val = d ∨ i.val = d + 2 then 1 else 0)

private lemma isNilpotent_caseThreeNilpotent (d : ℕ) :
    IsNilpotent (caseThreeNilpotent d) := by
  let N := caseThreeNilpotent d
  let k₀ : Fin (d + 3) := ⟨d, by omega⟩
  let k₁ : Fin (d + 3) := ⟨d + 1, by omega⟩
  let k₂ : Fin (d + 3) := ⟨d + 2, by omega⟩
  have hsum3 : ∀ (f : Fin (d + 3) → ZMod 2),
      (∀ k : Fin (d + 3), k.val < d → f k = 0) →
      ∑ k : Fin (d + 3), f k = f k₀ + f k₁ + f k₂ := by
    intro f hf
    have hk01 : k₀ ≠ k₁ := by intro h; have hv := congrArg Fin.val h; dsimp [k₀, k₁] at hv; omega
    have hk02 : k₀ ≠ k₂ := by intro h; have hv := congrArg Fin.val h; dsimp [k₀, k₂] at hv; omega
    have hk12 : k₁ ≠ k₂ := by intro h; have hv := congrArg Fin.val h; dsimp [k₁, k₂] at hv; omega
    rw [← Finset.sum_subset (Finset.subset_univ ({k₀, k₁, k₂} : Finset (Fin (d + 3))))]
    · rw [Finset.sum_insert (by simp [hk01, hk02]), Finset.sum_pair hk12, add_assoc]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      refine hf k ?_
      have h0 : k.val ≠ d := fun h ↦ hk.1 (Fin.ext h)
      have h1 : k.val ≠ d + 1 := fun h ↦ hk.2.1 (Fin.ext h)
      have h2 : k.val ≠ d + 2 := fun h ↦ hk.2.2 (Fin.ext h)
      omega
  have hN_block : ∀ r j : Fin (d + 3), d ≤ j.val → r.val < d → N r j = 0 := by
    intro r j hj hr
    dsimp only [N, caseThreeNilpotent, Matrix.of_apply]
    rw [ite_eq_right (by omega)]
    by_cases hj0 : j.val = d
    · rw [ite_eq_left hj0, ite_eq_right (by omega)]
    · by_cases hj1 : j.val = d + 1
      · rw [ite_eq_right hj0, ite_eq_left hj1, ite_eq_right (by omega)]
      · rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_right (by omega)]
  have hN_k0 : ∀ i : Fin (d + 3), N i k₀ = if i.val = d + 1 then 1 else 0 := fun i ↦ by
    dsimp only [N, caseThreeNilpotent, k₀, Matrix.of_apply]
    rw [ite_eq_right (Nat.lt_irrefl d), ite_eq_left rfl]
  have hN_k1 : ∀ i : Fin (d + 3), N i k₁ = if d ≤ i.val then 1 else 0 := fun i ↦ by
    dsimp only [N, caseThreeNilpotent, k₁, Matrix.of_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hN_k2 : ∀ i : Fin (d + 3), N i k₂ = if i.val = d ∨ i.val = d + 2 then 1 else 0 := fun i ↦ by
    dsimp only [N, caseThreeNilpotent, k₂, Matrix.of_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hN_sq_k0 : ∀ i : Fin (d + 3), (N ^ 2) i k₀ = if d ≤ i.val then 1 else 0 := fun i ↦ by
    rw [sq, Matrix.mul_apply,
      hsum3 _ (fun k hk ↦ by rw [hN_block k k₀ (le_refl d) hk, mul_zero]),
      hN_k0 k₀, hN_k0 k₁, hN_k0 k₂, ite_eq_right (by dsimp [k₀]; omega),
      ite_eq_left (by dsimp [k₁]), ite_eq_right (by dsimp [k₂]; omega),
      mul_zero, mul_one, mul_zero, zero_add, add_zero, hN_k1 i]
  have hN_sq_k1 : ∀ i : Fin (d + 3), (N ^ 2) i k₁ = 0 := fun i ↦ by
    rw [sq, Matrix.mul_apply,
      hsum3 _ (fun k hk ↦ by rw [hN_block k k₁ (by dsimp [k₁]; omega) hk, mul_zero]),
      hN_k1 k₀, hN_k1 k₁, hN_k1 k₂, ite_eq_left (by dsimp [k₀]; omega),
      ite_eq_left (by dsimp [k₁]; omega), ite_eq_left (by dsimp [k₂]; omega),
      mul_one, mul_one, mul_one, hN_k0 i, hN_k1 i, hN_k2 i]
    rcases lt_trichotomy i.val d with hi | hi | hi
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        add_zero, add_zero]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (Or.inl hi),
        zero_add, zmod_two_add_self]
    · by_cases hi1 : i.val = d + 1
      · rw [ite_eq_left hi1, ite_eq_left (by omega), ite_eq_right (by omega),
          zmod_two_add_self, zero_add]
      · have hi2 : i.val = d + 2 := by omega
        rw [ite_eq_right hi1, ite_eq_left (by omega), ite_eq_left (Or.inr hi2),
          zero_add, zmod_two_add_self]
  have hN_sq_k2 : ∀ i : Fin (d + 3), (N ^ 2) i k₂ = if d ≤ i.val then 1 else 0 := fun i ↦ by
    rw [sq, Matrix.mul_apply,
      hsum3 _ (fun k hk ↦ by rw [hN_block k k₂ (by dsimp [k₂]; omega) hk, mul_zero]),
      hN_k2 k₀, hN_k2 k₁, hN_k2 k₂, ite_eq_left (Or.inl rfl),
      ite_eq_right (by dsimp [k₁]; omega), ite_eq_left (Or.inr rfl),
      mul_one, mul_zero, mul_one, add_zero, hN_k0 i, hN_k2 i]
    rcases lt_trichotomy i.val d with hi | hi | hi
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right (by omega), ite_eq_left (Or.inl hi), ite_eq_left (by omega), zero_add]
    · by_cases hi1 : i.val = d + 1
      · rw [ite_eq_left hi1, ite_eq_right (by omega), ite_eq_left (by omega), add_zero]
      · have hi2 : i.val = d + 2 := by omega
        rw [ite_eq_right hi1, ite_eq_left (Or.inr hi2), ite_eq_left (by omega), zero_add]
  have hN_cube_tail : ∀ i j : Fin (d + 3), d ≤ j.val → (N ^ 3) i j = 0 := by
    intro i j hj
    have hp3 : N ^ 3 = N ^ 2 * N := by rw [pow_succ]
    rw [hp3, Matrix.mul_apply, hsum3 _ (fun k hk ↦ by rw [hN_block k j hj hk, mul_zero]),
      hN_sq_k0 i, hN_sq_k1 i, hN_sq_k2 i, zero_mul, add_zero, ← mul_add]
    have hcol_sum : N k₀ j + N k₂ j = 0 := by
      by_cases hj0 : j.val = d
      · have hjeq : j = k₀ := Fin.ext hj0
        rw [hjeq, hN_k0 k₀, hN_k0 k₂, ite_eq_right (by dsimp [k₀]; omega),
          ite_eq_right (by dsimp [k₂]; omega), add_zero]
      · by_cases hj1 : j.val = d + 1
        · have hjeq : j = k₁ := Fin.ext hj1
          rw [hjeq, hN_k1 k₀, hN_k1 k₂, ite_eq_left (by dsimp [k₀]; omega),
            ite_eq_left (by dsimp [k₂]; omega), zmod_two_add_self]
        · have hj2 : j.val = d + 2 := by omega
          have hjeq : j = k₂ := Fin.ext hj2
          rw [hjeq, hN_k2 k₀, hN_k2 k₂, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl),
            zmod_two_add_self]
    rw [hcol_sum, mul_zero]
  refine ⟨3 + d, Matrix.ext fun i j ↦ ?_⟩
  exact pow_shiftBlock_apply_eq_zero (s := d) (by omega)
    (fun r k hk ↦ by dsimp only [N, caseThreeNilpotent, Matrix.of_apply]; rw [ite_eq_left hk])
    hN_block hN_cube_tail d i j (by omega)

private lemma isNilCleanElement_companion_case_three (d : ℕ) (p : (ZMod 2)[X])
    (hc2 : p.coeff (d + 2) = 0) (hc1 : p.coeff (d + 1) = 0) :
    Ring.IsNilCleanElement (companion (d + 3) p) := by
  let E : Matrix (Fin (d + 3)) (Fin (d + 3)) (ZMod 2) :=
    Matrix.of fun i j ↦
      if j.val = d + 1 then (if i.val = d ∨ i.val = d + 1 then 1 else 0)
      else if j.val = d + 2 then
        (if i.val < d then p.coeff i.val
         else if i.val = d then p.coeff d + 1
         else if i.val = d + 2 then 1 else 0)
      else 0
  let N := caseThreeNilpotent d
  have hE : IsIdempotentElem E := isIdempotentElem_of_tail_two_rows
    (fun i j hj ↦ by dsimp only [E, Matrix.of_apply]; split_ifs <;> first | rfl | omega)
    (fun j ↦ by dsimp only [E, Matrix.of_apply]; split_ifs <;> first | rfl | omega)
    (fun j ↦ by dsimp only [E, Matrix.of_apply]; split_ifs <;> first | rfl | omega)
  refine ⟨E, N, hE, isNilpotent_caseThreeNilpotent d, ?_⟩
  ext i j
  dsimp only [E, N, caseThreeNilpotent]
  rw [companion_apply, Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, zmod_two_neg]
  rcases lt_trichotomy j.val d with hj | hj | hj
  · simp only [show j.val + 1 < d + 3 by omega, show j.val ≠ d + 1 by omega,
      show j.val ≠ d + 2 by omega, hj, ↓reduceIte, zero_add]
  · simp only [hj, show d + 1 < d + 3 by omega, show d ≠ d + 1 by omega,
      show d ≠ d + 2 by omega, Nat.lt_irrefl, ↓reduceIte, zero_add]
  · by_cases hj1 : j.val = d + 1
    · simp only [hj1, show d + 1 + 1 < d + 3 by omega, show ¬(d + 1 < d) by omega,
        show d + 1 ≠ d by omega, ↓reduceIte]
      rcases lt_trichotomy i.val d with hi | hi | hi
      · simp only [show i.val ≠ d + 1 + 1 by omega, show i.val ≠ d by omega,
          show i.val ≠ d + 1 by omega, show ¬(d ≤ i.val) by omega, or_self, ↓reduceIte, add_zero]
      · simp only [hi, show d ≠ d + 1 + 1 by omega, le_refl, true_or, ↓reduceIte, zmod_two_add_self]
      · by_cases hi1 : i.val = d + 1
        · simp only [hi1, show d + 1 ≠ d + 1 + 1 by omega, show d ≤ d + 1 by omega,
            or_true, ↓reduceIte, zmod_two_add_self]
        · have hi2 : i.val = d + 2 := by omega
          simp only [hi2, show d + 2 = d + 1 + 1 by omega, show d + 2 ≠ d by omega,
            show d + 2 ≠ d + 1 by omega, show d ≤ d + 2 by omega, or_self, ↓reduceIte, zero_add]
    · have hj2 : j.val = d + 2 := by omega
      simp only [hj2, show ¬(d + 2 + 1 < d + 3) by omega, show d + 2 ≠ d + 1 by omega,
        show ¬(d + 2 < d) by omega, show d + 2 ≠ d by omega, ↓reduceIte]
      rcases lt_trichotomy i.val d with hi | hi | hi
      · simp only [hi, show i.val ≠ d by omega, show i.val ≠ d + 2 by omega, or_self,
          ↓reduceIte, add_zero]
      · simp only [hi, Nat.lt_irrefl, true_or, ↓reduceIte, add_assoc, zmod_two_add_self, add_zero]
      · by_cases hi1 : i.val = d + 1
        · simp only [hi1, show ¬(d + 1 < d) by omega, show d + 1 ≠ d by omega,
            show d + 1 ≠ d + 2 by omega, or_self, ↓reduceIte, hc1, add_zero]
        · have hi2 : i.val = d + 2 := by omega
          simp only [hi2, show ¬(d + 2 < d) by omega, show d + 2 ≠ d by omega, or_true,
            ↓reduceIte, hc2, zmod_two_add_self]

/-- Every Frobenius companion matrix `Matrix.companion n p` over `ZMod 2` is nil-clean. -/
theorem isNilCleanElement_companion_zmod_two (n : ℕ) (p : (ZMod 2)[X]) :
    Ring.IsNilCleanElement (companion n p) := by
  match n with
  | 0 => exact Ring.IsNilCleanRing.isNilCleanElement _
  | 1 =>
    have hidem : IsIdempotentElem (companion 1 p) := by
      rw [IsIdempotentElem]
      ext i j
      fin_cases i; fin_cases j
      simp [companion_apply, _root_.Matrix.mul_apply, zmod_two_mul_self]
    exact (PaperLib.IsIdempotentElem.isStronglyNilCleanElement hidem).isNilCleanElement
  | 2 => exact isNilCleanElement_companion_two p
  | d + 3 =>
    rcases zmod_two_eq_zero_or_one (p.coeff (d + 2)) with hc2 | hc2
    · rcases zmod_two_eq_zero_or_one (p.coeff (d + 1)) with hc1 | hc1
      · exact isNilCleanElement_companion_case_three d p hc2 hc1
      · exact isNilCleanElement_companion_case_two d p hc2 hc1
    · exact isNilCleanElement_companion_case_one (d + 2) p hc2

end CompanionZModTwo

end Matrix

namespace Module

section FrobeniusReduction

private def piEndRingHom {R ι : Type*} [Semiring R] {W : ι → Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, _root_.Module R (W i)] :
    (∀ i, _root_.Module.End R (W i)) →+* _root_.Module.End R (∀ i, W i) where
  toFun g :=
    { toFun := fun v i ↦ g i (v i)
      map_add' := fun u v ↦ funext fun i ↦ map_add (g i) (u i) (v i)
      map_smul' := fun c v ↦ funext fun i ↦ map_smul (g i) c (v i) }
  map_one' := by apply LinearMap.ext; intro v; rfl
  map_mul' f g := by apply LinearMap.ext; intro v; rfl
  map_zero' := by apply LinearMap.ext; intro v; rfl
  map_add' f g := by apply LinearMap.ext; intro v; rfl

private def conjEndRingEquiv {R V₁ V₂ : Type*} [Semiring R]
    [AddCommMonoid V₁] [_root_.Module R V₁] [AddCommMonoid V₂] [_root_.Module R V₂]
    (e : V₁ ≃ₗ[R] V₂) : _root_.Module.End R V₁ ≃+* _root_.Module.End R V₂ where
  toFun f := e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap
  invFun g := e.symm.toLinearMap ∘ₗ g ∘ₗ e.toLinearMap
  left_inv f := by apply LinearMap.ext; intro x; simp
  right_inv g := by apply LinearMap.ext; intro y; simp
  map_mul' f₁ f₂ := by apply LinearMap.ext; intro y; simp
  map_add' f₁ f₂ := by apply LinearMap.ext; intro y; simp

private noncomputable def cyclicQuotCompanionEquiv {K : Type*} [_root_.Field K] {d : ℕ}
    {q : K[X]} (hq : q.Monic) (hdeg : q.degree = (d + 1 : ℕ)) :
    (K[X] ⧸ Ideal.span ({q} : Set K[X])) ≃ₗ[K] (Fin (d + 1) → K) := by
  let C := PaperLib.Matrix.companion (d + 1) q
  let ev : K[X] →ₗ[K] (Fin (d + 1) → K) :=
    { toFun := fun f ↦ (Polynomial.aeval C f) *ᵥ Pi.single 0 1
      map_add' := fun f₁ f₂ ↦ by rw [map_add, _root_.Matrix.add_mulVec]
      map_smul' := fun c f ↦ by
        rw [AlgHom.map_smul_of_tower, _root_.Matrix.smul_mulVec, RingHom.id_apply] }
  have hker : ∀ f : K[X], f ∈ Ideal.span ({q} : Set K[X]) ↔ ev f = 0 := by
    intro f
    rw [Ideal.mem_span_singleton, ← PaperLib.Matrix.aeval_companion_eq_zero_iff_dvd hq hdeg]
    refine ⟨fun h ↦ by
        dsimp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
        rw [h, _root_.Matrix.zero_mulVec],
      fun h ↦ ?_⟩
    have hq_eval : Polynomial.aeval C q = 0 :=
      (PaperLib.Matrix.aeval_companion_eq_zero_iff_dvd hq hdeg q).mpr dvd_rfl
    have hdiv := Polynomial.modByMonic_add_div f q
    have hrem_vec : (Polynomial.aeval C (f %ₘ q)) *ᵥ Pi.single 0 1 = 0 := by
      have h1 : Polynomial.aeval C f = Polynomial.aeval C (f %ₘ q) := by
        conv_lhs => rw [← hdiv]
        rw [map_add, map_mul, hq_eval, zero_mul, add_zero]
      rw [← h1]
      exact h
    have hrem_deg : (f %ₘ q).degree < (d + 1 : ℕ) := hdeg ▸ Polynomial.degree_modByMonic_lt f hq
    have hrem_zero : f %ₘ q = 0 := by
      ext m
      rw [Polynomial.coeff_zero]
      by_cases hm : m < d + 1
      · have hi :=
          PaperLib.Matrix.aeval_companion_mulVec_single_zero_of_degree_lt q hrem_deg ⟨m, hm⟩
        rw [hrem_vec, Pi.zero_apply] at hi
        exact hi.symm
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hrem_deg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hm)))
    have hq_dvd : q ∣ f := (Polynomial.modByMonic_eq_zero_iff_dvd hq).mp hrem_zero
    exact (PaperLib.Matrix.aeval_companion_eq_zero_iff_dvd hq hdeg f).mpr hq_dvd
  let desc : (K[X] ⧸ Ideal.span ({q} : Set K[X])) →ₗ[K] (Fin (d + 1) → K) :=
    { toFun := Quotient.lift ev fun f₁ f₂ hrel ↦ by
        have hsub : f₁ - f₂ ∈ Ideal.span ({q} : Set K[X]) :=
          (Submodule.quotientRel_def _).mp hrel
        exact sub_eq_zero.mp (by rw [← map_sub]; exact (hker (f₁ - f₂)).mp hsub)
      map_add' := fun x y ↦ by
        obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact map_add ev f₁ f₂
      map_smul' := fun c x ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact map_smul ev c f }
  refine LinearEquiv.ofBijective desc ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h0 : ev (f₁ - f₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hxy
    exact Ideal.Quotient.eq.mpr ((hker (f₁ - f₂)).mpr h0)
  · obtain ⟨f, hf⟩ := PaperLib.Matrix.surjective_aeval_companion_mulVec_single_zero d q v
    exact ⟨Ideal.Quotient.mk _ f, hf⟩

private lemma cyclicQuotCompanionEquiv_X_smul {K : Type*} [_root_.Field K] {d : ℕ} {q : K[X]}
    (hq : q.Monic) (hdeg : q.degree = (d + 1 : ℕ))
    (x : K[X] ⧸ Ideal.span ({q} : Set K[X])) :
    cyclicQuotCompanionEquiv hq hdeg ((X : K[X]) • x) =
      (PaperLib.Matrix.companion (d + 1) q).mulVecLin (cyclicQuotCompanionEquiv hq hdeg x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hsmul : (X : K[X]) • Ideal.Quotient.mk (Ideal.span ({q} : Set K[X])) f =
      Ideal.Quotient.mk (Ideal.span ({q} : Set K[X])) (X * f) := rfl
  rw [hsmul]
  change (Polynomial.aeval (PaperLib.Matrix.companion (d + 1) q) (X * f)) *ᵥ Pi.single 0 1 =
    PaperLib.Matrix.companion (d + 1) q *ᵥ
      ((Polynomial.aeval (PaperLib.Matrix.companion (d + 1) q) f) *ᵥ Pi.single 0 1)
  rw [map_mul, Polynomial.aeval_X, _root_.Matrix.mulVec_mulVec]

private noncomputable def xSmulQuotientEnd {K : Type*} [_root_.Field K] (r : K[X]) :
    _root_.Module.End K (K[X] ⧸ Ideal.span ({r} : Set K[X])) where
  toFun x := (X : K[X]) • x
  map_add' x y := smul_add X x y
  map_smul' c x := smul_comm X c x

private lemma isNilCleanElement_X_smul_quotient_zmod_two (r : (ZMod 2)[X]) (hr : r ≠ 0) :
    Ring.IsNilCleanElement (xSmulQuotientEnd r) := by
  have hr_monic : r.Monic := by
    rw [Polynomial.Monic]
    have hlc_ne : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr
    rcases PaperLib.Matrix.zmod_two_eq_zero_or_one r.leadingCoeff with h0 | h1
    · exact absurd h0 hlc_ne
    · exact h1
  cases hd : r.natDegree with
  | zero =>
    have hr1 : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr_monic hd
    have htop : Ideal.span ({r} : Set (ZMod 2)[X]) = ⊤ := by
      rw [hr1, Ideal.span_singleton_one]
    have hsub : Subsingleton ((ZMod 2)[X] ⧸ Ideal.span ({r} : Set (ZMod 2)[X])) := by
      rw [htop]
      infer_instance
    exact Ring.IsNilCleanRing.isNilCleanElement _
  | succ d =>
    have hdeg : r.degree = (d + 1 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hr_monic.ne_zero, hd]
    let e := cyclicQuotCompanionEquiv hr_monic hdeg
    rw [← Ring.isNilCleanElement_ringEquiv_iff (conjEndRingEquiv e)]
    have hconj : conjEndRingEquiv e (xSmulQuotientEnd r) =
        (PaperLib.Matrix.companion (d + 1) r).mulVecLin := by
      apply LinearMap.ext
      intro v
      simp only [conjEndRingEquiv, xSmulQuotientEnd, RingEquiv.coe_mk, Equiv.coe_fn_mk,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [cyclicQuotCompanionEquiv_X_smul hr_monic hdeg (e.symm v), e.apply_symm_apply]
    rw [hconj]
    have hmat := PaperLib.Matrix.isNilCleanElement_companion_zmod_two (d + 1) r
    exact (Ring.isNilCleanElement_ringEquiv_iff _root_.Matrix.toLinAlgEquiv'.toRingEquiv).mpr hmat

private lemma isNilCleanElement_pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Ring (A i)]
    {g : ∀ i, A i} (hg : ∀ i, Ring.IsNilCleanElement (g i)) :
    Ring.IsNilCleanElement g := by
  cases nonempty_fintype ι
  choose E N hE hN hsum using hg
  choose k hk using hN
  refine ⟨E, N, funext fun i ↦ (hE i).eq, ⟨∑ i : ι, k i, ?_⟩, funext hsum⟩
  funext i
  rw [Pi.pow_apply, Pi.zero_apply]
  exact pow_eq_zero_of_le
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i)) (hk i)

private lemma conjEndRingEquiv_aeval_directSum {K V ι : Type*} [_root_.Field K]
    [AddCommGroup V] [_root_.Module K V] (φ : _root_.Module.End K V)
    {p : ι → K[X]} {e : ι → ℕ}
    (iso : _root_.Module.AEval' φ ≃ₗ[K[X]]
      ⨁ i : ι, K[X] ⧸ Ideal.span ({p i ^ e i} : Set K[X]))
    (dsEqv : (⨁ i : ι, K[X] ⧸ Ideal.span ({p i ^ e i} : Set K[X])) ≃ₗ[K]
      ∀ i : ι, K[X] ⧸ Ideal.span ({p i ^ e i} : Set K[X]))
    (hds : ∀ (d : ⨁ i : ι, K[X] ⧸ Ideal.span ({p i ^ e i} : Set K[X])) (i : ι),
      dsEqv ((X : K[X]) • d) i = (X : K[X]) • dsEqv d i) :
    conjEndRingEquiv
        ((_root_.Module.AEval'.of φ).trans ((iso.restrictScalars K).trans dsEqv)) φ =
      piEndRingHom (fun i ↦ xSmulQuotientEnd (p i ^ e i)) := by
  let eK := (_root_.Module.AEval'.of φ).trans ((iso.restrictScalars K).trans dsEqv)
  apply LinearMap.ext
  intro u
  obtain ⟨d, rfl⟩ := dsEqv.surjective u
  funext i
  have hsymm : eK.symm (dsEqv d) = (_root_.Module.AEval'.of φ).symm (iso.symm d) := by
    rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  change eK (φ (eK.symm (dsEqv d))) i = (X : K[X]) • (dsEqv d i)
  rw [hsymm]
  have h1 : _root_.Module.AEval'.of φ (φ ((_root_.Module.AEval'.of φ).symm (iso.symm d))) =
      (X : K[X]) • iso.symm d := by
    rw [← _root_.Module.AEval'.X_smul_of, LinearEquiv.apply_symm_apply]
  have h2 : eK (φ ((_root_.Module.AEval'.of φ).symm (iso.symm d))) =
      dsEqv ((X : K[X]) • d) := by
    change dsEqv ((iso.restrictScalars K) (_root_.Module.AEval'.of φ
      (φ ((_root_.Module.AEval'.of φ).symm (iso.symm d))))) = dsEqv ((X : K[X]) • d)
    rw [h1]
    change dsEqv (iso ((X : K[X]) • iso.symm d)) = dsEqv ((X : K[X]) • d)
    rw [map_smul, LinearEquiv.apply_symm_apply]
  rw [h2]
  exact hds d i

private lemma isTorsion_aeval {K V : Type*} [_root_.Field K] [AddCommGroup V]
    [_root_.Module K V] [_root_.Module.Finite K V] (φ : _root_.Module.End K V) :
    _root_.Module.IsTorsion K[X] (_root_.Module.AEval' φ) := by
  intro m
  refine ⟨⟨LinearMap.charpoly φ, (LinearMap.charpoly_monic φ).mem_nonZeroDivisors⟩, ?_⟩
  obtain ⟨v, rfl⟩ := (_root_.Module.AEval'.of φ).surjective m
  change (LinearMap.charpoly φ : K[X]) • _root_.Module.AEval'.of φ v = 0
  rw [← _root_.Module.AEval.of_aeval_smul, LinearMap.aeval_self_charpoly φ,
    zero_smul, map_zero]

private lemma isNilCleanElement_end_of_directSum {K V ι : Type*} [_root_.Field K] [AddCommGroup V]
    [_root_.Module K V] [Finite ι]
    (hq : ∀ r : K[X], r ≠ 0 → Ring.IsNilCleanElement (xSmulQuotientEnd r))
    (φ : _root_.Module.End K V) {p : ι → K[X]} {e : ι → ℕ}
    (hp : ∀ i, Irreducible (p i))
    (iso : _root_.Module.AEval' φ ≃ₗ[K[X]]
      ⨁ i : ι, K[X] ⧸ Ideal.span ({p i ^ e i} : Set K[X])) :
    Ring.IsNilCleanElement φ := by
  cases nonempty_fintype ι
  classical
  let W : ι → Type _ := fun i ↦ K[X] ⧸ Ideal.span ({p i ^ e i} : Set K[X])
  let dsEqv : (⨁ i : ι, W i) ≃ₗ[K] ∀ i : ι, W i := DirectSum.linearEquivFunOnFintype K ι W
  let eK : V ≃ₗ[K] ∀ i : ι, W i :=
    (_root_.Module.AEval'.of φ).trans ((iso.restrictScalars K).trans dsEqv)
  have hg_nc : ∀ i : ι, Ring.IsNilCleanElement (xSmulQuotientEnd (p i ^ e i)) := fun i ↦
    hq (p i ^ e i) (pow_ne_zero (e i) (hp i).ne_zero)
  have hconj : conjEndRingEquiv eK φ =
      piEndRingHom (R := K) (W := W) (fun i ↦ xSmulQuotientEnd (p i ^ e i)) :=
    conjEndRingEquiv_aeval_directSum φ iso dsEqv fun d i ↦ DFinsupp.smul_apply (X : K[X]) d i
  have hpi : Ring.IsNilCleanElement (R := ∀ i, _root_.Module.End K (W i))
      (fun i ↦ xSmulQuotientEnd (p i ^ e i)) :=
    @isNilCleanElement_pi ι _ (fun i ↦ _root_.Module.End K (W i)) _ _ hg_nc
  rw [← Ring.isNilCleanElement_ringEquiv_iff (conjEndRingEquiv eK), hconj]
  exact hpi.map (piEndRingHom (R := K) (W := W))

private lemma isNilCleanElement_end_of_quotient {K V : Type*} [_root_.Field K] [AddCommGroup V]
    [_root_.Module K V] [_root_.Module.Finite K V]
    (hq : ∀ r : K[X], r ≠ 0 → Ring.IsNilCleanElement (xSmulQuotientEnd r))
    (φ : _root_.Module.End K V) :
    Ring.IsNilCleanElement φ := by
  obtain ⟨ι, fι, p, hp, e, ⟨iso⟩⟩ :=
    _root_.Module.equiv_directSum_of_isTorsion (R := K[X]) (M := _root_.Module.AEval' φ)
      (isTorsion_aeval φ)
  have _ : Finite ι := fι.finite
  exact isNilCleanElement_end_of_directSum hq φ hp iso

/-- The endomorphism ring of any finite-dimensional `ZMod 2`-vector space is nil-clean. -/
instance instIsNilCleanRingEndZModTwo {V : Type*} [AddCommGroup V] [_root_.Module (ZMod 2) V]
    [_root_.Module.Finite (ZMod 2) V] : Ring.IsNilCleanRing (_root_.Module.End (ZMod 2) V) where
  isNilCleanElement :=
    isNilCleanElement_end_of_quotient isNilCleanElement_X_smul_quotient_zmod_two

end FrobeniusReduction

end Module

namespace Matrix

open _root_.Matrix

/-- Every finite square matrix ring `Matrix ι ι (ZMod 2)` over `𝔽_2` is nil-clean. -/
instance instIsNilCleanRingZModTwo {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Ring.IsNilCleanRing (_root_.Matrix ι ι (ZMod 2)) := by
  let eqv : _root_.Matrix ι ι (ZMod 2) ≃+* _root_.Module.End (ZMod 2) (ι → ZMod 2) :=
    (_root_.Matrix.toLinAlgEquiv' (R := ZMod 2) (n := ι)).toRingEquiv
  exact @Ring.IsNilCleanRing.of_surjective _ _ _ _ PaperLib.Module.instIsNilCleanRingEndZModTwo
    eqv.symm.toRingHom eqv.symm.surjective

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` (`[Nontrivial]`) is nil-clean but NOT strongly nil-clean:
the order-`3` unit `[[0, 1], [1, 1]]` is not unipotent (`1 + U = [[1, 1], [1, 0]]` is a unit). -/
theorem not_isStronglyNilCleanRing_fin_two_zmod_two :
    ¬ Ring.IsStronglyNilCleanRing (_root_.Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  intro hsnc
  let U : _root_.Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1
  let V : _root_.Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    _root_.Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
  have hUV : U * V = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hVU : V * U = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hu : IsUnit U := ⟨⟨U, V, hUV, hVU⟩, rfl⟩
  have huni : Ring.IsUnipotentElement U :=
    (Ring.isStronglyNilCleanElement_iff_isUnipotentElement_of_isUnit hu).mp
      (Ring.IsStronglyNilCleanRing.isStronglyNilCleanElement U)
  rcases huni with ⟨N, ⟨k, hk⟩, hUN⟩
  have hNV : N = V := by
    have h1 : N = U - 1 := eq_sub_of_add_eq' hUN.symm
    rw [h1]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [hNV] at hk
  have hv_unit : IsUnit (V ^ k) := IsUnit.pow k ⟨⟨V, U, hVU, hUV⟩, rfl⟩
  exact hv_unit.ne_zero hk

end Matrix

namespace Field

/-- **Breaz–Călugăreanu–Danchev–Micu Main Theorem**: for any field `K`, the following are
equivalent:
1. `Nonempty (K ≃+* ZMod 2)`;
2. for every `n : ℕ` with `0 < n`, `Matrix (Fin n) (Fin n) K` is nil-clean;
3. there exists `n : ℕ` with `0 < n` such that `Matrix (Fin n) (Fin n) K` is nil-clean. -/
theorem isNilCleanRing_matrix_tfae (K : Type*) [_root_.Field K] :
    List.TFAE
      [Nonempty (K ≃+* ZMod 2),
       ∀ n : ℕ, 0 < n → PaperLib.Ring.IsNilCleanRing (_root_.Matrix (Fin n) (Fin n) K),
       ∃ n : ℕ, 0 < n ∧ PaperLib.Ring.IsNilCleanRing (_root_.Matrix (Fin n) (Fin n) K)] := by
  tfae_have 1 → 2 := fun ⟨iso⟩ n _ ↦ by
    let eqv : _root_.Matrix (Fin n) (Fin n) (ZMod 2) ≃+* _root_.Matrix (Fin n) (Fin n) K :=
      iso.symm.mapMatrix
    exact PaperLib.Ring.IsNilCleanRing.of_surjective eqv.toRingHom eqv.surjective
  tfae_have 2 → 3 := fun h ↦ ⟨1, Nat.one_pos, h 1 Nat.one_pos⟩
  tfae_have 3 → 1 := by
    rintro ⟨n, hn_pos, hnc⟩
    let i₀ : Fin n := ⟨0, hn_pos⟩
    have h2_mat : IsNilpotent (2 : _root_.Matrix (Fin n) (Fin n) K) :=
      @PaperLib.Ring.isNilpotent_two_of_isNilCleanRing _ _ hnc
    obtain ⟨k₂, hk₂⟩ := h2_mat
    have h2_smul : (2 : _root_.Matrix (Fin n) (Fin n) K) = (2 : K) • 1 := by
      ext i j
      rw [← one_add_one_eq_two, _root_.Matrix.add_apply, _root_.Matrix.smul_apply, smul_eq_mul,
        ← one_add_one_eq_two, add_mul, one_mul]
    have h2_pow : (2 : _root_.Matrix (Fin n) (Fin n) K) ^ k₂ =
        ((2 : K) ^ k₂) • (1 : _root_.Matrix (Fin n) (Fin n) K) := by
      rw [h2_smul, smul_pow, one_pow]
    have h2_zero : (2 : K) = 0 := by
      have hentry := congrFun (congrFun hk₂ i₀) i₀
      rw [h2_pow, _root_.Matrix.smul_apply, _root_.Matrix.one_apply_eq, smul_eq_mul, mul_one,
        _root_.Matrix.zero_apply] at hentry
      exact eq_zero_of_pow_eq_zero hentry
    have hall_one : ∀ a : K, a ≠ 0 → a = 1 := by
      intro a ha
      let M : _root_.Matrix (Fin n) (Fin n) K := a • 1
      let Minv : _root_.Matrix (Fin n) (Fin n) K := a⁻¹ • 1
      have hmul1 : M * Minv = 1 := by
        dsimp only [M, Minv]
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul,
          mul_inv_cancel₀ ha, one_smul]
      have hmul2 : Minv * M = 1 := by
        dsimp only [M, Minv]
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul,
          inv_mul_cancel₀ ha, one_smul]
      have hu : IsUnit M := ⟨⟨M, Minv, hmul1, hmul2⟩, rfl⟩
      obtain ⟨E, N, hE, hN, hMEN⟩ := @PaperLib.Ring.IsNilCleanRing.isNilCleanElement _ _ hnc M
      have hcomm_ME : Commute M E := by
        change (a • 1) * E = E * (a • 1)
        rw [Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one]
      have hcomm_EN : Commute E N := by
        have hN_eq : N = M - E := eq_sub_of_add_eq' hMEN.symm
        rw [hN_eq]
        exact hcomm_ME.symm.sub_right (Commute.refl E)
      have hsnc : PaperLib.Ring.IsStronglyNilCleanElement M := ⟨E, N, hE, hN, hcomm_EN, hMEN⟩
      obtain ⟨W, ⟨r, hr⟩, hMW⟩ :=
        (PaperLib.Ring.isStronglyNilCleanElement_iff_isUnipotentElement_of_isUnit hu).mp hsnc
      have hW_eq : W = (a - 1) • (1 : _root_.Matrix (Fin n) (Fin n) K) := by
        have h1 : W = M - 1 := eq_sub_of_add_eq' hMW.symm
        rw [h1]
        ext i j
        simp only [M, _root_.Matrix.sub_apply, _root_.Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hW_eq, smul_pow, one_pow] at hr
      have hentry := congrFun (congrFun hr i₀) i₀
      rw [_root_.Matrix.smul_apply, _root_.Matrix.one_apply_eq, smul_eq_mul, mul_one,
        _root_.Matrix.zero_apply] at hentry
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hentry)
    have h11 : (1 : K) + 1 = 0 := by rwa [one_add_one_eq_two]
    classical
    refine ⟨{
      toFun := fun a ↦ if a = 0 then 0 else 1
      invFun := fun x ↦ if x = 0 then 0 else 1
      left_inv := fun a ↦ by
        dsimp only
        by_cases ha : a = 0
        · rw [ite_eq_left ha, ite_eq_left rfl, ha]
        · rw [ite_eq_right ha, ite_eq_right one_ne_zero, hall_one a ha]
      right_inv := fun x ↦ by
        dsimp only
        rcases PaperLib.Matrix.zmod_two_eq_zero_or_one x with rfl | rfl
        · rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero]
      map_mul' := fun a b ↦ by
        by_cases ha : a = 0
        · rw [ha, zero_mul, ite_eq_left rfl, zero_mul]
        · by_cases hb : b = 0
          · rw [hb, mul_zero, ite_eq_left rfl, mul_zero]
          · rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb, mul_one]
      map_add' := fun a b ↦ by
        by_cases ha : a = 0
        · rw [ha, zero_add, ite_eq_left rfl, zero_add]
        · rw [hall_one a ha, ite_eq_right one_ne_zero]
          by_cases hb : b = 0
          · rw [hb, add_zero, ite_eq_left rfl, add_zero, ite_eq_right one_ne_zero]
          · rw [hall_one b hb, h11, ite_eq_left rfl, ite_eq_right one_ne_zero]
            rfl }⟩
  tfae_finish

/-- A field `K` is nil-clean if and only if `Nonempty (K ≃+* ZMod 2)`. -/
theorem isNilCleanRing_iff_nonempty_ringEquiv_zmod_two (K : Type*) [_root_.Field K] :
    PaperLib.Ring.IsNilCleanRing K ↔ Nonempty (K ≃+* ZMod 2) := by
  have htfae := (isNilCleanRing_matrix_tfae K).out 1 3
  refine ⟨fun h ↦ htfae.mpr ⟨1, Nat.one_pos, ?_⟩, fun ⟨iso⟩ ↦
    PaperLib.Ring.IsNilCleanRing.of_surjective iso.symm.toRingHom iso.symm.surjective⟩
  let eqv : K ≃+* _root_.Matrix (Fin 1) (Fin 1) K :=
    { toFun := fun a ↦ _root_.Matrix.of fun _ _ ↦ a
      invFun := fun M ↦ M 0 0
      left_inv := fun _ ↦ rfl
      right_inv := fun M ↦ by ext i j; fin_cases i; fin_cases j; rfl
      map_mul' := fun a b ↦ by ext i j; fin_cases i; fin_cases j; simp [_root_.Matrix.mul_apply]
      map_add' := fun a b ↦ by ext i j; rfl }
  exact PaperLib.Ring.IsNilCleanRing.of_surjective eqv.toRingHom eqv.surjective

end Field

end PaperLib
