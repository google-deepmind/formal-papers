module

public import PaperLib.RingTheory.HochschildCohomology.Retraction
public import TauCeti.RingTheory.HochschildCohomology.Dual

import PaperLib.RingTheory.HochschildCohomology.LowDegree

/-!
# Gerstenhaber Bracket on Hochschild Cochains and Split-Projection Counterexample

This module constructs the Gerstenhaber circle insertion `∘` and graded bracket `[-, -]` on
`RingTheory.HochschildCochain`, proves that the `(1, 0)`-bracket descends to a bilinear map
`HH¹(Λ) →ₗ[R] HH⁰(Λ) →ₗ[R] HH⁰(Λ)`, and builds an explicit counterexample over every nontrivial
commutative ring `R` demonstrating that a split cohomology retraction need not preserve the
Gerstenhaber bracket.

## Main definitions

* `RingTheory.HochschildCochain.insertSlice`, `RingTheory.HochschildCochain.circleInsert`,
  `RingTheory.HochschildCochain.gerstenhaberBracket`: Gerstenhaber circle insertion and bracket on
  Hochschild cochains.
* `RingTheory.gerstenhaberBracketOneZero`: the descended `(1, 0)`-Gerstenhaber bracket
  `HH¹ × HH⁰ → HH⁰`.
* `RingTheory.GerstenhaberCounterexampleBase`, `RingTheory.GerstenhaberCounterexampleExt`,
  `RingTheory.gerstenhaberCounterexampleZeroCocycle`,
  `RingTheory.gerstenhaberCounterexampleOneCocycle`: the trivial-extension counterexample over any
  commutative ring `R`.

## Main results

* `RingTheory.hochschildCoboundaryDeg_gerstenhaberBracket_one_zero`,
  `RingTheory.gerstenhaberBracket_one_zero_of_mem_coboundaries`: cocycle and coboundary
  properties for the `(1, 0)`-Gerstenhaber bracket.
* `RingTheory.retractMap_gerstenhaberBracket_ne_counterexample`,
  `RingTheory.cohomologyRetractDegHom_gerstenhaberBracketOneZero_ne`: failure of cohomology
  retractions to preserve the `(1, 0)`-Gerstenhaber bracket over every nontrivial commutative ring.

## References

* I. Assem, M. A. Gatica, R. Schiffler, and R. Taillefer, *Hochschild cohomology of relation
  extension algebras*, J. Pure Appl. Algebra 220 (2016), no. 7, 2471--2499.
* M. Gerstenhaber, *The cohomology structure of an associative ring*, Ann. of Math. 78 (1963),
  no. 2, 267--288.
* Kai Wang, Guodong Zhou, *A Symmetric Counterexample to the Snashall--Solberg Conjecture*,
  arXiv:2608.17706 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace RingTheory

section Gerstenhaber

namespace HochschildCochain

private lemma sum_apply_finset {R Λ : Type*} [CommSemiring R] [Semiring Λ] [Algebra R Λ]
    {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → HochschildCochain R Λ n)
    (a : Fin n → Λ) :
    (∑ i ∈ s, F i) a = ∑ i ∈ s, F i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

section Slice

/-- Contiguous slice of `n` consecutive entries starting at index `i` from an `(m' + n)`-tuple. -/
def subSlice {Λ : Type*} {m' n : ℕ} (i : Fin (m' + 1)) (a : Fin (m' + n) → Λ) :
    Fin n → Λ :=
  fun k ↦ a ⟨(i : ℕ) + (k : ℕ), by have := i.isLt; have := k.isLt; omega⟩

/-- The `m'` entries of an `(m' + n)`-tuple outside the contiguous slice `[i, i + n)`. -/
def outerSlice {Λ : Type*} {m' n : ℕ} (i : Fin (m' + 1)) (a : Fin (m' + n) → Λ) :
    Fin m' → Λ :=
  fun j ↦ if h : (j : ℕ) < (i : ℕ) then
    a ⟨j, by have := j.isLt; omega⟩
  else
    a ⟨(j : ℕ) + n, by have := j.isLt; omega⟩

private lemma subSlice_update_lt {Λ : Type*} {m' n : ℕ} (i : Fin (m' + 1))
    (a : Fin (m' + n) → Λ) {p : Fin (m' + n)} (hp : (p : ℕ) < (i : ℕ)) (x : Λ) :
    subSlice i (Function.update a p x) = subSlice i a := by
  ext k
  simp only [subSlice]
  rw [Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  dsimp only at this
  omega

private lemma outerSlice_update_lt {Λ : Type*} {m' n : ℕ} (i : Fin (m' + 1))
    (a : Fin (m' + n) → Λ) {p : Fin (m' + n)} (hp : (p : ℕ) < (i : ℕ)) (x : Λ) :
    outerSlice i (Function.update a p x) =
      Function.update (outerSlice i a) ⟨p, by have := i.isLt; omega⟩ x := by
  ext j
  simp only [outerSlice]
  split_ifs with hj
  · by_cases hjp : (j : ℕ) = (p : ℕ)
    · have hj_eq : j = ⟨p, by have := i.isLt; omega⟩ := Fin.ext hjp
      have hp_eq : (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin (m' + n)) = p := Fin.ext hjp
      rw [hp_eq, Function.update_self, hj_eq, Function.update_self]
    · rw [Function.update_of_ne (fun h ↦ hjp (congrArg Fin.val h)),
        Function.update_of_ne (fun h ↦ hjp (congrArg Fin.val h))]
      simp only [outerSlice, dite_eq_left hj]
  · rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega),
      Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)]
    simp only [outerSlice, dite_eq_right hj]

private lemma outerSlice_update_mid {Λ : Type*} {m' n : ℕ} (i : Fin (m' + 1))
    (a : Fin (m' + n) → Λ) {p : Fin (m' + n)} (hp1 : (i : ℕ) ≤ (p : ℕ))
    (hp2 : (p : ℕ) < (i : ℕ) + n) (x : Λ) :
    outerSlice i (Function.update a p x) = outerSlice i a := by
  ext j
  simp only [outerSlice]
  split_ifs with hj <;> rw [Function.update_of_ne] <;>
    exact fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega

private lemma subSlice_update_mid {Λ : Type*} {m' n : ℕ} (i : Fin (m' + 1))
    (a : Fin (m' + n) → Λ) {p : Fin (m' + n)} (hp1 : (i : ℕ) ≤ (p : ℕ))
    (hp2 : (p : ℕ) < (i : ℕ) + n) (x : Λ) :
    subSlice i (Function.update a p x) =
      Function.update (subSlice i a) ⟨(p : ℕ) - (i : ℕ), by omega⟩ x := by
  ext k
  simp only [subSlice]
  by_cases hkp : (i : ℕ) + (k : ℕ) = (p : ℕ)
  · have hk_eq : k = ⟨(p : ℕ) - (i : ℕ), by omega⟩ := Fin.ext (by dsimp only; omega)
    have hp_eq : (⟨(i : ℕ) + (k : ℕ), by have := i.isLt; have := k.isLt; omega⟩ :
        Fin (m' + n)) = p := Fin.ext hkp
    rw [hp_eq, Function.update_self, hk_eq, Function.update_self]
  · rw [Function.update_of_ne (fun h ↦ hkp (congrArg Fin.val h)),
      Function.update_of_ne (fun h ↦ hkp (by
        have := congrArg Fin.val h; dsimp only at this; omega))]
    rfl

private lemma subSlice_update_ge {Λ : Type*} {m' n : ℕ} (i : Fin (m' + 1))
    (a : Fin (m' + n) → Λ) {p : Fin (m' + n)} (hp : (i : ℕ) + n ≤ (p : ℕ)) (x : Λ) :
    subSlice i (Function.update a p x) = subSlice i a := by
  ext k
  simp only [subSlice]
  rw [Function.update_of_ne fun h ↦ by
    have := congrArg Fin.val h; dsimp only at this; have := k.isLt; omega]

private lemma outerSlice_update_ge {Λ : Type*} {m' n : ℕ} (i : Fin (m' + 1))
    (a : Fin (m' + n) → Λ) {p : Fin (m' + n)} (hp : (i : ℕ) + n ≤ (p : ℕ)) (x : Λ) :
    outerSlice i (Function.update a p x) =
      Function.update (outerSlice i a) ⟨(p : ℕ) - n, by omega⟩ x := by
  ext j
  simp only [outerSlice]
  split_ifs with hj
  · rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega),
      Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)]
    simp only [outerSlice, dite_eq_left hj]
  · by_cases hjp : (j : ℕ) + n = (p : ℕ)
    · have hj_eq : j = ⟨(p : ℕ) - n, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hp_eq : (⟨(j : ℕ) + n, by have := j.isLt; omega⟩ : Fin (m' + n)) = p := Fin.ext hjp
      rw [hp_eq, Function.update_self, hj_eq, Function.update_self]
    · rw [Function.update_of_ne (fun h ↦ hjp (congrArg Fin.val h)),
        Function.update_of_ne (fun h ↦ hjp (by
          have := congrArg Fin.val h; dsimp only at this; omega))]
      simp only [outerSlice, dite_eq_right hj]

end Slice

section Defs

variable {R Λ : Type*} [CommSemiring R] [Semiring Λ] [Algebra R Λ]

/-- Tuple of length `m' + 1` obtained by evaluating an `n`-cochain `g` on the slice starting at
`i` and inserting the result into position `i` among the remaining `m'` entries. -/
def insertSlice {m' n : ℕ} (i : Fin (m' + 1)) (g : HochschildCochain R Λ n)
    (a : Fin (m' + n) → Λ) : Fin (m' + 1) → Λ :=
  Fin.insertNth (α := fun _ ↦ Λ) i (g (subSlice i a)) (outerSlice i a)

private def circleInsertTerm {m' n : ℕ} (f : HochschildCochain R Λ (m' + 1))
    (g : HochschildCochain R Λ n) (i : Fin (m' + 1)) : HochschildCochain R Λ (m' + n) :=
  ⟨MultilinearMap.mk' (fun a ↦ f (insertSlice i g a))
    (fun a p x y ↦ by
      by_cases hp1 : (p : ℕ) < (i : ℕ)
      · simp only [insertSlice, subSlice_update_lt _ _ hp1, outerSlice_update_lt _ _ hp1,
          Fin.insertNth_update, ← coe_toMultilinearMap, MultilinearMap.map_update_add]
      · by_cases hp2 : (p : ℕ) < (i : ℕ) + n
        · have hp1' : (i : ℕ) ≤ (p : ℕ) := Nat.not_lt.mp hp1
          simp only [insertSlice, outerSlice_update_mid _ _ hp1' hp2,
            subSlice_update_mid _ _ hp1' hp2, ← coe_toMultilinearMap,
            MultilinearMap.map_update_add]
          rw [← Fin.update_insertNth (α := fun _ ↦ Λ) i
              (g.toMultilinearMap (Function.update (subSlice i a)
                ⟨(p : ℕ) - (i : ℕ), by omega⟩ x))
              (g.toMultilinearMap (Function.update (subSlice i a)
                ⟨(p : ℕ) - (i : ℕ), by omega⟩ x) +
                g.toMultilinearMap (Function.update (subSlice i a)
                  ⟨(p : ℕ) - (i : ℕ), by omega⟩ y))
              (outerSlice i a),
            MultilinearMap.map_update_add]
          simp
        · have hp2' : (i : ℕ) + n ≤ (p : ℕ) := Nat.not_lt.mp hp2
          simp only [insertSlice, subSlice_update_ge _ _ hp2', outerSlice_update_ge _ _ hp2',
            Fin.insertNth_update, ← coe_toMultilinearMap, MultilinearMap.map_update_add])
    (fun a p c x ↦ by
      by_cases hp1 : (p : ℕ) < (i : ℕ)
      · simp only [insertSlice, subSlice_update_lt _ _ hp1, outerSlice_update_lt _ _ hp1,
          Fin.insertNth_update, ← coe_toMultilinearMap, MultilinearMap.map_update_smul]
      · by_cases hp2 : (p : ℕ) < (i : ℕ) + n
        · have hp1' : (i : ℕ) ≤ (p : ℕ) := Nat.not_lt.mp hp1
          simp only [insertSlice, outerSlice_update_mid _ _ hp1' hp2,
            subSlice_update_mid _ _ hp1' hp2, ← coe_toMultilinearMap,
            MultilinearMap.map_update_smul, RingHom.id_apply]
          rw [← Fin.update_insertNth (α := fun _ ↦ Λ) i
              (g.toMultilinearMap (Function.update (subSlice i a)
                ⟨(p : ℕ) - (i : ℕ), by omega⟩ x))
              (c • g.toMultilinearMap (Function.update (subSlice i a)
                ⟨(p : ℕ) - (i : ℕ), by omega⟩ x)) (outerSlice i a),
            MultilinearMap.map_update_smul]
          simp
        · have hp2' : (i : ℕ) + n ≤ (p : ℕ) := Nat.not_lt.mp hp2
          simp only [insertSlice, subSlice_update_ge _ _ hp2', outerSlice_update_ge _ _ hp2',
            Fin.insertNth_update, ← coe_toMultilinearMap, MultilinearMap.map_update_smul])⟩

private lemma circleInsertTerm_apply {m' n : ℕ} (f : HochschildCochain R Λ (m' + 1))
    (g : HochschildCochain R Λ n) (i : Fin (m' + 1)) (a : Fin (m' + n) → Λ) :
    circleInsertTerm f g i a = f (insertSlice i g a) :=
  rfl

end Defs

section RingOps

variable {R Λ : Type*} [CommSemiring R] [Ring Λ] [Algebra R Λ]

private def circleInsertSucc {m' n : ℕ} (f : HochschildCochain R Λ (m' + 1))
    (g : HochschildCochain R Λ n) : HochschildCochain R Λ (m' + n) :=
  ∑ i : Fin (m' + 1), Int.negOnePow ((i : ℤ) * ((n : ℤ) - 1)) • circleInsertTerm f g i

/-- The Gerstenhaber circle insertion `f ∘ g` of an `m`-cochain `f` and an `n`-cochain `g`,
producing an `(m + n - 1)`-cochain (zero when `m = 0`). -/
def circleInsert {m n : ℕ} (f : HochschildCochain R Λ m) (g : HochschildCochain R Λ n) :
    HochschildCochain R Λ (m + n - 1) :=
  match m, f with
  | 0, _ => 0
  | m' + 1, f =>
    ⟨MultilinearMap.domDomCongr (finCongr (by omega : m' + n = m' + 1 + n - 1))
      (circleInsertSucc f g).toMultilinearMap⟩

@[simp]
theorem circleInsert_zero_left {n : ℕ} (f : HochschildCochain R Λ 0)
    (g : HochschildCochain R Λ n) : f.circleInsert g = 0 := by
  rfl

/-- Explicit formula for `f.circleInsert g` when `f` has degree `m' + 1`. -/
theorem circleInsert_succ_apply {m' n : ℕ} (f : HochschildCochain R Λ (m' + 1))
    (g : HochschildCochain R Λ n) (a : Fin (m' + 1 + n - 1) → Λ) :
    f.circleInsert g a =
      ∑ i : Fin (m' + 1), Int.negOnePow ((i : ℤ) * ((n : ℤ) - 1)) •
        f (insertSlice i g (a ∘ Fin.cast (by omega))) := by
  change (circleInsertSucc f g) (a ∘ Fin.cast (by omega)) = _
  rw [circleInsertSucc, sum_apply_finset Finset.univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

@[simp]
theorem circleInsert_one_left {n : ℕ} (f : HochschildCochain R Λ 1)
    (g : HochschildCochain R Λ n) (a : Fin (1 + n - 1) → Λ) :
    f.circleInsert g a = f (fun _ ↦ g (a ∘ Fin.cast (by omega))) := by
  rw [circleInsert_succ_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Int.negOnePow_zero, one_smul]
  congr 1
  ext k
  rw [Fin.eq_zero k]
  simp only [insertSlice, Fin.insertNth_apply_same]
  congr 1
  ext j
  exact congrArg a (Fin.ext (by simp))

@[simp]
theorem circleInsert_zero_right {m n : ℕ} (f : HochschildCochain R Λ m) :
    f.circleInsert (0 : HochschildCochain R Λ n) = 0 := by
  cases m with
  | zero => exact circleInsert_zero_left f 0
  | succ m' =>
    ext a
    rw [circleInsert_succ_apply, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfz : f (insertSlice i (0 : HochschildCochain R Λ n) (a ∘ Fin.cast (by omega))) = 0 := by
      apply f.toMultilinearMap.map_coord_zero i
      simp [insertSlice]
    rw [hfz, smul_zero]

/-- The Gerstenhaber bracket `[f, g]` of an `m`-cochain `f` and an `n`-cochain `g`. -/
def gerstenhaberBracket {m n : ℕ} (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) : HochschildCochain R Λ (m + n - 1) :=
  f.circleInsert g -
    Int.negOnePow (((m : ℤ) - 1) * ((n : ℤ) - 1)) •
      ⟨MultilinearMap.domDomCongr (finCongr (congrArg (· - 1) (Nat.add_comm n m)))
        (g.circleInsert f).toMultilinearMap⟩

/-- Evaluation formula for `gerstenhaberBracket`. -/
theorem gerstenhaberBracket_apply {m n : ℕ} (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) (a : Fin (m + n - 1) → Λ) :
    f.gerstenhaberBracket g a =
      f.circleInsert g a -
        Int.negOnePow (((m : ℤ) - 1) * ((n : ℤ) - 1)) •
          g.circleInsert f (a ∘ Fin.cast (congrArg (· - 1) (Nat.add_comm n m))) := by
  rfl

@[simp]
theorem gerstenhaberBracket_one_zero (g : HochschildCochain R Λ 1)
    (f : HochschildCochain R Λ 0) :
    g.gerstenhaberBracket f = constOfIsEmpty R Λ (g (fun _ ↦ f 0)) := by
  rw [← (constOfIsEmpty R Λ).apply_symm_apply (g.gerstenhaberBracket f),
    constOfIsEmpty_symm_apply]
  congr 1
  rw [gerstenhaberBracket_apply, circleInsert_zero_left, zero_apply, smul_zero, sub_zero,
    circleInsert_one_left]
  exact congrArg (fun u ↦ g fun _ ↦ f u) (Subsingleton.elim _ _)

@[simp]
theorem zero_gerstenhaberBracket {m n : ℕ} (g : HochschildCochain R Λ n) :
    (0 : HochschildCochain R Λ m).gerstenhaberBracket g = 0 := by
  ext a
  rw [gerstenhaberBracket_apply, circleInsert_zero_right, zero_apply, smul_zero, sub_zero]
  cases m with
  | zero => rw [circleInsert_zero_left, zero_apply]
  | succ m' =>
    rw [circleInsert_succ_apply]
    simp

@[simp]
theorem gerstenhaberBracket_zero {m n : ℕ} (f : HochschildCochain R Λ m) :
    f.gerstenhaberBracket (0 : HochschildCochain R Λ n) = 0 := by
  ext a
  rw [gerstenhaberBracket_apply, circleInsert_zero_right, zero_apply, zero_sub, neg_eq_zero]
  cases n with
  | zero => rw [circleInsert_zero_left, zero_apply, smul_zero]
  | succ n' =>
    rw [circleInsert_succ_apply]
    simp

/-- `circleInsert` is left-additive. -/
theorem add_circleInsert {m n : ℕ} (f₁ f₂ : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) :
    (f₁ + f₂).circleInsert g = f₁.circleInsert g + f₂.circleInsert g := by
  cases m with
  | zero => simp
  | succ m' =>
    ext a
    simp only [circleInsert_succ_apply, add_apply, smul_add, Finset.sum_add_distrib]

/-- `circleInsert` is right-additive. -/
theorem circleInsert_add {m n : ℕ} (f : HochschildCochain R Λ m)
    (g₁ g₂ : HochschildCochain R Λ n) :
    f.circleInsert (g₁ + g₂) = f.circleInsert g₁ + f.circleInsert g₂ := by
  cases m with
  | zero => simp
  | succ m' =>
    ext a
    simp only [circleInsert_succ_apply, add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add]
    congr 1
    simp only [insertSlice, add_apply]
    rw [← Fin.update_insertNth (α := fun _ ↦ Λ) i (g₁ (subSlice i (a ∘ Fin.cast (by omega))))
        (g₁ (subSlice i (a ∘ Fin.cast (by omega))) +
          g₂ (subSlice i (a ∘ Fin.cast (by omega))))
        (outerSlice i (a ∘ Fin.cast (by omega))),
      ← coe_toMultilinearMap, MultilinearMap.map_update_add]
    simp

/-- `circleInsert` is left `R`-homogeneous. -/
theorem smul_circleInsert {m n : ℕ} (r : R) (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) :
    (r • f).circleInsert g = r • f.circleInsert g := by
  cases m with
  | zero => simp
  | succ m' =>
    ext a
    simp only [circleInsert_succ_apply, smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact smul_comm _ r _

/-- `circleInsert` is right `R`-homogeneous. -/
theorem circleInsert_smul {m n : ℕ} (r : R) (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) :
    f.circleInsert (r • g) = r • f.circleInsert g := by
  cases m with
  | zero => simp
  | succ m' =>
    ext a
    simp only [circleInsert_succ_apply, smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm]
    congr 1
    simp only [insertSlice, smul_apply]
    rw [← Fin.update_insertNth (α := fun _ ↦ Λ) i (g (subSlice i (a ∘ Fin.cast (by omega))))
        (r • g (subSlice i (a ∘ Fin.cast (by omega))))
        (outerSlice i (a ∘ Fin.cast (by omega))),
      ← coe_toMultilinearMap, MultilinearMap.map_update_smul]
    simp

/-- `gerstenhaberBracket` is left-additive. -/
theorem add_gerstenhaberBracket {m n : ℕ} (f₁ f₂ : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) :
    (f₁ + f₂).gerstenhaberBracket g = f₁.gerstenhaberBracket g + f₂.gerstenhaberBracket g := by
  ext a
  simp only [gerstenhaberBracket_apply, add_apply, add_circleInsert, circleInsert_add, smul_add]
  abel

/-- `gerstenhaberBracket` is right-additive. -/
theorem gerstenhaberBracket_add {m n : ℕ} (f : HochschildCochain R Λ m)
    (g₁ g₂ : HochschildCochain R Λ n) :
    f.gerstenhaberBracket (g₁ + g₂) = f.gerstenhaberBracket g₁ + f.gerstenhaberBracket g₂ := by
  ext a
  simp only [gerstenhaberBracket_apply, add_apply, circleInsert_add, add_circleInsert, smul_add]
  abel

/-- `gerstenhaberBracket` is left `R`-homogeneous. -/
theorem smul_gerstenhaberBracket {m n : ℕ} (r : R) (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) :
    (r • f).gerstenhaberBracket g = r • f.gerstenhaberBracket g := by
  ext a
  simp only [gerstenhaberBracket_apply, smul_apply, smul_circleInsert, circleInsert_smul,
    smul_sub]
  congr 1
  exact smul_comm _ r _

/-- `gerstenhaberBracket` is right `R`-homogeneous. -/
theorem gerstenhaberBracket_smul {m n : ℕ} (r : R) (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) :
    f.gerstenhaberBracket (r • g) = r • f.gerstenhaberBracket g := by
  ext a
  simp only [gerstenhaberBracket_apply, smul_apply, circleInsert_smul, smul_circleInsert,
    smul_sub]
  congr 1
  exact smul_comm _ r _

end RingOps

end HochschildCochain

end Gerstenhaber

section GerstenhaberOneZero

variable {R Λ : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]

/-- The Gerstenhaber `(1, 0)`-bracket of a 1-cocycle and a 0-cocycle is a 0-cocycle. -/
theorem hochschildCoboundaryDeg_gerstenhaberBracket_one_zero
    {g : HochschildCochain R Λ 1} {f : HochschildCochain R Λ 0}
    (hg : hochschildCoboundaryDeg R Λ 1 g = 0)
    (hf : hochschildCoboundaryDeg R Λ 0 f = 0) :
    hochschildCoboundaryDeg R Λ 0 (g.gerstenhaberBracket f) = 0 := by
  rw [HochschildCochain.gerstenhaberBracket_one_zero,
    hochschildCoboundaryDeg_constOfIsEmpty_eq_zero_iff, Subalgebra.mem_center_iff]
  have hf' := (HochschildCochain.constOfIsEmpty R Λ).apply_symm_apply f
  rw [← hf', hochschildCoboundaryDeg_constOfIsEmpty_eq_zero_iff,
    Subalgebra.mem_center_iff] at hf
  simp only [HochschildCochain.constOfIsEmpty_symm_apply] at hf
  have hg' := (HochschildCochain.ofSubsingleton R Λ).apply_symm_apply g
  rw [← hg', hochschildCoboundaryDeg_ofSubsingleton_eq_zero_iff] at hg
  intro x
  let φ := (HochschildCochain.ofSubsingleton R Λ).symm g
  have hφ : ∀ u : Λ, φ u = g (fun _ ↦ u) := fun u ↦
    HochschildCochain.ofSubsingleton_symm_apply R Λ g u
  have h1 : φ (x * f 0) = x * φ (f 0) + φ x * f 0 := hg x (f 0)
  have h2 : φ (f 0 * x) = f 0 * φ x + φ (f 0) * x := hg (f 0) x
  have hxz : x * f 0 = f 0 * x := hf x
  have hφxz : φ x * f 0 = f 0 * φ x := hf (φ x)
  rw [hxz, h2, hφxz, add_comm (x * φ (f 0))] at h1
  have heq := (add_left_cancel h1).symm
  rwa [hφ (f 0)] at heq

/-- The Gerstenhaber `(1, 0)`-bracket vanishes when the 1-cochain is a 1-coboundary and the
0-cochain is a 0-cocycle. -/
theorem gerstenhaberBracket_one_zero_of_mem_coboundaries
    {g : HochschildCochain R Λ 1} {f : HochschildCochain R Λ 0}
    (hg : g ∈ hochschildCoboundariesDeg R Λ 1)
    (hf : hochschildCoboundaryDeg R Λ 0 f = 0) :
    g.gerstenhaberBracket f = 0 := by
  rw [HochschildCochain.gerstenhaberBracket_one_zero]
  obtain ⟨x, hx⟩ := (HochschildCohomology.mem_coboundariesDeg_one_iff g).mp hg
  have hf' := (HochschildCochain.constOfIsEmpty R Λ).apply_symm_apply f
  rw [← hf', hochschildCoboundaryDeg_constOfIsEmpty_eq_zero_iff,
    Subalgebra.mem_center_iff] at hf
  simp only [HochschildCochain.constOfIsEmpty_symm_apply] at hf
  rw [hx (f 0), hf x, sub_self, map_zero]

private lemma gerstenhaberBracket_one_zero_add_right (g : HochschildCochain R Λ 1)
    (f₁ f₂ : HochschildCochain R Λ 0) :
    g.gerstenhaberBracket (f₁ + f₂) =
      g.gerstenhaberBracket f₁ + g.gerstenhaberBracket f₂ := by
  rw [HochschildCochain.gerstenhaberBracket_one_zero,
    HochschildCochain.gerstenhaberBracket_one_zero,
    HochschildCochain.gerstenhaberBracket_one_zero, ← map_add]
  congr 1
  have hsub : (fun _ : Fin 1 ↦ (f₁ + f₂) 0) =
      Function.update (fun _ : Fin 1 ↦ f₁ 0) 0 (f₁ 0 + f₂ 0) :=
    funext fun i ↦ by rw [Fin.eq_zero i, Function.update_self, HochschildCochain.add_apply]
  have hsub1 : Function.update (fun _ : Fin 1 ↦ f₁ 0) 0 (f₁ 0) = fun _ : Fin 1 ↦ f₁ 0 :=
    funext fun i ↦ by rw [Fin.eq_zero i, Function.update_self]
  have hsub2 : Function.update (fun _ : Fin 1 ↦ f₁ 0) 0 (f₂ 0) = fun _ : Fin 1 ↦ f₂ 0 :=
    funext fun i ↦ by rw [Fin.eq_zero i, Function.update_self]
  rw [hsub, ← HochschildCochain.coe_toMultilinearMap, MultilinearMap.map_update_add, hsub1, hsub2]

private lemma gerstenhaberBracket_one_zero_smul_right (g : HochschildCochain R Λ 1)
    (r : R) (f : HochschildCochain R Λ 0) :
    g.gerstenhaberBracket (r • f) = r • g.gerstenhaberBracket f := by
  rw [HochschildCochain.gerstenhaberBracket_one_zero,
    HochschildCochain.gerstenhaberBracket_one_zero, ← map_smul]
  congr 1
  have hsub : (fun _ : Fin 1 ↦ (r • f) 0) =
      Function.update (fun _ : Fin 1 ↦ f 0) 0 (r • f 0) :=
    funext fun i ↦ by rw [Fin.eq_zero i, Function.update_self, HochschildCochain.smul_apply]
  have hsub1 : Function.update (fun _ : Fin 1 ↦ f 0) 0 (f 0) = fun _ : Fin 1 ↦ f 0 :=
    funext fun i ↦ by rw [Fin.eq_zero i, Function.update_self]
  rw [hsub, ← HochschildCochain.coe_toMultilinearMap, MultilinearMap.map_update_smul,
    RingHom.id_apply, hsub1]

private lemma gerstenhaberBracket_one_zero_add_left (g₁ g₂ : HochschildCochain R Λ 1)
    (f : HochschildCochain R Λ 0) :
    (g₁ + g₂).gerstenhaberBracket f =
      g₁.gerstenhaberBracket f + g₂.gerstenhaberBracket f := by
  ext a
  simp

private lemma gerstenhaberBracket_one_zero_smul_left (r : R) (g : HochschildCochain R Λ 1)
    (f : HochschildCochain R Λ 0) :
    (r • g).gerstenhaberBracket f = r • g.gerstenhaberBracket f := by
  ext a
  simp

/-- The Gerstenhaber `(1, 0)`-bracket on cohomology `HH¹(Λ) →ₗ[R] HH⁰(Λ) →ₗ[R] HH⁰(Λ)`. -/
noncomputable def gerstenhaberBracketOneZero :
    HochschildCohomologyDeg R Λ 1 →ₗ[R] HochschildCohomologyDeg R Λ 0 →ₗ[R]
      HochschildCohomologyDeg R Λ 0 :=
  Submodule.liftQ _
    { toFun := fun g ↦
        Submodule.liftQ _
          { toFun := fun f ↦
              Submodule.Quotient.mk
                ⟨g.val.gerstenhaberBracket f.val,
                  hochschildCoboundaryDeg_gerstenhaberBracket_one_zero g.property f.property⟩
            map_add' := fun f₁ f₂ ↦ by
              rw [← Submodule.Quotient.mk_add]
              exact congrArg Submodule.Quotient.mk
                (Subtype.ext (gerstenhaberBracket_one_zero_add_right g.val f₁.val f₂.val))
            map_smul' := fun r f ↦ by
              rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
              exact congrArg Submodule.Quotient.mk
                (Subtype.ext (gerstenhaberBracket_one_zero_smul_right g.val r f.val)) }
          (fun f hf ↦ by
            rw [LinearMap.mem_ker]
            change Submodule.Quotient.mk _ = (0 : HochschildCohomologyDeg R Λ 0)
            rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
              hochschildCoboundariesDeg_zero, Submodule.mem_bot]
            rw [Submodule.mem_comap, Submodule.coe_subtype, hochschildCoboundariesDeg_zero,
              Submodule.mem_bot] at hf
            have hf0 : f = 0 := Subtype.ext hf
            subst hf0
            exact HochschildCochain.gerstenhaberBracket_zero g.val)
      map_add' := fun g₁ g₂ ↦ LinearMap.ext fun (q : HochschildCohomologyDeg R Λ 0) ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H f =>
          simp only [Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            ← Submodule.Quotient.mk_add]
          exact congrArg Submodule.Quotient.mk
            (Subtype.ext (gerstenhaberBracket_one_zero_add_left g₁.val g₂.val f.val))
      map_smul' := fun r g ↦ LinearMap.ext fun (q : HochschildCohomologyDeg R Λ 0) ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H f =>
          simp only [Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
            LinearMap.smul_apply, ← Submodule.Quotient.mk_smul]
          exact congrArg Submodule.Quotient.mk
            (Subtype.ext (gerstenhaberBracket_one_zero_smul_left r g.val f.val)) }
    (fun g hg ↦ by
      rw [LinearMap.mem_ker]
      exact LinearMap.ext fun (q : HochschildCohomologyDeg R Λ 0) ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H f =>
          rw [Submodule.mem_comap, Submodule.coe_subtype] at hg
          simp only [Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
            Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
            hochschildCoboundariesDeg_zero, Submodule.mem_bot]
          exact gerstenhaberBracket_one_zero_of_mem_coboundaries hg f.property)

@[simp]
theorem gerstenhaberBracketOneZero_mk (g : HochschildCochain R Λ 1)
    (hg : hochschildCoboundaryDeg R Λ 1 g = 0) (f : HochschildCochain R Λ 0)
    (hf : hochschildCoboundaryDeg R Λ 0 f = 0) :
    gerstenhaberBracketOneZero (Submodule.Quotient.mk ⟨g, hg⟩)
        (Submodule.Quotient.mk ⟨f, hf⟩) =
      Submodule.Quotient.mk
        ⟨g.gerstenhaberBracket f, hochschildCoboundaryDeg_gerstenhaberBracket_one_zero hg hf⟩ := by
  rfl

/-- Equality of degree-`0` cohomology classes in `HH⁰(Λ)` implies equality of the underlying
`0`-cocycles, because there are no nonzero `0`-coboundaries. -/
theorem hochschildCohomologyDeg_zero_mk_inj {f g : HochschildCochain R Λ 0}
    (hf : hochschildCoboundaryDeg R Λ 0 f = 0) (hg : hochschildCoboundaryDeg R Λ 0 g = 0)
    (h : (Submodule.Quotient.mk ⟨f, hf⟩ : HochschildCohomologyDeg R Λ 0) =
      Submodule.Quotient.mk ⟨g, hg⟩) : f = g := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
    hochschildCoboundariesDeg_zero, Submodule.mem_bot, AddSubgroupClass.coe_sub] at h
  exact sub_eq_zero.mp h

end GerstenhaberOneZero

section Counterexample

open scoped TauCeti.DualBimodule

variable (R : Type*) [CommRing R]

/-- Three-dimensional commutative local algebra `TrivSqZeroExt R (R × R)` for the Gerstenhaber
bracket counterexample. -/
abbrev GerstenhaberCounterexampleBase := TrivSqZeroExt R (R × R)

/-- Trivial extension of `GerstenhaberCounterexampleBase R` by its `R`-linear dual bimodule. -/
abbrev GerstenhaberCounterexampleExt :=
  TrivSqZeroExt (GerstenhaberCounterexampleBase R) (GerstenhaberCounterexampleBase R →ₗ[R] R)

private def counterexampleADual : GerstenhaberCounterexampleBase R →ₗ[R] R :=
  (LinearMap.fst R R R).comp (TrivSqZeroExt.sndHom R (R × R))

private def counterexampleAElem : GerstenhaberCounterexampleBase R := TrivSqZeroExt.inr (1, 0)

private def counterexampleBElem : GerstenhaberCounterexampleBase R := TrivSqZeroExt.inr (0, 1)

private lemma mul_inr_eq_fst_smul (x : GerstenhaberCounterexampleBase R) (m : R × R) :
    x * TrivSqZeroExt.inr m = TrivSqZeroExt.inr (x.fst • m) := by
  ext <;> simp

private lemma inr_mul_eq_fst_smul (m : R × R) (x : GerstenhaberCounterexampleBase R) :
    TrivSqZeroExt.inr m * x = TrivSqZeroExt.inr (x.fst • m) := by
  ext <;> simp [op_smul_eq_smul]

private lemma extAlg_mul_comm (u v : GerstenhaberCounterexampleExt R) : u * v = v * u := by
  apply TrivSqZeroExt.ext
  · exact mul_comm u.fst v.fst
  · simp only [TrivSqZeroExt.snd_mul]
    rw [add_comm]
    congr 1 <;> ext z <;> simp [mul_comm]

private def counterexampleDerivMap :
    GerstenhaberCounterexampleExt R →ₗ[R] GerstenhaberCounterexampleExt R where
  toFun u := TrivSqZeroExt.inl
    (TrivSqZeroExt.inr (- u.snd (counterexampleBElem R), u.snd (counterexampleAElem R)))
  map_add' u v := by
    simp only [TrivSqZeroExt.snd_add, LinearMap.add_apply, neg_add, ← TrivSqZeroExt.inr_add,
      ← TrivSqZeroExt.inl_add]
    congr 2
  map_smul' r u := by
    simp only [TrivSqZeroExt.snd_smul, LinearMap.smul_apply, RingHom.id_apply,
      ← TrivSqZeroExt.inr_smul, ← TrivSqZeroExt.inl_smul]
    congr 2
    ext <;> simp

private lemma counterexampleDerivMap_leibniz (u v : GerstenhaberCounterexampleExt R) :
    counterexampleDerivMap R (u * v) =
      u * counterexampleDerivMap R v + counterexampleDerivMap R u * v := by
  have hsmul_inr : ∀ (x : GerstenhaberCounterexampleBase R)
      (φ : GerstenhaberCounterexampleBase R →ₗ[R] R) (m : R × R),
      (x • φ) (TrivSqZeroExt.inr m) = x.fst * φ (TrivSqZeroExt.inr m) := fun x φ m ↦ by
    simp only [TauCeti.DualBimodule.smul_linearMap_apply, inr_mul_eq_fst_smul,
      TrivSqZeroExt.inr_smul, map_smul, smul_eq_mul]
  have hop_inr : ∀ (x : GerstenhaberCounterexampleBase R)
      (φ : GerstenhaberCounterexampleBase R →ₗ[R] R) (m : R × R),
      (MulOpposite.op x • φ) (TrivSqZeroExt.inr m) = x.fst * φ (TrivSqZeroExt.inr m) :=
    fun x φ m ↦ by
      simp only [TauCeti.DualBimodule.op_smul_linearMap_apply, MulOpposite.unop_op,
        mul_inr_eq_fst_smul, TrivSqZeroExt.inr_smul, map_smul, smul_eq_mul]
  apply TrivSqZeroExt.ext
  · simp only [counterexampleDerivMap, LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, LinearMap.add_apply,
      counterexampleAElem, counterexampleBElem, hsmul_inr, hop_inr]
    ext <;> simp [mul_comm, add_comm]
  · simp only [counterexampleDerivMap, LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, smul_zero, add_zero,
      zero_add]
    ext z
    simp only [LinearMap.add_apply, TauCeti.DualBimodule.op_smul_linearMap_apply,
      MulOpposite.unop_op, TauCeti.DualBimodule.smul_linearMap_apply, LinearMap.zero_apply,
      inr_mul_eq_fst_smul, mul_inr_eq_fst_smul, TrivSqZeroExt.inr_smul, map_smul]
    have hsplit : ∀ (r₁ r₂ : R), (TrivSqZeroExt.inr (r₁, r₂) : GerstenhaberCounterexampleBase R) =
        r₁ • counterexampleAElem R + r₂ • counterexampleBElem R := fun r₁ r₂ ↦ by
      ext <;> simp [counterexampleAElem, counterexampleBElem]
    rw [hsplit (-v.snd (counterexampleBElem R)) (v.snd (counterexampleAElem R)),
      hsplit (-u.snd (counterexampleBElem R)) (u.snd (counterexampleAElem R))]
    simp only [map_add, map_smul, smul_eq_mul]
    ring

/-- The degree-`0` cocycle `a*` on `GerstenhaberCounterexampleExt R` used in the Gerstenhaber
bracket non-preservation counterexample. -/
def gerstenhaberCounterexampleZeroCocycle :
    HochschildCochain R (GerstenhaberCounterexampleExt R) 0 :=
  HochschildCochain.constOfIsEmpty R (GerstenhaberCounterexampleExt R)
    (TrivSqZeroExt.inr (counterexampleADual R))

/-- `gerstenhaberCounterexampleZeroCocycle R` is a degree-`0` Hochschild cocycle. -/
theorem hochschildCoboundaryDeg_gerstenhaberCounterexampleZeroCocycle :
    hochschildCoboundaryDeg R (GerstenhaberCounterexampleExt R) 0
      (gerstenhaberCounterexampleZeroCocycle R) = 0 := by
  rw [gerstenhaberCounterexampleZeroCocycle, hochschildCoboundaryDeg_constOfIsEmpty_eq_zero_iff,
    Subalgebra.mem_center_iff]
  intro y
  exact extAlg_mul_comm R y _

/-- The degree-`1` cocycle `(x, φ) ↦ inl (φ(a)b - φ(b)a)` on `GerstenhaberCounterexampleExt R`. -/
def gerstenhaberCounterexampleOneCocycle :
    HochschildCochain R (GerstenhaberCounterexampleExt R) 1 :=
  HochschildCochain.ofSubsingleton R (GerstenhaberCounterexampleExt R) (counterexampleDerivMap R)

/-- `gerstenhaberCounterexampleOneCocycle R` is a degree-`1` Hochschild cocycle. -/
theorem hochschildCoboundaryDeg_gerstenhaberCounterexampleOneCocycle :
    hochschildCoboundaryDeg R (GerstenhaberCounterexampleExt R) 1
      (gerstenhaberCounterexampleOneCocycle R) = 0 := by
  rw [gerstenhaberCounterexampleOneCocycle, hochschildCoboundaryDeg_ofSubsingleton_eq_zero_iff]
  exact counterexampleDerivMap_leibniz R

/-- The trivial-extension projection `GerstenhaberCounterexampleExt R →ₐ[R]
GerstenhaberCounterexampleBase R`. -/
def gerstenhaberCounterexampleProj :
    GerstenhaberCounterexampleExt R →ₐ[R] GerstenhaberCounterexampleBase R :=
  TrivSqZeroExt.fstHom R (GerstenhaberCounterexampleBase R)
    (GerstenhaberCounterexampleBase R →ₗ[R] R)

/-- The trivial-extension inclusion `GerstenhaberCounterexampleBase R →ₐ[R]
GerstenhaberCounterexampleExt R`. -/
def gerstenhaberCounterexampleInl :
    GerstenhaberCounterexampleBase R →ₐ[R] GerstenhaberCounterexampleExt R :=
  TrivSqZeroExt.inlAlgHom R (GerstenhaberCounterexampleBase R)
    (GerstenhaberCounterexampleBase R →ₗ[R] R)

/-- The trivial-extension projection and inclusion on `GerstenhaberCounterexampleExt R` form an
algebra retraction. -/
theorem gerstenhaberCounterexampleProj_comp_inl :
    (gerstenhaberCounterexampleProj R).comp (gerstenhaberCounterexampleInl R) =
      AlgHom.id R (GerstenhaberCounterexampleBase R) :=
  AlgHom.ext fun x ↦ by simp [gerstenhaberCounterexampleProj, gerstenhaberCounterexampleInl]

/-- Explicit cochain-level witness for the non-preservation of the Gerstenhaber `(1, 0)`-bracket
along the trivial-extension retraction `(fstHom, inlAlgHom)`: `retractMap [g, f] ≠ 0` while
`[retractMap g, retractMap f] = 0` over every nontrivial commutative ring `R`. -/
theorem retractMap_gerstenhaberBracket_ne_counterexample [Nontrivial R] :
    HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
        (gerstenhaberCounterexampleInl R) 0
        ((gerstenhaberCounterexampleOneCocycle R).gerstenhaberBracket
          (gerstenhaberCounterexampleZeroCocycle R)) ≠
      (HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
          (gerstenhaberCounterexampleInl R) 1
          (gerstenhaberCounterexampleOneCocycle R)).gerstenhaberBracket
        (HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
          (gerstenhaberCounterexampleInl R) 0 (gerstenhaberCounterexampleZeroCocycle R)) := by
  intro h
  have h1 : HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
      (gerstenhaberCounterexampleInl R) 0
      ((gerstenhaberCounterexampleOneCocycle R).gerstenhaberBracket
        (gerstenhaberCounterexampleZeroCocycle R)) =
      HochschildCochain.constOfIsEmpty R (GerstenhaberCounterexampleBase R)
        (counterexampleBElem R) := by
    rw [HochschildCochain.gerstenhaberBracket_one_zero,
      HochschildCochain.retractMap_constOfIsEmpty]
    congr 1
    simp only [gerstenhaberCounterexampleOneCocycle, gerstenhaberCounterexampleZeroCocycle,
      HochschildCochain.ofSubsingleton_apply, HochschildCochain.constOfIsEmpty_apply,
      counterexampleDerivMap, LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.snd_inr,
      counterexampleADual, LinearMap.comp_apply, TrivSqZeroExt.sndHom_apply,
      LinearMap.fst_apply, counterexampleBElem, counterexampleAElem, neg_zero,
      gerstenhaberCounterexampleProj, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_inl]
  have h2 : (HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
        (gerstenhaberCounterexampleInl R) 1
        (gerstenhaberCounterexampleOneCocycle R)).gerstenhaberBracket
      (HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
        (gerstenhaberCounterexampleInl R) 0 (gerstenhaberCounterexampleZeroCocycle R)) = 0 := by
    rw [HochschildCochain.gerstenhaberBracket_one_zero]
    have hf0 : HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
        (gerstenhaberCounterexampleInl R) 0 (gerstenhaberCounterexampleZeroCocycle R) = 0 := by
      rw [gerstenhaberCounterexampleZeroCocycle, HochschildCochain.retractMap_constOfIsEmpty]
      simp [gerstenhaberCounterexampleProj]
    rw [hf0, HochschildCochain.zero_apply]
    have hg0 : HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
        (gerstenhaberCounterexampleInl R) 1 (gerstenhaberCounterexampleOneCocycle R) = 0 := by
      apply HochschildCochain.ext_apply
      intro a
      simp only [HochschildCochain.retractMap_apply, gerstenhaberCounterexampleOneCocycle,
        HochschildCochain.ofSubsingleton_apply, counterexampleDerivMap, LinearMap.coe_mk,
        AddHom.coe_mk, gerstenhaberCounterexampleInl, gerstenhaberCounterexampleProj,
        TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_inl, LinearMap.zero_apply, neg_zero,
        TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_inl]
      rfl
    rw [hg0, HochschildCochain.zero_apply, map_zero]
  rw [h1, h2] at h
  have hval := DFunLike.congr_fun h 0
  simp only [HochschildCochain.constOfIsEmpty_apply, HochschildCochain.zero_apply,
    counterexampleBElem] at hval
  have h10 := congrArg (fun x : GerstenhaberCounterexampleBase R ↦ x.snd.2) hval
  simp at h10

private lemma counterexample_cohomology_lhs :
    cohomologyRetractDegHom (gerstenhaberCounterexampleProj R) (gerstenhaberCounterexampleInl R)
        (gerstenhaberCounterexampleProj_comp_inl R) 0
        (gerstenhaberBracketOneZero
          (Submodule.Quotient.mk ⟨gerstenhaberCounterexampleOneCocycle R,
            hochschildCoboundaryDeg_gerstenhaberCounterexampleOneCocycle R⟩)
          (Submodule.Quotient.mk ⟨gerstenhaberCounterexampleZeroCocycle R,
            hochschildCoboundaryDeg_gerstenhaberCounterexampleZeroCocycle R⟩)) =
      Submodule.Quotient.mk
        ⟨HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
            (gerstenhaberCounterexampleInl R) 0
            ((gerstenhaberCounterexampleOneCocycle R).gerstenhaberBracket
              (gerstenhaberCounterexampleZeroCocycle R)),
          hochschildCoboundaryDeg_retractMap_eq_zero (gerstenhaberCounterexampleProj R)
            (gerstenhaberCounterexampleInl R) (gerstenhaberCounterexampleProj_comp_inl R)
            (hochschildCoboundaryDeg_gerstenhaberBracket_one_zero
              (hochschildCoboundaryDeg_gerstenhaberCounterexampleOneCocycle R)
              (hochschildCoboundaryDeg_gerstenhaberCounterexampleZeroCocycle R))⟩ := by
  rw [gerstenhaberBracketOneZero_mk, cohomologyRetractDegHom_mk]

private lemma counterexample_cohomology_rhs :
    gerstenhaberBracketOneZero
        (cohomologyRetractDegHom (gerstenhaberCounterexampleProj R)
          (gerstenhaberCounterexampleInl R) (gerstenhaberCounterexampleProj_comp_inl R) 1
          (Submodule.Quotient.mk ⟨gerstenhaberCounterexampleOneCocycle R,
            hochschildCoboundaryDeg_gerstenhaberCounterexampleOneCocycle R⟩))
        (cohomologyRetractDegHom (gerstenhaberCounterexampleProj R)
          (gerstenhaberCounterexampleInl R) (gerstenhaberCounterexampleProj_comp_inl R) 0
          (Submodule.Quotient.mk ⟨gerstenhaberCounterexampleZeroCocycle R,
            hochschildCoboundaryDeg_gerstenhaberCounterexampleZeroCocycle R⟩)) =
      Submodule.Quotient.mk
        ⟨(HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
            (gerstenhaberCounterexampleInl R) 1
            (gerstenhaberCounterexampleOneCocycle R)).gerstenhaberBracket
            (HochschildCochain.retractMap (gerstenhaberCounterexampleProj R)
              (gerstenhaberCounterexampleInl R) 0
              (gerstenhaberCounterexampleZeroCocycle R)),
          hochschildCoboundaryDeg_gerstenhaberBracket_one_zero
            (hochschildCoboundaryDeg_retractMap_eq_zero (gerstenhaberCounterexampleProj R)
              (gerstenhaberCounterexampleInl R) (gerstenhaberCounterexampleProj_comp_inl R)
              (hochschildCoboundaryDeg_gerstenhaberCounterexampleOneCocycle R))
            (hochschildCoboundaryDeg_retractMap_eq_zero (gerstenhaberCounterexampleProj R)
              (gerstenhaberCounterexampleInl R) (gerstenhaberCounterexampleProj_comp_inl R)
              (hochschildCoboundaryDeg_gerstenhaberCounterexampleZeroCocycle R))⟩ := by
  rw [cohomologyRetractDegHom_mk, cohomologyRetractDegHom_mk, gerstenhaberBracketOneZero_mk]

/-- **Gerstenhaber bracket non-preservation counterexample**: over every nontrivial commutative
ring `R`, the cohomology retraction `cohomologyRetractDegHom` along `(fstHom, inlAlgHom)` from
`GerstenhaberCounterexampleExt R` to `GerstenhaberCounterexampleBase R` fails to preserve the
`(1, 0)`-Gerstenhaber bracket on `HH¹ × HH⁰ → HH⁰`. -/
theorem cohomologyRetractDegHom_gerstenhaberBracketOneZero_ne [Nontrivial R] :
    let gClass : HochschildCohomologyDeg R (GerstenhaberCounterexampleExt R) 1 :=
      Submodule.Quotient.mk
        ⟨gerstenhaberCounterexampleOneCocycle R,
          hochschildCoboundaryDeg_gerstenhaberCounterexampleOneCocycle R⟩
    let fClass : HochschildCohomologyDeg R (GerstenhaberCounterexampleExt R) 0 :=
      Submodule.Quotient.mk
        ⟨gerstenhaberCounterexampleZeroCocycle R,
          hochschildCoboundaryDeg_gerstenhaberCounterexampleZeroCocycle R⟩
    cohomologyRetractDegHom (gerstenhaberCounterexampleProj R)
        (gerstenhaberCounterexampleInl R) (gerstenhaberCounterexampleProj_comp_inl R) 0
        (gerstenhaberBracketOneZero gClass fClass) ≠
      gerstenhaberBracketOneZero
        (cohomologyRetractDegHom (gerstenhaberCounterexampleProj R)
          (gerstenhaberCounterexampleInl R) (gerstenhaberCounterexampleProj_comp_inl R) 1 gClass)
        (cohomologyRetractDegHom (gerstenhaberCounterexampleProj R)
          (gerstenhaberCounterexampleInl R) (gerstenhaberCounterexampleProj_comp_inl R) 0
          fClass) := by
  intro gClass fClass h
  dsimp only [gClass, fClass] at h
  rw [counterexample_cohomology_lhs R, counterexample_cohomology_rhs R] at h
  exact retractMap_gerstenhaberBracket_ne_counterexample R
    (hochschildCohomologyDeg_zero_mk_inj _ _ h)

end Counterexample

end RingTheory
