/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Braid.GroupGarside
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Specialized Lawrence–Krammer Representation and $t = 0$ Zero-Set Dynamics

This module constructs the specialized Lawrence–Krammer representation of Artin's finite-strand
braid group `TauCeti.BraidGroup n` of dimension $\binom{n}{2}$ over any commutative
$\mathbb{Q}$-algebra `R` equipped with a unit `t : Rˣ`, verifies the Artin braid and commutation
relations together with explicit two-sided inverses, and develops the non-negative coordinatewise
zero-set dynamics at the specialization $t = 0$ used to prove faithfulness in
`PaperLib.GroupTheory.Braid.LawrenceKrammer`.

## Main definitions

- `PaperLib.BraidGroup.LawrenceKrammerIndex`: the finite index type of strictly increasing pairs
  $(i, j)$ in `Fin n`, of cardinality $\binom{n}{2}$.
- `PaperLib.BraidGroup.lawrenceKrammerGen`, `PaperLib.BraidGroup.lawrenceKrammerInv`: the
  specialized Lawrence–Krammer generator endomorphisms $L_k(t)$ and their two-sided inverses
  $L_k^{-1}(t)$ on `LawrenceKrammerIndex n → R`.
- `PaperLib.BraidGroup.lawrenceKrammerMatrix`, `PaperLib.BraidGroup.lawrenceKrammerGL`,
  `PaperLib.BraidGroup.lawrenceKrammerRep`: the resulting matrix representation
  `TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (LawrenceKrammerIndex n) R`.
- `PaperLib.BraidGroup.zeroSetStep`, `PaperLib.BraidGroup.IsTransitiveIndexSet`: the monotone
  Boolean operator tracking zero coordinates under $L_k(0)$ and transitivity of ordered pair sets.

## Main results

- `PaperLib.BraidGroup.lawrenceKrammerGen_comp_inv`,
  `PaperLib.BraidGroup.lawrenceKrammerInv_comp_gen`,
  `PaperLib.BraidGroup.lawrenceKrammerGen_comm`,
  `PaperLib.BraidGroup.lawrenceKrammerGen_braid`,
  `PaperLib.BraidGroup.lawrenceKrammerRep_sigma`: invertibility and Artin braid relations.
- `PaperLib.BraidGroup.zeroSetStep_transitive`,
  `PaperLib.BraidGroup.lawrenceKrammerZero_nonneg`,
  `PaperLib.BraidGroup.lawrenceKrammerZero_eq_zero_iff`: transitivity preservation and exact
  non-negative zero-set tracking at $t = 0$.
- `PaperLib.BraidGroup.map_lawrenceKrammerMatrix`: base-change naturality of the generator
  matrices under `ℚ`-algebra ring homomorphisms.

## References

- R. J. Lawrence, "Homological representations of the Hecke algebra", *Comm. Math. Phys.* **135**
  (1990), no. 1, 141–191 (DOI: `10.1007/BF02097660`).
- S. J. Bigelow, "Braid groups are linear", *J. Amer. Math. Soc.* **14** (2001), no. 2, 471–486,
  Theorem 1.1 (DOI: `10.1090/s0894-0347-00-00361-1`).
- D. Krammer, "Braid groups are linear", *Ann. of Math.* (2) **155** (2002), no. 1, 131–163,
  Theorem 6.1 (DOI: `10.2307/3062152`).
- C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics **247**, Springer, 2008,
  Chapter 3 (DOI: `10.1007/978-0-387-68548-9`).
-/

public section

namespace PaperLib

namespace BraidGroup

open TauCeti TauCeti.BraidGroup

/-! ### 1. Ordered Pair Index Type -/

/-- The finite index type of strictly increasing pairs `(i, j)` in `Fin n`. -/
@[ext]
structure LawrenceKrammerIndex (n : ℕ) where
  /-- First (smaller) strand index. -/
  fst : Fin n
  /-- Second (larger) strand index. -/
  snd : Fin n
  /-- Strict ordering `fst < snd`. -/
  lt : fst < snd
  deriving DecidableEq

/-- Equivalence between `LawrenceKrammerIndex n` and the subtype `{p : Fin n × Fin n // p.1 < p.2}`.
-/
def lawrenceKrammerIndexEquivSubtype (n : ℕ) :
    LawrenceKrammerIndex n ≃ {p : Fin n × Fin n // p.1 < p.2} where
  toFun p := ⟨(p.fst, p.snd), p.lt⟩
  invFun p := ⟨p.val.1, p.val.2, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeLawrenceKrammerIndex (n : ℕ) : Fintype (LawrenceKrammerIndex n) :=
  Fintype.ofEquiv _ (lawrenceKrammerIndexEquivSubtype n).symm

/-- Strict inequality `strand k < strandSucc k` for any Artin generator index `k : Fin (n - 1)`. -/
theorem strand_lt_strandSucc {n : ℕ} (k : Fin (n - 1)) : strand k < strandSucc k := by
  rw [Fin.lt_def, val_strand, val_strandSucc]
  omega

/-- Adjacent ordered pair `(k, k + 1)` in `LawrenceKrammerIndex n` for `k : Fin (n - 1)`. -/
def adjPair {n : ℕ} (k : Fin (n - 1)) : LawrenceKrammerIndex n :=
  ⟨strand k, strandSucc k, strand_lt_strandSucc k⟩

/-- First coordinate of `adjPair k` is `strand k`. -/
@[simp] theorem adjPair_fst {n : ℕ} (k : Fin (n - 1)) : (adjPair k).fst = strand k := by
  dsimp [adjPair]

/-- Second coordinate of `adjPair k` is `strandSucc k`. -/
@[simp] theorem adjPair_snd {n : ℕ} (k : Fin (n - 1)) : (adjPair k).snd = strandSucc k := by
  dsimp [adjPair]

/-! ### 2. Specialized Lawrence–Krammer Generator Endomorphisms -/

section GeneratorEndomorphisms

/-- Standard basis vector `e_p` in `LawrenceKrammerIndex n → R`. -/
private noncomputable def basisVec (R : Type*) [CommRing R] {n : ℕ}
    (p : LawrenceKrammerIndex n) : LawrenceKrammerIndex n → R :=
  Pi.single p (1 : R)

/-- Action of the specialized Lawrence–Krammer generator $L_k(t)$ on a basis vector $e_p$. -/
private noncomputable def lkGenOnBasis (R : Type*) [CommRing R] [Algebra ℚ R] (t : R) {n : ℕ}
    (k : Fin (n - 1)) (p : LawrenceKrammerIndex n) : LawrenceKrammerIndex n → R :=
  let half : R := algebraMap ℚ R (1 / 2 : ℚ)
  let ek := basisVec R (adjPair k)
  if p.fst = strand k ∧ p.snd = strandSucc k then
    t • ek
  else if h2 : p.fst < strand k ∧ p.snd = strand k then
    half • basisVec R ⟨p.fst, strand k, h2.1⟩ +
      half • basisVec R ⟨p.fst, strandSucc k, lt_trans h2.1 (strand_lt_strandSucc k)⟩
  else if h3 : p.fst < strand k ∧ p.snd = strandSucc k then
    basisVec R ⟨p.fst, strand k, h3.1⟩ - t • ek
  else if h4 : p.fst = strand k ∧ strandSucc k < p.snd then
    basisVec R ⟨strandSucc k, p.snd, h4.2⟩ - t • ek
  else if h5 : p.fst = strandSucc k ∧ strandSucc k < p.snd then
    half • basisVec R ⟨strand k, p.snd, lt_trans (strand_lt_strandSucc k) h5.2⟩ +
      half • basisVec R ⟨strandSucc k, p.snd, h5.2⟩
  else if p.fst < strand k ∧ strandSucc k < p.snd then
    basisVec R p + t • ek
  else
    basisVec R p

/-- Action of the inverse specialized Lawrence–Krammer generator $L_k^{-1}(t)$ on a basis vector
$e_p$. -/
private noncomputable def lkInvOnBasis (R : Type*) [CommRing R] (tinv : R) {n : ℕ}
    (k : Fin (n - 1)) (p : LawrenceKrammerIndex n) : LawrenceKrammerIndex n → R :=
  let ek := basisVec R (adjPair k)
  if p.fst = strand k ∧ p.snd = strandSucc k then
    tinv • ek
  else if h2 : p.fst < strand k ∧ p.snd = strand k then
    basisVec R ⟨p.fst, strandSucc k, lt_trans h2.1 (strand_lt_strandSucc k)⟩ + ek
  else if h3 : p.fst < strand k ∧ p.snd = strandSucc k then
    (2 : R) • basisVec R ⟨p.fst, strand k, h3.1⟩ -
      basisVec R ⟨p.fst, strandSucc k, lt_trans h3.1 (strand_lt_strandSucc k)⟩ - ek
  else if h4 : p.fst = strand k ∧ strandSucc k < p.snd then
    (2 : R) • basisVec R ⟨strandSucc k, p.snd, h4.2⟩ -
      basisVec R ⟨strand k, p.snd, lt_trans (strand_lt_strandSucc k) h4.2⟩ - ek
  else if h5 : p.fst = strandSucc k ∧ strandSucc k < p.snd then
    basisVec R ⟨strand k, p.snd, lt_trans (strand_lt_strandSucc k) h5.2⟩ + ek
  else if p.fst < strand k ∧ strandSucc k < p.snd then
    basisVec R p - ek
  else
    basisVec R p

private theorem two_mul_half (R : Type*) [CommRing R] [Algebra ℚ R] :
    (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
  have h : algebraMap ℚ R (2 : ℚ) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
    rw [← map_mul]; norm_num
  rwa [map_ofNat] at h

private theorem half_mul_two (R : Type*) [CommRing R] [Algebra ℚ R] :
    algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
  rw [mul_comm]; exact two_mul_half R

private theorem half_add_half (R : Type*) [CommRing R] [Algebra ℚ R] :
    algebraMap ℚ R (1 / 2 : ℚ) + algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
  rw [← map_add]; norm_num

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The specialized Lawrence–Krammer generator endomorphism $L_k(t)$ on
`LawrenceKrammerIndex n → R`. -/
noncomputable def lawrenceKrammerGen (t : R) {n : ℕ} (k : Fin (n - 1)) :
    (LawrenceKrammerIndex n → R) →ₗ[R] (LawrenceKrammerIndex n → R) :=
  (Pi.basisFun R (LawrenceKrammerIndex n)).constr R (lkGenOnBasis R t k)

/-- The inverse specialized Lawrence–Krammer generator endomorphism $L_k^{-1}(t)$ on
`LawrenceKrammerIndex n → R`. -/
noncomputable def lawrenceKrammerInv (tinv : R) {n : ℕ} (k : Fin (n - 1)) :
    (LawrenceKrammerIndex n → R) →ₗ[R] (LawrenceKrammerIndex n → R) :=
  (Pi.basisFun R (LawrenceKrammerIndex n)).constr R (lkInvOnBasis R tinv k)

private theorem lawrenceKrammerGen_basisVec (t : R) {n : ℕ} (k : Fin (n - 1))
    (p : LawrenceKrammerIndex n) :
    lawrenceKrammerGen t k (basisVec R p) = lkGenOnBasis R t k p := by
  unfold lawrenceKrammerGen basisVec
  have h : Pi.single p (1 : R) = Pi.basisFun R (LawrenceKrammerIndex n) p := by
    simp [Pi.basisFun_apply]
  rw [h, Module.Basis.constr_basis]

omit [Algebra ℚ R] in
private theorem lawrenceKrammerInv_basisVec (tinv : R) {n : ℕ} (k : Fin (n - 1))
    (p : LawrenceKrammerIndex n) :
    lawrenceKrammerInv tinv k (basisVec R p) = lkInvOnBasis R tinv k p := by
  unfold lawrenceKrammerInv basisVec
  have h : Pi.single p (1 : R) = Pi.basisFun R (LawrenceKrammerIndex n) p := by
    simp [Pi.basisFun_apply]
  rw [h, Module.Basis.constr_basis]

private theorem lkGen_adj (t : R) {n : ℕ} (k : Fin (n - 1)) :
    lawrenceKrammerGen t k (basisVec R (adjPair k)) = t • basisVec R (adjPair k) := by
  rw [lawrenceKrammerGen_basisVec, lkGenOnBasis]
  simp

private theorem lkGen_lt_eq (t : R) {n : ℕ} (k : Fin (n - 1)) {i : Fin n} (hi : i < strand k) :
    lawrenceKrammerGen t k (basisVec R ⟨i, strand k, hi⟩) =
      algebraMap ℚ R (1 / 2 : ℚ) • basisVec R ⟨i, strand k, hi⟩ +
      algebraMap ℚ R (1 / 2 : ℚ) •
        basisVec R ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩ := by
  rw [lawrenceKrammerGen_basisVec, lkGenOnBasis]
  have hne : i ≠ strand k := ne_of_lt hi
  simp [hne, hi]

private theorem lkGen_lt_succ (t : R) {n : ℕ} (k : Fin (n - 1)) {i : Fin n} (hi : i < strand k) :
    lawrenceKrammerGen t k
        (basisVec R ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩) =
      basisVec R ⟨i, strand k, hi⟩ - t • basisVec R (adjPair k) := by
  rw [lawrenceKrammerGen_basisVec, lkGenOnBasis]
  have hne : i ≠ strand k := ne_of_lt hi
  have hne2 : strandSucc k ≠ strand k := ne_of_gt (strand_lt_strandSucc k)
  simp [hne, hne2, hi]

private theorem lkGen_eq_gt (t : R) {n : ℕ} (k : Fin (n - 1)) {j : Fin n}
    (hj : strandSucc k < j) :
    lawrenceKrammerGen t k
        (basisVec R ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩) =
      basisVec R ⟨strandSucc k, j, hj⟩ - t • basisVec R (adjPair k) := by
  rw [lawrenceKrammerGen_basisVec, lkGenOnBasis]
  have hne : j ≠ strandSucc k := ne_of_gt hj
  simp [hne, hj]

private theorem lkGen_succ_gt (t : R) {n : ℕ} (k : Fin (n - 1)) {j : Fin n}
    (hj : strandSucc k < j) :
    lawrenceKrammerGen t k (basisVec R ⟨strandSucc k, j, hj⟩) =
      algebraMap ℚ R (1 / 2 : ℚ) •
        basisVec R ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩ +
      algebraMap ℚ R (1 / 2 : ℚ) • basisVec R ⟨strandSucc k, j, hj⟩ := by
  rw [lawrenceKrammerGen_basisVec, lkGenOnBasis]
  have hne : strandSucc k ≠ strand k := ne_of_gt (strand_lt_strandSucc k)
  have hnl : ¬ strandSucc k < strand k := not_lt.mpr (le_of_lt (strand_lt_strandSucc k))
  simp [hne, hnl, hj]

private theorem lkGen_cross (t : R) {n : ℕ} (k : Fin (n - 1)) (p : LawrenceKrammerIndex n)
    (hi : p.fst < strand k) (hj : strandSucc k < p.snd) :
    lawrenceKrammerGen t k (basisVec R p) = basisVec R p + t • basisVec R (adjPair k) := by
  rw [lawrenceKrammerGen_basisVec, lkGenOnBasis]
  have h1 : p.fst ≠ strand k := ne_of_lt hi
  have h2 : p.snd ≠ strand k := ne_of_gt (lt_trans (strand_lt_strandSucc k) hj)
  have h3 : p.snd ≠ strandSucc k := ne_of_gt hj
  have h4 : p.fst ≠ strandSucc k := ne_of_lt (lt_trans hi (strand_lt_strandSucc k))
  simp [h1, h2, h3, h4, hi, hj]

private theorem lkGen_disjoint (t : R) {n : ℕ} (k : Fin (n - 1)) (p : LawrenceKrammerIndex n)
    (hdisj : p.snd < strand k ∨ strandSucc k < p.fst) :
    lawrenceKrammerGen t k (basisVec R p) = basisVec R p := by
  rw [lawrenceKrammerGen_basisVec, lkGenOnBasis]
  rcases hdisj with hlt | hgt
  · have h1 : p.fst ≠ strand k := ne_of_lt (lt_trans p.lt hlt)
    have h2 : p.snd ≠ strand k := ne_of_lt hlt
    have h3 : p.snd ≠ strandSucc k := ne_of_lt (lt_trans hlt (strand_lt_strandSucc k))
    have h4 : p.fst ≠ strandSucc k :=
      ne_of_lt (lt_trans (lt_trans p.lt hlt) (strand_lt_strandSucc k))
    have h5 : ¬ strandSucc k < p.snd :=
      not_lt.mpr (le_of_lt (lt_trans hlt (strand_lt_strandSucc k)))
    simp [h1, h2, h3, h4, h5]
  · have h1 : p.fst ≠ strand k := ne_of_gt (lt_trans (strand_lt_strandSucc k) hgt)
    have h2 : ¬ p.fst < strand k := not_lt.mpr (le_of_lt (lt_trans (strand_lt_strandSucc k) hgt))
    have h3 : p.fst ≠ strandSucc k := ne_of_gt hgt
    simp [h1, h2, h3]

omit [Algebra ℚ R] in
private theorem lkInv_adj (tinv : R) {n : ℕ} (k : Fin (n - 1)) :
    lawrenceKrammerInv tinv k (basisVec R (adjPair k)) = tinv • basisVec R (adjPair k) := by
  rw [lawrenceKrammerInv_basisVec, lkInvOnBasis]
  simp

omit [Algebra ℚ R] in
private theorem lkInv_lt_eq (tinv : R) {n : ℕ} (k : Fin (n - 1)) {i : Fin n} (hi : i < strand k) :
    lawrenceKrammerInv tinv k (basisVec R ⟨i, strand k, hi⟩) =
      basisVec R ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩ +
      basisVec R (adjPair k) := by
  rw [lawrenceKrammerInv_basisVec, lkInvOnBasis]
  simp [ne_of_lt hi, hi]

omit [Algebra ℚ R] in
private theorem lkInv_lt_succ (tinv : R) {n : ℕ} (k : Fin (n - 1)) {i : Fin n}
    (hi : i < strand k) :
    lawrenceKrammerInv tinv k
        (basisVec R ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩) =
      (2 : R) • basisVec R ⟨i, strand k, hi⟩ -
      basisVec R ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩ -
      basisVec R (adjPair k) := by
  rw [lawrenceKrammerInv_basisVec, lkInvOnBasis]
  simp [ne_of_lt hi, ne_of_gt (strand_lt_strandSucc k), hi]

omit [Algebra ℚ R] in
private theorem lkInv_eq_gt (tinv : R) {n : ℕ} (k : Fin (n - 1)) {j : Fin n}
    (hj : strandSucc k < j) :
    lawrenceKrammerInv tinv k
        (basisVec R ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩) =
      (2 : R) • basisVec R ⟨strandSucc k, j, hj⟩ -
      basisVec R ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩ -
      basisVec R (adjPair k) := by
  rw [lawrenceKrammerInv_basisVec, lkInvOnBasis]
  simp [ne_of_gt hj, hj]

omit [Algebra ℚ R] in
private theorem lkInv_succ_gt (tinv : R) {n : ℕ} (k : Fin (n - 1)) {j : Fin n}
    (hj : strandSucc k < j) :
    lawrenceKrammerInv tinv k (basisVec R ⟨strandSucc k, j, hj⟩) =
      basisVec R ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩ +
      basisVec R (adjPair k) := by
  rw [lawrenceKrammerInv_basisVec, lkInvOnBasis]
  have hnl : ¬ strandSucc k < strand k := not_lt.mpr (le_of_lt (strand_lt_strandSucc k))
  simp [ne_of_gt (strand_lt_strandSucc k), hnl, hj]

omit [Algebra ℚ R] in
private theorem lkInv_cross (tinv : R) {n : ℕ} (k : Fin (n - 1)) (p : LawrenceKrammerIndex n)
    (hi : p.fst < strand k) (hj : strandSucc k < p.snd) :
    lawrenceKrammerInv tinv k (basisVec R p) = basisVec R p - basisVec R (adjPair k) := by
  rw [lawrenceKrammerInv_basisVec, lkInvOnBasis]
  have h1 : p.fst ≠ strand k := ne_of_lt hi
  have h2 : p.snd ≠ strand k := ne_of_gt (lt_trans (strand_lt_strandSucc k) hj)
  have h3 : p.snd ≠ strandSucc k := ne_of_gt hj
  have h4 : p.fst ≠ strandSucc k := ne_of_lt (lt_trans hi (strand_lt_strandSucc k))
  simp [h1, h2, h3, h4, hi, hj]

omit [Algebra ℚ R] in
private theorem lkInv_disjoint (tinv : R) {n : ℕ} (k : Fin (n - 1)) (p : LawrenceKrammerIndex n)
    (hdisj : p.snd < strand k ∨ strandSucc k < p.fst) :
    lawrenceKrammerInv tinv k (basisVec R p) = basisVec R p := by
  rw [lawrenceKrammerInv_basisVec, lkInvOnBasis]
  rcases hdisj with hlt | hgt
  · have h1 : p.fst ≠ strand k := ne_of_lt (lt_trans p.lt hlt)
    have h2 : p.snd ≠ strand k := ne_of_lt hlt
    have h3 : p.snd ≠ strandSucc k := ne_of_lt (lt_trans hlt (strand_lt_strandSucc k))
    have h4 : p.fst ≠ strandSucc k :=
      ne_of_lt (lt_trans (lt_trans p.lt hlt) (strand_lt_strandSucc k))
    have h5 : ¬ strandSucc k < p.snd :=
      not_lt.mpr (le_of_lt (lt_trans hlt (strand_lt_strandSucc k)))
    simp [h1, h2, h3, h4, h5]
  · have h1 : p.fst ≠ strand k := ne_of_gt (lt_trans (strand_lt_strandSucc k) hgt)
    have h2 : ¬ p.fst < strand k := not_lt.mpr (le_of_lt (lt_trans (strand_lt_strandSucc k) hgt))
    have h3 : p.fst ≠ strandSucc k := ne_of_gt hgt
    simp [h1, h2, h3]

/-- Case-split helper for the relative position of `p : LawrenceKrammerIndex n` against
`{strand k, strandSucc k}`. -/
theorem index_cases_single {n : ℕ} (k : Fin (n - 1)) (p : LawrenceKrammerIndex n) :
    p = adjPair k ∨
    (∃ (i : Fin n) (hi : i < strand k), p = ⟨i, strand k, hi⟩) ∨
    (∃ (i : Fin n) (hi : i < strand k),
      p = ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩) ∨
    (∃ (j : Fin n) (hj : strandSucc k < j),
      p = ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩) ∨
    (∃ (j : Fin n) (hj : strandSucc k < j), p = ⟨strandSucc k, j, hj⟩) ∨
    (p.fst < strand k ∧ strandSucc k < p.snd) ∨
    (p.snd < strand k ∨ strandSucc k < p.fst) := by
  rcases p with ⟨i, j, hij⟩
  have hlt : i.val < j.val := hij
  by_cases hi1 : i.val = k.val
  · have hia : i = strand k := Fin.ext (hi1.trans (val_strand k).symm)
    by_cases hj1 : j.val = k.val + 1
    · left
      exact LawrenceKrammerIndex.ext (hia.trans (adjPair_fst k).symm)
        ((Fin.ext (hj1.trans (val_strandSucc k).symm)).trans (adjPair_snd k).symm)
    · right; right; right; left
      refine ⟨j, ?_, LawrenceKrammerIndex.ext hia rfl⟩
      rw [Fin.lt_def, val_strandSucc]; omega
  · by_cases hi2 : i.val < k.val
    · have hi : i < strand k := by rw [Fin.lt_def, val_strand]; exact hi2
      by_cases hj1 : j.val = k.val
      · right; left
        exact ⟨i, hi, LawrenceKrammerIndex.ext rfl (Fin.ext (hj1.trans (val_strand k).symm))⟩
      · by_cases hj2 : j.val = k.val + 1
        · right; right; left
          exact ⟨i, hi, LawrenceKrammerIndex.ext rfl (Fin.ext (hj2.trans (val_strandSucc k).symm))⟩
        · by_cases hj3 : j.val < k.val
          · right; right; right; right; right; right; left
            rw [Fin.lt_def, val_strand]; exact hj3
          · right; right; right; right; right; left
            refine ⟨hi, ?_⟩
            dsimp only; rw [Fin.lt_def, val_strandSucc]; omega
    · by_cases hi3 : i.val = k.val + 1
      · right; right; right; right; left
        refine ⟨j, ?_, LawrenceKrammerIndex.ext (Fin.ext (hi3.trans (val_strandSucc k).symm)) rfl⟩
        rw [Fin.lt_def, val_strandSucc]; omega
      · right; right; right; right; right; right; right
        dsimp only; rw [Fin.lt_def, val_strandSucc]; omega

/-- `lawrenceKrammerGen t k` and `lawrenceKrammerInv tinv k` compose to the identity on the right
when `t * tinv = 1`. -/
theorem lawrenceKrammerGen_comp_inv {t tinv : R} (ht : t * tinv = 1) {n : ℕ} (k : Fin (n - 1)) :
    (lawrenceKrammerGen t k).comp (lawrenceKrammerInv tinv k) = LinearMap.id := by
  apply (Pi.basisFun R (LawrenceKrammerIndex n)).ext
  intro p
  have hbv : (Pi.basisFun R (LawrenceKrammerIndex n)) p = basisVec R p := by
    simp [basisVec, Pi.basisFun_apply]
  rw [LinearMap.comp_apply, LinearMap.id_apply, hbv]
  have h2h : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := two_mul_half R
  rcases index_cases_single k p with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ |
      ⟨j, hj, rfl⟩ | ⟨hi, hj⟩ | hdisj
  · rw [lkInv_adj, map_smul, lkGen_adj, smul_smul, mul_comm, ht, one_smul]
  · rw [lkInv_lt_eq tinv k hi, map_add, lkGen_lt_succ t k hi, lkGen_adj]
    abel
  · rw [lkInv_lt_succ tinv k hi]
    simp only [map_sub, map_smul, lkGen_lt_eq t k hi, lkGen_lt_succ t k hi, lkGen_adj]
    ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination
      (basisVec R ⟨i, strand k, hi⟩ q +
        basisVec R ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩ q) * h2h
  · rw [lkInv_eq_gt tinv k hj]
    simp only [map_sub, map_smul, lkGen_succ_gt t k hj, lkGen_eq_gt t k hj, lkGen_adj]
    ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination
      (basisVec R ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩ q +
        basisVec R ⟨strandSucc k, j, hj⟩ q) * h2h
  · rw [lkInv_succ_gt tinv k hj, map_add, lkGen_eq_gt t k hj, lkGen_adj]
    abel
  · rw [lkInv_cross _ _ _ hi hj, map_sub, lkGen_cross _ _ _ hi hj, lkGen_adj]
    abel
  · rw [lkInv_disjoint _ _ _ hdisj, lkGen_disjoint _ _ _ hdisj]

/-- `lawrenceKrammerInv tinv k` and `lawrenceKrammerGen t k` compose to the identity on the left
when `tinv * t = 1`. -/
theorem lawrenceKrammerInv_comp_gen {t tinv : R} (ht : tinv * t = 1) {n : ℕ} (k : Fin (n - 1)) :
    (lawrenceKrammerInv tinv k).comp (lawrenceKrammerGen t k) = LinearMap.id := by
  apply (Pi.basisFun R (LawrenceKrammerIndex n)).ext
  intro p
  have hbv : (Pi.basisFun R (LawrenceKrammerIndex n)) p = basisVec R p := by
    simp [basisVec, Pi.basisFun_apply]
  rw [LinearMap.comp_apply, LinearMap.id_apply, hbv]
  have hh2 : algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := half_mul_two R
  rcases index_cases_single k p with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ |
      ⟨j, hj, rfl⟩ | ⟨hi, hj⟩ | hdisj
  · rw [lkGen_adj, map_smul, lkInv_adj, smul_smul, mul_comm, ht, one_smul]
  · rw [lkGen_lt_eq t k hi, map_add, map_smul, map_smul, lkInv_lt_eq tinv k hi,
      lkInv_lt_succ tinv k hi]
    ext q
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (basisVec R ⟨i, strand k, hi⟩ q) * hh2
  · rw [lkGen_lt_succ t k hi, map_sub, map_smul, lkInv_lt_eq tinv k hi, lkInv_adj, smul_smul,
      mul_comm, ht, one_smul]
    abel
  · rw [lkGen_eq_gt t k hj, map_sub, map_smul, lkInv_succ_gt tinv k hj, lkInv_adj, smul_smul,
      mul_comm, ht, one_smul]
    abel
  · rw [lkGen_succ_gt t k hj, map_add, map_smul, map_smul, lkInv_eq_gt tinv k hj,
      lkInv_succ_gt tinv k hj]
    ext q
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (basisVec R ⟨strandSucc k, j, hj⟩ q) * hh2
  · rw [lkGen_cross _ _ _ hi hj, map_add, map_smul, lkInv_cross _ _ _ hi hj, lkInv_adj,
      smul_smul, mul_comm, ht, one_smul]
    abel
  · rw [lkGen_disjoint _ _ _ hdisj, lkInv_disjoint _ _ _ hdisj]

/-- If `x` is neither `strand l`, nor `strandSucc l`, nor strictly less than `strand l`, then
`strandSucc l < x`. -/
theorem strandSucc_lt_of_ne {n : ℕ} (l : Fin (n - 1)) {x : Fin n}
    (h1 : x ≠ strand l) (h2 : x ≠ strandSucc l) (h3 : ¬ x < strand l) :
    strandSucc l < x := by
  rw [Fin.lt_def, val_strandSucc]
  have h1' : x.val ≠ l.val := fun h ↦ h1 (Fin.ext (h.trans (val_strand l).symm))
  have h2' : x.val ≠ l.val + 1 := fun h ↦ h2 (Fin.ext (h.trans (val_strandSucc l).symm))
  have h3' : ¬ x.val < l.val := by rwa [Fin.lt_def, val_strand] at h3
  omega

private theorem lkGen_comm_of_add_two_le (t : R) {n : ℕ} {k l : Fin (n - 1)}
    (hkl : k.val + 2 ≤ l.val) :
    (lawrenceKrammerGen t k).comp (lawrenceKrammerGen t l) =
      (lawrenceKrammerGen t l).comp (lawrenceKrammerGen t k) := by
  have hksl : strandSucc k < strand l := by
    rw [Fin.lt_def, val_strandSucc, val_strand]; omega
  have hkl_lt : strand k < strand l := lt_trans (strand_lt_strandSucc k) hksl
  have hkl_succ : strandSucc k < strandSucc l := lt_trans hksl (strand_lt_strandSucc l)
  have h_ek_l : lawrenceKrammerGen t l (basisVec R (adjPair k)) = basisVec R (adjPair k) :=
    lkGen_disjoint t l (adjPair k) (Or.inl hksl)
  have h_el_k : lawrenceKrammerGen t k (basisVec R (adjPair l)) = basisVec R (adjPair l) :=
    lkGen_disjoint t k (adjPair l) (Or.inr hksl)
  apply (Pi.basisFun R (LawrenceKrammerIndex n)).ext
  intro p
  have hbv : (Pi.basisFun R (LawrenceKrammerIndex n)) p = basisVec R p := by
    simp [basisVec, Pi.basisFun_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hbv]
  rcases index_cases_single k p with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ |
      ⟨j, hj, rfl⟩ | ⟨hi, hj⟩ | hdisj
  · rw [lkGen_adj, h_ek_l, map_smul, h_ek_l, lkGen_adj]
  · rw [lkGen_disjoint t l _ (Or.inl hkl_lt), lkGen_lt_eq t k hi, map_add, map_smul, map_smul,
      lkGen_disjoint t l _ (Or.inl hkl_lt), lkGen_disjoint t l _ (Or.inl hksl)]
  · rw [lkGen_disjoint t l _ (Or.inl hksl), lkGen_lt_succ t k hi, map_sub, map_smul,
      lkGen_disjoint t l _ (Or.inl hkl_lt), h_ek_l]
  · by_cases hj1 : j = strand l
    · subst hj1
      rw [lkGen_eq_gt t k hj, lkGen_lt_eq t l hkl_lt]
      simp only [map_add, map_sub, map_smul]
      rw [lkGen_eq_gt t k hksl, lkGen_eq_gt t k hkl_succ, lkGen_lt_eq t l hksl, h_ek_l]
      have hhh := half_add_half R
      ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(t * basisVec R (adjPair k) q) * hhh
    · by_cases hj2 : j = strandSucc l
      · subst hj2
        rw [lkGen_eq_gt t k hj, lkGen_lt_succ t l hkl_lt]
        simp only [map_sub, map_smul]
        rw [lkGen_eq_gt t k hksl, h_el_k, lkGen_lt_succ t l hksl, h_ek_l]
        abel
      · by_cases hj3 : j < strand l
        · rw [lkGen_disjoint t l _ (Or.inl hj3), lkGen_eq_gt t k hj, map_sub, map_smul,
            lkGen_disjoint t l _ (Or.inl hj3), h_ek_l]
        · have hj4 : strandSucc l < j := strandSucc_lt_of_ne l hj1 hj2 hj3
          rw [lkGen_cross t l _ hkl_lt hj4, lkGen_eq_gt t k hj]
          simp only [map_add, map_sub, map_smul]
          rw [lkGen_eq_gt t k hj, h_el_k, lkGen_cross t l _ hksl hj4, h_ek_l]
          abel
  · by_cases hj1 : j = strand l
    · subst hj1
      rw [lkGen_succ_gt t k hj, lkGen_lt_eq t l hksl]
      simp only [map_add, map_smul]
      rw [lkGen_succ_gt t k hksl, lkGen_succ_gt t k hkl_succ,
        lkGen_lt_eq t l hkl_lt, lkGen_lt_eq t l hksl]
      ext q; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · by_cases hj2 : j = strandSucc l
      · subst hj2
        rw [lkGen_succ_gt t k hj, lkGen_lt_succ t l hksl]
        simp only [map_add, map_sub, map_smul]
        rw [lkGen_succ_gt t k hksl, h_el_k, lkGen_lt_succ t l hkl_lt, lkGen_lt_succ t l hksl]
        have hhh := half_add_half R
        ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (t * basisVec R (adjPair l) q) * hhh
      · by_cases hj3 : j < strand l
        · rw [lkGen_disjoint t l _ (Or.inl hj3), lkGen_succ_gt t k hj, map_add, map_smul,
            map_smul, lkGen_disjoint t l _ (Or.inl hj3), lkGen_disjoint t l _ (Or.inl hj3)]
        · have hj4 : strandSucc l < j := strandSucc_lt_of_ne l hj1 hj2 hj3
          rw [lkGen_cross t l _ hksl hj4, lkGen_succ_gt t k hj]
          simp only [map_add, map_smul]
          rw [lkGen_succ_gt t k hj, h_el_k, lkGen_cross t l _ hkl_lt hj4,
            lkGen_cross t l _ hksl hj4]
          have hhh := half_add_half R
          ext q; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination -(t * basisVec R (adjPair l) q) * hhh
  · have hil : p.fst < strand l := lt_trans hi hkl_lt
    by_cases hj1 : p.snd = strand l
    · have hp : p = ⟨p.fst, strand l, hil⟩ := LawrenceKrammerIndex.ext rfl hj1
      rw [hp, lkGen_lt_eq t l hil, lkGen_cross t k ⟨p.fst, strand l, hil⟩ hi hksl]
      simp only [map_add, map_smul]
      rw [lkGen_cross t k ⟨p.fst, strand l, hil⟩ hi hksl,
        lkGen_cross t k ⟨p.fst, strandSucc l, lt_trans hil (strand_lt_strandSucc l)⟩ hi hkl_succ,
        lkGen_lt_eq t l hil, h_ek_l]
      have hhh := half_add_half R
      ext q; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (t * basisVec R (adjPair k) q) * hhh
    · by_cases hj2 : p.snd = strandSucc l
      · have hp : p = ⟨p.fst, strandSucc l, lt_trans hil (strand_lt_strandSucc l)⟩ :=
          LawrenceKrammerIndex.ext rfl hj2
        rw [hp, lkGen_lt_succ t l hil,
          lkGen_cross t k ⟨p.fst, strandSucc l, lt_trans hil (strand_lt_strandSucc l)⟩ hi hkl_succ]
        simp only [map_add, map_sub, map_smul]
        rw [lkGen_cross t k ⟨p.fst, strand l, hil⟩ hi hksl, h_el_k, lkGen_lt_succ t l hil, h_ek_l]
        abel
      · by_cases hj3 : p.snd < strand l
        · rw [lkGen_disjoint t l _ (Or.inl hj3), lkGen_cross t k _ hi hj, map_add, map_smul,
            lkGen_disjoint t l _ (Or.inl hj3), h_ek_l]
        · have hj4 : strandSucc l < p.snd := strandSucc_lt_of_ne l hj1 hj2 hj3
          rw [lkGen_cross t l _ hil hj4, lkGen_cross t k _ hi hj]
          simp only [map_add, map_smul]
          rw [lkGen_cross t k _ hi hj, h_el_k, lkGen_cross t l _ hil hj4, h_ek_l]
          abel
  · rcases hdisj with hlt | hgt
    · have hl : p.snd < strand l := lt_trans hlt hkl_lt
      rw [lkGen_disjoint t k _ (Or.inl hlt), lkGen_disjoint t l _ (Or.inl hl),
        lkGen_disjoint t k _ (Or.inl hlt)]
    · rcases index_cases_single l p with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ |
          ⟨j, hj, rfl⟩ | ⟨hi, hj⟩ | hdisj_l
      · rw [lkGen_adj, lkGen_disjoint t k _ (Or.inr hgt), map_smul, h_el_k, lkGen_adj]
      · dsimp only at hgt
        rw [lkGen_lt_eq t l hi, lkGen_disjoint t k _ (Or.inr hgt)]
        simp only [map_add, map_smul]
        rw [lkGen_disjoint t k _ (Or.inr hgt), lkGen_disjoint t k _ (Or.inr hgt),
          lkGen_lt_eq t l hi]
      · dsimp only at hgt
        rw [lkGen_lt_succ t l hi, lkGen_disjoint t k _ (Or.inr hgt)]
        simp only [map_sub, map_smul]
        rw [lkGen_disjoint t k _ (Or.inr hgt), h_el_k, lkGen_lt_succ t l hi]
      · rw [lkGen_eq_gt t l hj, lkGen_disjoint t k _ (Or.inr hgt)]
        simp only [map_sub, map_smul]
        rw [lkGen_disjoint t k _ (Or.inr hkl_succ), h_el_k, lkGen_eq_gt t l hj]
      · rw [lkGen_succ_gt t l hj, lkGen_disjoint t k _ (Or.inr hgt)]
        simp only [map_add, map_smul]
        rw [lkGen_disjoint t k _ (Or.inr hksl), lkGen_disjoint t k _ (Or.inr hkl_succ),
          lkGen_succ_gt t l hj]
      · rw [lkGen_cross t l _ hi hj, lkGen_disjoint t k _ (Or.inr hgt)]
        simp only [map_add, map_smul]
        rw [lkGen_disjoint t k _ (Or.inr hgt), h_el_k, lkGen_cross t l _ hi hj]
      · rw [lkGen_disjoint t l _ hdisj_l, lkGen_disjoint t k _ (Or.inr hgt),
          lkGen_disjoint t l _ hdisj_l]

/-- Commutation relation for distant Lawrence–Krammer generators `|k - l| ≥ 2`. -/
theorem lawrenceKrammerGen_comm (t : R) {n : ℕ} {k l : Fin (n - 1)}
    (hkl : k.val + 2 ≤ l.val ∨ l.val + 2 ≤ k.val) :
    (lawrenceKrammerGen t k).comp (lawrenceKrammerGen t l) =
      (lawrenceKrammerGen t l).comp (lawrenceKrammerGen t k) := by
  rcases hkl with h | h
  · exact lkGen_comm_of_add_two_le t h
  · exact (lkGen_comm_of_add_two_le t h).symm

private theorem lkGen_braid_of_add_one (t : R) {n : ℕ} {k l : Fin (n - 1)}
    (hkl : k.val + 1 = l.val) :
    (lawrenceKrammerGen t k).comp ((lawrenceKrammerGen t l).comp (lawrenceKrammerGen t k)) =
      (lawrenceKrammerGen t l).comp ((lawrenceKrammerGen t k).comp (lawrenceKrammerGen t l)) := by
  have hksl : strandSucc k = strand l :=
    Fin.ext ((val_strandSucc k).trans (hkl.trans (val_strand l).symm))
  have h01 : strand k < strand l := by rw [← hksl]; exact strand_lt_strandSucc k
  have h12 : strand l < strandSucc l := strand_lt_strandSucc l
  have h02 : strand k < strandSucc l := lt_trans h01 h12
  have hs02 : strandSucc k < strandSucc l := by rw [hksl]; exact h12
  have h_ek_eq : adjPair k = ⟨strand k, strand l, h01⟩ :=
    LawrenceKrammerIndex.ext (adjPair_fst k) ((adjPair_snd k).trans hksl)
  have h_el_eq : adjPair l = ⟨strandSucc k, strandSucc l, hs02⟩ :=
    LawrenceKrammerIndex.ext ((adjPair_fst l).trans hksl.symm) (adjPair_snd l)
  let p01 : LawrenceKrammerIndex n := adjPair k
  let p12 : LawrenceKrammerIndex n := adjPair l
  let p02 : LawrenceKrammerIndex n := ⟨strand k, strandSucc l, h02⟩
  have hk_01 : lawrenceKrammerGen t k (basisVec R p01) = t • basisVec R p01 := lkGen_adj t k
  have hl_12 : lawrenceKrammerGen t l (basisVec R p12) = t • basisVec R p12 := lkGen_adj t l
  have hl_01 : lawrenceKrammerGen t l (basisVec R p01) =
      algebraMap ℚ R (1 / 2 : ℚ) • basisVec R p01 +
        algebraMap ℚ R (1 / 2 : ℚ) • basisVec R p02 := by
    have h := lkGen_lt_eq t l h01
    simpa [p01, p02, h_ek_eq] using h
  have hl_02 : lawrenceKrammerGen t l (basisVec R p02) =
      basisVec R p01 - t • basisVec R p12 := by
    have h := lkGen_lt_succ t l h01
    simpa [p01, p02, p12, h_ek_eq] using h
  have hk_02 : lawrenceKrammerGen t k (basisVec R p02) =
      basisVec R p12 - t • basisVec R p01 := by
    have h := lkGen_eq_gt t k hs02
    simpa [p01, p02, p12, h_el_eq] using h
  have hk_12 : lawrenceKrammerGen t k (basisVec R p12) =
      algebraMap ℚ R (1 / 2 : ℚ) • basisVec R p02 +
        algebraMap ℚ R (1 / 2 : ℚ) • basisVec R p12 := by
    have h := lkGen_succ_gt t k hs02
    simpa [p02, p12, h_el_eq] using h
  have hhh := half_add_half R
  apply (Pi.basisFun R (LawrenceKrammerIndex n)).ext
  intro p
  have hbv : (Pi.basisFun R (LawrenceKrammerIndex n)) p = basisVec R p := by
    simp [basisVec, Pi.basisFun_apply]
  simp only [LinearMap.comp_apply, hbv]
  rcases p with ⟨i, j, hij⟩
  by_cases hi0 : i < strand k
  · have hi1 : i < strand l := lt_trans hi0 h01
    have hi2 : i < strandSucc l := lt_trans hi1 h12
    by_cases hj0 : j < strand k
    · have hj1 : j < strand l := lt_trans hj0 h01
      rw [lkGen_disjoint t k _ (Or.inl hj0), lkGen_disjoint t l _ (Or.inl hj1),
        lkGen_disjoint t k _ (Or.inl hj0), lkGen_disjoint t l _ (Or.inl hj1)]
    · by_cases hj_eq0 : j = strand k
      · subst hj_eq0
        have heq1 : (⟨i, strandSucc k, lt_trans hi0 (strand_lt_strandSucc k)⟩ :
            LawrenceKrammerIndex n) = ⟨i, strand l, hi1⟩ := LawrenceKrammerIndex.ext rfl hksl
        rw [lkGen_lt_eq t k hi0, lkGen_disjoint t l _ (Or.inl h01), lkGen_lt_eq t k hi0]
        simp only [map_add, map_smul]
        rw [heq1, lkGen_disjoint t l _ (Or.inl h01), lkGen_lt_eq t l hi1]
        simp only [map_add, map_smul]
        rw [lkGen_lt_eq t k hi0, ← heq1, lkGen_lt_succ t k hi0,
          lkGen_cross t k ⟨i, strandSucc l, hi2⟩ hi0 hs02, heq1]
        ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination
          (algebraMap ℚ R (1 / 2 : ℚ) * basisVec R ⟨i, strand k, hi0⟩ q) * hhh
      · by_cases hj_eq1 : j = strand l
        · subst hj_eq1
          have hp_eq : (⟨i, strand l, hij⟩ : LawrenceKrammerIndex n) =
              ⟨i, strandSucc k, lt_trans hi0 (strand_lt_strandSucc k)⟩ :=
            LawrenceKrammerIndex.ext rfl hksl.symm
          have hkl_e : (⟨i, strandSucc k, lt_trans hi0 (strand_lt_strandSucc k)⟩ :
              LawrenceKrammerIndex n) = ⟨i, strand l, hi1⟩ := LawrenceKrammerIndex.ext rfl hksl
          have hl1 : lawrenceKrammerGen t l (basisVec R ⟨i, strand l, hij⟩) =
              algebraMap ℚ R (1 / 2 : ℚ) • basisVec R ⟨i, strand l, hi1⟩ +
              algebraMap ℚ R (1 / 2 : ℚ) • basisVec R ⟨i, strandSucc l, hi2⟩ :=
            lkGen_lt_eq t l hi1
          have hk1 : lawrenceKrammerGen t k (basisVec R ⟨i, strand l, hij⟩) =
              basisVec R ⟨i, strand k, hi0⟩ - t • basisVec R p01 := by
            rw [hp_eq]; exact lkGen_lt_succ t k hi0
          rw [hk1, hl1]
          simp only [map_add, map_sub, map_smul]
          rw [lkGen_disjoint t l _ (Or.inl h01), hl_01, ← hkl_e, lkGen_lt_succ t k hi0,
            lkGen_cross t k ⟨i, strandSucc l, hi2⟩ hi0 hs02]
          simp only [map_add, map_sub, map_smul]
          rw [lkGen_lt_eq t k hi0, hk_01, hk_02, lkGen_disjoint t l _ (Or.inl h01),
            hl_01, lkGen_lt_succ t l hi1, hkl_e]
          ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · by_cases hj_eq2 : j = strandSucc l
          · subst hj_eq2
            have hkl_e : (⟨i, strandSucc k, lt_trans hi0 (strand_lt_strandSucc k)⟩ :
                LawrenceKrammerIndex n) = ⟨i, strand l, hi1⟩ := LawrenceKrammerIndex.ext rfl hksl
            rw [lkGen_cross t k ⟨i, strandSucc l, hij⟩ hi0 hs02, lkGen_lt_succ t l hi1]
            simp only [map_add, map_sub, map_smul]
            rw [lkGen_lt_succ t l hi1, hl_01, ← hkl_e, lkGen_lt_succ t k hi0, hk_12]
            simp only [map_add, map_sub, map_smul]
            rw [lkGen_lt_succ t k hi0, hk_12, hk_01, hk_02,
              lkGen_disjoint t l _ (Or.inl h01), hl_01, hl_02, hl_12]
            ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            linear_combination (t * basisVec R p01 q) * hhh
          · have hj2 : strandSucc l < j := by
              have hn : ¬ j < strand l := by
                intro hlt
                rw [Fin.lt_def, val_strand] at hlt
                have h0' : ¬ j.val < k.val := by rwa [Fin.lt_def, val_strand] at hj0
                have hne0 : j.val ≠ k.val := fun h ↦ hj_eq0 (Fin.ext (h.trans (val_strand k).symm))
                omega
              exact strandSucc_lt_of_ne l hj_eq1 hj_eq2 hn
            have hjs : strandSucc k < j := lt_trans hs02 hj2
            rw [lkGen_cross t k _ hi0 hjs, lkGen_cross t l _ hi1 hj2]
            simp only [map_add, map_smul]
            rw [lkGen_cross t l _ hi1 hj2, hl_01, lkGen_cross t k _ hi0 hjs, hk_12]
            simp only [map_add, map_smul]
            rw [lkGen_cross t k _ hi0 hjs, hk_12, hk_01, hk_02,
              lkGen_cross t l _ hi1 hj2, hl_01, hl_02, hl_12]
            ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            linear_combination (t * basisVec R p12 q - t * basisVec R p01 q) * hhh
  · by_cases hi_eq0 : i = strand k
    · subst hi_eq0
      by_cases hj_eq1 : j = strand l
      · subst hj_eq1
        have hp : (⟨strand k, strand l, hij⟩ : LawrenceKrammerIndex n) = p01 := h_ek_eq.symm
        rw [hp, hk_01, hl_01]
        simp only [map_add, map_smul]
        rw [hl_01, hk_01, hk_02]
        simp only [map_add, map_sub, map_smul]
        rw [hk_01, hk_02, hl_01, hl_12]
        ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · by_cases hj_eq2 : j = strandSucc l
        · subst hj_eq2
          change lawrenceKrammerGen t k (lawrenceKrammerGen t l (lawrenceKrammerGen t k
              (basisVec R p02))) =
            lawrenceKrammerGen t l (lawrenceKrammerGen t k (lawrenceKrammerGen t l
              (basisVec R p02)))
          rw [hk_02, hl_02]
          simp only [map_sub, map_smul]
          rw [hl_12, hl_01, hk_01, hk_12]
          simp only [map_add, map_smul]
          rw [hk_12, hk_01, hk_02, hl_01, hl_02, hl_12]
          ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · have hj2 : strandSucc l < j := by
            have hn : ¬ j < strand l := by
              intro hlt
              rw [Fin.lt_def, val_strand] at hlt
              have hij' : k.val < j.val := by rwa [Fin.lt_def, val_strand] at hij
              omega
            exact strandSucc_lt_of_ne l hj_eq1 hj_eq2 hn
          have hjs : strandSucc k < j := lt_trans hs02 hj2
          have hj1 : strand l < j := lt_trans h12 hj2
          have heq1 : (⟨strandSucc k, j, hjs⟩ : LawrenceKrammerIndex n) = ⟨strand l, j, hj1⟩ :=
            LawrenceKrammerIndex.ext hksl rfl
          rw [lkGen_eq_gt t k hjs, lkGen_cross t l _ h01 hj2]
          simp only [map_add, map_sub, map_smul]
          rw [heq1, lkGen_eq_gt t l hj2, hl_01, lkGen_eq_gt t k hjs, hk_12]
          simp only [map_add, map_sub, map_smul]
          rw [lkGen_disjoint t k _ (Or.inr hs02), hk_12, hk_01, hk_02,
            heq1, lkGen_eq_gt t l hj2, hl_01, hl_02, hl_12]
          ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination (-(t * basisVec R p12 q)) * hhh
    · by_cases hi_eq1 : i = strand l
      · subst hi_eq1
        by_cases hj_eq2 : j = strandSucc l
        · subst hj_eq2
          have hp : (⟨strand l, strandSucc l, hij⟩ : LawrenceKrammerIndex n) = p12 := rfl
          rw [hp, hk_12, hl_12]
          simp only [map_add, map_smul]
          rw [hl_02, hl_12, hk_12]
          simp only [map_add, map_sub, map_smul]
          rw [hk_01, hk_12, hl_02, hl_12]
          ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · have hj2 : strandSucc l < j :=
            strandSucc_lt_of_ne l (ne_of_gt hij) hj_eq2 (not_lt_of_gt hij)
          have hjs : strandSucc k < j := lt_trans hs02 hj2
          have hp_eq : (⟨strand l, j, hij⟩ : LawrenceKrammerIndex n) = ⟨strandSucc k, j, hjs⟩ :=
            LawrenceKrammerIndex.ext hksl.symm rfl
          have heq1 : (⟨strandSucc k, j, hjs⟩ : LawrenceKrammerIndex n) = ⟨strand l, j, hij⟩ :=
            LawrenceKrammerIndex.ext hksl rfl
          have hk1 : lawrenceKrammerGen t k (basisVec R ⟨strand l, j, hij⟩) =
              algebraMap ℚ R (1 / 2 : ℚ) • basisVec R ⟨strand k, j, lt_trans h01 hij⟩ +
              algebraMap ℚ R (1 / 2 : ℚ) • basisVec R ⟨strandSucc k, j, hjs⟩ := by
            rw [hp_eq]; exact lkGen_succ_gt t k hjs
          rw [hk1, lkGen_eq_gt t l hj2]
          simp only [map_add, map_sub, map_smul]
          rw [lkGen_cross t l _ h01 hj2, heq1, lkGen_eq_gt t l hj2,
            lkGen_disjoint t k _ (Or.inr hs02), hk_12]
          simp only [map_add, map_sub, map_smul]
          rw [lkGen_eq_gt t k hjs, hk_12, lkGen_disjoint t k _ (Or.inr hs02),
            lkGen_succ_gt t l hj2, hl_02, hl_12, heq1]
          ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
      · by_cases hi_eq2 : i = strandSucc l
        · subst hi_eq2
          have hj2 : strandSucc l < j := hij
          have hjs : strandSucc k < j := lt_trans hs02 hj2
          have heq1 : (⟨strandSucc k, j, hjs⟩ : LawrenceKrammerIndex n) =
              ⟨strand l, j, lt_trans h12 hj2⟩ := LawrenceKrammerIndex.ext hksl rfl
          rw [lkGen_disjoint t k _ (Or.inr hs02), lkGen_succ_gt t l hj2]
          simp only [map_add, map_smul]
          rw [← heq1, lkGen_succ_gt t k hjs, lkGen_disjoint t k _ (Or.inr hs02)]
          simp only [map_add, map_smul]
          rw [lkGen_cross t l _ h01 hj2, heq1, lkGen_eq_gt t l hj2, lkGen_succ_gt t l hj2]
          ext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination
            (-(algebraMap ℚ R (1 / 2 : ℚ) * basisVec R ⟨strandSucc l, j, hj2⟩ q)) * hhh
        · have hi2 : strandSucc l < i := by
            have hn : ¬ i < strand l := by
              intro hlt
              rw [Fin.lt_def, val_strand] at hlt
              have h0' : ¬ i.val < k.val := by rwa [Fin.lt_def, val_strand] at hi0
              have hne0 : i.val ≠ k.val := fun h ↦ hi_eq0 (Fin.ext (h.trans (val_strand k).symm))
              omega
            exact strandSucc_lt_of_ne l hi_eq1 hi_eq2 hn
          have his : strandSucc k < i := lt_trans hs02 hi2
          rw [lkGen_disjoint t k _ (Or.inr his), lkGen_disjoint t l _ (Or.inr hi2),
            lkGen_disjoint t k _ (Or.inr his), lkGen_disjoint t l _ (Or.inr hi2)]

/-- Adjacent Artin braid relation for Lawrence–Krammer generators `|k - l| = 1`. -/
theorem lawrenceKrammerGen_braid (t : R) {n : ℕ} {k l : Fin (n - 1)}
    (hkl : k.val + 1 = l.val ∨ l.val + 1 = k.val) :
    (lawrenceKrammerGen t k).comp ((lawrenceKrammerGen t l).comp (lawrenceKrammerGen t k)) =
      (lawrenceKrammerGen t l).comp ((lawrenceKrammerGen t k).comp (lawrenceKrammerGen t l)) := by
  rcases hkl with h | h
  · exact lkGen_braid_of_add_one t h
  · exact (lkGen_braid_of_add_one t h).symm

/-- Matrix of `lawrenceKrammerGen t k` in the standard basis. -/
noncomputable def lawrenceKrammerMatrix (t : R) {n : ℕ} (k : Fin (n - 1)) :
    Matrix (LawrenceKrammerIndex n) (LawrenceKrammerIndex n) R :=
  LinearMap.toMatrix' (lawrenceKrammerGen t k)

/-- Unfolding lemma for `lawrenceKrammerMatrix`. -/
theorem lawrenceKrammerMatrix_def (t : R) {n : ℕ} (k : Fin (n - 1)) :
    lawrenceKrammerMatrix t k = LinearMap.toMatrix' (lawrenceKrammerGen t k) := by
  dsimp [lawrenceKrammerMatrix]

/-- Matrix unit in `Matrix.GeneralLinearGroup (LawrenceKrammerIndex n) R` for a unit `t : Rˣ`. -/
noncomputable def lawrenceKrammerGL (t : Rˣ) {n : ℕ} (k : Fin (n - 1)) :
    Matrix.GeneralLinearGroup (LawrenceKrammerIndex n) R where
  val := lawrenceKrammerMatrix (t : R) k
  inv := LinearMap.toMatrix' (lawrenceKrammerInv ((t⁻¹ : Rˣ) : R) k)
  val_inv := by
    rw [lawrenceKrammerMatrix, ← LinearMap.toMatrix'_comp,
      lawrenceKrammerGen_comp_inv t.mul_inv, LinearMap.toMatrix'_id]
  inv_val := by
    rw [lawrenceKrammerMatrix, ← LinearMap.toMatrix'_comp,
      lawrenceKrammerInv_comp_gen t.inv_mul, LinearMap.toMatrix'_id]

/-- Underlying matrix of `lawrenceKrammerGL t k`. -/
@[simp]
theorem lawrenceKrammerGL_val (t : Rˣ) {n : ℕ} (k : Fin (n - 1)) :
    (lawrenceKrammerGL t k).val = lawrenceKrammerMatrix (t : R) k := by
  dsimp [lawrenceKrammerGL]

/-- The specialized Lawrence–Krammer representation
`TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (LawrenceKrammerIndex n) R`. -/
noncomputable def lawrenceKrammerRep (t : Rˣ) (n : ℕ) :
    TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (LawrenceKrammerIndex n) R :=
  TauCeti.BraidGroup.lift (lawrenceKrammerGL t)
    (fun {i j} hij ↦ Units.ext (by
      change lawrenceKrammerMatrix (t : R) i * lawrenceKrammerMatrix (t : R) j =
        lawrenceKrammerMatrix (t : R) j * lawrenceKrammerMatrix (t : R) i
      simp only [lawrenceKrammerMatrix, ← LinearMap.toMatrix'_comp]
      rw [lawrenceKrammerGen_comm (t : R) hij]))
    (fun {i j} hij ↦ Units.ext (by
      change lawrenceKrammerMatrix (t : R) i * lawrenceKrammerMatrix (t : R) j *
          lawrenceKrammerMatrix (t : R) i =
        lawrenceKrammerMatrix (t : R) j * lawrenceKrammerMatrix (t : R) i *
          lawrenceKrammerMatrix (t : R) j
      simp only [lawrenceKrammerMatrix, ← LinearMap.toMatrix'_comp, LinearMap.comp_assoc]
      rw [lawrenceKrammerGen_braid (t : R) hij]))

/-- Evaluation of `lawrenceKrammerRep t n` on an Artin generator `sigma k`. -/
@[simp]
theorem lawrenceKrammerRep_sigma (t : Rˣ) {n : ℕ} (k : Fin (n - 1)) :
    lawrenceKrammerRep t n (sigma k) = lawrenceKrammerGL t k :=
  TauCeti.BraidGroup.lift_sigma _ _ _ k

end GeneratorEndomorphisms

/-! ### 3. Zero-Set Dynamics at $t = 0$ -/

section ZeroSetDynamics

/-- The monotone Boolean zero-set operator $\mathrm{step}_k(Z)$ tracking the zero coordinates of
$L_k(0)(v)$ for non-negative vectors $v \in \mathbb{Q}_{\ge 0}^{I_n}$. -/
def zeroSetStep {n : ℕ} (k : Fin (n - 1)) (Z : Set (LawrenceKrammerIndex n)) :
    Set (LawrenceKrammerIndex n) :=
  {p | p = adjPair k ∨
    (∃ (hi : p.fst < strand k), p.snd = strand k ∧
      (⟨p.fst, strand k, hi⟩ : LawrenceKrammerIndex n) ∈ Z ∧
      (⟨p.fst, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩ : LawrenceKrammerIndex n) ∈ Z) ∨
    (∃ (hi : p.fst < strand k), p.snd = strandSucc k ∧
      (⟨p.fst, strand k, hi⟩ : LawrenceKrammerIndex n) ∈ Z) ∨
    (∃ (hj : strandSucc k < p.snd), p.fst = strand k ∧
      (⟨strandSucc k, p.snd, hj⟩ : LawrenceKrammerIndex n) ∈ Z) ∨
    (∃ (hj : strandSucc k < p.snd), p.fst = strandSucc k ∧
      (⟨strand k, p.snd, lt_trans (strand_lt_strandSucc k) hj⟩ : LawrenceKrammerIndex n) ∈ Z ∧
      (⟨strandSucc k, p.snd, hj⟩ : LawrenceKrammerIndex n) ∈ Z) ∨
    ((p.fst ≠ strand k ∧ p.fst ≠ strandSucc k ∧ p.snd ≠ strand k ∧ p.snd ≠ strandSucc k) ∧
      p ∈ Z)}

/-- Transitivity predicate on subsets of `LawrenceKrammerIndex n`. -/
def IsTransitiveIndexSet {n : ℕ} (Z : Set (LawrenceKrammerIndex n)) : Prop :=
  ∀ {a b c : Fin n} (hab : a < b) (hbc : b < c),
    (⟨a, b, hab⟩ : LawrenceKrammerIndex n) ∈ Z →
    (⟨b, c, hbc⟩ : LawrenceKrammerIndex n) ∈ Z →
    (⟨a, c, lt_trans hab hbc⟩ : LawrenceKrammerIndex n) ∈ Z

/-- Characterization of `IsTransitiveIndexSet`. -/
theorem isTransitiveIndexSet_iff {n : ℕ} {Z : Set (LawrenceKrammerIndex n)} :
    IsTransitiveIndexSet Z ↔
      ∀ {a b c : Fin n} (hab : a < b) (hbc : b < c),
        (⟨a, b, hab⟩ : LawrenceKrammerIndex n) ∈ Z →
        (⟨b, c, hbc⟩ : LawrenceKrammerIndex n) ∈ Z →
        (⟨a, c, lt_trans hab hbc⟩ : LawrenceKrammerIndex n) ∈ Z := by
  dsimp [IsTransitiveIndexSet]; exact Iff.rfl

/-- `adjPair k` always belongs to `zeroSetStep k Z`. -/
theorem mem_zeroSetStep_adj {n : ℕ} (k : Fin (n - 1)) (Z : Set (LawrenceKrammerIndex n)) :
    adjPair k ∈ zeroSetStep k Z := Or.inl rfl

/-- Membership characterization in `zeroSetStep k Z` for `(i, k)` with `i < k`. -/
theorem mem_zeroSetStep_lt_eq {n : ℕ} (k : Fin (n - 1)) (Z : Set (LawrenceKrammerIndex n))
    {i : Fin n} (hi : i < strand k) :
    (⟨i, strand k, hi⟩ : LawrenceKrammerIndex n) ∈ zeroSetStep k Z ↔
      (⟨i, strand k, hi⟩ : LawrenceKrammerIndex n) ∈ Z ∧
      (⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩ : LawrenceKrammerIndex n) ∈ Z := by
  have h1 : i ≠ strand k := ne_of_lt hi
  have h2 : strand k ≠ strandSucc k := ne_of_lt (strand_lt_strandSucc k)
  have h3 : i ≠ strandSucc k := ne_of_lt (lt_trans hi (strand_lt_strandSucc k))
  constructor
  · rintro (h | ⟨_, _, hZ⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨⟨_, _, h, _⟩, _⟩)
    · exact absurd ((congrArg LawrenceKrammerIndex.fst h).trans (adjPair_fst k)) h1
    · exact hZ
    · exact absurd h h2
    · exact absurd h h1
    · exact absurd h h3
    · exact absurd rfl h
  · intro hZ; exact Or.inr (Or.inl ⟨hi, rfl, hZ⟩)

/-- Membership characterization in `zeroSetStep k Z` for `(i, k + 1)` with `i < k`. -/
theorem mem_zeroSetStep_lt_succ {n : ℕ} (k : Fin (n - 1))
    (Z : Set (LawrenceKrammerIndex n)) {i : Fin n} (hi : i < strand k) :
    (⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩ : LawrenceKrammerIndex n) ∈
      zeroSetStep k Z ↔ (⟨i, strand k, hi⟩ : LawrenceKrammerIndex n) ∈ Z := by
  have h1 : i ≠ strand k := ne_of_lt hi
  have h2 : strandSucc k ≠ strand k := ne_of_gt (strand_lt_strandSucc k)
  have h3 : i ≠ strandSucc k := ne_of_lt (lt_trans hi (strand_lt_strandSucc k))
  constructor
  · rintro (h | ⟨_, h, _⟩ | ⟨_, _, hZ⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨⟨_, _, _, h⟩, _⟩)
    · exact absurd ((congrArg LawrenceKrammerIndex.fst h).trans (adjPair_fst k)) h1
    · exact absurd h h2
    · exact hZ
    · exact absurd h h1
    · exact absurd h h3
    · exact absurd rfl h
  · intro hZ; exact Or.inr (Or.inr (Or.inl ⟨hi, rfl, hZ⟩))

/-- Membership characterization in `zeroSetStep k Z` for `(k, j)` with `k + 1 < j`. -/
theorem mem_zeroSetStep_eq_gt {n : ℕ} (k : Fin (n - 1))
    (Z : Set (LawrenceKrammerIndex n)) {j : Fin n} (hj : strandSucc k < j) :
    (⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩ : LawrenceKrammerIndex n) ∈
      zeroSetStep k Z ↔ (⟨strandSucc k, j, hj⟩ : LawrenceKrammerIndex n) ∈ Z := by
  have h1 : j ≠ strandSucc k := ne_of_gt hj
  have h2 : ¬ strand k < strand k := lt_irrefl _
  have h3 : strand k ≠ strandSucc k := ne_of_lt (strand_lt_strandSucc k)
  constructor
  · rintro (h | ⟨hi, _, _⟩ | ⟨hi, _, _⟩ | ⟨_, _, hZ⟩ | ⟨_, h, _⟩ | ⟨⟨h, _, _, _⟩, _⟩)
    · exact absurd ((congrArg LawrenceKrammerIndex.snd h).trans (adjPair_snd k)) h1
    · exact absurd hi h2
    · exact absurd hi h2
    · exact hZ
    · exact absurd h h3
    · exact absurd rfl h
  · intro hZ; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, rfl, hZ⟩)))

/-- Membership characterization in `zeroSetStep k Z` for `(k + 1, j)` with `k + 1 < j`. -/
theorem mem_zeroSetStep_succ_gt {n : ℕ} (k : Fin (n - 1))
    (Z : Set (LawrenceKrammerIndex n)) {j : Fin n} (hj : strandSucc k < j) :
    (⟨strandSucc k, j, hj⟩ : LawrenceKrammerIndex n) ∈ zeroSetStep k Z ↔
      (⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩ : LawrenceKrammerIndex n) ∈ Z ∧
      (⟨strandSucc k, j, hj⟩ : LawrenceKrammerIndex n) ∈ Z := by
  have h1 : strandSucc k ≠ strand k := ne_of_gt (strand_lt_strandSucc k)
  have h2 : ¬ strandSucc k < strand k := not_lt.mpr (le_of_lt (strand_lt_strandSucc k))
  constructor
  · rintro (h | ⟨hi, _, _⟩ | ⟨hi, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, hZ⟩ | ⟨⟨_, h, _, _⟩, _⟩)
    · exact absurd ((congrArg LawrenceKrammerIndex.fst h).trans (adjPair_fst k)) h1
    · exact absurd hi h2
    · exact absurd hi h2
    · exact absurd h h1
    · exact hZ
    · exact absurd rfl h
  · intro hZ; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, rfl, hZ⟩))))

/-- Membership characterization in `zeroSetStep k Z` for pairs disjoint from `{k, k + 1}`. -/
theorem mem_zeroSetStep_other {n : ℕ} (k : Fin (n - 1))
    (Z : Set (LawrenceKrammerIndex n)) (p : LawrenceKrammerIndex n)
    (h1 : p.fst ≠ strand k) (h2 : p.fst ≠ strandSucc k)
    (h3 : p.snd ≠ strand k) (h4 : p.snd ≠ strandSucc k) :
    p ∈ zeroSetStep k Z ↔ p ∈ Z := by
  constructor
  · rintro (h | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, hZ⟩)
    · exact absurd ((congrArg LawrenceKrammerIndex.fst h).trans (adjPair_fst k)) h1
    · exact absurd h h3
    · exact absurd h h4
    · exact absurd h h1
    · exact absurd h h2
    · exact hZ
  · intro hZ; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨h1, h2, h3, h4⟩, hZ⟩))))

/-- `zeroSetStep k` preserves transitivity of index sets. -/
theorem zeroSetStep_transitive {n : ℕ} (k : Fin (n - 1)) {Z : Set (LawrenceKrammerIndex n)}
    (hZ : IsTransitiveIndexSet Z) : IsTransitiveIndexSet (zeroSetStep k Z) := by
  intro a b c hab hbc h1 h2
  have hks := strand_lt_strandSucc k
  by_cases ha0 : a = strand k
  · subst ha0
    by_cases hb1 : b = strandSucc k
    · subst hb1
      rw [mem_zeroSetStep_succ_gt k Z hbc] at h2
      rw [mem_zeroSetStep_eq_gt k Z hbc]
      exact h2.2
    · have hbs : strandSucc k < b := by
        have hlt : k.val < b.val := by simpa [Fin.lt_def, val_strand] using hab
        have hne : b.val ≠ k.val + 1 := fun h ↦ hb1 (Fin.ext (h.trans (val_strandSucc k).symm))
        rw [Fin.lt_def, val_strandSucc]; omega
      have hcs : strandSucc k < c := lt_trans hbs hbc
      rw [mem_zeroSetStep_eq_gt k Z hbs] at h1
      rw [mem_zeroSetStep_other k Z _ (ne_of_gt (lt_trans hks hbs)) (ne_of_gt hbs)
        (ne_of_gt (lt_trans hks hcs)) (ne_of_gt hcs)] at h2
      rw [mem_zeroSetStep_eq_gt k Z hcs]
      exact hZ hbs hbc h1 h2
  · by_cases ha1 : a = strandSucc k
    · subst ha1
      have hcs : strandSucc k < c := lt_trans hab hbc
      rw [mem_zeroSetStep_succ_gt k Z hab] at h1
      rw [mem_zeroSetStep_other k Z _ (ne_of_gt (lt_trans hks hab)) (ne_of_gt hab)
        (ne_of_gt (lt_trans hks hcs)) (ne_of_gt hcs)] at h2
      rw [mem_zeroSetStep_succ_gt k Z hcs]
      exact ⟨hZ (lt_trans hks hab) hbc h1.1 h2, hZ hab hbc h1.2 h2⟩
    · by_cases hb0 : b = strand k
      · subst hb0
        rw [mem_zeroSetStep_lt_eq k Z hab] at h1
        by_cases hc1 : c = strandSucc k
        · subst hc1
          rw [mem_zeroSetStep_lt_succ k Z hab]
          exact h1.1
        · have hcs : strandSucc k < c := by
            have hlt : k.val < c.val := by simpa [Fin.lt_def, val_strand] using hbc
            have hne : c.val ≠ k.val + 1 := fun h ↦ hc1 (Fin.ext (h.trans (val_strandSucc k).symm))
            rw [Fin.lt_def, val_strandSucc]; omega
          rw [mem_zeroSetStep_eq_gt k Z hcs] at h2
          rw [mem_zeroSetStep_other k Z _ ha0 ha1 (ne_of_gt (lt_trans hks hcs)) (ne_of_gt hcs)]
          exact hZ (lt_trans hab hks) hcs h1.2 h2
      · by_cases hb1 : b = strandSucc k
        · subst hb1
          have hak : a < strand k := by
            have hlt : a.val < k.val + 1 := by simpa [Fin.lt_def, val_strandSucc] using hab
            have hne : a.val ≠ k.val := fun h ↦ ha0 (Fin.ext (h.trans (val_strand k).symm))
            rw [Fin.lt_def, val_strand]; omega
          rw [mem_zeroSetStep_lt_succ k Z hak] at h1
          rw [mem_zeroSetStep_succ_gt k Z hbc] at h2
          rw [mem_zeroSetStep_other k Z _ ha0 ha1 (ne_of_gt (lt_trans hks hbc)) (ne_of_gt hbc)]
          exact hZ hak (lt_trans hks hbc) h1 h2.1
        · by_cases hc0 : c = strand k
          · subst hc0
            have hak : a < strand k := lt_trans hab hbc
            rw [mem_zeroSetStep_other k Z _ ha0 ha1 hb0 hb1] at h1
            rw [mem_zeroSetStep_lt_eq k Z hbc] at h2
            rw [mem_zeroSetStep_lt_eq k Z hak]
            exact ⟨hZ hab hbc h1 h2.1, hZ hab (lt_trans hbc hks) h1 h2.2⟩
          · by_cases hc1 : c = strandSucc k
            · subst hc1
              have hbk : b < strand k := by
                have hlt : b.val < k.val + 1 := by simpa [Fin.lt_def, val_strandSucc] using hbc
                have hne : b.val ≠ k.val := fun h ↦ hb0 (Fin.ext (h.trans (val_strand k).symm))
                rw [Fin.lt_def, val_strand]; omega
              have hak : a < strand k := lt_trans hab hbk
              rw [mem_zeroSetStep_other k Z _ ha0 ha1 hb0 hb1] at h1
              rw [mem_zeroSetStep_lt_succ k Z hbk] at h2
              rw [mem_zeroSetStep_lt_succ k Z hak]
              exact hZ hab hbk h1 h2
            · rw [mem_zeroSetStep_other k Z _ ha0 ha1 hb0 hb1] at h1
              rw [mem_zeroSetStep_other k Z _ hb0 hb1 hc0 hc1] at h2
              rw [mem_zeroSetStep_other k Z _ ha0 ha1 hc0 hc1]
              exact hZ hab hbc h1 h2

private theorem lkZero_apply_adj {n : ℕ} (k : Fin (n - 1)) (v : LawrenceKrammerIndex n → ℚ) :
    lawrenceKrammerGen (0 : ℚ) k v (adjPair k) = 0 := by
  have hlin : (LinearMap.proj (adjPair k)).comp (lawrenceKrammerGen (0 : ℚ) k) = 0 := by
    apply (Pi.basisFun ℚ (LawrenceKrammerIndex n)).ext
    intro q
    have hbv : (Pi.basisFun ℚ (LawrenceKrammerIndex n)) q = basisVec ℚ q := by
      simp [basisVec, Pi.basisFun_apply]
    rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.zero_apply, hbv]
    rcases index_cases_single k q with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ |
        ⟨j, hj, rfl⟩ | ⟨hi, hj⟩ | hdisj
    · rw [lkGen_adj, zero_smul]; rfl
    · rw [lkGen_lt_eq 0 k hi]
      have h1 : (⟨i, strand k, hi⟩ : LawrenceKrammerIndex n) ≠ adjPair k := fun h ↦
        ne_of_lt hi ((congrArg LawrenceKrammerIndex.fst h).trans (adjPair_fst k))
      have h2 : (⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩ :
          LawrenceKrammerIndex n) ≠ adjPair k := fun h ↦
        ne_of_lt hi ((congrArg LawrenceKrammerIndex.fst h).trans (adjPair_fst k))
      simp [basisVec, h1.symm, h2.symm]
    · rw [lkGen_lt_succ 0 k hi, zero_smul, sub_zero]
      have h1 : (⟨i, strand k, hi⟩ : LawrenceKrammerIndex n) ≠ adjPair k := fun h ↦
        ne_of_lt hi ((congrArg LawrenceKrammerIndex.fst h).trans (adjPair_fst k))
      simp [basisVec, h1.symm]
    · rw [lkGen_eq_gt 0 k hj, zero_smul, sub_zero]
      have h1 : (⟨strandSucc k, j, hj⟩ : LawrenceKrammerIndex n) ≠ adjPair k := fun h ↦
        ne_of_gt (strand_lt_strandSucc k)
          ((congrArg LawrenceKrammerIndex.fst h).trans (adjPair_fst k))
      simp [basisVec, h1.symm]
    · rw [lkGen_succ_gt 0 k hj]
      have h1 : (⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩ :
          LawrenceKrammerIndex n) ≠ adjPair k := fun h ↦
        ne_of_gt hj ((congrArg LawrenceKrammerIndex.snd h).trans (adjPair_snd k))
      have h2 : (⟨strandSucc k, j, hj⟩ : LawrenceKrammerIndex n) ≠ adjPair k := fun h ↦
        ne_of_gt hj ((congrArg LawrenceKrammerIndex.snd h).trans (adjPair_snd k))
      simp [basisVec, h1.symm, h2.symm]
    · rw [lkGen_cross 0 k q hi hj, zero_smul, add_zero]
      have h1 : q ≠ adjPair k := fun h ↦
        ne_of_lt hi ((congrArg LawrenceKrammerIndex.fst h).trans (adjPair_fst k))
      simp [basisVec, h1.symm]
    · rw [lkGen_disjoint 0 k q hdisj]
      have h1 : q ≠ adjPair k := by
        intro h
        rcases hdisj with hlt | hgt
        · exact ne_of_lt (lt_trans q.lt hlt)
            ((congrArg LawrenceKrammerIndex.fst h).trans (adjPair_fst k))
        · exact ne_of_gt (lt_trans (strand_lt_strandSucc k) hgt)
            ((congrArg LawrenceKrammerIndex.fst h).trans (adjPair_fst k))
      simp [basisVec, h1.symm]
  exact congrArg (fun f : (LawrenceKrammerIndex n → ℚ) →ₗ[ℚ] ℚ ↦ f v) hlin

private theorem lkZero_apply_lt_eq {n : ℕ} (k : Fin (n - 1)) (v : LawrenceKrammerIndex n → ℚ)
    {i : Fin n} (hi : i < strand k) :
    lawrenceKrammerGen (0 : ℚ) k v ⟨i, strand k, hi⟩ =
      (1 / 2 : ℚ) * v ⟨i, strand k, hi⟩ +
      v ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩ := by
  let p0 : LawrenceKrammerIndex n := ⟨i, strand k, hi⟩
  let p1 : LawrenceKrammerIndex n := ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩
  let rhs : (LawrenceKrammerIndex n → ℚ) →ₗ[ℚ] ℚ :=
    (1 / 2 : ℚ) • LinearMap.proj p0 + LinearMap.proj p1
  have hlin : (LinearMap.proj p0).comp (lawrenceKrammerGen (0 : ℚ) k) = rhs := by
    apply (Pi.basisFun ℚ (LawrenceKrammerIndex n)).ext
    intro q
    have hbv : (Pi.basisFun ℚ (LawrenceKrammerIndex n)) q = basisVec ℚ q := by
      simp [basisVec, Pi.basisFun_apply]
    rw [LinearMap.comp_apply, LinearMap.proj_apply, hbv]
    change lawrenceKrammerGen (0 : ℚ) k (basisVec ℚ q) p0 =
      (1 / 2 : ℚ) * basisVec ℚ q p0 + basisVec ℚ q p1
    have hneq_ks : strand k ≠ strandSucc k := ne_of_lt (strand_lt_strandSucc k)
    rcases index_cases_single k q with rfl | ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩ |
        ⟨j', hj', rfl⟩ | ⟨hi', hj'⟩ | hdisj
    · rw [lkGen_adj, zero_smul]
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, ne_of_lt hi]
    · rw [lkGen_lt_eq 0 k hi']
      by_cases hii : i' = i
      · subst hii
        simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, hneq_ks]
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, Ne.symm hii]
    · rw [lkGen_lt_succ 0 k hi', zero_smul, sub_zero]
      by_cases hii : i' = i
      · subst hii
        simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, hneq_ks]
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, Ne.symm hii]
    · rw [lkGen_eq_gt 0 k hj', zero_smul, sub_zero]
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
        ne_of_lt hi, ne_of_lt (lt_trans hi (strand_lt_strandSucc k))]
    · rw [lkGen_succ_gt 0 k hj']
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
        ne_of_lt hi, ne_of_lt (lt_trans hi (strand_lt_strandSucc k))]
    · rw [lkGen_cross 0 k q hi' hj', zero_smul, add_zero]
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
        ne_of_lt (lt_trans (strand_lt_strandSucc k) hj'), ne_of_lt hj']
    · rw [lkGen_disjoint 0 k q hdisj]
      rcases hdisj with hlt | hgt
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
          ne_of_gt hlt, ne_of_gt (lt_trans hlt (strand_lt_strandSucc k))]
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
          ne_of_lt (lt_trans hi (lt_trans (strand_lt_strandSucc k) hgt))]
  simpa [rhs, p0, p1] using congrArg (fun f : (LawrenceKrammerIndex n → ℚ) →ₗ[ℚ] ℚ ↦ f v) hlin

private theorem lkZero_apply_lt_succ {n : ℕ} (k : Fin (n - 1)) (v : LawrenceKrammerIndex n → ℚ)
    {i : Fin n} (hi : i < strand k) :
    lawrenceKrammerGen (0 : ℚ) k v ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩ =
      (1 / 2 : ℚ) * v ⟨i, strand k, hi⟩ := by
  let p0 : LawrenceKrammerIndex n := ⟨i, strand k, hi⟩
  let p1 : LawrenceKrammerIndex n := ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩
  let rhs : (LawrenceKrammerIndex n → ℚ) →ₗ[ℚ] ℚ := (1 / 2 : ℚ) • LinearMap.proj p0
  have hlin : (LinearMap.proj p1).comp (lawrenceKrammerGen (0 : ℚ) k) = rhs := by
    apply (Pi.basisFun ℚ (LawrenceKrammerIndex n)).ext
    intro q
    have hbv : (Pi.basisFun ℚ (LawrenceKrammerIndex n)) q = basisVec ℚ q := by
      simp [basisVec, Pi.basisFun_apply]
    rw [LinearMap.comp_apply, LinearMap.proj_apply, hbv]
    change lawrenceKrammerGen (0 : ℚ) k (basisVec ℚ q) p1 = (1 / 2 : ℚ) * basisVec ℚ q p0
    have hneq_ks : strandSucc k ≠ strand k := ne_of_gt (strand_lt_strandSucc k)
    rcases index_cases_single k q with rfl | ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩ |
        ⟨j', hj', rfl⟩ | ⟨hi', hj'⟩ | hdisj
    · rw [lkGen_adj, zero_smul]
      simp [basisVec, p0, LawrenceKrammerIndex.ext_iff, ne_of_lt hi]
    · rw [lkGen_lt_eq 0 k hi']
      by_cases hii : i' = i
      · subst hii
        simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, hneq_ks]
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, Ne.symm hii]
    · rw [lkGen_lt_succ 0 k hi', zero_smul, sub_zero]
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, hneq_ks]
    · rw [lkGen_eq_gt 0 k hj', zero_smul, sub_zero]
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
        ne_of_lt hi, ne_of_lt (lt_trans hi (strand_lt_strandSucc k))]
    · rw [lkGen_succ_gt 0 k hj']
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
        ne_of_lt hi, ne_of_lt (lt_trans hi (strand_lt_strandSucc k))]
    · rw [lkGen_cross 0 k q hi' hj', zero_smul, add_zero]
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
        ne_of_lt (lt_trans (strand_lt_strandSucc k) hj'), ne_of_lt hj']
    · rw [lkGen_disjoint 0 k q hdisj]
      rcases hdisj with hlt | hgt
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
          ne_of_gt hlt, ne_of_gt (lt_trans hlt (strand_lt_strandSucc k))]
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
          ne_of_lt (lt_trans hi (lt_trans (strand_lt_strandSucc k) hgt))]
  simpa [rhs, p0, p1] using congrArg (fun f : (LawrenceKrammerIndex n → ℚ) →ₗ[ℚ] ℚ ↦ f v) hlin

private theorem lkZero_apply_eq_gt {n : ℕ} (k : Fin (n - 1)) (v : LawrenceKrammerIndex n → ℚ)
    {j : Fin n} (hj : strandSucc k < j) :
    lawrenceKrammerGen (0 : ℚ) k v ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩ =
      (1 / 2 : ℚ) * v ⟨strandSucc k, j, hj⟩ := by
  let p0 : LawrenceKrammerIndex n := ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩
  let p1 : LawrenceKrammerIndex n := ⟨strandSucc k, j, hj⟩
  let rhs : (LawrenceKrammerIndex n → ℚ) →ₗ[ℚ] ℚ := (1 / 2 : ℚ) • LinearMap.proj p1
  have hlin : (LinearMap.proj p0).comp (lawrenceKrammerGen (0 : ℚ) k) = rhs := by
    apply (Pi.basisFun ℚ (LawrenceKrammerIndex n)).ext
    intro q
    have hbv : (Pi.basisFun ℚ (LawrenceKrammerIndex n)) q = basisVec ℚ q := by
      simp [basisVec, Pi.basisFun_apply]
    rw [LinearMap.comp_apply, LinearMap.proj_apply, hbv]
    change lawrenceKrammerGen (0 : ℚ) k (basisVec ℚ q) p0 = (1 / 2 : ℚ) * basisVec ℚ q p1
    have hneq_ks : strand k ≠ strandSucc k := ne_of_lt (strand_lt_strandSucc k)
    rcases index_cases_single k q with rfl | ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩ |
        ⟨j', hj', rfl⟩ | ⟨hi', hj'⟩ | hdisj
    · rw [lkGen_adj, zero_smul]
      simp [basisVec, p1, LawrenceKrammerIndex.ext_iff, ne_of_gt hj]
    · rw [lkGen_lt_eq 0 k hi']
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
        ne_of_gt hi', ne_of_gt (lt_trans hi' (strand_lt_strandSucc k))]
    · rw [lkGen_lt_succ 0 k hi', zero_smul, sub_zero]
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
        ne_of_gt hi', ne_of_gt (lt_trans hi' (strand_lt_strandSucc k))]
    · rw [lkGen_eq_gt 0 k hj', zero_smul, sub_zero]
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, hneq_ks]
    · rw [lkGen_succ_gt 0 k hj']
      by_cases hjj : j' = j
      · subst hjj
        simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, hneq_ks]
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, Ne.symm hjj]
    · rw [lkGen_cross 0 k q hi' hj', zero_smul, add_zero]
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
        ne_of_gt hi', ne_of_gt (lt_trans hi' (strand_lt_strandSucc k))]
    · rw [lkGen_disjoint 0 k q hdisj]
      rcases hdisj with hlt | hgt
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
          ne_of_gt (lt_trans q.lt hlt),
          ne_of_gt (lt_trans (lt_trans q.lt hlt) (strand_lt_strandSucc k))]
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
          ne_of_lt (lt_trans (strand_lt_strandSucc k) hgt), ne_of_lt hgt]
  simpa [rhs, p0, p1] using congrArg (fun f : (LawrenceKrammerIndex n → ℚ) →ₗ[ℚ] ℚ ↦ f v) hlin

private theorem lkZero_apply_succ_gt {n : ℕ} (k : Fin (n - 1)) (v : LawrenceKrammerIndex n → ℚ)
    {j : Fin n} (hj : strandSucc k < j) :
    lawrenceKrammerGen (0 : ℚ) k v ⟨strandSucc k, j, hj⟩ =
      v ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩ +
      (1 / 2 : ℚ) * v ⟨strandSucc k, j, hj⟩ := by
  let p0 : LawrenceKrammerIndex n := ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩
  let p1 : LawrenceKrammerIndex n := ⟨strandSucc k, j, hj⟩
  let rhs : (LawrenceKrammerIndex n → ℚ) →ₗ[ℚ] ℚ :=
    LinearMap.proj p0 + (1 / 2 : ℚ) • LinearMap.proj p1
  have hlin : (LinearMap.proj p1).comp (lawrenceKrammerGen (0 : ℚ) k) = rhs := by
    apply (Pi.basisFun ℚ (LawrenceKrammerIndex n)).ext
    intro q
    have hbv : (Pi.basisFun ℚ (LawrenceKrammerIndex n)) q = basisVec ℚ q := by
      simp [basisVec, Pi.basisFun_apply]
    rw [LinearMap.comp_apply, LinearMap.proj_apply, hbv]
    change lawrenceKrammerGen (0 : ℚ) k (basisVec ℚ q) p1 =
      basisVec ℚ q p0 + (1 / 2 : ℚ) * basisVec ℚ q p1
    have hneq_ks : strandSucc k ≠ strand k := ne_of_gt (strand_lt_strandSucc k)
    rcases index_cases_single k q with rfl | ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩ |
        ⟨j', hj', rfl⟩ | ⟨hi', hj'⟩ | hdisj
    · rw [lkGen_adj, zero_smul]
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, ne_of_gt hj]
    · rw [lkGen_lt_eq 0 k hi']
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
        ne_of_gt hi', ne_of_gt (lt_trans hi' (strand_lt_strandSucc k))]
    · rw [lkGen_lt_succ 0 k hi', zero_smul, sub_zero]
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
        ne_of_gt hi', ne_of_gt (lt_trans hi' (strand_lt_strandSucc k))]
    · rw [lkGen_eq_gt 0 k hj', zero_smul, sub_zero]
      by_cases hjj : j' = j
      · subst hjj
        simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, hneq_ks]
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, Ne.symm hjj]
    · rw [lkGen_succ_gt 0 k hj']
      by_cases hjj : j' = j
      · subst hjj
        simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, hneq_ks]
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff, Ne.symm hjj]
    · rw [lkGen_cross 0 k q hi' hj', zero_smul, add_zero]
      simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
        ne_of_gt hi', ne_of_gt (lt_trans hi' (strand_lt_strandSucc k))]
    · rw [lkGen_disjoint 0 k q hdisj]
      rcases hdisj with hlt | hgt
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
          ne_of_gt (lt_trans q.lt hlt),
          ne_of_gt (lt_trans (lt_trans q.lt hlt) (strand_lt_strandSucc k))]
      · simp [basisVec, p0, p1, LawrenceKrammerIndex.ext_iff,
          ne_of_lt (lt_trans (strand_lt_strandSucc k) hgt), ne_of_lt hgt]
  simpa [rhs, p0, p1] using congrArg (fun f : (LawrenceKrammerIndex n → ℚ) →ₗ[ℚ] ℚ ↦ f v) hlin

private theorem lkZero_apply_other {n : ℕ} (k : Fin (n - 1)) (v : LawrenceKrammerIndex n → ℚ)
    (p : LawrenceKrammerIndex n) (h1 : p.fst ≠ strand k) (h2 : p.fst ≠ strandSucc k)
    (h3 : p.snd ≠ strand k) (h4 : p.snd ≠ strandSucc k) :
    lawrenceKrammerGen (0 : ℚ) k v p = v p := by
  have hlin : (LinearMap.proj p).comp (lawrenceKrammerGen (0 : ℚ) k) = LinearMap.proj p := by
    apply (Pi.basisFun ℚ (LawrenceKrammerIndex n)).ext
    intro q
    have hbv : (Pi.basisFun ℚ (LawrenceKrammerIndex n)) q = basisVec ℚ q := by
      simp [basisVec, Pi.basisFun_apply]
    rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.proj_apply, hbv]
    rcases index_cases_single k q with rfl | ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩ |
        ⟨j', hj', rfl⟩ | ⟨hi', hj'⟩ | hdisj
    · rw [lkGen_adj, zero_smul]
      simp [basisVec, LawrenceKrammerIndex.ext_iff, h1]
    · rw [lkGen_lt_eq 0 k hi']
      simp [basisVec, LawrenceKrammerIndex.ext_iff, h3, h4]
    · rw [lkGen_lt_succ 0 k hi', zero_smul, sub_zero]
      simp [basisVec, LawrenceKrammerIndex.ext_iff, h3, h4]
    · rw [lkGen_eq_gt 0 k hj', zero_smul, sub_zero]
      simp [basisVec, LawrenceKrammerIndex.ext_iff, h1, h2]
    · rw [lkGen_succ_gt 0 k hj']
      simp [basisVec, LawrenceKrammerIndex.ext_iff, h1, h2]
    · rw [lkGen_cross 0 k q hi' hj', zero_smul, add_zero]
    · rw [lkGen_disjoint 0 k q hdisj]
  exact congrArg (fun f : (LawrenceKrammerIndex n → ℚ) →ₗ[ℚ] ℚ ↦ f v) hlin

/-- `lawrenceKrammerGen (0 : ℚ) k` preserves coordinatewise non-negativity. -/
theorem lawrenceKrammerZero_nonneg {n : ℕ} (k : Fin (n - 1)) {v : LawrenceKrammerIndex n → ℚ}
    (hv : ∀ p, 0 ≤ v p) (p : LawrenceKrammerIndex n) :
    0 ≤ lawrenceKrammerGen (0 : ℚ) k v p := by
  rcases index_cases_single k p with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ |
      ⟨j, hj, rfl⟩ | ⟨hi, hj⟩ | hdisj
  · rw [lkZero_apply_adj]
  · rw [lkZero_apply_lt_eq k v hi]
    linarith [hv ⟨i, strand k, hi⟩, hv ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩]
  · rw [lkZero_apply_lt_succ k v hi]
    linarith [hv ⟨i, strand k, hi⟩]
  · rw [lkZero_apply_eq_gt k v hj]
    linarith [hv ⟨strandSucc k, j, hj⟩]
  · rw [lkZero_apply_succ_gt k v hj]
    linarith [hv ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩, hv ⟨strandSucc k, j, hj⟩]
  · rw [lkZero_apply_other k v p (ne_of_lt hi) (ne_of_lt (lt_trans hi (strand_lt_strandSucc k)))
      (ne_of_gt (lt_trans (strand_lt_strandSucc k) hj)) (ne_of_gt hj)]
    exact hv p
  · rcases hdisj with hlt | hgt
    · rw [lkZero_apply_other k v p (ne_of_lt (lt_trans p.lt hlt))
        (ne_of_lt (lt_trans (lt_trans p.lt hlt) (strand_lt_strandSucc k)))
        (ne_of_lt hlt) (ne_of_lt (lt_trans hlt (strand_lt_strandSucc k)))]
      exact hv p
    · rw [lkZero_apply_other k v p (ne_of_gt (lt_trans (strand_lt_strandSucc k) hgt))
        (ne_of_gt hgt) (ne_of_gt (lt_trans (lt_trans (strand_lt_strandSucc k) hgt) p.lt))
        (ne_of_gt (lt_trans hgt p.lt))]
      exact hv p

/-- For a non-negative vector `v : LawrenceKrammerIndex n → ℚ`, the zero coordinates of
`lawrenceKrammerGen (0 : ℚ) k v` are given precisely by `zeroSetStep k {q | v q = 0}`. -/
theorem lawrenceKrammerZero_eq_zero_iff {n : ℕ} (k : Fin (n - 1))
    {v : LawrenceKrammerIndex n → ℚ} (hv : ∀ p, 0 ≤ v p) (p : LawrenceKrammerIndex n) :
    lawrenceKrammerGen (0 : ℚ) k v p = 0 ↔ p ∈ zeroSetStep k {q | v q = 0} := by
  rcases index_cases_single k p with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ |
      ⟨j, hj, rfl⟩ | ⟨hi, hj⟩ | hdisj
  · rw [lkZero_apply_adj]
    simp [mem_zeroSetStep_adj]
  · rw [lkZero_apply_lt_eq k v hi, mem_zeroSetStep_lt_eq k _ hi]
    simp only [Set.mem_ofPred_eq]
    have ha := hv ⟨i, strand k, hi⟩
    have hb := hv ⟨i, strandSucc k, lt_trans hi (strand_lt_strandSucc k)⟩
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  · rw [lkZero_apply_lt_succ k v hi, mem_zeroSetStep_lt_succ k _ hi]
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [lkZero_apply_eq_gt k v hj, mem_zeroSetStep_eq_gt k _ hj]
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [lkZero_apply_succ_gt k v hj, mem_zeroSetStep_succ_gt k _ hj]
    simp only [Set.mem_ofPred_eq]
    have ha := hv ⟨strand k, j, lt_trans (strand_lt_strandSucc k) hj⟩
    have hb := hv ⟨strandSucc k, j, hj⟩
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  · rw [lkZero_apply_other k v p (ne_of_lt hi) (ne_of_lt (lt_trans hi (strand_lt_strandSucc k)))
      (ne_of_gt (lt_trans (strand_lt_strandSucc k) hj)) (ne_of_gt hj),
      mem_zeroSetStep_other k _ p (ne_of_lt hi) (ne_of_lt (lt_trans hi (strand_lt_strandSucc k)))
      (ne_of_gt (lt_trans (strand_lt_strandSucc k) hj)) (ne_of_gt hj)]
    rfl
  · rcases hdisj with hlt | hgt
    · rw [lkZero_apply_other k v p (ne_of_lt (lt_trans p.lt hlt))
        (ne_of_lt (lt_trans (lt_trans p.lt hlt) (strand_lt_strandSucc k)))
        (ne_of_lt hlt) (ne_of_lt (lt_trans hlt (strand_lt_strandSucc k))),
        mem_zeroSetStep_other k _ p (ne_of_lt (lt_trans p.lt hlt))
        (ne_of_lt (lt_trans (lt_trans p.lt hlt) (strand_lt_strandSucc k)))
        (ne_of_lt hlt) (ne_of_lt (lt_trans hlt (strand_lt_strandSucc k)))]
      rfl
    · rw [lkZero_apply_other k v p (ne_of_gt (lt_trans (strand_lt_strandSucc k) hgt))
        (ne_of_gt hgt) (ne_of_gt (lt_trans (lt_trans (strand_lt_strandSucc k) hgt) p.lt))
        (ne_of_gt (lt_trans hgt p.lt)),
        mem_zeroSetStep_other k _ p (ne_of_gt (lt_trans (strand_lt_strandSucc k) hgt))
        (ne_of_gt hgt) (ne_of_gt (lt_trans (lt_trans (strand_lt_strandSucc k) hgt) p.lt))
        (ne_of_gt (lt_trans hgt p.lt))]
      rfl

/-- Mapping the matrix of `lawrenceKrammerGen t₁ k` along a `ℚ`-algebra homomorphism
`f : R₁ →+* R₂` yields the matrix of `lawrenceKrammerGen (f t₁) k`. -/
theorem map_lawrenceKrammerMatrix {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →+* R₂)
    (hf : ∀ q : ℚ, f (algebraMap ℚ R₁ q) = algebraMap ℚ R₂ q)
    (t : R₁) {n : ℕ} (k : Fin (n - 1)) :
    (lawrenceKrammerMatrix t k).map f = lawrenceKrammerMatrix (f t) k := by
  ext p q
  simp only [Matrix.map_apply, lawrenceKrammerMatrix, LinearMap.toMatrix'_apply]
  have h1 : Pi.single q (1 : R₁) = basisVec R₁ q := rfl
  have h2 : Pi.single q (1 : R₂) = basisVec R₂ q := rfl
  rw [h1, h2]
  have hmap_bv : ∀ r : LawrenceKrammerIndex n,
      f (basisVec R₁ r p) = basisVec R₂ r p := by
    intro r
    simp only [basisVec, Pi.single_apply]
    split_ifs <;> simp
  rcases index_cases_single k q with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ |
      ⟨j, hj, rfl⟩ | ⟨hi, hj⟩ | hdisj
  · rw [lkGen_adj, lkGen_adj]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hmap_bv]
  · rw [lkGen_lt_eq t k hi, lkGen_lt_eq (f t) k hi]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, hf, hmap_bv]
  · rw [lkGen_lt_succ t k hi, lkGen_lt_succ (f t) k hi]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hmap_bv]
  · rw [lkGen_eq_gt t k hj, lkGen_eq_gt (f t) k hj]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hmap_bv]
  · rw [lkGen_succ_gt t k hj, lkGen_succ_gt (f t) k hj]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, hf, hmap_bv]
  · rw [lkGen_cross _ _ _ hi hj, lkGen_cross _ _ _ hi hj]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, hmap_bv]
  · rw [lkGen_disjoint _ _ _ hdisj, lkGen_disjoint _ _ _ hdisj]
    exact hmap_bv q

end ZeroSetDynamics

end BraidGroup

end PaperLib
