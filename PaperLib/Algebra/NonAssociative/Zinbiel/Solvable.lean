/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.Zinbiel.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.List.Perm.Subperm
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Zinbiel Solvability, Dzhumadil'daev–Tulenbaev Theorem, and Divided-Power Models

Formal magma word evaluation, derived filtration bounds, inheritance of nilpotency and solvability
under subalgebras, surjective homomorphisms, and quotients, the characteristic-free
Dzhumadil'daev–Tulenbaev theorem that every finite-dimensional Zinbiel algebra over an arbitrary
field is right-nilpotent and solvable, and the infinite-dimensional and truncated divided-power
Zinbiel algebra models.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Zinbiel.MagmaWord`, `Zinbiel.MagmaWord.length`, `Zinbiel.MagmaWord.eval`: binary parenthesized
  magma words and their evaluation.
- `Zinbiel.derivedSeriesSubalgebra`: steps of the derived series bundled as non-unital
  subalgebras.
- `Zinbiel.symmLeft`: left symmetrized multiplication `x ↦ symmMul a x` as a linear endomorphism.
- `DividedPowerZinbiel`, `DividedPowerZinbiel.basisElem`, `DividedPowerZinbiel.stdBasis`:
  infinite-dimensional divided-power Zinbiel algebra `𝒟_R = ⨁_{m : ℕ} R e_m`.
- `TruncatedDividedPowerZinbiel`, `TruncatedDividedPowerZinbiel.basisElem`,
  `TruncatedDividedPowerZinbiel.stdBasis`: finite-dimensional `d`-truncated divided-power Zinbiel
  algebra `𝒟_R^{(d)} = R^d`.

## Main results

- `Zinbiel.eval_mem_leftPower`, `Zinbiel.derivedSeries_le_rightPowerSeries`,
  `Zinbiel.derivedSeries_le_leftPower`, `Zinbiel.isSolvable_of_isRightNilpotent`,
  `Zinbiel.isSolvable_of_isNilpotent`: filtration containment bounds and solvability from
  right-nilpotency or nilpotency.
- `Zinbiel.isSolvable_subalgebra`, `Zinbiel.isNilpotent_subalgebra`,
  `Zinbiel.isSolvable_of_surjective`, `Zinbiel.isNilpotent_of_surjective`,
  `Zinbiel.isSolvable_quotient`, `Zinbiel.isNilpotent_quotient`: inheritance of solvability and
  nilpotency under subalgebras, morphisms, and quotients.
- `Zinbiel.exists_symmPow_eq_zero`, `Zinbiel.exists_uniform_symmMul_eq_zero`,
  `Zinbiel.exists_rightPowerSeries_eq_bot`, `Zinbiel.isRightNilpotent_of_finiteDimensional`,
  `Zinbiel.isSolvable_of_finiteDimensional`: characteristic-free Dzhumadil'daev–Tulenbaev theorem.
- `DividedPowerZinbiel.not_isSolvable`, `DividedPowerZinbiel.not_isNilpotent`: non-solvability
  and non-nilpotency of `DividedPowerZinbiel R` in characteristic zero.
- `TruncatedDividedPowerZinbiel.leftPower_eq_span`, `TruncatedDividedPowerZinbiel.isNilpotent`,
  `TruncatedDividedPowerZinbiel.exists_mul_ne_comm`,
  `TruncatedDividedPowerZinbiel.exists_mul_assoc_ne`: exact left-power filtration, nilpotency,
  non-commutativity, and non-associativity of `TruncatedDividedPowerZinbiel R d`.

## References

* A. S. Dzhumadil'daev and K. M. Tulenbaev, *Nilpotency of Zinbiel algebras*,
  *Journal of Dynamical and Control Systems* **11** (2005), no. 2, 195–213,
  doi:10.1007/s10883-005-4170-1.
* J.-L. Loday, *Cup-product for Leibniz cohomology and dual Leibniz algebras*,
  *Mathematica Scandinavica* **77** (1995), no. 2, 189–196,
  doi:10.7146/math.scand.a-12560.
* J.-L. Loday, *Dialgebras*, in *Dialgebras and Related Operads*, Lecture Notes in Mathematics
  **1763**, Springer-Verlag, Berlin, 2001, doi:10.1007/3-540-45328-8_2.
* David A. Towers, *Zinbiel algebras are nilpotent*, arXiv:2202.12026 (2022) (source licensed
  under CC BY 4.0).

## Tags

Zinbiel algebra, dual Leibniz algebra, solvable algebra, nilpotent algebra,
Dzhumadil'daev-Tulenbaev theorem, divided powers
-/

public section

/-! ### 1. Formal magma words, derived filtration bounds, and inheritance -/

namespace Zinbiel

/-- Binary parenthesized magma words over an alphabet `α`. -/
inductive MagmaWord (α : Type*) where
  /-- A single generator leaf. -/
  | leaf (x : α)
  /-- A formal binary product of two magma words. -/
  | mul (w₁ w₂ : MagmaWord α) deriving DecidableEq

namespace MagmaWord
/-- Default inhabited magma word from an inhabited alphabet. -/
instance instInhabited {α : Type*} [Inhabited α] : Inhabited (MagmaWord α) := ⟨.leaf default⟩

/-- Number of leaves in a binary parenthesized magma word. -/
@[expose]
def length {α : Type*} : MagmaWord α → ℕ | leaf _ => 1 | mul w₁ w₂ => w₁.length + w₂.length

/-- Length of a single leaf magma word is `1`. -/
@[simp, grind =] theorem length_leaf {α : Type*} (x : α) : (leaf x).length = 1 := rfl

/-- Length of a formal product of magma words is the sum of their lengths. -/
@[simp, grind =] theorem length_mul {α : Type*} (w₁ w₂ : MagmaWord α) :
    (mul w₁ w₂).length = w₁.length + w₂.length := rfl

/-- Every magma word has length at least `1`. -/
theorem one_le_length {α : Type*} (w : MagmaWord α) : 1 ≤ w.length := by
  induction w with | leaf _ => exact le_rfl | mul _ _ ih₁ _ => rw [length_mul]; omega

/-- Every magma word has strictly positive length. -/
theorem length_pos {α : Type*} (w : MagmaWord α) : 0 < w.length := w.one_le_length

/-- Evaluation of a binary parenthesized magma word in a magma `Z`. -/
@[expose]
def eval {Z : Type*} [Mul Z] : MagmaWord Z → Z | leaf x => x | mul w₁ w₂ => w₁.eval * w₂.eval

/-- Evaluation of a leaf magma word is the element itself. -/
@[simp, grind =] theorem eval_leaf {Z : Type*} [Mul Z] (x : Z) : (leaf x).eval = x := rfl

/-- Evaluation of a formal product of magma words is the product of their evaluations. -/
@[simp, grind =] theorem eval_mul {Z : Type*} [Mul Z] (w₁ w₂ : MagmaWord Z) :
    (mul w₁ w₂).eval = w₁.eval * w₂.eval := rfl
end MagmaWord

section WordFiltration
variable (R : Type*) {Z : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
  [Module R Z] [IsScalarTower R Z Z]

/-- Every magma word `w` in elements of a Zinbiel algebra `Z` evaluates into
`leftPower R Z (w.length - 1)`. -/
theorem eval_mem_leftPower (w : MagmaWord Z) : w.eval ∈ leftPower R Z (w.length - 1) := by
  induction w with
  | leaf x => rw [MagmaWord.length_leaf, Nat.sub_self, leftPower_zero]; exact Submodule.mem_top
  | mul w₁ w₂ ih₁ ih₂ =>
    have hlen : (MagmaWord.mul w₁ w₂).length - 1 = (w₁.length - 1) + (w₂.length - 1) + 1 := by
      have := w₁.one_le_length; have := w₂.one_le_length; rw [MagmaWord.length_mul]; omega
    rw [MagmaWord.eval_mul, hlen]
    exact mulSubmodule_leftPower_le R Z _ _ (NonAssocAlgebra.mul_mem_mulSubmodule ih₁ ih₂)

/-- If `leftPower R Z n = ⊥`, then every parenthesized magma word of length at least `n + 1`
evaluates to `0`. -/
theorem eval_eq_zero_of_leftPower_eq_bot {n : ℕ} (hn : leftPower R Z n = ⊥)
    (w : MagmaWord Z) (hw : n + 1 ≤ w.length) : w.eval = 0 :=
  (Submodule.mem_bot R).mp
    (hn ▸ leftPower_antitone R Z (by omega) (eval_mem_leftPower R w))

/-- If `NonAssocAlgebra.lowerPower R Z m = ⊥` with `1 ≤ m`, then every parenthesized magma word of
length at least `m` evaluates to `0`. -/
theorem eval_eq_zero_of_lowerPower_eq_bot {m : ℕ} (hm : 1 ≤ m)
    (hbot : NonAssocAlgebra.lowerPower R Z m = ⊥) (w : MagmaWord Z) (hw : m ≤ w.length) :
    w.eval = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact eval_eq_zero_of_leftPower_eq_bot R (by rwa [leftPower_eq_lowerPower]) w hw
end WordFiltration

section DerivedFiltration
variable (R Z : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring Z] [Module R Z]

/-- The derived series `NonAssocAlgebra.derivedSeries R Z` is antitone. -/
theorem derivedSeries_antitone : Antitone (NonAssocAlgebra.derivedSeries R Z) :=
  antitone_nat_of_succ_le fun k ↦ by
    induction k with
    | zero => rw [NonAssocAlgebra.derivedSeries_zero]; exact le_top
    | succ k ih =>
      rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_succ]
      exact NonAssocAlgebra.mulSubmodule_mono ih ih

/-- Each step `NonAssocAlgebra.derivedSeries R Z k` as a non-unital `R`-subalgebra of `Z`. -/
@[expose]
def derivedSeriesSubalgebra (k : ℕ) : NonUnitalSubalgebra R Z :=
  (NonAssocAlgebra.derivedSeries R Z k).toNonUnitalSubalgebra fun _ _ hx hy ↦
    derivedSeries_antitone R Z (Nat.le_succ k)
      (by rw [NonAssocAlgebra.derivedSeries_succ]; exact NonAssocAlgebra.mul_mem_mulSubmodule hx hy)

/-- Underlying submodule of `derivedSeriesSubalgebra R Z k`. -/
@[simp, grind =] theorem toSubmodule_derivedSeriesSubalgebra (k : ℕ) :
    (derivedSeriesSubalgebra R Z k).toSubmodule = NonAssocAlgebra.derivedSeries R Z k := rfl

/-- Membership characterization for `derivedSeriesSubalgebra R Z k`. -/
@[simp, grind =] theorem mem_derivedSeriesSubalgebra {k : ℕ} {x : Z} :
    x ∈ derivedSeriesSubalgebra R Z k ↔ x ∈ NonAssocAlgebra.derivedSeries R Z k := Iff.rfl

/-- The subalgebra-valued derived series `derivedSeriesSubalgebra R Z` is antitone. -/
theorem derivedSeriesSubalgebra_antitone : Antitone (derivedSeriesSubalgebra R Z) :=
  fun _ _ h ↦ derivedSeries_antitone R Z h

/-- Bridge between `Zinbiel.rightPowerSeries R Z k` and `NonAssocAlgebra.rightPower R Z (k + 1)`. -/
theorem rightPowerSeries_eq_rightPower (k : ℕ) :
    rightPowerSeries R Z k = NonAssocAlgebra.rightPower R Z (k + 1) := by
  induction k with
  | zero => rw [rightPowerSeries_zero, zero_add, NonAssocAlgebra.rightPower_one]
  | succ k ih => rw [rightPowerSeries_succ, NonAssocAlgebra.rightPower_succ R Z (by omega), ih]

/-- For every `k : ℕ`, `NonAssocAlgebra.derivedSeries R Z k ≤ rightPowerSeries R Z k`. -/
theorem derivedSeries_le_rightPowerSeries (k : ℕ) :
    NonAssocAlgebra.derivedSeries R Z k ≤ rightPowerSeries R Z k := by
  induction k with
  | zero => rw [NonAssocAlgebra.derivedSeries_zero, rightPowerSeries_zero]
  | succ k ih =>
    rw [NonAssocAlgebra.derivedSeries_succ, rightPowerSeries_succ]
    exact NonAssocAlgebra.mulSubmodule_mono ih le_top

/-- Every right-nilpotent non-associative `R`-algebra is solvable. -/
theorem isSolvable_of_isRightNilpotent (h : NonAssocAlgebra.IsRightNilpotent R Z) :
    NonAssocAlgebra.IsSolvable R Z := by
  rw [NonAssocAlgebra.isRightNilpotent_iff] at h; rw [NonAssocAlgebra.isSolvable_iff]
  obtain ⟨k, hk, hbot⟩ := h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨m, le_bot_iff.mp ((derivedSeries_le_rightPowerSeries R Z m).trans
    ((rightPowerSeries_eq_rightPower R Z m).symm ▸ hbot).le)⟩

/-- Every nilpotent non-associative `R`-algebra is solvable. -/
theorem isSolvable_of_isNilpotent (h : NonAssocAlgebra.IsNilpotent R Z) :
    NonAssocAlgebra.IsSolvable R Z := isSolvable_of_isRightNilpotent R Z h.isRightNilpotent

/-- Exponential containment of the derived series in the left-power filtration of a Zinbiel
algebra: `Z^{(k)} ≤ γ_{2^k - 1}(Z)`. -/
theorem derivedSeries_le_leftPower [IsZinbiel Z] [IsScalarTower R Z Z] (k : ℕ) :
    NonAssocAlgebra.derivedSeries R Z k ≤ leftPower R Z (2 ^ k - 1) := by
  induction k with
  | zero => simp [NonAssocAlgebra.derivedSeries_zero, leftPower_zero]
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [NonAssocAlgebra.derivedSeries_succ,
      show 2 ^ (k + 1) - 1 = (2 ^ k - 1) + (2 ^ k - 1) + 1 by rw [Nat.pow_succ]; omega]
    exact (NonAssocAlgebra.mulSubmodule_mono ih ih).trans (mulSubmodule_leftPower_le R Z _ _)
end DerivedFiltration

section SeriesInheritance
variable {R Z W : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring Z] [Module R Z]
  [NonUnitalNonAssocSemiring W] [Module R W]

/-- Image of `derivedSeries R Z k` under a non-unital `R`-algebra homomorphism `f` is contained
in `derivedSeries R W k`. -/
theorem derivedSeries_map_le (f : Z →ₙₐ[R] W) (k : ℕ) :
    (NonAssocAlgebra.derivedSeries R Z k).map (f : Z →ₗ[R] W) ≤
      NonAssocAlgebra.derivedSeries R W k := by
  induction k with
  | zero =>
    rw [NonAssocAlgebra.derivedSeries_zero, NonAssocAlgebra.derivedSeries_zero]; exact le_top
  | succ k ih =>
    rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_succ,
      NonAssocAlgebra.mulSubmodule_map_hom]
    exact NonAssocAlgebra.mulSubmodule_mono ih ih

/-- Surjective non-unital `R`-algebra homomorphisms preserve the derived series. -/
theorem derivedSeries_map_surjective (f : Z →ₙₐ[R] W) (hf : Function.Surjective f) (k : ℕ) :
    (NonAssocAlgebra.derivedSeries R Z k).map (f : Z →ₗ[R] W) =
      NonAssocAlgebra.derivedSeries R W k := by
  induction k with
  | zero =>
    rw [NonAssocAlgebra.derivedSeries_zero, NonAssocAlgebra.derivedSeries_zero, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]
  | succ k ih =>
    rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_succ,
      NonAssocAlgebra.mulSubmodule_map_hom, ih]

/-- Image of `lowerPower R Z k` (`k ≥ 1`) under a non-unital `R`-algebra homomorphism `f` is
contained in `lowerPower R W k`. -/
theorem lowerPower_map_le (f : Z →ₙₐ[R] W) {k : ℕ} (hk : 1 ≤ k) :
    (NonAssocAlgebra.lowerPower R Z k).map (f : Z →ₗ[R] W) ≤
      NonAssocAlgebra.lowerPower R W k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rcases m with _ | m
    · rw [zero_add, NonAssocAlgebra.lowerPower_one, NonAssocAlgebra.lowerPower_one]; exact le_top
    · rw [NonAssocAlgebra.lowerPower_eq_iSup R Z (by omega),
        NonAssocAlgebra.lowerPower_eq_iSup R W (by omega), Submodule.map_iSup]
      refine iSup_le fun i ↦ ?_; rw [Submodule.map_iSup]; refine iSup_le fun hi ↦ ?_
      simp only [Finset.mem_Ico] at hi; rw [NonAssocAlgebra.mulSubmodule_map_hom]
      refine le_trans (NonAssocAlgebra.mulSubmodule_mono (ih i (by omega) hi.1)
        (ih (m + 1 + 1 - i) (by omega) (by omega))) ?_
      exact le_iSup₂ (f := fun j _ ↦ NonAssocAlgebra.mulSubmodule R
        (NonAssocAlgebra.lowerPower R W j) (NonAssocAlgebra.lowerPower R W (m + 1 + 1 - j))) i
        (Finset.mem_Ico.mpr hi)

/-- Surjective non-unital `R`-algebra homomorphisms preserve `lowerPower` for indices `k ≥ 1`. -/
theorem lowerPower_map_surjective (f : Z →ₙₐ[R] W) (hf : Function.Surjective f) {k : ℕ}
    (hk : 1 ≤ k) :
    (NonAssocAlgebra.lowerPower R Z k).map (f : Z →ₗ[R] W) =
      NonAssocAlgebra.lowerPower R W k := by
  refine le_antisymm (lowerPower_map_le f hk) ?_
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rcases m with _ | m
    · rw [zero_add, NonAssocAlgebra.lowerPower_one, NonAssocAlgebra.lowerPower_one,
        Submodule.map_top, LinearMap.range_eq_top.mpr hf]
    · rw [NonAssocAlgebra.lowerPower_eq_iSup R Z (by omega),
        NonAssocAlgebra.lowerPower_eq_iSup R W (by omega)]
      refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
      have hstep := NonAssocAlgebra.mulSubmodule_mono (ih i (by omega) hi.1)
        (ih (m + 1 + 1 - i) (by omega) (by omega))
      rw [← NonAssocAlgebra.mulSubmodule_map_hom] at hstep
      refine le_trans hstep (Submodule.map_mono ?_)
      exact le_iSup₂ (f := fun j _ ↦ NonAssocAlgebra.mulSubmodule R
        (NonAssocAlgebra.lowerPower R Z j) (NonAssocAlgebra.lowerPower R Z (m + 1 + 1 - j)))
        i (Finset.mem_Ico.mpr hi)

/-- Solvability pulls back along injective non-unital `R`-algebra homomorphisms. -/
theorem isSolvable_of_injective (f : Z →ₙₐ[R] W) (hf : Function.Injective f)
    (h : NonAssocAlgebra.IsSolvable R W) : NonAssocAlgebra.IsSolvable R Z := by
  rw [NonAssocAlgebra.isSolvable_iff] at h ⊢; obtain ⟨k, hbot⟩ := h
  refine ⟨k, (Submodule.eq_bot_iff _).mpr fun x hx ↦ hf ?_⟩
  rw [map_zero]
  exact (Submodule.mem_bot R).mp (hbot ▸ derivedSeries_map_le f k (Submodule.mem_map_of_mem hx))

/-- Nilpotency pulls back along injective non-unital `R`-algebra homomorphisms. -/
theorem isNilpotent_of_injective (f : Z →ₙₐ[R] W) (hf : Function.Injective f)
    (h : NonAssocAlgebra.IsNilpotent R W) : NonAssocAlgebra.IsNilpotent R Z := by
  rw [NonAssocAlgebra.isNilpotent_iff] at h ⊢; obtain ⟨k, hk, hbot⟩ := h
  refine ⟨k, hk, (Submodule.eq_bot_iff _).mpr fun x hx ↦ hf ?_⟩
  rw [map_zero]
  exact (Submodule.mem_bot R).mp (hbot ▸ lowerPower_map_le f hk (Submodule.mem_map_of_mem hx))

/-- Solvability pushes forward along surjective non-unital `R`-algebra homomorphisms. -/
theorem isSolvable_of_surjective (f : Z →ₙₐ[R] W) (hf : Function.Surjective f)
    (h : NonAssocAlgebra.IsSolvable R Z) : NonAssocAlgebra.IsSolvable R W := by
  rw [NonAssocAlgebra.isSolvable_iff] at h ⊢; obtain ⟨k, hbot⟩ := h
  exact ⟨k, by rw [← derivedSeries_map_surjective f hf k, hbot, Submodule.map_bot]⟩

/-- Nilpotency pushes forward along surjective non-unital `R`-algebra homomorphisms. -/
theorem isNilpotent_of_surjective (f : Z →ₙₐ[R] W) (hf : Function.Surjective f)
    (h : NonAssocAlgebra.IsNilpotent R Z) : NonAssocAlgebra.IsNilpotent R W := by
  rw [NonAssocAlgebra.isNilpotent_iff] at h ⊢; obtain ⟨k, hk, hbot⟩ := h
  exact ⟨k, hk, by rw [← lowerPower_map_surjective f hf hk, hbot, Submodule.map_bot]⟩

/-- Every non-unital `R`-subalgebra of a solvable algebra is solvable. -/
theorem isSolvable_subalgebra (S : NonUnitalSubalgebra R Z) (h : NonAssocAlgebra.IsSolvable R Z) :
    NonAssocAlgebra.IsSolvable R S :=
  isSolvable_of_injective (NonUnitalSubalgebraClass.subtype S)
    (NonUnitalSubalgebraClass.subtype_injective S) h

/-- Every non-unital `R`-subalgebra of a nilpotent algebra is nilpotent. -/
theorem isNilpotent_subalgebra (S : NonUnitalSubalgebra R Z) (h : NonAssocAlgebra.IsNilpotent R Z) :
    NonAssocAlgebra.IsNilpotent R S :=
  isNilpotent_of_injective (NonUnitalSubalgebraClass.subtype S)
    (NonUnitalSubalgebraClass.subtype_injective S) h
end SeriesInheritance

section QuotientInheritance
variable {R Z : Type*} [CommRing R] [NonUnitalNonAssocRing Z] [Module R Z]
  [IsScalarTower R Z Z] [SMulCommClass R Z Z]

/-- Every quotient `I.Quotient` of a solvable algebra by a two-sided `ZinbielIdeal` is solvable. -/
theorem isSolvable_quotient (I : ZinbielIdeal R Z) (h : NonAssocAlgebra.IsSolvable R Z) :
    NonAssocAlgebra.IsSolvable R I.Quotient := isSolvable_of_surjective I.mkQ I.mkQ_surjective h

/-- Every quotient `I.Quotient` of a nilpotent algebra by a two-sided `ZinbielIdeal` is
nilpotent. -/
theorem isNilpotent_quotient (I : ZinbielIdeal R Z) (h : NonAssocAlgebra.IsNilpotent R Z) :
    NonAssocAlgebra.IsNilpotent R I.Quotient := isNilpotent_of_surjective I.mkQ I.mkQ_surjective h
end QuotientInheritance

/-! ### 2. Dzhumadil'daev–Tulenbaev Solvability Theorem -/

section SymmLeft
variable (R : Type*) {Z : Type*} [Semiring R] [NonUnitalNonAssocSemiring Z] [Module R Z]
  [IsScalarTower R Z Z] [SMulCommClass R Z Z]

/-- Left symmetrized multiplication `x ↦ symmMul a x` as an `R`-linear endomorphism of `Z`. -/
@[expose]
def symmLeft (a : Z) : Z →ₗ[R] Z where
  toFun x := symmMul a x; map_add' x y := symmMul_add a x y; map_smul' r x := symmMul_smul r a x

/-- Definitional unfolding of `symmLeft R a`. -/
theorem symmLeft_def (a : Z) :
    symmLeft R a =
      { toFun := fun x ↦ symmMul a x
        map_add' := symmMul_add a
        map_smul' := fun r x ↦ symmMul_smul r a x } := rfl

/-- Evaluation of `symmLeft R a` at `x` equals `symmMul a x`. -/
@[simp, grind =] theorem symmLeft_apply (a x : Z) : symmLeft R a x = symmMul a x := rfl

/-- Iterates of `symmLeft R a` act by left symmetrized multiplication by `symmPow a k`. -/
theorem symmLeft_pow_apply [IsZinbiel Z] (a x : Z) {k : ℕ} (hk : 1 ≤ k) :
    ((symmLeft R a) ^ k) x = symmMul (symmPow a k) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => rw [zero_add, pow_one, symmLeft_apply, symmPow_one]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ', mul_apply_eq_comp, symmLeft_apply,
      ih, ← symmMul_assoc, ← symmPow_succ a (Nat.succ_pos m)]

/-- Evaluating `(symmLeft R a) ^ k` at `a` yields `symmPow a (k + 1)` for `k ≥ 1`. -/
theorem symmLeft_pow_self [IsZinbiel Z] (a : Z) {k : ℕ} (hk : 1 ≤ k) :
    ((symmLeft R a) ^ k) a = symmPow a (k + 1) := by
  rw [symmLeft_pow_apply R a a hk, symmMul_comm, symmPow_succ a hk]

private lemma symmLeft_pow_symmMul [IsZinbiel Z] (a u v : Z) (k : ℕ) :
    ((symmLeft R a) ^ k) (symmMul u v) = symmMul (((symmLeft R a) ^ k) u) v := by
  rcases k with _ | k
  · rfl
  · rw [symmLeft_pow_apply R a _ (by omega), symmLeft_pow_apply R a _ (by omega), symmMul_assoc]
end SymmLeft

section DzhumadildaevTulenbaev

private lemma exists_pos_eq_succ_of_antitone {f : ℕ → ℕ} (hf : ∀ k : ℕ, f (k + 1) ≤ f k) :
    ∃ k ≥ 1, f (k + 1) = f k := by
  by_contra h; push Not at h
  have hlt : ∀ k ≥ 1, f (k + 1) + 1 ≤ f k := fun k hk ↦ Nat.lt_of_le_of_ne (hf k) (h k hk)
  have hbound : ∀ n : ℕ, f (n + 1) + n ≤ f 1 := fun n ↦ by
    induction n with | zero => simp | succ n ih => have := hlt (n + 1) (by omega); omega
  have := hbound (f 1 + 1); omega

private lemma foldl_symmMul_symmMul {Z : Type*} [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
    (x y : Z) (bs : List Z) : bs.foldl symmMul (symmMul x y) = symmMul x (bs.foldl symmMul y) := by
  induction bs generalizing y with
  | nil => rfl
  | cons z bs ih => simp only [List.foldl_cons]; rw [symmMul_assoc, ih (symmMul y z)]

private lemma foldl_symmMul_zero_left {Z : Type*} [NonUnitalNonAssocSemiring Z] (bs : List Z) :
    bs.foldl symmMul (0 : Z) = 0 := by
  induction bs with | nil => rfl | cons b bs ih => simp only [List.foldl_cons, zero_symmMul, ih]

private lemma sum_symmMul {ι Z : Type*} [NonUnitalNonAssocSemiring Z] (s : Finset ι) (f : ι → Z)
    (v : Z) : symmMul (∑ i ∈ s, f i) v = ∑ i ∈ s, symmMul (f i) v := by
  simp only [symmMul_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]

private def headTailFold {ι Z : Type*} [Zero Z] [Add Z] [Mul Z] (f : ι → Z) : List ι → Z
  | [] => 0
  | i :: is => (is.map f).foldl symmMul (f i)

private lemma foldl_symmMul_perm {ι Z : Type*} [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
    (f : ι → Z) {l₁ l₂ : List ι} (h : l₁.Perm l₂) (z : Z) :
    (l₁.map f).foldl symmMul z = (l₂.map f).foldl symmMul z := by
  induction h generalizing z with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.foldl_cons]; exact ih _
  | swap x y l =>
    simp only [List.map_cons, List.foldl_cons]
    rw [symmMul_assoc, symmMul_comm (f y) (f x), ← symmMul_assoc]
  | trans _ _ ih₁ ih₂ => exact (ih₁ z).trans (ih₂ z)

private lemma headTailFold_perm {ι Z : Type*} [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
    (f : ι → Z) {l₁ l₂ : List ι} (h : l₁.Perm l₂) : headTailFold f l₁ = headTailFold f l₂ := by
  induction h with
  | nil => rfl
  | cons x h _ => simp only [headTailFold]; exact foldl_symmMul_perm f h (f x)
  | swap x y l => simp only [headTailFold, List.map_cons, List.foldl_cons, symmMul_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma foldl_symmMul_replicate {Z : Type*} [NonUnitalNonAssocSemiring Z]
    (z : Z) (m : ℕ) : (List.replicate m z).foldl symmMul z = symmPow z (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ', List.foldl_concat, ih, symmMul_comm,
      ← symmPow_succ z (Nat.succ_pos m)]

private lemma list_sum_count_eq_length {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List ι) :
    ∑ i : ι, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq, Finset.sum_add_distrib, ih]
    rw [add_left_cancel_iff, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma exists_le_count_of_length_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} (hm : ∀ i : ι, 1 ≤ m i) {l : List ι} (hl : l.length = 1 + ∑ i : ι, (m i - 1)) :
    ∃ i : ι, m i ≤ l.count i := by
  by_contra h; push Not at h
  have hle : ∑ i : ι, l.count i ≤ ∑ i : ι, (m i - 1) :=
    Finset.sum_le_sum fun i _ ↦ by have := h i; have := hm i; omega
  rw [list_sum_count_eq_length] at hle; omega

private lemma perm_replicate_append_of_le_count {ι : Type*} [DecidableEq ι] {i : ι} {m : ℕ}
    {l : List ι} (h : m ≤ l.count i) : ∃ l' : List ι, l.Perm (List.replicate m i ++ l') := by
  have hsub : List.Subperm (List.replicate m i) l := by
    rw [List.subperm_iff_count]; intro a; rw [List.count_replicate]
    split_ifs with ha
    · rw [beq_iff_eq] at ha; subst ha; exact h
    · exact Nat.zero_le _
  obtain ⟨s, hsperm, hssub⟩ := List.subperm_iff.mp hsub
  obtain ⟨l', hl'⟩ := hssub.exists_perm_append
  exact ⟨l', hsperm.symm.trans hl'⟩

private lemma foldl_symmMul_mem_span_basis {ι F Z : Type*} [Finite ι] [Field F]
    [NonUnitalNonAssocRing Z] [IsZinbiel Z] [Module F Z] [IsScalarTower F Z Z]
    [SMulCommClass F Z Z] (b : Module.Basis ι F Z) (x : Z) (bs : List Z) :
    bs.foldl symmMul x ∈ Submodule.span F {z : Z | ∃ (i₀ : ι) (is : List ι),
      is.length = bs.length ∧ z = (is.map b).foldl symmMul (b i₀)} := by
  have := Fintype.ofFinite ι
  induction bs generalizing x with
  | nil =>
    rw [List.foldl_nil, ← b.sum_repr x]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, [], rfl, rfl⟩)
  | cons y bs ih =>
    rw [List.foldl_cons, foldl_symmMul_symmMul, ← b.sum_repr x, sum_symmMul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_symmMul]; refine Submodule.smul_mem _ _ ?_
    have hsub : Submodule.span F {z : Z | ∃ (i₀ : ι) (is : List ι),
        is.length = bs.length ∧ z = (is.map b).foldl symmMul (b i₀)} ≤
        (Submodule.span F {z : Z | ∃ (i₀ : ι) (is : List ι),
          is.length = (y :: bs).length ∧ z = (is.map b).foldl symmMul (b i₀)}).comap
          (symmLeft F (b i)) := by
      rw [Submodule.span_le]; rintro _ ⟨i₀, is, his, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, symmLeft_apply, ← foldl_symmMul_symmMul]
      exact Submodule.subset_span ⟨i, i₀ :: is, by simpa using his, rfl⟩
    exact hsub (ih y)

section TheoremStatements
variable {F Z : Type*} [Field F] [NonUnitalNonAssocRing Z] [IsZinbiel Z] [Module F Z]
  [IsScalarTower F Z Z] [SMulCommClass F Z Z] [FiniteDimensional F Z]

include F in
/-- **Dzhumadil'daev–Tulenbaev (i)**: in a finite-dimensional Zinbiel algebra over an arbitrary
field, every element `a : Z` is nilpotent in the symmetrized commutative associative algebra
`(Z, ∘)`: there exists `m ≥ 1` with `symmPow a m = 0`. -/
theorem exists_symmPow_eq_zero (a : Z) : ∃ m ≥ 1, symmPow a m = 0 := by
  let L : Z →ₗ[F] Z := symmLeft F a
  let W : ℕ → Submodule F Z := fun k ↦ LinearMap.range (L ^ k)
  have hanti : ∀ k : ℕ, W (k + 1) ≤ W k := by
    rintro k _ ⟨x, rfl⟩; rw [pow_succ, mul_apply_eq_comp]; exact ⟨L x, rfl⟩
  obtain ⟨k, hk1, hfin⟩ := exists_pos_eq_succ_of_antitone
    (f := fun n ↦ Module.finrank F (W n)) fun n ↦ Submodule.finrank_mono (hanti n)
  have hWk : W (k + 1) = W k := Submodule.eq_of_le_of_finrank_eq (hanti k) hfin
  have hWstep : ∀ m : ℕ, W (m + 1) = (W m).map L := fun m ↦ by
    change LinearMap.range (L ^ (m + 1)) = (LinearMap.range (L ^ m)).map L
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
  have hWeq : ∀ j : ℕ, W (k + j) = W k := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [show k + (j + 1) = (k + j) + 1 by omega, hWstep, ih, ← hWstep, hWk]
  have hW2k : W (2 * k + 1) = W k := by simpa [two_mul, Nat.add_assoc] using hWeq (k + 1)
  let T : W k →ₗ[F] W k := (L ^ (k + 1)).restrict fun x _ ↦ hanti k ⟨x, rfl⟩
  have hTsurj : Function.Surjective T := by
    rintro ⟨z, hz⟩
    obtain ⟨u, rfl⟩ := (hW2k.symm ▸ hz : z ∈ W (2 * k + 1))
    refine ⟨⟨(L ^ k) u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
    change (L ^ (k + 1)) ((L ^ k) u) = (L ^ (2 * k + 1)) u
    rw [← mul_apply_eq_comp, ← pow_add, show k + 1 + k = 2 * k + 1 by omega]
  have hTinj : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hTsurj
  let w : Z := symmPow a (k + 1)
  obtain ⟨⟨e, he⟩, heT⟩ := hTsurj ⟨w, ⟨a, symmLeft_pow_self F a hk1⟩⟩
  have hwe : symmMul w e = w := by
    have h1 : (L ^ (k + 1)) e = w := congrArg Subtype.val heT
    rwa [symmLeft_pow_apply F a e (by omega)] at h1
  have hee : symmMul e e ∈ W k := by
    rcases he with ⟨u, hu⟩; rw [← hu]
    exact ⟨symmMul u ((L ^ k) u), symmLeft_pow_symmMul F a u ((L ^ k) u) k⟩
  have hTee : T ⟨symmMul e e, hee⟩ = T ⟨e, he⟩ := Subtype.ext <| by
    change (L ^ (k + 1)) (symmMul e e) = (L ^ (k + 1)) e
    rw [symmLeft_pow_apply F a (symmMul e e) (by omega), symmLeft_pow_apply F a e (by omega),
      ← symmMul_assoc, hwe, hwe]
  have he_zero : e = 0 := eq_zero_of_symmMul_self (congrArg Subtype.val (hTinj hTee))
  refine ⟨k + 1, by omega, ?_⟩
  rw [show symmPow a (k + 1) = w from rfl, ← hwe, he_zero, symmMul_zero]

include F in
/-- **Dzhumadil'daev–Tulenbaev (ii)**: in a finite-dimensional Zinbiel algebra over an arbitrary
field, the symmetrized algebra `(Z, ∘)` is uniformly nilpotent: there exists `M ≥ 1` such that
every `M`-fold symmetrized product vanishes. -/
theorem exists_uniform_symmMul_eq_zero :
    ∃ M ≥ 1, ∀ (a : Z) (bs : List Z), bs.length + 1 = M → bs.foldl symmMul a = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace F Z
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex F Z) :=
    b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 F Z)
  have hft : Fintype (Module.Basis.ofVectorSpaceIndex F Z) := Fintype.ofFinite _
  let m : Module.Basis.ofVectorSpaceIndex F Z → ℕ :=
    fun i ↦ (exists_symmPow_eq_zero (F := F) (b i)).choose
  have hm_pos : ∀ i, 1 ≤ m i := fun i ↦ (exists_symmPow_eq_zero (F := F) (b i)).choose_spec.1
  have hm_zero : ∀ i, symmPow (b i) (m i) = 0 :=
    fun i ↦ (exists_symmPow_eq_zero (F := F) (b i)).choose_spec.2
  let M : ℕ := 1 + ∑ i : Module.Basis.ofVectorSpaceIndex F Z, (m i - 1)
  refine ⟨M, by omega, fun a bs hbs ↦ ?_⟩
  have hmem := foldl_symmMul_mem_span_basis b a bs
  suffices hspan : Submodule.span F {z : Z | ∃ (i₀ : Module.Basis.ofVectorSpaceIndex F Z)
      (is : List (Module.Basis.ofVectorSpaceIndex F Z)),
      is.length = bs.length ∧ z = (is.map b).foldl symmMul (b i₀)} = ⊥ by
    exact (Submodule.mem_bot F).mp (hspan ▸ hmem)
  rw [eq_bot_iff, Submodule.span_le]; rintro _ ⟨i₀, is, his, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  obtain ⟨i, hi⟩ := exists_le_count_of_length_eq hm_pos (by simp [his, hbs] : (i₀ :: is).length = M)
  obtain ⟨l', hperm⟩ := perm_replicate_append_of_le_count hi
  change headTailFold b (i₀ :: is) = 0; rw [headTailFold_perm b hperm]
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' (hm_pos i)
  rw [hm', List.replicate_succ, List.cons_append]
  simp only [headTailFold, List.map_append, List.map_replicate, List.foldl_append]
  rw [foldl_symmMul_replicate, ← hm', hm_zero i, foldl_symmMul_zero_left]

/-- **Dzhumadil'daev–Tulenbaev (iii, right-power termination)**: in a finite-dimensional Zinbiel
algebra over an arbitrary field, `rightPowerSeries F Z M = ⊥` for some `M ≥ 1`. -/
theorem exists_rightPowerSeries_eq_bot : ∃ M ≥ 1, rightPowerSeries F Z M = ⊥ := by
  obtain ⟨M, hM, hsymm⟩ := exists_uniform_symmMul_eq_zero (F := F) (Z := Z)
  have hspan : ∀ k : ℕ, 1 ≤ k →
      rightPowerSeries F Z k ≤ Submodule.span F {z : Z | ∃ (x a : Z) (bs : List Z),
        bs.length + 1 = k ∧ z = bs.foldl (· * ·) (x * a)} := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
    induction m with
    | zero =>
      rw [zero_add, rightPowerSeries_succ, rightPowerSeries_zero,
        NonAssocAlgebra.mulSubmodule_le_iff]
      exact fun x _ y _ ↦ Submodule.subset_span ⟨x, y, [], rfl, rfl⟩
    | succ m ih =>
      rw [rightPowerSeries_succ, NonAssocAlgebra.mulSubmodule_le_iff]; intro u hu b _
      have hle : Submodule.span F {z : Z | ∃ (x a : Z) (bs : List Z),
          bs.length + 1 = m + 1 ∧ z = bs.foldl (· * ·) (x * a)} ≤
          (Submodule.span F {z : Z | ∃ (x a : Z) (bs : List Z),
            bs.length + 1 = m + 2 ∧ z = bs.foldl (· * ·) (x * a)}).comap
            (LinearMap.mulRight F b) := by
        rw [Submodule.span_le]; rintro _ ⟨x, a, bs, hbs, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
        have hcat : (bs.foldl (· * ·) (x * a)) * b = (bs ++ [b]).foldl (· * ·) (x * a) :=
          (List.foldl_concat _ _ _ _).symm
        rw [hcat]; exact Submodule.subset_span ⟨x, a, bs ++ [b], by simp [hbs], rfl⟩
      exact hle (ih hu)
  refine ⟨M, hM, eq_bot_iff.mpr (le_trans (hspan M hM) (Submodule.span_le.mpr ?_))⟩
  rintro _ ⟨x, a, bs, hbs, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot, foldl_mul_eq_mul_foldl_symmMul, hsymm a bs hbs,
    mul_zero]

/-- **Dzhumadil'daev–Tulenbaev (iii, right-nilpotency)**: every finite-dimensional Zinbiel
algebra over an arbitrary field is right-nilpotent. -/
theorem isRightNilpotent_of_finiteDimensional : NonAssocAlgebra.IsRightNilpotent F Z := by
  obtain ⟨M, _, hbot⟩ := exists_rightPowerSeries_eq_bot (F := F) (Z := Z)
  rw [NonAssocAlgebra.isRightNilpotent_iff]
  exact ⟨M + 1, by omega, by rwa [← rightPowerSeries_eq_rightPower]⟩

/-- **Dzhumadil'daev–Tulenbaev Solvability Theorem**: every finite-dimensional Zinbiel algebra
over an arbitrary field is solvable. -/
theorem isSolvable_of_finiteDimensional : NonAssocAlgebra.IsSolvable F Z :=
  isSolvable_of_isRightNilpotent F Z (isRightNilpotent_of_finiteDimensional (F := F) (Z := Z))
end TheoremStatements
end DzhumadildaevTulenbaev
end Zinbiel

/-! ### 3. Infinite-dimensional and truncated divided-power Zinbiel algebras -/

private lemma choose_zinbiel_eq (a b c : ℕ) :
    Nat.choose (a + b + 1) a * Nat.choose (a + b + c + 2) (a + b + 1) =
      Nat.choose (a + b + c + 2) a * (Nat.choose (b + c + 1) b + Nat.choose (c + b + 1) c) := by
  have h1 : Nat.choose (c + b + 1) c = Nat.choose (b + c + 1) (b + 1) := by
    rw [show c + b + 1 = b + c + 1 by omega,
      ← Nat.choose_symm (n := b + c + 1) (k := b + 1) (by omega),
      show (b + c + 1) - (b + 1) = c by omega]
  have h2 : Nat.choose (b + c + 1) b + Nat.choose (b + c + 1) (b + 1) =
      Nat.choose (b + c + 2) (b + 1) := (Nat.choose_succ_succ (b + c + 1) b).symm
  rw [h1, h2, Nat.mul_comm (Nat.choose (a + b + 1) a)]
  simpa [show a + b + c + 2 - a = b + c + 2 by omega, show a + b + 1 - a = b + 1 by omega] using
    Nat.choose_mul (n := a + b + c + 2) (k := a + b + 1) (s := a) (by omega)

/-- The infinite-dimensional divided-power Zinbiel `R`-algebra `𝒟_R = ⨁_{m : ℕ} R e_m`
with basis multiplication `e_m * e_n = Nat.choose (m + n + 1) m • e_{m + n + 1}`. -/
@[ext]
structure DividedPowerZinbiel (R : Type*) [CommRing R] : Type _ where
  /-- Construct an element of `DividedPowerZinbiel R` from its coefficient vector. -/
  ofFinsupp ::
  /-- The underlying `ℕ →₀ R` finitely supported coefficient vector. -/
  toFinsupp : ℕ →₀ R

namespace DividedPowerZinbiel

/-- The `R`-bilinear divided-power multiplication on `ℕ →₀ R`. -/
@[expose]
noncomputable def mulBilin (R : Type*) [CommRing R] :
    (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.linearCombination R fun m : ℕ ↦
    Finsupp.linearCombination R fun n : ℕ ↦
      (Nat.choose (m + n + 1) m : R) • Finsupp.single (m + n + 1) 1

private lemma mulBilin_single {R : Type*} [CommRing R] (m n : ℕ) :
    mulBilin R (Finsupp.single m 1) (Finsupp.single n 1) =
      (Nat.choose (m + n + 1) m : R) • Finsupp.single (m + n + 1) 1 := by
  rw [mulBilin, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single,
    one_smul]

private lemma single_eq_smul_one {R : Type*} [CommRing R] (c : ℕ) (r : R) :
    Finsupp.single c r = r • Finsupp.single c (1 : R) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma mulBilin_zinbiel {R : Type*} [CommRing R] (x y z : ℕ →₀ R) :
    mulBilin R (mulBilin R x y) z = mulBilin R x (mulBilin R y z + mulBilin R z y) := by
  have hbasis : ∀ a b c : ℕ, mulBilin R (mulBilin R (Finsupp.single a 1) (Finsupp.single b 1))
      (Finsupp.single c 1) = mulBilin R (Finsupp.single a 1)
      (mulBilin R (Finsupp.single b 1) (Finsupp.single c 1) +
        mulBilin R (Finsupp.single c 1) (Finsupp.single b 1)) := fun a b c ↦ by
    simp only [mulBilin_single, map_add, map_smul, LinearMap.smul_apply, smul_smul]
    rw [show c + b + 1 = b + c + 1 by omega, show a + (b + c + 1) + 1 = a + b + c + 2 by omega,
      show a + b + 1 + c + 1 = a + b + c + 2 by omega, ← add_smul, ← Nat.cast_mul,
      ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.add_mul,
      Nat.mul_comm _ (Nat.choose (a + b + c + 2) a)]
    congr 2; exact (choose_zinbiel_eq a b c).trans (by rw [show c + b + 1 = b + c + 1 by omega])
  have hz : ∀ (a b : ℕ) (w : ℕ →₀ R),
      mulBilin R (mulBilin R (Finsupp.single a 1) (Finsupp.single b 1)) w =
        mulBilin R (Finsupp.single a 1)
          (mulBilin R (Finsupp.single b 1) w + mulBilin R w (Finsupp.single b 1)) := fun a b w ↦ by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add u v ihu ihv => simp only [map_add, ihu, ihv, LinearMap.add_apply]; abel
    | single c r =>
      rw [single_eq_smul_one c r, map_smul, map_smul, map_smul, LinearMap.smul_apply, ← smul_add,
        map_smul, hbasis a b c]
  have hy : ∀ (a : ℕ) (v w : ℕ →₀ R),
      mulBilin R (mulBilin R (Finsupp.single a 1) v) w =
        mulBilin R (Finsupp.single a 1) (mulBilin R v w + mulBilin R w v) := fun a v w ↦ by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; abel
    | single b r =>
      rw [single_eq_smul_one b r]; simp only [map_smul, LinearMap.smul_apply]
      rw [← smul_add, map_smul, hz a b w]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; abel
  | single a r =>
    rw [single_eq_smul_one a r]; simp only [map_smul, LinearMap.smul_apply, hy a y z]

section Explicit
/-- Zero element of `DividedPowerZinbiel R`. -/
noncomputable instance instZero (R : Type*) [CommRing R] : Zero (DividedPowerZinbiel R) := ⟨⟨0⟩⟩

/-- `DividedPowerZinbiel R` is inhabited by `0`. -/
noncomputable instance instInhabited (R : Type*) [CommRing R] : Inhabited (DividedPowerZinbiel R) :=
  ⟨0⟩

/-- Coordinatewise addition on `DividedPowerZinbiel R`. -/
noncomputable instance instAdd (R : Type*) [CommRing R] : Add (DividedPowerZinbiel R) :=
  ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩

/-- Coordinatewise negation on `DividedPowerZinbiel R`. -/
noncomputable instance instNeg (R : Type*) [CommRing R] : Neg (DividedPowerZinbiel R) :=
  ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩

/-- Coordinatewise subtraction on `DividedPowerZinbiel R`. -/
noncomputable instance instSub (R : Type*) [CommRing R] : Sub (DividedPowerZinbiel R) :=
  ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩

/-- Natural-number scalar action on `DividedPowerZinbiel R`. -/
noncomputable instance instSMulNat (R : Type*) [CommRing R] : SMul ℕ (DividedPowerZinbiel R) :=
  ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

/-- Integer scalar action on `DividedPowerZinbiel R`. -/
noncomputable instance instSMulInt (R : Type*) [CommRing R] : SMul ℤ (DividedPowerZinbiel R) :=
  ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

/-- Coordinatewise `R`-scalar multiplication on `DividedPowerZinbiel R`. -/
noncomputable instance instSMul (R : Type*) [CommRing R] : SMul R (DividedPowerZinbiel R) :=
  ⟨fun r x ↦ ⟨r • x.toFinsupp⟩⟩

/-- Divided-power Zinbiel multiplication on `DividedPowerZinbiel R`. -/
noncomputable instance instMul (R : Type*) [CommRing R] : Mul (DividedPowerZinbiel R) :=
  ⟨fun x y ↦ ⟨mulBilin R x.toFinsupp y.toFinsupp⟩⟩

/-- Non-unital non-associative ring structure on `DividedPowerZinbiel R`. -/
noncomputable instance instNonUnitalNonAssocRing (R : Type*) [CommRing R] :
    NonUnitalNonAssocRing (DividedPowerZinbiel R) where
  __ := Function.Injective.addCommGroup DividedPowerZinbiel.toFinsupp
    (fun _ _ h ↦ DividedPowerZinbiel.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  left_distrib x y z := by ext1; exact map_add (mulBilin R x.toFinsupp) y.toFinsupp z.toFinsupp
  right_distrib x y z := by
    ext1; exact congrArg (fun f ↦ f z.toFinsupp) ((mulBilin R).map_add x.toFinsupp y.toFinsupp)
  zero_mul x := by ext1; exact congrArg (fun f ↦ f x.toFinsupp) (mulBilin R).map_zero
  mul_zero x := by ext1; exact map_zero (mulBilin R x.toFinsupp)

/-- `R`-module structure on `DividedPowerZinbiel R`. -/
noncomputable instance instModule (R : Type*) [CommRing R] : Module R (DividedPowerZinbiel R) :=
  Function.Injective.module R ⟨⟨DividedPowerZinbiel.toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ DividedPowerZinbiel.ext h) (fun _ _ ↦ rfl)

/-- Canonical `R`-linear equivalence identifying `DividedPowerZinbiel R` with `ℕ →₀ R`. -/
@[expose]
noncomputable def equivFinsupp (R : Type*) [CommRing R] : DividedPowerZinbiel R ≃ₗ[R] (ℕ →₀ R) :=
  ⟨⟨⟨toFinsupp, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, ofFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `equivFinsupp R` extracts `toFinsupp`. -/
@[simp, grind =] theorem equivFinsupp_apply {R : Type*} [CommRing R] (x : DividedPowerZinbiel R) :
    equivFinsupp R x = x.toFinsupp := rfl

/-- Evaluation of `(equivFinsupp R).symm` wraps a `ℕ →₀ R` vector. -/
@[simp, grind =] theorem equivFinsupp_symm_apply {R : Type*} [CommRing R] (x : ℕ →₀ R) :
    (equivFinsupp R).symm x = ⟨x⟩ := rfl

/-- The `m`-th divided-power basis element `e_m` in `DividedPowerZinbiel R`. -/
@[expose]
noncomputable def basisElem (R : Type*) [CommRing R] (m : ℕ) : DividedPowerZinbiel R :=
  ⟨Finsupp.single m 1⟩

/-- Definitional unfolding of `basisElem R m`. -/
theorem basisElem_def (R : Type*) [CommRing R] (m : ℕ) :
    basisElem R m = ⟨Finsupp.single m 1⟩ := rfl

/-- Underlying `Finsupp` of `basisElem R m`. -/
@[simp, grind =] theorem toFinsupp_basisElem (R : Type*) [CommRing R] (m : ℕ) :
    (basisElem R m).toFinsupp = Finsupp.single m 1 := rfl

/-- Coordinate formula for `basisElem R m` in `DividedPowerZinbiel R`. -/
@[grind =] theorem basisElem_apply (R : Type*) [CommRing R] (m k : ℕ) :
    (basisElem R m).toFinsupp k = if m = k then 1 else 0 := by
  rw [toFinsupp_basisElem, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The canonical `ℕ`-indexed `R`-basis `{basisElem R m | m : ℕ}` of `DividedPowerZinbiel R`. -/
@[expose]
noncomputable def stdBasis (R : Type*) [CommRing R] : Module.Basis ℕ R (DividedPowerZinbiel R) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)).map (equivFinsupp R).symm

/-- `stdBasis R m` equals `basisElem R m`. -/
@[simp, grind =] theorem stdBasis_apply (R : Type*) [CommRing R] (m : ℕ) :
    stdBasis R m = basisElem R m := rfl

/-- Multiplication of basis vectors in `DividedPowerZinbiel R`. -/
@[simp, grind =] theorem basisElem_mul_basisElem (R : Type*) [CommRing R] (m n : ℕ) :
    basisElem R m * basisElem R n = Nat.choose (m + n + 1) m • basisElem R (m + n + 1) := by
  ext1; change mulBilin R (Finsupp.single m 1) (Finsupp.single n 1) = _
  rw [mulBilin_single, Nat.cast_smul_eq_nsmul R]; rfl

/-- Symmetrized product formula in `DividedPowerZinbiel R`:
`e_m ∘ e_n = Nat.choose (m + n + 2) (m + 1) • e_{m + n + 1}`. -/
@[simp, grind =] theorem symmMul_basisElem (R : Type*) [CommRing R] (m n : ℕ) :
    Zinbiel.symmMul (basisElem R m) (basisElem R n) =
      Nat.choose (m + n + 2) (m + 1) • basisElem R (m + n + 1) := by
  rw [Zinbiel.symmMul_def, basisElem_mul_basisElem, basisElem_mul_basisElem,
    show n + m + 1 = m + n + 1 by omega, ← add_smul]
  congr 1
  rw [show Nat.choose (m + n + 1) n = Nat.choose (m + n + 1) (m + 1) by
    rw [← Nat.choose_symm (n := m + n + 1) (k := m + 1) (by omega),
      show (m + n + 1) - (m + 1) = n by omega]]
  exact (Nat.choose_succ_succ (m + n + 1) m).symm
end Explicit

section Basic
variable {R : Type*} [CommRing R]

/-- Every basis vector `basisElem R m` of `DividedPowerZinbiel R` is nonzero over a nontrivial
commutative ring `R`. -/
theorem basisElem_ne_zero [Nontrivial R] (m : ℕ) : basisElem R m ≠ 0 := by
  intro h; have h0 := congrArg (fun x ↦ x.toFinsupp m) h
  rw [toFinsupp_basisElem, Finsupp.single_eq_same] at h0; exact one_ne_zero h0

/-- `DividedPowerZinbiel R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (DividedPowerZinbiel R) :=
  ⟨⟨basisElem R 0, 0, basisElem_ne_zero 0⟩⟩

/-- `DividedPowerZinbiel R` is a free `R`-module. -/
noncomputable instance instModuleFree : Module.Free R (DividedPowerZinbiel R) :=
  Module.Free.of_basis (stdBasis R)

/-- Left `R`-scalar compatibility for multiplication on `DividedPowerZinbiel R`. -/
instance instIsScalarTower : IsScalarTower R (DividedPowerZinbiel R) (DividedPowerZinbiel R) where
  smul_assoc r x y := by
    ext1; exact congrArg (fun f ↦ f y.toFinsupp) (LinearMap.map_smul (mulBilin R) r x.toFinsupp)

/-- Right `R`-scalar compatibility for multiplication on `DividedPowerZinbiel R`. -/
instance instSMulCommClass : SMulCommClass R (DividedPowerZinbiel R) (DividedPowerZinbiel R) where
  smul_comm r x y := by
    ext1; exact (LinearMap.map_smul (mulBilin R x.toFinsupp) r y.toFinsupp).symm

/-- `DividedPowerZinbiel R` satisfies the Zinbiel identity. -/
instance instIsZinbiel : IsZinbiel (DividedPowerZinbiel R) where
  mul_zinbiel x y z := by
    ext1
    change mulBilin R (mulBilin R x.toFinsupp y.toFinsupp) z.toFinsupp =
      mulBilin R x.toFinsupp (mulBilin R y.toFinsupp z.toFinsupp) +
        mulBilin R x.toFinsupp (mulBilin R z.toFinsupp y.toFinsupp)
    rw [← map_add]; exact mulBilin_zinbiel x.toFinsupp y.toFinsupp z.toFinsupp

/-- `DividedPowerZinbiel R` is a `ZinbielRing`. -/
noncomputable instance instZinbielRing : ZinbielRing (DividedPowerZinbiel R) :=
  ZinbielRing.ofIsZinbiel

/-- For every `k : ℕ`, there exists a positive integer `c ≥ 1` such that
`c • basisElem R (2 ^ k - 1) ∈ NonAssocAlgebra.derivedSeries R (DividedPowerZinbiel R) k`. -/
theorem exists_pos_nsmul_basisElem_mem_derivedSeries (k : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ c • basisElem R (2 ^ k - 1) ∈
      NonAssocAlgebra.derivedSeries R (DividedPowerZinbiel R) k := by
  induction k with
  | zero => exact ⟨1, le_rfl, Submodule.mem_top⟩
  | succ k ih =>
    obtain ⟨c, hc, hmem⟩ := ih
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hch : 1 ≤ Nat.choose (2 ^ (k + 1) - 1) (2 ^ k - 1) :=
      Nat.choose_pos (by rw [Nat.pow_succ]; omega)
    refine ⟨c * c * Nat.choose (2 ^ (k + 1) - 1) (2 ^ k - 1),
      Nat.mul_pos (Nat.mul_pos hc hc) hch, ?_⟩
    have hmul : (c • basisElem R (2 ^ k - 1)) * (c • basisElem R (2 ^ k - 1)) =
        (c * c * Nat.choose (2 ^ (k + 1) - 1) (2 ^ k - 1)) • basisElem R (2 ^ (k + 1) - 1) := by
      rw [← Nat.cast_smul_eq_nsmul R c, smul_mul_assoc, mul_smul_comm, basisElem_mul_basisElem,
        show (2 ^ k - 1) + (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 by rw [Nat.pow_succ]; omega,
        ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_smul, ← Nat.cast_smul_eq_nsmul R,
        Nat.cast_mul, Nat.cast_mul]
    rw [← hmul, NonAssocAlgebra.derivedSeries_succ]
    exact NonAssocAlgebra.mul_mem_mulSubmodule hmem hmem

/-- Over any characteristic-zero commutative ring `R`, `DividedPowerZinbiel R` is not solvable. -/
theorem not_isSolvable [CharZero R] :
    ¬ NonAssocAlgebra.IsSolvable R (DividedPowerZinbiel R) := by
  rw [NonAssocAlgebra.isSolvable_iff]; rintro ⟨k, hbot⟩
  obtain ⟨c, hc, hmem⟩ := exists_pos_nsmul_basisElem_mem_derivedSeries (R := R) k
  have hzero : c • basisElem R (2 ^ k - 1) = 0 := (Submodule.mem_bot R).mp (hbot ▸ hmem)
  have hcoeff := congrArg (fun x ↦ x.toFinsupp (2 ^ k - 1)) hzero
  change (c • (basisElem R (2 ^ k - 1)).toFinsupp) (2 ^ k - 1) = (0 : ℕ →₀ R) _ at hcoeff
  rw [← Nat.cast_smul_eq_nsmul R c, toFinsupp_basisElem, smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, zero_apply] at hcoeff
  exact (Nat.cast_ne_zero.mpr (by omega) : (c : R) ≠ 0) hcoeff

/-- Over any characteristic-zero commutative ring `R`, `DividedPowerZinbiel R` is not nilpotent. -/
theorem not_isNilpotent [CharZero R] :
    ¬ NonAssocAlgebra.IsNilpotent R (DividedPowerZinbiel R) :=
  fun h ↦ not_isSolvable (Zinbiel.isSolvable_of_isNilpotent R _ h)
end Basic
end DividedPowerZinbiel

/-- The finite-dimensional `d`-truncated divided-power Zinbiel `R`-algebra `𝒟_R^{(d)} = R^d`
with `e_i * e_j = Nat.choose (i + j + 1) i • e_{i + j + 1}` when `i + j + 1 < d` and `0`
otherwise. -/
@[ext]
structure TruncatedDividedPowerZinbiel (R : Type*) (d : ℕ) [CommRing R] : Type _ where
  /-- Construct an element of `TruncatedDividedPowerZinbiel R d` from its coordinate vector. -/
  ofFun ::
  /-- The underlying `Fin d → R` coordinate vector. -/
  toFun : Fin d → R

namespace TruncatedDividedPowerZinbiel

section Explicit
/-- Coercion from `TruncatedDividedPowerZinbiel R d` to coordinate functions `Fin d → R`. -/
instance instCoeFun (R : Type*) (d : ℕ) [CommRing R] :
    CoeFun (TruncatedDividedPowerZinbiel R d) (fun _ ↦ Fin d → R) := ⟨toFun⟩

/-- Zero element of `TruncatedDividedPowerZinbiel R d`. -/
instance instZero (R : Type*) (d : ℕ) [CommRing R] :
    Zero (TruncatedDividedPowerZinbiel R d) := ⟨⟨0⟩⟩

/-- `TruncatedDividedPowerZinbiel R d` is inhabited by `0`. -/
instance instInhabited (R : Type*) (d : ℕ) [CommRing R] :
    Inhabited (TruncatedDividedPowerZinbiel R d) := ⟨0⟩

/-- Coordinatewise addition on `TruncatedDividedPowerZinbiel R d`. -/
instance instAdd (R : Type*) (d : ℕ) [CommRing R] : Add (TruncatedDividedPowerZinbiel R d) :=
  ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩

/-- Coordinatewise negation on `TruncatedDividedPowerZinbiel R d`. -/
instance instNeg (R : Type*) (d : ℕ) [CommRing R] : Neg (TruncatedDividedPowerZinbiel R d) :=
  ⟨fun x ↦ ⟨-x.toFun⟩⟩

/-- Coordinatewise subtraction on `TruncatedDividedPowerZinbiel R d`. -/
instance instSub (R : Type*) (d : ℕ) [CommRing R] : Sub (TruncatedDividedPowerZinbiel R d) :=
  ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩

/-- Natural-number scalar action on `TruncatedDividedPowerZinbiel R d`. -/
instance instSMulNat (R : Type*) (d : ℕ) [CommRing R] :
    SMul ℕ (TruncatedDividedPowerZinbiel R d) := ⟨fun n x ↦ ⟨n • x.toFun⟩⟩

/-- Integer scalar action on `TruncatedDividedPowerZinbiel R d`. -/
instance instSMulInt (R : Type*) (d : ℕ) [CommRing R] :
    SMul ℤ (TruncatedDividedPowerZinbiel R d) := ⟨fun n x ↦ ⟨n • x.toFun⟩⟩

/-- Coordinatewise `R`-scalar multiplication on `TruncatedDividedPowerZinbiel R d`. -/
instance instSMul (R : Type*) (d : ℕ) [CommRing R] : SMul R (TruncatedDividedPowerZinbiel R d) :=
  ⟨fun r x ↦ ⟨r • x.toFun⟩⟩

/-- Truncated divided-power Zinbiel multiplication on `TruncatedDividedPowerZinbiel R d`. -/
instance instMul (R : Type*) (d : ℕ) [CommRing R] :
    Mul (TruncatedDividedPowerZinbiel R d) where
  mul x y := ⟨fun k ↦ ∑ i : Fin d, ∑ j : Fin d,
    if i.val + j.val + 1 = k.val then x i * y j * (Nat.choose (i.val + j.val + 1) i.val : R)
    else 0⟩

/-- Additive commutative group structure on `TruncatedDividedPowerZinbiel R d`. -/
instance instAddCommGroup (R : Type*) (d : ℕ) [CommRing R] :
    AddCommGroup (TruncatedDividedPowerZinbiel R d) :=
  Function.Injective.addCommGroup TruncatedDividedPowerZinbiel.toFun
    (fun _ _ h ↦ TruncatedDividedPowerZinbiel.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `TruncatedDividedPowerZinbiel R d`. -/
instance instModule (R : Type*) (d : ℕ) [CommRing R] :
    Module R (TruncatedDividedPowerZinbiel R d) :=
  Function.Injective.module R ⟨⟨TruncatedDividedPowerZinbiel.toFun, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ TruncatedDividedPowerZinbiel.ext h) (fun _ _ ↦ rfl)

/-- Non-unital non-associative ring structure on `TruncatedDividedPowerZinbiel R d`. -/
instance instNonUnitalNonAssocRing (R : Type*) (d : ℕ) [CommRing R] :
    NonUnitalNonAssocRing (TruncatedDividedPowerZinbiel R d) where
  left_distrib x y z := by
    ext k
    change (∑ i : Fin d, ∑ j : Fin d, if i.val + j.val + 1 = k.val then
        x i * (y j + z j) * (Nat.choose (i.val + j.val + 1) i.val : R) else 0) =
      (∑ i : Fin d, ∑ j : Fin d, if i.val + j.val + 1 = k.val then
        x i * y j * (Nat.choose (i.val + j.val + 1) i.val : R) else 0) +
      (∑ i : Fin d, ∑ j : Fin d, if i.val + j.val + 1 = k.val then
        x i * z j * (Nat.choose (i.val + j.val + 1) i.val : R) else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [mul_add, add_mul]
    · exact (add_zero 0).symm
  right_distrib x y z := by
    ext k
    change (∑ i : Fin d, ∑ j : Fin d, if i.val + j.val + 1 = k.val then
        (x i + y i) * z j * (Nat.choose (i.val + j.val + 1) i.val : R) else 0) =
      (∑ i : Fin d, ∑ j : Fin d, if i.val + j.val + 1 = k.val then
        x i * z j * (Nat.choose (i.val + j.val + 1) i.val : R) else 0) +
      (∑ i : Fin d, ∑ j : Fin d, if i.val + j.val + 1 = k.val then
        y i * z j * (Nat.choose (i.val + j.val + 1) i.val : R) else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [add_mul, add_mul]
    · exact (add_zero 0).symm
  zero_mul x := by
    ext k; change (∑ i : Fin d, ∑ j : Fin d, if i.val + j.val + 1 = k.val then
      (0 : R) * x j * (Nat.choose (i.val + j.val + 1) i.val : R) else 0) = 0
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp
  mul_zero x := by
    ext k; change (∑ i : Fin d, ∑ j : Fin d, if i.val + j.val + 1 = k.val then
      x i * (0 : R) * (Nat.choose (i.val + j.val + 1) i.val : R) else 0) = 0
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp

/-- Canonical `R`-linear equivalence identifying `TruncatedDividedPowerZinbiel R d` with
`Fin d → R`. -/
@[expose]
def equivFun (R : Type*) (d : ℕ) [CommRing R] :
    TruncatedDividedPowerZinbiel R d ≃ₗ[R] (Fin d → R) :=
  ⟨⟨⟨toFun, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, ofFun, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `equivFun R d` extracts `toFun`. -/
@[simp, grind =] theorem equivFun_apply {R : Type*} {d : ℕ} [CommRing R]
    (x : TruncatedDividedPowerZinbiel R d) : equivFun R d x = x.toFun := rfl

/-- Evaluation of `(equivFun R d).symm` wraps a `Fin d → R` coordinate vector. -/
@[simp, grind =] theorem equivFun_symm_apply {R : Type*} {d : ℕ} [CommRing R] (x : Fin d → R) :
    (equivFun R d).symm x = ⟨x⟩ := rfl

/-- The `i`-th standard basis vector `e_i` of `TruncatedDividedPowerZinbiel R d`. -/
@[expose]
def basisElem (R : Type*) (d : ℕ) [CommRing R] (i : Fin d) : TruncatedDividedPowerZinbiel R d :=
  ⟨Pi.single (M := fun _ ↦ R) i 1⟩

/-- Definitional unfolding of `basisElem R d i`. -/
theorem basisElem_def (R : Type*) (d : ℕ) [CommRing R] (i : Fin d) :
    basisElem R d i = ⟨Pi.single (M := fun _ ↦ R) i 1⟩ := rfl

/-- Coordinate formula for `basisElem R d i` in `TruncatedDividedPowerZinbiel R d`. -/
@[simp, grind =] theorem basisElem_apply (R : Type*) (d : ℕ) [CommRing R] (i j : Fin d) :
    basisElem R d i j = if j = i then 1 else 0 := by
  change Pi.single (M := fun _ ↦ R) i (1 : R) j = _; simp [Pi.single_apply]

/-- The canonical `Fin d`-indexed `R`-basis `{basisElem R d i | i : Fin d}` of
`TruncatedDividedPowerZinbiel R d`. -/
@[expose]
noncomputable def stdBasis (R : Type*) (d : ℕ) [CommRing R] :
    Module.Basis (Fin d) R (TruncatedDividedPowerZinbiel R d) :=
  (Pi.basisFun R (Fin d)).map (equivFun R d).symm

/-- `stdBasis R d i` equals `basisElem R d i`. -/
@[simp, grind =] theorem stdBasis_apply (R : Type*) (d : ℕ) [CommRing R] (i : Fin d) :
    stdBasis R d i = basisElem R d i := by
  ext j; change Pi.basisFun R (Fin d) i j = basisElem R d i j
  rw [Pi.basisFun_apply, Pi.single_apply, basisElem_apply]

/-- Coordinate formula for the product in `TruncatedDividedPowerZinbiel R d`. -/
@[grind =] theorem mul_apply {R : Type*} {d : ℕ} [CommRing R]
    (x y : TruncatedDividedPowerZinbiel R d) (k : Fin d) :
    (x * y) k = ∑ i : Fin d, ∑ j : Fin d,
      if i.val + j.val + 1 = k.val then x i * y j * (Nat.choose (i.val + j.val + 1) i.val : R)
      else 0 := rfl

/-- Multiplication of basis vectors in `TruncatedDividedPowerZinbiel R d`. -/
@[simp, grind =] theorem basisElem_mul_basisElem (R : Type*) (d : ℕ) [CommRing R] (i j : Fin d) :
    basisElem R d i * basisElem R d j =
      if h : i.val + j.val + 1 < d then
        Nat.choose (i.val + j.val + 1) i.val • basisElem R d ⟨i.val + j.val + 1, h⟩
      else 0 := by
  ext k; rw [mul_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [basisElem_apply, ↓reduceIte, one_mul]
      by_cases hlt : i.val + j.val + 1 < d
      · simp only [hlt, ↓reduceDIte]; rw [← Nat.cast_smul_eq_nsmul R]
        change _ = (Nat.choose (i.val + j.val + 1) i.val : R) *
          basisElem R d ⟨i.val + j.val + 1, hlt⟩ k
        rw [basisElem_apply]
        by_cases heq : i.val + j.val + 1 = k.val
        · have hk : k = ⟨i.val + j.val + 1, hlt⟩ := Fin.ext heq.symm
          simp only [heq, ↓reduceIte]; simp [hk]
        · have hk : k ≠ ⟨i.val + j.val + 1, hlt⟩ := fun h ↦ heq (congrArg Fin.val h).symm
          simp only [heq, ↓reduceIte]; simp [hk]
      · simp only [hlt, ↓reduceDIte]; split_ifs with heq
        · have := k.isLt; omega
        · rfl
    · intro j' _ hj'; simp [basisElem_apply, hj']
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [basisElem_apply, hi']
  · intro hi; exact (hi (Finset.mem_univ i)).elim
end Explicit

section Basic
variable {R : Type*} {d : ℕ} [CommRing R]

/-- `TruncatedDividedPowerZinbiel R d` is a free `R`-module. -/
instance instModuleFree : Module.Free R (TruncatedDividedPowerZinbiel R d) :=
  Module.Free.of_basis (stdBasis R d)

/-- `TruncatedDividedPowerZinbiel R d` is a finitely generated `R`-module. -/
instance instModuleFinite : Module.Finite R (TruncatedDividedPowerZinbiel R d) :=
  Module.Finite.of_basis (stdBasis R d)

/-- Every basis vector `basisElem R d i` of `TruncatedDividedPowerZinbiel R d` is nonzero over a
nontrivial commutative ring `R`. -/
theorem basisElem_ne_zero [Nontrivial R] (i : Fin d) : basisElem R d i ≠ 0 := by
  intro h; have h0 := congrArg (fun x : TruncatedDividedPowerZinbiel R d ↦ x i) h
  change basisElem R d i i = 0 at h0; simp [basisElem_apply] at h0

/-- `TruncatedDividedPowerZinbiel R d` is nontrivial whenever `R` is nontrivial and `d ≠ 0`. -/
instance instNontrivial [Nontrivial R] [NeZero d] :
    Nontrivial (TruncatedDividedPowerZinbiel R d) :=
  ⟨⟨basisElem R d ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, 0,
    basisElem_ne_zero ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩⟩

/-- Over any nontrivial commutative ring `R`, `TruncatedDividedPowerZinbiel R d` has rank `d`. -/
theorem finrank_eq [Nontrivial R] : Module.finrank R (TruncatedDividedPowerZinbiel R d) = d := by
  rw [Module.finrank_eq_card_basis (stdBasis R d), Fintype.card_fin]

/-- Left `R`-scalar compatibility for multiplication on `TruncatedDividedPowerZinbiel R d`. -/
instance instIsScalarTower :
    IsScalarTower R (TruncatedDividedPowerZinbiel R d) (TruncatedDividedPowerZinbiel R d) where
  smul_assoc r x y := by
    ext k; change (∑ i : Fin d, ∑ j : Fin d, if i.val + j.val + 1 = k.val then
        (r * x i) * y j * (Nat.choose (i.val + j.val + 1) i.val : R) else 0) =
      r * (∑ i : Fin d, ∑ j : Fin d, if i.val + j.val + 1 = k.val then
        x i * y j * (Nat.choose (i.val + j.val + 1) i.val : R) else 0)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · simp only [mul_assoc]
    · exact (mul_zero r).symm

/-- Right `R`-scalar compatibility for multiplication on `TruncatedDividedPowerZinbiel R d`. -/
instance instSMulCommClass :
    SMulCommClass R (TruncatedDividedPowerZinbiel R d) (TruncatedDividedPowerZinbiel R d) where
  smul_comm r x y := by
    ext k; change r * (∑ i : Fin d, ∑ j : Fin d, if i.val + j.val + 1 = k.val then
        x i * y j * (Nat.choose (i.val + j.val + 1) i.val : R) else 0) =
      (∑ i : Fin d, ∑ j : Fin d, if i.val + j.val + 1 = k.val then
        x i * (r * y j) * (Nat.choose (i.val + j.val + 1) i.val : R) else 0)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · simp only [mul_assoc, mul_left_comm r]
    · exact mul_zero r

private lemma basisElem_zinbiel (a b c : Fin d) :
    (basisElem R d a * basisElem R d b) * basisElem R d c =
      basisElem R d a * (basisElem R d b * basisElem R d c) +
        basisElem R d a * (basisElem R d c * basisElem R d b) := by
  by_cases h : a.val + b.val + c.val + 2 < d
  · have hab : a.val + b.val + 1 < d := by omega
    have hbc : b.val + c.val + 1 < d := by omega
    have hcb : c.val + b.val + 1 < d := by omega
    have h1 : (⟨a.val + b.val + 1, hab⟩ : Fin d).val + c.val + 1 < d := by dsimp; omega
    have h2 : a.val + (⟨b.val + c.val + 1, hbc⟩ : Fin d).val + 1 < d := by dsimp; omega
    have h3 : a.val + (⟨c.val + b.val + 1, hcb⟩ : Fin d).val + 1 < d := by dsimp; omega
    simp only [basisElem_mul_basisElem, hab, hbc, hcb, ↓reduceDIte, ← Nat.cast_smul_eq_nsmul R,
      smul_mul_assoc, mul_smul_comm, h1, h2, h3, smul_smul]
    rw [show (⟨(⟨a.val + b.val + 1, hab⟩ : Fin d).val + c.val + 1, h1⟩ : Fin d) =
        ⟨a.val + b.val + c.val + 2, h⟩ from Fin.ext (by dsimp; omega),
      show (⟨a.val + (⟨b.val + c.val + 1, hbc⟩ : Fin d).val + 1, h2⟩ : Fin d) =
        ⟨a.val + b.val + c.val + 2, h⟩ from Fin.ext (by dsimp; omega),
      show (⟨a.val + (⟨c.val + b.val + 1, hcb⟩ : Fin d).val + 1, h3⟩ : Fin d) =
        ⟨a.val + b.val + c.val + 2, h⟩ from Fin.ext (by dsimp; omega),
      ← add_smul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add]
    congr 2
    rw [show a.val + b.val + 1 + c.val + 1 = a.val + b.val + c.val + 2 by omega,
      show a.val + (b.val + c.val + 1) + 1 = a.val + b.val + c.val + 2 by omega,
      show a.val + (c.val + b.val + 1) + 1 = a.val + b.val + c.val + 2 by omega,
      ← Nat.add_mul, Nat.mul_comm _ (Nat.choose (a.val + b.val + c.val + 2) a.val)]
    exact choose_zinbiel_eq a.val b.val c.val
  · have hL : (basisElem R d a * basisElem R d b) * basisElem R d c = 0 := by
      rw [basisElem_mul_basisElem]; split_ifs with hab
      · have hno : ¬ (⟨a.val + b.val + 1, hab⟩ : Fin d).val + c.val + 1 < d := by dsimp; omega
        simp [basisElem_mul_basisElem, hno, ← Nat.cast_smul_eq_nsmul R, smul_mul_assoc]
      · rw [zero_mul]
    have hR1 : basisElem R d a * (basisElem R d b * basisElem R d c) = 0 := by
      rw [basisElem_mul_basisElem]; split_ifs with hbc
      · have hno : ¬ a.val + (⟨b.val + c.val + 1, hbc⟩ : Fin d).val + 1 < d := by dsimp; omega
        simp [basisElem_mul_basisElem, hno, ← Nat.cast_smul_eq_nsmul R, mul_smul_comm]
      · rw [mul_zero]
    have hR2 : basisElem R d a * (basisElem R d c * basisElem R d b) = 0 := by
      rw [basisElem_mul_basisElem]; split_ifs with hcb
      · have hno : ¬ a.val + (⟨c.val + b.val + 1, hcb⟩ : Fin d).val + 1 < d := by dsimp; omega
        simp [basisElem_mul_basisElem, hno, ← Nat.cast_smul_eq_nsmul R, mul_smul_comm]
      · rw [mul_zero]
    rw [hL, hR1, hR2, add_zero]

private lemma eq_sum_basisElem (x : TruncatedDividedPowerZinbiel R d) :
    x = ∑ i : Fin d, x i • basisElem R d i := by
  apply (equivFun R d).injective; ext j
  rw [equivFun_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basisElem_apply]
  · intro i _ hij; simp [basisElem_apply, hij.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- `TruncatedDividedPowerZinbiel R d` satisfies the Zinbiel identity. -/
instance instIsZinbiel : IsZinbiel (TruncatedDividedPowerZinbiel R d) where
  mul_zinbiel x y z := by
    rw [eq_sum_basisElem x, eq_sum_basisElem y, eq_sum_basisElem z]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
      basisElem_zinbiel, smul_add, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun a _ ↦ smul_comm _ _ _

/-- `TruncatedDividedPowerZinbiel R d` is a `ZinbielRing`. -/
instance instZinbielRing : ZinbielRing (TruncatedDividedPowerZinbiel R d) :=
  ZinbielRing.ofIsZinbiel
end Basic

section LeftPowersAndWitnesses
private lemma mem_span_basisElem_ge_iff {F : Type*} [Field F] {d k : ℕ}
    (x : TruncatedDividedPowerZinbiel F d) :
    x ∈ Submodule.span F {basisElem F d i | (i : Fin d) (_ : k ≤ i.val)} ↔
      ∀ i : Fin d, i.val < k → x i = 0 := by
  constructor
  · intro hx i hik
    have hle : Submodule.span F {basisElem F d j | (j : Fin d) (_ : k ≤ j.val)} ≤
        LinearMap.ker ((LinearMap.proj i : (Fin d → F) →ₗ[F] F).comp
          (equivFun F d).toLinearMap) := by
      rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩; change basisElem F d j i = 0
      simp [basisElem_apply, show i ≠ j from fun heq ↦ by subst heq; omega]
    exact hle hx
  · intro hx; rw [eq_sum_basisElem x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hik : i.val < k
    · rw [hx i hik, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by omega, rfl⟩)

/-- Exact description of the left-power filtration in `TruncatedDividedPowerZinbiel F d` over a
field `F`: `leftPower F (TruncatedDividedPowerZinbiel F d) k = span {e_i | k ≤ i}`. -/
theorem leftPower_eq_span {F : Type*} [Field F] (d k : ℕ) :
    Zinbiel.leftPower F (TruncatedDividedPowerZinbiel F d) k =
      Submodule.span F {basisElem F d i | (i : Fin d) (_ : k ≤ i.val)} := by
  induction k with
  | zero =>
    rw [Zinbiel.leftPower_zero]; symm; rw [eq_top_iff]; intro x _
    exact (mem_span_basisElem_ge_iff x).mpr fun i hi ↦ (Nat.not_lt_zero _ hi).elim
  | succ k ih =>
    rw [Zinbiel.leftPower_succ, ih]; refine le_antisymm ?_ ?_
    · rw [NonAssocAlgebra.mulSubmodule_le_iff]; intro x _ y hy
      rw [mem_span_basisElem_ge_iff] at hy ⊢; intro l hl; rw [mul_apply]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with heq
      · rw [hy j (by omega), mul_zero, zero_mul]
      · rfl
    · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      have hi0 : 0 < d := by omega
      let j : Fin d := ⟨i.val - 1, by omega⟩
      have hjmem : basisElem F d j ∈
          Submodule.span F {basisElem F d l | (l : Fin d) (_ : k ≤ l.val)} :=
        Submodule.subset_span ⟨j, by dsimp [j]; omega, rfl⟩
      have hprod : basisElem F d ⟨0, hi0⟩ * basisElem F d j = basisElem F d i := by
        have hlt : (⟨0, hi0⟩ : Fin d).val + j.val + 1 < d := by dsimp [j]; omega
        simp only [basisElem_mul_basisElem, hlt, ↓reduceDIte]
        rw [show (⟨0 + j.val + 1, hlt⟩ : Fin d) = i from Fin.ext (by dsimp [j]; omega)]; simp
      rw [← hprod]; exact NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top hjmem

/-- When `1 ≤ d`, `Zinbiel.leftPower F (TruncatedDividedPowerZinbiel F d) (d - 1) ≠ ⊥`. -/
theorem leftPower_pred_ne_bot {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d) :
    Zinbiel.leftPower F (TruncatedDividedPowerZinbiel F d) (d - 1) ≠ ⊥ := by
  rw [leftPower_eq_span]; intro hbot
  let i : Fin d := ⟨d - 1, by omega⟩
  have hmem : basisElem F d i ∈
      Submodule.span F {basisElem F d j | (j : Fin d) (_ : d - 1 ≤ j.val)} :=
    Submodule.subset_span ⟨i, le_rfl, rfl⟩
  have h0 : basisElem F d i = 0 := (Submodule.mem_bot F).mp (hbot ▸ hmem)
  have h1 := congrArg (fun x ↦ x i) h0; change basisElem F d i i = 0 at h1
  simp [basisElem_apply] at h1

/-- For every `d : ℕ`, `Zinbiel.leftPower F (TruncatedDividedPowerZinbiel F d) d = ⊥`. -/
theorem leftPower_self_eq_bot {F : Type*} [Field F] (d : ℕ) :
    Zinbiel.leftPower F (TruncatedDividedPowerZinbiel F d) d = ⊥ := by
  rw [leftPower_eq_span, eq_bot_iff, Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩; exact absurd i.isLt (not_lt.mpr hi)

/-- For every `d : ℕ`, `TruncatedDividedPowerZinbiel F d` is nilpotent over any field `F`. -/
theorem isNilpotent {F : Type*} [Field F] (d : ℕ) :
    NonAssocAlgebra.IsNilpotent F (TruncatedDividedPowerZinbiel F d) :=
  (Zinbiel.isNilpotent_iff_exists_leftPower_eq_bot F _).mpr ⟨d, leftPower_self_eq_bot d⟩

private lemma one_ne_two_of_nontrivial {R : Type*} [CommRing R] [Nontrivial R] :
    (1 : R) ≠ (2 : R) := by
  intro h
  have h0 : (1 : R) = 0 := by
    calc (1 : R) = 2 - 1 := by rw [← one_add_one_eq_two, add_sub_cancel_right]
      _ = 1 - 1 := by rw [← h]
      _ = 0 := sub_self 1
  exact one_ne_zero h0

private lemma basisElem_zero_mul_one_coord_two {R : Type*} [CommRing R] {d : ℕ} (hd : 3 ≤ d) :
    (basisElem R d ⟨0, by omega⟩ * basisElem R d ⟨1, by omega⟩) ⟨2, by omega⟩ = 1 := by
  have hlt : (0 : ℕ) + 1 + 1 < d := by omega
  simp only [basisElem_mul_basisElem, hlt, ↓reduceDIte]
  simp [basisElem_apply]

private lemma basisElem_one_mul_zero_coord_two {R : Type*} [CommRing R] {d : ℕ} (hd : 3 ≤ d) :
    (basisElem R d ⟨1, by omega⟩ * basisElem R d ⟨0, by omega⟩) ⟨2, by omega⟩ = (2 : R) := by
  have hlt : (1 : ℕ) + 0 + 1 < d := by omega
  simp only [basisElem_mul_basisElem, hlt, ↓reduceDIte]
  change (Nat.choose (1 + 0 + 1) 1 : ℕ) • basisElem R d ⟨1 + 0 + 1, hlt⟩ ⟨2, by omega⟩ = 2
  rw [nsmul_eq_mul, basisElem_apply]
  simp only [show (⟨2, by omega⟩ : Fin d) = ⟨1 + 0 + 1, hlt⟩ from rfl, ↓reduceIte, mul_one]
  simp [show (1 : ℕ) + 0 + 1 = 2 from rfl]

/-- Whenever `R` is nontrivial and `3 ≤ d`, `TruncatedDividedPowerZinbiel R d` is not
commutative (`e₀ * e₁ ≠ e₁ * e₀`). -/
theorem exists_mul_ne_comm {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (hd : 3 ≤ d) :
    ∃ x y : TruncatedDividedPowerZinbiel R d, x * y ≠ y * x := by
  let e₀ : TruncatedDividedPowerZinbiel R d := basisElem R d ⟨0, by omega⟩
  let e₁ : TruncatedDividedPowerZinbiel R d := basisElem R d ⟨1, by omega⟩
  refine ⟨e₀, e₁, fun h ↦ ?_⟩
  have h2 := congrArg (fun z : TruncatedDividedPowerZinbiel R d ↦ z ⟨2, by omega⟩) h
  rw [basisElem_zero_mul_one_coord_two hd, basisElem_one_mul_zero_coord_two hd] at h2
  exact one_ne_two_of_nontrivial h2

/-- Whenever `R` is nontrivial and `3 ≤ d`, `TruncatedDividedPowerZinbiel R d` is not
associative (`(e₀ * e₀) * e₀ ≠ e₀ * (e₀ * e₀)`). -/
theorem exists_mul_assoc_ne {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (hd : 3 ≤ d) :
    ∃ x y z : TruncatedDividedPowerZinbiel R d, (x * y) * z ≠ x * (y * z) := by
  let e₀ : TruncatedDividedPowerZinbiel R d := basisElem R d ⟨0, by omega⟩
  refine ⟨e₀, e₀, e₀, fun h ↦ ?_⟩
  have h2 := congrArg (fun w : TruncatedDividedPowerZinbiel R d ↦ w ⟨2, by omega⟩) h
  have h00 : e₀ * e₀ = basisElem R d ⟨1, by omega⟩ := by
    have hlt : (0 : ℕ) + 0 + 1 < d := by omega
    dsimp [e₀]; simp only [basisElem_mul_basisElem, hlt, ↓reduceDIte]; simp
  rw [h00, basisElem_one_mul_zero_coord_two hd, basisElem_zero_mul_one_coord_two hd] at h2
  exact one_ne_two_of_nontrivial h2.symm

end LeftPowersAndWitnesses
end TruncatedDividedPowerZinbiel
