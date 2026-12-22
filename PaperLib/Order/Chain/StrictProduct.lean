/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Antichain

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators

/-!
# Strict Chain Product Posets, Diagonals, and Maximal Antichains

This module develops strict chain product posets (`∀ i : ι, Fin (n i)` equipped with the
coordinatewise strict inequality `PaperLib.Order.StrictChainLT`), diagonal equivalence classes (or
shapes), staircases (antichains under `StrictChainLT`), complete staircases (maximal antichains),
Tsai's diagonal-transversality and cardinality theorem (2020), complete-staircase trichotomy, and
uniqueness of the boundary shell, proved unconditionally under standard Lean axioms:

1. **Strict product order and comparability**: `PaperLib.Order.StrictChainLT` (`∀ i, x i < y i`),
   irreflexivity, asymmetry, and strict-order instance for `[Nonempty ι]`, transitivity, and
   `PaperLib.Order.StrictChainComparable`.
2. **Diagonals, canonical origins, and interval parameterization**: `PaperLib.Order.SameDiagonal`,
   `PaperLib.Order.sameDiagonalSetoid`, canonical minimum shift `PaperLib.Order.diagShift` and
   upper-boundary origin `PaperLib.Order.diagOrigin` in `PaperLib.Order.diagOrigins`, the quotient
   equivalence `PaperLib.Order.diagonalQuotEquivDiagOrigins`, exact diagonal count
   `#(diagOrigins n) = (∏ i, n i) - ∏ i, (n i - 1)`, and chain parameterization
   `PaperLib.Order.diagStep` up to `PaperLib.Order.diagMaxStep` with top, bottom, and unit-step
   domination properties.
3. **Staircases, complete staircases, Tsai's theorem, and trichotomy**:
   `PaperLib.Order.IsStaircase`, `PaperLib.Order.IsCompleteStaircase`,
   `PaperLib.Order.AboveStaircase`, `PaperLib.Order.BelowStaircase`, the upper bound
   `PaperLib.Order.card_le_of_isStaircase`, Tsai's theorem
   (`PaperLib.Order.IsCompleteStaircase.existsUnique_sameDiagonal`,
   `PaperLib.Order.IsCompleteStaircase.bijOn_diagOrigin`,
   `PaperLib.Order.IsCompleteStaircase.card_eq`,
   `PaperLib.Order.isCompleteStaircase_iff_isStaircase_and_card_eq`), and complete-staircase
   trichotomy (`PaperLib.Order.IsCompleteStaircase.trichotomy`) with mutual exclusivity.
4. **Boundary shell, corner uniqueness, and prefix lifting**: `PaperLib.Order.strictChainCorner`,
   `PaperLib.Order.strictChainShell`, completeness and corner-uniqueness of `strictChainShell`
   (`PaperLib.Order.eq_strictChainShell_iff_isCompleteStaircase_and_mem`), and prefix coordinate
   inclusion `PaperLib.Order.liftPoint` preserving staircases and avoiding the outer shell.
5. **Non-vacuity and separation witnesses**: explicit witnesses on `Fin 3 → Fin 3`.

## Main definitions

- `PaperLib.Order.StrictChainLT`, `PaperLib.Order.StrictChainComparable`,
  `PaperLib.Order.SameDiagonal`, `PaperLib.Order.sameDiagonalSetoid`.
- `PaperLib.Order.diagShift`, `PaperLib.Order.diagOrigin`, `PaperLib.Order.diagOrigins`,
  `PaperLib.Order.diagonalQuotEquivDiagOrigins`, `PaperLib.Order.diagMaxStep`,
  `PaperLib.Order.diagStep`.
- `PaperLib.Order.IsStaircase`, `PaperLib.Order.IsCompleteStaircase`,
  `PaperLib.Order.AboveStaircase`, `PaperLib.Order.BelowStaircase`.
- `PaperLib.Order.strictChainCorner`, `PaperLib.Order.liftPoint`,
  `PaperLib.Order.strictChainShell`.

## Main results

- `PaperLib.Order.sameDiagonal_iff_diagOrigin_eq`, `PaperLib.Order.card_diagOrigins`,
  `PaperLib.Order.card_diagonalQuot`.
- `PaperLib.Order.card_le_of_isStaircase`,
  `PaperLib.Order.IsCompleteStaircase.existsUnique_sameDiagonal`,
  `PaperLib.Order.IsCompleteStaircase.bijOn_diagOrigin`,
  `PaperLib.Order.IsCompleteStaircase.card_eq`,
  `PaperLib.Order.isCompleteStaircase_iff_isStaircase_and_card_eq`,
  `PaperLib.Order.isCompleteStaircase_of_isStaircase_of_forall_sameDiagonal`,
  `PaperLib.Order.IsCompleteStaircase.trichotomy`,
  `PaperLib.Order.IsCompleteStaircase.strictChainLT_of_belowStaircase_of_sameDiagonal`.
- `PaperLib.Order.isCompleteStaircase_strictChainShell`,
  `PaperLib.Order.eq_strictChainShell_iff_isCompleteStaircase_and_mem`,
  `PaperLib.Order.not_belowStaircase_strictChainShell`,
  `PaperLib.Order.IsStaircase.map_liftPoint`,
  `PaperLib.Order.disjoint_map_liftPoint_strictChainShell`.
- `PaperLib.Order.exists_isCompleteStaircase_ne_strictChainShell_fin_three`,
  `PaperLib.Order.exists_isStaircase_not_isCompleteStaircase_fin_three`.

## Conventions

Geometric terms ("upper-boundary", "lower-boundary", "top/bottom of a diagonal",
`PaperLib.Order.AboveStaircase`, `PaperLib.Order.BelowStaircase`) follow matrix-row orientation,
where coordinate `0` lies at the top and larger coordinates lie below; accordingly,
`StrictChainLT x s` places `x` strictly above `s`, and `StrictChainLT s x` places `x` strictly
below `s`.

## References

- S.-F. Tsai, *Two properties of maximal antichains in strict chain product posets*,
  Contributions to Discrete Mathematics **15** (2020), no. 3,
  doi:10.55016/ojs/cdm.v15i3.62663.
- K. Engel, *Sperner Theory* (1997), Encyclopedia of Mathematics and Its Applications **65**,
  Cambridge University Press.
- R. P. Stanley, *Enumerative Combinatorics, Volume 1* (2012), 2nd ed., Cambridge Studies in
  Advanced Mathematics **49**, Cambridge University Press, ISBN 978-1-107-60262-5.
* Shen-Fu Tsai, *Saturation of multidimensional 0-1 matrices*, arXiv:2208.12682 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.Order

/-! ### Strict product order and strict comparability -/

section StrictOrder

variable {ι : Type*}

/-- Coordinatewise strict order on a product of finite chains `∀ i : ι, Fin (n i)`: `x` precedes
`y` iff `x i < y i` in every coordinate `i`. -/
@[expose] def StrictChainLT {n : ι → ℕ} (x y : ∀ i : ι, Fin (n i)) : Prop :=
  ∀ i, x i < y i

/-- Definitional unfolding of `PaperLib.Order.StrictChainLT`. -/
theorem strictChainLT_def {n : ι → ℕ} (x y : ∀ i : ι, Fin (n i)) :
    StrictChainLT x y = ∀ i, x i < y i := rfl

/-- Characterization of `PaperLib.Order.StrictChainLT`. -/
theorem strictChainLT_iff {n : ι → ℕ} {x y : ∀ i : ι, Fin (n i)} :
    StrictChainLT x y ↔ ∀ i, x i < y i := Iff.rfl

/-- `PaperLib.Order.StrictChainLT` is transitive. -/
theorem strictChainLT_trans {n : ι → ℕ} {x y z : ∀ i : ι, Fin (n i)}
    (hxy : StrictChainLT x y) (hyz : StrictChainLT y z) : StrictChainLT x z :=
  fun i ↦ lt_trans (hxy i) (hyz i)

/-- Over a nonempty index type `ι`, `PaperLib.Order.StrictChainLT` is irreflexive. -/
theorem strictChainLT_irrefl [Nonempty ι] {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) :
    ¬ StrictChainLT x x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact fun h ↦ lt_irrefl (x i) (h i)

/-- Over a nonempty index type `ι`, `PaperLib.Order.StrictChainLT` is asymmetric. -/
theorem strictChainLT_asymm [Nonempty ι] {n : ι → ℕ} {x y : ∀ i : ι, Fin (n i)}
    (h : StrictChainLT x y) : ¬ StrictChainLT y x :=
  fun hyx ↦ strictChainLT_irrefl x (strictChainLT_trans h hyx)

/-- Over a nonempty index type `ι`, `StrictChainLT x y` implies `x ≠ y`. -/
theorem StrictChainLT.ne [Nonempty ι] {n : ι → ℕ} {x y : ∀ i : ι, Fin (n i)}
    (h : StrictChainLT x y) : x ≠ y := by
  rintro rfl
  exact strictChainLT_irrefl x h

/-- Over a nonempty index type `ι`, `PaperLib.Order.StrictChainLT` is a strict partial order. -/
instance instIsStrictOrderStrictChainLT [Nonempty ι] {n : ι → ℕ} :
    IsStrictOrder (∀ i : ι, Fin (n i)) StrictChainLT where
  irrefl := strictChainLT_irrefl
  trans _ _ _ := strictChainLT_trans

/-- Strict comparability of two elements in `∀ i : ι, Fin (n i)` with respect to
`PaperLib.Order.StrictChainLT`. -/
@[expose] def StrictChainComparable {n : ι → ℕ} (x y : ∀ i : ι, Fin (n i)) : Prop :=
  StrictChainLT x y ∨ StrictChainLT y x

/-- Definitional unfolding of `PaperLib.Order.StrictChainComparable`. -/
theorem strictChainComparable_def {n : ι → ℕ} (x y : ∀ i : ι, Fin (n i)) :
    StrictChainComparable x y = (StrictChainLT x y ∨ StrictChainLT y x) := rfl

@[simp, grind =]
theorem strictChainComparable_iff {n : ι → ℕ} {x y : ∀ i : ι, Fin (n i)} :
    StrictChainComparable x y ↔ StrictChainLT x y ∨ StrictChainLT y x := Iff.rfl

/-- `PaperLib.Order.StrictChainComparable` is symmetric. -/
@[symm]
theorem StrictChainComparable.symm {n : ι → ℕ} {x y : ∀ i : ι, Fin (n i)}
    (h : StrictChainComparable x y) : StrictChainComparable y x :=
  Or.symm h

/-- Decidability of `PaperLib.Order.StrictChainLT` over a finite index type `ι`. -/
instance instDecidableStrictChainLT [Fintype ι] {n : ι → ℕ}
    (x y : ∀ i : ι, Fin (n i)) : Decidable (StrictChainLT x y) :=
  Fintype.decidableForallFintype

/-- Decidability of `PaperLib.Order.StrictChainComparable` over a finite index type `ι`. -/
instance instDecidableStrictChainComparable [Fintype ι] {n : ι → ℕ}
    (x y : ∀ i : ι, Fin (n i)) : Decidable (StrictChainComparable x y) :=
  instDecidableOr

/-- Top-of-diagonal property: if `v` has a zero coordinate, no `y` satisfies
`StrictChainLT y v`. -/
theorem not_exists_strictChainLT_of_exists_zero {n : ι → ℕ} {v : ∀ i : ι, Fin (n i)}
    (hv : ∃ i, (v i : ℕ) = 0) : ¬ ∃ y, StrictChainLT y v := by
  rcases hv with ⟨i, hi⟩
  rintro ⟨y, hy⟩
  have hlt := Fin.lt_def.mp (hy i)
  omega

end StrictOrder

/-! ### Diagonals, canonical origins, and chain parameterization -/

section SameDiagonal

variable {ι : Type*}

/-- Two points `x, y : ∀ i : ι, Fin (n i)` lie on the same diagonal (or have the same shape) if
their integer coordinate differences `(x i : ℤ) - (y i : ℤ)` are independent of `i`. -/
@[expose] def SameDiagonal {n : ι → ℕ} (x y : ∀ i : ι, Fin (n i)) : Prop :=
  ∀ i j, (x i : ℤ) - (y i : ℤ) = (x j : ℤ) - (y j : ℤ)

/-- Definitional unfolding of `PaperLib.Order.SameDiagonal`. -/
theorem sameDiagonal_def {n : ι → ℕ} (x y : ∀ i : ι, Fin (n i)) :
    SameDiagonal x y = ∀ i j, (x i : ℤ) - (y i : ℤ) = (x j : ℤ) - (y j : ℤ) := rfl

/-- Characterization of `PaperLib.Order.SameDiagonal`. -/
theorem sameDiagonal_iff {n : ι → ℕ} {x y : ∀ i : ι, Fin (n i)} :
    SameDiagonal x y ↔ ∀ i j, (x i : ℤ) - (y i : ℤ) = (x j : ℤ) - (y j : ℤ) := Iff.rfl

/-- `PaperLib.Order.SameDiagonal` is reflexive. -/
@[refl]
theorem SameDiagonal.refl {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) : SameDiagonal x x :=
  fun _ _ ↦ by simp

/-- `PaperLib.Order.SameDiagonal` is symmetric. -/
@[symm]
theorem SameDiagonal.symm {n : ι → ℕ} {x y : ∀ i : ι, Fin (n i)} (h : SameDiagonal x y) :
    SameDiagonal y x :=
  fun i j ↦ by have := h i j; omega

/-- Symmetry of `PaperLib.Order.SameDiagonal` as an equivalence. -/
theorem sameDiagonal_comm {n : ι → ℕ} {x y : ∀ i : ι, Fin (n i)} :
    SameDiagonal x y ↔ SameDiagonal y x :=
  ⟨SameDiagonal.symm, SameDiagonal.symm⟩

/-- `PaperLib.Order.SameDiagonal` is transitive. -/
@[trans]
theorem SameDiagonal.trans {n : ι → ℕ} {x y z : ∀ i : ι, Fin (n i)}
    (hxy : SameDiagonal x y) (hyz : SameDiagonal y z) : SameDiagonal x z :=
  fun i j ↦ by have := hxy i j; have := hyz i j; omega

/-- Setoid of diagonals on `∀ i : ι, Fin (n i)` induced by `PaperLib.Order.SameDiagonal`. -/
@[expose] def sameDiagonalSetoid {n : ι → ℕ} : Setoid (∀ i : ι, Fin (n i)) where
  r := SameDiagonal
  iseqv := ⟨SameDiagonal.refl, SameDiagonal.symm, SameDiagonal.trans⟩

@[simp, grind =]
theorem sameDiagonalSetoid_rel {n : ι → ℕ} {x y : ∀ i : ι, Fin (n i)} :
    sameDiagonalSetoid.r x y ↔ SameDiagonal x y := Iff.rfl

/-- Over a nonempty index type `ι`, any two distinct points on the same diagonal are strictly
comparable under `PaperLib.Order.StrictChainLT`. -/
theorem strictChainComparable_of_sameDiagonal_of_ne [Nonempty ι] {n : ι → ℕ}
    {x y : ∀ i : ι, Fin (n i)} (hdiag : SameDiagonal x y) (hne : x ≠ y) :
    StrictChainComparable x y := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rcases lt_trichotomy ((x i₀ : ℤ) - (y i₀ : ℤ)) 0 with hlt | heq | hgt
  · exact Or.inl fun i ↦ Fin.lt_def.mpr (by have := hdiag i i₀; omega)
  · exfalso
    apply hne
    funext i
    exact Fin.ext (by have := hdiag i i₀; omega)
  · exact Or.inr fun i ↦ Fin.lt_def.mpr (by have := hdiag i i₀; omega)

/-- Decidability of `PaperLib.Order.SameDiagonal` over a finite index type `ι`. -/
instance instDecidableRelSameDiagonal [Fintype ι] {n : ι → ℕ} :
    DecidableRel (SameDiagonal (n := n)) :=
  fun _ _ ↦ Fintype.decidableForallFintype

end SameDiagonal

section DiagOrigin

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Minimum coordinate value `min_{j ∈ ι} x_j` of `x : ∀ i : ι, Fin (n i)`. -/
@[expose] def diagShift {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (x j : ℕ))

/-- Definitional unfolding of `PaperLib.Order.diagShift`. -/
theorem diagShift_def {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) :
    diagShift x = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (x j : ℕ)) := rfl

/-- `PaperLib.Order.diagShift x` bounds every coordinate `(x i : ℕ)` from below. -/
theorem diagShift_le {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) (i : ι) :
    diagShift x ≤ (x i : ℕ) :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- `PaperLib.Order.diagShift x` is attained at some coordinate `i : ι`. -/
theorem exists_eq_diagShift {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) :
    ∃ i, (x i : ℕ) = diagShift x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ (x j : ℕ))
  exact ⟨i, hi.symm⟩

/-- Canonical diagonal origin of `x : ∀ i : ι, Fin (n i)`, obtained by subtracting
`PaperLib.Order.diagShift x` from every coordinate. -/
@[expose] def diagOrigin {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) : ∀ i : ι, Fin (n i) :=
  fun i ↦ ⟨(x i : ℕ) - diagShift x, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (x i).isLt⟩

/-- Definitional unfolding of `PaperLib.Order.diagOrigin`. -/
theorem diagOrigin_def {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) :
    diagOrigin x =
      fun i ↦ ⟨(x i : ℕ) - diagShift x, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (x i).isLt⟩ :=
  rfl

/-- Coordinate application of `PaperLib.Order.diagOrigin`. -/
@[grind =]
theorem diagOrigin_apply {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) (i : ι) :
    diagOrigin x i =
      ⟨(x i : ℕ) - diagShift x, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (x i).isLt⟩ :=
  rfl

/-- Underlying natural-number value of `PaperLib.Order.diagOrigin x i`. -/
@[simp]
theorem val_diagOrigin {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) (i : ι) :
    (diagOrigin x i : ℕ) = (x i : ℕ) - diagShift x :=
  rfl

/-- Every canonical diagonal origin `diagOrigin x` has at least one zero coordinate. -/
theorem exists_diagOrigin_eq_zero {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) :
    ∃ i, (diagOrigin x i : ℕ) = 0 := by
  obtain ⟨i, hi⟩ := exists_eq_diagShift x
  exact ⟨i, by simp [hi]⟩

/-- Every point `x` lies on the same diagonal as its canonical origin `diagOrigin x`. -/
theorem sameDiagonal_diagOrigin {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) :
    SameDiagonal x (diagOrigin x) := by
  intro i j
  have hi := diagShift_le x i
  have hj := diagShift_le x j
  simp only [val_diagOrigin]
  omega

/-- Two points lie on the same diagonal if and only if they have the same canonical origin. -/
theorem sameDiagonal_iff_diagOrigin_eq {n : ι → ℕ} {x y : ∀ i : ι, Fin (n i)} :
    SameDiagonal x y ↔ diagOrigin x = diagOrigin y := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ (sameDiagonal_diagOrigin x).trans (h ▸ (sameDiagonal_diagOrigin y).symm)⟩
  obtain ⟨ix, hix⟩ := exists_eq_diagShift x
  obtain ⟨iy, hiy⟩ := exists_eq_diagShift y
  have hxy_ix := diagShift_le y ix
  have hxy_iy := diagShift_le x iy
  have h_iy_ix := h iy ix
  funext i
  apply Fin.ext
  have hyi := diagShift_le y i
  have h_i_ix := h i ix
  simp only [val_diagOrigin]
  omega

end DiagOrigin

section DiagOriginsFinset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Upper-boundary finset of canonical diagonal origins `{v : ∃ i, (v i : ℕ) = 0}`. -/
@[expose] def diagOrigins (n : ι → ℕ) : Finset (∀ i : ι, Fin (n i)) :=
  Finset.univ.filter (fun v ↦ ∃ i, (v i : ℕ) = 0)

/-- Definitional unfolding of `PaperLib.Order.diagOrigins`. -/
theorem diagOrigins_def (n : ι → ℕ) :
    diagOrigins n = Finset.univ.filter (fun v ↦ ∃ i, (v i : ℕ) = 0) := rfl

/-- Membership characterization for `PaperLib.Order.diagOrigins`. -/
theorem mem_diagOrigins_iff {n : ι → ℕ} {v : ∀ i : ι, Fin (n i)} :
    v ∈ diagOrigins n ↔ ∃ i, (v i : ℕ) = 0 := by simp [diagOrigins]

/-- Over a nonempty index type `ι`, `diagOrigin x` belongs to `diagOrigins n`. -/
theorem diagOrigin_mem_diagOrigins [Nonempty ι] {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) :
    diagOrigin x ∈ diagOrigins n :=
  mem_diagOrigins_iff.mpr (exists_diagOrigin_eq_zero x)

/-- `diagOrigin` fixes every element of `diagOrigins n`. -/
theorem diagOrigin_eq_self_of_mem_diagOrigins [Nonempty ι] {n : ι → ℕ}
    {v : ∀ i : ι, Fin (n i)} (hv : v ∈ diagOrigins n) : diagOrigin v = v := by
  obtain ⟨i, hi⟩ := mem_diagOrigins_iff.mp hv
  have h0 : diagShift v = 0 := Nat.eq_zero_of_le_zero (hi ▸ diagShift_le v i)
  funext j
  ext
  simp [h0]

/-- Top-of-diagonal property for `v ∈ diagOrigins n`: no `y` satisfies `StrictChainLT y v`. -/
theorem not_exists_strictChainLT_of_mem_diagOrigins {n : ι → ℕ}
    {v : ∀ i : ι, Fin (n i)} (hv : v ∈ diagOrigins n) : ¬ ∃ y, StrictChainLT y v :=
  not_exists_strictChainLT_of_exists_zero (mem_diagOrigins_iff.mp hv)

/-- Exact cardinality `(∏ i, n i) - ∏ i, (n i - 1)` of the diagonal-origin boundary
`diagOrigins n` when every chain length is positive. -/
theorem card_diagOrigins {n : ι → ℕ} (hn : ∀ i, 0 < n i) :
    #(diagOrigins n) = (∏ i, n i) - ∏ i, (n i - 1) := by
  have hcompl : diagOrigins n = (Fintype.piFinset fun i ↦ Finset.univ.erase ⟨0, hn i⟩)ᶜ := by
    ext v
    simp only [mem_diagOrigins_iff, Finset.mem_compl, Fintype.mem_piFinset, Finset.mem_erase,
      Finset.mem_univ, and_true, Fin.ext_iff, not_forall, Decidable.not_not]
  rw [hcompl, Finset.card_compl, Fintype.card_pi, Fintype.card_piFinset]
  simp [Finset.card_erase_of_mem (Finset.mem_univ _)]

/-- Canonical `Fintype` instance on `Quotient (sameDiagonalSetoid (n := n))`. -/
instance instFintypeQuotientSameDiagonal {n : ι → ℕ} :
    Fintype (Quotient (sameDiagonalSetoid (n := n))) :=
  @Quotient.fintype _ _ (sameDiagonalSetoid (n := n)) instDecidableRelSameDiagonal

/-- Explicit equivalence between the quotient by `PaperLib.Order.sameDiagonalSetoid` and the
subtype of canonical origins `diagOrigins n`. -/
@[expose] def diagonalQuotEquivDiagOrigins [Nonempty ι] {n : ι → ℕ} :
    Quotient (sameDiagonalSetoid (n := n)) ≃ {v // v ∈ diagOrigins n} where
  toFun :=
    Quotient.lift (fun x ↦ ⟨diagOrigin x, diagOrigin_mem_diagOrigins x⟩)
      (fun _ _ h ↦ Subtype.ext (sameDiagonal_iff_diagOrigin_eq.mp h))
  invFun v := Quotient.mk (sameDiagonalSetoid (n := n)) v.val
  left_inv := Quotient.ind fun x ↦ Quotient.sound (sameDiagonal_diagOrigin x).symm
  right_inv := fun ⟨_, hv⟩ ↦ Subtype.ext (diagOrigin_eq_self_of_mem_diagOrigins hv)

@[simp]
theorem diagonalQuotEquivDiagOrigins_apply_mk [Nonempty ι] {n : ι → ℕ}
    (x : ∀ i : ι, Fin (n i)) :
    (diagonalQuotEquivDiagOrigins (Quotient.mk (sameDiagonalSetoid (n := n)) x)).val =
      diagOrigin x := rfl

@[simp]
theorem diagonalQuotEquivDiagOrigins_symm_apply [Nonempty ι] {n : ι → ℕ}
    (v : {v // v ∈ diagOrigins n}) :
    diagonalQuotEquivDiagOrigins.symm v = Quotient.mk (sameDiagonalSetoid (n := n)) v.val := rfl

/-- Exact cardinality `(∏ i, n i) - ∏ i, (n i - 1)` of the diagonal quotient
`Quotient (sameDiagonalSetoid (n := n))`. -/
theorem card_diagonalQuot [Nonempty ι] {n : ι → ℕ} (hn : ∀ i, 0 < n i) :
    Fintype.card (Quotient (sameDiagonalSetoid (n := n))) = (∏ i, n i) - ∏ i, (n i - 1) := by
  rw [Fintype.card_congr diagonalQuotEquivDiagOrigins, Fintype.card_coe, card_diagOrigins hn]

end DiagOriginsFinset

section DiagParam

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum diagonal step `min_{j ∈ ι} (n j - 1 - x j)` from `x` to the lower boundary shell. -/
@[expose] def diagMaxStep {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ n j - 1 - (x j : ℕ))

/-- Definitional unfolding of `PaperLib.Order.diagMaxStep`. -/
theorem diagMaxStep_def {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) :
    diagMaxStep x = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ n j - 1 - (x j : ℕ)) := rfl

/-- `PaperLib.Order.diagMaxStep x` is at most `n i - 1 - (x i : ℕ)` for every coordinate `i`. -/
theorem diagMaxStep_le {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) (i : ι) :
    diagMaxStep x ≤ n i - 1 - (x i : ℕ) :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- `PaperLib.Order.diagMaxStep x` is attained at some coordinate `j : ι`. -/
theorem exists_eq_diagMaxStep {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) :
    ∃ j, n j - 1 - (x j : ℕ) = diagMaxStep x := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ n j - 1 - (x j : ℕ))
  exact ⟨j, hj.symm⟩

/-- Point `v + t • 1` obtained by stepping `t ≤ diagMaxStep v` units along the diagonal from
`v`. -/
@[expose] def diagStep {n : ι → ℕ} (v : ∀ i : ι, Fin (n i)) (t : ℕ) (ht : t ≤ diagMaxStep v) :
    ∀ i : ι, Fin (n i) :=
  fun i ↦ ⟨(v i : ℕ) + t, by have := diagMaxStep_le v i; have := (v i).isLt; omega⟩

/-- Definitional unfolding of `PaperLib.Order.diagStep`. -/
theorem diagStep_def {n : ι → ℕ} (v : ∀ i : ι, Fin (n i)) (t : ℕ) (ht : t ≤ diagMaxStep v) :
    diagStep v t ht =
      fun i ↦ ⟨(v i : ℕ) + t, by have := diagMaxStep_le v i; have := (v i).isLt; omega⟩ :=
  rfl

/-- Coordinate application of `PaperLib.Order.diagStep`. -/
@[grind =]
theorem diagStep_apply {n : ι → ℕ} (v : ∀ i : ι, Fin (n i)) (t : ℕ) (ht : t ≤ diagMaxStep v)
    (i : ι) :
    diagStep v t ht i =
      ⟨(v i : ℕ) + t, by have := diagMaxStep_le v i; have := (v i).isLt; omega⟩ :=
  rfl

/-- Underlying natural-number value of `PaperLib.Order.diagStep v t ht i`. -/
@[simp]
theorem val_diagStep {n : ι → ℕ} (v : ∀ i : ι, Fin (n i)) (t : ℕ) (ht : t ≤ diagMaxStep v)
    (i : ι) :
    (diagStep v t ht i : ℕ) = (v i : ℕ) + t :=
  rfl

@[simp]
theorem diagStep_zero {n : ι → ℕ} (v : ∀ i : ι, Fin (n i)) (h0 : 0 ≤ diagMaxStep v) :
    diagStep v 0 h0 = v := by
  funext i
  ext
  simp

/-- Every diagonal step `diagStep v t ht` lies on the same diagonal as `v`. -/
theorem sameDiagonal_diagStep {n : ι → ℕ} (v : ∀ i : ι, Fin (n i)) (t : ℕ)
    (ht : t ≤ diagMaxStep v) : SameDiagonal (diagStep v t ht) v := by
  intro i j
  simp only [val_diagStep]
  omega

/-- Along the diagonal from `v`, `diagStep v s hs` strictly precedes `diagStep v t ht` if and
only if `s < t`. -/
@[grind =]
theorem strictChainLT_diagStep_iff {n : ι → ℕ} (v : ∀ i : ι, Fin (n i)) {s t : ℕ}
    (hs : s ≤ diagMaxStep v) (ht : t ≤ diagMaxStep v) :
    StrictChainLT (diagStep v s hs) (diagStep v t ht) ↔ s < t := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun h ↦ ?_, fun h i ↦ Fin.lt_def.mpr (by simp [h])⟩
  have hi₀ := Fin.lt_def.mp (h i₀)
  simp only [val_diagStep] at hi₀
  omega

/-- Every element `x` on the diagonal of an origin `v` (with `∃ i, (v i : ℕ) = 0`) has the form
`diagStep v t ht` for `t = diagShift x ≤ diagMaxStep v`. -/
theorem exists_diagStep_of_sameDiagonal {n : ι → ℕ} {v x : ∀ i : ι, Fin (n i)}
    (hv : ∃ i, (v i : ℕ) = 0) (h : SameDiagonal x v) :
    ∃ (t : ℕ) (ht : t ≤ diagMaxStep v), x = diagStep v t ht := by
  obtain ⟨i₀, hi₀⟩ := hv
  have hshift : diagShift v = 0 := Nat.eq_zero_of_le_zero (hi₀ ▸ diagShift_le v i₀)
  have horig : diagOrigin x = v := by
    rw [sameDiagonal_iff_diagOrigin_eq.mp h]
    funext j
    ext
    simp [hshift]
  have hval : ∀ j, (x j : ℕ) = (v j : ℕ) + diagShift x := fun j ↦ by
    have hvj : (diagOrigin x j : ℕ) = (v j : ℕ) := congrArg Fin.val (congrFun horig j)
    have hle := diagShift_le x j
    simp only [val_diagOrigin] at hvj
    omega
  have ht : diagShift x ≤ diagMaxStep v := by
    refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_
    have hj := (x j).isLt
    have hvj := hval j
    omega
  exact ⟨diagShift x, ht, funext fun j ↦ Fin.ext (by simp [hval j])⟩

/-- Bottom-of-diagonal shell membership: at `w = diagStep v (diagMaxStep v) le_rfl`, at least one
coordinate satisfies `(w j : ℕ) + 1 = n j`. -/
theorem exists_val_add_one_eq_diagStep_max {n : ι → ℕ} (v : ∀ i : ι, Fin (n i)) :
    ∃ j, (diagStep v (diagMaxStep v) le_rfl j : ℕ) + 1 = n j := by
  obtain ⟨j, hj⟩ := exists_eq_diagMaxStep v
  exact ⟨j, by have := (v j).isLt; simp only [val_diagStep]; omega⟩

/-- Bottom-of-diagonal maximality: at `w = diagStep v (diagMaxStep v) le_rfl`, no `y` satisfies
`StrictChainLT w y`. -/
theorem not_exists_strictChainLT_diagStep_max {n : ι → ℕ} (v : ∀ i : ι, Fin (n i)) :
    ¬ ∃ y, StrictChainLT (diagStep v (diagMaxStep v) le_rfl) y := by
  obtain ⟨j, hj⟩ := exists_val_add_one_eq_diagStep_max v
  rintro ⟨y, hy⟩
  have hlt := Fin.lt_def.mp (hy j)
  omega

/-- If `StrictChainLT u y`, then `u` can advance at least one diagonal step
(`1 ≤ diagMaxStep u`). -/
theorem one_le_diagMaxStep_of_strictChainLT {n : ι → ℕ} {u y : ∀ i : ι, Fin (n i)}
    (h : StrictChainLT u y) : 1 ≤ diagMaxStep u := by
  refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_
  have hlt := Fin.lt_def.mp (h j)
  omega

/-- Unit-step domination: if `StrictChainLT u y`, then stepping one diagonal unit from `u` stays
coordinatewise `≤ y`. -/
theorem val_diagStep_one_le_of_strictChainLT {n : ι → ℕ} {u y : ∀ i : ι, Fin (n i)}
    (h : StrictChainLT u y) (hu : 1 ≤ diagMaxStep u) (i : ι) :
    (diagStep u 1 hu i : ℕ) ≤ (y i : ℕ) := by
  have hlt := Fin.lt_def.mp (h i)
  simp only [val_diagStep]
  omega

end DiagParam

/-! ### Staircases, complete staircases, Tsai's theorem, and trichotomy -/

section StaircaseDefs

variable {ι : Type*}

/-- A finset `S` in `∀ i : ι, Fin (n i)` is a *staircase* if it is an antichain under the strict
product order `PaperLib.Order.StrictChainLT`. -/
@[expose] def IsStaircase {n : ι → ℕ} (S : Finset (∀ i : ι, Fin (n i))) : Prop :=
  IsAntichain StrictChainLT (S : Set (∀ i : ι, Fin (n i)))

/-- Definitional unfolding of `PaperLib.Order.IsStaircase`. -/
theorem isStaircase_def {n : ι → ℕ} (S : Finset (∀ i : ι, Fin (n i))) :
    IsStaircase S = IsAntichain StrictChainLT (S : Set (∀ i : ι, Fin (n i))) := rfl

/-- Characterization of `PaperLib.Order.IsStaircase`. -/
theorem isStaircase_iff {n : ι → ℕ} {S : Finset (∀ i : ι, Fin (n i))} :
    IsStaircase S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → ¬ StrictChainLT x y := by
  simp [IsStaircase, IsAntichain, Set.Pairwise]

/-- The empty finset is a staircase. -/
theorem isStaircase_empty {n : ι → ℕ} : IsStaircase (∅ : Finset (∀ i : ι, Fin (n i))) := by
  simp [IsStaircase]

/-- Every singleton finset is a staircase. -/
theorem isStaircase_singleton {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) : IsStaircase {x} := by
  simp [IsStaircase]

/-- Subsets of staircases are staircases. -/
theorem IsStaircase.subset {n : ι → ℕ} {S T : Finset (∀ i : ι, Fin (n i))}
    (hT : IsStaircase T) (hST : S ⊆ T) : IsStaircase S :=
  IsAntichain.subset hT (Finset.coe_subset.mpr hST)

/-- Over a nonempty index type `ι`, no two elements of a staircase satisfy `StrictChainLT x y`. -/
theorem IsStaircase.not_strictChainLT [Nonempty ι] {n : ι → ℕ}
    {S : Finset (∀ i : ι, Fin (n i))} (hS : IsStaircase S) {x y : ∀ i : ι, Fin (n i)}
    (hx : x ∈ S) (hy : y ∈ S) : ¬ StrictChainLT x y :=
  fun h ↦ hS hx hy h.ne h

/-- Over a nonempty index type `ι`, a staircase contains at most one element on each diagonal. -/
theorem IsStaircase.eq_of_sameDiagonal [Nonempty ι] {n : ι → ℕ}
    {S : Finset (∀ i : ι, Fin (n i))} (hS : IsStaircase S) {x y : ∀ i : ι, Fin (n i)}
    (hx : x ∈ S) (hy : y ∈ S) (hdiag : SameDiagonal x y) : x = y := by
  by_contra hne
  rcases strictChainComparable_of_sameDiagonal_of_ne hdiag hne with hxy | hyx
  · exact hS.not_strictChainLT hx hy hxy
  · exact hS.not_strictChainLT hy hx hyx

/-- A finset `S` in `∀ i : ι, Fin (n i)` is a *complete staircase* if it is a maximal antichain
with respect to `PaperLib.Order.IsStaircase`. -/
@[expose] def IsCompleteStaircase {n : ι → ℕ} (S : Finset (∀ i : ι, Fin (n i))) : Prop :=
  Maximal IsStaircase S

/-- Definitional unfolding of `PaperLib.Order.IsCompleteStaircase`. -/
theorem isCompleteStaircase_def {n : ι → ℕ} (S : Finset (∀ i : ι, Fin (n i))) :
    IsCompleteStaircase S = Maximal IsStaircase S := rfl

/-- Characterization of `PaperLib.Order.IsCompleteStaircase`. -/
theorem isCompleteStaircase_iff {n : ι → ℕ} {S : Finset (∀ i : ι, Fin (n i))} :
    IsCompleteStaircase S ↔
      IsStaircase S ∧ ∀ ⦃T : Finset (∀ i : ι, Fin (n i))⦄, IsStaircase T → S ⊆ T → T ⊆ S :=
  Iff.rfl

/-- Every complete staircase is a staircase. -/
theorem IsCompleteStaircase.isStaircase {n : ι → ℕ} {S : Finset (∀ i : ι, Fin (n i))}
    (hS : IsCompleteStaircase S) : IsStaircase S :=
  hS.prop

/-- `x` lies strictly above the staircase `S` (using matrix-row orientation, where coordinate `0`
is at the top and larger coordinates lie below) if `StrictChainLT x s` for some `s ∈ S`. -/
@[expose] def AboveStaircase {n : ι → ℕ} (S : Finset (∀ i : ι, Fin (n i)))
    (x : ∀ i : ι, Fin (n i)) : Prop :=
  ∃ s ∈ S, StrictChainLT x s

/-- Definitional unfolding of `PaperLib.Order.AboveStaircase`. -/
theorem aboveStaircase_def {n : ι → ℕ} (S : Finset (∀ i : ι, Fin (n i)))
    (x : ∀ i : ι, Fin (n i)) : AboveStaircase S x = ∃ s ∈ S, StrictChainLT x s := rfl

/-- Characterization of `PaperLib.Order.AboveStaircase`. -/
theorem aboveStaircase_iff {n : ι → ℕ} {S : Finset (∀ i : ι, Fin (n i))}
    {x : ∀ i : ι, Fin (n i)} : AboveStaircase S x ↔ ∃ s ∈ S, StrictChainLT x s := Iff.rfl

/-- `x` lies strictly below the staircase `S` (using matrix-row orientation, where coordinate `0`
is at the top and larger coordinates lie below) if `StrictChainLT s x` for some `s ∈ S`. -/
@[expose] def BelowStaircase {n : ι → ℕ} (S : Finset (∀ i : ι, Fin (n i)))
    (x : ∀ i : ι, Fin (n i)) : Prop :=
  ∃ s ∈ S, StrictChainLT s x

/-- Definitional unfolding of `PaperLib.Order.BelowStaircase`. -/
theorem belowStaircase_def {n : ι → ℕ} (S : Finset (∀ i : ι, Fin (n i)))
    (x : ∀ i : ι, Fin (n i)) : BelowStaircase S x = ∃ s ∈ S, StrictChainLT s x := rfl

/-- Characterization of `PaperLib.Order.BelowStaircase`. -/
theorem belowStaircase_iff {n : ι → ℕ} {S : Finset (∀ i : ι, Fin (n i))}
    {x : ∀ i : ι, Fin (n i)} : BelowStaircase S x ↔ ∃ s ∈ S, StrictChainLT s x := Iff.rfl

/-- An element of a staircase `S` cannot lie strictly above `S`. -/
theorem IsStaircase.not_aboveStaircase_of_mem [Nonempty ι] {n : ι → ℕ}
    {S : Finset (∀ i : ι, Fin (n i))} (hS : IsStaircase S) {x : ∀ i : ι, Fin (n i)}
    (hx : x ∈ S) : ¬ AboveStaircase S x := by
  rintro ⟨s, hs, hxs⟩
  exact hS.not_strictChainLT hx hs hxs

/-- An element of a staircase `S` cannot lie strictly below `S`. -/
theorem IsStaircase.not_belowStaircase_of_mem [Nonempty ι] {n : ι → ℕ}
    {S : Finset (∀ i : ι, Fin (n i))} (hS : IsStaircase S) {x : ∀ i : ι, Fin (n i)}
    (hx : x ∈ S) : ¬ BelowStaircase S x := by
  rintro ⟨s, hs, hsx⟩
  exact hS.not_strictChainLT hs hx hsx

/-- No point can simultaneously lie strictly above and strictly below a staircase `S`. -/
theorem IsStaircase.not_aboveStaircase_and_belowStaircase [Nonempty ι] {n : ι → ℕ}
    {S : Finset (∀ i : ι, Fin (n i))} (hS : IsStaircase S) (x : ∀ i : ι, Fin (n i)) :
    ¬ (AboveStaircase S x ∧ BelowStaircase S x) := by
  rintro ⟨⟨s₁, hs₁, hxs₁⟩, ⟨s₂, hs₂, hs₂x⟩⟩
  exact hS.not_strictChainLT hs₂ hs₁ (strictChainLT_trans hs₂x hxs₁)

private lemma IsCompleteStaircase.above_or_below_of_notMem {n : ι → ℕ}
    {S : Finset (∀ i : ι, Fin (n i))} (hS : IsCompleteStaircase S) {x : ∀ i : ι, Fin (n i)}
    (hx : x ∉ S) : AboveStaircase S x ∨ BelowStaircase S x := by
  classical
  by_contra! h
  rcases h with ⟨hnotA, hnotB⟩
  have hins : IsStaircase (insert x S) := by
    rw [isStaircase_iff]
    intro a ha b hb hne hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hne rfl
    · exact hnotA ⟨b, hb, hab⟩
    · exact hnotB ⟨a, ha, hab⟩
    · exact isStaircase_iff.mp hS.isStaircase ha hb hne hab
  have hmem : x ∈ S := hS.2 hins (Finset.subset_insert x S) (Finset.mem_insert_self x S)
  exact hx hmem

/-- Complete-staircase trichotomy: for any complete staircase `S`, every `x` satisfies at least
one of `AboveStaircase S x`, `x ∈ S`, or `BelowStaircase S x` (mutually exclusive for
`[Nonempty ι]`). -/
theorem IsCompleteStaircase.trichotomy {n : ι → ℕ} {S : Finset (∀ i : ι, Fin (n i))}
    (hS : IsCompleteStaircase S) (x : ∀ i : ι, Fin (n i)) :
    AboveStaircase S x ∨ x ∈ S ∨ BelowStaircase S x := by
  classical
  by_cases hx : x ∈ S
  · exact Or.inr (Or.inl hx)
  · rcases hS.above_or_below_of_notMem hx with hA | hB
    · exact Or.inl hA
    · exact Or.inr (Or.inr hB)

/-- If `x` lies strictly below a complete staircase `S` and `s ∈ S` lies on the same diagonal as
`x`, then `StrictChainLT s x`. -/
theorem IsCompleteStaircase.strictChainLT_of_belowStaircase_of_sameDiagonal [Nonempty ι]
    {n : ι → ℕ} {S : Finset (∀ i : ι, Fin (n i))} (hS : IsCompleteStaircase S)
    {x s : ∀ i : ι, Fin (n i)} (hbelow : BelowStaircase S x) (hs : s ∈ S)
    (hdiag : SameDiagonal s x) : StrictChainLT s x := by
  have hne : s ≠ x := fun h ↦ hS.isStaircase.not_belowStaircase_of_mem hs (h ▸ hbelow)
  rcases strictChainComparable_of_sameDiagonal_of_ne hdiag hne with hsx | hxs
  · exact hsx
  · exact False.elim (hS.isStaircase.not_aboveStaircase_and_belowStaircase x ⟨⟨s, hs, hxs⟩, hbelow⟩)

/-- Any staircase intersecting every diagonal is a complete staircase. -/
theorem isCompleteStaircase_of_isStaircase_of_forall_sameDiagonal [Nonempty ι] {n : ι → ℕ}
    {S : Finset (∀ i : ι, Fin (n i))} (hS : IsStaircase S)
    (hcov : ∀ x, ∃ s ∈ S, SameDiagonal s x) : IsCompleteStaircase S := by
  rw [isCompleteStaircase_iff]
  refine ⟨hS, fun T hT hST t ht ↦ ?_⟩
  obtain ⟨s, hs, hdiag⟩ := hcov t
  exact hT.eq_of_sameDiagonal (hST hs) ht hdiag ▸ hs

end StaircaseDefs

section TsaiUnique

variable {ι : Type*} [Finite ι] [Nonempty ι]

/-- **Tsai's theorem (2020)**: every complete staircase intersects every diagonal in a unique
element. -/
theorem IsCompleteStaircase.existsUnique_sameDiagonal {n : ι → ℕ}
    {S : Finset (∀ i : ι, Fin (n i))} (hS : IsCompleteStaircase S)
    (x : ∀ i : ι, Fin (n i)) :
    ∃! s, s ∈ S ∧ SameDiagonal s x := by
  let _ := Fintype.ofFinite ι
  -- Step 1: Assume no element of `S` shares the diagonal of `x`, and let `v = diagOrigin x`.
  have hex : ∃ s, s ∈ S ∧ SameDiagonal s x := by
    by_contra! hmiss
    let v := diagOrigin x
    have hv_miss : ∀ t (ht : t ≤ diagMaxStep v), diagStep v t ht ∉ S := by
      intro t ht hmem
      exact hmiss (diagStep v t ht) hmem
        ((sameDiagonal_diagStep v t ht).trans (sameDiagonal_diagOrigin x).symm)
    -- Step 2: Induct along the diagonal `diagStep v t ht` to place every step strictly above `S`.
    have hall : ∀ t (ht : t ≤ diagMaxStep v), AboveStaircase S (diagStep v t ht) := by
      intro t
      induction t with
      | zero =>
        intro ht
        rcases hS.above_or_below_of_notMem (hv_miss 0 ht) with hA | ⟨s, _, hsv⟩
        · exact hA
        · exfalso
          rw [diagStep_zero] at hsv
          exact not_exists_strictChainLT_of_exists_zero (exists_diagOrigin_eq_zero x) ⟨s, hsv⟩
      | succ t ih =>
        intro ht1
        have ht : t ≤ diagMaxStep v := Nat.le_of_succ_le ht1
        obtain ⟨s₁, hs₁, hlt₁⟩ := ih ht
        rcases hS.above_or_below_of_notMem (hv_miss (t + 1) ht1) with hA | ⟨s₂, hs₂, hlt₂⟩
        · exact hA
        · exfalso
          have hs₂s₁ : StrictChainLT s₂ s₁ := fun i ↦ by
            have h1 := Fin.lt_def.mp (hlt₁ i)
            have h2 := Fin.lt_def.mp (hlt₂ i)
            simp only [val_diagStep] at h1 h2
            exact Fin.lt_def.mpr (by omega)
          exact hS.isStaircase.not_strictChainLT hs₂ hs₁ hs₂s₁
    -- Step 3: Evaluate at `t = diagMaxStep v` to contradict bottom-of-diagonal maximality.
    obtain ⟨s, _, hmax⟩ := hall (diagMaxStep v) le_rfl
    exact not_exists_strictChainLT_diagStep_max v ⟨s, hmax⟩
  obtain ⟨s, hs, hdiag⟩ := hex
  refine ⟨s, ⟨hs, hdiag⟩, fun s' ⟨hs', hdiag'⟩ ↦ ?_⟩
  exact hS.isStaircase.eq_of_sameDiagonal hs' hs (hdiag'.trans hdiag.symm)

end TsaiUnique

section TsaiTheorem

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Every staircase in `∀ i : ι, Fin (n i)` has cardinality at most
`(∏ i, n i) - ∏ i, (n i - 1)`. -/
theorem card_le_of_isStaircase {n : ι → ℕ} {S : Finset (∀ i : ι, Fin (n i))}
    (hS : IsStaircase S) (hn : ∀ i, 0 < n i) :
    #S ≤ (∏ i, n i) - ∏ i, (n i - 1) := by
  classical
  rw [← card_diagOrigins hn]
  refine Finset.card_le_card_of_injOn diagOrigin (fun s _ ↦ diagOrigin_mem_diagOrigins s) ?_
  intro s₁ hs₁ s₂ hs₂ heq
  exact hS.eq_of_sameDiagonal hs₁ hs₂ (sameDiagonal_iff_diagOrigin_eq.mpr heq)

/-- **Tsai's theorem (bijective form)**: for any complete staircase `S`, `PaperLib.Order.diagOrigin`
restricts to a bijection from `S` onto `PaperLib.Order.diagOrigins n`. -/
theorem IsCompleteStaircase.bijOn_diagOrigin [DecidableEq ι] {n : ι → ℕ}
    {S : Finset (∀ i : ι, Fin (n i))} (hS : IsCompleteStaircase S) :
    Set.BijOn diagOrigin (S : Set (∀ i : ι, Fin (n i)))
      (diagOrigins n : Set (∀ i : ι, Fin (n i))) := by
  refine ⟨fun s _ ↦ diagOrigin_mem_diagOrigins s, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    exact hS.isStaircase.eq_of_sameDiagonal hs₁ hs₂ (sameDiagonal_iff_diagOrigin_eq.mpr heq)
  · intro v hv
    obtain ⟨s, ⟨hs, hdiag⟩, _⟩ := hS.existsUnique_sameDiagonal v
    exact ⟨s, hs, (sameDiagonal_iff_diagOrigin_eq.mp hdiag).trans
      (diagOrigin_eq_self_of_mem_diagOrigins hv)⟩

/-- **Tsai's theorem (cardinality form)**: every complete staircase in `∀ i : ι, Fin (n i)` has
cardinality `(∏ i, n i) - ∏ i, (n i - 1)`. -/
theorem IsCompleteStaircase.card_eq {n : ι → ℕ} {S : Finset (∀ i : ι, Fin (n i))}
    (hS : IsCompleteStaircase S) (hn : ∀ i, 0 < n i) :
    #S = (∏ i, n i) - ∏ i, (n i - 1) := by
  classical
  have hbij := hS.bijOn_diagOrigin
  rw [Finset.card_bij (fun s _ ↦ diagOrigin s) (fun s hs ↦ hbij.mapsTo hs)
    (fun _ hs₁ _ hs₂ h ↦ hbij.injOn hs₁ hs₂ h)
    (fun v hv ↦ by obtain ⟨s, hs, rfl⟩ := hbij.surjOn hv; exact ⟨s, hs, rfl⟩),
    card_diagOrigins hn]

/-- A finset `S` is a complete staircase if and only if it is a staircase of cardinality
`(∏ i, n i) - ∏ i, (n i - 1)`. -/
theorem isCompleteStaircase_iff_isStaircase_and_card_eq {n : ι → ℕ}
    {S : Finset (∀ i : ι, Fin (n i))} (hn : ∀ i, 0 < n i) :
    IsCompleteStaircase S ↔ IsStaircase S ∧ #S = (∏ i, n i) - ∏ i, (n i - 1) := by
  refine ⟨fun hS ↦ ⟨hS.isStaircase, hS.card_eq hn⟩, fun ⟨hS, hcard⟩ ↦ ?_⟩
  classical
  have hinj : Set.InjOn diagOrigin (S : Set (∀ i : ι, Fin (n i))) :=
    fun s₁ hs₁ s₂ hs₂ heq ↦ hS.eq_of_sameDiagonal hs₁ hs₂ (sameDiagonal_iff_diagOrigin_eq.mpr heq)
  have hsub : S.image diagOrigin ⊆ diagOrigins n := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
    exact diagOrigin_mem_diagOrigins s
  have himg : S.image diagOrigin = diagOrigins n := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinj, hcard, card_diagOrigins hn]
  refine isCompleteStaircase_of_isStaircase_of_forall_sameDiagonal hS fun x ↦ ?_
  have hx : diagOrigin x ∈ S.image diagOrigin := himg ▸ diagOrigin_mem_diagOrigins x
  rcases Finset.mem_image.mp hx with ⟨s, hs, hso⟩
  exact ⟨s, hs, sameDiagonal_iff_diagOrigin_eq.mpr hso⟩

/-- The upper-boundary finset `PaperLib.Order.diagOrigins n` is itself a complete staircase. -/
theorem isCompleteStaircase_diagOrigins [DecidableEq ι] (n : ι → ℕ) :
    IsCompleteStaircase (diagOrigins n) := by
  refine isCompleteStaircase_of_isStaircase_of_forall_sameDiagonal ?_
    fun x ↦ ⟨diagOrigin x, diagOrigin_mem_diagOrigins x, (sameDiagonal_diagOrigin x).symm⟩
  rw [isStaircase_iff]
  intro x _ y hy _ hxy
  exact not_exists_strictChainLT_of_mem_diagOrigins hy ⟨x, hxy⟩

end TsaiTheorem

/-! ### Boundary shell, corner uniqueness, and prefix inclusion -/

section ShellAndPrefix

variable {ι : Type*}

/-- Bottom-most corner `(n i - 1)_{i ∈ ι}` of `∀ i : ι, Fin (n i)` when all `n i` are positive. -/
@[expose] def strictChainCorner {n : ι → ℕ} (hn : ∀ i, 0 < n i) : ∀ i : ι, Fin (n i) :=
  fun i ↦ ⟨n i - 1, Nat.sub_lt (hn i) Nat.one_pos⟩

/-- Definitional unfolding of `PaperLib.Order.strictChainCorner`. -/
theorem strictChainCorner_def {n : ι → ℕ} (hn : ∀ i, 0 < n i) :
    strictChainCorner hn = fun i ↦ ⟨n i - 1, Nat.sub_lt (hn i) Nat.one_pos⟩ := rfl

/-- Coordinate application of `PaperLib.Order.strictChainCorner`. -/
@[grind =]
theorem strictChainCorner_apply {n : ι → ℕ} (hn : ∀ i, 0 < n i) (i : ι) :
    strictChainCorner hn i = ⟨n i - 1, Nat.sub_lt (hn i) Nat.one_pos⟩ := rfl

/-- Underlying natural-number value of `PaperLib.Order.strictChainCorner hn i`. -/
@[simp]
theorem val_strictChainCorner {n : ι → ℕ} (hn : ∀ i, 0 < n i) (i : ι) :
    (strictChainCorner hn i : ℕ) = n i - 1 := rfl

/-- Coordinatewise prefix embedding `(∀ i, Fin (m i)) ↪ (∀ i, Fin (n i))` induced by
`m i ≤ n i`. -/
@[expose] def liftPoint {m n : ι → ℕ} (hmn : ∀ i, m i ≤ n i) :
    (∀ i : ι, Fin (m i)) ↪ (∀ i : ι, Fin (n i)) where
  toFun x i := Fin.castLE (hmn i) (x i)
  inj' _ _ h := funext fun i ↦ Fin.castLE_injective (hmn i) (congrFun h i)

/-- Definitional unfolding of `PaperLib.Order.liftPoint`. -/
theorem liftPoint_def {m n : ι → ℕ} (hmn : ∀ i, m i ≤ n i) (x : ∀ i : ι, Fin (m i)) :
    liftPoint hmn x = fun i ↦ Fin.castLE (hmn i) (x i) := rfl

@[simp, grind =]
theorem liftPoint_apply {m n : ι → ℕ} (hmn : ∀ i, m i ≤ n i) (x : ∀ i : ι, Fin (m i)) (i : ι) :
    liftPoint hmn x i = Fin.castLE (hmn i) (x i) := rfl

/-- `PaperLib.Order.liftPoint hmn` reflects and preserves `PaperLib.Order.StrictChainLT`. -/
@[grind =]
theorem strictChainLT_liftPoint_iff {m n : ι → ℕ} (hmn : ∀ i, m i ≤ n i)
    {x y : ∀ i : ι, Fin (m i)} :
    StrictChainLT (liftPoint hmn x) (liftPoint hmn y) ↔ StrictChainLT x y := by
  simp [StrictChainLT]

/-- Prefix coordinate inclusion `PaperLib.Order.liftPoint hmn` preserves staircases. -/
theorem IsStaircase.map_liftPoint {m n : ι → ℕ} {S : Finset (∀ i : ι, Fin (m i))}
    (hS : IsStaircase S) (hmn : ∀ i, m i ≤ n i) : IsStaircase (S.map (liftPoint hmn)) := by
  rw [isStaircase_iff]
  intro x hx y hy hne
  rcases Finset.mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
  rw [strictChainLT_liftPoint_iff]
  exact isStaircase_iff.mp hS hx₀ hy₀ (fun h ↦ hne (congrArg _ h))

/-- `S.map (PaperLib.Order.liftPoint hmn)` is a staircase if and only if `S` is a staircase. -/
theorem isStaircase_map_liftPoint_iff {m n : ι → ℕ} (hmn : ∀ i, m i ≤ n i)
    {S : Finset (∀ i : ι, Fin (m i))} :
    IsStaircase (S.map (liftPoint hmn)) ↔ IsStaircase S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_liftPoint hmn⟩
  rw [isStaircase_iff]
  intro x hx y hy hne hlt
  exact isStaircase_iff.mp h (Finset.mem_map_of_mem _ hx) (Finset.mem_map_of_mem _ hy)
    ((liftPoint hmn).injective.ne hne) ((strictChainLT_liftPoint_iff hmn).mpr hlt)

end ShellAndPrefix

section ShellFinset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lower-boundary shell `{x : ∃ i, (x i : ℕ) + 1 = n i}` of `∀ i : ι, Fin (n i)`. -/
@[expose] def strictChainShell (n : ι → ℕ) : Finset (∀ i : ι, Fin (n i)) :=
  Finset.univ.filter (fun x ↦ ∃ i, (x i : ℕ) + 1 = n i)

/-- Definitional unfolding of `PaperLib.Order.strictChainShell`. -/
theorem strictChainShell_def (n : ι → ℕ) :
    strictChainShell n = Finset.univ.filter (fun x ↦ ∃ i, (x i : ℕ) + 1 = n i) := rfl

/-- Membership characterization for `PaperLib.Order.strictChainShell`. -/
theorem mem_strictChainShell_iff {n : ι → ℕ} {x : ∀ i : ι, Fin (n i)} :
    x ∈ strictChainShell n ↔ ∃ i, (x i : ℕ) + 1 = n i := by
  simp [strictChainShell]

/-- A point fails to lie in `PaperLib.Order.strictChainShell n` iff it strictly precedes the corner
`PaperLib.Order.strictChainCorner hn`. -/
theorem notMem_strictChainShell_iff_strictChainLT_corner {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    {x : ∀ i : ι, Fin (n i)} :
    x ∉ strictChainShell n ↔ StrictChainLT x (strictChainCorner hn) := by
  rw [mem_strictChainShell_iff, not_exists, strictChainLT_iff]
  refine forall_congr' fun i ↦ ?_
  have hxi := (x i).isLt
  have hni := hn i
  simp only [Fin.lt_def, val_strictChainCorner]
  omega

/-- No point in `∀ i : ι, Fin (n i)` lies strictly below `PaperLib.Order.strictChainShell n`. -/
theorem not_belowStaircase_strictChainShell {n : ι → ℕ} (x : ∀ i : ι, Fin (n i)) :
    ¬ BelowStaircase (strictChainShell n) x := by
  rintro ⟨s, hs, hsx⟩
  obtain ⟨i, hi⟩ := mem_strictChainShell_iff.mp hs
  have hlt := Fin.lt_def.mp (hsx i)
  omega

/-- `PaperLib.Order.strictChainShell n` is a staircase. -/
theorem isStaircase_strictChainShell (n : ι → ℕ) : IsStaircase (strictChainShell n) := by
  rw [isStaircase_iff]
  intro s hs x _ _ hsx
  exact not_belowStaircase_strictChainShell x ⟨s, hs, hsx⟩

/-- Over a nonempty index type `ι`, `PaperLib.Order.strictChainShell n` is a complete
staircase. -/
theorem isCompleteStaircase_strictChainShell [Nonempty ι] (n : ι → ℕ) :
    IsCompleteStaircase (strictChainShell n) := by
  refine isCompleteStaircase_of_isStaircase_of_forall_sameDiagonal (isStaircase_strictChainShell n)
    fun x ↦ ?_
  refine ⟨diagStep x (diagMaxStep x) le_rfl, ?_, sameDiagonal_diagStep x (diagMaxStep x) le_rfl⟩
  exact mem_strictChainShell_iff.mpr (exists_val_add_one_eq_diagStep_max x)

/-- Over a nonempty index type `ι`, `PaperLib.Order.strictChainCorner hn` belongs to
`PaperLib.Order.strictChainShell n`. -/
theorem strictChainCorner_mem_strictChainShell [Nonempty ι] {n : ι → ℕ} (hn : ∀ i, 0 < n i) :
    strictChainCorner hn ∈ strictChainShell n := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine mem_strictChainShell_iff.mpr ⟨i, ?_⟩
  have hni := hn i
  simp only [val_strictChainCorner]
  omega

/-- `PaperLib.Order.strictChainShell n` is the unique complete staircase containing the corner
`PaperLib.Order.strictChainCorner hn`. -/
theorem eq_strictChainShell_iff_isCompleteStaircase_and_mem [Nonempty ι] {n : ι → ℕ}
    {S : Finset (∀ i : ι, Fin (n i))} (hn : ∀ i, 0 < n i) :
    S = strictChainShell n ↔ IsCompleteStaircase S ∧ strictChainCorner hn ∈ S := by
  refine ⟨fun h ↦ h ▸ ⟨isCompleteStaircase_strictChainShell n,
    strictChainCorner_mem_strictChainShell hn⟩, fun ⟨hS, hmem⟩ ↦ ?_⟩
  have hsub : S ⊆ strictChainShell n := fun s hs ↦ by
    by_contra hns
    exact hS.isStaircase.not_strictChainLT hs hmem
      ((notMem_strictChainShell_iff_strictChainLT_corner hn).mp hns)
  exact Finset.Subset.antisymm hsub (hS.2 (isStaircase_strictChainShell n) hsub)

/-- When `m i + 1 ≤ n i` for every `i`, the image of `PaperLib.Order.liftPoint hmn` is disjoint
from `PaperLib.Order.strictChainShell n`. -/
theorem disjoint_map_liftPoint_strictChainShell {m n : ι → ℕ} (hmn : ∀ i, m i ≤ n i)
    (hlt : ∀ i, m i + 1 ≤ n i) (S : Finset (∀ i : ι, Fin (m i))) :
    Disjoint (S.map (liftPoint hmn)) (strictChainShell n) := by
  rw [Finset.disjoint_left]
  intro y hy hshell
  rcases Finset.mem_map.mp hy with ⟨x, _, rfl⟩
  obtain ⟨i, hi⟩ := mem_strictChainShell_iff.mp hshell
  have hlti := hlt i
  simp only [liftPoint_apply, Fin.val_castLE] at hi
  omega

end ShellFinset

/-! ### Non-vacuity and separation witnesses on `Fin 3 → Fin 3` -/

section Witnesses

/-- Non-vacuity and separation witness on `Fin 3 → Fin 3`: the upper-boundary complete staircase
`diagOrigins (fun _ : Fin 3 ↦ 3)` is a complete staircase distinct from
`strictChainShell (fun _ : Fin 3 ↦ 3)`. -/
theorem exists_isCompleteStaircase_ne_strictChainShell_fin_three :
    ∃ S : Finset (Fin 3 → Fin 3),
      IsCompleteStaircase S ∧ S ≠ strictChainShell (fun _ : Fin 3 ↦ 3) := by
  refine ⟨diagOrigins (fun _ : Fin 3 ↦ 3), isCompleteStaircase_diagOrigins _, fun h ↦ ?_⟩
  have h0_in : (0 : Fin 3 → Fin 3) ∈ diagOrigins (fun _ : Fin 3 ↦ 3) :=
    mem_diagOrigins_iff.mpr ⟨0, rfl⟩
  have h0_out : (0 : Fin 3 → Fin 3) ∉ strictChainShell (fun _ : Fin 3 ↦ 3) := by
    rw [mem_strictChainShell_iff]
    rintro ⟨i, hi⟩
    simp at hi
  exact h0_out (h ▸ h0_in)

/-- Separation witness on `Fin 3 → Fin 3`: `{![0, 1, 2], ![2, 0, 1]}` is a staircase that is not
a complete staircase. -/
theorem exists_isStaircase_not_isCompleteStaircase_fin_three :
    ∃ S : Finset (Fin 3 → Fin 3), IsStaircase S ∧ ¬ IsCompleteStaircase S := by
  let p₁ : Fin 3 → Fin 3 := ![0, 1, 2]
  let p₂ : Fin 3 → Fin 3 := ![2, 0, 1]
  have hne : p₁ ≠ p₂ := fun h ↦ absurd (congrFun h 0) (by decide)
  have hnot12 : ¬ StrictChainLT p₁ p₂ := fun h ↦ absurd (h 1) (by decide)
  have hnot21 : ¬ StrictChainLT p₂ p₁ := fun h ↦ absurd (h 0) (by decide)
  have hS : IsStaircase ({p₁, p₂} : Finset (Fin 3 → Fin 3)) := by
    rw [isStaircase_iff]
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hnot12
    · exact hnot21
    · exact absurd rfl hxy
  refine ⟨{p₁, p₂}, hS, fun hcomp ↦ ?_⟩
  have hcard := hcomp.card_eq (fun _ ↦ Nat.succ_pos 2)
  rw [Finset.card_pair hne] at hcard
  have hval : (∏ _i : Fin 3, 3) - (∏ _i : Fin 3, (3 - 1)) = 19 := by decide
  omega

end Witnesses

end PaperLib.Order
