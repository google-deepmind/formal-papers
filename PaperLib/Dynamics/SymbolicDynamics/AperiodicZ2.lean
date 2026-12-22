/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strongly Aperiodic Subshifts of Finite Type on $\mathbb{Z}^2$

This module constructs an explicit nonempty strongly aperiodic subshift of finite type (SFT) on
$\mathbb{Z} \times \mathbb{Z}$ over a finite alphabet, proving unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), following Kari's piecewise-linear
Beatty-transducer method, that $\mathbb{Z}^2$ (and `Multiplicative (ℤ × ℤ)`) admits a nonempty
strongly aperiodic SFT.

## Main definitions

* `SymbolicDynamics.FullShift.KariTile`: the finite Wang tile alphabet (`19` tiles total), with
  horizontal matching `KariTile.hMatch` and vertical matching `KariTile.vMatch`.
* `SymbolicDynamics.FullShift.IsKariTiling`, `SymbolicDynamics.FullShift.kariWindow`,
  `SymbolicDynamics.FullShift.kariForbidden`, `SymbolicDynamics.FullShift.kariSubshift`:
  local Wang matching predicate, `3`-point window, forbidden pattern set, and SFT on `ℤ × ℤ`.
* `SymbolicDynamics.FullShift.kariStepFwd`, `SymbolicDynamics.FullShift.kariStepBwd`,
  `SymbolicDynamics.FullShift.kariOrbit`: piecewise-linear map on `[1, 3) ∩ ℚ`, its inverse, and
  its bi-infinite orbit seeded at `1`.
* `SymbolicDynamics.FullShift.kariBeatty`, `SymbolicDynamics.FullShift.kariCarryDouble`,
  `SymbolicDynamics.FullShift.kariCarryTwoThirds`, `SymbolicDynamics.FullShift.kariWitness`:
  Beatty differences, integer carries, and the explicit valid Kari tiling of `ℤ × ℤ`.
* `SymbolicDynamics.FullShift.mulKariSubshift`: multiplicative transport of `kariSubshift` to
  `Multiplicative (ℤ × ℤ)`.

## Main results

* `SymbolicDynamics.FullShift.kariSubshift_hasWindow`,
  `SymbolicDynamics.FullShift.kariSubshift_isOfFiniteType`: finite-window presentation and SFT
  property of `kariSubshift`.
* `SymbolicDynamics.FullShift.kariOrbit_mem`, `SymbolicDynamics.FullShift.kariOrbit_add_one`,
  `SymbolicDynamics.FullShift.kariBeatty_bounds`,
  `SymbolicDynamics.FullShift.kariCarryDouble_bounds`,
  `SymbolicDynamics.FullShift.kariCarryTwoThirds_bounds`,
  `SymbolicDynamics.FullShift.kariWitness_mem`,
  `SymbolicDynamics.FullShift.kariSubshift_nonempty`: range bounds and validity of `kariWitness`.
* `SymbolicDynamics.FullShift.kariSubshift_stronglyAperiodic`: every tiling in `kariSubshift` has
  trivial translation stabilizer.
* `SymbolicDynamics.FullShift.exists_nonempty_stronglyAperiodic_sft_intProdInt`: $\mathbb{Z} \times
  \mathbb{Z}$ admits a nonempty strongly aperiodic SFT over a finite discrete inhabited alphabet.
* `SymbolicDynamics.FullShift.mulKariSubshift_isOfFiniteType`,
  `SymbolicDynamics.FullShift.mulKariSubshift_nonempty`,
  `SymbolicDynamics.FullShift.mulKariSubshift_stronglyAperiodic`,
  `SymbolicDynamics.FullShift.exists_nonempty_stronglyAperiodic_sft_mulIntProdInt`: multiplicative
  counterparts on `Multiplicative (ℤ × ℤ)`.

## References

* R. Berger, *The undecidability of the domino problem*, Mem. Amer. Math. Soc. **66** (1966),
  72 pp., `doi:10.1090/memo/0066`.
* R. M. Robinson, *Undecidability and nonperiodicity for tilings of the plane*, Invent. Math. **12**
  (1971), 177–209, `doi:10.1007/bf01418780`.
* J. Kari, *A small aperiodic set of Wang tiles*, Discrete Math. **160** (1996), no. 1–3, 259–264,
  `doi:10.1016/0012-365x(95)00120-l`.
* K. Culik II, *An aperiodic set of 13 Wang tiles*, Discrete Math. **160** (1996), no. 1–3, 245–251,
  `doi:10.1016/s0012-365x(96)00118-5`.
* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, `doi:10.1017/9781108899727`.
* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer, 2010,
  `doi:10.1007/978-3-642-14034-1`.
* M. Baake and U. Grimm, *Aperiodic Order*, Vol. 1, Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139025256`.
* Sebastián Barbieri, *Aperiodic subshifts of finite type on groups which are not finitely
  generated*, arXiv:2204.02447 (2022) (source licensed under CC BY 4.0).

## Tags

symbolic dynamics, subshift of finite type, Wang tiles, strong aperiodicity, Beatty sequence
-/

public section

open Set Finset

namespace SymbolicDynamics.FullShift

/-! ### 1. The Finite Kari Wang Tile Alphabet -/

/-- A tile in the Kari-style piecewise-linear Wang tile set on $\mathbb{Z} \times \mathbb{Z}$.
The boolean `isDouble` selects between the doubling regime ($q = 2$, carry in $\{0, 1\}$) and
the two-thirds regime ($q = 2/3$, carry in $\{-2, -1, 0, 1\}$). The vertical colors `top` and
`bottom` lie in $\{1, 2, 3\}$. -/
@[ext]
structure KariTile where
  /-- Whether this tile belongs to the doubling regime (`true`, multiplier $2$) or the two-thirds
  regime (`false`, multiplier $2/3$). -/
  isDouble : Bool
  /-- Top edge color in $\{1, 2, 3\}$. -/
  top : ℤ
  /-- Bottom edge color in $\{1, 2, 3\}$. -/
  bottom : ℤ
  /-- Left carry color (`∈ {0, 1}` if `isDouble`, `∈ {-2, -1, 0, 1}` otherwise). -/
  left : ℤ
  /-- Right carry color (`∈ {0, 1}` if `isDouble`, `∈ {-2, -1, 0, 1}` otherwise). -/
  right : ℤ
  /-- Lower bound `1 ≤ top`. -/
  top_ge : 1 ≤ top
  /-- Upper bound `top ≤ 3`. -/
  top_le : top ≤ 3
  /-- Lower bound `1 ≤ bottom`. -/
  bottom_ge : 1 ≤ bottom
  /-- Upper bound `bottom ≤ 3`. -/
  bottom_le : bottom ≤ 3
  /-- Lower bound on `left`. -/
  left_ge : (if isDouble then 0 else -2) ≤ left
  /-- Upper bound on `left`. -/
  left_le : left ≤ 1
  /-- Lower bound on `right`. -/
  right_ge : (if isDouble then 0 else -2) ≤ right
  /-- Upper bound on `right`. -/
  right_le : right ≤ 1
  /-- Local affine carry conservation law:
  `bottom + left = 2 * top + right` in the doubling regime, and
  `3 * bottom + left = 2 * top + right` in the two-thirds regime. -/
  balance : (if isDouble then (1 : ℤ) else 3) * bottom + left = 2 * top + right
deriving @[expose] DecidableEq

namespace KariTile

/-- The canonical witness tile `(true, 1, 2, 0, 0)` giving `Inhabited KariTile`. -/
@[expose] def defaultTile : KariTile where
  isDouble := true
  top := 1
  bottom := 2
  left := 0
  right := 0
  top_ge := by decide
  top_le := by decide
  bottom_ge := by decide
  bottom_le := by decide
  left_ge := by decide
  left_le := by decide
  right_ge := by decide
  right_le := by decide
  balance := by decide

/-- Definitional expansion of `KariTile.defaultTile`. -/
theorem defaultTile_def :
    defaultTile =
      ⟨true, 1, 2, 0, 0, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide⟩ := rfl

@[simp, grind =]
theorem defaultTile_isDouble : defaultTile.isDouble = true := rfl

@[simp, grind =]
theorem defaultTile_top : defaultTile.top = 1 := rfl

@[simp, grind =]
theorem defaultTile_bottom : defaultTile.bottom = 2 := rfl

@[simp, grind =]
theorem defaultTile_left : defaultTile.left = 0 := rfl

@[simp, grind =]
theorem defaultTile_right : defaultTile.right = 0 := rfl

/-- `KariTile` is inhabited by `defaultTile`. -/
instance instInhabited : Inhabited KariTile := ⟨defaultTile⟩

/-- `KariTile` carries the discrete topology. -/
instance instTopologicalSpace : TopologicalSpace KariTile := ⊥

/-- The topology on `KariTile` is discrete. -/
instance instDiscreteTopology : DiscreteTopology KariTile := ⟨rfl⟩

private theorem left_ge_neg_two (t : KariTile) : -2 ≤ t.left := by
  have h := t.left_ge
  cases hd : t.isDouble
  · rw [hd] at h; simpa using h
  · rw [hd] at h; simp only [↓reduceIte] at h; omega

private theorem right_ge_neg_two (t : KariTile) : -2 ≤ t.right := by
  have h := t.right_ge
  cases hd : t.isDouble
  · rw [hd] at h; simpa using h
  · rw [hd] at h; simp only [↓reduceIte] at h; omega

/-- Encoding of `KariTile` into the finite product `Bool × Fin 3 × Fin 3 × Fin 4 × Fin 4`. -/
private def toFinTuple (t : KariTile) : Bool × Fin 3 × Fin 3 × Fin 4 × Fin 4 :=
  (t.isDouble,
    ⟨(t.top - 1).toNat, by have := t.top_ge; have := t.top_le; omega⟩,
    ⟨(t.bottom - 1).toNat, by have := t.bottom_ge; have := t.bottom_le; omega⟩,
    ⟨(t.left + 2).toNat, by have := t.left_ge_neg_two; have := t.left_le; omega⟩,
    ⟨(t.right + 2).toNat, by have := t.right_ge_neg_two; have := t.right_le; omega⟩)

private theorem toFinTuple_injective : Function.Injective toFinTuple := by
  intro t₁ t₂ h
  simp only [toFinTuple, Prod.mk.injEq, Fin.mk.injEq] at h
  rcases h with ⟨hd, ht, hb, hl, hr⟩
  have ht1 := t₁.top_ge; have ht2 := t₂.top_ge
  have hb1 := t₁.bottom_ge; have hb2 := t₂.bottom_ge
  have hl1 := t₁.left_ge_neg_two; have hl2 := t₂.left_ge_neg_two
  have hr1 := t₁.right_ge_neg_two; have hr2 := t₂.right_ge_neg_two
  ext <;> first | exact hd | omega

/-- `KariTile` is finite. -/
instance instFinite : Finite KariTile := Finite.of_injective toFinTuple toFinTuple_injective

/-- Horizontal matching condition: tile `t₁` placed to the left of tile `t₂` must share the same
regime (`isDouble`) and matching horizontal carry color (`t₁.right = t₂.left`). -/
@[expose] def hMatch (t₁ t₂ : KariTile) : Prop :=
  t₁.isDouble = t₂.isDouble ∧ t₁.right = t₂.left

/-- Definitional expansion of `KariTile.hMatch`. -/
theorem hMatch_def (t₁ t₂ : KariTile) :
    hMatch t₁ t₂ = (t₁.isDouble = t₂.isDouble ∧ t₁.right = t₂.left) := rfl

/-- Characterization of `KariTile.hMatch`. -/
@[simp, grind =]
theorem hMatch_iff {t₁ t₂ : KariTile} :
    hMatch t₁ t₂ ↔ t₁.isDouble = t₂.isDouble ∧ t₁.right = t₂.left := Iff.rfl

/-- Vertical matching condition: tile `t₁` placed above tile `t₂` (coordinate `(i, j)` and
`(i, j + 1)`) must satisfy `t₁.bottom = t₂.top`. -/
@[expose] def vMatch (t₁ t₂ : KariTile) : Prop :=
  t₁.bottom = t₂.top

/-- Definitional expansion of `KariTile.vMatch`. -/
theorem vMatch_def (t₁ t₂ : KariTile) : vMatch t₁ t₂ = (t₁.bottom = t₂.top) := rfl

/-- Characterization of `KariTile.vMatch`. -/
@[simp, grind =]
theorem vMatch_iff {t₁ t₂ : KariTile} : vMatch t₁ t₂ ↔ t₁.bottom = t₂.top := Iff.rfl

end KariTile

/-! ### 2. The Kari Wang Tiling Subshift of Finite Type -/

/-- The local Wang matching predicate for configurations `x : (ℤ × ℤ) → KariTile`:
every horizontally adjacent pair satisfies `KariTile.hMatch` and every vertically adjacent pair
satisfies `KariTile.vMatch`. -/
@[expose] def IsKariTiling (x : (ℤ × ℤ) → KariTile) : Prop :=
  ∀ u : ℤ × ℤ,
    KariTile.hMatch (x u) (x (u + (1, 0))) ∧ KariTile.vMatch (x u) (x (u + (0, 1)))

/-- Definitional expansion of `IsKariTiling`. -/
theorem isKariTiling_def (x : (ℤ × ℤ) → KariTile) :
    IsKariTiling x = ∀ u : ℤ × ℤ,
      KariTile.hMatch (x u) (x (u + (1, 0))) ∧ KariTile.vMatch (x u) (x (u + (0, 1))) := rfl

/-- Characterization of `IsKariTiling`. -/
theorem isKariTiling_iff {x : (ℤ × ℤ) → KariTile} :
    IsKariTiling x ↔ ∀ u : ℤ × ℤ,
      KariTile.hMatch (x u) (x (u + (1, 0))) ∧ KariTile.vMatch (x u) (x (u + (0, 1))) := Iff.rfl

/-- The finite window `{(0, 0), (1, 0), (0, 1)} ⊆ ℤ × ℤ` supporting the Wang matching rules. -/
@[expose] def kariWindow : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (0, 1)}

/-- Definitional expansion of `kariWindow`. -/
theorem kariWindow_def : kariWindow = {(0, 0), (1, 0), (0, 1)} := rfl

/-- Membership characterization for `kariWindow`. -/
@[simp, grind =]
theorem mem_kariWindow_iff {u : ℤ × ℤ} :
    u ∈ kariWindow ↔ u = (0, 0) ∨ u = (1, 0) ∨ u = (0, 1) := by
  simp [kariWindow]

/-- The set of forbidden patterns on `kariWindow` that violate either horizontal or vertical
Wang matching at the origin. -/
@[expose] def kariForbidden : Set (Pattern KariTile (ℤ × ℤ)) :=
  {p : Pattern KariTile (ℤ × ℤ) |
    p.support = kariWindow ∧
      ¬ (KariTile.hMatch (p.config (0, 0)) (p.config (1, 0)) ∧
        KariTile.vMatch (p.config (0, 0)) (p.config (0, 1)))}

/-- Definitional expansion of `kariForbidden`. -/
theorem kariForbidden_def :
    kariForbidden = {p : Pattern KariTile (ℤ × ℤ) |
      p.support = kariWindow ∧
        ¬ (KariTile.hMatch (p.config (0, 0)) (p.config (1, 0)) ∧
          KariTile.vMatch (p.config (0, 0)) (p.config (0, 1)))} := rfl

/-- Membership characterization for `kariForbidden`. -/
@[simp, grind =]
theorem mem_kariForbidden_iff {p : Pattern KariTile (ℤ × ℤ)} :
    p ∈ kariForbidden ↔
      p.support = kariWindow ∧
        ¬ (KariTile.hMatch (p.config (0, 0)) (p.config (1, 0)) ∧
          KariTile.vMatch (p.config (0, 0)) (p.config (0, 1))) := Iff.rfl

/-- The Kari Wang tiling subshift on `ℤ × ℤ` over `KariTile`. -/
@[expose] def kariSubshift : Subshift KariTile (ℤ × ℤ) :=
  Subshift.ofForbidden kariForbidden

/-- Definitional expansion of `kariSubshift`. -/
theorem kariSubshift_def : kariSubshift = Subshift.ofForbidden kariForbidden := rfl

/-- Membership in `kariSubshift` is equivalent to satisfying `IsKariTiling`. -/
@[simp, grind =]
theorem mem_kariSubshift_iff {x : (ℤ × ℤ) → KariTile} :
    x ∈ kariSubshift ↔ IsKariTiling x := by
  rw [kariSubshift, Subshift.mem_ofForbidden_iff, isKariTiling_iff]
  constructor
  · intro h u
    by_contra hbad
    let p : Pattern KariTile (ℤ × ℤ) := Pattern.fromConfig (shift u x) kariWindow
    have hp_supp : p.support = kariWindow := Pattern.fromConfig_support _ _
    have hp_00 : p.config (0, 0) = x u := by
      have h00 : ((0, 0) : ℤ × ℤ) ∈ kariWindow := by decide
      rw [Pattern.fromConfig_config_of_mem _ _ h00, shift_apply]
      change x (u + 0) = x u
      rw [add_zero]
    have hp_10 : p.config (1, 0) = x (u + (1, 0)) := by
      have h10 : ((1, 0) : ℤ × ℤ) ∈ kariWindow := by decide
      rw [Pattern.fromConfig_config_of_mem _ _ h10, shift_apply]
    have hp_01 : p.config (0, 1) = x (u + (0, 1)) := by
      have h01 : ((0, 1) : ℤ × ℤ) ∈ kariWindow := by decide
      rw [Pattern.fromConfig_config_of_mem _ _ h01, shift_apply]
    have hp_mem : p ∈ kariForbidden := ⟨hp_supp, by rwa [hp_00, hp_10, hp_01]⟩
    have hp_occ : p.occursInAt x u := by
      rw [← Pattern.fromConfig_shift_eq_iff_occursInAt, hp_supp]
    exact h p hp_mem u hp_occ
  · intro h p ⟨hp_supp, hp_bad⟩ u hoc
    rw [Pattern.occursInAt_iff, hp_supp] at hoc
    have h00 : x u = p.config (0, 0) := by
      have h := hoc (0, 0) (by decide)
      have hu0 : u + (0, 0) = u := by ext <;> simp
      rwa [hu0] at h
    have h10 : x (u + (1, 0)) = p.config (1, 0) := hoc (1, 0) (by decide)
    have h01 : x (u + (0, 1)) = p.config (0, 1) := hoc (0, 1) (by decide)
    exact hp_bad (h00 ▸ h10 ▸ h01 ▸ h u)

/-- `kariSubshift` has finite window `kariWindow`. -/
theorem kariSubshift_hasWindow : kariSubshift.HasWindow kariWindow :=
  ⟨kariForbidden, fun _ hp ↦ hp.1.le, rfl⟩

/-- `kariSubshift` is a subshift of finite type. -/
theorem kariSubshift_isOfFiniteType : kariSubshift.IsOfFiniteType :=
  kariSubshift_hasWindow.isOfFiniteType

/-! ### 3. Explicit Witness Tiling (Nonemptiness) -/

section Witness

/-- Forward step of the piecewise-linear map on `[1, 3) ∩ ℚ`:
`2 * q` if `q < 3 / 2`, and `(2 / 3) * q` otherwise. -/
@[expose] def kariStepFwd (q : ℚ) : ℚ :=
  if q < 3 / 2 then 2 * q else (2 / 3) * q

/-- Definitional expansion of `kariStepFwd`. -/
theorem kariStepFwd_def (q : ℚ) :
    kariStepFwd q = if q < 3 / 2 then 2 * q else (2 / 3) * q := rfl

/-- Backward step of the piecewise-linear map on `[1, 3) ∩ ℚ`:
`q / 2` if `2 ≤ q`, and `(3 / 2) * q` otherwise. -/
@[expose] def kariStepBwd (q : ℚ) : ℚ :=
  if 2 ≤ q then q / 2 else (3 / 2) * q

/-- Definitional expansion of `kariStepBwd`. -/
theorem kariStepBwd_def (q : ℚ) :
    kariStepBwd q = if 2 ≤ q then q / 2 else (3 / 2) * q := rfl

private theorem kariStepFwd_mem {q : ℚ} (h1 : 1 ≤ q) (h3 : q < 3) :
    1 ≤ kariStepFwd q ∧ kariStepFwd q < 3 := by
  unfold kariStepFwd
  split_ifs with h <;> constructor <;> linarith

private theorem kariStepBwd_mem {q : ℚ} (h1 : 1 ≤ q) (h3 : q < 3) :
    1 ≤ kariStepBwd q ∧ kariStepBwd q < 3 := by
  unfold kariStepBwd
  split_ifs with h <;> constructor <;> linarith

private theorem kariStepFwd_kariStepBwd {q : ℚ} (h1 : 1 ≤ q) (h3 : q < 3) :
    kariStepFwd (kariStepBwd q) = q := by
  unfold kariStepFwd kariStepBwd
  split_ifs with h2 h32
  · ring
  · linarith
  · linarith
  · ring

/-- Bi-infinite orbit `(α_j)_{j ∈ ℤ}` in `[1, 3) ∩ ℚ` seeded at `α_0 = 1`. -/
@[expose] def kariOrbit : ℤ → ℚ
  | Int.ofNat n => kariStepFwd^[n] 1
  | Int.negSucc n => kariStepBwd^[n + 1] 1

/-- Definitional evaluation of `kariOrbit` on non-negative integer indices `Int.ofNat n`. -/
theorem kariOrbit_ofNat (n : ℕ) : kariOrbit (Int.ofNat n) = kariStepFwd^[n] 1 := rfl

/-- Definitional evaluation of `kariOrbit` on negative integer indices `Int.negSucc n`. -/
@[simp, grind =]
theorem kariOrbit_negSucc (n : ℕ) : kariOrbit (Int.negSucc n) = kariStepBwd^[n + 1] 1 := rfl

/-- Initial value `kariOrbit 0 = 1`. -/
@[simp, grind =]
theorem kariOrbit_zero : kariOrbit 0 = 1 := rfl

/-- Definitional expansion of `kariOrbit`. -/
theorem kariOrbit_def (j : ℤ) :
    kariOrbit j =
      match j with
      | Int.ofNat n => kariStepFwd^[n] 1
      | Int.negSucc n => kariStepBwd^[n + 1] 1 := by
  cases j <;> rfl

/-- Every point on `kariOrbit` lies in `[1, 3)`. -/
theorem kariOrbit_mem (j : ℤ) : 1 ≤ kariOrbit j ∧ kariOrbit j < 3 := by
  cases j with
  | ofNat n =>
    rw [kariOrbit_ofNat]
    induction n with
    | zero => exact ⟨le_rfl, by norm_num⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact kariStepFwd_mem ih.1 ih.2
  | negSucc n =>
    rw [kariOrbit_negSucc]
    induction n with
    | zero =>
      rw [Function.iterate_one]
      exact kariStepBwd_mem le_rfl (by norm_num)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact kariStepBwd_mem ih.1 ih.2

/-- One-step recurrence along `kariOrbit`: `kariOrbit (j + 1) = kariStepFwd (kariOrbit j)`. -/
theorem kariOrbit_add_one (j : ℤ) : kariOrbit (j + 1) = kariStepFwd (kariOrbit j) := by
  cases j with
  | ofNat n =>
    change kariStepFwd^[n + 1] 1 = kariStepFwd (kariStepFwd^[n] 1)
    exact Function.iterate_succ_apply' kariStepFwd n 1
  | negSucc n =>
    cases n with
    | zero =>
      have h1 : (1 : ℚ) ≤ 1 := le_rfl
      have h3 : (1 : ℚ) < 3 := by norm_num
      change (1 : ℚ) = kariStepFwd (kariStepBwd 1)
      exact (kariStepFwd_kariStepBwd h1 h3).symm
    | succ m =>
      have hmem : 1 ≤ kariOrbit (Int.negSucc m) ∧ kariOrbit (Int.negSucc m) < 3 :=
        kariOrbit_mem (Int.negSucc m)
      have hstep : kariOrbit (Int.negSucc (m + 1)) = kariStepBwd (kariOrbit (Int.negSucc m)) :=
        Function.iterate_succ_apply' kariStepBwd (m + 1) 1
      have hadd : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hadd, hstep]
      exact (kariStepFwd_kariStepBwd hmem.1 hmem.2).symm

/-- Beatty difference `⌊i * q⌋ - ⌊(i - 1) * q⌋`. -/
@[expose] def kariBeatty (q : ℚ) (i : ℤ) : ℤ :=
  ⌊(i : ℚ) * q⌋ - ⌊((i - 1 : ℤ) : ℚ) * q⌋

/-- Definitional expansion of `kariBeatty`. -/
theorem kariBeatty_def (q : ℚ) (i : ℤ) :
    kariBeatty q i = ⌊(i : ℚ) * q⌋ - ⌊((i - 1 : ℤ) : ℚ) * q⌋ := rfl

/-- Every Beatty difference `kariBeatty q i` for `q ∈ [1, 3)` lies in `{1, 2, 3}`. -/
theorem kariBeatty_bounds {q : ℚ} (h1 : 1 ≤ q) (h3 : q < 3) (i : ℤ) :
    1 ≤ kariBeatty q i ∧ kariBeatty q i ≤ 3 := by
  unfold kariBeatty
  have ha1 : (⌊((i - 1 : ℤ) : ℚ) * q⌋ : ℚ) ≤ ((i - 1 : ℤ) : ℚ) * q := Int.floor_le _
  have ha2 : ((i - 1 : ℤ) : ℚ) * q < (⌊((i - 1 : ℤ) : ℚ) * q⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have hb1 : (⌊(i : ℚ) * q⌋ : ℚ) ≤ (i : ℚ) * q := Int.floor_le _
  have hb2 : (i : ℚ) * q < (⌊(i : ℚ) * q⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have hdiff : (i : ℚ) * q - ((i - 1 : ℤ) : ℚ) * q = q := by push_cast; ring
  have hlo_q : (0 : ℚ) < (⌊(i : ℚ) * q⌋ : ℚ) - (⌊((i - 1 : ℤ) : ℚ) * q⌋ : ℚ) := by linarith
  have hhi_q : (⌊(i : ℚ) * q⌋ : ℚ) - (⌊((i - 1 : ℤ) : ℚ) * q⌋ : ℚ) < 4 := by linarith
  have hlo : (0 : ℤ) < ⌊(i : ℚ) * q⌋ - ⌊((i - 1 : ℤ) : ℚ) * q⌋ := by exact_mod_cast hlo_q
  have hhi : ⌊(i : ℚ) * q⌋ - ⌊((i - 1 : ℤ) : ℚ) * q⌋ < 4 := by exact_mod_cast hhi_q
  omega

/-- Carry for the doubling map `q ↦ 2 * q`: `⌊2 * i * q⌋ - 2 * ⌊i * q⌋ ∈ {0, 1}`. -/
@[expose] def kariCarryDouble (q : ℚ) (i : ℤ) : ℤ :=
  ⌊(i : ℚ) * (2 * q)⌋ - 2 * ⌊(i : ℚ) * q⌋

/-- Definitional expansion of `kariCarryDouble`. -/
theorem kariCarryDouble_def (q : ℚ) (i : ℤ) :
    kariCarryDouble q i = ⌊(i : ℚ) * (2 * q)⌋ - 2 * ⌊(i : ℚ) * q⌋ := rfl

/-- The doubling carry `kariCarryDouble q i` lies in `{0, 1}`. -/
theorem kariCarryDouble_bounds (q : ℚ) (i : ℤ) :
    0 ≤ kariCarryDouble q i ∧ kariCarryDouble q i ≤ 1 := by
  unfold kariCarryDouble
  have ha1 : (⌊(i : ℚ) * q⌋ : ℚ) ≤ (i : ℚ) * q := Int.floor_le _
  have ha2 : (i : ℚ) * q < (⌊(i : ℚ) * q⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have hb1 : (⌊(i : ℚ) * (2 * q)⌋ : ℚ) ≤ (i : ℚ) * (2 * q) := Int.floor_le _
  have hb2 : (i : ℚ) * (2 * q) < (⌊(i : ℚ) * (2 * q)⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have hlo_q : (-1 : ℚ) < (⌊(i : ℚ) * (2 * q)⌋ : ℚ) - 2 * (⌊(i : ℚ) * q⌋ : ℚ) := by linarith
  have hhi_q : (⌊(i : ℚ) * (2 * q)⌋ : ℚ) - 2 * (⌊(i : ℚ) * q⌋ : ℚ) < 2 := by linarith
  have hlo : (-1 : ℤ) < ⌊(i : ℚ) * (2 * q)⌋ - 2 * ⌊(i : ℚ) * q⌋ := by exact_mod_cast hlo_q
  have hhi : ⌊(i : ℚ) * (2 * q)⌋ - 2 * ⌊(i : ℚ) * q⌋ < 2 := by exact_mod_cast hhi_q
  omega

/-- Carry for the two-thirds map `q ↦ (2 / 3) * q`:
`3 * ⌊(2 / 3) * i * q⌋ - 2 * ⌊i * q⌋ ∈ {-2, -1, 0, 1}`. -/
@[expose] def kariCarryTwoThirds (q : ℚ) (i : ℤ) : ℤ :=
  3 * ⌊(i : ℚ) * ((2 / 3) * q)⌋ - 2 * ⌊(i : ℚ) * q⌋

/-- Definitional expansion of `kariCarryTwoThirds`. -/
theorem kariCarryTwoThirds_def (q : ℚ) (i : ℤ) :
    kariCarryTwoThirds q i = 3 * ⌊(i : ℚ) * ((2 / 3) * q)⌋ - 2 * ⌊(i : ℚ) * q⌋ := rfl

/-- The two-thirds carry `kariCarryTwoThirds q i` lies in `{-2, -1, 0, 1}`. -/
theorem kariCarryTwoThirds_bounds (q : ℚ) (i : ℤ) :
    -2 ≤ kariCarryTwoThirds q i ∧ kariCarryTwoThirds q i ≤ 1 := by
  unfold kariCarryTwoThirds
  have ha1 : (⌊(i : ℚ) * q⌋ : ℚ) ≤ (i : ℚ) * q := Int.floor_le _
  have ha2 : (i : ℚ) * q < (⌊(i : ℚ) * q⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have hb1 : (⌊(i : ℚ) * ((2 / 3) * q)⌋ : ℚ) ≤ (i : ℚ) * ((2 / 3) * q) := Int.floor_le _
  have hb2 : (i : ℚ) * ((2 / 3) * q) < (⌊(i : ℚ) * ((2 / 3) * q)⌋ : ℚ) + 1 :=
    Int.lt_floor_add_one _
  have hlo_q : (-3 : ℚ) < 3 * (⌊(i : ℚ) * ((2 / 3) * q)⌋ : ℚ) - 2 * (⌊(i : ℚ) * q⌋ : ℚ) := by
    linarith
  have hhi_q : 3 * (⌊(i : ℚ) * ((2 / 3) * q)⌋ : ℚ) - 2 * (⌊(i : ℚ) * q⌋ : ℚ) < 2 := by
    linarith
  have hlo : (-3 : ℤ) < 3 * ⌊(i : ℚ) * ((2 / 3) * q)⌋ - 2 * ⌊(i : ℚ) * q⌋ := by exact_mod_cast hlo_q
  have hhi : 3 * ⌊(i : ℚ) * ((2 / 3) * q)⌋ - 2 * ⌊(i : ℚ) * q⌋ < 2 := by exact_mod_cast hhi_q
  omega

/-- Explicit valid Kari tiling of `ℤ × ℤ` generated by the bi-infinite orbit `kariOrbit`. -/
@[expose] def kariWitness (u : ℤ × ℤ) : KariTile :=
  if hlt : kariOrbit u.2 < 3 / 2 then
    { isDouble := true
      top := kariBeatty (kariOrbit u.2) u.1
      bottom := kariBeatty (kariOrbit (u.2 + 1)) u.1
      left := kariCarryDouble (kariOrbit u.2) (u.1 - 1)
      right := kariCarryDouble (kariOrbit u.2) u.1
      top_ge := (kariBeatty_bounds (kariOrbit_mem u.2).1 (kariOrbit_mem u.2).2 u.1).1
      top_le := (kariBeatty_bounds (kariOrbit_mem u.2).1 (kariOrbit_mem u.2).2 u.1).2
      bottom_ge :=
        (kariBeatty_bounds (kariOrbit_mem (u.2 + 1)).1 (kariOrbit_mem (u.2 + 1)).2 u.1).1
      bottom_le :=
        (kariBeatty_bounds (kariOrbit_mem (u.2 + 1)).1 (kariOrbit_mem (u.2 + 1)).2 u.1).2
      left_ge := (kariCarryDouble_bounds (kariOrbit u.2) (u.1 - 1)).1
      left_le := (kariCarryDouble_bounds (kariOrbit u.2) (u.1 - 1)).2
      right_ge := (kariCarryDouble_bounds (kariOrbit u.2) u.1).1
      right_le := (kariCarryDouble_bounds (kariOrbit u.2) u.1).2
      balance := by
        have hq'eq : kariOrbit (u.2 + 1) = 2 * kariOrbit u.2 := by
          simp only [kariOrbit_add_one, kariStepFwd, hlt, ↓reduceIte]
        simp only [↓reduceIte, one_mul, hq'eq, kariBeatty, kariCarryDouble]
        ring }
  else
    { isDouble := false
      top := kariBeatty (kariOrbit u.2) u.1
      bottom := kariBeatty (kariOrbit (u.2 + 1)) u.1
      left := kariCarryTwoThirds (kariOrbit u.2) (u.1 - 1)
      right := kariCarryTwoThirds (kariOrbit u.2) u.1
      top_ge := (kariBeatty_bounds (kariOrbit_mem u.2).1 (kariOrbit_mem u.2).2 u.1).1
      top_le := (kariBeatty_bounds (kariOrbit_mem u.2).1 (kariOrbit_mem u.2).2 u.1).2
      bottom_ge :=
        (kariBeatty_bounds (kariOrbit_mem (u.2 + 1)).1 (kariOrbit_mem (u.2 + 1)).2 u.1).1
      bottom_le :=
        (kariBeatty_bounds (kariOrbit_mem (u.2 + 1)).1 (kariOrbit_mem (u.2 + 1)).2 u.1).2
      left_ge := (kariCarryTwoThirds_bounds (kariOrbit u.2) (u.1 - 1)).1
      left_le := (kariCarryTwoThirds_bounds (kariOrbit u.2) (u.1 - 1)).2
      right_ge := (kariCarryTwoThirds_bounds (kariOrbit u.2) u.1).1
      right_le := (kariCarryTwoThirds_bounds (kariOrbit u.2) u.1).2
      balance := by
        have hq'eq : kariOrbit (u.2 + 1) = (2 / 3) * kariOrbit u.2 := by
          simp only [kariOrbit_add_one, kariStepFwd, hlt, ↓reduceIte]
        simp only [Bool.false_eq_true, ↓reduceIte, hq'eq, kariBeatty, kariCarryTwoThirds]
        ring }

/-- Regime flag of `kariWitness u`: `true` iff `kariOrbit u.2 < 3 / 2`. -/
@[simp, grind =]
theorem kariWitness_isDouble (u : ℤ × ℤ) :
    (kariWitness u).isDouble = decide (kariOrbit u.2 < 3 / 2) := by
  unfold kariWitness
  split_ifs with h <;> simp [h]

/-- Top edge label of `kariWitness u`. -/
@[simp, grind =]
theorem kariWitness_top (u : ℤ × ℤ) :
    (kariWitness u).top = kariBeatty (kariOrbit u.2) u.1 := by
  unfold kariWitness
  split_ifs <;> rfl

/-- Bottom edge label of `kariWitness u`. -/
@[simp, grind =]
theorem kariWitness_bottom (u : ℤ × ℤ) :
    (kariWitness u).bottom = kariBeatty (kariOrbit (u.2 + 1)) u.1 := by
  unfold kariWitness
  split_ifs <;> rfl

/-- Left carry label of `kariWitness u`. -/
@[simp, grind =]
theorem kariWitness_left (u : ℤ × ℤ) :
    (kariWitness u).left =
      if kariOrbit u.2 < 3 / 2 then kariCarryDouble (kariOrbit u.2) (u.1 - 1)
      else kariCarryTwoThirds (kariOrbit u.2) (u.1 - 1) := by
  unfold kariWitness
  split_ifs <;> simp

/-- Right carry label of `kariWitness u`. -/
@[simp, grind =]
theorem kariWitness_right (u : ℤ × ℤ) :
    (kariWitness u).right =
      if kariOrbit u.2 < 3 / 2 then kariCarryDouble (kariOrbit u.2) u.1
      else kariCarryTwoThirds (kariOrbit u.2) u.1 := by
  unfold kariWitness
  split_ifs <;> simp

/-- Complete coordinate-wise specification of `kariWitness u`. -/
theorem kariWitness_def (u : ℤ × ℤ) :
    (kariWitness u).isDouble = decide (kariOrbit u.2 < 3 / 2) ∧
      (kariWitness u).top = kariBeatty (kariOrbit u.2) u.1 ∧
      (kariWitness u).bottom = kariBeatty (kariOrbit (u.2 + 1)) u.1 ∧
      (kariWitness u).left =
        (if kariOrbit u.2 < 3 / 2 then kariCarryDouble (kariOrbit u.2) (u.1 - 1)
          else kariCarryTwoThirds (kariOrbit u.2) (u.1 - 1)) ∧
      (kariWitness u).right =
        (if kariOrbit u.2 < 3 / 2 then kariCarryDouble (kariOrbit u.2) u.1
          else kariCarryTwoThirds (kariOrbit u.2) u.1) :=
  ⟨kariWitness_isDouble u, kariWitness_top u, kariWitness_bottom u,
    kariWitness_left u, kariWitness_right u⟩

/-- `kariWitness` belongs to `kariSubshift`. -/
theorem kariWitness_mem : kariWitness ∈ kariSubshift := by
  rw [mem_kariSubshift_iff, isKariTiling_iff]
  rintro ⟨i, j⟩
  have h10 : ((i, j) : ℤ × ℤ) + (1, 0) = (i + 1, j) := by ext <;> simp
  have h01 : ((i, j) : ℤ × ℤ) + (0, 1) = (i, j + 1) := by ext <;> simp
  rw [KariTile.hMatch_iff, KariTile.vMatch_iff, h10, h01]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [kariWitness_isDouble, kariWitness_isDouble]
  · rw [kariWitness_right, kariWitness_left]
    simp only [add_sub_cancel_right]
  · rw [kariWitness_bottom, kariWitness_top]

/-- `kariSubshift` is nonempty. -/
theorem kariSubshift_nonempty : (kariSubshift : Set ((ℤ × ℤ) → KariTile)).Nonempty :=
  ⟨kariWitness, kariWitness_mem⟩

end Witness

/-! ### 4. Strong Aperiodicity of `kariSubshift` -/

section StrongAperiodicity

/-- Parity obstruction: `3 ^ k ≠ 2 ^ m` whenever `0 < m`. -/
private theorem three_pow_ne_two_pow {k m : ℕ} (hm : 0 < m) : (3 : ℤ) ^ k ≠ (2 : ℤ) ^ m := by
  intro h
  have hnat : (3 : ℕ) ^ k = 2 ^ m := by exact_mod_cast h
  have heven : 2 ∣ 2 ^ m := dvd_pow_self 2 (Nat.ne_of_gt hm)
  rw [← hnat] at heven
  have hodd : ¬ (2 ∣ 3 ^ k) := by
    have hcop : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right k (by decide)
    intro hd
    have hle : 2 ≤ Nat.gcd 2 (3 ^ k) := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by decide))
      (Nat.dvd_gcd dvd_rfl hd)
    rw [hcop.gcd_eq_one] at hle
    omega
  exact hodd heven

/-- In a valid Kari tiling, all tiles in row `j` share the same `isDouble` flag. -/
private theorem isKariTiling_isDouble_row {x : (ℤ × ℤ) → KariTile} (hx : IsKariTiling x)
    (i j : ℤ) : (x (i, j)).isDouble = (x (0, j)).isDouble := by
  have hstep : ∀ n : ℤ, (x (n, j)).isDouble = (x (n + 1, j)).isDouble := fun n ↦ by
    have h := (hx (n, j)).1.1
    simpa [Prod.mk_add_mk] using h
  cases i with
  | ofNat n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      exact (hstep n).symm
  | negSucc n =>
    induction n with
    | zero =>
      exact hstep (-1)
    | succ n ih =>
      have h1 : (Int.negSucc (n + 1) : ℤ) + 1 = Int.negSucc n := by omega
      have h2 := hstep (Int.negSucc (n + 1))
      rw [h1] at h2
      exact h2.trans ih

/-- Partial row sum `S_j(N) = ∑_{i=0}^{N-1} (x (i, j)).top`. -/
private def rowSum (x : (ℤ × ℤ) → KariTile) (j : ℤ) (N : ℕ) : ℤ :=
  ∑ i ∈ Finset.range N, (x ((i : ℤ), j)).top

private theorem rowSum_ge (x : (ℤ × ℤ) → KariTile) (j : ℤ) (N : ℕ) :
    (N : ℤ) ≤ rowSum x j N := by
  unfold rowSum
  calc
    (N : ℤ) = ∑ _i ∈ Finset.range N, (1 : ℤ) := by simp
    _ ≤ ∑ i ∈ Finset.range N, (x ((i : ℤ), j)).top :=
      Finset.sum_le_sum fun i _ ↦ (x ((i : ℤ), j)).top_ge

/-- Telescoping balance identity across `N` consecutive tiles in row `j`. -/
private theorem rowSum_step_eq {x : (ℤ × ℤ) → KariTile} (hx : IsKariTiling x)
    (j : ℤ) (N : ℕ) :
    (if (x (0, j)).isDouble then (1 : ℤ) else 3) * rowSum x (j + 1) N - 2 * rowSum x j N =
      (if N = 0 then 0 else (x ((N : ℤ) - 1, j)).right - (x (0, j)).left) := by
  induction N with
  | zero => simp [rowSum]
  | succ N ih =>
    have hreg : (x ((N : ℤ), j)).isDouble = (x (0, j)).isDouble :=
      isKariTiling_isDouble_row hx N j
    have hvert : (x ((N : ℤ), j)).bottom = (x ((N : ℤ), j + 1)).top := by
      have hv := (hx ((N : ℤ), j)).2
      simpa [KariTile.vMatch, Prod.mk_add_mk] using hv
    have hbal := (x ((N : ℤ), j)).balance
    rw [hreg, hvert] at hbal
    cases N with
    | zero =>
      change (if (x (0, j)).isDouble then (1 : ℤ) else 3) * rowSum x (j + 1) 1 -
          2 * rowSum x j 1 =
        (if (1 : ℕ) = 0 then 0 else (x ((1 : ℤ) - 1, j)).right - (x (0, j)).left)
      simp only [rowSum, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, one_ne_zero,
        ↓reduceIte, sub_self] at hbal ⊢
      linarith
    | succ M =>
      have hM : M + 1 ≠ 0 := Nat.succ_ne_zero M
      have hM1 : M + 1 + 1 ≠ 0 := Nat.succ_ne_zero (M + 1)
      simp only [hM, ↓reduceIte] at ih
      simp only [hM1, ↓reduceIte]
      have hhor : (x ((M : ℤ), j)).right = (x (((M + 1 : ℕ) : ℤ), j)).left := by
        have hh := (hx ((M : ℤ), j)).1.2
        simpa [Prod.mk_add_mk] using hh
      have hcast1 : (((M + 1 : ℕ) : ℤ) - 1) = (M : ℤ) := by push_cast; ring
      have hcast2 : (((M + 1 + 1 : ℕ) : ℤ) - 1) = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast1] at ih
      rw [hcast2]
      have hsum1 : rowSum x (j + 1) (M + 2) =
          rowSum x (j + 1) (M + 1) + (x (((M + 1 : ℕ) : ℤ), j + 1)).top :=
        Finset.sum_range_succ _ (M + 1)
      have hsum0 : rowSum x j (M + 2) =
          rowSum x j (M + 1) + (x (((M + 1 : ℕ) : ℤ), j)).top :=
        Finset.sum_range_succ _ (M + 1)
      rw [hsum1, hsum0]
      linarith

/-- Uniform carry bound `|m_j * S_{j+1}(N) - 2 * S_j(N)| ≤ 3` independent of `N`. -/
private theorem abs_rowSum_step_le {x : (ℤ × ℤ) → KariTile} (hx : IsKariTiling x)
    (j : ℤ) (N : ℕ) :
    |(if (x (0, j)).isDouble then (1 : ℤ) else 3) * rowSum x (j + 1) N - 2 * rowSum x j N| ≤
      3 := by
  rw [rowSum_step_eq hx j N]
  split_ifs with hN
  · norm_num
  · have hr_le := (x ((N : ℤ) - 1, j)).right_le
    have hr_ge := (x ((N : ℤ) - 1, j)).right_ge_neg_two
    have hl_le := (x (0, j)).left_le
    have hl_ge := (x (0, j)).left_ge_neg_two
    rw [abs_le]
    constructor <;> omega

/-- Number of two-thirds rows among `0, 1, ..., m - 1`. -/
private def countTwoThirds (x : (ℤ × ℤ) → KariTile) : ℕ → ℕ
  | 0 => 0
  | m + 1 => countTwoThirds x m + if (x (0, (m : ℤ))).isDouble then 0 else 1

/-- Multi-row telescoping bound: there exists a constant `C` independent of `N` such that
`|3^(countTwoThirds x m) * S_m(N) - 2^m * S_0(N)| ≤ C` for all `N`. -/
private theorem exists_multi_row_bound {x : (ℤ × ℤ) → KariTile} (hx : IsKariTiling x) (m : ℕ) :
    ∃ C : ℤ, ∀ N : ℕ,
      |(3 : ℤ) ^ countTwoThirds x m * rowSum x (m : ℤ) N - (2 : ℤ) ^ m * rowSum x 0 N| ≤ C := by
  induction m with
  | zero =>
    refine ⟨0, fun N ↦ ?_⟩
    simp [countTwoThirds]
  | succ m ih =>
    rcases ih with ⟨C, hC⟩
    refine ⟨(3 : ℤ) ^ countTwoThirds x m * 3 + 2 * C, fun N ↦ ?_⟩
    have hstep := abs_rowSum_step_le hx (m : ℤ) N
    have hprev := hC N
    have h3pos : (0 : ℤ) ≤ (3 : ℤ) ^ countTwoThirds x m := by positivity
    cases hflag : (x (0, (m : ℤ))).isDouble
    · simp only [countTwoThirds, hflag, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      have hsplit :
          (3 : ℤ) ^ (countTwoThirds x m + 1) * rowSum x ((m + 1 : ℕ) : ℤ) N -
              (2 : ℤ) ^ (m + 1) * rowSum x 0 N =
            (3 : ℤ) ^ countTwoThirds x m *
              (3 * rowSum x ((m : ℤ) + 1) N - 2 * rowSum x (m : ℤ) N) +
              2 * ((3 : ℤ) ^ countTwoThirds x m * rowSum x (m : ℤ) N -
                (2 : ℤ) ^ m * rowSum x 0 N) := by
        push_cast
        ring
      rw [hsplit]
      calc
        |(3 : ℤ) ^ countTwoThirds x m *
              (3 * rowSum x ((m : ℤ) + 1) N - 2 * rowSum x (m : ℤ) N) +
            2 * ((3 : ℤ) ^ countTwoThirds x m * rowSum x (m : ℤ) N -
              (2 : ℤ) ^ m * rowSum x 0 N)|
          ≤ |(3 : ℤ) ^ countTwoThirds x m *
              (3 * rowSum x ((m : ℤ) + 1) N - 2 * rowSum x (m : ℤ) N)| +
            |2 * ((3 : ℤ) ^ countTwoThirds x m * rowSum x (m : ℤ) N -
              (2 : ℤ) ^ m * rowSum x 0 N)| := abs_add_le _ _
        _ = (3 : ℤ) ^ countTwoThirds x m *
              |3 * rowSum x ((m : ℤ) + 1) N - 2 * rowSum x (m : ℤ) N| +
            2 * |(3 : ℤ) ^ countTwoThirds x m * rowSum x (m : ℤ) N -
              (2 : ℤ) ^ m * rowSum x 0 N| := by
          rw [abs_mul, abs_of_nonneg h3pos, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
        _ ≤ (3 : ℤ) ^ countTwoThirds x m * 3 + 2 * C := by
          have h1 := mul_le_mul_of_nonneg_left hstep h3pos
          linarith
    · simp only [countTwoThirds, hflag, ↓reduceIte, add_zero, one_mul] at hstep ⊢
      have hsplit :
          (3 : ℤ) ^ countTwoThirds x m * rowSum x ((m + 1 : ℕ) : ℤ) N -
              (2 : ℤ) ^ (m + 1) * rowSum x 0 N =
            (3 : ℤ) ^ countTwoThirds x m *
              (rowSum x ((m : ℤ) + 1) N - 2 * rowSum x (m : ℤ) N) +
              2 * ((3 : ℤ) ^ countTwoThirds x m * rowSum x (m : ℤ) N -
                (2 : ℤ) ^ m * rowSum x 0 N) := by
        push_cast
        ring
      rw [hsplit]
      calc
        |(3 : ℤ) ^ countTwoThirds x m *
              (rowSum x ((m : ℤ) + 1) N - 2 * rowSum x (m : ℤ) N) +
            2 * ((3 : ℤ) ^ countTwoThirds x m * rowSum x (m : ℤ) N -
              (2 : ℤ) ^ m * rowSum x 0 N)|
          ≤ |(3 : ℤ) ^ countTwoThirds x m *
              (rowSum x ((m : ℤ) + 1) N - 2 * rowSum x (m : ℤ) N)| +
            |2 * ((3 : ℤ) ^ countTwoThirds x m * rowSum x (m : ℤ) N -
              (2 : ℤ) ^ m * rowSum x 0 N)| := abs_add_le _ _
        _ = (3 : ℤ) ^ countTwoThirds x m *
              |rowSum x ((m : ℤ) + 1) N - 2 * rowSum x (m : ℤ) N| +
            2 * |(3 : ℤ) ^ countTwoThirds x m * rowSum x (m : ℤ) N -
              (2 : ℤ) ^ m * rowSum x 0 N| := by
          rw [abs_mul, abs_of_nonneg h3pos, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
        _ ≤ (3 : ℤ) ^ countTwoThirds x m * 3 + 2 * C := by
          have h1 := mul_le_mul_of_nonneg_left hstep h3pos
          linarith

/-- Shifting a bounded integer sequence by `1` changes its `N`-term prefix sum by at most `3`. -/
private theorem abs_sum_shift_one_le {f : ℤ → ℤ} (hf : ∀ n, 1 ≤ f n ∧ f n ≤ 3) (N : ℕ) :
    |(∑ i ∈ Finset.range N, f ((i : ℤ) + 1)) - ∑ i ∈ Finset.range N, f (i : ℤ)| ≤ 3 := by
  have htele :
      ∀ M : ℕ, (∑ i ∈ Finset.range M, f ((i : ℤ) + 1)) - ∑ i ∈ Finset.range M, f (i : ℤ) =
        f (M : ℤ) - f 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ihM =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast
      linarith
  rw [htele N]
  have h1 := hf (N : ℤ)
  have h0 := hf 0
  rw [abs_le]
  constructor <;> omega

/-- Shifting a bounded integer sequence by `a : ℤ` changes its `N`-term prefix sum by at most
`3 * |a|`. -/
private theorem abs_sum_shift_le {f : ℤ → ℤ} (hf : ∀ n, 1 ≤ f n ∧ f n ≤ 3) (a : ℤ) (N : ℕ) :
    |(∑ i ∈ Finset.range N, f ((i : ℤ) + a)) - ∑ i ∈ Finset.range N, f (i : ℤ)| ≤ 3 * |a| := by
  suffices ∀ k : ℕ,
      (∀ g : ℤ → ℤ, (∀ n, 1 ≤ g n ∧ g n ≤ 3) →
        |(∑ i ∈ Finset.range N, g ((i : ℤ) + (k : ℤ))) - ∑ i ∈ Finset.range N, g (i : ℤ)| ≤
          3 * (k : ℤ)) by
    cases a with
    | ofNat k =>
      simpa using this k f hf
    | negSucc k =>
      have habs : |Int.negSucc k| = ((k + 1 : ℕ) : ℤ) := by
        rw [abs_of_neg (Int.negSucc_lt_zero k)]
        omega
      rw [habs]
      let g : ℤ → ℤ := fun n ↦ f (n + Int.negSucc k)
      have hg : ∀ n, 1 ≤ g n ∧ g n ≤ 3 := fun n ↦ hf (n + Int.negSucc k)
      have hstep := this (k + 1) g hg
      have heq :
          (∑ i ∈ Finset.range N, g ((i : ℤ) + ((k + 1 : ℕ) : ℤ))) =
            ∑ i ∈ Finset.range N, f (i : ℤ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [g]
        congr 1
        omega
      rw [heq] at hstep
      rwa [abs_sub_comm] at hstep
  intro k
  induction k with
  | zero =>
    intro g _
    simp
  | succ k ih =>
    intro g hg
    have h1 := ih g hg
    have h2 := abs_sum_shift_one_le (f := fun n ↦ g (n + (k : ℤ))) (fun n ↦ hg _) N
    have hsplit :
        (∑ i ∈ Finset.range N, g ((i : ℤ) + ((k + 1 : ℕ) : ℤ))) -
            ∑ i ∈ Finset.range N, g (i : ℤ) =
          ((∑ i ∈ Finset.range N, g (((i : ℤ) + 1) + (k : ℤ))) -
              ∑ i ∈ Finset.range N, g ((i : ℤ) + (k : ℤ))) +
            ((∑ i ∈ Finset.range N, g ((i : ℤ) + (k : ℤ))) -
              ∑ i ∈ Finset.range N, g (i : ℤ)) := by
      have hcongr :
          ∑ i ∈ Finset.range N, g ((i : ℤ) + ((k + 1 : ℕ) : ℤ)) =
            ∑ i ∈ Finset.range N, g (((i : ℤ) + 1) + (k : ℤ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        push_cast
        ring
      rw [hcongr]
      ring
    rw [hsplit]
    calc
      |((∑ i ∈ Finset.range N, g (((i : ℤ) + 1) + (k : ℤ))) -
            ∑ i ∈ Finset.range N, g ((i : ℤ) + (k : ℤ))) +
          ((∑ i ∈ Finset.range N, g ((i : ℤ) + (k : ℤ))) -
            ∑ i ∈ Finset.range N, g (i : ℤ))|
        ≤ |(∑ i ∈ Finset.range N, g (((i : ℤ) + 1) + (k : ℤ))) -
            ∑ i ∈ Finset.range N, g ((i : ℤ) + (k : ℤ))| +
          |(∑ i ∈ Finset.range N, g ((i : ℤ) + (k : ℤ))) -
            ∑ i ∈ Finset.range N, g (i : ℤ)| := abs_add_le _ _
      _ ≤ 3 + 3 * (k : ℤ) := by linarith
      _ = 3 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring

/-- Case 1: a valid Kari tiling cannot have a period `(a, b)` with `b > 0`. -/
private theorem not_period_pos_second {x : (ℤ × ℤ) → KariTile} (hx : IsKariTiling x)
    {a : ℤ} {b : ℕ} (hb : 0 < b) (hper : shift (a, (b : ℤ)) x = x) : False := by
  -- Step 1: obtain the uniform multi-row telescoping bound `|3^k S_b(N) - 2^b S_0(N)| ≤ C`.
  rcases exists_multi_row_bound hx b with ⟨C, hC⟩
  have hrow_eq : ∀ N : ℕ,
      rowSum x (b : ℤ) N = ∑ i ∈ Finset.range N, (x ((i : ℤ) + (-a), 0)).top := by
    intro N
    unfold rowSum
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpt := congrFun hper ((i : ℤ) - a, 0)
    simp only [shift_apply, Prod.mk_add_mk, add_zero] at hpt
    have hfst : a + ((i : ℤ) - a) = (i : ℤ) := by ring
    rw [hfst] at hpt
    have heq : (i : ℤ) + -a = (i : ℤ) - a := by ring
    rw [heq, hpt]
  -- Step 2: use parity (`3^k ≠ 2^b`) and pick `N > B` contradicting `N ≤ |(3^k - 2^b) S_0(N)| ≤ B`.
  let k := countTwoThirds x b
  have hdiff_ne : (3 : ℤ) ^ k - (2 : ℤ) ^ b ≠ 0 := sub_ne_zero.mpr (three_pow_ne_two_pow hb)
  have hdiff_ge : (1 : ℤ) ≤ |(3 : ℤ) ^ k - (2 : ℤ) ^ b| :=
    Int.one_le_abs hdiff_ne
  let B : ℤ := max 0 C + (3 : ℤ) ^ k * (3 * |a|)
  let N : ℕ := B.toNat + 1
  have hN_gt : B < (N : ℤ) := by
    have hB0 : 0 ≤ B := by positivity
    omega
  have hshift_bd : |rowSum x (b : ℤ) N - rowSum x 0 N| ≤ 3 * |a| := by
    rw [hrow_eq N]
    have hbd := abs_sum_shift_le (f := fun n ↦ (x (n, 0)).top)
      (fun n ↦ ⟨(x (n, 0)).top_ge, (x (n, 0)).top_le⟩) (-a) N
    simpa [rowSum, abs_neg] using hbd
  have h3pos : (0 : ℤ) ≤ (3 : ℤ) ^ k := by positivity
  have hcomb : |((3 : ℤ) ^ k - (2 : ℤ) ^ b) * rowSum x 0 N| ≤ B := by
    have hsplit :
        ((3 : ℤ) ^ k - (2 : ℤ) ^ b) * rowSum x 0 N =
          ((3 : ℤ) ^ k * rowSum x (b : ℤ) N - (2 : ℤ) ^ b * rowSum x 0 N) -
            (3 : ℤ) ^ k * (rowSum x (b : ℤ) N - rowSum x 0 N) := by ring
    rw [hsplit]
    calc
      |((3 : ℤ) ^ k * rowSum x (b : ℤ) N - (2 : ℤ) ^ b * rowSum x 0 N) -
          (3 : ℤ) ^ k * (rowSum x (b : ℤ) N - rowSum x 0 N)|
        ≤ |(3 : ℤ) ^ k * rowSum x (b : ℤ) N - (2 : ℤ) ^ b * rowSum x 0 N| +
          |(3 : ℤ) ^ k * (rowSum x (b : ℤ) N - rowSum x 0 N)| := abs_sub _ _
      _ = |(3 : ℤ) ^ k * rowSum x (b : ℤ) N - (2 : ℤ) ^ b * rowSum x 0 N| +
          (3 : ℤ) ^ k * |rowSum x (b : ℤ) N - rowSum x 0 N| := by
        rw [abs_mul, abs_of_nonneg h3pos]
      _ ≤ C + (3 : ℤ) ^ k * (3 * |a|) := by
        have h1 := hC N
        have h2 := mul_le_mul_of_nonneg_left hshift_bd h3pos
        linarith
      _ ≤ max 0 C + (3 : ℤ) ^ k * (3 * |a|) := by linarith [le_max_right (0 : ℤ) C]
  have hS0 : (N : ℤ) ≤ rowSum x 0 N := rowSum_ge x 0 N
  have hS0_nonneg : (0 : ℤ) ≤ rowSum x 0 N := by omega
  have hlow : (N : ℤ) ≤ |((3 : ℤ) ^ k - (2 : ℤ) ^ b) * rowSum x 0 N| := by
    rw [abs_mul, abs_of_nonneg hS0_nonneg]
    calc
      (N : ℤ) ≤ rowSum x 0 N := hS0
      _ = 1 * rowSum x 0 N := (one_mul _).symm
      _ ≤ |(3 : ℤ) ^ k - (2 : ℤ) ^ b| * rowSum x 0 N :=
        mul_le_mul_of_nonneg_right hdiff_ge hS0_nonneg
  linarith

/-- Case 2: a valid Kari tiling cannot have a purely horizontal period `(a, 0)` with `a > 0`. -/
private theorem not_period_pos_first {x : (ℤ × ℤ) → KariTile} (hx : IsKariTiling x)
    {a : ℕ} (ha : 0 < a) (hper : shift ((a : ℤ), 0) x = x) : False := by
  -- Step 1: derive the exact multi-row identity `3^(k_m) S_m(a) = 2^m S_0(a)`.
  have hexact : ∀ j : ℤ,
      (if (x (0, j)).isDouble then (1 : ℤ) else 3) * rowSum x (j + 1) a = 2 * rowSum x j a := by
    intro j
    have hstep := rowSum_step_eq hx j a
    have ha0 : a ≠ 0 := Nat.ne_of_gt ha
    simp only [ha0, ↓reduceIte] at hstep
    have hhor : (x ((a : ℤ) - 1, j)).right = (x ((a : ℤ), j)).left := by
      have hh := (hx ((a : ℤ) - 1, j)).1.2
      have heq : ((a : ℤ) - 1, j) + (1, 0) = ((a : ℤ), j) := by
        ext <;> simp
      rwa [heq] at hh
    have hwrap : x ((a : ℤ), j) = x (0, j) := by
      have hpt := congrFun hper (0, j)
      simpa [shift_apply, Prod.mk_add_mk] using hpt
    rw [hhor, hwrap, sub_self] at hstep
    linarith
  have hpow : ∀ m : ℕ,
      (3 : ℤ) ^ countTwoThirds x m * rowSum x (m : ℤ) a = (2 : ℤ) ^ m * rowSum x 0 a := by
    intro m
    induction m with
    | zero => simp [countTwoThirds]
    | succ m ih =>
      have h1 := hexact (m : ℤ)
      cases hflag : (x (0, (m : ℤ))).isDouble
      · simp only [countTwoThirds, hflag, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        calc
          (3 : ℤ) ^ (countTwoThirds x m + 1) * rowSum x ((m + 1 : ℕ) : ℤ) a
            = (3 : ℤ) ^ countTwoThirds x m * (3 * rowSum x ((m : ℤ) + 1) a) := by
              push_cast; ring
          _ = (3 : ℤ) ^ countTwoThirds x m * (2 * rowSum x (m : ℤ) a) := by rw [h1]
          _ = 2 * ((3 : ℤ) ^ countTwoThirds x m * rowSum x (m : ℤ) a) := by ring
          _ = 2 * ((2 : ℤ) ^ m * rowSum x 0 a) := by rw [ih]
          _ = (2 : ℤ) ^ (m + 1) * rowSum x 0 a := by ring
      · simp only [countTwoThirds, hflag, ↓reduceIte, add_zero, one_mul] at h1 ⊢
        calc
          (3 : ℤ) ^ countTwoThirds x m * rowSum x ((m + 1 : ℕ) : ℤ) a
            = (3 : ℤ) ^ countTwoThirds x m * rowSum x ((m : ℤ) + 1) a := by push_cast; rfl
          _ = (3 : ℤ) ^ countTwoThirds x m * (2 * rowSum x (m : ℤ) a) := by rw [h1]
          _ = 2 * ((3 : ℤ) ^ countTwoThirds x m * rowSum x (m : ℤ) a) := by ring
          _ = 2 * ((2 : ℤ) ^ m * rowSum x 0 a) := by rw [ih]
          _ = (2 : ℤ) ^ (m + 1) * rowSum x 0 a := by ring
  -- Step 2: pigeonhole `S_m(a) ∈ [0, 3a]` over `0 ≤ m ≤ 3a + 1` to obtain `3^dk = 2^dm`.
  have hrange : ∀ m : ℕ, 0 ≤ rowSum x (m : ℤ) a ∧ rowSum x (m : ℤ) a ≤ 3 * (a : ℤ) := by
    intro m
    refine ⟨by have := rowSum_ge x (m : ℤ) a; omega, ?_⟩
    unfold rowSum
    calc
      ∑ i ∈ Finset.range a, (x ((i : ℤ), (m : ℤ))).top
        ≤ ∑ _i ∈ Finset.range a, (3 : ℤ) :=
        Finset.sum_le_sum fun i _ ↦ (x ((i : ℤ), (m : ℤ))).top_le
      _ = 3 * (a : ℤ) := by simp [mul_comm]
  let f : Fin (3 * a + 2) → Fin (3 * a + 1) := fun m ↦
    ⟨(rowSum x (m.val : ℤ) a).toNat, by
      have hr := hrange m.val
      omega⟩
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨m₁, m₂, hfeq, hne⟩
  have hval_eq : rowSum x (m₁.val : ℤ) a = rowSum x (m₂.val : ℤ) a := by
    have h1 := congrArg Fin.val hfeq
    have hr1 := hrange m₁.val
    have hr2 := hrange m₂.val
    dsimp only [f] at h1
    omega
  have hne_nat : m₁.val ≠ m₂.val := fun h ↦ hne (Fin.ext h)
  wlog hlt : m₁.val < m₂.val generalizing m₁ m₂
  · exact this m₂ m₁ hfeq.symm hne.symm hval_eq.symm hne_nat.symm (by omega)
  have hcount_mono : ∀ p q : ℕ, p ≤ q → countTwoThirds x p ≤ countTwoThirds x q := by
    intro p q hpq
    induction hpq with
    | refl => exact le_rfl
    | @step q _ ih =>
      simp only [countTwoThirds]
      split_ifs <;> omega
  have hk_le : countTwoThirds x m₁.val ≤ countTwoThirds x m₂.val :=
      hcount_mono _ _ (Nat.le_of_lt hlt)
  have hT0_pos : (0 : ℤ) < rowSum x 0 a := by
    have := rowSum_ge x 0 a
    omega
  have hcross :
      (3 : ℤ) ^ countTwoThirds x m₂.val * (2 : ℤ) ^ m₁.val * rowSum x 0 a =
        (3 : ℤ) ^ countTwoThirds x m₁.val * (2 : ℤ) ^ m₂.val * rowSum x 0 a := by
    calc
      (3 : ℤ) ^ countTwoThirds x m₂.val * (2 : ℤ) ^ m₁.val * rowSum x 0 a
        = (3 : ℤ) ^ countTwoThirds x m₂.val * ((2 : ℤ) ^ m₁.val * rowSum x 0 a) := by ring
      _ = (3 : ℤ) ^ countTwoThirds x m₂.val *
            ((3 : ℤ) ^ countTwoThirds x m₁.val * rowSum x (m₁.val : ℤ) a) := by rw [← hpow m₁.val]
      _ = (3 : ℤ) ^ countTwoThirds x m₁.val *
            ((3 : ℤ) ^ countTwoThirds x m₂.val * rowSum x (m₂.val : ℤ) a) := by rw [hval_eq]; ring
      _ = (3 : ℤ) ^ countTwoThirds x m₁.val * ((2 : ℤ) ^ m₂.val * rowSum x 0 a) := by
          rw [hpow m₂.val]
      _ = (3 : ℤ) ^ countTwoThirds x m₁.val * (2 : ℤ) ^ m₂.val * rowSum x 0 a := by ring
  have hcancel1 :
      (3 : ℤ) ^ countTwoThirds x m₂.val * (2 : ℤ) ^ m₁.val =
        (3 : ℤ) ^ countTwoThirds x m₁.val * (2 : ℤ) ^ m₂.val :=
    mul_right_cancel₀ (ne_of_gt hT0_pos) hcross
  obtain ⟨dk, hdk⟩ := Nat.exists_eq_add_of_le hk_le
  obtain ⟨dm, hdm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
  rw [hdk, hdm, pow_add, pow_add] at hcancel1
  have hfactor :
      ((3 : ℤ) ^ countTwoThirds x m₁.val * (2 : ℤ) ^ m₁.val) * (3 : ℤ) ^ dk =
        ((3 : ℤ) ^ countTwoThirds x m₁.val * (2 : ℤ) ^ m₁.val) * (2 : ℤ) ^ dm := by
    linarith
  have hpref_ne : (3 : ℤ) ^ countTwoThirds x m₁.val * (2 : ℤ) ^ m₁.val ≠ 0 := by positivity
  have hfin : (3 : ℤ) ^ dk = (2 : ℤ) ^ dm := mul_left_cancel₀ hpref_ne hfactor
  exact three_pow_ne_two_pow (by omega : 0 < dm) hfin

/-- **Strong Aperiodicity of `kariSubshift`**: no configuration in `kariSubshift` is fixed by any
nonzero translation `g ∈ ℤ × ℤ`. -/
theorem kariSubshift_stronglyAperiodic {x : (ℤ × ℤ) → KariTile} (hx : x ∈ kariSubshift)
    {g : ℤ × ℤ} (hfix : shift g x = x) : g = 0 := by
  have htiling : IsKariTiling x := mem_kariSubshift_iff.mp hx
  have hneg_fix : shift (-g) x = x := by
    have h := congrArg (shift (-g)) hfix
    rw [← shift_add, add_neg_cancel, shift_zero] at h
    exact h.symm
  rcases g with ⟨a, b⟩
  by_cases hb : b = 0
  · subst hb
    by_cases ha : a = 0
    · subst ha; rfl
    · rcases lt_or_gt_of_ne ha with hlt | hgt
      · exfalso
        have hpos : 0 < (-a).toNat := by omega
        have hcast : (((-a).toNat : ℤ), (0 : ℤ)) = -(a, (0 : ℤ)) := by
          ext <;> simp [Int.toNat_of_nonneg (by omega : 0 ≤ -a)]
        exact not_period_pos_first htiling hpos (hcast.symm ▸ hneg_fix)
      · exfalso
        have hpos : 0 < a.toNat := by omega
        have hcast : ((a.toNat : ℤ), (0 : ℤ)) = (a, (0 : ℤ)) := by
          ext <;> simp [Int.toNat_of_nonneg (by omega : 0 ≤ a)]
        exact not_period_pos_first htiling hpos (hcast.symm ▸ hfix)
  · rcases lt_or_gt_of_ne hb with hlt | hgt
    · exfalso
      have hpos : 0 < (-b).toNat := by omega
      have hcast : (-a, ((-b).toNat : ℤ)) = -(a, b) := by
        ext <;> simp [Int.toNat_of_nonneg (by omega : 0 ≤ -b)]
      exact not_period_pos_second htiling hpos (hcast.symm ▸ hneg_fix)
    · exfalso
      have hpos : 0 < b.toNat := by omega
      have hcast : (a, (b.toNat : ℤ)) = (a, b) := by
        ext <;> simp [Int.toNat_of_nonneg (by omega : 0 ≤ b)]
      exact not_period_pos_second htiling hpos (hcast.symm ▸ hfix)

end StrongAperiodicity

/-! ### 5. Existence Theorems for $\mathbb{Z} \times \mathbb{Z}$ and `Multiplicative (ℤ × ℤ)` -/

/-- **Existence of a Nonempty Strongly Aperiodic SFT on $\mathbb{Z}^2$** (Berger 1966; Kari 1996):
there exists a finite discrete inhabited alphabet `A` and a nonempty subshift of finite type
`X : Subshift A (ℤ × ℤ)` on which the shift action of `ℤ × ℤ` is free. -/
theorem exists_nonempty_stronglyAperiodic_sft_intProdInt :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : DiscreteTopology A) (_ : Finite A)
      (_ : Inhabited A) (X : Subshift A (ℤ × ℤ)),
      X.IsOfFiniteType ∧ (X : Set ((ℤ × ℤ) → A)).Nonempty ∧
        ∀ x ∈ X, ∀ g : ℤ × ℤ, shift g x = x → g = 0 :=
  ⟨KariTile, inferInstance, inferInstance, inferInstance, inferInstance, kariSubshift,
    kariSubshift_isOfFiniteType, kariSubshift_nonempty,
    fun _ hx _ hfix ↦ kariSubshift_stronglyAperiodic hx hfix⟩

/-- Transporting `kariSubshift` along `Multiplicative.toAdd` to obtain a multiplicative SFT on
`Multiplicative (ℤ × ℤ)`. -/
@[expose] def mulKariSubshift : MulSubshift KariTile (Multiplicative (ℤ × ℤ)) :=
  MulSubshift.ofForbidden
    ((fun p : Pattern KariTile (ℤ × ℤ) ↦
      ({ config := fun g ↦ p.config (Multiplicative.toAdd g)
         support := p.support.image Multiplicative.ofAdd
         condition := fun g hg ↦ by
           have hg' : Multiplicative.toAdd g ∉ p.support := by
             intro hmem
             exact hg (Finset.mem_image.mpr ⟨Multiplicative.toAdd g, hmem, rfl⟩)
           exact p.condition _ hg' } : Pattern KariTile (Multiplicative (ℤ × ℤ)))) '' kariForbidden)

/-- Definitional expansion of `mulKariSubshift`. -/
theorem mulKariSubshift_def :
    mulKariSubshift =
      MulSubshift.ofForbidden
        ((fun p : Pattern KariTile (ℤ × ℤ) ↦
          ({ config := fun g ↦ p.config (Multiplicative.toAdd g)
             support := p.support.image Multiplicative.ofAdd
             condition := fun g hg ↦ by
               have hg' : Multiplicative.toAdd g ∉ p.support := by
                 intro hmem
                 exact hg (Finset.mem_image.mpr ⟨Multiplicative.toAdd g, hmem, rfl⟩)
               exact p.condition _ hg' } : Pattern KariTile (Multiplicative (ℤ × ℤ)))) ''
          kariForbidden) := rfl

/-- Membership in `mulKariSubshift` corresponds to membership in `kariSubshift` after composing
with `Multiplicative.ofAdd`. -/
@[simp, grind =]
theorem mem_mulKariSubshift_iff {x : Multiplicative (ℤ × ℤ) → KariTile} :
    x ∈ mulKariSubshift ↔ (fun u : ℤ × ℤ ↦ x (Multiplicative.ofAdd u)) ∈ kariSubshift := by
  simp only [mulKariSubshift, kariSubshift, MulSubshift.mem_ofForbidden_iff,
    Subshift.mem_ofForbidden_iff, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h p hp u hoc
    refine h p hp (Multiplicative.ofAdd u) ?_
    rw [Pattern.mulOccursInAt_iff]
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    exact Pattern.occursInAt_iff.mp hoc w hw
  · intro h p hp g hoc
    refine h p hp (Multiplicative.toAdd g) ?_
    rw [Pattern.occursInAt_iff]
    intro w hw
    exact Pattern.mulOccursInAt_iff.mp hoc (Multiplicative.ofAdd w)
      (Finset.mem_image_of_mem _ hw)

/-- `mulKariSubshift` is a multiplicative subshift of finite type. -/
theorem mulKariSubshift_isOfFiniteType : mulKariSubshift.IsOfFiniteType := by
  have hwin : mulKariSubshift.HasWindow (kariWindow.image Multiplicative.ofAdd) := by
    refine ⟨_, ?_, rfl⟩
    rintro _ ⟨p, hp, rfl⟩
    exact Finset.image_subset_image hp.1.le
  exact hwin.isOfFiniteType

/-- `mulKariSubshift` is nonempty. -/
theorem mulKariSubshift_nonempty :
    (mulKariSubshift : Set (Multiplicative (ℤ × ℤ) → KariTile)).Nonempty :=
  ⟨fun g ↦ kariWitness (Multiplicative.toAdd g), mem_mulKariSubshift_iff.mpr kariWitness_mem⟩

/-- `mulKariSubshift` is strongly aperiodic under `mulShift`. -/
theorem mulKariSubshift_stronglyAperiodic {x : Multiplicative (ℤ × ℤ) → KariTile}
    (hx : x ∈ mulKariSubshift) {g : Multiplicative (ℤ × ℤ)} (hfix : mulShift g x = x) :
    g = 1 := by
  have hx' : (fun u : ℤ × ℤ ↦ x (Multiplicative.ofAdd u)) ∈ kariSubshift :=
    mem_mulKariSubshift_iff.mp hx
  have hfix' : shift (Multiplicative.toAdd g) (fun u ↦ x (Multiplicative.ofAdd u)) =
      fun u ↦ x (Multiplicative.ofAdd u) := by
    funext u
    exact congrFun hfix (Multiplicative.ofAdd u)
  have h0 : Multiplicative.toAdd g = 0 := kariSubshift_stronglyAperiodic hx' hfix'
  exact Multiplicative.toAdd.injective (by simpa using h0)

/-- Multiplicative version: `Multiplicative (ℤ × ℤ)` admits a nonempty strongly aperiodic SFT. -/
theorem exists_nonempty_stronglyAperiodic_sft_mulIntProdInt :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : DiscreteTopology A) (_ : Finite A)
      (_ : Inhabited A) (X : MulSubshift A (Multiplicative (ℤ × ℤ))),
      X.IsOfFiniteType ∧ (X : Set (Multiplicative (ℤ × ℤ) → A)).Nonempty ∧
        ∀ x ∈ X, ∀ g : Multiplicative (ℤ × ℤ), mulShift g x = x → g = 1 :=
  ⟨KariTile, inferInstance, inferInstance, inferInstance, inferInstance, mulKariSubshift,
    mulKariSubshift_isOfFiniteType, mulKariSubshift_nonempty,
    fun _ hx _ hfix ↦ mulKariSubshift_stronglyAperiodic hx hfix⟩

end SymbolicDynamics.FullShift
