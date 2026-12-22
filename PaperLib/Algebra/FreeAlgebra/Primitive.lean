module

public import PaperLib.RingTheory.TwoSidedIdeal.Primitive
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Dimension.Basic

import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Primitivity of Free Associative Algebras

This module proves that over any field `K : Type u` and any countable nontrivial alphabet
`ι : Type v` (i.e. `2 ≤ #ι ≤ ℵ₀`), the free associative algebra `FreeAlgebra K ι` is both left
and right primitive: it admits a simple left `FreeAlgebra K ι`-module `M : Type u` with
trivial annihilator (`Module.annihilator (FreeAlgebra K ι) M = ⊥`), so
`(⊥ : TwoSidedIdeal (FreeAlgebra K ι)).IsLeftPrimitive`,
`(⊥ : TwoSidedIdeal (FreeAlgebra K ι)).IsRightPrimitive`, and
`(⊥ : Ideal (FreeAlgebra K ι)).IsPrimitive`.

The construction realizes `M` as the `K`-vector space of finitely supported functions on an
explicit countable labeled directed graph whose vertices combine word blocks `(r, j)` enumerating
all nonempty words over `ι` via a bijection `ℕ ≃ {w : List ι // w ≠ []}` with a return spine
`ℕ`, using two distinct letters `a₀ ≠ a₁` in `ι` to navigate between blocks and uniquely
separate any finite collection of distinct vertices. We also establish the boundary cases for
empty and singleton alphabets (`isLeftPrimitive_bot_of_isEmpty`,
`not_isLeftPrimitive_bot_of_unique`) and the countable-rank bound
`Module.rank R (FreeAlgebra R ι) ≤ Cardinal.aleph0` over any commutative semiring `R`.

## Main declarations

* `FreeAlgebra.exists_isSimpleModule_annihilator_bot`: existence of a simple left
  `FreeAlgebra K ι`-module in `Type u` with trivial annihilator whenever `Field K`, `Countable ι`,
  and `Nontrivial ι`.
* `FreeAlgebra.isLeftPrimitive_bot`, `FreeAlgebra.isRightPrimitive_bot`,
  `FreeAlgebra.isPrimitive_bot`: primitivity of the zero ideal of `FreeAlgebra K ι`.
* `FreeAlgebra.isLeftPrimitive_bot_of_isEmpty`, `FreeAlgebra.not_isLeftPrimitive_bot_of_unique`:
  empty-alphabet primitivity and singleton-alphabet non-primitivity via `K[X]`.
* `FreeAlgebra.rank_le_aleph0_of_countable`: `Module.rank R (FreeAlgebra R ι) ≤ Cardinal.aleph0`
  for any `[CommSemiring R]` and `[Countable ι]`.

## References

* Alexey Petukhov, *Countable separation property for associative algebras*, arXiv:2510.25455
  (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace FreeAlgebra

section Graph

/-- Vertices of the labeled graph used to build a faithful simple `FreeAlgebra K ι`-module:
block vertices `(r, j)` along the `r`-th nonempty word (`0 ≤ j ≤ |(eW r).1|`) and return spine
vertices `inr k` (`k ∈ ℕ`). -/
private abbrev PrimVertex {ι : Type v} (eW : ℕ ≃ {w : List ι // w ≠ []}) : Type :=
  (Σ r : ℕ, Fin ((eW r).val.length + 1)) ⊕ ℕ

private def step {ι : Type v} (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []})
    [DecidableEq ι] (x : ι) : PrimVertex eW → Option (PrimVertex eW)
  | .inl ⟨r, j⟩ =>
    if hj : 0 < j.val then
      if x = (eW r).val[j.val - 1]'(by omega) then some (.inl ⟨r, ⟨j.val - 1, by omega⟩⟩)
      else none
    else if x = a₀ then some (.inl ⟨r + 1, Fin.last _⟩)
    else if x = a₁ then some (.inr r) else none
  | .inr 0 => if x = a₁ then some (.inl ⟨0, Fin.last _⟩) else none
  | .inr (k + 1) => if x = a₀ then some (.inr k) else none

private def invStep {ι : Type v} (a₀ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []})
    [DecidableEq ι] (x : ι) : PrimVertex eW → PrimVertex eW
  | .inl ⟨r, j⟩ =>
    if hj : j.val < (eW r).val.length then
      .inl ⟨r, ⟨j.val + 1, by omega⟩⟩
    else match r with
      | 0 => .inr 0
      | r' + 1 => .inl ⟨r', 0⟩
  | .inr k =>
    if x = a₀ then .inr (k + 1) else .inl ⟨k, 0⟩

private lemma eq_invStep_of_step_eq_some {ι : Type v} {a₀ a₁ : ι}
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι]
    {x : ι} {u z : PrimVertex eW} (hu : step a₀ a₁ eW x u = some z) :
    u = invStep a₀ eW x z := by
  rcases u with ⟨r, j⟩ | (_ | k)
  · dsimp [step] at hu
    split_ifs at hu with hj hc h0 h1
    · obtain rfl := Option.some.inj hu
      have hlen : j.val - 1 < (eW r).val.length := by omega
      dsimp [invStep]; split_ifs with hlen'
      · congr 2; ext; dsimp; omega
      · exact absurd hlen hlen'
    · obtain rfl := Option.some.inj hu
      obtain rfl : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      dsimp [invStep]; split_ifs with hlt
      · simp at hlt
      · rfl
    · obtain rfl := Option.some.inj hu
      obtain rfl : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      simp [invStep, h0]
  · dsimp [step] at hu; split_ifs at hu with h1
    obtain rfl := Option.some.inj hu
    dsimp [invStep]; split_ifs with hlt
    · simp at hlt
    · rfl
  · dsimp [step] at hu; split_ifs at hu with h0
    obtain rfl := Option.some.inj hu; simp [invStep, h0]

private lemma step_injective {ι : Type v} (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []})
    [DecidableEq ι] {x : ι} {u v z : PrimVertex eW}
    (hu : step a₀ a₁ eW x u = some z) (hv : step a₀ a₁ eW x v = some z) :
    u = v :=
  (eq_invStep_of_step_eq_some eW hu).trans (eq_invStep_of_step_eq_some eW hv).symm

private def stepList {ι : Type v} (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []})
    [DecidableEq ι] : List ι → PrimVertex eW → Option (PrimVertex eW)
  | [], v => some v
  | x :: xs, v => (stepList a₀ a₁ eW xs v).bind (step a₀ a₁ eW x)

private lemma stepList_append {ι : Type v} (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []})
    [DecidableEq ι] (l₁ l₂ : List ι) (v : PrimVertex eW) :
    stepList a₀ a₁ eW (l₁ ++ l₂) v =
      (stepList a₀ a₁ eW l₂ v).bind (stepList a₀ a₁ eW l₁) := by
  induction l₁ with
  | nil => simp [stepList]
  | cons x xs ih => simp [stepList, ih, Option.bind_assoc]

private lemma stepList_append_eq_some {ι : Type v} (a₀ a₁ : ι)
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] {l₁ l₂ : List ι}
    {u v w : PrimVertex eW} (h₂ : stepList a₀ a₁ eW l₂ u = some v)
    (h₁ : stepList a₀ a₁ eW l₁ v = some w) :
    stepList a₀ a₁ eW (l₁ ++ l₂) u = some w := by
  rw [stepList_append, h₂]; exact h₁

private lemma stepList_injective {ι : Type v} (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []})
    [DecidableEq ι] (l : List ι) {u v z : PrimVertex eW}
    (hu : stepList a₀ a₁ eW l u = some z) (hv : stepList a₀ a₁ eW l v = some z) :
    u = v := by
  induction l generalizing z with
  | nil => simp only [stepList, Option.some.injEq] at hu hv; exact hu.trans hv.symm
  | cons x xs ih =>
    simp only [stepList, Option.bind_eq_some_iff] at hu hv
    rcases hu with ⟨yu, hyu, hzu⟩; rcases hv with ⟨yv, hyv, hzv⟩
    exact ih hyu ((step_injective a₀ a₁ eW hzu hzv) ▸ hyv)

private lemma step_a₀_inl_zero {ι : Type v} {a₀ a₁ : ι}
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] (r : ℕ) :
    step a₀ a₁ eW a₀ (.inl ⟨r, 0⟩) = some (.inl ⟨r + 1, Fin.last _⟩) := by simp [step]

private lemma step_a₁_inl_zero {ι : Type v} {a₀ a₁ : ι} (hab : a₀ ≠ a₁)
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] (r : ℕ) :
    step a₀ a₁ eW a₁ (.inl ⟨r, 0⟩) = some (.inr r) := by simp [step, hab.symm]

private lemma step_a₁_inr_zero {ι : Type v} {a₀ a₁ : ι}
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] :
    step a₀ a₁ eW a₁ (.inr 0) = some (.inl ⟨0, Fin.last _⟩) := by simp [step]

private lemma step_a₀_inr_succ {ι : Type v} {a₀ a₁ : ι}
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] (k : ℕ) :
    step a₀ a₁ eW a₀ (.inr (k + 1)) = some (.inr k) := by simp [step]

private lemma stepList_replicate_a₀_inr {ι : Type v} (a₀ a₁ : ι)
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] (m k : ℕ) :
    stepList a₀ a₁ eW (List.replicate m a₀) (.inr (k + m)) = some (.inr k) := by
  induction m with
  | zero => simp [stepList]
  | succ m ih =>
    rw [List.replicate_succ']
    refine stepList_append_eq_some a₀ a₁ eW ?_ ih
    rw [show k + (m + 1) = (k + m) + 1 by omega]
    simp [stepList, step_a₀_inr_succ]

private lemma stepList_take_word {ι : Type v} (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []})
    [DecidableEq ι] (r k : ℕ) (hk : k ≤ (eW r).val.length) :
    stepList a₀ a₁ eW ((eW r).val.take k) (.inl ⟨r, ⟨k, by omega⟩⟩) = some (.inl ⟨r, 0⟩) := by
  induction k with
  | zero => simp [stepList]
  | succ k ih =>
    have hk' : k < (eW r).val.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
    refine stepList_append_eq_some a₀ a₁ eW ?_ (ih (by omega))
    simp [stepList, step]

private lemma stepList_drop_word {ι : Type v} (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []})
    [DecidableEq ι] (r k : ℕ) (hk : k ≤ (eW r).val.length) :
    stepList a₀ a₁ eW ((eW r).val.drop ((eW r).val.length - k)) (.inl ⟨r, Fin.last _⟩) =
      some (.inl ⟨r, ⟨(eW r).val.length - k, by omega⟩⟩) := by
  induction k with
  | zero => simp [stepList, Fin.last]
  | succ k ih =>
    have hk' : (eW r).val.length - (k + 1) < (eW r).val.length := by omega
    have hsucc : (eW r).val.length - (k + 1) + 1 = (eW r).val.length - k := by omega
    rw [List.drop_eq_getElem_cons hk', stepList, hsucc, ih (by omega)]
    simp [step, ← hsucc]

private lemma stepList_word {ι : Type v} (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []})
    [DecidableEq ι] (r : ℕ) :
    stepList a₀ a₁ eW (eW r).val (.inl ⟨r, Fin.last _⟩) = some (.inl ⟨r, 0⟩) := by
  simpa [Fin.last] using stepList_take_word a₀ a₁ eW r (eW r).val.length le_rfl

private lemma stepList_reach_zero_top {ι : Type v} {a₀ a₁ : ι} (hab : a₀ ≠ a₁)
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] (u : PrimVertex eW) :
    ∃ l : List ι, stepList a₀ a₁ eW l u = some (.inl ⟨0, Fin.last _⟩) := by
  have h0 : stepList a₀ a₁ eW [a₁] (.inr 0) = some (.inl ⟨0, Fin.last _⟩) := by
    simp [stepList, step_a₁_inr_zero]
  rcases u with ⟨r, j⟩ | k
  · have h1 : stepList a₀ a₁ eW [a₁] (.inl ⟨r, 0⟩) = some (.inr r) := by
      simp [stepList, step_a₁_inl_zero hab]
    have h2 : stepList a₀ a₁ eW (List.replicate r a₀) (.inr r) = some (.inr 0) := by
      simpa using stepList_replicate_a₀_inr a₀ a₁ eW r 0
    exact ⟨[a₁] ++ List.replicate r a₀ ++ [a₁] ++ (eW r).val.take j.val,
      stepList_append_eq_some a₀ a₁ eW (stepList_take_word a₀ a₁ eW r j.val (by omega))
        (stepList_append_eq_some a₀ a₁ eW h1 (stepList_append_eq_some a₀ a₁ eW h2 h0))⟩
  · have h2 : stepList a₀ a₁ eW (List.replicate k a₀) (.inr k) = some (.inr 0) := by
      simpa using stepList_replicate_a₀_inr a₀ a₁ eW k 0
    exact ⟨[a₁] ++ List.replicate k a₀, stepList_append_eq_some a₀ a₁ eW h2 h0⟩

private lemma stepList_reach_block_top {ι : Type v} (a₀ a₁ : ι)
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] (r : ℕ) :
    ∃ l : List ι, stepList a₀ a₁ eW l (.inl ⟨0, Fin.last _⟩) =
      some (.inl ⟨r, Fin.last _⟩) := by
  induction r with
  | zero => exact ⟨[], rfl⟩
  | succ r ih =>
    rcases ih with ⟨l, hl⟩
    exact ⟨[a₀] ++ (eW r).val ++ l, stepList_append_eq_some a₀ a₁ eW hl
      (stepList_append_eq_some a₀ a₁ eW (stepList_word a₀ a₁ eW r)
        (by simp [stepList, step_a₀_inl_zero]))⟩

private lemma stepList_reach {ι : Type v} {a₀ a₁ : ι} (hab : a₀ ≠ a₁)
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] (u v : PrimVertex eW) :
    ∃ l : List ι, stepList a₀ a₁ eW l u = some v := by
  obtain ⟨l₁, hl₁⟩ := stepList_reach_zero_top hab eW u
  rcases v with ⟨r, j⟩ | k
  · obtain ⟨l₂, hl₂⟩ := stepList_reach_block_top a₀ a₁ eW r
    refine ⟨(eW r).val.drop j.val ++ l₂ ++ l₁,
      stepList_append_eq_some a₀ a₁ eW hl₁ (stepList_append_eq_some a₀ a₁ eW hl₂ ?_)⟩
    have h := stepList_drop_word a₀ a₁ eW r ((eW r).val.length - j.val) (Nat.sub_le _ _)
    simpa [show (eW r).val.length - ((eW r).val.length - j.val) = j.val by omega] using h
  · obtain ⟨l₂, hl₂⟩ := stepList_reach_block_top a₀ a₁ eW k
    exact ⟨[a₁] ++ (eW k).val ++ l₂ ++ l₁,
      stepList_append_eq_some a₀ a₁ eW hl₁ (stepList_append_eq_some a₀ a₁ eW hl₂
        (stepList_append_eq_some a₀ a₁ eW (stepList_word a₀ a₁ eW k)
          (by simp [stepList, step_a₁_inl_zero hab])))⟩

private def exitPath {ι : Type v} (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []}) :
    PrimVertex eW → List ι
  | .inl ⟨r, j⟩ => (eW r).val.take j.val
  | .inr k => (eW 0).val ++ [a₁] ++ List.replicate k a₀

private def exitBlock {ι : Type v} (eW : ℕ ≃ {w : List ι // w ≠ []}) :
    PrimVertex eW → ℕ
  | .inl ⟨r, _⟩ => r
  | .inr _ => 0

private lemma exitPath_length {ι : Type v} (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []}) :
    ∀ v : PrimVertex eW,
      (exitPath a₀ a₁ eW v).length = match v with
        | .inl ⟨_, j⟩ => j.val
        | .inr k => (eW 0).val.length + 1 + k
  | .inl ⟨r, j⟩ => by simp [exitPath]; omega
  | .inr k => by simp [exitPath]; omega

private lemma stepList_exitPath {ι : Type v} (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []})
    [DecidableEq ι] (v : PrimVertex eW) :
    stepList a₀ a₁ eW (exitPath a₀ a₁ eW v) v = some (.inl ⟨exitBlock eW v, 0⟩) := by
  rcases v with ⟨r, j⟩ | k
  · exact stepList_take_word a₀ a₁ eW r j.val (by omega)
  · change stepList a₀ a₁ eW (((eW 0).val ++ [a₁]) ++ List.replicate k a₀) (.inr k) =
      some (.inl ⟨0, 0⟩)
    exact stepList_append_eq_some a₀ a₁ eW
      (by simpa using stepList_replicate_a₀_inr a₀ a₁ eW k 0)
      (stepList_append_eq_some a₀ a₁ eW (by simp [stepList, step_a₁_inr_zero])
        (stepList_word a₀ a₁ eW 0))

private lemma stepList_inl_le {ι : Type v} (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []})
    [DecidableEq ι] {r : ℕ} {j : Fin ((eW r).val.length + 1)} {l : List ι}
    {z : PrimVertex eW} (hl : l.length ≤ j.val)
    (hstep : stepList a₀ a₁ eW l (.inl ⟨r, j⟩) = some z) :
    z = .inl ⟨r, ⟨j.val - l.length, by omega⟩⟩ ∧
      ∀ (i : ℕ) (hi : i < l.length),
        l[i] = (eW r).val[j.val - l.length + i]'(by omega) := by
  induction l generalizing z with
  | nil =>
    simp only [stepList, Option.some.injEq] at hstep
    exact ⟨hstep.symm, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | cons x xs ih =>
    simp only [stepList, Option.bind_eq_some_iff] at hstep
    rcases hstep with ⟨y, hy, hxz⟩
    have hxs : xs.length ≤ j.val := by simp at hl; omega
    obtain ⟨rfl, hget⟩ := ih hxs hy
    have hpos : 0 < j.val - xs.length := by simp at hl; omega
    dsimp [step] at hxz; simp only [hpos, ↓reduceDIte] at hxz
    split_ifs at hxz with hx
    obtain rfl := Option.some.inj hxz
    refine ⟨rfl, fun i hi ↦ ?_⟩
    cases i with
    | zero => simp only [List.getElem_cons_zero, List.length_cons, Nat.add_zero]; rw [hx]; congr 1
    | succ i' =>
      simp only [List.getElem_cons_succ, List.length_cons]
      rw [hget i' (by simp at hi; omega)]; congr 1; omega

private lemma stepList_inr_le {ι : Type v} {a₀ a₁ : ι}
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι]
    {k : ℕ} {l : List ι} {z : PrimVertex eW} (hl : l.length ≤ k)
    (hstep : stepList a₀ a₁ eW l (.inr k) = some z) :
    z = .inr (k - l.length) ∧ l = List.replicate l.length a₀ := by
  induction l generalizing z with
  | nil => simp only [stepList, Option.some.injEq] at hstep; exact ⟨hstep.symm, rfl⟩
  | cons x xs ih =>
    simp only [stepList, Option.bind_eq_some_iff] at hstep
    rcases hstep with ⟨y, hy, hxz⟩
    have hxs : xs.length ≤ k := by simp at hl; omega
    obtain ⟨rfl, hrep⟩ := ih hxs hy
    have hpos : 0 < k - xs.length := by simp at hl; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm] at hxz; dsimp [step] at hxz; split_ifs at hxz with hx
    obtain rfl := Option.some.inj hxz
    exact ⟨by congr 1; simp only [List.length_cons]; omega,
      by rw [List.length_cons, List.replicate_succ, hx, ← hrep]⟩

private def vertexHeight {ι : Type v} {eW : ℕ ≃ {w : List ι // w ≠ []}} :
    PrimVertex eW → ℕ
  | .inl ⟨_, j⟩ => j.val
  | .inr _ => 0

private lemma stepList_inr_gt {ι : Type v} {a₀ a₁ : ι}
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι]
    {k : ℕ} {l : List ι} {z : PrimVertex eW} (hl : k + 1 ≤ l.length)
    (hstep : stepList a₀ a₁ eW l (.inr k) = some z) :
    l.drop (l.length - (k + 1)) = a₁ :: List.replicate k a₀ ∧
      stepList a₀ a₁ eW (l.take (l.length - (k + 1))) (.inl ⟨0, Fin.last _⟩) = some z := by
  have hsplit : l = l.take (l.length - (k + 1)) ++ l.drop (l.length - (k + 1)) :=
    (List.take_append_drop _ _).symm
  rw [hsplit, stepList_append, Option.bind_eq_some_iff] at hstep
  rcases hstep with ⟨y, hy, h1⟩
  have hdrop_len : (l.drop (l.length - (k + 1))).length = k + 1 := by simp; omega
  obtain ⟨x, xs, hdrop⟩ : ∃ x xs, l.drop (l.length - (k + 1)) = x :: xs := by
    cases hd : l.drop (l.length - (k + 1)) with
    | nil => simp [hd] at hdrop_len
    | cons x xs => exact ⟨x, xs, rfl⟩
  rw [hdrop] at hdrop_len hy
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hdrop_len
  simp only [stepList, Option.bind_eq_some_iff] at hy
  rcases hy with ⟨y', hy', hxy'⟩
  obtain ⟨rfl, hrep⟩ := stepList_inr_le eW hdrop_len.le hy'
  rw [hdrop_len, Nat.sub_self] at hxy'
  dsimp [step] at hxy'; split_ifs at hxy' with hx1
  obtain rfl := Option.some.inj hxy'
  exact ⟨by rw [hdrop, hx1, hrep, hdrop_len], h1⟩

private lemma stepList_before_exit {ι : Type v} {a₀ a₁ : ι}
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι]
    {v z : PrimVertex eW} {l : List ι}
    (hstep : stepList a₀ a₁ eW l v = some z) :
    (l.length < (exitPath a₀ a₁ eW v).length → ∀ r : ℕ, z ≠ .inl ⟨r, 0⟩) ∧
      (l.length = (exitPath a₀ a₁ eW v).length → l = exitPath a₀ a₁ eW v) := by
  rcases v with ⟨r, j⟩ | k
  · have hlen := exitPath_length a₀ a₁ eW (.inl ⟨r, j⟩); dsimp only at hlen; rw [hlen]
    refine ⟨fun hlt r' hEq ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨hz, _⟩ := stepList_inl_le a₀ a₁ eW hlt.le hstep
      have hval := congrArg (vertexHeight (eW := eW)) (hz.symm.trans hEq)
      dsimp [vertexHeight] at hval; omega
    · obtain ⟨_, hget⟩ := stepList_inl_le a₀ a₁ eW heq.le hstep
      refine List.ext_getElem (by rw [heq, hlen]) fun i hi₁ hi₂ ↦ ?_
      rw [hget i hi₁]; dsimp [exitPath] at hi₂ ⊢; rw [List.getElem_take]; congr 1; omega
  · have hlen := exitPath_length a₀ a₁ eW (.inr k); dsimp only at hlen; rw [hlen]
    refine ⟨fun hlt r' hEq ↦ ?_, fun heq ↦ ?_⟩
    · by_cases hlk : l.length ≤ k
      · obtain ⟨hz, _⟩ := stepList_inr_le eW hlk hstep; rw [hz] at hEq; cases hEq
      · obtain ⟨_, h1⟩ := stepList_inr_gt eW (by omega) hstep
        have htake_len : (l.take (l.length - (k + 1))).length < (eW 0).val.length := by
          simp; omega
        obtain ⟨hz, _⟩ := stepList_inl_le a₀ a₁ eW htake_len.le h1
        have hval := congrArg (vertexHeight (eW := eW)) (hz.symm.trans hEq)
        dsimp [vertexHeight, Fin.last] at hval; omega
    · obtain ⟨hdrop, h1⟩ := stepList_inr_gt eW (by omega) hstep
      have htake_len : (l.take (l.length - (k + 1))).length = (eW 0).val.length := by simp; omega
      obtain ⟨_, hget⟩ := stepList_inl_le a₀ a₁ eW htake_len.le h1
      have htake_eq : l.take (l.length - (k + 1)) = (eW 0).val :=
        List.ext_getElem htake_len fun i hi₁ _ ↦ by rw [hget i hi₁]; simp [Fin.last, htake_len]
      rw [← List.take_append_drop (l.length - (k + 1)) l, htake_eq, hdrop]; simp [exitPath]

private lemma not_both_step_isSome {ι : Type v} {a₀ a₁ : ι} (hab : a₀ ≠ a₁)
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] {z : PrimVertex eW}
    (hz : ∀ r : ℕ, z ≠ .inl ⟨r, 0⟩) :
    ¬ (step a₀ a₁ eW a₀ z).isSome ∨ ¬ (step a₀ a₁ eW a₁ z).isSome := by
  rcases z with ⟨r, j⟩ | (_ | k)
  · have hpos : 0 < j.val := by
      by_contra h0
      obtain rfl : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega); exact hz r rfl
    dsimp [step]; simp only [hpos, ↓reduceDIte]
    by_cases h0 : a₀ = (eW r).val[j.val - 1]'(by omega)
    · right
      have h1 : a₁ ≠ (eW r).val[j.val - 1]'(by omega) := fun h ↦ hab (h0.trans h.symm)
      simp [h1]
    · left; simp [h0]
  · left; simp [step, hab]
  · right; simp [step, hab.symm]

private lemma stepList_separate_lt {ι : Type v} {a₀ a₁ : ι} (hab : a₀ ≠ a₁)
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] {u v : PrimVertex eW}
    (hlt : (exitPath a₀ a₁ eW u).length < (exitPath a₀ a₁ eW v).length) :
    ∃ l : List ι, (stepList a₀ a₁ eW l u).isSome ≠ (stepList a₀ a₁ eW l v).isSome := by
  let p := exitPath a₀ a₁ eW u
  cases hv : stepList a₀ a₁ eW p v with
  | none => refine ⟨p, ?_⟩; rw [stepList_exitPath, hv]; simp
  | some z =>
    have hnb := (stepList_before_exit eW hv).1 hlt
    have hu_exit := stepList_exitPath a₀ a₁ eW u
    rcases not_both_step_isSome hab eW hnb with h0 | h1
    · refine ⟨a₀ :: p, ?_⟩
      rw [stepList, stepList, hu_exit, hv]
      change (step a₀ a₁ eW a₀ (.inl ⟨exitBlock eW u, 0⟩)).isSome ≠ (step a₀ a₁ eW a₀ z).isSome
      rw [step_a₀_inl_zero]
      cases hz0 : step a₀ a₁ eW a₀ z with | none => simp | some _ => simp [hz0] at h0
    · refine ⟨a₁ :: p, ?_⟩
      rw [stepList, stepList, hu_exit, hv]
      change (step a₀ a₁ eW a₁ (.inl ⟨exitBlock eW u, 0⟩)).isSome ≠ (step a₀ a₁ eW a₁ z).isSome
      rw [step_a₁_inl_zero hab]
      cases hz1 : step a₀ a₁ eW a₁ z with | none => simp | some _ => simp [hz1] at h1

private lemma stepList_separate_block_lt {ι : Type v} {a₀ a₁ : ι} (hab : a₀ ≠ a₁)
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] {u v : PrimVertex eW} {p : List ι}
    (hu : stepList a₀ a₁ eW p u = some (.inl ⟨exitBlock eW u, 0⟩))
    (hv : stepList a₀ a₁ eW p v = some (.inl ⟨exitBlock eW v, 0⟩))
    (hr : exitBlock eW u < exitBlock eW v) :
    ∃ l : List ι, (stepList a₀ a₁ eW l u).isSome ≠ (stepList a₀ a₁ eW l v).isSome := by
  refine ⟨List.replicate (exitBlock eW u + 1) a₀ ++ [a₁] ++ p, ?_⟩
  have hu1 : stepList a₀ a₁ eW ([a₁] ++ p) u = some (.inr (exitBlock eW u)) :=
    stepList_append_eq_some a₀ a₁ eW hu (by simp [stepList, step_a₁_inl_zero hab])
  have hv1 : stepList a₀ a₁ eW ([a₁] ++ p) v = some (.inr (exitBlock eW v)) :=
    stepList_append_eq_some a₀ a₁ eW hv (by simp [stepList, step_a₁_inl_zero hab])
  have hu_kill : stepList a₀ a₁ eW (List.replicate (exitBlock eW u + 1) a₀)
      (.inr (exitBlock eW u)) = none := by
    rw [List.replicate_succ, stepList,
      show stepList a₀ a₁ eW (List.replicate (exitBlock eW u) a₀) (.inr (exitBlock eW u)) =
        some (.inr 0) from by simpa using stepList_replicate_a₀_inr a₀ a₁ eW (exitBlock eW u) 0]
    simp [step, hab]
  have hv_keep : stepList a₀ a₁ eW (List.replicate (exitBlock eW u + 1) a₀)
      (.inr (exitBlock eW v)) = some (.inr (exitBlock eW v - (exitBlock eW u + 1))) := by
    have hadd : exitBlock eW v - (exitBlock eW u + 1) + (exitBlock eW u + 1) =
        exitBlock eW v := by omega
    simpa [hadd] using stepList_replicate_a₀_inr a₀ a₁ eW (exitBlock eW u + 1)
      (exitBlock eW v - (exitBlock eW u + 1))
  have hu_all : stepList a₀ a₁ eW
      (List.replicate (exitBlock eW u + 1) a₀ ++ ([a₁] ++ p)) u = none := by
    rw [stepList_append, hu1]; exact hu_kill
  rw [List.append_assoc, hu_all, stepList_append_eq_some a₀ a₁ eW hv1 hv_keep]
  simp

private lemma stepList_separate {ι : Type v} {a₀ a₁ : ι} (hab : a₀ ≠ a₁)
    (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] {u v : PrimVertex eW}
    (huv : u ≠ v) :
    ∃ l : List ι, (stepList a₀ a₁ eW l u).isSome ≠ (stepList a₀ a₁ eW l v).isSome := by
  rcases lt_trichotomy (exitPath a₀ a₁ eW u).length (exitPath a₀ a₁ eW v).length with
    hlt | heq | hgt
  · exact stepList_separate_lt hab eW hlt
  · let pu := exitPath a₀ a₁ eW u
    by_cases hp : pu = exitPath a₀ a₁ eW v
    · have hu_exit := stepList_exitPath a₀ a₁ eW u
      have hv_exit : stepList a₀ a₁ eW pu v = some (.inl ⟨exitBlock eW v, 0⟩) := by
        simpa only [hp] using stepList_exitPath a₀ a₁ eW v
      have hr : exitBlock eW u ≠ exitBlock eW v := fun hreq ↦
        huv (stepList_injective a₀ a₁ eW pu hu_exit (by rw [hv_exit, hreq]))
      rcases Nat.lt_or_gt_of_ne hr with hr_lt | hr_gt
      · exact stepList_separate_block_lt hab eW hu_exit hv_exit hr_lt
      · obtain ⟨l, hl⟩ := stepList_separate_block_lt hab eW hv_exit hu_exit hr_gt
        exact ⟨l, hl.symm⟩
    · refine ⟨pu, ?_⟩
      have hv_none : stepList a₀ a₁ eW pu v = none := by
        cases hstep : stepList a₀ a₁ eW pu v with
        | none => rfl | some z => exact absurd ((stepList_before_exit eW hstep).2 heq) hp
      rw [stepList_exitPath, hv_none]; simp
  · obtain ⟨l, hl⟩ := stepList_separate_lt hab eW hgt
    exact ⟨l, hl.symm⟩

end Graph

section ModuleConstruction

private noncomputable def stepLinearMap (K : Type u) {ι : Type v} [Field K]
    (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] (x : ι) :
    (PrimVertex eW →₀ K) →ₗ[K] (PrimVertex eW →₀ K) :=
  Finsupp.linearCombination K fun v ↦
    Option.elim (step a₀ a₁ eW x v) 0 fun z ↦ Finsupp.single z (1 : K)

private lemma stepLinearMap_single (K : Type u) {ι : Type v} [Field K]
    (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι]
    (x : ι) (v : PrimVertex eW) (c : K) :
    stepLinearMap K a₀ a₁ eW x (Finsupp.single v c) =
      Option.elim (step a₀ a₁ eW x v) 0 fun z ↦ Finsupp.single z c := by
  rw [stepLinearMap, Finsupp.linearCombination_single]
  cases step a₀ a₁ eW x v <;> simp

private noncomputable def graphAlgHom (K : Type u) {ι : Type v} [Field K]
    (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] :
    FreeAlgebra K ι →ₐ[K] Module.End K (PrimVertex eW →₀ K) :=
  FreeAlgebra.lift K (stepLinearMap K a₀ a₁ eW)

@[instance_reducible]
private noncomputable def graphModule (K : Type u) {ι : Type v} [Field K]
    (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] :
    Module (FreeAlgebra K ι) (PrimVertex eW →₀ K) :=
  Module.compHom (PrimVertex eW →₀ K) (graphAlgHom K a₀ a₁ eW).toRingHom

private def word (K : Type u) {ι : Type v} [CommSemiring K] (l : List ι) : FreeAlgebra K ι :=
  (l.map (FreeAlgebra.ι K)).prod

private lemma word_nil (K : Type u) {ι : Type v} [CommSemiring K] :
    word K ([] : List ι) = 1 := rfl

private lemma word_cons (K : Type u) {ι : Type v} [CommSemiring K] (x : ι) (xs : List ι) :
    word K (x :: xs) = FreeAlgebra.ι K x * word K xs := rfl

private lemma graphAlgHom_word_single (K : Type u) {ι : Type v} [Field K]
    (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι]
    (l : List ι) (v : PrimVertex eW) (c : K) :
    graphAlgHom K a₀ a₁ eW (word K l) (Finsupp.single v c) =
      Option.elim (stepList a₀ a₁ eW l v) 0 fun z ↦ Finsupp.single z c := by
  induction l with
  | nil => rw [word_nil, map_one]; rfl
  | cons x xs ih =>
    rw [word_cons, map_mul, mul_apply_eq_comp, ih,
      show graphAlgHom K a₀ a₁ eW (FreeAlgebra.ι K x) = stepLinearMap K a₀ a₁ eW x from
        FreeAlgebra.lift_ι_apply _ x]
    simp only [stepList]
    cases stepList a₀ a₁ eW xs v with
    | none => simp
    | some y => exact stepLinearMap_single K a₀ a₁ eW x y c

private lemma graphAlgHom_word_apply (K : Type u) {ι : Type v} [Field K]
    (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι]
    (l : List ι) (f : PrimVertex eW →₀ K) (z : PrimVertex eW) :
    graphAlgHom K a₀ a₁ eW (word K l) f z =
      ∑ u ∈ f.support,
        (Option.elim (stepList a₀ a₁ eW l u) 0 fun y ↦ Finsupp.single y (f u)) z := by
  conv_lhs => rw [← Finsupp.sum_single f, Finsupp.sum, map_sum, sum_apply]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [graphAlgHom_word_single]

private lemma graphAlgHom_word_apply_eq (K : Type u) {ι : Type v} [Field K]
    (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι]
    {l : List ι} {v z : PrimVertex eW} (hstep : stepList a₀ a₁ eW l v = some z)
    (f : PrimVertex eW →₀ K) :
    graphAlgHom K a₀ a₁ eW (word K l) f z = f v := by
  rw [graphAlgHom_word_apply]
  have hterm : ∀ u ∈ f.support,
      (Option.elim (stepList a₀ a₁ eW l u) 0 fun y ↦ Finsupp.single y (f u)) z =
        if u = v then f u else 0 := by
    intro u _
    cases hu : stepList a₀ a₁ eW l u with
    | none => simp [show u ≠ v from fun h ↦ by subst h; simp [hstep] at hu]
    | some y =>
      simp only [Option.elim_some, Finsupp.single_apply]
      by_cases hyz : y = z
      · subst hyz; simp [stepList_injective a₀ a₁ eW l hu hstep]
      · have huv : u ≠ v := fun h ↦ by
          subst h; rw [hstep] at hu; exact hyz (Option.some.inj hu).symm
        simp [Ne.symm hyz, huv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hv
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hv).symm

private lemma graphAlgHom_word_card_lt (K : Type u) {ι : Type v} [Field K]
    (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι]
    {l : List ι} {v : PrimVertex eW} {f : PrimVertex eW →₀ K}
    (hv : v ∈ f.support) (hnone : stepList a₀ a₁ eW l v = none) :
    (graphAlgHom K a₀ a₁ eW (word K l) f).support.card < f.support.card := by
  let S : Finset (PrimVertex eW) := f.support.filter fun u ↦ (stepList a₀ a₁ eW l u).isSome
  have hS_ssub : S ⊂ f.support :=
    (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨v, hv, by simp [hnone]⟩
  have hsub : (graphAlgHom K a₀ a₁ eW (word K l) f).support ⊆
      S.biUnion fun u ↦ (stepList a₀ a₁ eW l u).toFinset := by
    intro z hz
    rw [Finsupp.mem_support_iff, graphAlgHom_word_apply] at hz
    obtain ⟨u, hu, hzu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    cases hlu : stepList a₀ a₁ eW l u with
    | none => simp [hlu] at hzu
    | some y =>
      simp only [hlu, Option.elim_some, Finsupp.single_apply, ne_eq, ite_eq_right_iff,
        not_forall] at hzu
      rcases hzu with ⟨rfl, _⟩
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, by simp [hlu]⟩, by simp [hlu]⟩
  have hcard_le : (graphAlgHom K a₀ a₁ eW (word K l) f).support.card ≤ S.card := by
    calc (graphAlgHom K a₀ a₁ eW (word K l) f).support.card
        ≤ (S.biUnion fun u ↦ (stepList a₀ a₁ eW l u).toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ S, (stepList a₀ a₁ eW l u).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S, 1 := Finset.sum_le_sum fun u _ ↦ by cases stepList a₀ a₁ eW l u <;> simp
      _ = S.card := by simp
  exact lt_of_le_of_lt hcard_le (Finset.card_lt_card hS_ssub)

private lemma graphAlgHom_exists_eq_single (K : Type u) {ι : Type v} [Field K]
    (a₀ a₁ : ι) (hab : a₀ ≠ a₁) (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι]
    (n : ℕ) :
    ∀ f : PrimVertex eW →₀ K, f ≠ 0 → f.support.card = n →
      ∃ (a : FreeAlgebra K ι) (v : PrimVertex eW),
        graphAlgHom K a₀ a₁ eW a f = Finsupp.single v 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf hn
    have hpos : 0 < f.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hf)
    rcases Nat.lt_or_eq_of_le (by omega : 1 ≤ f.support.card) with hgt | heq
    · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
      obtain ⟨l, hl⟩ := stepList_separate hab eW huv
      have hstep : ∃ u₀ v₀ z : PrimVertex eW, u₀ ∈ f.support ∧ v₀ ∈ f.support ∧
          stepList a₀ a₁ eW l u₀ = none ∧ stepList a₀ a₁ eW l v₀ = some z := by
        cases hu_val : stepList a₀ a₁ eW l u <;> cases hv_val : stepList a₀ a₁ eW l v
        · exact absurd (by simp [hu_val, hv_val]) hl
        · exact ⟨u, v, _, hu, hv, hu_val, hv_val⟩
        · exact ⟨v, u, _, hv, hu, hv_val, hu_val⟩
        · exact absurd (by simp [hu_val, hv_val]) hl
      obtain ⟨u₀, v₀, z, hu₀, hv₀, hu₀_none, hv₀_some⟩ := hstep
      have hlt : (graphAlgHom K a₀ a₁ eW (word K l) f).support.card < n :=
        hn ▸ graphAlgHom_word_card_lt K a₀ a₁ eW hu₀ hu₀_none
      have hf' : graphAlgHom K a₀ a₁ eW (word K l) f ≠ 0 := fun h0 ↦ by
        have hz0 : (graphAlgHom K a₀ a₁ eW (word K l) f) z = 0 := by rw [h0]; rfl
        rw [graphAlgHom_word_apply_eq K a₀ a₁ eW hv₀_some f] at hz0
        exact (Finsupp.mem_support_iff.mp hv₀) hz0
      obtain ⟨a', v', ha'⟩ := ih _ hlt (graphAlgHom K a₀ a₁ eW (word K l) f) hf' rfl
      exact ⟨a' * word K l, v', by rw [map_mul, mul_apply_eq_comp, ha']⟩
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp heq.symm
      have hfv : f v ≠ 0 := Finsupp.mem_support_iff.mp (hv ▸ Finset.mem_singleton_self v)
      have hf_eq : f = Finsupp.single v (f v) := by
        ext w; by_cases hw : w = v
        · subst hw; simp
        · have hw' : w ∉ f.support := by rw [hv]; exact Finset.notMem_singleton.mpr hw
          simp [Finsupp.notMem_support_iff.mp hw', hw]
      have hsmul : (f v)⁻¹ • f = Finsupp.single v (1 : K) := by
        rw [← inv_mul_cancel₀ hfv, ← smul_eq_mul, ← Finsupp.smul_single]
        exact congrArg ((f v)⁻¹ • ·) hf_eq
      exact ⟨algebraMap K (FreeAlgebra K ι) (f v)⁻¹, v, by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
          one_apply_eq_self, hsmul]⟩

private lemma graphModule_isSimpleModule (K : Type u) {ι : Type v} [Field K]
    (a₀ a₁ : ι) (hab : a₀ ≠ a₁) (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] :
    @IsSimpleModule (FreeAlgebra K ι) _ (PrimVertex eW →₀ K) _ (graphModule K a₀ a₁ eW) := by
  let _ := graphModule K a₀ a₁ eW
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨⟨⟨Finsupp.single (.inr 0) 1, 0, by simp⟩⟩, fun f hf g ↦ ?_⟩
  obtain ⟨a, v₀, ha⟩ := graphAlgHom_exists_eq_single K a₀ a₁ hab eW f.support.card f hf rfl
  have hsingle : ∀ w : PrimVertex eW, ∃ l : List ι,
      graphAlgHom K a₀ a₁ eW (word K l) (Finsupp.single v₀ (1 : K)) =
        Finsupp.single w (1 : K) := fun w ↦ by
    obtain ⟨l, hl⟩ := stepList_reach hab eW v₀ w
    exact ⟨l, by rw [graphAlgHom_word_single, hl]; rfl⟩
  choose l_of hl_of using hsingle
  refine ⟨(∑ w ∈ g.support, g w • word K (l_of w)) * a, ?_⟩
  change graphAlgHom K a₀ a₁ eW ((∑ w ∈ g.support, g w • word K (l_of w)) * a) f = g
  rw [map_mul, mul_apply_eq_comp, ha, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← Finsupp.sum_single g, Finsupp.sum]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [map_smul, LinearMap.smul_apply, hl_of w, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma graphModule_annihilator_eq_bot (K : Type u) {ι : Type v} [Field K]
    (a₀ a₁ : ι) (eW : ℕ ≃ {w : List ι // w ≠ []}) [DecidableEq ι] :
    @Module.annihilator (FreeAlgebra K ι) (PrimVertex eW →₀ K) _ _
      (graphModule K a₀ a₁ eW) = ⊥ := by
  let _ := graphModule K a₀ a₁ eW
  classical
  rw [Submodule.eq_bot_iff]; intro P hP; by_contra hP0
  let Q : MonoidAlgebra K (FreeMonoid ι) := equivMonoidAlgebraFreeMonoid P
  have hQ0 : Q.coeff ≠ 0 := fun h0 ↦ hP0 <|
    (equivMonoidAlgebraFreeMonoid (R := K) (X := ι)).injective
      ((MonoidAlgebra.coeff_eq_zero.mp h0).trans (map_zero _).symm)
  obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_max_image Q.coeff.support (fun u ↦ u.toList.length)
    (Finsupp.support_nonempty_iff.mpr hQ0)
  have hP_eq : P = ∑ u ∈ Q.coeff.support, Q.coeff u • word K u.toList := by
    have hQ_sum : Q = ∑ u ∈ Q.coeff.support, MonoidAlgebra.single u (Q.coeff u) :=
      (MonoidAlgebra.sum_coeff_single Q).symm
    have hP_symm : P = (equivMonoidAlgebraFreeMonoid (R := K) (X := ι)).symm Q :=
      ((equivMonoidAlgebraFreeMonoid (R := K) (X := ι)).symm_apply_apply P).symm
    conv_lhs => rw [hP_symm, hQ_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change (MonoidAlgebra.lift K (FreeAlgebra K ι) (FreeMonoid ι)
      (FreeMonoid.lift (FreeAlgebra.ι K))) (MonoidAlgebra.single u (Q.coeff u)) =
      Q.coeff u • word K u.toList
    rw [MonoidAlgebra.lift_single, FreeMonoid.lift_apply]; rfl
  by_cases hlen : u₀.toList.length = 0
  · let m₀ : PrimVertex eW →₀ K := Finsupp.single (.inr 0) 1
    have hm₀ : graphAlgHom K a₀ a₁ eW P m₀ = 0 := Module.mem_annihilator.mp hP m₀
    have hcoeff : (graphAlgHom K a₀ a₁ eW P m₀) (.inr 0) = Q.coeff u₀ := by
      rw [hP_eq, map_sum, LinearMap.sum_apply, sum_apply]
      have hterm : ∀ u ∈ Q.coeff.support,
          (graphAlgHom K a₀ a₁ eW (Q.coeff u • word K u.toList) m₀) (.inr 0) =
            if u = u₀ then Q.coeff u else 0 := fun u hu ↦ by
        have hu_nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlen ▸ hmax u hu))
        have hu_eq : u = u₀ := FreeMonoid.toListEquiv.injective
          (hu_nil.trans (List.eq_nil_of_length_eq_zero hlen).symm)
        rw [map_smul, LinearMap.smul_apply, smul_apply, hu_nil, word_nil, map_one,
          one_apply_eq_self]
        simp [m₀, hu_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hu₀]
    exact (Finsupp.mem_support_iff.mp hu₀) (by rw [hm₀] at hcoeff; exact hcoeff.symm)
  · have hne : u₀.toList ≠ [] := fun h ↦ hlen (by simp [h])
    let r : ℕ := eW.symm ⟨u₀.toList, hne⟩
    have hr_val : (eW r).val = u₀.toList :=
      congrArg Subtype.val (eW.apply_symm_apply ⟨u₀.toList, hne⟩)
    let m₀ : PrimVertex eW →₀ K := Finsupp.single (.inl ⟨r, Fin.last _⟩) 1
    have hm₀ : graphAlgHom K a₀ a₁ eW P m₀ = 0 := Module.mem_annihilator.mp hP m₀
    have hcoeff : (graphAlgHom K a₀ a₁ eW P m₀) (.inl ⟨r, 0⟩) = Q.coeff u₀ := by
      rw [hP_eq, map_sum, LinearMap.sum_apply, sum_apply]
      have hterm : ∀ u ∈ Q.coeff.support,
          (graphAlgHom K a₀ a₁ eW (Q.coeff u • word K u.toList) m₀) (.inl ⟨r, 0⟩) =
            if u = u₀ then Q.coeff u else 0 := fun u hu ↦ by
        rw [map_smul, LinearMap.smul_apply, smul_apply, graphAlgHom_word_single]
        by_cases hu_eq : u = u₀
        · subst hu_eq
          have hword : stepList a₀ a₁ eW u.toList (.inl ⟨r, Fin.last _⟩) =
              some (.inl ⟨r, 0⟩) := by
            rw [← hr_val]
            simpa [Fin.last] using stepList_take_word a₀ a₁ eW r (eW r).val.length le_rfl
          simp [hword]
        · cases hstep : stepList a₀ a₁ eW u.toList (.inl ⟨r, Fin.last _⟩) with
          | none => simp [hu_eq]
          | some z =>
            by_cases hz : z = .inl ⟨r, 0⟩
            · exfalso
              have hle : u.toList.length ≤ (Fin.last (eW r).val.length).val := by
                simpa [Fin.last, hr_val] using hmax u hu
              obtain ⟨hz_eq, hget⟩ := stepList_inl_le a₀ a₁ eW hle hstep
              have hval := congrArg (vertexHeight (eW := eW)) (hz_eq.symm.trans hz)
              dsimp [vertexHeight, Fin.last] at hval
              have hlen_eq : u.toList.length = (eW r).val.length := by omega
              exact hu_eq (FreeMonoid.toListEquiv.injective
                ((List.ext_getElem hlen_eq fun i hi₁ _ ↦ by
                  rw [hget i hi₁]; simp [Fin.last, hlen_eq]).trans hr_val))
            · simp [hz, hu_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hu₀]
    exact (Finsupp.mem_support_iff.mp hu₀) (by rw [hm₀] at hcoeff; exact hcoeff.symm)

end ModuleConstruction

section PublicTheorems

private lemma isLeftPrimitive_bot_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B)
    (h : (⊥ : TwoSidedIdeal B).IsLeftPrimitive) :
    (⊥ : TwoSidedIdeal A).IsLeftPrimitive := by
  have hc : (⊥ : TwoSidedIdeal B).comap e.toRingHom.toNonUnitalRingHom = ⊥ := by
    ext x; rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot]
    exact ⟨fun hx ↦ e.injective (hx.trans (map_zero e).symm), fun hx ↦ hx ▸ map_zero e⟩
  exact hc ▸ TwoSidedIdeal.comap_isLeftPrimitive_of_surjective
    e.toRingHom.toNonUnitalRingHom e.surjective h

/-- **Existence of a faithful simple module over a free algebra**: for any field `K : Type u`
and any countable nontrivial index type `ι : Type v`, `FreeAlgebra K ι` admits a simple left
module `M : Type u` with trivial annihilator. -/
theorem exists_isSimpleModule_annihilator_bot {K : Type u} {ι : Type v}
    [Field K] [Countable ι] [Nontrivial ι] :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module (FreeAlgebra K ι) M),
      IsSimpleModule (FreeAlgebra K ι) M ∧ Module.annihilator (FreeAlgebra K ι) M = ⊥ := by
  classical
  obtain ⟨a₀, a₁, hab⟩ := exists_pair_ne ι
  have hinf : Infinite {w : List ι // w ≠ []} := Infinite.of_injective
    (fun n : ℕ ↦ (⟨List.replicate (n + 1) a₀, by simp [List.replicate_succ]⟩ :
      {w : List ι // w ≠ []}))
    fun m n hmn ↦ by
      have hlen := congrArg (fun x : {w : List ι // w ≠ []} ↦ x.val.length) hmn
      simp only [List.length_replicate, Nat.add_right_cancel_iff] at hlen; exact hlen
  obtain ⟨eW⟩ := nonempty_equiv_of_countable (α := ℕ) (β := {w : List ι // w ≠ []})
  exact ⟨PrimVertex eW →₀ K, inferInstance, graphModule K a₀ a₁ eW,
    graphModule_isSimpleModule K a₀ a₁ hab eW, graphModule_annihilator_eq_bot K a₀ a₁ eW⟩

/-- **Left primitivity of free algebras (two-sided ideal form)**: over any field `K` and any
countable nontrivial alphabet `ι`, the zero two-sided ideal of `FreeAlgebra K ι` is left
primitive. -/
theorem isLeftPrimitive_bot {K : Type u} {ι : Type v}
    [Field K] [Countable ι] [Nontrivial ι] :
    (⊥ : TwoSidedIdeal (FreeAlgebra K ι)).IsLeftPrimitive := by
  obtain ⟨M, instG, instM, hsimple, hann⟩ :=
    exists_isSimpleModule_annihilator_bot (K := K) (ι := ι)
  rw [TwoSidedIdeal.isLeftPrimitive_iff_asIdeal_isPrimitive, TwoSidedIdeal.bot_asIdeal, ← hann]
  exact @Ideal.isPrimitive_annihilator (FreeAlgebra K ι) _ M instG instM hsimple

/-- **Primitivity of free algebras (unital ideal form)**: over any field `K` and any countable
nontrivial alphabet `ι`, the zero ideal `(⊥ : Ideal (FreeAlgebra K ι))` is primitive. -/
theorem isPrimitive_bot {K : Type u} {ι : Type v}
    [Field K] [Countable ι] [Nontrivial ι] :
    (⊥ : Ideal (FreeAlgebra K ι)).IsPrimitive := by
  rw [← TwoSidedIdeal.bot_asIdeal, ← TwoSidedIdeal.isLeftPrimitive_iff_asIdeal_isPrimitive]
  exact isLeftPrimitive_bot

/-- **Right primitivity of free algebras**: over any field `K` and any countable nontrivial
alphabet `ι`, the zero two-sided ideal of `FreeAlgebra K ι` is right primitive, proved via the
canonical word-reversal anti-automorphism `FreeAlgebra K ι ≃+* (FreeAlgebra K ι)ᵐᵒᵖ`. -/
theorem isRightPrimitive_bot {K : Type u} {ι : Type v}
    [Field K] [Countable ι] [Nontrivial ι] :
    (⊥ : TwoSidedIdeal (FreeAlgebra K ι)).IsRightPrimitive := by
  let revFwd : FreeAlgebra K ι →ₐ[K] (FreeAlgebra K ι)ᵐᵒᵖ :=
    FreeAlgebra.lift K fun x ↦ MulOpposite.op (FreeAlgebra.ι K x)
  have hid : ∀ z : FreeAlgebra K ι, (revFwd (revFwd z).unop).unop = z := fun z ↦ by
    induction z with
    | grade0 r =>
      have hr : (revFwd (algebraMap K (FreeAlgebra K ι) r)).unop =
          algebraMap K (FreeAlgebra K ι) r := by rw [AlgHom.commutes]; rfl
      change (revFwd (revFwd (algebraMap K (FreeAlgebra K ι) r)).unop).unop = algebraMap K _ r
      rw [hr, hr]
    | grade1 i => simp [revFwd]
    | mul a b ha hb =>
      rw [map_mul, MulOpposite.unop_mul]
      change (revFwd ((revFwd b).unop * (revFwd a).unop)).unop = a * b
      rw [map_mul, MulOpposite.unop_mul, ha, hb]
    | add a b ha hb =>
      rw [map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add, ha, hb]
  let revEquiv : (FreeAlgebra K ι)ᵐᵒᵖ ≃+* FreeAlgebra K ι :=
    { toFun := fun y ↦ (revFwd y.unop).unop, invFun := fun x ↦ MulOpposite.op (revFwd x).unop,
      left_inv := fun y ↦ by dsimp only; rw [hid y.unop, MulOpposite.op_unop],
      right_inv := fun x ↦ by dsimp only; exact hid x,
      map_mul' := fun _ _ ↦ by simp only [MulOpposite.unop_mul, map_mul],
      map_add' := fun _ _ ↦ by simp }
  rw [TwoSidedIdeal.isRightPrimitive_iff,
    show (⊥ : TwoSidedIdeal (FreeAlgebra K ι)).op = ⊥ from by
      ext y; simp]
  exact isLeftPrimitive_bot_of_ringEquiv revEquiv isLeftPrimitive_bot

/-- **Empty-alphabet boundary case**: over any field `K` and empty alphabet `ι`,
`FreeAlgebra K ι` is isomorphic to `K`, so
`(⊥ : TwoSidedIdeal (FreeAlgebra K ι)).IsLeftPrimitive`. -/
theorem isLeftPrimitive_bot_of_isEmpty {K : Type u} {ι : Type v} [Field K] [IsEmpty ι] :
    (⊥ : TwoSidedIdeal (FreeAlgebra K ι)).IsLeftPrimitive := by
  let e : FreeAlgebra K ι ≃ₐ[K] K := AlgEquiv.ofAlgHom (FreeAlgebra.lift K isEmptyElim)
    (Algebra.ofId K (FreeAlgebra K ι)) (AlgHom.ext fun _ ↦ by simp)
    (FreeAlgebra.hom_ext (funext fun i ↦ isEmptyElim i))
  have hbotK : (⊥ : TwoSidedIdeal K).IsLeftPrimitive := by
    rw [TwoSidedIdeal.isLeftPrimitive_iff_asIdeal_isPrimitive, TwoSidedIdeal.bot_asIdeal,
      Ideal.isPrimitive_iff_isMaximal]
    exact Ideal.bot_isMaximal
  exact isLeftPrimitive_bot_of_ringEquiv e.toRingEquiv hbotK

/-- **Singleton-alphabet non-primitivity**: over any field `K` and any singleton alphabet
`[Unique ι]`, `FreeAlgebra K ι` is isomorphic to the polynomial ring `K[X]` and hence is not
left primitive (`¬ (⊥ : TwoSidedIdeal (FreeAlgebra K ι)).IsLeftPrimitive`). -/
theorem not_isLeftPrimitive_bot_of_unique {K : Type u} {ι : Type v} [Field K] [Unique ι] :
    ¬ (⊥ : TwoSidedIdeal (FreeAlgebra K ι)).IsLeftPrimitive := by
  intro hprim
  let e : FreeAlgebra K ι ≃ₐ[K] Polynomial K :=
    AlgEquiv.ofAlgHom (FreeAlgebra.lift K fun _ ↦ Polynomial.X)
      (Polynomial.aeval (FreeAlgebra.ι K default)) (Polynomial.algHom_ext (by simp))
      (FreeAlgebra.hom_ext (funext fun x ↦ by simp [Subsingleton.elim x default]))
  have hprimP := isLeftPrimitive_bot_of_ringEquiv e.symm.toRingEquiv hprim
  rw [TwoSidedIdeal.isLeftPrimitive_iff_asIdeal_isPrimitive, TwoSidedIdeal.bot_asIdeal,
    Ideal.isPrimitive_iff_isMaximal] at hprimP
  have hne : (Polynomial.X : Polynomial K) ∉ (⊥ : Ideal (Polynomial K)) := by
    rw [Submodule.mem_bot]; exact Polynomial.X_ne_zero
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
    ((Ideal.isMaximal_iff.mp hprimP).2 _ Polynomial.X bot_le hne (Ideal.subset_span rfl))
  have hev := congrArg (Polynomial.eval 0) hq; simp at hev

/-- **Countable-rank bound**: for any commutative semiring `R` and any countable index type `ι`,
the `R`-rank of `FreeAlgebra R ι` is at most `Cardinal.aleph0`. -/
theorem rank_le_aleph0_of_countable {R : Type u} {ι : Type v}
    [CommSemiring R] [Countable ι] :
    Module.rank R (FreeAlgebra R ι) ≤ Cardinal.aleph0 := by
  cases subsingleton_or_nontrivial R with
  | inl _ => rw [rank_subsingleton]; exact Cardinal.one_le_aleph0
  | inr _ =>
    have hrank : Cardinal.lift.{v, max u v} (Module.rank R (FreeAlgebra R ι)) =
        Cardinal.lift.{max u v, v} (Cardinal.mk (FreeMonoid ι)) :=
      (FreeAlgebra.basisFreeMonoid R ι).mk_eq_rank.symm
    have hle : Cardinal.lift.{v, max u v} (Module.rank R (FreeAlgebra R ι)) ≤
        Cardinal.lift.{v, max u v} Cardinal.aleph0 := by
      rw [hrank, Cardinal.lift_aleph0, Cardinal.mk_congr FreeMonoid.toListEquiv]
      exact (Cardinal.lift_le.mpr Cardinal.mk_le_aleph0).trans_eq Cardinal.lift_aleph0
    exact Cardinal.lift_le.mp hle

end PublicTheorems

end FreeAlgebra
