/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Algebra.BigOperators.Fin

/-!
# Generalized `m`-Dyck Paths

Foundational combinatorial theory of generalized `m`-Dyck lattice paths (`GenDyckPath m s j l`)
of length `s` from starting height `j` to ending height `l`, taking rise steps `(+1)` and fall
steps `(-m)` while keeping all intermediate prefix heights non-negative.

## Main declarations

- `Combinatorics.GenDyckStep`, `Combinatorics.stepDelta`, `Combinatorics.stepDelta_rise`,
  `Combinatorics.stepDelta_fall`: two-element step alphabet `.rise` / `.fall` and signed height
  displacements `+1` and `-m`.
- `Combinatorics.GenDyckPath`, `Combinatorics.GenDyckPath.prefixSum`,
  `Combinatorics.GenDyckPath.height`, `Combinatorics.GenDyckPath.intCast_height`,
  `Combinatorics.GenDyckPath.height_succ`, `Combinatorics.GenDyckPath.height_succ_rise`,
  `Combinatorics.GenDyckPath.height_succ_fall`, `Combinatorics.GenDyckPath.le_height_of_step_fall`:
  path structure, decidable equality, finiteness, and exact height-profile API.
- `Combinatorics.GenDyckPath.empty`, `Combinatorics.GenDyckPath.singleRise`,
  `Combinatorics.GenDyckPath.singleFall`, `Combinatorics.GenDyckPath.cast`,
  `Combinatorics.GenDyckPath.append`, `Combinatorics.GenDyckPath.take`,
  `Combinatorics.GenDyckPath.drop`, `Combinatorics.GenDyckPath.repeatRise`,
  `Combinatorics.GenDyckPath.repeatFall`, `Combinatorics.GenDyckPath.shiftUp`,
  `Combinatorics.GenDyckPath.shiftDown`, `Combinatorics.GenDyckPath.append_injective_left`,
  `Combinatorics.GenDyckPath.append_injective_right`: structural path constructors and combinators.
- `Combinatorics.GenDyckPath.riseCount`, `Combinatorics.GenDyckPath.fallCount`,
  `Combinatorics.GenDyckPath.riseCount_add_fallCount`,
  `Combinatorics.GenDyckPath.intCast_riseCount_sub_mul_fallCount`,
  `Combinatorics.GenDyckPath.mul_add_one_fallCount_eq`,
  `Combinatorics.GenDyckPath.fallCount_le_div`: step-count balance identities and divisibility
  bounds.
- `Combinatorics.GenDyckPath.IsHeightBounded`, `Combinatorics.GenDyckPath.IsDescentBounded`,
  `Combinatorics.genDyckFinset`, `Combinatorics.mem_genDyckFinset_iff`,
  `Combinatorics.genDyckFinset_none_none`, `Combinatorics.card_genDyckFinset_mono_height`,
  `Combinatorics.card_genDyckFinset_mono_descent`, `Combinatorics.card_genDyckFinset_le_of_injOn`:
  height-bounded and descent-bounded path predicates and canonical finite sets.

## References

* Adam Sanitt, John Talbot, *The density Tur\'an problem for hypergraphs*, arXiv:2108.13709
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Combinatorics

/-! ### Elementary generalized `m`-Dyck steps -/

/-- Elementary lattice steps for generalized `m`-Dyck paths: `.rise` (`(1, 1)`) and
`.fall` (`(1, -m)`). -/
inductive GenDyckStep : Type
  | rise : GenDyckStep
  | fall : GenDyckStep
  deriving DecidableEq, Repr

namespace GenDyckStep

/-- `Fintype` instance for `GenDyckStep`. -/
instance instFintype : Fintype GenDyckStep where
  elems := ⟨[GenDyckStep.rise, GenDyckStep.fall], by decide⟩
  complete s := by cases s <;> simp

/-- Cardinality of `GenDyckStep` is `2`. -/
@[simp] theorem card_eq_two : Fintype.card GenDyckStep = 2 := rfl

end GenDyckStep

/-- Signed height change of a generalized `m`-Dyck step: `+1` for `.rise` and `-m` for
`.fall`. -/
def stepDelta (m : ℕ) : GenDyckStep → ℤ
  | .rise => 1
  | .fall => -(m : ℤ)

/-- Definitional unfolding lemma for `stepDelta`. -/
theorem stepDelta_def (m : ℕ) (s : GenDyckStep) :
    stepDelta m s = match s with | .rise => 1 | .fall => -(m : ℤ) := rfl

@[simp, grind =] theorem stepDelta_rise (m : ℕ) : stepDelta m .rise = 1 := rfl

@[simp, grind =] theorem stepDelta_fall (m : ℕ) : stepDelta m .fall = -(m : ℤ) := rfl

/-! ### Generalized `m`-Dyck paths and height profiles -/

/-- A **generalized `m`-Dyck path** of length `s` from height `j` to height `l`, taking steps in
`{.rise, .fall}` with height changes `+1` and `-m` and keeping all prefix heights non-negative. -/
@[ext]
structure GenDyckPath (m s j l : ℕ) where
  /-- Sequence of `s` elementary lattice steps. -/
  steps : Fin s → GenDyckStep
  /-- Every prefix height up to `s` remains non-negative. -/
  prefix_nonneg :
    ∀ k ≤ s, 0 ≤ (j : ℤ) + ∑ i : Fin s, if (i : ℕ) < k then stepDelta m (steps i) else 0
  /-- The net displacement carries starting height `j` to ending height `l`. -/
  final_eq : (j : ℤ) + ∑ i : Fin s, stepDelta m (steps i) = (l : ℤ)

namespace GenDyckPath

variable {m s s₁ s₂ s₃ j j₁ j₂ j₃ k l l₁ l₂ l₃ : ℕ}

/-- Two `GenDyckPath`s with identical step sequences are equal. -/
theorem steps_injective : Function.Injective (@steps m s j l) :=
  fun _ _ h ↦ by ext i; exact congrFun h i

/-- Decidable equality on `GenDyckPath`, reduced to extensionality on `steps`. -/
instance instDecidableEq : DecidableEq (GenDyckPath m s j l) := fun p q ↦
  decidable_of_iff (p.steps = q.steps) GenDyckPath.ext_iff.symm

/-- `Fintype` instance for `GenDyckPath m s j l` via embedding into `Fin s → GenDyckStep`. -/
instance instFintype : Fintype (GenDyckPath m s j l) :=
  Fintype.ofEquiv
    { f : Fin s → GenDyckStep //
      (∀ k : Fin (s + 1),
        0 ≤ (j : ℤ) + ∑ i : Fin s, if (i : ℕ) < k.val then stepDelta m (f i) else 0) ∧
      (j : ℤ) + ∑ i : Fin s, stepDelta m (f i) = (l : ℤ) }
    { toFun f :=
        { steps := f.val
          prefix_nonneg k hk := f.property.1 ⟨k, Nat.lt_succ_of_le hk⟩
          final_eq := f.property.2 }
      invFun p :=
        ⟨p.steps, ⟨fun k ↦ p.prefix_nonneg k.val (Nat.lt_succ_iff.mp k.isLt), p.final_eq⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }

private theorem sum_prefix_eq_total {α : Type*} [AddCommMonoid α] (f : Fin s → α) {k : ℕ}
    (hk : s ≤ k) :
    (∑ i : Fin s, if (i : ℕ) < k then f i else 0) = ∑ i : Fin s, f i :=
  Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le i.isLt hk) h

private theorem sum_ite_lt_succ {α : Type*} [AddCommMonoid α] {k : ℕ} (hk : k < s)
    (f : Fin s → α) :
    (∑ i : Fin s, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin s, if (i : ℕ) < k then f i else 0) + f ⟨k, hk⟩ := by
  have hsplit : (∑ i : Fin s, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin s, if (i : ℕ) < k then f i else 0) +
        ∑ i : Fin s, if i = ⟨k, hk⟩ then f i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (i : ℕ) k with hlt | heq | hgt
    · simp [hlt, Nat.lt_succ_of_lt hlt, Fin.ext_iff, Nat.ne_of_lt hlt]
    · simp [heq, Fin.ext_iff]
    · simp [show ¬(i : ℕ) < k by omega, show ¬(i : ℕ) < k + 1 by omega, Fin.ext_iff,
        Nat.ne_of_gt hgt]
  rw [hsplit, Finset.sum_ite_eq']
  simp

/-- Signed prefix sum of step displacements over the first `k` steps of `p`. -/
def prefixSum (p : GenDyckPath m s j l) (k : ℕ) : ℤ :=
  ∑ i : Fin s, if (i : ℕ) < k then stepDelta m (p.steps i) else 0

/-- Definitional unfolding lemma for `GenDyckPath.prefixSum`. -/
theorem prefixSum_def (p : GenDyckPath m s j l) (k : ℕ) :
    p.prefixSum k = ∑ i : Fin s, if (i : ℕ) < k then stepDelta m (p.steps i) else 0 :=
  rfl

@[simp, grind =] theorem prefixSum_zero (p : GenDyckPath m s j l) : p.prefixSum 0 = 0 := by
  simp [prefixSum_def]

/-- For `k ≥ s`, `p.prefixSum k` equals the full sum of step displacements. -/
theorem prefixSum_eq_of_ge (p : GenDyckPath m s j l) {k : ℕ} (hk : s ≤ k) :
    p.prefixSum k = ∑ i : Fin s, stepDelta m (p.steps i) :=
  sum_prefix_eq_total (fun i ↦ stepDelta m (p.steps i)) hk

@[simp, grind =] theorem prefixSum_self (p : GenDyckPath m s j l) :
    p.prefixSum s = (l : ℤ) - (j : ℤ) := by
  rw [p.prefixSum_eq_of_ge le_rfl]
  have h := p.final_eq
  omega

/-- The shifted prefix sum `(j : ℤ) + p.prefixSum k` is non-negative for every `k : ℕ`. -/
theorem zero_le_add_prefixSum (p : GenDyckPath m s j l) (k : ℕ) :
    0 ≤ (j : ℤ) + p.prefixSum k := by
  by_cases hk : k ≤ s
  · exact p.prefix_nonneg k hk
  · rw [p.prefixSum_eq_of_ge (le_of_not_ge hk), p.final_eq]
    exact Int.natCast_nonneg l

/-- One-step recurrence for `GenDyckPath.prefixSum` at `k < s`. -/
theorem prefixSum_succ (p : GenDyckPath m s j l) {k : ℕ} (hk : k < s) :
    p.prefixSum (k + 1) = p.prefixSum k + stepDelta m (p.steps ⟨k, hk⟩) :=
  sum_ite_lt_succ hk (fun i ↦ stepDelta m (p.steps i))

/-- Height of `p` after `k` steps (`l` for `k ≥ s`). -/
def height (p : GenDyckPath m s j l) (k : ℕ) : ℕ :=
  ((j : ℤ) + p.prefixSum k).toNat

/-- Definitional unfolding lemma for `GenDyckPath.height`. -/
theorem height_def (p : GenDyckPath m s j l) (k : ℕ) :
    p.height k = ((j : ℤ) + p.prefixSum k).toNat := rfl

/-- Exact `ℤ`-cast of `p.height k` for every `k : ℕ`. -/
theorem intCast_height (p : GenDyckPath m s j l) (k : ℕ) :
    (p.height k : ℤ) = (j : ℤ) + p.prefixSum k := by
  rw [height_def, Int.toNat_of_nonneg (p.zero_le_add_prefixSum k)]

@[simp, grind =] theorem height_zero (p : GenDyckPath m s j l) : p.height 0 = j := by
  simp [height_def]

/-- For `k ≥ s`, `p.height k` equals the ending height `l`. -/
theorem height_eq_of_le (p : GenDyckPath m s j l) {k : ℕ} (hk : s ≤ k) : p.height k = l := by
  suffices (p.height k : ℤ) = (l : ℤ) by exact_mod_cast this
  rw [p.intCast_height, p.prefixSum_eq_of_ge hk, p.final_eq]

@[simp, grind =] theorem height_self (p : GenDyckPath m s j l) : p.height s = l :=
  p.height_eq_of_le le_rfl

/-- One-step height transition cast to `ℤ` for `k < s`. -/
theorem height_succ (p : GenDyckPath m s j l) {k : ℕ} (hk : k < s) :
    (p.height (k + 1) : ℤ) = (p.height k : ℤ) + stepDelta m (p.steps ⟨k, hk⟩) := by
  rw [intCast_height, intCast_height, prefixSum_succ p hk, add_assoc]

/-- Stepping `.rise` at index `k < s` increases height by `1`. -/
theorem height_succ_rise (p : GenDyckPath m s j l) {k : ℕ} (hk : k < s)
    (hstep : p.steps ⟨k, hk⟩ = .rise) :
    p.height (k + 1) = p.height k + 1 := by
  have h := p.height_succ hk
  rw [hstep, stepDelta_rise] at h
  omega

/-- Stepping `.fall` at index `k < s` lowers height by `m`. -/
theorem height_succ_fall (p : GenDyckPath m s j l) {k : ℕ} (hk : k < s)
    (hstep : p.steps ⟨k, hk⟩ = .fall) :
    p.height (k + 1) = p.height k - m := by
  have h := p.height_succ hk
  rw [hstep, stepDelta_fall] at h
  omega

/-- Any `.fall` step at index `k < s` requires current height `p.height k ≥ m`. -/
theorem le_height_of_step_fall (p : GenDyckPath m s j l) {k : ℕ} (hk : k < s)
    (hstep : p.steps ⟨k, hk⟩ = .fall) :
    m ≤ p.height k := by
  have h := p.height_succ hk
  rw [hstep, stepDelta_fall] at h
  omega

/-! ### Constructors and combinators -/

/-- The unique generalized `m`-Dyck path of length `0` at height `j`. -/
def empty (m j : ℕ) : GenDyckPath m 0 j j where
  steps := Fin.elim0
  prefix_nonneg _ _ := by simp
  final_eq := by simp

@[simp] theorem height_empty (m j k : ℕ) : (empty m j).height k = j := by
  simp [height_def, prefixSum_def]

/-- Single `.rise` step from height `j` to height `j + 1`. -/
def singleRise (m j : ℕ) : GenDyckPath m 1 j (j + 1) where
  steps _ := .rise
  prefix_nonneg k _ := by
    cases k with
    | zero => simp
    | succ r => simp; omega
  final_eq := by simp

@[simp] theorem steps_singleRise (m j : ℕ) (i : Fin 1) : (singleRise m j).steps i = .rise := rfl

@[simp] theorem height_singleRise_succ (m j k : ℕ) :
    (singleRise m j).height (k + 1) = j + 1 :=
  (singleRise m j).height_eq_of_le (Nat.succ_pos k)

/-- Single `.fall` step from height `j` to height `j - m`, assuming `m ≤ j`. -/
def singleFall (m j : ℕ) (hj : m ≤ j) : GenDyckPath m 1 j (j - m) where
  steps _ := .fall
  prefix_nonneg k _ := by
    cases k with
    | zero => simp
    | succ r => simp; omega
  final_eq := by simp; omega

@[simp] theorem steps_singleFall (m j : ℕ) (hj : m ≤ j) (i : Fin 1) :
    (singleFall m j hj).steps i = .fall := rfl

@[simp] theorem height_singleFall_succ (m j : ℕ) (hj : m ≤ j) (k : ℕ) :
    (singleFall m j hj).height (k + 1) = j - m :=
  (singleFall m j hj).height_eq_of_le (Nat.succ_pos k)

/-- Transport a `GenDyckPath` along equalities of length and endpoint heights. -/
def cast (hs : s₁ = s₂) (hj : j₁ = j₂) (hl : l₁ = l₂) (p : GenDyckPath m s₁ j₁ l₁) :
    GenDyckPath m s₂ j₂ l₂ where
  steps i := p.steps (i.cast hs.symm)
  prefix_nonneg k hk := by subst hs hj hl; exact p.prefix_nonneg k hk
  final_eq := by subst hs hj hl; exact p.final_eq

@[simp] theorem steps_cast (hs : s₁ = s₂) (hj : j₁ = j₂) (hl : l₁ = l₂)
    (p : GenDyckPath m s₁ j₁ l₁) (i : Fin s₂) :
    (p.cast hs hj hl).steps i = p.steps (i.cast hs.symm) := rfl

@[simp] theorem cast_rfl (p : GenDyckPath m s j l) : p.cast rfl rfl rfl = p := by
  ext i; rfl

@[simp] theorem cast_cast (hs₁ : s₁ = s₂) (hs₂ : s₂ = s₃) (hj₁ : j₁ = j₂) (hj₂ : j₂ = j₃)
    (hl₁ : l₁ = l₂) (hl₂ : l₂ = l₃) (p : GenDyckPath m s₁ j₁ l₁) :
    (p.cast hs₁ hj₁ hl₁).cast hs₂ hj₂ hl₂ =
      p.cast (hs₁.trans hs₂) (hj₁.trans hj₂) (hl₁.trans hl₂) := by
  subst hs₁ hs₂ hj₁ hj₂ hl₁ hl₂; rfl

@[simp] theorem height_cast (hs : s₁ = s₂) (hj : j₁ = j₂) (hl : l₁ = l₂)
    (p : GenDyckPath m s₁ j₁ l₁) (r : ℕ) :
    (p.cast hs hj hl).height r = p.height r := by
  subst hs hj hl; rfl

/-- Concatenation of two matching `GenDyckPath`s (`j → k` followed by `k → l`). -/
def append (p : GenDyckPath m s₁ j k) (q : GenDyckPath m s₂ k l) :
    GenDyckPath m (s₁ + s₂) j l where
  steps := Fin.addCases p.steps q.steps
  prefix_nonneg r _ := by
    rw [Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.addCases_left, Fin.addCases_right]
    by_cases hr : r ≤ s₁
    · have hq : (∑ b : Fin s₂, if s₁ + (b : ℕ) < r then stepDelta m (q.steps b) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hq, add_zero]
      exact p.prefix_nonneg r hr
    · have hp : (∑ a : Fin s₁, if (a : ℕ) < r then stepDelta m (p.steps a) else 0) =
          ∑ a : Fin s₁, stepDelta m (p.steps a) :=
        sum_prefix_eq_total (fun a ↦ stepDelta m (p.steps a)) (by omega)
      have hq : (∑ b : Fin s₂, if s₁ + (b : ℕ) < r then stepDelta m (q.steps b) else 0) =
          q.prefixSum (r - s₁) := by
        rw [prefixSum_def]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : (b : ℕ) < r - s₁
        · simp [hb, show s₁ + (b : ℕ) < r by omega]
        · simp [hb, show ¬(s₁ + (b : ℕ) < r) by omega]
      rw [hp, hq, ← add_assoc, p.final_eq]
      exact q.zero_le_add_prefixSum (r - s₁)
  final_eq := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [← add_assoc, p.final_eq, q.final_eq]

@[simp] theorem steps_append_castAdd (p : GenDyckPath m s₁ j k) (q : GenDyckPath m s₂ k l)
    (a : Fin s₁) : (p.append q).steps (Fin.castAdd s₂ a) = p.steps a := by
  simp [append]

@[simp] theorem steps_append_natAdd (p : GenDyckPath m s₁ j k) (q : GenDyckPath m s₂ k l)
    (b : Fin s₂) : (p.append q).steps (Fin.natAdd s₁ b) = q.steps b := by
  simp [append]

/-- On indices `r ≤ s₁`, the height of `p.append q` agrees with `p.height r`. -/
@[simp] theorem height_append_of_le (p : GenDyckPath m s₁ j k) (q : GenDyckPath m s₂ k l)
    {r : ℕ} (hr : r ≤ s₁) : (p.append q).height r = p.height r := by
  suffices ((p.append q).height r : ℤ) = (p.height r : ℤ) by exact_mod_cast this
  rw [intCast_height, intCast_height, prefixSum_def, prefixSum_def, Fin.sum_univ_add]
  have hp : (∑ a : Fin s₁, if ((Fin.castAdd s₂ a : Fin (s₁ + s₂)) : ℕ) < r then
        stepDelta m ((p.append q).steps (Fin.castAdd s₂ a)) else 0) =
      ∑ a : Fin s₁, if (a : ℕ) < r then stepDelta m (p.steps a) else 0 := by simp
  have hq : (∑ b : Fin s₂, if ((Fin.natAdd s₁ b : Fin (s₁ + s₂)) : ℕ) < r then
        stepDelta m ((p.append q).steps (Fin.natAdd s₁ b)) else 0) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp at h; omega
  rw [hp, hq, add_zero]

@[simp] theorem height_append_add (p : GenDyckPath m s₁ j k) (q : GenDyckPath m s₂ k l)
    (r : ℕ) : (p.append q).height (s₁ + r) = q.height r := by
  suffices ((p.append q).height (s₁ + r) : ℤ) = (q.height r : ℤ) by exact_mod_cast this
  rw [intCast_height, intCast_height, prefixSum_def, prefixSum_def, Fin.sum_univ_add]
  have hp : (∑ a : Fin s₁, if ((Fin.castAdd s₂ a : Fin (s₁ + s₂)) : ℕ) < s₁ + r then
        stepDelta m ((p.append q).steps (Fin.castAdd s₂ a)) else 0) =
      ∑ a : Fin s₁, stepDelta m (p.steps a) := by
    simp only [Fin.val_castAdd, steps_append_castAdd]
    exact sum_prefix_eq_total (fun a ↦ stepDelta m (p.steps a)) (Nat.le_add_right s₁ r)
  have hq : (∑ b : Fin s₂, if ((Fin.natAdd s₁ b : Fin (s₁ + s₂)) : ℕ) < s₁ + r then
        stepDelta m ((p.append q).steps (Fin.natAdd s₁ b)) else 0) =
      ∑ b : Fin s₂, if (b : ℕ) < r then stepDelta m (q.steps b) else 0 := by simp
  rw [hp, hq, ← add_assoc, p.final_eq]

/-- Appending a fixed suffix `q` is injective in the prefix `p`. -/
theorem append_injective_left (q : GenDyckPath m s₂ k l) :
    Function.Injective (fun p : GenDyckPath m s₁ j k ↦ p.append q) := fun _ _ h ↦ by
  ext a; simpa using congrArg (fun x ↦ x.steps (Fin.castAdd s₂ a)) h

/-- Appending onto a fixed prefix `p` is injective in the suffix `q`. -/
theorem append_injective_right (p : GenDyckPath m s₁ j k) :
    Function.Injective (fun q : GenDyckPath m s₂ k l ↦ p.append q) := fun _ _ h ↦ by
  ext b; simpa using congrArg (fun x ↦ x.steps (Fin.natAdd s₁ b)) h

private theorem sum_prefix_castLE {r : ℕ} (hk : k ≤ s) (hr : r ≤ k)
    (f : Fin s → ℤ) :
    (∑ i : Fin k, if (i : ℕ) < r then f (Fin.castLE hk i) else 0) =
      ∑ a : Fin s, if (a : ℕ) < r then f a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  exact Finset.sum_bij (fun i _ ↦ Fin.castLE hk i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ ha ↦ Fin.ext (by simpa using congrArg Fin.val ha))
    (fun a ha ↦ ⟨⟨a.val, lt_of_lt_of_le (by simpa using ha) hr⟩, by simpa using ha, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Prefix subpath of length `k ≤ s` from height `j` to `p.height k`. -/
def take (p : GenDyckPath m s j l) (k : ℕ) (hk : k ≤ s) : GenDyckPath m k j (p.height k) where
  steps i := p.steps (Fin.castLE hk i)
  prefix_nonneg r hr := by
    rw [sum_prefix_castLE hk hr (fun a ↦ stepDelta m (p.steps a))]
    exact p.prefix_nonneg r (hr.trans hk)
  final_eq := by
    rw [← sum_prefix_eq_total (fun i ↦ stepDelta m (p.steps (Fin.castLE hk i))) le_rfl,
      sum_prefix_castLE hk le_rfl (fun a ↦ stepDelta m (p.steps a)), ← p.prefixSum_def k,
      p.intCast_height k]

@[simp] theorem steps_take (p : GenDyckPath m s j l) (k : ℕ) (hk : k ≤ s) (i : Fin k) :
    (p.take k hk).steps i = p.steps (Fin.castLE hk i) := rfl

@[simp] theorem height_take (p : GenDyckPath m s j l) (k : ℕ) (hk : k ≤ s) {r : ℕ}
    (hr : r ≤ k) : (p.take k hk).height r = p.height r := by
  suffices ((p.take k hk).height r : ℤ) = (p.height r : ℤ) by exact_mod_cast this
  rw [intCast_height, intCast_height, prefixSum_def, prefixSum_def]
  simp only [steps_take]
  rw [sum_prefix_castLE hk hr (fun a ↦ stepDelta m (p.steps a))]

private theorem sum_prefix_drop {r : ℕ} (hk : k ≤ s) (p : GenDyckPath m s j l) :
    (∑ i : Fin (s - k), if (i : ℕ) < r then stepDelta m (p.steps ⟨k + i.val, by omega⟩) else 0) =
      (j : ℤ) + p.prefixSum (k + r) - (p.height k : ℤ) := by
  have hsplit : p.prefixSum (k + r) = p.prefixSum k +
      ∑ a : Fin s, if k ≤ (a : ℕ) ∧ (a : ℕ) < k + r then stepDelta m (p.steps a) else 0 := by
    simp only [prefixSum_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by
      by_cases h1 : (a : ℕ) < k <;> by_cases h2 : (a : ℕ) < k + r
      · simp [h1, h2]
      · exact False.elim (h2 (Nat.lt_of_lt_of_le h1 (Nat.le_add_right k r)))
      · simp [h1, h2]
      · simp [h1, h2]
  have hbij : (∑ i : Fin (s - k),
        if (i : ℕ) < r then stepDelta m (p.steps ⟨k + i.val, by omega⟩) else 0) =
      ∑ a : Fin s, if k ≤ (a : ℕ) ∧ (a : ℕ) < k + r then stepDelta m (p.steps a) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    exact Finset.sum_bij (fun i _ ↦ ⟨k + i.val, by omega⟩)
      (fun _ hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
      (fun _ _ _ _ ha ↦ Fin.ext (by have hv := congrArg Fin.val ha; dsimp at hv; omega))
      (fun a ha ↦ ⟨⟨a.val - k, by simp only [Finset.mem_filter] at ha; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega,
        Fin.ext (by simp only [Finset.mem_filter] at ha; dsimp; omega)⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, p.intCast_height k, hsplit]
  ring

/-- Suffix subpath of length `s - k` from height `p.height k` to `l`. -/
def drop (p : GenDyckPath m s j l) (k : ℕ) (hk : k ≤ s) : GenDyckPath m (s - k) (p.height k) l where
  steps i := p.steps ⟨k + i.val, by omega⟩
  prefix_nonneg r _ := by
    rw [sum_prefix_drop hk p]
    have hnonneg := p.zero_le_add_prefixSum (k + r)
    omega
  final_eq := by
    rw [← sum_prefix_eq_total _ le_rfl, sum_prefix_drop hk p,
      p.prefixSum_eq_of_ge (by omega), p.final_eq]
    ring

@[simp] theorem steps_drop (p : GenDyckPath m s j l) (k : ℕ) (hk : k ≤ s) (i : Fin (s - k)) :
    (p.drop k hk).steps i = p.steps ⟨k + i.val, by omega⟩ := rfl

@[simp] theorem height_drop (p : GenDyckPath m s j l) (k : ℕ) (hk : k ≤ s) (r : ℕ) :
    (p.drop k hk).height r = p.height (k + r) := by
  suffices ((p.drop k hk).height r : ℤ) = (p.height (k + r) : ℤ) by exact_mod_cast this
  rw [(p.drop k hk).intCast_height r, (p.drop k hk).prefixSum_def r, p.intCast_height (k + r)]
  have hdrop := sum_prefix_drop (r := r) hk p
  have hsum : (∑ i : Fin (s - k),
        if (i : ℕ) < r then stepDelta m ((p.drop k hk).steps i) else 0) =
      ∑ i : Fin (s - k),
        if (i : ℕ) < r then stepDelta m (p.steps ⟨k + i.val, by omega⟩) else 0 := rfl
  rw [hsum, hdrop]
  ring

private theorem sum_ite_lt_const_int (s r : ℕ) (hr : r ≤ s) (c : ℤ) :
    (∑ i : Fin s, if (i : ℕ) < r then c else 0) = (r : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const]
  have hcard : #{i : Fin s | (i : ℕ) < r} = r := by
    rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i ↦ if i < r then (1 : ℕ) else 0),
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      show (Finset.range s).filter (· < r) = Finset.range r from by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      Finset.card_range]
  rw [hcard, nsmul_eq_mul]

/-- Path of `r` consecutive `.rise` steps from height `j` to `j + r`. -/
def repeatRise (m j r : ℕ) : GenDyckPath m r j (j + r) where
  steps _ := .rise
  prefix_nonneg k hk := by
    simp only [stepDelta_rise, sum_ite_lt_const_int r k hk 1, mul_one]
    omega
  final_eq := by
    simp only [stepDelta_rise, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    omega

@[simp] theorem steps_repeatRise (m j r : ℕ) (i : Fin r) :
    (repeatRise m j r).steps i = .rise := rfl

@[simp] theorem height_repeatRise (m j r : ℕ) {k : ℕ} (hk : k ≤ r) :
    (repeatRise m j r).height k = j + k := by
  suffices ((repeatRise m j r).height k : ℤ) = ((j + k : ℕ) : ℤ) by exact_mod_cast this
  rw [intCast_height, prefixSum_def]
  have hsteps : (∑ i : Fin r, if (i : ℕ) < k then stepDelta m ((repeatRise m j r).steps i) else 0) =
      ∑ i : Fin r, if (i : ℕ) < k then (1 : ℤ) else 0 := rfl
  rw [hsteps, sum_ite_lt_const_int r k hk 1, mul_one, Nat.cast_add]

/-- Path of `r` consecutive `.fall` steps from height `j` to `j - r * m`, assuming `r * m ≤ j`. -/
def repeatFall (m j r : ℕ) (h : r * m ≤ j) : GenDyckPath m r j (j - r * m) where
  steps _ := .fall
  prefix_nonneg k hk := by
    simp only [stepDelta_fall, sum_ite_lt_const_int r k hk (-(m : ℤ)), mul_neg, ← Nat.cast_mul]
    have hkm : k * m ≤ j := (Nat.mul_le_mul_right m hk).trans h
    omega
  final_eq := by
    simp only [stepDelta_fall, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_neg, ← Nat.cast_mul]
    omega

@[simp] theorem steps_repeatFall (m j r : ℕ) (h : r * m ≤ j) (i : Fin r) :
    (repeatFall m j r h).steps i = .fall := rfl

@[simp] theorem height_repeatFall (m j r : ℕ) (h : r * m ≤ j) {k : ℕ} (hk : k ≤ r) :
    (repeatFall m j r h).height k = j - k * m := by
  suffices ((repeatFall m j r h).height k : ℤ) = ((j - k * m : ℕ) : ℤ) by exact_mod_cast this
  rw [intCast_height, prefixSum_def]
  have hsteps : (∑ i : Fin r, if (i : ℕ) < k then
        stepDelta m ((repeatFall m j r h).steps i) else 0) =
      ∑ i : Fin r, if (i : ℕ) < k then -(m : ℤ) else 0 := rfl
  rw [hsteps, sum_ite_lt_const_int r k hk (-(m : ℤ)), mul_neg, ← Nat.cast_mul]
  have hkm : k * m ≤ j := (Nat.mul_le_mul_right m hk).trans h
  omega

/-- Vertically shift a `GenDyckPath` upward by `c`. -/
def shiftUp (p : GenDyckPath m s j l) (c : ℕ) : GenDyckPath m s (j + c) (l + c) where
  steps := p.steps
  prefix_nonneg k hk := by
    have h := p.prefix_nonneg k hk
    omega
  final_eq := by
    have h := p.final_eq
    omega

@[simp] theorem steps_shiftUp (p : GenDyckPath m s j l) (c : ℕ) (i : Fin s) :
    (p.shiftUp c).steps i = p.steps i := rfl

@[simp] theorem height_shiftUp (p : GenDyckPath m s j l) (c r : ℕ) :
    (p.shiftUp c).height r = p.height r + c := by
  suffices ((p.shiftUp c).height r : ℤ) = ((p.height r + c : ℕ) : ℤ) by exact_mod_cast this
  rw [(p.shiftUp c).intCast_height r, Nat.cast_add (p.height r) c, p.intCast_height r,
    (p.shiftUp c).prefixSum_def r, p.prefixSum_def r]
  have hsteps : (∑ i : Fin s, if (i : ℕ) < r then stepDelta m ((p.shiftUp c).steps i) else 0) =
      ∑ i : Fin s, if (i : ℕ) < r then stepDelta m (p.steps i) else 0 := rfl
  rw [hsteps, Nat.cast_add]
  ring

/-- Vertically shift a `GenDyckPath` downward by `c`, assuming all heights are at least `c`. -/
def shiftDown {c : ℕ} (p : GenDyckPath m s (j + c) (l + c)) (hc : ∀ k ≤ s, c ≤ p.height k) :
    GenDyckPath m s j l where
  steps := p.steps
  prefix_nonneg k hk := by
    have hhk : (c : ℤ) ≤ (p.height k : ℤ) := Int.ofNat_le.mpr (hc k hk)
    rw [p.intCast_height k, p.prefixSum_def k, Nat.cast_add] at hhk
    omega
  final_eq := by
    have h := p.final_eq
    omega

@[simp] theorem steps_shiftDown {c : ℕ} (p : GenDyckPath m s (j + c) (l + c))
    (hc : ∀ k ≤ s, c ≤ p.height k) (i : Fin s) :
    (p.shiftDown hc).steps i = p.steps i := rfl

@[simp] theorem height_shiftDown {c : ℕ} (p : GenDyckPath m s (j + c) (l + c))
    (hc : ∀ k ≤ s, c ≤ p.height k) (r : ℕ) :
    (p.shiftDown hc).height r = p.height r - c := by
  suffices ((p.shiftDown hc).height r : ℤ) = (p.height r : ℤ) - c by
    have hge : c ≤ p.height r := by
      by_cases hr : r ≤ s
      · exact hc r hr
      · rw [p.height_eq_of_le (le_of_not_ge hr)]
        exact Nat.le_add_left c l
    omega
  rw [intCast_height, intCast_height, prefixSum_def, prefixSum_def]
  have hsteps : (∑ i : Fin s, if (i : ℕ) < r then stepDelta m ((p.shiftDown hc).steps i) else 0) =
      ∑ i : Fin s, if (i : ℕ) < r then stepDelta m (p.steps i) else 0 := rfl
  rw [hsteps, Nat.cast_add]
  ring

@[simp] theorem shiftDown_shiftUp (p : GenDyckPath m s j l) (c : ℕ)
    (hc : ∀ k ≤ s, c ≤ (p.shiftUp c).height k) :
    (p.shiftUp c).shiftDown hc = p := by
  ext i; rfl

@[simp] theorem shiftUp_shiftDown {c : ℕ} (p : GenDyckPath m s (j + c) (l + c))
    (hc : ∀ k ≤ s, c ≤ p.height k) :
    (p.shiftDown hc).shiftUp c = p := by
  ext i; rfl

/-! ### Step counts and divisibility bounds -/

/-- Number of `.rise` steps in `p`. -/
def riseCount (p : GenDyckPath m s j l) : ℕ :=
  #{i : Fin s | p.steps i = .rise}

/-- Definitional unfolding lemma for `GenDyckPath.riseCount`. -/
theorem riseCount_def (p : GenDyckPath m s j l) :
    p.riseCount = #{i : Fin s | p.steps i = .rise} := rfl

/-- Number of `.fall` steps in `p`. -/
def fallCount (p : GenDyckPath m s j l) : ℕ :=
  #{i : Fin s | p.steps i = .fall}

/-- Definitional unfolding lemma for `GenDyckPath.fallCount`. -/
theorem fallCount_def (p : GenDyckPath m s j l) :
    p.fallCount = #{i : Fin s | p.steps i = .fall} := rfl

/-- Total number of `.rise` and `.fall` steps equals path length `s`. -/
theorem riseCount_add_fallCount (p : GenDyckPath m s j l) :
    p.riseCount + p.fallCount = s := by
  rw [riseCount_def, fallCount_def]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
    (p := fun i ↦ p.steps i = .rise)
  have hneg : #{i : Fin s | ¬ p.steps i = .rise} = #{i : Fin s | p.steps i = .fall} := by
    congr 1; ext i; cases hsi : p.steps i <;> simp [hsi]
  simpa [hneg] using hpart

/-- Balance identity in `ℤ` relating `riseCount`, `fallCount`, and endpoint heights `j, l`. -/
theorem intCast_riseCount_sub_mul_fallCount (p : GenDyckPath m s j l) :
    (j : ℤ) + p.riseCount - m * p.fallCount = l := by
  have hstep (i : Fin s) : stepDelta m (p.steps i) =
      (if p.steps i = .rise then (1 : ℤ) else 0) +
        (if p.steps i = .fall then -(m : ℤ) else 0) := by
    cases p.steps i <;> simp
  have hsum : (∑ i : Fin s, stepDelta m (p.steps i)) =
      (p.riseCount : ℤ) - (m : ℤ) * (p.fallCount : ℤ) := by
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [← riseCount_def, ← fallCount_def]
    ring
  have hfin := p.final_eq
  rw [hsum] at hfin
  omega

/-- For a closed path from `0` to `0`, `(m + 1) * p.fallCount = s`. -/
theorem mul_add_one_fallCount_eq (p : GenDyckPath m s 0 0) :
    (m + 1) * p.fallCount = s := by
  have hbal := p.intCast_riseCount_sub_mul_fallCount
  have htot := p.riseCount_add_fallCount
  have hr : p.riseCount = m * p.fallCount := by omega
  rw [hr, ← Nat.add_one_mul] at htot
  exact htot

/-- For any path from `0` to `l`, `(m + 1) * p.fallCount ≤ s`. -/
theorem mul_add_one_fallCount_le (p : GenDyckPath m s 0 l) :
    (m + 1) * p.fallCount ≤ s := by
  have hbal := p.intCast_riseCount_sub_mul_fallCount
  have htot := p.riseCount_add_fallCount
  have hr : m * p.fallCount ≤ p.riseCount := by omega
  calc
    (m + 1) * p.fallCount = m * p.fallCount + p.fallCount := Nat.add_one_mul m p.fallCount
    _ ≤ p.riseCount + p.fallCount := Nat.add_le_add_right hr p.fallCount
    _ = s := htot

/-- For any path from `0` to `l`, `p.fallCount ≤ s / (m + 1)`. -/
theorem fallCount_le_div (p : GenDyckPath m s 0 l) :
    p.fallCount ≤ s / (m + 1) :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (by
    rw [mul_comm]
    exact p.mul_add_one_fallCount_le)

/-! ### Height and descent bounds -/

/-- Predicate asserting that every vertex height of `p` is at most `h`. -/
def IsHeightBounded (p : GenDyckPath m s j l) (h : ℕ) : Prop :=
  ∀ k ≤ s, p.height k ≤ h

/-- Definitional unfolding lemma for `GenDyckPath.IsHeightBounded`. -/
theorem isHeightBounded_def (p : GenDyckPath m s j l) (h : ℕ) :
    p.IsHeightBounded h = (∀ k ≤ s, p.height k ≤ h) := rfl

theorem isHeightBounded_iff (p : GenDyckPath m s j l) (h : ℕ) :
    p.IsHeightBounded h ↔ ∀ k ≤ s, p.height k ≤ h := Iff.rfl

/-- Decidability of `GenDyckPath.IsHeightBounded`. -/
instance instDecidableIsHeightBounded (p : GenDyckPath m s j l) (h : ℕ) :
    Decidable (p.IsHeightBounded h) :=
  decidable_of_iff (∀ k : Fin (s + 1), p.height k.val ≤ h)
    ⟨fun hk k hks ↦ hk ⟨k, Nat.lt_succ_of_le hks⟩, fun hk k ↦ hk k.val (Nat.lt_succ_iff.mp k.isLt)⟩

/-- Monotonicity of `IsHeightBounded` in the height cap `h`. -/
theorem IsHeightBounded.mono {p : GenDyckPath m s j l} {h₁ h₂ : ℕ}
    (hp : p.IsHeightBounded h₁) (hle : h₁ ≤ h₂) : p.IsHeightBounded h₂ :=
  fun k hk ↦ (hp k hk).trans hle

/-- Concatenation preserves `IsHeightBounded h`. -/
theorem IsHeightBounded.append {p : GenDyckPath m s₁ j k} {q : GenDyckPath m s₂ k l} {h : ℕ}
    (hp : p.IsHeightBounded h) (hq : q.IsHeightBounded h) : (p.append q).IsHeightBounded h := by
  intro r hr
  by_cases hr1 : r ≤ s₁
  · rw [height_append_of_le p q hr1]; exact hp r hr1
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hr1)
    rw [ht, height_append_add]; exact hq t (by omega)

/-- `repeatRise m j r` is `h`-height-bounded iff `j + r ≤ h`. -/
theorem isHeightBounded_repeatRise {m j r h : ℕ} :
    (repeatRise m j r).IsHeightBounded h ↔ j + r ≤ h :=
  ⟨fun hp ↦ by simpa using hp r le_rfl, fun hle k hk ↦ by rw [height_repeatRise m j r hk]; omega⟩

/-- `repeatFall m j r h` is `h'`-height-bounded iff `j ≤ h'`. -/
theorem isHeightBounded_repeatFall {m j r h' : ℕ} (h : r * m ≤ j) :
    (repeatFall m j r h).IsHeightBounded h' ↔ j ≤ h' :=
  ⟨fun hp ↦ by simpa using hp 0 (Nat.zero_le r),
   fun hle k hk ↦ by rw [height_repeatFall m j r h hk]; omega⟩

/-- Predicate asserting that every contiguous run of `.fall` steps in `p` has length at most
`d`. -/
def IsDescentBounded (p : GenDyckPath m s j l) (d : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ s →
    (∀ i : Fin s, a ≤ i.val → i.val < b → p.steps i = .fall) → b - a ≤ d

/-- Definitional unfolding lemma for `GenDyckPath.IsDescentBounded`. -/
theorem isDescentBounded_def (p : GenDyckPath m s j l) (d : ℕ) :
    p.IsDescentBounded d =
      (∀ a b : ℕ, a ≤ b → b ≤ s →
        (∀ i : Fin s, a ≤ i.val → i.val < b → p.steps i = .fall) → b - a ≤ d) := rfl

theorem isDescentBounded_iff (p : GenDyckPath m s j l) (d : ℕ) :
    p.IsDescentBounded d ↔
      ∀ a b : ℕ, a ≤ b → b ≤ s →
        (∀ i : Fin s, a ≤ i.val → i.val < b → p.steps i = .fall) → b - a ≤ d := Iff.rfl

/-- Decidability of `GenDyckPath.IsDescentBounded`. -/
instance instDecidableIsDescentBounded (p : GenDyckPath m s j l) (d : ℕ) :
    Decidable (p.IsDescentBounded d) :=
  decidable_of_iff
    (∀ a b : Fin (s + 1), a.val ≤ b.val →
      (∀ i : Fin s, a.val ≤ i.val → i.val < b.val → p.steps i = .fall) → b.val - a.val ≤ d)
    ⟨fun h a b hab hbs hfall ↦
      h ⟨a, by omega⟩ ⟨b, by omega⟩ hab (fun i hi1 hi2 ↦ hfall i hi1 hi2),
     fun h a b hab hfall ↦ h a.val b.val hab (Nat.lt_succ_iff.mp b.isLt) hfall⟩

/-- Monotonicity of `IsDescentBounded` in the descent bound `d`. -/
theorem IsDescentBounded.mono {p : GenDyckPath m s j l} {d₁ d₂ : ℕ}
    (hp : p.IsDescentBounded d₁) (hle : d₁ ≤ d₂) : p.IsDescentBounded d₂ :=
  fun a b hab hbs hfall ↦ (hp a b hab hbs hfall).trans hle

/-- Concatenation preserves `IsDescentBounded d` when the suffix starts with `.rise`. -/
theorem IsDescentBounded.append_of_step_zero_rise {p : GenDyckPath m s₁ j k}
    {q : GenDyckPath m (s₂ + 1) k l} {d : ℕ}
    (hp : p.IsDescentBounded d) (hq : q.IsDescentBounded d) (hq0 : q.steps 0 = .rise) :
    (p.append q).IsDescentBounded d := by
  intro a b hab hbs hfall
  have hne : ¬ (a ≤ s₁ ∧ s₁ < b) := by
    rintro ⟨ha, hb⟩
    have hstep := hfall (Fin.natAdd s₁ 0) (by simp only [Fin.val_natAdd, Fin.val_zero]; omega)
      (by simp only [Fin.val_natAdd, Fin.val_zero]; omega)
    rw [steps_append_natAdd, hq0] at hstep
    cases hstep
  by_cases hb1 : b ≤ s₁
  · refine hp a b hab hb1 fun i hi1 hi2 ↦ ?_
    have h := hfall (Fin.castAdd (s₂ + 1) i)
      (by simp only [Fin.val_castAdd]; exact hi1) (by simp only [Fin.val_castAdd]; exact hi2)
    simpa using h
  · have ha1 : s₁ + 1 ≤ a := by omega
    have hsub := hq (a - s₁) (b - s₁) (by omega) (by omega) fun i hi1 hi2 ↦ by
      have h := hfall (Fin.natAdd s₁ i)
        (by simp only [Fin.val_natAdd]; omega) (by simp only [Fin.val_natAdd]; omega)
      simpa using h
    omega

/-- Concatenation preserves `IsDescentBounded d` when the prefix ends with `.rise`. -/
theorem IsDescentBounded.append_of_last_rise {p : GenDyckPath m (s₁ + 1) j k}
    {q : GenDyckPath m s₂ k l} {d : ℕ}
    (hp : p.IsDescentBounded d) (hq : q.IsDescentBounded d)
    (hplast : p.steps (Fin.last s₁) = .rise) :
    (p.append q).IsDescentBounded d := by
  intro a b hab hbs hfall
  have hne : ¬ (a ≤ s₁ ∧ s₁ < b) := by
    rintro ⟨ha, hb⟩
    have hstep := hfall (Fin.castAdd s₂ (Fin.last s₁))
      (by simp only [Fin.val_castAdd, Fin.val_last]; exact ha)
      (by simp only [Fin.val_castAdd, Fin.val_last]; exact hb)
    rw [steps_append_castAdd, hplast] at hstep
    cases hstep
  by_cases hb1 : b ≤ s₁
  · refine hp a b hab (by omega) fun i hi1 hi2 ↦ ?_
    have h := hfall (Fin.castAdd s₂ i)
      (by simp only [Fin.val_castAdd]; exact hi1) (by simp only [Fin.val_castAdd]; exact hi2)
    simpa using h
  · have ha1 : s₁ + 1 ≤ a := by omega
    have hsub := hq (a - (s₁ + 1)) (b - (s₁ + 1)) (by omega) (by omega) fun i hi1 hi2 ↦ by
      have h := hfall (Fin.natAdd (s₁ + 1) i)
        (by simp only [Fin.val_natAdd]; omega) (by simp only [Fin.val_natAdd]; omega)
      simpa using h
    omega

/-- `repeatRise m j r` is `d`-descent-bounded for every `d : ℕ`. -/
theorem isDescentBounded_repeatRise (m j r d : ℕ) :
    (repeatRise m j r).IsDescentBounded d := by
  intro a b hab hbs hfall
  by_cases hlt : a < b
  · have h := hfall ⟨a, by omega⟩ le_rfl hlt
    rw [steps_repeatRise] at h
    cases h
  · omega

/-- `repeatFall m j r h` is `d`-descent-bounded iff `r ≤ d`. -/
theorem isDescentBounded_repeatFall {m j r d : ℕ} (h : r * m ≤ j) :
    (repeatFall m j r h).IsDescentBounded d ↔ r ≤ d := by
  constructor
  · intro hd
    have h0 := hd 0 r (Nat.zero_le r) le_rfl fun i _ _ ↦ steps_repeatFall m j r h i
    simpa using h0
  · intro hdr a b hab hbs _
    omega

end GenDyckPath

/-! ### Canonical finite path sets -/

/-- Canonical finite set of generalized `m`-Dyck paths of length `s` from `j` to `l`, optionally
filtered by a height bound `h?` and a descent run bound `d?`. -/
def genDyckFinset (m s j l : ℕ) (h? d? : Option ℕ) : Finset (GenDyckPath m s j l) :=
  Finset.univ.filter fun p ↦
    (match h? with | none => true | some h => decide (p.IsHeightBounded h)) &&
    (match d? with | none => true | some d => decide (p.IsDescentBounded d))

/-- Definitional unfolding lemma for `genDyckFinset`. -/
theorem genDyckFinset_def (m s j l : ℕ) (h? d? : Option ℕ) :
    genDyckFinset m s j l h? d? =
      Finset.univ.filter fun p ↦
        (match h? with | none => true | some h => decide (p.IsHeightBounded h)) &&
        (match d? with | none => true | some d => decide (p.IsDescentBounded d)) :=
  rfl

/-- Membership characterization for `genDyckFinset`. -/
@[simp, grind =] theorem mem_genDyckFinset_iff {m s j l : ℕ} {h? d? : Option ℕ}
    {p : GenDyckPath m s j l} :
    p ∈ genDyckFinset m s j l h? d? ↔
      (∀ h, h? = some h → p.IsHeightBounded h) ∧
      (∀ d, d? = some d → p.IsDescentBounded d) := by
  rw [genDyckFinset_def, Finset.mem_filter]
  cases h? <;> cases d? <;> simp

@[simp, grind =] theorem genDyckFinset_none_none (m s j l : ℕ) :
    genDyckFinset m s j l none none = Finset.univ := by
  ext p
  simp

/-- Monotonicity of `genDyckFinset` cardinality in the height bound. -/
theorem card_genDyckFinset_mono_height {m s j l h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (d? : Option ℕ) :
    (genDyckFinset m s j l (some h₁) d?).card ≤
      (genDyckFinset m s j l (some h₂) d?).card := by
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_genDyckFinset_iff] at hp ⊢
  exact ⟨fun h hh ↦ by obtain rfl := Option.some.inj hh; exact (hp.1 h₁ rfl).mono hle, hp.2⟩

/-- Monotonicity of `genDyckFinset` cardinality in the descent bound. -/
theorem card_genDyckFinset_mono_descent {m s j l d₁ d₂ : ℕ} (h? : Option ℕ) (hle : d₁ ≤ d₂) :
    (genDyckFinset m s j l h? (some d₁)).card ≤
      (genDyckFinset m s j l h? (some d₂)).card := by
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_genDyckFinset_iff] at hp ⊢
  exact ⟨hp.1, fun d hd ↦ by obtain rfl := Option.some.inj hd; exact (hp.2 d₁ rfl).mono hle⟩

/-- Cardinality comparison between two `genDyckFinset`s via an injection `f` on the source
set. -/
theorem card_genDyckFinset_le_of_injOn
    {m₁ s₁ j₁ l₁ m₂ s₂ j₂ l₂ : ℕ} {h₁? d₁? h₂? d₂? : Option ℕ}
    (f : GenDyckPath m₁ s₁ j₁ l₁ → GenDyckPath m₂ s₂ j₂ l₂)
    (hf_mem : ∀ p ∈ genDyckFinset m₁ s₁ j₁ l₁ h₁? d₁?,
      f p ∈ genDyckFinset m₂ s₂ j₂ l₂ h₂? d₂?)
    (hf_inj : Set.InjOn f (genDyckFinset m₁ s₁ j₁ l₁ h₁? d₁?)) :
    (genDyckFinset m₁ s₁ j₁ l₁ h₁? d₁?).card ≤
      (genDyckFinset m₂ s₂ j₂ l₂ h₂? d₂?).card :=
  Finset.card_le_card_of_injOn f hf_mem hf_inj

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Witness of a closed generalized `3`-Dyck path of length `4` with `fallCount = 1`. -/
theorem exists_genDyckPath_three_four :
    ∃ p : GenDyckPath 3 4 0 0, p.fallCount = 1 := by
  let p : GenDyckPath 3 4 0 0 :=
    (GenDyckPath.repeatRise 3 0 3).append (GenDyckPath.singleFall 3 3 le_rfl)
  refine ⟨p, ?_⟩
  have heq := p.mul_add_one_fallCount_eq
  omega

/-- Witness that closed `1`-Dyck paths of length `2` exist. -/
theorem nonempty_genDyckPath_one_two : Nonempty (GenDyckPath 1 2 0 0) :=
  ⟨(GenDyckPath.singleRise 1 0).append (GenDyckPath.singleFall 1 1 le_rfl)⟩

/-- Separation witness: there are no closed `3`-Dyck paths of length `2`, separating `m = 3` from
`m = 1`. -/
theorem isEmpty_genDyckPath_three_two : IsEmpty (GenDyckPath 3 2 0 0) :=
  ⟨fun p ↦ by have heq := p.mul_add_one_fallCount_eq; omega⟩

/-- Separation witness for height bounds: closed `1`-Dyck paths of length `4` include both a
`1`-height-bounded path and a path failing `IsHeightBounded 1`. -/
theorem exists_heightBounded_and_not_heightBounded :
    (∃ p : GenDyckPath 1 4 0 0, p.IsHeightBounded 1) ∧
      (∃ q : GenDyckPath 1 4 0 0, ¬ q.IsHeightBounded 1) := by
  let unit : GenDyckPath 1 2 0 0 :=
    (GenDyckPath.singleRise 1 0).append (GenDyckPath.singleFall 1 1 le_rfl)
  have hunit : unit.IsHeightBounded 1 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · by_cases hk1 : k = 1
      · subst hk1
        rw [GenDyckPath.height_append_of_le _ _ le_rfl]
        simp
      · have hk2 : k = 2 := by omega
        subst hk2
        simp
  let arch : GenDyckPath 1 4 0 0 :=
    (GenDyckPath.repeatRise 1 0 2).append (GenDyckPath.repeatFall 1 2 2 le_rfl)
  refine ⟨⟨unit.append unit, hunit.append hunit⟩, ⟨arch, fun hbd ↦ ?_⟩⟩
  have h2 := hbd 2 (by omega)
  rw [GenDyckPath.height_append_of_le _ _ le_rfl,
    GenDyckPath.height_repeatRise 1 0 2 le_rfl] at h2
  omega

/-- Separation witness for descent bounds: closed `1`-Dyck paths of length `4` include both a
`1`-descent-bounded path and a path failing `IsDescentBounded 1`. -/
theorem exists_descentBounded_and_not_descentBounded :
    (∃ p : GenDyckPath 1 4 0 0, p.IsDescentBounded 1) ∧
      (∃ q : GenDyckPath 1 4 0 0, ¬ q.IsDescentBounded 1) := by
  let unit : GenDyckPath 1 2 0 0 :=
    (GenDyckPath.singleRise 1 0).append (GenDyckPath.singleFall 1 1 le_rfl)
  have hunit : unit.IsDescentBounded 1 := by
    intro a b hab hbs hfall
    by_cases hlt : a < b
    · by_cases hboth : a = 0 ∧ b = 2
      · obtain ⟨rfl, rfl⟩ := hboth
        have h0 := hfall (Fin.castAdd 1 0) le_rfl (by simp)
        rw [GenDyckPath.steps_append_castAdd, GenDyckPath.steps_singleRise] at h0
        cases h0
      · omega
    · omega
  let arch : GenDyckPath 1 4 0 0 :=
    (GenDyckPath.repeatRise 1 0 2).append (GenDyckPath.repeatFall 1 2 2 le_rfl)
  refine ⟨⟨unit.append unit, hunit.append_of_step_zero_rise hunit (by
      change (unit.steps (Fin.castAdd 1 0)) = .rise
      rw [GenDyckPath.steps_append_castAdd, GenDyckPath.steps_singleRise])⟩,
    ⟨arch, fun hbd ↦ ?_⟩⟩
  have h2 := hbd 2 4 (by omega) le_rfl fun i hi1 hi2 ↦ by
    have hi' : (i : ℕ) - 2 < 2 := by omega
    have heq : i = Fin.natAdd 2 ⟨i.val - 2, hi'⟩ := Fin.ext (by simp; omega)
    rw [heq]
    exact GenDyckPath.steps_append_natAdd _ _ _
  omega

end Witnesses

end Combinatorics
