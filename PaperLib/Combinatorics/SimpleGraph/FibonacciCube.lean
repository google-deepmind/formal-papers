/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fibonacci Cubes and Lucas Cubes

This module defines binary Fibonacci strings, binary Lucas strings, Fibonacci cubes $\Gamma_n$,
and Lucas cubes $\Lambda_n$ as induced subgraphs of the $n$-dimensional binary hypercube graph
`SimpleGraph.hypercubeGraph n`, and establishes their fundamental enumerative and metric
properties:

1. **Fibonacci and Lucas strings**: `SimpleGraph.IsFibonacciString` (binary strings of length `n`
   without consecutive `true` coordinates) and `SimpleGraph.IsLucasString` (Fibonacci strings not
   simultaneously `true` at indices `0` and `n - 1`), with closure under coordinate reversal,
   clearing entries to `false`, and cyclic shifts (for Lucas strings).
2. **Fibonacci cubes $\Gamma_n$ and Lucas cubes $\Lambda_n$**: `SimpleGraph.fibonacciCube n` and
   `SimpleGraph.lucasCube n`, their order formulas
   `Fintype.card {x // IsFibonacciString x} = Nat.fib (n + 2)` and
   `Fintype.card {x // IsLucasString x} = Nat.lucas n` (`1 ≤ n`), and their isometric
   embeddings into `SimpleGraph.hypercubeGraph n` (establishing connectedness and partial-cube
   structure).
3. **Coordinate $\Theta$-classes**: `SimpleGraph.coordEdgeSet` and exact cardinality formulas
   `SimpleGraph.ncard_coordEdgeSet_fibonacciCube` ($|\Theta_i(\Gamma_n)| = F_{i+1} F_{n-i}$) and
   `SimpleGraph.ncard_coordEdgeSet_lucasCube` ($|\Theta_i(\Lambda_n)| = F_{n-1}$ for `1 ≤ n`).

## Main declarations

* `SimpleGraph.IsFibonacciString`, `SimpleGraph.isFibonacciString_def`,
  `SimpleGraph.isFibonacciString_iff`, `SimpleGraph.IsFibonacciString.allFalse`,
  `SimpleGraph.IsFibonacciString.single`, `SimpleGraph.IsFibonacciString.rev`,
  `SimpleGraph.IsFibonacciString.update_false`.
* `SimpleGraph.IsLucasString`, `SimpleGraph.isLucasString_def`, `SimpleGraph.isLucasString_iff`,
  `SimpleGraph.IsLucasString.isFibonacciString`, `SimpleGraph.IsLucasString.allFalse`,
  `SimpleGraph.IsLucasString.rev`, `SimpleGraph.IsLucasString.update_false`,
  `SimpleGraph.IsLucasString.rotate`.
* `SimpleGraph.fibonacciCube`, `SimpleGraph.fibonacciCube_def`, `SimpleGraph.fibonacciCube_adj`,
  `SimpleGraph.lucasCube`, `SimpleGraph.lucasCube_def`, `SimpleGraph.lucasCube_adj`.
* `SimpleGraph.dist_fibonacciCube`, `SimpleGraph.connected_fibonacciCube`,
  `SimpleGraph.dist_lucasCube`, `SimpleGraph.connected_lucasCube`.
* `SimpleGraph.card_fibonacciString`, `SimpleGraph.card_lucasString`.
* `SimpleGraph.coordEdgeSet`, `SimpleGraph.coordEdgeSet_def`,
  `SimpleGraph.mem_coordEdgeSet_iff`, `SimpleGraph.mem_coordEdgeSet`,
  `SimpleGraph.coordEdgeSet_subset_edgeSet`, `SimpleGraph.pairwiseDisjoint_coordEdgeSet`,
  `SimpleGraph.ncard_coordEdgeSet_fibonacciCube`, `SimpleGraph.ncard_coordEdgeSet_lucasCube`.

## References

* Sandi Klavžar, Elif Tan, *Edge general position sets in Fibonacci and Lucas cubes*,
  arXiv:2304.10114 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Fibonacci strings and Lucas strings -/

section Strings

/-- A binary string `x : Fin n → Bool` is a *Fibonacci string* if it contains no two consecutive
`true` entries. -/
@[expose] def IsFibonacciString {n : ℕ} (x : Fin n → Bool) : Prop :=
  ∀ (i : Fin n) (h : i.val + 1 < n), ¬(x i = true ∧ x ⟨i.val + 1, h⟩ = true)

/-- Decidability of `SimpleGraph.IsFibonacciString`. -/
instance instDecidablePredIsFibonacciString (n : ℕ) :
    DecidablePred (@IsFibonacciString n) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _ _, _))

/-- Definitional unfolding of `SimpleGraph.IsFibonacciString`. -/
theorem isFibonacciString_def {n : ℕ} (x : Fin n → Bool) :
    IsFibonacciString x =
      ∀ (i : Fin n) (h : i.val + 1 < n), ¬(x i = true ∧ x ⟨i.val + 1, h⟩ = true) :=
  rfl

/-- Characterization of `SimpleGraph.IsFibonacciString`. -/
@[simp, grind =]
theorem isFibonacciString_iff {n : ℕ} {x : Fin n → Bool} :
    IsFibonacciString x ↔
      ∀ (i : Fin n) (h : i.val + 1 < n), ¬(x i = true ∧ x ⟨i.val + 1, h⟩ = true) :=
  Iff.rfl

/-- The all-`false` bitstring of length `n` is a Fibonacci string. -/
theorem IsFibonacciString.allFalse (n : ℕ) : IsFibonacciString (fun _ : Fin n ↦ false) := by
  intro _ _ h
  cases h.1

/-- Any bitstring with at most one `true` entry is a Fibonacci string. -/
theorem IsFibonacciString.single {n : ℕ} (k : Fin n) :
    IsFibonacciString (Function.update (fun _ : Fin n ↦ false) k true) := by
  intro i hi ⟨h1, h2⟩
  by_cases hik : i = k
  · subst hik
    have hne : (⟨i.val + 1, hi⟩ : Fin n) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne] at h2
    cases h2
  · rw [Function.update_of_ne hik] at h1
    cases h1

/-- Reversing the coordinates of a Fibonacci string yields a Fibonacci string. -/
theorem IsFibonacciString.rev {n : ℕ} {x : Fin n → Bool} (hx : IsFibonacciString x) :
    IsFibonacciString (fun i : Fin n ↦ x i.rev) := by
  intro i hi ⟨h1, h2⟩
  have hrev1 : (⟨i.val + 1, hi⟩ : Fin n).rev.val + 1 = i.rev.val := by
    simp [Fin.rev]; omega
  have hlt : (⟨i.val + 1, hi⟩ : Fin n).rev.val + 1 < n := by
    rw [hrev1]; exact i.rev.isLt
  have heq : (⟨(⟨i.val + 1, hi⟩ : Fin n).rev.val + 1, hlt⟩ : Fin n) = i.rev :=
    Fin.ext hrev1
  exact hx (⟨i.val + 1, hi⟩ : Fin n).rev hlt ⟨h2, heq ▸ h1⟩

/-- Clearing any coordinate of a Fibonacci string to `false` preserves `IsFibonacciString`. -/
theorem IsFibonacciString.update_false {n : ℕ} {x : Fin n → Bool} (hx : IsFibonacciString x)
    (k : Fin n) : IsFibonacciString (Function.update x k false) := by
  intro i hi ⟨h1, h2⟩
  by_cases hik : i = k
  · simp [hik] at h1
  · by_cases hsk : (⟨i.val + 1, hi⟩ : Fin n) = k
    · simp [hsk] at h2
    · simp only [Function.update_of_ne hik, Function.update_of_ne hsk] at h1 h2
      exact hx i hi ⟨h1, h2⟩

/-- A binary string `x : Fin n → Bool` is a *Lucas string* if it is a Fibonacci string and does not
simultaneously have `true` at its first index `0` and last index `n - 1`. -/
@[expose] def IsLucasString {n : ℕ} (x : Fin n → Bool) : Prop :=
  IsFibonacciString x ∧
    ¬(∃ h : 0 < n, x ⟨0, h⟩ = true ∧ x ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = true)

/-- Decidability of `SimpleGraph.IsLucasString`. -/
instance instDecidablePredIsLucasString (n : ℕ) :
    DecidablePred (@IsLucasString n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Definitional unfolding of `SimpleGraph.IsLucasString`. -/
theorem isLucasString_def {n : ℕ} (x : Fin n → Bool) :
    IsLucasString x =
      (IsFibonacciString x ∧
        ¬(∃ h : 0 < n, x ⟨0, h⟩ = true ∧ x ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = true)) :=
  rfl

/-- Characterization of `SimpleGraph.IsLucasString`. -/
@[simp, grind =]
theorem isLucasString_iff {n : ℕ} {x : Fin n → Bool} :
    IsLucasString x ↔
      IsFibonacciString x ∧
        ¬(∃ h : 0 < n, x ⟨0, h⟩ = true ∧ x ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = true) :=
  Iff.rfl

/-- Every Lucas string is a Fibonacci string. -/
theorem IsLucasString.isFibonacciString {n : ℕ} {x : Fin n → Bool} (hx : IsLucasString x) :
    IsFibonacciString x :=
  hx.1

/-- The all-`false` bitstring of length `n` is a Lucas string. -/
theorem IsLucasString.allFalse (n : ℕ) : IsLucasString (fun _ : Fin n ↦ false) := by
  refine ⟨IsFibonacciString.allFalse n, ?_⟩
  rintro ⟨_, h0, _⟩
  cases h0

/-- Reversing the coordinates of a Lucas string yields a Lucas string. -/
theorem IsLucasString.rev {n : ℕ} {x : Fin n → Bool} (hx : IsLucasString x) :
    IsLucasString (fun i : Fin n ↦ x i.rev) := by
  refine ⟨hx.1.rev, ?_⟩
  rintro ⟨hn, h0, hlast⟩
  have hrev0 : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
    Fin.ext (by simp [Fin.rev])
  have hrevlast : (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n).rev = ⟨0, hn⟩ :=
    Fin.ext (by simp [Fin.rev]; omega)
  dsimp at h0 hlast
  rw [hrev0] at h0
  rw [hrevlast] at hlast
  exact hx.2 ⟨hn, hlast, h0⟩

/-- Clearing any coordinate of a Lucas string to `false` preserves `IsLucasString`. -/
theorem IsLucasString.update_false {n : ℕ} {x : Fin n → Bool} (hx : IsLucasString x)
    (k : Fin n) : IsLucasString (Function.update x k false) := by
  refine ⟨hx.1.update_false k, ?_⟩
  rintro ⟨hn, h0, hlast⟩
  have h0' : x ⟨0, hn⟩ = true := by
    by_cases hk0 : (⟨0, hn⟩ : Fin n) = k
    · simp [hk0] at h0
    · simpa [Function.update_of_ne hk0] using h0
  have hlast' : x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = true := by
    by_cases hkl : (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n) = k
    · simp [hkl] at hlast
    · simpa [Function.update_of_ne hkl] using hlast
  exact hx.2 ⟨hn, h0', hlast'⟩

/-- Cyclic rotation of coordinates preserves `IsLucasString`. -/
theorem IsLucasString.rotate {n : ℕ} {x : Fin n → Bool} (hx : IsLucasString x) (k : ℕ) :
    IsLucasString (fun i : Fin n ↦ x ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩) := by
  refine ⟨?_, ?_⟩
  · intro i hi ⟨h1, h2⟩
    have hn : 0 < n := i.pos
    set a := (i.val + k) % n
    have ha : a < n := Nat.mod_lt _ hn
    by_cases ha_last : a = n - 1
    · have hb : (i.val + 1 + k) % n = 0 := by
        have hstep : i.val + 1 + k = (i.val + k) + 1 := by omega
        rw [hstep, Nat.add_mod (i.val + k) 1, show (i.val + k) % n = a from rfl, ha_last]
        by_cases hn1 : n = 1
        · subst hn1; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < n),
            show n - 1 + 1 = n from Nat.sub_add_cancel hn, Nat.mod_self]
      have h1' : x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = true := by
        convert h1 using 2; exact Fin.ext ha_last.symm
      have h2' : x ⟨0, hn⟩ = true := by
        convert h2 using 2; exact Fin.ext hb.symm
      exact hx.2 ⟨hn, h2', h1'⟩
    · have ha1 : a + 1 < n := by omega
      have hb : (i.val + 1 + k) % n = a + 1 := by
        have hstep : i.val + 1 + k = (i.val + k) + 1 := by omega
        rw [hstep, Nat.add_mod (i.val + k) 1, show (i.val + k) % n = a from rfl,
          Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt ha1]
      have h2' : x ⟨a + 1, ha1⟩ = true := by
        convert h2 using 2; exact Fin.ext hb.symm
      exact hx.1 ⟨a, ha⟩ ha1 ⟨h1, h2'⟩
  · rintro ⟨hn, h0, hlast⟩
    by_cases hn1 : n = 1
    · subst hn1
      have h0' : x ⟨0, Nat.zero_lt_one⟩ = true := by
        convert h0 using 2
      exact hx.2 ⟨Nat.zero_lt_one, h0', h0'⟩
    · set a := (n - 1 + k) % n
      have ha : a < n := Nat.mod_lt _ hn
      by_cases ha_last : a = n - 1
      · have hk0 : (0 + k) % n = 0 := by
          have h1 : (n - 1 + k + 1) % n = 0 := by
            rw [Nat.add_mod (n - 1 + k) 1, show (n - 1 + k) % n = a from rfl, ha_last,
              Nat.mod_eq_of_lt (by omega : 1 < n),
              show n - 1 + 1 = n from Nat.sub_add_cancel hn, Nat.mod_self]
          have hsum : n - 1 + k + 1 = n + (0 + k) := by omega
          rwa [hsum, Nat.add_mod_left] at h1
        have h0' : x ⟨0, hn⟩ = true := by
          convert h0 using 2; exact Fin.ext hk0.symm
        have hlast' : x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = true := by
          convert hlast using 2; exact Fin.ext ha_last.symm
        exact hx.2 ⟨hn, h0', hlast'⟩
      · have ha1 : a + 1 < n := by omega
        have hk0 : (0 + k) % n = a + 1 := by
          have h1 : (n - 1 + k + 1) % n = a + 1 := by
            rw [Nat.add_mod (n - 1 + k) 1, show (n - 1 + k) % n = a from rfl,
              Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt ha1]
          have hsum : n - 1 + k + 1 = n + (0 + k) := by omega
          rwa [hsum, Nat.add_mod_left] at h1
        have h0' : x ⟨a + 1, ha1⟩ = true := by
          convert h0 using 2; exact Fin.ext hk0.symm
        exact hx.1 ⟨a, ha⟩ ha1 ⟨hlast, h0'⟩

end Strings

/-! ### Fibonacci cubes and Lucas cubes -/

section Cubes

/-- The *Fibonacci cube* $\Gamma_n$, defined as the subgraph of `SimpleGraph.hypercubeGraph n`
induced by all Fibonacci strings of length `n`. -/
@[expose] def fibonacciCube (n : ℕ) : SimpleGraph {x : Fin n → Bool // IsFibonacciString x} :=
  (hypercubeGraph n).induce {x : Fin n → Bool | IsFibonacciString x}

/-- Definitional unfolding of `SimpleGraph.fibonacciCube`. -/
theorem fibonacciCube_def (n : ℕ) :
    fibonacciCube n = (hypercubeGraph n).induce {x : Fin n → Bool | IsFibonacciString x} :=
  rfl

/-- Adjacency characterization of `SimpleGraph.fibonacciCube n`. -/
@[simp, grind =]
theorem fibonacciCube_adj {n : ℕ} {x y : {x : Fin n → Bool // IsFibonacciString x}} :
    (fibonacciCube n).Adj x y ↔ (hypercubeGraph n).Adj x.val y.val :=
  Iff.rfl

/-- The *Lucas cube* $\Lambda_n$, defined as the subgraph of `SimpleGraph.hypercubeGraph n`
induced by all Lucas strings of length `n`. -/
@[expose] def lucasCube (n : ℕ) : SimpleGraph {x : Fin n → Bool // IsLucasString x} :=
  (hypercubeGraph n).induce {x : Fin n → Bool | IsLucasString x}

/-- Definitional unfolding of `SimpleGraph.lucasCube`. -/
theorem lucasCube_def (n : ℕ) :
    lucasCube n = (hypercubeGraph n).induce {x : Fin n → Bool | IsLucasString x} :=
  rfl

/-- Adjacency characterization of `SimpleGraph.lucasCube n`. -/
@[simp, grind =]
theorem lucasCube_adj {n : ℕ} {x y : {x : Fin n → Bool // IsLucasString x}} :
    (lucasCube n).Adj x y ↔ (hypercubeGraph n).Adj x.val y.val :=
  Iff.rfl

private theorem isFibonacciString_and_left {n : ℕ} {x y : Fin n → Bool}
    (hx : IsFibonacciString x) : IsFibonacciString (fun i ↦ x i && y i) := by
  intro i hi ⟨h1, h2⟩
  simp only [Bool.and_eq_true] at h1 h2
  exact hx i hi ⟨h1.1, h2.1⟩

private theorem isLucasString_and_left {n : ℕ} {x y : Fin n → Bool}
    (hx : IsLucasString x) : IsLucasString (fun i ↦ x i && y i) := by
  refine ⟨isFibonacciString_and_left hx.1, ?_⟩
  rintro ⟨hn, h0, hlast⟩
  simp only [Bool.and_eq_true] at h0 hlast
  exact hx.2 ⟨hn, h0.1, hlast.1⟩

private theorem exists_walk_induce_hypercubeGraph {n : ℕ} (S : Set (Fin n → Bool))
    (hclosed : ∀ {a b : Fin n → Bool}, a ∈ S → b ∈ S → (fun i ↦ a i && b i) ∈ S)
    (hstep : ∀ {a b : Fin n → Bool}, a ∈ S → b ∈ S → (∀ i, a i = true → b i = true) →
      ∀ (k : ℕ), (fun i : Fin n ↦ if i.val < k then b i else a i) ∈ S)
    (x y : S) :
    ∃ p : ((hypercubeGraph n).induce S).Walk x y, p.length = hammingDist x.val y.val := by
  let z : Fin n → Bool := fun i ↦ x.val i && y.val i
  have hz : z ∈ S := hclosed x.property y.property
  have hprefix_walk : ∀ (u v : S) (huv : ∀ i, u.val i = true → v.val i = true) (k : ℕ) (hk : k ≤ n),
      ∃ p : ((hypercubeGraph n).induce S).Walk u
        ⟨fun i : Fin n ↦ if i.val < k then v.val i else u.val i, hstep u.property v.property huv k⟩,
        p.length = (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ u.val i ≠ v.val i).card := by
    intro u v huv k hk
    induction k with
    | zero =>
      have heq : (fun i : Fin n ↦ if i.val < 0 then v.val i else u.val i) = u.val := by
        ext i; simp
      exact ⟨Walk.copy Walk.nil rfl (Subtype.ext heq.symm), by simp⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih (Nat.le_of_succ_le hk)
      let w₀ : S := ⟨fun i : Fin n ↦ if i.val < k then v.val i else u.val i, hstep u.property
          v.property huv k⟩
      let w₁ : S := ⟨fun i : Fin n ↦ if i.val < k + 1 then v.val i else u.val i,
        hstep u.property v.property huv (k + 1)⟩
      let idx : Fin n := ⟨k, hk⟩
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.val < k + 1 ∧ u.val i ≠ v.val i).card =
          (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ u.val i ≠ v.val i).card +
            (if u.val idx ≠ v.val idx then 1 else 0) := by
        by_cases hne : u.val idx ≠ v.val idx
        · have hset : (Finset.univ.filter fun i : Fin n ↦ i.val < k + 1 ∧ u.val i ≠ v.val i) =
              insert idx (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ u.val i ≠ v.val i) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, idx]
            constructor
            · rintro ⟨hlt, hneq⟩
              by_cases hik : i.val = k
              · exact Or.inl hik
              · exact Or.inr ⟨by omega, hneq⟩
            · rintro (rfl | ⟨hlt, hneq⟩)
              · exact ⟨by omega, hne⟩
              · exact ⟨by omega, hneq⟩
          have hnotmem : idx ∉ (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧
              u.val i ≠ v.val i) := by
            simp [idx]
          rw [hset, Finset.card_insert_of_notMem hnotmem, ite_eq_left]
          intro h; exact False.elim (hne h)
        · have hset : (Finset.univ.filter fun i : Fin n ↦ i.val < k + 1 ∧ u.val i ≠ v.val i) =
              (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ u.val i ≠ v.val i) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hneq⟩
              refine ⟨?_, hneq⟩
              by_cases hik : i.val = k
              · have hi_idx : i = idx := Fin.ext hik
                exact False.elim (hne (hi_idx ▸ hneq))
              · omega
            · rintro ⟨hlt, hneq⟩
              exact ⟨by omega, hneq⟩
          rw [hset, ite_eq_right, Nat.add_zero]
          intro h; exact False.elim (hne h)
      by_cases hbit : u.val idx = v.val idx
      · have hw_eq : w₀ = w₁ := by
          apply Subtype.ext; ext i; dsimp [w₀, w₁]
          by_cases hi : i.val < k
          · have : i.val < k + 1 := by omega
            simp [hi, this]
          · by_cases hik : i.val = k
            · have hi_idx : i = idx := Fin.ext hik
              subst hi_idx; simp [idx, hbit]
            · have : ¬(i.val < k + 1) := by omega
              simp [hi, this]
        have hfilt0 : (Finset.univ.filter fun i : Fin n ↦ i.val < k + 1 ∧ u.val i ≠ v.val i).card =
            (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ u.val i ≠ v.val i).card := by
          rw [hfilt, ite_eq_right, Nat.add_zero]
          intro h; exact False.elim (h hbit)
        refine ⟨p.copy rfl hw_eq, ?_⟩
        rw [Walk.length_copy, hp, hfilt0]
      · have hadj : ((hypercubeGraph n).induce S).Adj w₀ w₁ := by
          rw [comap_adj, hypercubeGraph_adj]
          refine ⟨idx, ?_, ?_⟩
          · dsimp [w₀, w₁, idx]
            simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_add_one]
            exact hbit
          · intro j hj
            have hval : j.val ≠ k := fun h ↦ hj (Fin.ext h)
            dsimp [w₀, w₁]
            by_cases hjk : j.val < k
            · have : j.val < k + 1 := by omega
              simp [hjk, this]
            · have : ¬(j.val < k + 1) := by omega
              simp [hjk, this]
        have hfilt1 : (Finset.univ.filter fun i : Fin n ↦ i.val < k + 1 ∧ u.val i ≠ v.val i).card =
            (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ u.val i ≠ v.val i).card + 1 := by
          rw [hfilt, ite_eq_left]
          intro h; exact False.elim (hbit h)
        refine ⟨p.concat hadj, ?_⟩
        rw [Walk.length_concat, hp, hfilt1]
  have hxz : ∀ i, (⟨z, hz⟩ : S).val i = true → x.val i = true := fun i hi ↦
    (Bool.and_eq_true_iff.mp hi).1
  have hyz : ∀ i, (⟨z, hz⟩ : S).val i = true → y.val i = true := fun i hi ↦
    (Bool.and_eq_true_iff.mp hi).2
  obtain ⟨p₁, hp₁⟩ := hprefix_walk ⟨z, hz⟩ x hxz n le_rfl
  obtain ⟨p₂, hp₂⟩ := hprefix_walk ⟨z, hz⟩ y hyz n le_rfl
  have hend₁ : (⟨fun i : Fin n ↦ if i.val < n then x.val i else z i,
      hstep hz x.property hxz n⟩ : S) = x := by
    apply Subtype.ext; ext i; simp [i.isLt]
  have hend₂ : (⟨fun i : Fin n ↦ if i.val < n then y.val i else z i,
      hstep hz y.property hyz n⟩ : S) = y := by
    apply Subtype.ext; ext i; simp [i.isLt]
  let q₁ : ((hypercubeGraph n).induce S).Walk x ⟨z, hz⟩ := (p₁.copy rfl hend₁).reverse
  let q₂ : ((hypercubeGraph n).induce S).Walk ⟨z, hz⟩ y := p₂.copy rfl hend₂
  refine ⟨q₁.append q₂, ?_⟩
  rw [Walk.length_append]
  have hlen₁ : q₁.length = (Finset.univ.filter fun i : Fin n ↦ z i ≠ x.val i).card := by
    dsimp [q₁]; rw [Walk.length_reverse, Walk.length_copy, hp₁]; congr 1; ext i; simp
  have hlen₂ : q₂.length = (Finset.univ.filter fun i : Fin n ↦ z i ≠ y.val i).card := by
    dsimp [q₂]; rw [Walk.length_copy, hp₂]; congr 1; ext i; simp
  rw [hlen₁, hlen₂, hammingDist]
  have hpart : (Finset.univ.filter fun i : Fin n ↦ x.val i ≠ y.val i) =
      (Finset.univ.filter fun i : Fin n ↦ z i ≠ x.val i) ∪
        (Finset.univ.filter fun i : Fin n ↦ z i ≠ y.val i) := by
    ext i; simp only [z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hx_i : x.val i <;> cases hy_i : y.val i <;> simp
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ z i ≠ x.val i)
      (Finset.univ.filter fun i : Fin n ↦ z i ≠ y.val i) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; simp only [z] at h1 h2
    cases hx_i : x.val i <;> cases hy_i : y.val i <;> simp_all
  rw [hpart, Finset.card_union_of_disjoint hdisj]

private theorem fib_walk_exists {n : ℕ} (x y : {x : Fin n → Bool // IsFibonacciString x}) :
    ∃ p : (fibonacciCube n).Walk x y, p.length = hammingDist x.val y.val :=
  exists_walk_induce_hypercubeGraph {x | IsFibonacciString x}
    (fun ha _ ↦ isFibonacciString_and_left ha)
    (fun {a b} _ hb hab k i hi ⟨h1, h2⟩ ↦ by
      have hb1 : b i = true := by
        by_cases hilt : i.val < k
        · simpa [hilt] using h1
        · simp only [hilt, ↓reduceIte] at h1; exact hab i h1
      have hb2 : b ⟨i.val + 1, hi⟩ = true := by
        by_cases h1lt : i.val + 1 < k
        · simpa [h1lt] using h2
        · simp only [h1lt, ↓reduceIte] at h2; exact hab ⟨i.val + 1, hi⟩ h2
      exact hb i hi ⟨hb1, hb2⟩)
    x y

/-- `SimpleGraph.fibonacciCube n` is an isometric subgraph of `SimpleGraph.hypercubeGraph n`:
graph distance in $\Gamma_n$ agrees with hypercube/Hamming distance. -/
theorem dist_fibonacciCube {n : ℕ} (x y : {x : Fin n → Bool // IsFibonacciString x}) :
    (fibonacciCube n).dist x y = (hypercubeGraph n).dist x.val y.val := by
  obtain ⟨p, hp⟩ := fib_walk_exists x y
  have hle₁ : (hypercubeGraph n).dist x.val y.val ≤ (fibonacciCube n).dist x y :=
    SimpleGraph.Hom.dist_le
      (⟨Subtype.val, fun h ↦ h⟩ : fibonacciCube n →g hypercubeGraph n) ⟨p⟩
  have hle₂ : (fibonacciCube n).dist x y ≤ (hypercubeGraph n).dist x.val y.val := by
    rw [dist_hypercubeGraph, ← hp]; exact dist_le p
  exact le_antisymm hle₂ hle₁

/-- Every Fibonacci cube $\Gamma_n$ is connected. -/
theorem connected_fibonacciCube (n : ℕ) : (fibonacciCube n).Connected where
  preconnected x y := let ⟨p, _⟩ := fib_walk_exists x y; ⟨p⟩
  nonempty := ⟨⟨fun _ ↦ false, IsFibonacciString.allFalse n⟩⟩

private theorem lucas_walk_exists {n : ℕ} (x y : {x : Fin n → Bool // IsLucasString x}) :
    ∃ p : (lucasCube n).Walk x y, p.length = hammingDist x.val y.val :=
  exists_walk_induce_hypercubeGraph {x | IsLucasString x}
    (fun ha _ ↦ isLucasString_and_left ha)
    (fun {a b} _ hb hab k ↦ by
      refine ⟨?_, ?_⟩
      · intro i hi ⟨h1, h2⟩
        have hb1 : b i = true := by
          by_cases hilt : i.val < k
          · simpa [hilt] using h1
          · simp only [hilt, ↓reduceIte] at h1; exact hab i h1
        have hb2 : b ⟨i.val + 1, hi⟩ = true := by
          by_cases h1lt : i.val + 1 < k
          · simpa [h1lt] using h2
          · simp only [h1lt, ↓reduceIte] at h2; exact hab ⟨i.val + 1, hi⟩ h2
        exact hb.1 i hi ⟨hb1, hb2⟩
      · rintro ⟨hn, h0, hlast⟩
        have hb0 : b ⟨0, hn⟩ = true := by
          by_cases h0lt : 0 < k
          · simpa [h0lt] using h0
          · simp only [h0lt, ↓reduceIte] at h0; exact hab ⟨0, hn⟩ h0
        have hblast : b ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = true := by
          by_cases hllt : n - 1 < k
          · simpa [hllt] using hlast
          · simp only [hllt, ↓reduceIte] at hlast
            exact hab ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ hlast
        exact hb.2 ⟨hn, hb0, hblast⟩)
    x y

/-- `SimpleGraph.lucasCube n` is an isometric subgraph of `SimpleGraph.hypercubeGraph n`:
graph distance in $\Lambda_n$ agrees with hypercube/Hamming distance. -/
theorem dist_lucasCube {n : ℕ} (x y : {x : Fin n → Bool // IsLucasString x}) :
    (lucasCube n).dist x y = (hypercubeGraph n).dist x.val y.val := by
  obtain ⟨p, hp⟩ := lucas_walk_exists x y
  have hle₁ : (hypercubeGraph n).dist x.val y.val ≤ (lucasCube n).dist x y :=
    SimpleGraph.Hom.dist_le
      (⟨Subtype.val, fun h ↦ h⟩ : lucasCube n →g hypercubeGraph n) ⟨p⟩
  have hle₂ : (lucasCube n).dist x y ≤ (hypercubeGraph n).dist x.val y.val := by
    rw [dist_hypercubeGraph, ← hp]; exact dist_le p
  exact le_antisymm hle₂ hle₁

/-- Every Lucas cube $\Lambda_n$ is connected. -/
theorem connected_lucasCube (n : ℕ) : (lucasCube n).Connected where
  preconnected x y := let ⟨p, _⟩ := lucas_walk_exists x y; ⟨p⟩
  nonempty := ⟨⟨fun _ ↦ false, IsLucasString.allFalse n⟩⟩

end Cubes

/-! ### Enumerative formulas for vertices and $\Theta$-classes -/

section Enumeration

private def fibFinset (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter IsFibonacciString

private theorem card_fibFinset_zero : (fibFinset 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun _ ↦ false, ?_⟩
  ext x
  simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun h ↦ h ▸ IsFibonacciString.allFalse 0⟩

private theorem card_fibFinset_one : (fibFinset 1).card = 2 := by
  have huniv : fibFinset 1 = Finset.univ := by
    ext x
    simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i hi
    have := i.isLt; omega
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rfl

private theorem card_filter_split {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬p x).card = s.card := by
  classical
  have hunion : s.filter p ∪ s.filter (fun x ↦ ¬p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ if hp : p x then Or.inl ⟨hx, hp⟩ else Or.inr ⟨hx, hp⟩⟩
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp),
    hunion]

private theorem card_fibFinset_add_two (n : ℕ) :
    (fibFinset (n + 2)).card = (fibFinset (n + 1)).card + (fibFinset n).card := by
  rw [← card_filter_split (fibFinset (n + 2)) (fun x : Fin (n + 2) → Bool ↦ x 0 = false)]
  congr 1
  · refine Finset.card_bij (fun x _ (i : Fin (n + 1)) ↦ x i.succ) ?_ ?_ ?_
    · intro x hx
      simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro i hi ⟨h1, h2⟩
      exact hx.1 i.succ (Nat.succ_lt_succ hi) ⟨h1, h2⟩
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter] at hx₁ hx₂
      ext i
      cases i using Fin.cases with
      | zero => exact hx₁.2.trans hx₂.2.symm
      | succ j => exact congrFun h j
    · intro y hy
      simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨Fin.cases false y, ⟨?_, rfl⟩, funext fun _ ↦ rfl⟩
      intro i hi ⟨h1, h2⟩
      dsimp only at h1 h2
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cases_zero] at h1
        cases h1
      | succ j =>
        have hj : j.val + 1 < n + 1 := Nat.lt_of_succ_lt_succ hi
        have hs : (⟨j.succ.val + 1, hi⟩ : Fin (n + 2)) = (⟨j.val + 1, hj⟩ : Fin (n + 1)).succ :=
          Fin.ext rfl
        rw [hs, Fin.cases_succ] at h2
        rw [Fin.cases_succ] at h1
        exact hy j hj ⟨h1, h2⟩
  · refine Finset.card_bij (fun x _ (i : Fin n) ↦ x i.succ.succ) ?_ ?_ ?_
    · intro x hx
      simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro i hi ⟨h1, h2⟩
      exact hx.1 i.succ.succ (Nat.succ_lt_succ (Nat.succ_lt_succ hi)) ⟨h1, h2⟩
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter, fibFinset, Finset.mem_univ, true_and] at hx₁ hx₂
      have hx₁_zero : x₁ 0 = true := Bool.eq_true_of_not_eq_false hx₁.2
      have hx₂_zero : x₂ 0 = true := Bool.eq_true_of_not_eq_false hx₂.2
      ext i
      cases i using Fin.cases with
      | zero => exact hx₁_zero.trans hx₂_zero.symm
      | succ j =>
        cases j using Fin.cases with
        | zero =>
          have h1_false : x₁ (1 : Fin (n + 2)) = false := by
            cases h1 : x₁ (1 : Fin (n + 2))
            · rfl
            · exact False.elim (hx₁.1 0 (by dsimp; omega) ⟨hx₁_zero, h1⟩)
          have h2_false : x₂ (1 : Fin (n + 2)) = false := by
            cases h2 : x₂ (1 : Fin (n + 2))
            · rfl
            · exact False.elim (hx₂.1 0 (by dsimp; omega) ⟨hx₂_zero, h2⟩)
          exact h1_false.trans h2_false.symm
        | succ k => exact congrFun h k
    · intro y hy
      simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨Fin.cases true (Fin.cases false y), ⟨?_, by simp⟩, funext fun _ ↦ rfl⟩
      intro i hi ⟨h1, h2⟩
      dsimp only at h1 h2
      cases i using Fin.cases with
      | zero =>
        have hs : (⟨(0 : Fin (n + 2)).val + 1, hi⟩ : Fin (n + 2)) = (0 : Fin (n + 1)).succ :=
          Fin.ext rfl
        rw [hs, Fin.cases_succ, Fin.cases_zero] at h2
        cases h2
      | succ j =>
        cases j using Fin.cases with
        | zero =>
          rw [Fin.cases_succ, Fin.cases_zero] at h1
          cases h1
        | succ k =>
          have hk : k.val + 1 < n := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
          have hs : (⟨k.succ.succ.val + 1, hi⟩ : Fin (n + 2)) =
              (⟨k.val + 1, hk⟩ : Fin n).succ.succ := Fin.ext rfl
          rw [hs, Fin.cases_succ, Fin.cases_succ] at h2
          rw [Fin.cases_succ, Fin.cases_succ] at h1
          exact hy k hk ⟨h1, h2⟩

private theorem card_fibFinset (n : ℕ) : (fibFinset n).card = Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => exact card_fibFinset_zero
  | one => exact card_fibFinset_one
  | more n ih0 ih1 =>
    rw [card_fibFinset_add_two, ih1, ih0, Nat.add_comm]
    exact (Nat.fib_add_two (n := n + 2)).symm

/-- The number of Fibonacci strings of length `n` (the order of $\Gamma_n$) is $F_{n+2}$. -/
theorem card_fibonacciString (n : ℕ) :
    Fintype.card {x : Fin n → Bool // IsFibonacciString x} = Nat.fib (n + 2) := by
  rw [Fintype.card_subtype]
  exact card_fibFinset n

private theorem card_lucas_both_ends_true (k : ℕ) :
    (Finset.univ.filter fun x : Fin (k + 4) → Bool ↦
      IsFibonacciString x ∧ x ⟨0, by omega⟩ = true ∧ x ⟨k + 3, by omega⟩ = true).card =
      Nat.fib (k + 2) := by
  rw [← card_fibFinset k]
  refine Finset.card_bij (fun x _ (i : Fin k) ↦ x ⟨i.val + 2, by have := i.isLt; omega⟩) ?_ ?_ ?_
  · intro x hx
    simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro i hi ⟨h1, h2⟩
    have h2' : x ⟨(i.val + 2) + 1, by have := i.isLt; omega⟩ = true := by convert h2 using 2
    exact hx.1 ⟨i.val + 2, by have := i.isLt; omega⟩ (by dsimp; have := i.isLt; omega) ⟨h1, h2'⟩
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    ext j
    by_cases hj0 : j.val = 0
    · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this, hx₁.2.1, hx₂.2.1]
    · by_cases hj1 : j.val = 1
      · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj_eq]
        have h1 : x₁ ⟨1, by omega⟩ = false := by
          cases hv : x₁ ⟨1, by omega⟩
          · rfl
          · exact False.elim (hx₁.1 ⟨0, by omega⟩ (by dsimp; omega) ⟨hx₁.2.1, hv⟩)
        have h2 : x₂ ⟨1, by omega⟩ = false := by
          cases hv : x₂ ⟨1, by omega⟩
          · rfl
          · exact False.elim (hx₂.1 ⟨0, by omega⟩ (by dsimp; omega) ⟨hx₂.2.1, hv⟩)
        exact h1.trans h2.symm
      · by_cases hjl : j.val = k + 3
        · have : j = ⟨k + 3, by omega⟩ := Fin.ext hjl; rw [this, hx₁.2.2, hx₂.2.2]
        · by_cases hjp : j.val = k + 2
          · have hj_eq : j = ⟨k + 2, by omega⟩ := Fin.ext hjp; rw [hj_eq]
            have h1 : x₁ ⟨k + 2, by omega⟩ = false := by
              cases hv : x₁ ⟨k + 2, by omega⟩
              · rfl
              · exact False.elim (hx₁.1 ⟨k + 2, by omega⟩ (by dsimp; omega) ⟨hv, hx₁.2.2⟩)
            have h2 : x₂ ⟨k + 2, by omega⟩ = false := by
              cases hv : x₂ ⟨k + 2, by omega⟩
              · rfl
              · exact False.elim (hx₂.1 ⟨k + 2, by omega⟩ (by dsimp; omega) ⟨hv, hx₂.2.2⟩)
            exact h1.trans h2.symm
          · have hj_lt : j.val - 2 < k := by have := j.isLt; omega
            have hj_eq : j = ⟨(⟨j.val - 2, hj_lt⟩ : Fin k).val + 2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hj_eq]
            exact congrFun h ⟨j.val - 2, hj_lt⟩
  · intro y hy
    simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    let x : Fin (k + 4) → Bool := fun i ↦
      if hi0 : i.val = 0 then true
      else if hi1 : i.val = 1 then false
      else if hil : i.val = k + 3 then true
      else if hip : i.val = k + 2 then false
      else y ⟨i.val - 2, by have := i.isLt; omega⟩
    have hx1 : ∀ (j : Fin (k + 4)), j.val = 1 → x j = false := fun j hj ↦ by
      dsimp [x]; split_ifs; all_goals first | rfl | omega
    have hxp : ∀ (j : Fin (k + 4)), j.val = k + 2 → x j = false := fun j hj ↦ by
      dsimp [x]; split_ifs; all_goals first | rfl | omega
    refine ⟨x, ⟨?_, by simp [x], by simp [x]⟩, funext fun a ↦ ?_⟩
    · intro i hi ⟨h1, h2⟩
      by_cases hi0 : i.val = 0
      · have hsucc1 : (⟨i.val + 1, hi⟩ : Fin (k + 4)).val = 1 := by dsimp; omega
        rw [hx1 _ hsucc1] at h2; cases h2
      · by_cases hi1 : i.val = 1
        · rw [hx1 i hi1] at h1; cases h1
        · by_cases hip : i.val = k + 2
          · rw [hxp i hip] at h1; cases h1
          · by_cases hik : i.val = k + 1
            · have hsuccp : (⟨i.val + 1, hi⟩ : Fin (k + 4)).val = k + 2 := by dsimp; omega
              rw [hxp _ hsuccp] at h2; cases h2
            · have hlt : i.val - 2 + 1 < k := by omega
              have h1' : x i = y ⟨i.val - 2, by omega⟩ := by
                dsimp [x]; split_ifs; all_goals first | rfl | omega
              have hs0 : ¬((⟨i.val + 1, hi⟩ : Fin (k + 4)).val = 0) := by dsimp; omega
              have hs1 : ¬((⟨i.val + 1, hi⟩ : Fin (k + 4)).val = 1) := by dsimp; omega
              have hsl : ¬((⟨i.val + 1, hi⟩ : Fin (k + 4)).val = k + 3) := by dsimp; omega
              have hsp : ¬((⟨i.val + 1, hi⟩ : Fin (k + 4)).val = k + 2) := by dsimp; omega
              have h2' : x ⟨i.val + 1, hi⟩ = y ⟨i.val - 2 + 1, hlt⟩ := by
                simp only [x, hs0, hs1, hsl, hsp, ↓reduceDIte]
                congr 1; apply Fin.ext; dsimp; omega
              rw [h1'] at h1; rw [h2'] at h2
              exact hy ⟨i.val - 2, by omega⟩ hlt ⟨h1, h2⟩
    · have ha := a.isLt
      have ha0 : ¬((⟨a.val + 2, by omega⟩ : Fin (k + 4)).val = 0) := by dsimp; omega
      have ha1 : ¬((⟨a.val + 2, by omega⟩ : Fin (k + 4)).val = 1) := by dsimp; omega
      have hal : ¬((⟨a.val + 2, by omega⟩ : Fin (k + 4)).val = k + 3) := by dsimp; omega
      have hap : ¬((⟨a.val + 2, by omega⟩ : Fin (k + 4)).val = k + 2) :=
        show a.val + 2 ≠ k + 2 by omega
      simp only [x, ha0, ha1, hal, hap, ↓reduceDIte]
      exact congrArg y (Fin.ext (Nat.add_sub_cancel a.val 2))

/-- The number of Lucas strings of length `n ≥ 1` (the order of $\Lambda_n$) is $L_n$. -/
theorem card_lucasString {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {x : Fin n → Bool // IsLucasString x} = Nat.lucas n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero =>
    rw [Nat.lucas_one, Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ ↦ false, IsLucasString.allFalse 1⟩, fun b ↦ ?_⟩
    apply Subtype.ext; ext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega); subst hi
    cases hb : b.val 0
    · rfl
    · exact False.elim (b.property.2 ⟨Nat.zero_lt_one, hb, hb⟩)
  | succ m =>
    cases m with
    | zero =>
      have heq : {x : Fin 2 → Bool // IsLucasString x} ≃
          {x : Fin 2 → Bool // IsFibonacciString x} :=
        { toFun := fun x ↦ ⟨x.val, x.property.1⟩
          invFun := fun x ↦ ⟨x.val, ⟨x.property, by
            rintro ⟨_, h0, h1⟩; exact x.property 0 (by omega) ⟨h0, h1⟩⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr heq, card_fibonacciString, Nat.lucas_two]; rfl
    | succ m =>
      cases m with
      | zero =>
        change Fintype.card {x : Fin 3 → Bool // IsLucasString x} = Nat.lucas 3
        have hluc3 : Nat.lucas 3 = 4 := by
          have := Nat.lucas_add_two 1
          rw [Nat.lucas_one, Nat.lucas_two] at this
          omega
        rw [hluc3, Fintype.card_subtype]
        have hpart := (card_filter_split (fibFinset 3)
          (fun x : Fin 3 → Bool ↦ x 0 = true ∧ x 2 = true)).symm
        have h1_eq : (fibFinset 3).filter
            (fun x : Fin 3 → Bool ↦ x 0 = true ∧ x 2 = true) =
            {![true, false, true]} := by
          ext x
          simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hfib, h0, h2⟩
            ext j
            fin_cases j
            · exact h0
            · cases hx1 : x 1
              · dsimp; exact hx1
              · exact False.elim (hfib 0 (by omega) ⟨h0, hx1⟩)
            · exact h2
          · rintro rfl
            refine ⟨fun i hi ⟨h1, h2⟩ ↦ ?_, rfl, rfl⟩
            fin_cases i
            · simp at h2
            · simp at h1
            · dsimp at hi; omega
        have h2_eq : (fibFinset 3).filter
            (fun x : Fin 3 → Bool ↦ ¬(x 0 = true ∧ x 2 = true)) =
            Finset.univ.filter IsLucasString := by
          ext x
          simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and, isLucasString_iff]
          refine ⟨fun ⟨hfib, hnot⟩ ↦ ⟨hfib, fun ⟨_, h0, hl⟩ ↦ hnot ⟨h0, hl⟩⟩,
            fun ⟨hfib, hnot⟩ ↦ ⟨hfib, fun ⟨h0, hl⟩ ↦ hnot ⟨by omega, h0, hl⟩⟩⟩
        rw [h1_eq, h2_eq, card_fibFinset, Finset.card_singleton,
          show (Finset.univ.filter IsLucasString).card =
            (Finset.univ.filter fun x : Fin 3 → Bool ↦ IsLucasString x).card by congr 1] at hpart
        have hfib5 : Nat.fib (3 + 2) = 5 := rfl
        omega
      | succ k =>
        change Fintype.card {x : Fin (k + 4) → Bool // IsLucasString x} = Nat.lucas (k + 4)
        rw [Fintype.card_subtype]
        have hpart := (card_filter_split (fibFinset (k + 4))
          (fun x : Fin (k + 4) → Bool ↦
            x ⟨0, by omega⟩ = true ∧ x ⟨k + 3, by omega⟩ = true)).symm
        have h1_eq : (fibFinset (k + 4)).filter
            (fun x : Fin (k + 4) → Bool ↦
              x ⟨0, by omega⟩ = true ∧ x ⟨k + 3, by omega⟩ = true) =
            Finset.univ.filter (fun x : Fin (k + 4) → Bool ↦
              IsFibonacciString x ∧ x ⟨0, by omega⟩ = true ∧ x ⟨k + 3, by omega⟩ = true) := by
          ext x; simp [fibFinset]
        have h2_eq : (fibFinset (k + 4)).filter
            (fun x : Fin (k + 4) → Bool ↦
              ¬(x ⟨0, by omega⟩ = true ∧ x ⟨k + 3, by omega⟩ = true)) =
            Finset.univ.filter (fun x : Fin (k + 4) → Bool ↦ IsLucasString x) := by
          ext x
          simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and, isLucasString_iff]
          refine ⟨fun ⟨hfib, hnot⟩ ↦ ⟨hfib, fun ⟨_, h0, hl⟩ ↦ hnot ⟨h0, hl⟩⟩,
            fun ⟨hfib, hnot⟩ ↦ ⟨hfib, fun ⟨h0, hl⟩ ↦ hnot ⟨by omega, h0, hl⟩⟩⟩
        rw [h1_eq, h2_eq, card_fibFinset, card_lucas_both_ends_true] at hpart
        have h1 : 2 * Nat.fib (k + 4 + 1) = Nat.fib (k + 4) + Nat.lucas (k + 4) :=
          Nat.two_mul_fib_succ (k + 4)
        have h2 : Nat.fib (k + 4 + 2) = Nat.fib (k + 4) + Nat.fib (k + 4 + 1) := Nat.fib_add_two
        have h3 : Nat.fib (k + 4 + 1) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
        have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
        omega

/-- The $i$-th coordinate edge set $\Theta_i(G, f)$ of a graph $G$ embedded into `{0, 1}^n` via
`f : V → (Fin n → Bool)`: all edges `s(u, v) ∈ G.edgeSet` whose endpoints differ at coordinate `i`.
-/
def coordEdgeSet {V : Type*} (G : SimpleGraph V) {n : ℕ} (f : V → (Fin n → Bool))
    (i : Fin n) : Set (Sym2 V) :=
  {e ∈ G.edgeSet |
    Sym2.lift ⟨fun u v ↦ f u i ≠ f v i, fun _ _ ↦ propext ne_comm⟩ e}

/-- Definitional unfolding of `SimpleGraph.coordEdgeSet`. -/
theorem coordEdgeSet_def {V : Type*} (G : SimpleGraph V) {n : ℕ} (f : V → (Fin n → Bool))
    (i : Fin n) :
    coordEdgeSet G f i =
      {e ∈ G.edgeSet |
        Sym2.lift ⟨fun u v ↦ f u i ≠ f v i, fun _ _ ↦ propext ne_comm⟩ e} := by
  unfold coordEdgeSet
  rfl

/-- Characterization of membership in `SimpleGraph.coordEdgeSet` for a general edge `e`. -/
theorem mem_coordEdgeSet_iff {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {f : V → (Fin n → Bool)} {i : Fin n} {e : Sym2 V} :
    e ∈ coordEdgeSet G f i ↔
      e ∈ G.edgeSet ∧ Sym2.lift ⟨fun u v ↦ f u i ≠ f v i, fun _ _ ↦ propext ne_comm⟩ e := by
  unfold coordEdgeSet
  rfl

/-- Membership characterization for `SimpleGraph.coordEdgeSet`. -/
@[simp, grind =]
theorem mem_coordEdgeSet {V : Type*} {G : SimpleGraph V} {n : ℕ} {f : V → (Fin n → Bool)}
    {i : Fin n} {u v : V} :
    s(u, v) ∈ coordEdgeSet G f i ↔ G.Adj u v ∧ f u i ≠ f v i := by
  unfold coordEdgeSet
  rfl

/-- Every coordinate edge set of `G` is a subset of `G.edgeSet`. -/
theorem coordEdgeSet_subset_edgeSet {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (f : V → (Fin n → Bool)) (i : Fin n) :
    coordEdgeSet G f i ⊆ G.edgeSet := by
  unfold coordEdgeSet
  exact fun _ he ↦ he.1

/-- Coordinate edge sets for distinct coordinates `i ≠ j` are disjoint whenever adjacent vertices
differ at a unique coordinate under `f`. -/
theorem pairwiseDisjoint_coordEdgeSet {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {f : V → (Fin n → Bool)}
    (huniq : ∀ {u v : V}, G.Adj u v → ∃! i, f u i ≠ f v i) :
    Set.PairwiseDisjoint Set.univ (coordEdgeSet G f) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro e hei hej
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_coordEdgeSet] at hei hej
    exact hij ((huniq hei.1).unique hei.2 hej.2)

private theorem ncard_coordEdgeSet_induce_hypercubeGraph {n : ℕ} (S : Set (Fin n → Bool))
    [DecidablePred (· ∈ S)] (i : Fin n)
    (hclear : ∀ {x : Fin n → Bool}, x ∈ S → Function.update x i false ∈ S) :
    (coordEdgeSet ((hypercubeGraph n).induce S) Subtype.val i).ncard =
      (Finset.univ.filter fun x : Fin n → Bool ↦ x ∈ S ∧ x i = true).card := by
  let φ : {v : S // v.val i = true} → Sym2 S :=
    fun v ↦ s(v.val, ⟨Function.update v.val.val i false, hclear v.val.property⟩)
  have hrange : Set.range φ = coordEdgeSet ((hypercubeGraph n).induce S) Subtype.val i := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_range, mem_coordEdgeSet, comap_adj, hypercubeGraph_adj]
      constructor
      · rintro ⟨w, hw⟩
        rw [Sym2.eq_iff] at hw
        rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨⟨i, ?_, ?_⟩, ?_⟩
          · simp [w.property]
          · intro j hj; simp [Function.update_of_ne hj]
          · simp [w.property]
        · refine ⟨⟨i, ?_, ?_⟩, ?_⟩
          · simp [w.property]
          · intro j hj; simp [Function.update_of_ne hj]
          · simp [w.property]
      · rintro ⟨⟨k, hne, heq⟩, hnei⟩
        have hki : k = i := by
          by_contra hki; exact hnei (heq i (Ne.symm hki))
        subst hki
        cases hu : u.val k <;> cases hv : v.val k
        · exact False.elim (hne (hu.trans hv.symm))
        · refine ⟨⟨v, hv⟩, ?_⟩
          have hu_eq : u = ⟨Function.update v.val k false, hclear v.property⟩ := by
            apply Subtype.ext; ext j
            by_cases hjk : j = k
            · subst hjk; simp [hu]
            · dsimp only; rw [Function.update_of_ne hjk]; exact heq j hjk
          rw [Sym2.eq_swap]; exact congrArg (Sym2.mk v) hu_eq.symm
        · refine ⟨⟨u, hu⟩, ?_⟩
          have hv_eq : v = ⟨Function.update u.val k false, hclear u.property⟩ := by
            apply Subtype.ext; ext j
            by_cases hjk : j = k
            · subst hjk; simp [hv]
            · dsimp only; rw [Function.update_of_ne hjk]; exact (heq j hjk).symm
          exact congrArg (Sym2.mk u) hv_eq.symm
        · exact False.elim (hne (hu.trans hv.symm))
  have hinj : Function.Injective φ := by
    intro w₁ w₂ hw
    rw [Sym2.eq_iff] at hw
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · have : w₁.val.val i = false := by
        have := congrArg (fun z ↦ z.val i) h1; simpa using this
      simp [w₁.property] at this
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    ← Finset.card_univ]
  refine Finset.card_bij (fun w _ ↦ w.val.val) ?_ ?_ ?_
  · intro w _; simp [w.val.property, w.property]
  · intro w₁ _ w₂ _ h; exact Subtype.ext (Subtype.ext h)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨⟨⟨x, hx.1⟩, hx.2⟩, Finset.mem_univ _, rfl⟩

/-- Cardinality of the $i$-th $\Theta$-class of the Fibonacci cube $\Gamma_n$:
$|\Theta_i(\Gamma_n)| = F_{i+1} F_{n-i}$ (with $0$-indexed coordinate `i : Fin n`). -/
theorem ncard_coordEdgeSet_fibonacciCube (n : ℕ) (i : Fin n) :
    (coordEdgeSet (fibonacciCube n) Subtype.val i).ncard =
      Nat.fib (i.val + 1) * Nat.fib (n - i.val) := by
  rw [fibonacciCube_def]
  refine (ncard_coordEdgeSet_induce_hypercubeGraph {x | IsFibonacciString x} i
    (fun hx ↦ hx.update_false i)).trans ?_
  have hprod : (Finset.univ.filter fun x : Fin n → Bool ↦
      x ∈ {x | IsFibonacciString x} ∧ x i = true).card =
      (fibFinset (i.val - 1) ×ˢ fibFinset (n - i.val - 2)).card := by
    refine Finset.card_bij
      (fun x _ ↦
        (fun a : Fin (i.val - 1) ↦ x ⟨a.val, by have := a.isLt; omega⟩,
         fun b : Fin (n - i.val - 2) ↦ x ⟨i.val + 2 + b.val, by have := b.isLt; omega⟩))
      ?_ ?_ ?_
    · intro x hx
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha ⟨h1, h2⟩
        have h2' : x ⟨(a.val) + 1, by have := a.isLt; omega⟩ = true := by convert h2 using 2
        exact hx.1 ⟨a.val, by have := a.isLt; omega⟩ (by dsimp; have := a.isLt; omega) ⟨h1, h2'⟩
      · simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro b hb ⟨h1, h2⟩
        have h2' : x ⟨(i.val + 2 + b.val) + 1, by have := b.isLt; omega⟩ = true := by
          convert h2 using 2
        exact hx.1 ⟨i.val + 2 + b.val, by have := b.isLt; omega⟩
          (by dsimp; have := b.isLt; omega) ⟨h1, h2'⟩
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hp := Prod.mk.inj h
      ext j
      by_cases hj1 : j.val < i.val - 1
      · exact congrFun hp.1 ⟨j.val, hj1⟩
      · by_cases hj2 : j.val < i.val
        · have hj_eq : j.val + 1 = i.val := by omega
          have hj_lt : j.val + 1 < n := by omega
          have hi_eq : (⟨j.val + 1, hj_lt⟩ : Fin n) = i := Fin.ext hj_eq
          have h1 : x₁ j = false := by
            cases hv : x₁ j
            · rfl
            · exact False.elim (hx₁.1 j hj_lt ⟨hv, hi_eq ▸ hx₁.2⟩)
          have h2 : x₂ j = false := by
            cases hv : x₂ j
            · rfl
            · exact False.elim (hx₂.1 j hj_lt ⟨hv, hi_eq ▸ hx₂.2⟩)
          exact h1.trans h2.symm
        · by_cases hj3 : j.val = i.val
          · have : j = i := Fin.ext hj3; rw [this, hx₁.2, hx₂.2]
          · by_cases hj4 : j.val < i.val + 2
            · have hj_eq : i.val + 1 = j.val := by omega
              have hi_lt : i.val + 1 < n := by omega
              have hj_eq' : (⟨i.val + 1, hi_lt⟩ : Fin n) = j := Fin.ext hj_eq
              have h1 : x₁ j = false := by
                cases hv : x₁ j
                · rfl
                · exact False.elim (hx₁.1 i hi_lt ⟨hx₁.2, hj_eq' ▸ hv⟩)
              have h2 : x₂ j = false := by
                cases hv : x₂ j
                · rfl
                · exact False.elim (hx₂.1 i hi_lt ⟨hx₂.2, hj_eq' ▸ hv⟩)
              exact h1.trans h2.symm
            · have hlt : j.val - (i.val + 2) < n - i.val - 2 := by have := j.isLt; omega
              have hj_eq : j = ⟨i.val + 2 + (⟨j.val - (i.val + 2), hlt⟩ : Fin _).val,
                  by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hj_eq]
              exact congrFun hp.2 ⟨j.val - (i.val + 2), hlt⟩
    · intro pq hpq
      rw [Finset.mem_product] at hpq
      simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      let x : Fin n → Bool := fun j ↦
        if hj1 : j.val < i.val - 1 then pq.1 ⟨j.val, hj1⟩
        else if hj2 : j.val < i.val then false
        else if hj3 : j.val = i.val then true
        else if hj4 : j.val < i.val + 2 then false
        else pq.2 ⟨j.val - (i.val + 2), by have := j.isLt; omega⟩
      refine ⟨x, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by simp [x]⟩
        intro j hj ⟨h1, h2⟩
        by_cases hj1 : j.val < i.val - 1
        · have h1' : x j = pq.1 ⟨j.val, hj1⟩ := by dsimp [x]; simp only [hj1, ↓reduceDIte]
          by_cases hs1 : j.val + 1 < i.val - 1
          · have h2' : x ⟨j.val + 1, hj⟩ = pq.1 ⟨j.val + 1, hs1⟩ := by
              dsimp [x]; simp only [hs1, ↓reduceDIte]
            rw [h1'] at h1; rw [h2'] at h2
            exact hpq.1 ⟨j.val, hj1⟩ hs1 ⟨h1, h2⟩
          · have hs2 : j.val + 1 < i.val := by omega
            have h2' : x ⟨j.val + 1, hj⟩ = false := by
              dsimp [x]; simp only [hs1, hs2, ↓reduceDIte, ↓reduceIte]
            rw [h2'] at h2; cases h2
        · by_cases hj2 : j.val < i.val
          · have h1' : x j = false := by
              dsimp [x]; simp only [hj1, hj2, ↓reduceDIte, ↓reduceIte]
            rw [h1'] at h1; cases h1
          · by_cases hj3 : j.val = i.val
            · have hs1 : ¬(j.val + 1 < i.val - 1) := by omega
              have hs2 : ¬(j.val + 1 < i.val) := by omega
              have hs3 : j.val + 1 ≠ i.val := by omega
              have hs4 : j.val + 1 < i.val + 2 := by omega
              have h2' : x ⟨j.val + 1, hj⟩ = false := by
                dsimp [x]; simp only [hs1, hs2, hs3, hs4, ↓reduceDIte, ↓reduceIte]
              rw [h2'] at h2; cases h2
            · by_cases hj4 : j.val < i.val + 2
              · have h1' : x j = false := by
                  dsimp [x]; simp only [hj1, hj2, hj3, hj4, ↓reduceDIte, ↓reduceIte]
                rw [h1'] at h1; cases h1
              · have h1' : x j = pq.2 ⟨j.val - (i.val + 2), by have := j.isLt; omega⟩ := by
                  dsimp [x]; simp only [hj1, hj2, hj3, hj4, ↓reduceDIte, ↓reduceIte]
                have hs1 : ¬(j.val + 1 < i.val - 1) := by omega
                have hs2 : ¬(j.val + 1 < i.val) := by omega
                have hs3 : j.val + 1 ≠ i.val := by omega
                have hs4 : ¬(j.val + 1 < i.val + 2) := by omega
                have hlt : j.val - (i.val + 2) + 1 < n - i.val - 2 := by omega
                have h2' : x ⟨j.val + 1, hj⟩ = pq.2 ⟨j.val - (i.val + 2) + 1, hlt⟩ := by
                  simp only [x, hs1, hs2, hs3, hs4, ↓reduceDIte]
                  exact congrArg pq.2 (Fin.ext (by dsimp; omega))
                rw [h1'] at h1; rw [h2'] at h2
                exact hpq.2 ⟨j.val - (i.val + 2), by omega⟩ hlt ⟨h1, h2⟩
      · ext a
        · have ha1 : (⟨a.val, by have := a.isLt; omega⟩ : Fin n).val < i.val - 1 := a.isLt
          simp only [x, ha1, ↓reduceDIte]
        · have ha := a.isLt
          have ha1 : ¬((⟨i.val + 2 + a.val, by omega⟩ : Fin n).val < i.val - 1) := by dsimp; omega
          have ha2 : ¬((⟨i.val + 2 + a.val, by omega⟩ : Fin n).val < i.val) := by dsimp; omega
          have ha3 : (⟨i.val + 2 + a.val, by omega⟩ : Fin n).val ≠ i.val := by dsimp; omega
          have ha4 : ¬((⟨i.val + 2 + a.val, by omega⟩ : Fin n).val < i.val + 2) := by dsimp; omega
          simp only [x, ha1, ha2, ha3, ha4, ↓reduceDIte]
          exact congrArg pq.2 (Fin.ext (by dsimp; omega))
  rw [hprod, Finset.card_product, card_fibFinset, card_fibFinset]
  have hleft : Nat.fib (i.val - 1 + 2) = Nat.fib (i.val + 1) := by
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · congr 1; omega
  have hright : Nat.fib (n - i.val - 2 + 2) = Nat.fib (n - i.val) := by
    by_cases hil : i.val + 1 = n
    · have hsub : n - i.val = 1 := by omega
      simp [hsub]
    · congr 1; omega
  rw [hleft, hright]

/-- Cardinality of the $i$-th $\Theta$-class of the Lucas cube $\Lambda_n$ for `1 ≤ n`:
$|\Theta_i(\Lambda_n)| = F_{n-1}$. -/
theorem ncard_coordEdgeSet_lucasCube {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (coordEdgeSet (lucasCube n) Subtype.val i).ncard = Nat.fib (n - 1) := by
  rw [lucasCube_def]
  refine (ncard_coordEdgeSet_induce_hypercubeGraph {x | IsLucasString x} i
    (fun hx ↦ hx.update_false i)).trans ?_
  have hrot : (Finset.univ.filter fun x : Fin n → Bool ↦
      x ∈ {x | IsLucasString x} ∧ x i = true).card =
      (Finset.univ.filter fun x : Fin n → Bool ↦
        IsLucasString x ∧ x ⟨0, hn⟩ = true).card := by
    refine Finset.card_bij
      (fun x _ (j : Fin n) ↦ x ⟨(j.val + i.val) % n, Nat.mod_lt _ hn⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.1.rotate i.val, ?_⟩
      have hidx : (⟨(0 + i.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = i :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
      rw [hidx]; exact hx.2
    · intro x₁ _ x₂ _ h
      ext j
      have hk : i.val % n < n := Nat.mod_lt _ hn
      have hidx : (⟨((j.val + (n - i.val % n)) % n + i.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
        apply Fin.ext; dsimp
        have hmod : ((j.val + (n - i.val % n)) % n + i.val) % n =
            (j.val + (n - i.val % n) + i.val % n) % n := by
          rw [Nat.add_mod ((j.val + (n - i.val % n)) % n) i.val,
            Nat.mod_mod (j.val + (n - i.val % n)) n,
            Nat.add_mod (j.val + (n - i.val % n)) (i.val % n), Nat.mod_mod i.val n]
        rw [hmod, show j.val + (n - i.val % n) + i.val % n = j.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      rw [← hidx]
      exact congrFun h ⟨(j.val + (n - i.val % n)) % n, Nat.mod_lt _ hn⟩
    · intro y hy
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      let x : Fin n → Bool := fun j ↦ y ⟨(j.val + (n - i.val % n)) % n, Nat.mod_lt _ hn⟩
      refine ⟨x, ⟨hy.1.rotate (n - i.val % n), ?_⟩, funext fun j ↦ ?_⟩
      · dsimp [x]
        have hk : i.val % n < n := Nat.mod_lt _ hn
        have hidx : (⟨(i.val + (n - i.val % n)) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := by
          apply Fin.ext; dsimp
          rw [Nat.mod_eq_of_lt i.isLt, show i.val + (n - i.val) = n by omega, Nat.mod_self]
        rw [hidx]; exact hy.2
      · dsimp [x]; congr 1; apply Fin.ext; dsimp
        have hk : i.val % n < n := Nat.mod_lt _ hn
        have hmod : ((j.val + i.val) % n + (n - i.val % n)) % n =
            (j.val + i.val % n + (n - i.val % n)) % n := by
          rw [Nat.add_mod ((j.val + i.val) % n) (n - i.val % n),
            Nat.mod_mod (j.val + i.val) n, Nat.add_mod j.val i.val,
            Nat.add_mod (j.val + i.val % n) (n - i.val % n),
            Nat.add_mod j.val (i.val % n), Nat.mod_mod i.val n]
        rw [hmod, show j.val + i.val % n + (n - i.val % n) = j.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  rw [hrot]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero =>
    have hemp : (Finset.univ.filter fun x : Fin 1 → Bool ↦
        IsLucasString x ∧ x ⟨0, hn⟩ = true) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hluc, h0⟩
      exact hluc.2 ⟨hn, h0, h0⟩
    rw [hemp, Finset.card_empty]; rfl
  | succ m =>
    cases m with
    | zero =>
      change (Finset.univ.filter fun x : Fin 2 → Bool ↦
        IsLucasString x ∧ x ⟨0, hn⟩ = true).card = 1
      rw [Finset.card_eq_one]
      refine ⟨![true, false], ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hluc, h0⟩
        ext j
        fin_cases j
        · exact h0
        · cases hx1 : x 1
          · dsimp; exact hx1
          · exact False.elim (hluc.2 ⟨hn, h0, hx1⟩)
      · rintro rfl
        refine ⟨⟨fun j hj ⟨h1, h2⟩ ↦ ?_, by rintro ⟨_, _, h1⟩; simp at h1⟩, rfl⟩
        have hj0 : j = 0 := Fin.ext (by have := j.isLt; omega); subst hj0; simp at h2
    | succ k =>
      change (Finset.univ.filter fun x : Fin (k + 3) → Bool ↦
        IsLucasString x ∧ x ⟨0, hn⟩ = true).card = Nat.fib (k + 2)
      rw [← card_fibFinset k]
      refine Finset.card_bij
        (fun x _ (j : Fin k) ↦ x ⟨j.val + 2, by have := j.isLt; omega⟩) ?_ ?_ ?_
      · intro x hx
        simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro j hj ⟨h1, h2⟩
        have h2' : x ⟨(j.val + 2) + 1, by have := j.isLt; omega⟩ = true := by convert h2 using 2
        exact hx.1.1 ⟨j.val + 2, by have := j.isLt; omega⟩
          (by dsimp; have := j.isLt; omega) ⟨h1, h2'⟩
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        ext j
        by_cases hj0 : j.val = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this, hx₁.2, hx₂.2]
        · by_cases hj1 : j.val = 1
          · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj_eq]
            have h1 : x₁ ⟨1, by omega⟩ = false := by
              cases hv : x₁ ⟨1, by omega⟩
              · rfl
              · exact False.elim (hx₁.1.1 ⟨0, by omega⟩ (by dsimp; omega) ⟨hx₁.2, hv⟩)
            have h2 : x₂ ⟨1, by omega⟩ = false := by
              cases hv : x₂ ⟨1, by omega⟩
              · rfl
              · exact False.elim (hx₂.1.1 ⟨0, by omega⟩ (by dsimp; omega) ⟨hx₂.2, hv⟩)
            exact h1.trans h2.symm
          · by_cases hjl : j.val = k + 2
            · have hj_eq : j = ⟨k + 2, by omega⟩ := Fin.ext hjl; rw [hj_eq]
              have h1 : x₁ ⟨k + 2, by omega⟩ = false := by
                cases hv : x₁ ⟨k + 2, by omega⟩
                · rfl
                · exact False.elim (hx₁.1.2 ⟨by omega, hx₁.2, hv⟩)
              have h2 : x₂ ⟨k + 2, by omega⟩ = false := by
                cases hv : x₂ ⟨k + 2, by omega⟩
                · rfl
                · exact False.elim (hx₂.1.2 ⟨by omega, hx₂.2, hv⟩)
              exact h1.trans h2.symm
            · have hj_lt : j.val - 2 < k := by have := j.isLt; omega
              have hj_eq : j = ⟨(⟨j.val - 2, hj_lt⟩ : Fin k).val + 2, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hj_eq]
              exact congrFun h ⟨j.val - 2, hj_lt⟩
      · intro y hy
        simp only [fibFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        let x : Fin (k + 3) → Bool := fun j ↦
          if hj0 : j.val = 0 then true
          else if hj1 : j.val = 1 then false
          else if hjl : j.val = k + 2 then false
          else y ⟨j.val - 2, by have := j.isLt; omega⟩
        have hx1 : ∀ (j : Fin (k + 3)), j.val = 1 → x j = false := fun j hj ↦ by
          dsimp [x]; split_ifs; all_goals first | rfl | omega
        have hxl : ∀ (j : Fin (k + 3)), j.val = k + 2 → x j = false := fun j hj ↦ by
          dsimp [x]; split_ifs; all_goals first | rfl | omega
        refine ⟨x, ⟨⟨?_, ?_⟩, by simp [x]⟩, funext fun a ↦ ?_⟩
        · intro j hj ⟨h1, h2⟩
          by_cases hj0 : j.val = 0
          · have hs1 : (⟨j.val + 1, hj⟩ : Fin (k + 3)).val = 1 := by dsimp; omega
            rw [hx1 _ hs1] at h2; cases h2
          · by_cases hj1 : j.val = 1
            · rw [hx1 j hj1] at h1; cases h1
            · by_cases hjk : j.val = k + 1
              · have hsl : (⟨j.val + 1, hj⟩ : Fin (k + 3)).val = k + 2 := by dsimp; omega
                rw [hxl _ hsl] at h2; cases h2
              · have hlt : j.val - 2 + 1 < k := by omega
                have h1' : x j = y ⟨j.val - 2, by omega⟩ := by
                  dsimp [x]; split_ifs; all_goals first | rfl | omega
                have hs0 : ¬((⟨j.val + 1, hj⟩ : Fin (k + 3)).val = 0) := by dsimp; omega
                have hs1 : ¬((⟨j.val + 1, hj⟩ : Fin (k + 3)).val = 1) := by dsimp; omega
                have hsl : ¬((⟨j.val + 1, hj⟩ : Fin (k + 3)).val = k + 2) := by dsimp; omega
                have h2' : x ⟨j.val + 1, hj⟩ = y ⟨j.val - 2 + 1, hlt⟩ := by
                  simp only [x, hs0, hs1, hsl, ↓reduceDIte]
                  congr 1; apply Fin.ext; dsimp; omega
                rw [h1'] at h1; rw [h2'] at h2
                exact hy ⟨j.val - 2, by omega⟩ hlt ⟨h1, h2⟩
        · rintro ⟨_, _, hlast⟩; simp [x] at hlast
        · have ha := a.isLt
          have ha0 : ¬((⟨a.val + 2, by omega⟩ : Fin (k + 3)).val = 0) := by dsimp; omega
          have ha1 : ¬((⟨a.val + 2, by omega⟩ : Fin (k + 3)).val = 1) := by dsimp; omega
          have hal : ¬((⟨a.val + 2, by omega⟩ : Fin (k + 3)).val = k + 2) := by dsimp; omega
          simp only [x, ha0, ha1, hal, ↓reduceDIte]
          exact congrArg y (Fin.ext (Nat.add_sub_cancel a.val 2))

end Enumeration

end SimpleGraph
