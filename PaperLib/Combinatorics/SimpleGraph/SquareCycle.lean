/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChipFiring.CriticalGroup
public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Combinatorics.SimpleGraph.Circulant

import PaperLib.Data.Int.Lucas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Square Cycle Graphs and Their Critical Groups (Hou–Woo–Chen Theorem)

Formalization of the square cycle graph $C_n^2 = \mathrm{circulantGraph}\{1, 2\}$ on `Fin n`
and the **Hou–Woo–Chen (2006)** classification of its critical group (sandpile / Jacobian group):
1. **Graph and multigraph Laplacian**: `SimpleGraph.squareCycleGraph n`
   (`circulantGraph {1, 2}`, connected for `3 ≤ n`, `4`-regular for `5 ≤ n`), `4`-regular
   multigraph Laplacian `SimpleGraph.squareCycleLapMatrix n`, and
   `(squareCycleGraph n).lapMatrix ℤ = squareCycleLapMatrix n` for `n ≥ 5`.
2. **`3 × 3` presentation (`n ≥ 3`)**: cyclic-difference reduction to
   `SimpleGraph.squareCycleRecVec` and `SimpleGraph.squareCycleRedMatrix n` (`det = n * F_n^2`).
3. **`5`-adic divisibility and SNF**: Lucas closed forms for `5 * a_n, 5 * b_n`, exact
   divisibility `Nat.gcd n (Nat.fib n) ∣ a_n, b_n`, and SNF of `squareCycleRedMatrix n`.
4. **Classification, order, and non-cyclicity**: isomorphism with `ZMod (Nat.gcd n (Nat.fib n)) ×
   ZMod (Nat.fib n) × ZMod (n * Nat.fib n / Nat.gcd n (Nat.fib n))` for `n ≥ 3` (multigraph) and
   `n ≥ 5` (simple graph), order `n * (Nat.fib n)^2`, and non-cyclicity.
5. **Witnesses and sharpness**: `n = 5` (`K_5`, `(ZMod 5)^3`, order `125`), `n = 4` (`K_4`, order
   `16 ≠ 36`), `n = 3` multigraph (`12`, non-cyclic), and `n = 2` multigraph (`ZMod 2`).

Reference: Y. Hou, C. Woo, and P. Chen, *On the sandpile group of the square cycle $C_n^2$*,
Linear Algebra Appl. **418** (2006), 457–467.

## References

* Krisztián Dsupin, Szabolcs Tengely, *Discrete logarithm problem in some families of sandpile
  groups*, arXiv:2011.08296 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Matrix

/-! ### 1. Square Cycle Graph and Multigraph Laplacian -/

section SquareCycleDefs

/-- The square cycle graph `C_n^2 = circulantGraph {1, 2}` on `Fin n` (`⊥` for `n = 0`). -/
def squareCycleGraph : (n : ℕ) → SimpleGraph (Fin n)
  | 0 => ⊥
  | n + 1 => circulantGraph ({1, 2} : Set (Fin (n + 1)))

/-- On `Fin 0`, `squareCycleGraph 0 = ⊥`. -/
@[simp] theorem squareCycleGraph_zero : squareCycleGraph 0 = ⊥ := by rfl

/-- Definitional equation for `SimpleGraph.squareCycleGraph` when `NeZero n`. -/
theorem squareCycleGraph_def (n : ℕ) [NeZero n] :
    squareCycleGraph n = circulantGraph ({1, 2} : Set (Fin n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n); rfl

/-- Adjacency characterization for `SimpleGraph.squareCycleGraph`. -/
@[simp, grind =] theorem squareCycleGraph_adj {n : ℕ} [NeZero n] {u v : Fin n} :
    (squareCycleGraph n).Adj u v ↔
      u ≠ v ∧ (u - v ∈ ({1, 2} : Set (Fin n)) ∨ v - u ∈ ({1, 2} : Set (Fin n))) := by
  rw [squareCycleGraph_def, circulantGraph_adj]

/-- Decidable adjacency instance for `SimpleGraph.squareCycleGraph`. -/
instance instDecidableRelSquareCycleGraphAdj (n : ℕ) : DecidableRel (squareCycleGraph n).Adj :=
  match n with
  | 0 => fun u _ ↦ Fin.elim0 u
  | m + 1 => fun u v ↦
      decidable_of_iff (u ≠ v ∧ ((u - v = 1 ∨ u - v = 2) ∨ (v - u = 1 ∨ v - u = 2)))
        (by simp [squareCycleGraph_adj])

private lemma fin_val_one {n : ℕ} [NeZero n] (hn : 1 < n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one' n]; exact Nat.mod_eq_of_lt hn

private lemma fin_val_two {n : ℕ} [NeZero n] (hn : 2 < n) : (2 : Fin n).val = 2 := by
  change 2 % n = 2; exact Nat.mod_eq_of_lt hn

/-- For every `n ≥ 3`, `squareCycleGraph n` is connected. -/
theorem squareCycleGraph_connected {n : ℕ} (hn : 3 ≤ n) : (squareCycleGraph n).Connected := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 := fin_val_one (by omega)
  have h1ne : (1 : Fin n) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [h1, Fin.val_zero] at hv; omega
  refine Connected.mk fun u v ↦ ?_
  suffices h : ∀ w : Fin n, (squareCycleGraph n).Reachable 0 w from (h u).symm.trans (h v)
  rintro ⟨k, hk⟩; induction k with
  | zero => exact Reachable.refl _
  | succ k ih =>
    refine (ih (by omega)).trans (Adj.reachable ?_)
    have hs : (⟨k + 1, hk⟩ : Fin n) = ⟨k, by omega⟩ + 1 :=
      Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hk])
    rw [hs, squareCycleGraph_adj]
    refine ⟨fun h ↦ h1ne ?_, Or.inr (Or.inl (by abel))⟩
    have h' := congrArg (· - (⟨k, by omega⟩ : Fin n)) h.symm
    rwa [add_sub_cancel_left, sub_self] at h'

/-- For every `n ≥ 5`, every vertex of `squareCycleGraph n` has degree `4`. -/
theorem squareCycleGraph_degree {n : ℕ} (hn : 5 ≤ n) (v : Fin n) :
    (squareCycleGraph n).degree v = 4 := by
  have : NeZero n := ⟨by omega⟩
  have h1 := fin_val_one (n := n) (by omega); have h2 := fin_val_two (n := n) (by omega)
  have hn1 : (-1 : Fin n).val = n - 1 := by rw [Fin.val_neg' 1, h1, Nat.mod_eq_of_lt (by omega)]
  have hn2 : (-2 : Fin n).val = n - 2 := by rw [Fin.val_neg' 2, h2, Nat.mod_eq_of_lt (by omega)]
  have hne {a b : Fin n} (hab : a.val ≠ b.val) : v + a ≠ v + b := fun h ↦
    hab (congrArg Fin.val (add_left_cancel h))
  have h0ne {a : Fin n} (ha : a.val ≠ 0) : v ≠ v + a := by
    simpa using hne (a := 0) (b := a) (by rw [Fin.val_zero]; exact ha.symm)
  have hset : (squareCycleGraph n).neighborFinset v = {v + 1, v + 2, v + (-1), v + (-2)} := by
    ext w; simp only [mem_neighborFinset, squareCycleGraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, (h | h) | (h | h)⟩
      · exact Or.inr <| Or.inr <| Or.inl (by rw [← h]; abel)
      · exact Or.inr <| Or.inr <| Or.inr (by rw [← h]; abel)
      · exact Or.inl (by rw [← h]; abel)
      · exact Or.inr <| Or.inl (by rw [← h]; abel)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨h0ne (by omega), Or.inr (Or.inl (by abel))⟩
      · exact ⟨h0ne (by omega), Or.inr (Or.inr (by abel))⟩
      · exact ⟨h0ne (by omega), Or.inl (Or.inl (by abel))⟩
      · exact ⟨h0ne (by omega), Or.inl (Or.inr (by abel))⟩
  have h10 : v + 1 ∉ ({v + 2, v + (-1), v + (-2)} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (by omega), hne (by omega), hne (by omega)⟩
  have h20 : v + 2 ∉ ({v + (-1), v + (-2)} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (by omega), hne (by omega)⟩
  have h30 : v + (-1) ∉ ({v + (-2)} : Finset (Fin n)) := by
    simp only [Finset.mem_singleton]; exact hne (by omega)
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem h10,
    Finset.card_insert_of_notMem h20, Finset.card_insert_of_notMem h30, Finset.card_singleton]

/-- For every `n ≥ 5`, `squareCycleGraph n` is `4`-regular. -/
theorem squareCycleGraph_isRegularOfDegree {n : ℕ} (hn : 5 ≤ n) :
    (squareCycleGraph n).IsRegularOfDegree 4 := fun v ↦ squareCycleGraph_degree hn v

/-- First row of the `4`-regular multigraph Laplacian of `C_n^2`. -/
def squareCycleLapRow : (n : ℕ) → Fin n → ℤ
  | 0 => Fin.elim0
  | n + 1 => fun j : Fin (n + 1) ↦
      (if j = 0 then 4 else 0) - (if j = 1 then 1 else 0) -
        (if j = -1 then 1 else 0) - (if j = 2 then 1 else 0) - (if j = -2 then 1 else 0)

/-- On `Fin 0`, `squareCycleLapRow 0 = Fin.elim0`. -/
@[simp] theorem squareCycleLapRow_zero : squareCycleLapRow 0 = Fin.elim0 := by rfl

/-- Definitional equation for `SimpleGraph.squareCycleLapRow` when `NeZero n`. -/
theorem squareCycleLapRow_def (n : ℕ) [NeZero n] :
    squareCycleLapRow n = fun j : Fin n ↦
      (if j = 0 then 4 else 0) - (if j = 1 then 1 else 0) -
        (if j = -1 then 1 else 0) - (if j = 2 then 1 else 0) - (if j = -2 then 1 else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n); rfl

/-- Entry formula for `SimpleGraph.squareCycleLapRow`. -/
@[simp, grind =] theorem squareCycleLapRow_apply {n : ℕ} [NeZero n] (j : Fin n) :
    squareCycleLapRow n j =
      (if j = 0 then 4 else 0) - (if j = 1 then 1 else 0) -
        (if j = -1 then 1 else 0) - (if j = 2 then 1 else 0) - (if j = -2 then 1 else 0) := by
  rw [squareCycleLapRow_def]

/-- Symmetry `squareCycleLapRow n (-j) = squareCycleLapRow n j`. -/
theorem squareCycleLapRow_neg (n : ℕ) (j : Fin n) :
    squareCycleLapRow n (-j) = squareCycleLapRow n j := by
  have : NeZero n := j.neZero
  simp only [squareCycleLapRow_apply, neg_eq_iff_eq_neg, neg_zero, neg_neg]; ring

/-- The entries of `squareCycleLapRow n` sum to `0` whenever `NeZero n`. -/
theorem sum_squareCycleLapRow (n : ℕ) [NeZero n] :
    ∑ j : Fin n, squareCycleLapRow n j = 0 := by
  simp only [squareCycleLapRow_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]; ring

/-- The `4`-regular multigraph Laplacian matrix of `C_n^2`. -/
def squareCycleLapMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.rowCirculant (squareCycleLapRow n)

/-- Definitional equation for `SimpleGraph.squareCycleLapMatrix`. -/
theorem squareCycleLapMatrix_def (n : ℕ) :
    squareCycleLapMatrix n = Matrix.rowCirculant (squareCycleLapRow n) := by rfl

/-- Entry formula for `SimpleGraph.squareCycleLapMatrix`. -/
@[simp, grind =] theorem squareCycleLapMatrix_apply (n : ℕ) (i j : Fin n) :
    squareCycleLapMatrix n i j = squareCycleLapRow n (j - i) := by rfl

/-- `squareCycleLapMatrix n` is symmetric for every `n : ℕ`. -/
theorem isSymm_squareCycleLapMatrix (n : ℕ) : (squareCycleLapMatrix n).IsSymm := by
  rcases eq_or_ne n 0 with rfl | hn0
  · ext i; exact Fin.elim0 i
  · have : NeZero n := ⟨hn0⟩; ext i j
    simp only [transpose_apply, squareCycleLapMatrix_apply]
    rw [← neg_sub j i, squareCycleLapRow_neg]

/-- The all-ones vector lies in the kernel of `squareCycleLapMatrix n`. -/
theorem squareCycleLapMatrix_mulVec_one (n : ℕ) [NeZero n] :
    squareCycleLapMatrix n *ᵥ (1 : Fin n → ℤ) = 0 := by
  ext i
  simp only [mulVec, dotProduct, squareCycleLapMatrix_apply, Pi.one_apply, mul_one, Pi.zero_apply]
  rw [Fintype.sum_equiv (Equiv.subRight i) (fun j ↦ squareCycleLapRow n (j - i))
    (squareCycleLapRow n) fun _ ↦ rfl]
  exact sum_squareCycleLapRow n

/-- Every vector in the column space of `squareCycleLapMatrix n` has zero coordinate sum. -/
theorem sum_squareCycleLapMatrix_mulVec (n : ℕ) (v : Fin n → ℤ) :
    ∑ i : Fin n, (squareCycleLapMatrix n *ᵥ v) i = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have : NeZero n := ⟨hn0⟩; simp only [mulVec, dotProduct, squareCycleLapMatrix_apply]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, Fintype.sum_equiv (Equiv.subLeft j)
      (fun i ↦ squareCycleLapRow n (j - i)) (squareCycleLapRow n) fun _ ↦ rfl,
      sum_squareCycleLapRow n, zero_mul]

/-- For every `n ≥ 5`, `(squareCycleGraph n).lapMatrix ℤ = squareCycleLapMatrix n`. -/
theorem lapMatrix_squareCycleGraph_eq {n : ℕ} (hn : 5 ≤ n) :
    (squareCycleGraph n).lapMatrix ℤ = squareCycleLapMatrix n := by
  have : NeZero n := ⟨by omega⟩; have h0 : (0 : Fin n).val = 0 := Fin.val_zero _
  have h1 := fin_val_one (n := n) (by omega); have h2 := fin_val_two (n := n) (by omega)
  have hn1 : (-1 : Fin n).val = n - 1 := by
    rw [Fin.val_neg' (1 : Fin n), h1, Nat.mod_eq_of_lt (by omega)]
  have hn2 : (-2 : Fin n).val = n - 2 := by
    rw [Fin.val_neg' (2 : Fin n), h2, Nat.mod_eq_of_lt (by omega)]
  ext i j
  simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, adjMatrix_apply,
    squareCycleLapMatrix_apply, squareCycleLapRow_apply]
  rcases eq_or_ne i j with rfl | hij
  · have hne (a : Fin n) (ha : a.val ≠ 0) : (0 : Fin n) ≠ a := Fin.ne_of_val_ne ha.symm
    simp [squareCycleGraph_degree hn, hne 1 (by rw [h1]; omega),
      hne (-1) (by rw [hn1]; omega), hne 2 (by rw [h2]; omega), hne (-2) (by rw [hn2]; omega)]
  · have hd0 : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
    simp only [hij, ↓reduceIte, zero_sub, hd0]
    by_cases hadj : (squareCycleGraph n).Adj i j
    · simp only [hadj, ↓reduceIte]; rw [squareCycleGraph_adj] at hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hadj
      have hd : j - i = 1 ∨ j - i = 2 ∨ j - i = -1 ∨ j - i = -2 := by
        rcases hadj.2 with (h | h) | (h | h) <;>
          [exact Or.inr (Or.inr (Or.inl (by rw [← h]; abel)));
           exact Or.inr (Or.inr (Or.inr (by rw [← h]; abel)));
           exact Or.inl h; exact Or.inr (Or.inl h)]
      rcases hd with hd | hd | hd | hd <;>
        (simp only [hd, Fin.ext_iff, h1, h2, hn1, hn2]; split_ifs <;> omega)
    · simp only [hadj, ↓reduceIte, neg_zero]; rw [squareCycleGraph_adj] at hadj; push Not at hadj
      have hne' := hadj hij
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne'
      have hdn1 : j - i ≠ -1 := fun h ↦ hne'.1.1 (by rw [← neg_sub j i, h, neg_neg])
      have hdn2 : j - i ≠ -2 := fun h ↦ hne'.1.2 (by rw [← neg_sub j i, h, neg_neg])
      simp [hne'.2.1, hne'.2.2, hdn1, hdn2]

end SquareCycleDefs

/-! ### 2. Recurrence Vectors, Closed Forms, and `3 × 3` Presentation (`n ≥ 3`) -/

section ThreeByThreePresentation

/-- Third-order recurrence vectors `w_k ∈ ℤ^3` encoding the chip-firing quotient relations of
`C_n^2`: `w_0 = e_0`, `w_1 = e_1`, `w_2 = e_2`, and `w_{k+3} = w_k + 2 w_{k+1} - 2 w_{k+2}`. -/
def squareCycleRecVec : ℕ → Fin 3 → ℤ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | k + 3 => squareCycleRecVec k + 2 • squareCycleRecVec (k + 1) - 2 • squareCycleRecVec (k + 2)

/-- Base value `squareCycleRecVec 0 = ![1, 0, 0]`. -/
@[simp, grind =] theorem squareCycleRecVec_zero : squareCycleRecVec 0 = ![1, 0, 0] := by rfl

/-- Base value `squareCycleRecVec 1 = ![0, 1, 0]`. -/
@[simp, grind =] theorem squareCycleRecVec_one : squareCycleRecVec 1 = ![0, 1, 0] := by rfl

/-- Base value `squareCycleRecVec 2 = ![0, 0, 1]`. -/
@[simp, grind =] theorem squareCycleRecVec_two : squareCycleRecVec 2 = ![0, 0, 1] := by rfl

/-- Recurrence relation `w_{k+3} = w_k + 2 • w_{k+1} - 2 • w_{k+2}`. -/
@[simp, grind =] theorem squareCycleRecVec_add_three (k : ℕ) :
    squareCycleRecVec (k + 3) =
      squareCycleRecVec k + 2 • squareCycleRecVec (k + 1) - 2 • squareCycleRecVec (k + 2) := by
  rfl

/-- Definitional characterization of `SimpleGraph.squareCycleRecVec`. -/
theorem squareCycleRecVec_def (k : ℕ) : squareCycleRecVec k = match k with
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1]
  | m + 3 => squareCycleRecVec m + 2 • squareCycleRecVec (m + 1) -
      2 • squareCycleRecVec (m + 2) := by rcases k with _ | _ | _ | m <;> rfl

private theorem threeStepInduction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (hstep : ∀ k, P k → P (k + 1) → P (k + 2) → P (k + 3)) (k : ℕ) : P k :=
  (Nat.rec (motive := fun n ↦ P n ∧ P (n + 1) ∧ P (n + 2)) ⟨h0, h1, h2⟩
    (fun n ih ↦ ⟨ih.2.1, ih.2.2, hstep n ih.1 ih.2.1 ih.2.2⟩) k).1

private lemma fin_three_ext {α : Type*} {u v : Fin 3 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v :=
  funext fun j ↦ by fin_cases j <;> assumption

private lemma int_fib_add_two (k : ℕ) :
    (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by exact_mod_cast Nat.fib_add_two

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
  rw [← mul_pow]; norm_num

/-- Coordinate sum invariant: `w_k(0) + w_k(1) + w_k(2) = 1` for all `k : ℕ`. -/
theorem sum_squareCycleRecVec (k : ℕ) :
    squareCycleRecVec k 0 + squareCycleRecVec k 1 + squareCycleRecVec k 2 = 1 := by
  induction k using threeStepInduction with
  | h0 => decide | h1 => decide | h2 => decide
  | hstep k ih0 ih1 ih2 =>
    simp only [squareCycleRecVec_add_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; linarith

/-- Closed form `squareCycleRecVec (k + 1) 2 = (-1)^(k + 1) * F_{k + 1} * F_k`. -/
theorem squareCycleRecVec_apply_two (k : ℕ) :
    squareCycleRecVec (k + 1) 2 =
      (-1 : ℤ) ^ (k + 1) * (Nat.fib (k + 1) : ℤ) * (Nat.fib k : ℤ) := by
  induction k using threeStepInduction with
  | h0 => decide | h1 => decide | h2 => decide
  | hstep k ih0 ih1 ih2 =>
    rw [show k + 3 + 1 = (k + 1) + 3 by omega, squareCycleRecVec_add_three]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    rw [ih0, ih1, ih2, int_fib_add_two (k + 2), int_fib_add_two (k + 1), int_fib_add_two k]
    simp only [pow_add]; ring

/-- Closed form `squareCycleRecVec (k + 2) 1 = (-1)^(k + 3) * F_{k + 2} * F_k`. -/
theorem squareCycleRecVec_apply_one (k : ℕ) :
    squareCycleRecVec (k + 2) 1 =
      (-1 : ℤ) ^ (k + 3) * (Nat.fib (k + 2) : ℤ) * (Nat.fib k : ℤ) := by
  induction k using threeStepInduction with
  | h0 => decide | h1 => decide | h2 => decide
  | hstep k ih0 ih1 ih2 =>
    rw [show k + 3 + 2 = (k + 2) + 3 by omega, squareCycleRecVec_add_three]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    rw [ih0, ih1, ih2, int_fib_add_two (k + 3), int_fib_add_two (k + 2),
      int_fib_add_two (k + 1), int_fib_add_two k]
    simp only [pow_add]; ring

/-- The reduced `3 × 3` presentation matrix `M_red(n)` for the critical group of `C_n^2`. -/
def squareCycleRedMatrix (n : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(n : ℤ), 0, 0; ∑ k ∈ Finset.range n, squareCycleRecVec k 1, (Nat.fib n : ℤ), 0;
    ∑ k ∈ Finset.range n, squareCycleRecVec k 2, 0, (Nat.fib n : ℤ)]

/-- Definitional equation for `SimpleGraph.squareCycleRedMatrix`. -/
theorem squareCycleRedMatrix_def (n : ℕ) : squareCycleRedMatrix n =
    !![(n : ℤ), 0, 0; ∑ k ∈ Finset.range n, squareCycleRecVec k 1, (Nat.fib n : ℤ), 0;
      ∑ k ∈ Finset.range n, squareCycleRecVec k 2, 0, (Nat.fib n : ℤ)] := by rfl

/-- Entry characterization for `SimpleGraph.squareCycleRedMatrix`. -/
@[simp, grind =] theorem squareCycleRedMatrix_apply (n : ℕ) (i j : Fin 3) :
    squareCycleRedMatrix n i j =
      (!![(n : ℤ), 0, 0; ∑ k ∈ Finset.range n, squareCycleRecVec k 1, (Nat.fib n : ℤ), 0;
        ∑ k ∈ Finset.range n, squareCycleRecVec k 2, 0, (Nat.fib n : ℤ)] :
          Matrix (Fin 3) (Fin 3) ℤ) i j := by rfl

/-- Determinant of `SimpleGraph.squareCycleRedMatrix n`. -/
@[simp] theorem det_squareCycleRedMatrix (n : ℕ) :
    (squareCycleRedMatrix n).det = (n : ℤ) * (Nat.fib n : ℤ) ^ 2 := by
  rw [squareCycleRedMatrix_def, Matrix.det_fin_three]; simp [sq]; ring

/-- For `n ≥ 3`, `squareCycleRedMatrix n` has strictly positive determinant. -/
theorem det_squareCycleRedMatrix_pos {n : ℕ} (hn : 3 ≤ n) : 0 < (squareCycleRedMatrix n).det := by
  rw [det_squareCycleRedMatrix]; have hf : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega); positivity

private lemma squareCycleLapMatrix_mulVec_single {n : ℕ} [NeZero n] (k : Fin n) :
    squareCycleLapMatrix n *ᵥ Pi.single k 1 =
      (4 : ℤ) • Pi.single k 1 - Pi.single (k - 1) 1 - Pi.single (k + 1) 1 -
        Pi.single (k - 2) 1 - Pi.single (k + 2) 1 := by
  ext i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, col_apply,
    squareCycleLapMatrix_apply, squareCycleLapRow_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  have hiff (a : Fin n) : (k - i = a) ↔ i = k - a :=
    ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
  simp only [hiff, sub_zero, sub_neg_eq_add]; split_ifs <;> ring

private lemma fib_cassini_step (k : ℕ) :
    (-1 : ℤ) ^ k * ((Nat.fib (k + 1) : ℤ) ^ 2 - Nat.fib k * Nat.fib (k + 1) -
      (Nat.fib k : ℤ) ^ 2) = 1 := by
  have hcass : (Nat.fib (k + 2) : ℤ) * Nat.fib k - (Nat.fib (k + 1) : ℤ) ^ 2 =
      (-1 : ℤ) ^ (k + 1) := by exact_mod_cast Nat.fib_add_two_mul_fib_sub_sq k
  have hpow : (-1 : ℤ) ^ k * (-1 : ℤ) ^ (k + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, neg_one_pow_mul_self k, one_mul]
  have hc := congrArg ((-1 : ℤ) ^ k * ·) hcass; rw [int_fib_add_two k, hpow] at hc
  linear_combination -hc

private lemma squareCycleRecVec_two_add_sub {n : ℕ} (hn : 2 ≤ n) :
    squareCycleRecVec (n + 2) - squareCycleRecVec 2 =
      (-3 : ℤ) • (squareCycleRecVec (n + 1) - squareCycleRecVec 1) -
        (squareCycleRecVec n - squareCycleRecVec 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1eq := (fib_cassini_step m).symm
  have h1 : (squareCycleRecVec (m + 2 + 2) - squareCycleRecVec 2) 1 =
      ((-3 : ℤ) • (squareCycleRecVec (m + 2 + 1) - squareCycleRecVec 1) -
        (squareCycleRecVec (m + 2) - squareCycleRecVec 0)) 1 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, show squareCycleRecVec 2 1 = 0 by decide,
      show squareCycleRecVec 1 1 = 1 by decide, show squareCycleRecVec 0 1 = 0 by decide]
    rw [show m + 2 + 2 = (m + 2) + 2 from rfl, squareCycleRecVec_apply_one (m + 2),
      show m + 2 + 1 = (m + 1) + 2 by omega, squareCycleRecVec_apply_one (m + 1),
      squareCycleRecVec_apply_one m, int_fib_add_two (m + 2), int_fib_add_two (m + 1),
      int_fib_add_two m]
    simp only [pow_add]; linear_combination -(3 : ℤ) * h1eq
  have h2 : (squareCycleRecVec (m + 2 + 2) - squareCycleRecVec 2) 2 =
      ((-3 : ℤ) • (squareCycleRecVec (m + 2 + 1) - squareCycleRecVec 1) -
        (squareCycleRecVec (m + 2) - squareCycleRecVec 0)) 2 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, show squareCycleRecVec 2 2 = 1 by decide,
      show squareCycleRecVec 1 2 = 0 by decide, show squareCycleRecVec 0 2 = 0 by decide]
    rw [show m + 2 + 2 = (m + 3) + 1 by omega, squareCycleRecVec_apply_two (m + 3),
      show m + 2 + 1 = (m + 2) + 1 by omega, squareCycleRecVec_apply_two (m + 2),
      show m + 2 = (m + 1) + 1 by omega, squareCycleRecVec_apply_two (m + 1),
      show m + 3 + 1 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega,
      show m + 1 + 1 = m + 2 by omega, int_fib_add_two (m + 2), int_fib_add_two (m + 1),
      int_fib_add_two m]
    simp only [pow_add]; linear_combination -h1eq
  refine fin_three_ext ?_ h1 h2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  linarith [sum_squareCycleRecVec (m + 2 + 2), sum_squareCycleRecVec (m + 2 + 1),
    sum_squareCycleRecVec (m + 2), sum_squareCycleRecVec 0, sum_squareCycleRecVec 1,
    sum_squareCycleRecVec 2]

private def sqDiffLin (n : ℕ) [NeZero n] : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) where
  toFun u i := u (i - 1) - u i
  map_add' u v := funext fun i ↦ by simp; ring
  map_smul' c u := funext fun i ↦ by simp; ring

private def sqRelVec (n : ℕ) [NeZero n] (k : Fin n) : Fin n → ℤ :=
  Pi.single (k + 3) 1 + (2 : ℤ) • Pi.single (k + 2) 1 -
    (2 : ℤ) • Pi.single (k + 1) 1 - Pi.single k 1

private lemma sqDiffLin_quot_equiv {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Nonempty ((degZeroDivisors (Fin n) ⧸
      (LinearMap.range (squareCycleLapMatrix n).mulVecLin).toAddSubgroup.comap
        (degZeroDivisors (Fin n)).subtype) ≃+
      ((Fin n → ℤ) ⧸
        (Submodule.span ℤ (insert (1 : Fin n → ℤ) (Set.range (sqRelVec n)))).toAddSubgroup)) := by
  let L := squareCycleLapMatrix n; let Φ := sqDiffLin n
  have hΦ_sum : ∀ u, ∑ i : Fin n, Φ u i = 0 := fun u ↦ by
    change ∑ i : Fin n, (u (i - 1) - u i) = 0
    rw [Finset.sum_sub_distrib, Fintype.sum_equiv (Equiv.subRight (1 : Fin n))
      (fun i ↦ u (i - 1)) u fun _ ↦ rfl, sub_self]
  let Φ₀ : (Fin n → ℤ) →+ degZeroDivisors (Fin n) :=
    { toFun := fun u ↦ ⟨Φ u, mem_degZeroDivisors_iff.mpr (by rw [divisorDeg_def]; exact hΦ_sum u)⟩
      map_zero' := Subtype.ext Φ.map_zero, map_add' := fun u v ↦ Subtype.ext (Φ.map_add u v) }
  have hΦ₀_surj : Function.Surjective Φ₀ := fun ⟨D, hD⟩ ↦ by
    have hD_sum : ∑ i : Fin n, D i = 0 := by
      rw [← divisorDeg_def]; exact mem_degZeroDivisors_iff.mp hD
    let D' : ℕ → ℤ := fun r ↦ D ⟨r % n, Nat.mod_lt _ (NeZero.pos n)⟩
    have hDi (j : Fin n) : D' j.val = D j := congrArg D (Fin.ext (Nat.mod_eq_of_lt j.isLt))
    refine ⟨fun m ↦ -∑ r ∈ Finset.range (m.val + 1), D' r, Subtype.ext (funext fun i ↦ ?_)⟩
    change (-∑ r ∈ Finset.range ((i - 1).val + 1), D' r) -
      (-∑ r ∈ Finset.range (i.val + 1), D' r) = D i
    rcases eq_or_ne i 0 with rfl | hi0
    · have hrn : ((0 : Fin n) - 1).val + 1 = n := by
        rw [zero_sub, Fin.val_neg' (1 : Fin n), fin_val_one (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [hrn, ← Fin.sum_univ_eq_sum_range, Finset.sum_congr rfl fun r _ ↦ hDi r, hD_sum,
        Fin.val_zero, Finset.sum_range_one, show D' 0 = D 0 from hDi 0]; ring
    · rw [Fin.val_sub_one_of_ne_zero hi0,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)),
        Finset.sum_range_succ D' i.val, hDi i]; ring
  have hΦ_ker : ∀ u : Fin n → ℤ, Φ u = 0 → ∃ c : ℤ, u = fun _ ↦ c := fun u hu ↦ by
    suffices ∀ k (hk : k < n), u ⟨k, hk⟩ = u 0 from ⟨u 0, funext fun j ↦ this j.val j.isLt⟩
    intro k; induction k with
    | zero => exact fun _ ↦ rfl
    | succ k ih =>
      intro hk
      have h1 : u (⟨k + 1, hk⟩ - 1) - u ⟨k + 1, hk⟩ = 0 := congrFun hu ⟨k + 1, hk⟩
      rw [show (⟨k + 1, hk⟩ - 1 : Fin n) = ⟨k, by omega⟩ from
        Fin.ext (by rw [Fin.val_sub_one_of_ne_zero (by simp [Fin.ext_iff])]; simp),
        sub_eq_zero] at h1
      exact h1.symm.trans (ih (by omega))
  have hΦ_single (m : Fin n) : Φ (Pi.single m 1) = Pi.single (m + 1) 1 - Pi.single m 1 := by
    ext i; simp only [Φ, sqDiffLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
      Pi.single_apply, show (i - 1 = m ↔ i = m + 1) from
        ⟨fun h ↦ by rw [← h, sub_add_cancel], fun h ↦ by rw [h, add_sub_cancel_right]⟩]
  have hv1 := fin_val_one (n := n) (by omega); have hv2 := fin_val_two (n := n) (by omega)
  have h2_eq : (2 : Fin n) = 1 + 1 := Fin.ext (by
    rw [hv2, Fin.val_add, hv1, Nat.mod_eq_of_lt (by omega)])
  have h3_eq : (3 : Fin n) = 1 + 1 + 1 := Fin.ext (by
    change 3 % n = ((1 + 1 : Fin n).val + (1 : Fin n).val) % n; rw [← h2_eq, hv2, hv1])
  have hΦ_g (k : Fin n) : Φ (sqRelVec n k) = L *ᵥ (-Pi.single (k + 2) 1) := by
    simp only [sqRelVec, map_sub, map_add, map_smul, hΦ_single]
    rw [Matrix.mulVec_neg, squareCycleLapMatrix_mulVec_single (k + 2),
      show k + 3 + 1 = k + 2 + 2 by simp only [h2_eq, h3_eq]; abel,
      show k + 2 + 1 = k + 3 by simp only [h2_eq, h3_eq]; abel,
      show k + 1 + 1 = k + 2 by simp only [h2_eq]; abel,
      show k + 2 - 1 = k + 1 by simp only [h2_eq]; abel, show k + 2 - 2 = k by abel]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  let R_u : Submodule ℤ (Fin n → ℤ) :=
    Submodule.span ℤ (insert (1 : Fin n → ℤ) (Set.range (sqRelVec n)))
  let S_lap : AddSubgroup (degZeroDivisors (Fin n)) :=
    (LinearMap.range L.mulVecLin).toAddSubgroup.comap (degZeroDivisors (Fin n)).subtype
  let q₁ : (Fin n → ℤ) →+ (degZeroDivisors (Fin n) ⧸ S_lap) :=
    (QuotientAddGroup.mk' S_lap).comp Φ₀
  have hq₁_ker : q₁.ker = R_u.toAddSubgroup := by
    ext u; rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup]
    change QuotientAddGroup.mk (Φ₀ u) = 0 ↔ u ∈ R_u; rw [QuotientAddGroup.eq_zero_iff]
    change (Φ u ∈ LinearMap.range L.mulVecLin) ↔ u ∈ R_u; rw [LinearMap.mem_range]; constructor
    · rintro ⟨v, hv⟩
      have hv' : v = ∑ k : Fin n, (-v (k + 2)) • (-Pi.single (k + 2) (1 : ℤ)) := by
        ext i; simp only [Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single (i - 2) (fun k _ hk ↦ by
          simp [show i ≠ k + 2 from fun h ↦ hk (by rw [h]; abel)]) (by simp)]; simp
      have hL : L *ᵥ v = Φ (∑ k : Fin n, (-v (k + 2)) • sqRelVec n k) := by
        conv_lhs => rw [hv']
        rw [Matrix.mulVec_sum, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mulVec_smul, map_smul, hΦ_g k]
      obtain ⟨c, hc⟩ := hΦ_ker (u - ∑ k : Fin n, (-v (k + 2)) • sqRelVec n k)
        (by rw [map_sub, ← hL, ← Matrix.mulVecLin_apply, hv, sub_self])
      rw [show u = c • (1 : Fin n → ℤ) + ∑ k : Fin n, (-v (k + 2)) • sqRelVec n k from
        funext fun i ↦ by
          have hci := congrFun hc i; simp only [Pi.sub_apply] at hci
          simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; linarith]
      exact R_u.add_mem (R_u.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (R_u.sum_mem fun k _ ↦ R_u.smul_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩)))
    · refine fun hu ↦ Submodule.span_induction (p := fun x _ ↦ ∃ v, L *ᵥ v = Φ x) ?_
        ⟨0, by rw [Matrix.mulVec_zero, map_zero]⟩ (fun _ _ _ _ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ ↦
          ⟨v₁ + v₂, by rw [Matrix.mulVec_add, map_add, h₁, h₂]⟩)
        (fun c _ _ ⟨v, hv⟩ ↦ ⟨c • v, by rw [Matrix.mulVec_smul, map_smul, hv]⟩) hu
      rintro x (rfl | ⟨k, rfl⟩)
      · exact ⟨0, by ext; simp [Φ, sqDiffLin]⟩
      · exact ⟨-Pi.single (k + 2) 1, (hΦ_g k).symm⟩
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hq₁_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective q₁
      ((QuotientAddGroup.mk'_surjective S_lap).comp hΦ₀_surj))).symm⟩

private def sqRecProj (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) where
  toFun u := ∑ k : Fin n, u k • squareCycleRecVec k.val
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private lemma sqRecProj_single {n : ℕ} (k : Fin n) :
    sqRecProj n (Pi.single k 1) = squareCycleRecVec k.val := by
  simp only [sqRecProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sqRecProj_red_quot_equiv {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Nonempty (((Fin n → ℤ) ⧸
      (Submodule.span ℤ (insert (1 : Fin n → ℤ) (Set.range (sqRelVec n)))).toAddSubgroup) ≃+
      (squareCycleRedMatrix n).intCokernel) := by
  let ψ := sqRecProj n; let g := sqRelVec n
  let R_u : Submodule ℤ (Fin n → ℤ) := Submodule.span ℤ (insert (1 : Fin n → ℤ) (Set.range g))
  let e₀ : Fin n := 0; let e₁ : Fin n := ⟨1, by omega⟩; let e₂ : Fin n := ⟨2, by omega⟩
  let σ : (Fin 3 → ℤ) →+ (Fin n → ℤ) :=
    { toFun := fun y ↦ y 0 • Pi.single e₀ 1 + y 1 • Pi.single e₁ 1 + y 2 • Pi.single e₂ 1
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul]; abel }
  have hψ_σ : ∀ y : Fin 3 → ℤ, ψ (σ y) = y := fun y ↦ by
    simp only [σ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_smul]; dsimp only [ψ]
    rw [sqRecProj_single, sqRecProj_single, sqRecProj_single]
    exact fin_three_ext (by simp [e₀, e₁, e₂]) (by simp [e₀, e₁, e₂]) (by simp [e₀, e₁, e₂])
  have hval : ∀ (k j : Fin n) (b : ℕ), j.val = b % n → (k + j).val = (k.val + b) % n :=
    fun k j b hb ↦ by rw [Fin.val_add, hb, Nat.add_mod_mod]
  have hψ_g : ∀ k : Fin n, ψ (g k) =
      squareCycleRecVec ((k.val + 3) % n) + (2 : ℤ) • squareCycleRecVec ((k.val + 2) % n) -
        (2 : ℤ) • squareCycleRecVec ((k.val + 1) % n) - squareCycleRecVec k.val := fun k ↦ by
    dsimp only [ψ]; simp only [g, sqRelVec, map_sub, map_add, map_smul, sqRecProj_single]
    rw [hval k 1 1 (Fin.val_one' n), hval k 2 2 rfl, hval k 3 3 rfl]
  have hψ_g_lt : ∀ k : Fin n, k.val + 3 < n → ψ (g k) = 0 := fun k hk ↦ by
    rw [hψ_g, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      squareCycleRecVec_add_three]; abel
  have hker_ψ_mem : ∀ u : Fin n → ℤ, ψ u = 0 → u ∈ R_u := by
    let T : Submodule ℤ (Fin n → ℤ) := Submodule.span ℤ (Set.range g)
    suffices hstep : ∀ d : ℕ, d + 3 ≤ n → ∀ u : Fin n → ℤ,
        (∀ j : Fin n, d + 3 ≤ j.val → u j = 0) → ψ u = 0 → u ∈ T from
      fun u hu ↦ Submodule.span_mono (Set.subset_insert _ _)
        (hstep (n - 3) (by omega) u (fun j hj ↦ by omega) hu)
    intro d; induction d with
    | zero =>
      intro _ u hu_zero hu_ψ
      have hs : u = σ ![u e₀, u e₁, u e₂] := funext fun i ↦ by
        simp only [σ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]
        rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ 3 ≤ i.val) with h | h | h | h
        · obtain rfl : i = e₀ := Fin.ext h; simp [e₀, e₁, e₂, Fin.ext_iff]
        · obtain rfl : i = e₁ := Fin.ext h; simp [e₀, e₁, e₂, Fin.ext_iff]
        · obtain rfl : i = e₂ := Fin.ext h; simp [e₀, e₁, e₂, Fin.ext_iff]
        · have hne (a : Fin n) (ha : i.val ≠ a.val) : i ≠ a := Fin.ne_of_val_ne ha
          simp [hne e₀ (by dsimp [e₀]; omega), hne e₁ (by dsimp [e₁]; omega),
            hne e₂ (by dsimp [e₂]; omega), hu_zero i h]
      rw [hs, hψ_σ] at hu_ψ; rw [hs, hu_ψ, map_zero]; exact Submodule.zero_mem _
    | succ d ih =>
      intro hd u hu_zero hu_ψ
      let k : Fin n := ⟨d, by omega⟩; let m₀ : Fin n := ⟨d + 3, by omega⟩
      have hkv (j : Fin n) (b : ℕ) (hb : j.val = b % n) (hlt : d + b < n) :
          (k + j).val = d + b := by rw [hval k j b hb]; dsimp [k]; exact Nat.mod_eq_of_lt hlt
      have hk1 := hkv 1 1 (Fin.val_one' n) (by omega)
      have hk2 := hkv 2 2 rfl (by omega); have hk3 := hkv 3 3 rfl (by omega)
      have hg_val : g k m₀ = 1 := by
        have heq3 : m₀ = k + 3 := Fin.ext hk3.symm
        simp only [g, sqRelVec, heq3, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (Fin.ne_of_val_ne (by rw [hk3, hk2]; omega)),
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (by rw [hk3, hk1]; omega)),
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (by rw [hk3]; dsimp [k]; omega))]; norm_num
      have hg_hi (j : Fin n) (hj : d + 4 ≤ j.val) : g k j = 0 := by
        simp only [g, sqRelVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by rw [hk3]; omega)),
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (by rw [hk2]; omega)),
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (by rw [hk1]; omega)),
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp [k]; omega))]; norm_num
      let u' : Fin n → ℤ := u - u m₀ • g k
      have hu'_zero (j : Fin n) (hj : d + 3 ≤ j.val) : u' j = 0 := by
        rcases eq_or_lt_of_le hj with hjeq | hjgt
        · obtain rfl : j = m₀ := Fin.ext hjeq.symm; simp [u', hg_val]
        · simp [u', hu_zero j (by omega), hg_hi j (by omega)]
      rw [show u = u' + u m₀ • g k by simp [u']]
      exact Submodule.add_mem T (ih (by omega) u' hu'_zero (by
        simp only [u', map_sub, map_smul, hψ_g_lt k (by dsimp [k]; omega), smul_zero, sub_zero,
          hu_ψ])) (Submodule.smul_mem T _ (Submodule.subset_span ⟨k, rfl⟩))
  let s_n : Fin 3 → ℤ := ∑ k ∈ Finset.range n, squareCycleRecVec k
  let u₀ : Fin 3 → ℤ := squareCycleRecVec n - squareCycleRecVec 0
  let u₁ : Fin 3 → ℤ := squareCycleRecVec (n + 1) - squareCycleRecVec 1
  let u₂ : Fin 3 → ℤ := squareCycleRecVec (n + 2) - squareCycleRecVec 2
  have hψ_one : ψ (1 : Fin n → ℤ) = s_n := by
    simp only [ψ, sqRecProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, one_smul]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ squareCycleRecVec k) n
  let k₀ : Fin n := ⟨n - 3, by omega⟩; let k₁ : Fin n := ⟨n - 2, by omega⟩
  let k₂ : Fin n := ⟨n - 1, by omega⟩
  have hsub3 {m : ℕ} (hm : 3 ≤ m) : squareCycleRecVec m = squareCycleRecVec (m - 3) +
      2 • squareCycleRecVec (m - 2) - 2 • squareCycleRecVec (m - 1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [squareCycleRecVec_add_three, show t + 3 - 3 = t by omega,
      show t + 3 - 2 = t + 1 by omega, show t + 3 - 1 = t + 2 by omega]
  have hψ_k₀ : ψ (g k₀) = -u₀ := by
    rw [hψ_g]; dsimp [k₀, u₀]; rw [show n - 3 + 3 = n by omega, Nat.mod_self,
      show n - 3 + 2 = n - 1 by omega, Nat.mod_eq_of_lt (by omega),
      show n - 3 + 1 = n - 2 by omega, Nat.mod_eq_of_lt (by omega), hsub3 (by omega : 3 ≤ n)]; abel
  have hψ_k₁ : ψ (g k₁) = -u₁ - (2 : ℤ) • u₀ := by
    rw [hψ_g]; dsimp [k₁, u₁, u₀]; rw [show n - 2 + 3 = 1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), show n - 2 + 2 = n by omega, Nat.mod_self,
      show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega), hsub3 (by omega : 3 ≤ n + 1),
      show n + 1 - 3 = n - 2 by omega, show n + 1 - 2 = n - 1 by omega,
      show n + 1 - 1 = n by omega]; abel
  have hψ_k₂ : ψ (g k₂) = -u₂ - (2 : ℤ) • u₁ + (2 : ℤ) • u₀ := by
    rw [hψ_g]; dsimp [k₂, u₂, u₁, u₀]; rw [show n - 1 + 3 = 2 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), show n - 1 + 1 = n by omega, Nat.mod_self,
      hsub3 (by omega : 3 ≤ n + 2), show n + 2 - 3 = n - 1 by omega,
      show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega]; abel
  let U₂ : Matrix (Fin 2) (Fin 2) ℤ :=
    !![(-1 : ℤ) ^ (n + 1) * (Nat.fib (n - 2) : ℤ), (-1 : ℤ) ^ n * (Nat.fib n : ℤ);
      (-1 : ℤ) ^ n * (Nat.fib (n - 1) : ℤ), (-1 : ℤ) ^ (n + 1) * (Nat.fib (n + 1) : ℤ)]
  have hcass : (Nat.fib (n + 1) : ℤ) * Nat.fib (n - 1) - (Nat.fib n : ℤ) ^ 2 = (-1 : ℤ) ^ n := by
    exact_mod_cast Nat.fib_add_one_mul_fib_sub_one_sub_sq (by omega : 1 ≤ n)
  have hfn := int_fib_add_two (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega] at hfn
  have hfn1 := int_fib_add_two (n - 1)
  rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at hfn1
  have hU₂_det : IsUnit U₂.det := by
    have hd : U₂.det = -((-1 : ℤ) ^ n) := by
      rw [Matrix.det_fin_two_of]
      linear_combination (Nat.fib (n - 2) : ℤ) * Nat.fib (n + 1) * neg_one_pow_mul_self (n + 1) -
        (Nat.fib n : ℤ) * Nat.fib (n - 1) * neg_one_pow_mul_self n -
        (Nat.fib (n + 1) : ℤ) * hfn + (Nat.fib n : ℤ) * hfn1 - hcass
    rw [hd]; exact (isUnit_one.neg.pow n).neg
  let Q₃ : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, U₂ 0 0, U₂ 0 1; 0, U₂ 1 0, U₂ 1 1]
  have hQ₃_det : IsUnit Q₃.det := by
    rw [show Q₃.det = U₂.det by rw [Matrix.det_fin_three, Matrix.det_fin_two_of]; simp [Q₃, U₂]]
    exact hU₂_det
  let M4 : Matrix (Fin 3) (Fin 3) ℤ := squareCycleRedMatrix n * Q₃
  let eP : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) :=
    { toFun := fun v ↦ ![v 0 + v 1 + v 2, v 1, v 2], invFun := fun w ↦ ![w 0 - w 1 - w 2, w 1, w 2]
      left_inv := fun v ↦ fin_three_ext (by simp; ring) (by simp) (by simp)
      right_inv := fun w ↦ fin_three_ext (by simp; ring) (by simp) (by simp)
      map_add' := fun u v ↦ fin_three_ext (by simp; ring) (by simp) (by simp)
      map_smul' := fun c v ↦ fin_three_ext (by simp; ring) (by simp) (by simp) }
  have hM4_col (j : Fin 3) : M4 *ᵥ Pi.single j 1 =
      ![(n : ℤ) * Q₃ 0 j,
        (∑ k ∈ Finset.range n, squareCycleRecVec k 1) * Q₃ 0 j + (Nat.fib n : ℤ) * Q₃ 1 j,
        (∑ k ∈ Finset.range n, squareCycleRecVec k 2) * Q₃ 0 j + (Nat.fib n : ℤ) * Q₃ 2 j] := by
    ext i; dsimp only [M4]
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, col_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    fin_cases i <;> simp [squareCycleRedMatrix]
  have hPs : eP s_n = M4 *ᵥ Pi.single 0 1 := by
    rw [hM4_col 0]; refine fin_three_ext ?_ (by simp [eP, Q₃, s_n, Finset.sum_apply])
      (by simp [eP, Q₃, s_n, Finset.sum_apply])
    dsimp [eP, Q₃, s_n]; simp only [Finset.sum_apply, ← Finset.sum_add_distrib, mul_one]
    exact (Finset.sum_congr rfl fun k _ ↦ sum_squareCycleRecVec k).trans (by simp)
  have heP0 (x y : Fin 3 → ℤ) (hx : x 0 + x 1 + x 2 = 1) (hy : y 0 + y 1 + y 2 = 1) :
      eP (x - y) 0 = (n : ℤ) * 0 := by
    change (x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) = (n : ℤ) * 0; linarith
  have hPu0 : eP u₀ = M4 *ᵥ Pi.single 1 1 := by
    have hw1 := squareCycleRecVec_apply_one (n - 2)
    rw [show n - 2 + 2 = n by omega, show n - 2 + 3 = n + 1 by omega] at hw1
    have hw2 := squareCycleRecVec_apply_two (n - 1); rw [show n - 1 + 1 = n by omega] at hw2
    rw [hM4_col 1]
    refine fin_three_ext (heP0 _ _ (sum_squareCycleRecVec n) (sum_squareCycleRecVec 0)) ?_ ?_
    · change squareCycleRecVec n 1 - 0 =
        _ * 0 + (Nat.fib n : ℤ) * ((-1 : ℤ) ^ (n + 1) * Nat.fib (n - 2))
      rw [hw1]; ring
    · change squareCycleRecVec n 2 - 0 =
        _ * 0 + (Nat.fib n : ℤ) * ((-1 : ℤ) ^ n * Nat.fib (n - 1))
      rw [hw2]; ring
  have hPu1 : eP u₁ = M4 *ᵥ Pi.single 2 1 := by
    have hw1 : squareCycleRecVec (n + 1) 1 - 1 = (-1 : ℤ) ^ n * (Nat.fib n : ℤ) ^ 2 := by
      have h := squareCycleRecVec_apply_one (n - 1)
      rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 3 = n + 2 by omega] at h
      rw [h, show (-1 : ℤ) ^ (n + 2) = (-1 : ℤ) ^ n by rw [pow_add]; ring]
      linear_combination (-1 : ℤ) ^ n * hcass + neg_one_pow_mul_self n
    have hw2 := squareCycleRecVec_apply_two n
    rw [hM4_col 2]
    refine fin_three_ext
      (heP0 _ _ (sum_squareCycleRecVec (n + 1)) (sum_squareCycleRecVec 1)) ?_ ?_
    · change squareCycleRecVec (n + 1) 1 - 1 =
        _ * 0 + (Nat.fib n : ℤ) * ((-1 : ℤ) ^ n * Nat.fib n)
      rw [hw1]; ring
    · change squareCycleRecVec (n + 1) 2 - 0 =
        _ * 0 + (Nat.fib n : ℤ) * ((-1 : ℤ) ^ (n + 1) * Nat.fib (n + 1))
      rw [hw2]; ring
  let χ : (Fin n → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) := eP.toLinearMap.comp ψ
  have hχ_surj : Function.Surjective χ := fun y ↦ ⟨σ (eP.symm y), by simp [χ, hψ_σ]⟩
  have hR_map : R_u.map χ = LinearMap.range (squareCycleRedMatrix n).mulVecLin := by
    have hM4_eq : R_u.map χ = LinearMap.range M4.mulVecLin := by
      refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)) ?_
      · rintro x (rfl | ⟨k, rfl⟩)
        · exact ⟨Pi.single 0 1, by simp [χ, hψ_one, hPs]⟩
        · by_cases hk3 : k.val + 3 < n
          · exact ⟨0, by simp [χ, hψ_g_lt k hk3]⟩
          · have hk_cases : k = k₀ ∨ k = k₁ ∨ k = k₂ := by
              have := k.isLt; dsimp [k₀, k₁, k₂]; simp only [Fin.ext_iff]; omega
            rcases hk_cases with rfl | rfl | rfl
            · exact ⟨-Pi.single 1 1, by simp [χ, hψ_k₀, hPu0, Matrix.mulVec_neg]⟩
            · exact ⟨-Pi.single 2 1 - (2 : ℤ) • Pi.single 1 1, by
                simp only [χ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hψ_k₁, map_sub,
                  map_neg, map_smul, hPu0, hPu1, Matrix.mulVecLin_apply]⟩
            · have hu₂ : u₂ = (-3 : ℤ) • u₁ - u₀ := squareCycleRecVec_two_add_sub (by omega)
              exact ⟨Pi.single 2 1 + (3 : ℤ) • Pi.single 1 1, by
                simp only [Matrix.mulVecLin_apply, ← hPu1, ← hPu0, χ, LinearMap.comp_apply,
                  LinearEquiv.coe_toLinearMap, hψ_k₂, hu₂, map_add, map_sub, map_smul, map_neg]
                module⟩
      · rintro z ⟨v, rfl⟩
        have h1_m : (1 : Fin n → ℤ) ∈ R_u := Submodule.subset_span (Set.mem_insert _ _)
        let hmem (k) : g k ∈ R_u := Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
        refine ⟨v 0 • (1 : Fin n → ℤ) + v 1 • (-g k₀) + v 2 • (-g k₁ + (2 : ℤ) • g k₀),
          R_u.add_mem (R_u.add_mem (R_u.smul_mem _ h1_m)
            (R_u.smul_mem _ (R_u.neg_mem (hmem k₀))))
            (R_u.smul_mem _ (R_u.add_mem (R_u.neg_mem (hmem k₁))
              (R_u.smul_mem _ (hmem k₀)))), ?_⟩
        have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
          ext j; fin_cases j <;> simp
        conv_rhs =>
          rw [Matrix.mulVecLin_apply, hv]; simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [← hPs, ← hPu0, ← hPu1]
        simp only [χ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_add, map_sub,
          map_smul, map_neg, hψ_one, hψ_k₀, hψ_k₁]; module
    have hM4_range : LinearMap.range M4.mulVecLin =
        LinearMap.range (squareCycleRedMatrix n).mulVecLin := by
      ext z; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, M4]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨Q₃ *ᵥ x, by rw [Matrix.mulVec_mulVec, hx]⟩,
        fun ⟨x, hx⟩ ↦ ⟨Q₃⁻¹ *ᵥ x, by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ₃_det,
            Matrix.mul_one, hx]⟩⟩
    exact hM4_eq.trans hM4_range
  let S_red := (LinearMap.range (squareCycleRedMatrix n).mulVecLin).toAddSubgroup
  let q : (Fin n → ℤ) →+ (squareCycleRedMatrix n).intCokernel :=
    (QuotientAddGroup.mk' S_red).comp χ.toAddMonoidHom
  have hq_ker : q.ker = R_u.toAddSubgroup := by
    ext u
    change QuotientAddGroup.mk (χ u) = 0 ↔ u ∈ R_u; rw [QuotientAddGroup.eq_zero_iff]
    change χ u ∈ LinearMap.range (squareCycleRedMatrix n).mulVecLin ↔ u ∈ R_u
    rw [← hR_map, Submodule.mem_map]
    exact ⟨fun ⟨r, hr, hru⟩ ↦ by simpa using R_u.add_mem (hker_ψ_mem (u - r)
      (eP.injective (by simpa [χ] using (by rw [map_sub, hru, sub_self] : χ (u - r) = 0)))) hr,
      fun hu ↦ ⟨u, hu, rfl⟩⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hq_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective q
      ((QuotientAddGroup.mk'_surjective S_red).comp hχ_surj))⟩

/-- For every `n ≥ 3`, the critical group of the `4`-regular multigraph Laplacian
`squareCycleLapMatrix n` is isomorphic to `(squareCycleRedMatrix n).intCokernel`. -/
noncomputable def squareCycleMultigraphCriticalGroupEquivThreeByThree {n : ℕ} (hn : 3 ≤ n) :
    (squareCycleLapMatrix n).intCriticalGroup ≃+ (squareCycleRedMatrix n).intCokernel := by
  have : NeZero n := ⟨by omega⟩; let L := squareCycleLapMatrix n
  let S_lap : AddSubgroup (degZeroDivisors (Fin n)) :=
    (LinearMap.range L.mulVecLin).toAddSubgroup.comap (degZeroDivisors (Fin n)).subtype
  let e_aux : (degZeroDivisors (Fin n) ⧸ S_lap) ≃+ (squareCycleRedMatrix n).intCokernel :=
    (Classical.choice (sqDiffLin_quot_equiv hn)).trans
      (Classical.choice (sqRecProj_red_quot_equiv hn))
  have : Finite (degZeroDivisors (Fin n) ⧸ S_lap) :=
    @Finite.of_equiv _ _ (Matrix.finite_intCokernel_of_det_ne_zero
      (det_squareCycleRedMatrix_pos hn).ne') e_aux.symm.toEquiv
  let qmk := QuotientAddGroup.mk' S_lap
  let φ : degZeroDivisors (Fin n) →+ L.intCriticalGroup :=
    { toFun := fun D ↦ ⟨Submodule.mkQ (LinearMap.range L.mulVecLin) D.val, by
        rw [Matrix.mem_intCriticalGroup_iff_isOfFinAddOrder, isOfFinAddOrder_iff_nsmul_eq_zero]
        obtain ⟨k, hk, hkq⟩ :=
          isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite (qmk D))
        refine ⟨k, hk, ?_⟩; rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact (QuotientAddGroup.eq_zero_iff (k • D)).mp ((map_nsmul qmk k D).trans hkq)⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun D₁ D₂ ↦ Subtype.ext (map_add _ D₁.val D₂.val) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨x, hx⟩; obtain ⟨D, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨c, hc, hcx⟩ := (Matrix.mem_intCriticalGroup_iff _ _).mp hx
    rw [← Submodule.mkQ_apply, ← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range] at hcx
    obtain ⟨v, hv⟩ := hcx
    have hv_sum : ∑ i : Fin n, (c • D) i = 0 := by
      rw [← hv, Matrix.mulVecLin_apply]; exact sum_squareCycleLapMatrix_mulVec n v
    have hdeg : c * divisorDeg D = 0 := by
      rw [divisorDeg_def]; simpa [Pi.smul_apply, smul_eq_mul, Finset.mul_sum] using hv_sum
    exact ⟨⟨D, mem_degZeroDivisors_iff.mpr ((mul_eq_zero.mp hdeg).resolve_left hc)⟩, rfl⟩
  have hφ_ker : φ.ker = S_lap := by
    ext D; rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    change (Submodule.mkQ (LinearMap.range L.mulVecLin) D.val : L.intCokernel) = 0 ↔ D ∈ S_lap
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
  exact ((QuotientAddGroup.quotientAddEquivOfEq hφ_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)).symm.trans e_aux

end ThreeByThreePresentation

/-! ### 3. Closed Forms, `5`-Adic Divisibility, and Smith Normal Form -/

section FiveAdicSNF

private lemma int_lucas_natCast_eq (k : ℕ) :
    Int.lucas k = 2 * (Nat.fib (k + 1) : ℤ) - Nat.fib k := by
  have h := Int.lucas_eq_two_mul_fib_add_one_sub_fib (k : ℤ)
  rwa [Int.lucas_natCast, Int.fib_natCast,
    show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, Int.fib_natCast] at h

private lemma int_lucas_sub_three (k : ℕ) :
    Int.lucas ((k : ℤ) - 3) = 5 * (Nat.fib k : ℤ) - 2 * Int.lucas k := by
  have h := Int.two_mul_lucas_sub (k : ℤ) 3
  have h3 : Int.lucas 3 = 4 := (Int.lucas_natCast 3).trans
    (by rw [Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]; decide)
  have hf3 : Int.fib 3 = 2 := (Int.fib_natCast 3).trans (by decide)
  rw [h3, hf3, show (-1 : ℤ) ^ (3 : ℤ).natAbs = -1 by decide, Int.fib_natCast] at h; linarith

private lemma two_mul_int_lucas_sub_two (k : ℕ) :
    2 * Int.lucas ((k : ℤ) - 2) = 3 * Int.lucas k - 5 * (Nat.fib k : ℤ) := by
  have h := Int.two_mul_lucas_sub (k : ℤ) 2
  have hf2 : Int.fib 2 = 1 := (Int.fib_natCast 2).trans (by decide)
  rw [Int.lucas_two, hf2, show (-1 : ℤ) ^ (2 : ℤ).natAbs = 1 by decide, Int.fib_natCast] at h
  linarith

private lemma int_lucas_sub_one (k : ℕ) :
    Int.lucas ((k : ℤ) - 1) = 3 * (Nat.fib k : ℤ) - Nat.fib (k + 1) := by
  have h := Int.two_mul_lucas_sub (k : ℤ) 1
  have hl1 : Int.lucas 1 = 1 := (Int.lucas_natCast 1).trans (by rw [Nat.lucas_one]; rfl)
  have hf1 : Int.fib 1 = 1 := (Int.fib_natCast 1).trans (by rw [Nat.fib_one]; rfl)
  rw [hl1, hf1, show (1 : ℤ).natAbs = 1 from rfl, Int.fib_natCast, int_lucas_natCast_eq] at h
  linarith

private lemma five_mul_sum_recVec_one_int (n : ℕ) :
    5 * ∑ k ∈ Finset.range n, squareCycleRecVec k 1 =
      3 * (n : ℤ) + (-1 : ℤ) ^ n * Int.lucas ((n : ℤ) - 3) * (Nat.fib n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases n with _ | _ | k
    · simp [Int.lucas_neg_two]
    · simp [Int.lucas_neg_two, Int.lucas_neg_one]
    · rw [squareCycleRecVec_apply_one k]
      have hf3 : (Nat.fib (k + 3) : ℤ) = Nat.fib k + 2 * Nat.fib (k + 1) := by
        have := int_fib_add_two k; have := int_fib_add_two (k + 1); linarith
      rw [show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega]; push_cast
      rw [show (k : ℤ) + 2 - 3 = (k : ℤ) - 1 by ring, show (k : ℤ) + 3 - 3 = (k : ℤ) by ring,
        int_lucas_sub_one, int_lucas_natCast_eq, hf3, int_fib_add_two k]
      simp only [pow_add]; linear_combination (3 : ℤ) * fib_cassini_step k

private lemma five_mul_sum_recVec_two_int (n : ℕ) :
    5 * ∑ k ∈ Finset.range n, squareCycleRecVec k 2 =
      (n : ℤ) + (-1 : ℤ) ^ (n + 1) * Int.lucas ((n : ℤ) - 2) * (Nat.fib n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases n with _ | k
    · simp [Int.lucas_neg_one]
    · rw [squareCycleRecVec_apply_two k]
      rw [show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega]; push_cast
      rw [show (k : ℤ) + 1 - 2 = (k : ℤ) - 1 by ring, show (k : ℤ) + 2 - 2 = (k : ℤ) by ring,
        int_lucas_sub_one, int_lucas_natCast_eq, int_fib_add_two k]
      simp only [pow_add]; linear_combination fib_cassini_step k

/-- Closed form for `5 * ∑ k < n, squareCycleRecVec k 1` when `3 ≤ n`. -/
theorem five_mul_sum_squareCycleRecVec_one {n : ℕ} (hn : 3 ≤ n) :
    5 * ∑ k ∈ Finset.range n, squareCycleRecVec k 1 = 3 * (n : ℤ) +
      (-1 : ℤ) ^ n * (Nat.lucas (n - 3) : ℤ) * (Nat.fib n : ℤ) := by
  rw [five_mul_sum_recVec_one_int, show ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) by omega,
    Int.lucas_natCast]

/-- Closed form for `5 * ∑ k < n, squareCycleRecVec k 2` when `2 ≤ n`. -/
theorem five_mul_sum_squareCycleRecVec_two {n : ℕ} (hn : 2 ≤ n) :
    5 * ∑ k ∈ Finset.range n, squareCycleRecVec k 2 = (n : ℤ) +
      (-1 : ℤ) ^ (n + 1) * (Nat.lucas (n - 2) : ℤ) * (Nat.fib n : ℤ) := by
  rw [five_mul_sum_recVec_two_int, show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega,
    Int.lucas_natCast]

private lemma int_fib_lucas_three_mul (k : ℤ) :
    Int.fib (3 * k) = 5 * Int.fib k ^ 3 + 3 * (-1 : ℤ) ^ k.natAbs * Int.fib k ∧
    Int.lucas (3 * k) = Int.lucas k ^ 3 - 3 * (-1 : ℤ) ^ k.natAbs * Int.lucas k ∧
    2 * Int.lucas (2 * k) = 2 * Int.lucas k ^ 2 - 4 * (-1 : ℤ) ^ k.natAbs := by
  have hnorm := Int.lucas_sq_sub_five_mul_fib_sq k
  have h2L : 2 * Int.lucas (2 * k) = 2 * Int.lucas k ^ 2 - 4 * (-1 : ℤ) ^ k.natAbs := by
    rw [Int.lucas_two_mul]; ring
  have h3F := Int.two_mul_fib_add (2 * k) k; have h3L := Int.two_mul_lucas_add (2 * k) k
  rw [show 2 * k + k = 3 * k by ring, Int.fib_two_mul_eq_fib_mul_lucas] at h3F h3L
  refine ⟨?_, ?_, h2L⟩
  · suffices 4 * Int.fib (3 * k) = 4 * (5 * Int.fib k ^ 3 +
        3 * (-1 : ℤ) ^ k.natAbs * Int.fib k) by linarith
    linear_combination 2 * h3F + Int.fib k * h2L + 4 * Int.fib k * hnorm
  · suffices 4 * Int.lucas (3 * k) = 4 * (Int.lucas k ^ 3 -
        3 * (-1 : ℤ) ^ k.natAbs * Int.lucas k) by linarith
    linear_combination 2 * h3L + Int.lucas k * h2L - 2 * Int.lucas k * hnorm

private lemma int_fib_five_mul (k : ℤ) : Int.fib (5 * k) = 5 * Int.fib k *
    (5 * Int.fib k ^ 4 + 5 * (-1 : ℤ) ^ k.natAbs * Int.fib k ^ 2 + 1) := by
  obtain ⟨h3F, h3L, h2L⟩ := int_fib_lucas_three_mul k
  have hnorm := Int.lucas_sq_sub_five_mul_fib_sq k; have h5F := Int.two_mul_fib_add (3 * k) (2 * k)
  rw [show 3 * k + 2 * k = 5 * k by ring, Int.fib_two_mul_eq_fib_mul_lucas, h3F, h3L] at h5F
  suffices 4 * Int.fib (5 * k) = 4 * (5 * Int.fib k *
      (5 * Int.fib k ^ 4 + 5 * (-1 : ℤ) ^ k.natAbs * Int.fib k ^ 2 + 1)) by linarith
  linear_combination 2 * h5F + (5 * Int.fib k ^ 3 + 3 * (-1 : ℤ) ^ k.natAbs * Int.fib k) * h2L +
    (2 * Int.fib k * Int.lucas k ^ 2 + 20 * Int.fib k ^ 3 +
      8 * (-1 : ℤ) ^ k.natAbs * Int.fib k) * hnorm + 20 * Int.fib k * neg_one_pow_mul_self k.natAbs

private lemma int_lucas_five_mul (k : ℤ) : Int.lucas (5 * k) = Int.lucas k *
    (Int.lucas k ^ 4 - 5 * (-1 : ℤ) ^ k.natAbs * Int.lucas k ^ 2 + 5) := by
  obtain ⟨h3F, h3L, h2L⟩ := int_fib_lucas_three_mul k
  have hn := Int.lucas_sq_sub_five_mul_fib_sq k; have h5L := Int.two_mul_lucas_add (3 * k) (2 * k)
  rw [show 3 * k + 2 * k = 5 * k by ring, Int.fib_two_mul_eq_fib_mul_lucas, h3F, h3L] at h5L
  suffices 4 * Int.lucas (5 * k) = 4 * (Int.lucas k *
      (Int.lucas k ^ 4 - 5 * (-1 : ℤ) ^ k.natAbs * Int.lucas k ^ 2 + 5)) by linarith
  linear_combination 2 * h5L + (Int.lucas k ^ 3 - 3 * (-1 : ℤ) ^ k.natAbs * Int.lucas k) * h2L +
    (-2 * Int.lucas k ^ 2 - 10 * Int.fib k ^ 2 + 2 * (-1 : ℤ) ^ k.natAbs) * Int.lucas k * hn +
    20 * Int.lucas k * neg_one_pow_mul_self k.natAbs

private lemma five_dvd_pow_five_sub (x : ℤ) : (5 : ℤ) ∣ x ^ 5 - x := by
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  generalize (x : ZMod 5) = z; fin_cases z <;> decide

private lemma neg_one_pow_fib_two_mul_modEq_five (k : ℕ) :
    (-1 : ℤ) ^ k * (Nat.fib (2 * k) : ℤ) ≡ -(k : ℤ) [ZMOD 5] := by
  have hadd5 (r : ℕ) : Nat.fib (r + 5) = 3 * Nat.fib r + 5 * Nat.fib (r + 1) := by
    simp only [show r + 5 = r + 3 + 2 from rfl, show r + 3 = r + 1 + 2 from rfl,
      show r + 4 = r + 2 + 2 from rfl, Nat.fib_add_two]; omega
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_or_ge k 5 with hk | hk
    · interval_cases k <;> decide
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have h10 := hadd5 (2 * m + 5); have h5 := hadd5 (2 * m)
      rw [show 2 * m + 5 + 5 = 2 * (m + 5) by omega] at h10
      have hdvd : (5 : ℤ) ∣ (-1 : ℤ) ^ (m + 5) * (Nat.fib (2 * (m + 5)) : ℤ) -
          (-1 : ℤ) ^ m * (Nat.fib (2 * m) : ℤ) :=
        ⟨(-1 : ℤ) ^ m * (-2 * (Nat.fib (2 * m) : ℤ) - 3 * (Nat.fib (2 * m + 1) : ℤ) -
          (Nat.fib (2 * m + 6) : ℤ)), by
            rw [pow_add, show (-1 : ℤ) ^ 5 = -1 by decide]; zify [h10, h5]; ring⟩
      exact (Int.modEq_iff_dvd.mpr hdvd).symm.trans
        ((ih m (by omega)).trans (Int.modEq_iff_dvd.mpr ⟨-1, by push_cast; ring⟩))

private lemma five_pow_dvd_fib_and_lucas_mul_fib_modEq :
    ∀ e k : ℕ, 5 ^ e ∣ k →
      (5 ^ e : ℤ) ∣ (Nat.fib k : ℤ) ∧
      (-1 : ℤ) ^ k * Int.lucas k * (Nat.fib k : ℤ) ≡ -(k : ℤ) [ZMOD (5 ^ (e + 1) : ℤ)] := by
  intro e; induction e with
  | zero =>
    intro k _; refine ⟨one_dvd _, ?_⟩
    have h := Int.fib_two_mul_eq_fib_mul_lucas (k : ℤ)
    rw [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl, Int.fib_natCast,
      Int.fib_natCast, mul_comm (Nat.fib k : ℤ) (Int.lucas k)] at h
    rw [mul_assoc, ← h]; exact neg_one_pow_fib_two_mul_modEq_five k
  | succ e ih =>
    intro k hk
    obtain ⟨m, rfl⟩ := dvd_trans (dvd_pow_self 5 (Nat.succ_ne_zero e)) hk
    obtain ⟨ih_dvd, ih_mod⟩ := ih m (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5)
      (by rwa [← pow_succ']))
    have h5F := int_fib_five_mul (m : ℤ)
    rw [show 5 * (m : ℤ) = ((5 * m : ℕ) : ℤ) by push_cast; rfl, Int.fib_natCast,
      Int.fib_natCast, Int.natAbs_natCast] at h5F
    have h5L := int_lucas_five_mul (m : ℤ); rw [Int.natAbs_natCast] at h5L
    have hdvd_k : (5 ^ (e + 1) : ℤ) ∣ (Nat.fib (5 * m) : ℤ) := by
      rw [h5F, pow_succ']; exact dvd_mul_of_dvd_left (mul_dvd_mul_left 5 ih_dvd) _
    refine ⟨hdvd_k, ?_⟩
    have hF_mod : (Nat.fib (5 * m) : ℤ) ≡ 5 * (Nat.fib m : ℤ) [ZMOD (5 ^ (e + 2) : ℤ)] := by
      rw [Int.modEq_iff_dvd, h5F, show 5 * (Nat.fib m : ℤ) - 5 * (Nat.fib m : ℤ) *
          (5 * (Nat.fib m : ℤ) ^ 4 + 5 * (-1 : ℤ) ^ m * (Nat.fib m : ℤ) ^ 2 + 1) =
          -(25 * (Nat.fib m : ℤ) ^ 3) * ((Nat.fib m : ℤ) ^ 2 + (-1 : ℤ) ^ m) by ring]
      refine dvd_mul_of_dvd_left (dvd_neg.mpr ?_) _
      rw [show (5 ^ (e + 2) : ℤ) = 5 ^ 2 * 5 ^ e by ring, show (25 : ℤ) = 5 ^ 2 by norm_num]
      exact mul_dvd_mul_left _ (dvd_trans (pow_dvd_pow 5 (by omega : e ≤ 3 * e))
        (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd ih_dvd 3))
    have hL_dvd : (5 : ℤ) ∣ Int.lucas (5 * m) - Int.lucas m := by
      rw [h5L, show Int.lucas m * (Int.lucas m ^ 4 - 5 * (-1 : ℤ) ^ m * Int.lucas m ^ 2 + 5) -
          Int.lucas m = (Int.lucas m ^ 5 - Int.lucas m) +
            5 * Int.lucas m * (1 - (-1 : ℤ) ^ m * Int.lucas m ^ 2) by ring]
      exact dvd_add (five_dvd_pow_five_sub _) (dvd_mul_of_dvd_left (dvd_mul_right 5 _) _)
    have hmod1 : (-1 : ℤ) ^ (5 * m) * Int.lucas (5 * m) * (Nat.fib (5 * m) : ℤ) ≡
        5 * ((-1 : ℤ) ^ m * Int.lucas m * (Nat.fib m : ℤ)) [ZMOD (5 ^ (e + 2) : ℤ)] := by
      rw [Int.modEq_iff_dvd, pow_mul, show (-1 : ℤ) ^ 5 = -1 by decide,
        show 5 * ((-1 : ℤ) ^ m * Int.lucas m * (Nat.fib m : ℤ)) -
          (-1 : ℤ) ^ m * Int.lucas (5 * m) * (Nat.fib (5 * m) : ℤ) =
          (-1 : ℤ) ^ m * ((Int.lucas m - Int.lucas (5 * m)) * (Nat.fib (5 * m) : ℤ)) +
            (-1 : ℤ) ^ m * Int.lucas m * (5 * (Nat.fib m : ℤ) - (Nat.fib (5 * m) : ℤ)) by ring]
      refine dvd_add (dvd_mul_of_dvd_right ?_ _)
        (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hF_mod) _)
      rw [show (5 ^ (e + 2) : ℤ) = 5 * 5 ^ (e + 1) by ring]
      exact mul_dvd_mul (dvd_neg.mp (by simpa using hL_dvd)) hdvd_k
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ih_mod
    exact hmod1.trans (Int.modEq_iff_dvd.mpr ⟨t, by
      rw [pow_succ', show ((5 * m : ℕ) : ℤ) = 5 * (m : ℤ) by push_cast; rfl]
      linear_combination 5 * ht⟩)

private lemma exists_five_pow_mul_coprime (g : ℕ) (hg : 0 < g) :
    ∃ e m : ℕ, 5 ^ e * m = g ∧ Nat.Coprime 5 m := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    by_cases h5 : 5 ∣ g
    · obtain ⟨q, rfl⟩ := h5
      obtain ⟨e, m, hm, hcop⟩ := ih q (by omega) (Nat.pos_of_mul_pos_left hg)
      exact ⟨e + 1, m, by rw [pow_succ, mul_assoc, mul_left_comm, hm, mul_comm], hcop⟩
    · exact ⟨0, g, by simp, (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5⟩

private lemma gcd_dvd_of_coprime_and_five_pow {n : ℕ} (hn0 : n ≠ 0) {x : ℤ}
    (hm : ∀ m : ℕ, m ∣ n → m ∣ Nat.fib n → Nat.Coprime 5 m → (m : ℤ) ∣ x)
    (h5 : ∀ e : ℕ, 5 ^ e ∣ n → (5 ^ e : ℤ) ∣ x) : (Nat.gcd n (Nat.fib n) : ℤ) ∣ x := by
  let g := Nat.gcd n (Nat.fib n)
  obtain ⟨e, m, hgm, hcop5m⟩ :=
    exists_five_pow_mul_coprime g (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn0))
  have hm_x := hm m (dvd_trans ⟨5 ^ e, by linarith⟩ (Nat.gcd_dvd_left _ _))
    (dvd_trans ⟨5 ^ e, by linarith⟩ (Nat.gcd_dvd_right _ _)) hcop5m
  have h5_x := h5 e (dvd_trans ⟨m, hgm.symm⟩ (Nat.gcd_dvd_left _ _))
  rw [show (g : ℤ) = (5 ^ e : ℤ) * (m : ℤ) by exact_mod_cast hgm.symm]
  exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop5m.pow_left e)).mul_dvd h5_x hm_x

private lemma five_pow_succ_dvd_lincomb {n e : ℕ} (c d : ℤ) (hcd : (5 : ℤ) ∣ c - d)
    (h5n : 5 ^ e ∣ n) :
    (5 ^ (e + 1) : ℤ) ∣ 5 * ((-1 : ℤ) ^ n * (Nat.fib n : ℤ) ^ 2) +
      (c * (n : ℤ) + d * ((-1 : ℤ) ^ n * Int.lucas n * (Nat.fib n : ℤ))) := by
  obtain ⟨h5F, hmod⟩ := five_pow_dvd_fib_and_lucas_mul_fib_modEq e n h5n
  refine dvd_add ?_ ?_
  · rw [show 5 * ((-1 : ℤ) ^ n * (Nat.fib n : ℤ) ^ 2) =
      (5 * (Nat.fib n : ℤ) ^ 2) * (-1 : ℤ) ^ n by ring, pow_succ']
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left 5
      (dvd_trans (pow_dvd_pow 5 (by omega : e ≤ 2 * e))
        (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd h5F 2))) _
  · obtain ⟨q, hq⟩ := hcd
    have h5cd : (5 ^ (e + 1) : ℤ) ∣ (c - d) * (n : ℤ) := by
      rw [hq, pow_succ', show 5 * q * (n : ℤ) = 5 * (n : ℤ) * q by ring]
      exact dvd_mul_of_dvd_left (mul_dvd_mul_left 5 (Int.natCast_dvd_natCast.mpr h5n)) q
    have hmod' := Int.modEq_iff_dvd.mp hmod.symm; rw [sub_neg_eq_add] at hmod'
    rw [show c * (n : ℤ) + d * ((-1 : ℤ) ^ n * Int.lucas n * (Nat.fib n : ℤ)) =
      (c - d) * (n : ℤ) + d * ((-1 : ℤ) ^ n * Int.lucas n * (Nat.fib n : ℤ) + (n : ℤ)) by ring]
    exact dvd_add h5cd (dvd_mul_of_dvd_right hmod' d)

/-- `Nat.gcd n (Nat.fib n)` divides `a_n = ∑ k < n, squareCycleRecVec k 1`. -/
theorem gcd_fib_dvd_sum_squareCycleRecVec_one (n : ℕ) :
    (Nat.gcd n (Nat.fib n) : ℤ) ∣ ∑ k ∈ Finset.range n, squareCycleRecVec k 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · refine gcd_dvd_of_coprime_and_five_pow hn0 (fun m hmn hmF hcop ↦ ?_) (fun e h5n ↦ ?_)
    · refine (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)).dvd_of_dvd_mul_left
        (?_ : (m : ℤ) ∣ 5 * ∑ k ∈ Finset.range n, squareCycleRecVec k 1)
      rw [five_mul_sum_recVec_one_int]
      exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hmn) 3)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hmF) _)
    · refine Int.dvd_of_mul_dvd_mul_left (by decide : (5 : ℤ) ≠ 0) ?_
      rw [← pow_succ', five_mul_sum_recVec_one_int, int_lucas_sub_three, show 3 * (n : ℤ) +
        (-1 : ℤ) ^ n * (5 * (Nat.fib n : ℤ) - 2 * Int.lucas n) * (Nat.fib n : ℤ) =
        5 * ((-1 : ℤ) ^ n * (Nat.fib n : ℤ) ^ 2) +
          (3 * (n : ℤ) + (-2) * ((-1 : ℤ) ^ n * Int.lucas n * (Nat.fib n : ℤ))) by ring]
      exact five_pow_succ_dvd_lincomb 3 (-2) (by decide) h5n

/-- `Nat.gcd n (Nat.fib n)` divides `b_n = ∑ k < n, squareCycleRecVec k 2`. -/
theorem gcd_fib_dvd_sum_squareCycleRecVec_two (n : ℕ) :
    (Nat.gcd n (Nat.fib n) : ℤ) ∣ ∑ k ∈ Finset.range n, squareCycleRecVec k 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · refine gcd_dvd_of_coprime_and_five_pow hn0 (fun m hmn hmF hcop ↦ ?_) (fun e h5n ↦ ?_)
    · refine (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)).dvd_of_dvd_mul_left
        (?_ : (m : ℤ) ∣ 5 * ∑ k ∈ Finset.range n, squareCycleRecVec k 2)
      rw [five_mul_sum_recVec_two_int]
      exact dvd_add (Int.natCast_dvd_natCast.mpr hmn)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hmF) _)
    · refine Int.dvd_of_mul_dvd_mul_left (by decide : (5 : ℤ) ≠ 0) ?_
      rw [← pow_succ']
      refine ((Int.isCoprime_iff_nat_coprime.mpr (by decide) :
        IsCoprime (5 : ℤ) 2).pow_left).dvd_of_dvd_mul_left ?_
      rw [five_mul_sum_recVec_two_int,
        show 2 * ((n : ℤ) + (-1 : ℤ) ^ (n + 1) * Int.lucas ((n : ℤ) - 2) * (Nat.fib n : ℤ)) =
          2 * (n : ℤ) + (-1 : ℤ) ^ (n + 1) * (2 * Int.lucas ((n : ℤ) - 2)) * (Nat.fib n : ℤ)
          by ring, two_mul_int_lucas_sub_two,
        show 2 * (n : ℤ) + (-1 : ℤ) ^ (n + 1) * (3 * Int.lucas n - 5 * (Nat.fib n : ℤ)) *
          (Nat.fib n : ℤ) = 5 * ((-1 : ℤ) ^ n * (Nat.fib n : ℤ) ^ 2) +
            (2 * (n : ℤ) + (-3) * ((-1 : ℤ) ^ n * Int.lucas n * (Nat.fib n : ℤ))) by
          rw [pow_succ]; ring]
      exact five_pow_succ_dvd_lincomb 2 (-3) (by decide) h5n

private lemma adjugateGcd_squareCycleRedMatrix (n : ℕ) :
    (squareCycleRedMatrix n).adjugateGcd = Nat.fib n * Nat.gcd n (Nat.fib n) := by
  let M := squareCycleRedMatrix n; let F : ℤ := Nat.fib n; let g := Nat.gcd n (Nat.fib n)
  let a := ∑ k ∈ Finset.range n, squareCycleRecVec k 1
  let b := ∑ k ∈ Finset.range n, squareCycleRecVec k 2
  have hadj : M.adjugate = !![F ^ 2, 0, 0; -a * F, (n : ℤ) * F, 0; -b * F, 0, (n : ℤ) * F] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, F, a, b, Matrix.adjugate_apply, Matrix.det_fin_three,
        squareCycleRedMatrix_apply] <;> ring
  have hdvd1 : Nat.fib n * g ∣ M.adjugateGcd := by
    rw [Matrix.dvd_adjugateGcd_iff]
    have hint (z : ℤ) (hz : (g : ℤ) * F ∣ z) : Nat.fib n * g ∣ z.natAbs := by
      rw [← Int.natAbs_natCast (Nat.fib n * g), Int.natAbs_dvd_natAbs]
      simpa [Nat.cast_mul, mul_comm] using hz
    have ha1 := gcd_fib_dvd_sum_squareCycleRecVec_one n
    have hb1 := gcd_fib_dvd_sum_squareCycleRecVec_two n
    intro i j; rw [hadj]; fin_cases i <;> fin_cases j <;> dsimp <;> first
      | exact dvd_zero _
      | exact hint _ (mul_dvd_mul_right (dvd_neg.mpr ha1) F)
      | exact hint _ (mul_dvd_mul_right (dvd_neg.mpr hb1) F)
      | exact hint _ (mul_dvd_mul_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) F)
      | exact hint _ (by
          rw [sq]
          exact mul_dvd_mul_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) F)
  have hdvd2 : M.adjugateGcd ∣ Nat.fib n * g := by
    have h00 := M.adjugateGcd_dvd_natAbs_adjugate 0 0
    have h11 := M.adjugateGcd_dvd_natAbs_adjugate 1 1; rw [hadj] at h00 h11
    change M.adjugateGcd ∣ (F ^ 2).natAbs at h00
    change M.adjugateGcd ∣ ((n : ℤ) * F).natAbs at h11
    simp only [F, sq, Int.natAbs_mul, Int.natAbs_natCast] at h00 h11
    have hg := Nat.dvd_gcd h11 h00; rwa [Nat.gcd_mul_right, mul_comm] at hg
  exact Nat.dvd_antisymm hdvd2 hdvd1

private lemma adjugateGcd_diagonal_three (d : Fin 3 → ℤ) (h01 : d 0 ∣ d 1) (h12 : d 1 ∣ d 2) :
    (Matrix.diagonal d).adjugateGcd = (d 0 * d 1).natAbs := by
  have hadj : (Matrix.diagonal d).adjugate =
      !![d 1 * d 2, 0, 0; 0, d 0 * d 2, 0; 0, 0, d 0 * d 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_apply, Matrix.det_fin_three]
  have hdvd1 : (d 0 * d 1).natAbs ∣ (Matrix.diagonal d).adjugateGcd := by
    rw [Matrix.dvd_adjugateGcd_iff]; intro i j; rw [hadj]
    fin_cases i <;> fin_cases j <;> dsimp <;> first
      | exact dvd_zero _ | exact dvd_rfl
      | (rw [Int.natAbs_dvd_natAbs]; exact mul_dvd_mul h01 h12)
      | (rw [Int.natAbs_dvd_natAbs]; exact mul_dvd_mul_left (d 0) h12)
  exact Nat.dvd_antisymm
    (by have h := (Matrix.diagonal d).adjugateGcd_dvd_natAbs_adjugate 2 2; rwa [hadj] at h) hdvd1

private lemma exists_snf_squareCycleRedMatrix {n : ℕ} (hn : 3 ≤ n) :
    ∃ L R : SpecialLinearGroup (Fin 3) ℤ,
      (L : Matrix (Fin 3) (Fin 3) ℤ) * squareCycleRedMatrix n * (R : Matrix (Fin 3) (Fin 3) ℤ) =
        Matrix.diagonal ![(Nat.gcd n (Nat.fib n) : ℤ), (Nat.fib n : ℤ),
          ((n * Nat.fib n / Nat.gcd n (Nat.fib n) : ℕ) : ℤ)] := by
  let M := squareCycleRedMatrix n; let g := Nat.gcd n (Nat.fib n)
  obtain ⟨L, R, d, hd_pos, hd_dvd, hsnf⟩ :=
    Matrix.exists_smith_normal_form_of_det_pos M (det_squareCycleRedMatrix_pos hn)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hF_pos : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
  have hd0_gcd : d 0 = Finset.univ.gcd fun p : Fin 3 × Fin 3 ↦ M p.1 p.2 :=
    Matrix.invariant_factor_zero_eq_gcd M d (fun k ↦ hd_dvd (Fin.zero_le k)) (hd_pos 0).le
      L.toGL R.toGL hsnf
  have hd0 : d 0 = (g : ℤ) := by
    have hg_all : ∀ p : Fin 3 × Fin 3, (g : ℤ) ∣ M p.1 p.2 := fun ⟨i, j⟩ ↦ by
      fin_cases i <;> fin_cases j <;> simp only [M, squareCycleRedMatrix_apply] <;> first
        | exact dvd_zero _ | exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
        | exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
        | exact gcd_fib_dvd_sum_squareCycleRecVec_one n
        | exact gcd_fib_dvd_sum_squareCycleRecVec_two n
    rw [← Int.natAbs_of_nonneg (hd_pos 0).le]; congr 1
    refine Nat.dvd_antisymm (Nat.dvd_gcd
      (by rw [← Int.natAbs_natCast n, Int.natAbs_dvd_natAbs]
          exact hd0_gcd ▸ Finset.gcd_dvd (Finset.mem_univ ((0 : Fin 3), 0)))
      (by rw [← Int.natAbs_natCast (Nat.fib n), Int.natAbs_dvd_natAbs]
          exact hd0_gcd ▸ Finset.gcd_dvd (Finset.mem_univ ((1 : Fin 3), 1))))
      (by rw [← Int.natAbs_natCast g, Int.natAbs_dvd_natAbs]
          exact hd0_gcd ▸ Finset.dvd_gcd fun p _ ↦ hg_all p)
  have hd1 : d 1 = (Nat.fib n : ℤ) := by
    have hadj_eq : (Matrix.diagonal d).adjugateGcd = M.adjugateGcd := by
      rw [← hsnf, Matrix.adjugateGcd_mul_of_isUnit_det (by rw [L.prop]; exact isUnit_one)
        (by rw [R.prop]; exact isUnit_one)]
    rw [adjugateGcd_diagonal_three d (hd_dvd (by decide)) (hd_dvd (by decide)),
      adjugateGcd_squareCycleRedMatrix n] at hadj_eq
    have heq_int := congrArg (Nat.cast (R := ℤ)) hadj_eq
    rw [Int.natAbs_of_nonneg (mul_nonneg (hd_pos 0).le (hd_pos 1).le), Nat.cast_mul, hd0,
      mul_comm (Nat.fib n : ℤ) (g : ℤ)] at heq_int
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') heq_int
  have hd2 : d 2 = ((n * Nat.fib n / g : ℕ) : ℤ) := by
    have hdet := congrArg Matrix.det hsnf
    rw [Matrix.det_mul, Matrix.det_mul, L.prop, R.prop, one_mul, mul_one, Matrix.det_diagonal,
      Fin.prod_univ_three, det_squareCycleRedMatrix, hd0, hd1] at hdet
    have hz : (g : ℤ) * ((n * Nat.fib n / g : ℕ) : ℤ) = (n : ℤ) * (Nat.fib n : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    exact mul_left_cancel₀ (mul_ne_zero (Int.natCast_ne_zero.mpr hg_pos.ne')
      (Int.natCast_ne_zero.mpr hF_pos.ne')) (by linear_combination -hdet - (Nat.fib n : ℤ) * hz)
  exact ⟨L, R, (fin_three_ext hd0 hd1 hd2 :
    d = ![(g : ℤ), (Nat.fib n : ℤ), ((n * Nat.fib n / g : ℕ) : ℤ)]) ▸ hsnf⟩

end FiveAdicSNF

/-! ### 4. Hou–Woo–Chen Classification, Order, and Non-Cyclicity -/

section HouWooChen

private noncomputable def intCokernelDiagonalEquiv3 (d : Fin 3 → ℤ) (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).intCokernel ≃+
      ZMod (d 0).natAbs × ZMod (d 1).natAbs × ZMod (d 2).natAbs := by
  let φ : (Fin 3 → ℤ) →+ ZMod (d 0).natAbs × ZMod (d 1).natAbs × ZMod (d 2).natAbs :=
    { toFun := fun v ↦ ((v 0 : ZMod (d 0).natAbs), (v 1 : ZMod (d 1).natAbs),
        (v 2 : ZMod (d 2).natAbs)), map_zero' := by simp, map_add' := fun _ _ ↦ by ext <;> simp }
  have hsurj : Function.Surjective φ := fun ⟨a, b, c⟩ ↦
    let ⟨x, hx⟩ := ZMod.intCast_surjective a; let ⟨y, hy⟩ := ZMod.intCast_surjective b
    let ⟨z, hz⟩ := ZMod.intCast_surjective c; ⟨![x, y, z], by simp [φ, hx, hy, hz]⟩
  have hker : φ.ker = (LinearMap.range (Matrix.diagonal d).mulVecLin).toAddSubgroup := by
    ext v; simp only [AddMonoidHom.mem_ker, Prod.mk_eq_zero, φ, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_of_nonneg (hd _).le,
      Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.mulVecLin_apply]
    have hm (w : Fin 3 → ℤ) (i : Fin 3) (hw : Matrix.diagonal d *ᵥ w = v) : d i ∣ v i :=
      ⟨w i, by have h := congrFun hw i; simp only [Matrix.mulVec_diagonal] at h; linarith⟩
    exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ ↦ ⟨![a, b, c], by
        ext j; fin_cases j <;> simp [Matrix.mulVec_diagonal, ha, hb, hc, mul_comm]⟩,
      fun ⟨w, hw⟩ ↦ ⟨hm w 0 hw, hm w 1 hw, hm w 2 hw⟩⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

private noncomputable def intCriticalGroupEquivOfEq {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℤ}
    (h : A = B) : A.intCriticalGroup ≃+ B.intCriticalGroup := by subst h; exact AddEquiv.refl _

private def zmodAddEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b := by
  subst h; exact AddEquiv.refl _

private def zmodProd3Equiv {a b c a' b' c' : ℕ} (ha : a = a') (hb : b = b') (hc : c = c') :
    ZMod a × ZMod b × ZMod c ≃+ ZMod a' × ZMod b' × ZMod c' :=
  AddEquiv.prodCongr (zmodAddEquivOfEq ha)
    (AddEquiv.prodCongr (zmodAddEquivOfEq hb) (zmodAddEquivOfEq hc))

/-- **Hou–Woo–Chen (multigraph extension, `n ≥ 3`)**: the critical group of the `4`-regular
multigraph Laplacian `squareCycleLapMatrix n` is isomorphic to `ZMod (Nat.gcd n (Nat.fib n)) ×
ZMod (Nat.fib n) × ZMod (n * Nat.fib n / Nat.gcd n (Nat.fib n))`. -/
noncomputable def squareCycleMultigraphCriticalGroupEquiv {n : ℕ} (hn : 3 ≤ n) :
    (squareCycleLapMatrix n).intCriticalGroup ≃+
      ZMod (Nat.gcd n (Nat.fib n)) × ZMod (Nat.fib n) ×
        ZMod (n * Nat.fib n / Nat.gcd n (Nat.fib n)) := by
  let g := Nat.gcd n (Nat.fib n); let F := Nat.fib n; let q := n * F / g
  let d : Fin 3 → ℤ := ![(g : ℤ), (F : ℤ), (q : ℤ)]
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hF_pos : 0 < F := Nat.fib_pos.mpr (by omega)
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (by omega) hF_pos)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)) hg_pos
  have hd_pos (i : Fin 3) : 0 < d i := by fin_cases i <;> simp [d, hg_pos, hF_pos, hq_pos]
  let hsnf_ex := exists_snf_squareCycleRedMatrix hn
  let L := hsnf_ex.choose; let R := hsnf_ex.choose_spec.choose
  have h_cok : (L * squareCycleRedMatrix n * R : Matrix (Fin 3) (Fin 3) ℤ).intCokernel ≃+
      (Matrix.diagonal d).intCokernel := by rw [hsnf_ex.choose_spec.choose_spec]
  exact (squareCycleMultigraphCriticalGroupEquivThreeByThree hn).trans
    ((Matrix.intCokernelEquivOfUnitMul (M := squareCycleRedMatrix n)
        (by rw [L.prop]; exact isUnit_one) (by rw [R.prop]; exact isUnit_one)).symm.trans
      (h_cok.trans ((intCokernelDiagonalEquiv3 d hd_pos).trans
        (zmodProd3Equiv (Int.natAbs_natCast g) (Int.natAbs_natCast F) (Int.natAbs_natCast q)))))

/-- **Hou–Woo–Chen (2006)**: for every `n ≥ 5`, the critical group of `C_n^2` is isomorphic to
`ZMod (Nat.gcd n (Nat.fib n)) × ZMod (Nat.fib n) ×
ZMod (n * Nat.fib n / Nat.gcd n (Nat.fib n))`. -/
noncomputable def squareCycleCriticalGroupEquiv {n : ℕ} (hn : 5 ≤ n) :
    (PaperLib.Combinatorics.ChipFiring.criticalGroup (squareCycleGraph n)) ≃+
      ZMod (Nat.gcd n (Nat.fib n)) × ZMod (Nat.fib n) ×
        ZMod (n * Nat.fib n / Nat.gcd n (Nat.fib n)) :=
  (intCriticalGroupEquivOfEq (lapMatrix_squareCycleGraph_eq hn)).trans
    (squareCycleMultigraphCriticalGroupEquiv (by omega))

/-- For `n ≥ 3`, `(squareCycleLapMatrix n).intCriticalGroup` has cardinality
`n * (Nat.fib n) ^ 2`. -/
theorem natCard_squareCycleMultigraphCriticalGroup {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (squareCycleLapMatrix n).intCriticalGroup = n * (Nat.fib n) ^ 2 := by
  rw [Nat.card_congr (squareCycleMultigraphCriticalGroupEquivThreeByThree hn).toEquiv,
    Matrix.natCard_intCokernel_of_det_ne_zero (det_squareCycleRedMatrix_pos hn).ne',
    det_squareCycleRedMatrix]; norm_cast

/-- For `n ≥ 5`, `(squareCycleGraph n).criticalGroup` has cardinality `n * (Nat.fib n) ^ 2`. -/
theorem natCard_squareCycleCriticalGroup {n : ℕ} (hn : 5 ≤ n) :
    Nat.card (PaperLib.Combinatorics.ChipFiring.criticalGroup (squareCycleGraph n)) = n *
      (Nat.fib n) ^ 2 := by
  rw [Nat.card_congr (intCriticalGroupEquivOfEq (lapMatrix_squareCycleGraph_eq hn)).toEquiv]
  exact natCard_squareCycleMultigraphCriticalGroup (by omega)

/-- For every `n ≥ 3`, `(squareCycleLapMatrix n).intCriticalGroup` is never cyclic. -/
theorem not_isAddCyclic_squareCycleMultigraphCriticalGroup {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsAddCyclic (squareCycleLapMatrix n).intCriticalGroup := by
  intro hcyc
  have hF : 2 ≤ Nat.fib n := le_trans (by decide : 2 ≤ Nat.fib 3) (Nat.fib_mono hn)
  have hq_pos : 0 < n * Nat.fib n / Nat.gcd n (Nat.fib n) := Nat.div_pos (Nat.le_of_dvd
    (Nat.mul_pos (by omega) (by omega)) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _))
    (Nat.gcd_pos_of_pos_left _ (by omega))
  have : NeZero (Nat.fib n) := ⟨by omega⟩
  have : NeZero (n * Nat.fib n / Nat.gcd n (Nat.fib n)) := ⟨hq_pos.ne'⟩
  have : IsAddCyclic (ZMod (Nat.gcd n (Nat.fib n)) ×
      (ZMod (Nat.fib n) × ZMod (n * Nat.fib n / Nat.gcd n (Nat.fib n)))) :=
    (squareCycleMultigraphCriticalGroupEquiv hn).symm.isAddCyclic.mpr hcyc
  have : IsAddCyclic (ZMod (Nat.fib n) × ZMod (n * Nat.fib n / Nat.gcd n (Nat.fib n))) :=
    isAddCyclic_right_of_prod (ZMod (Nat.gcd n (Nat.fib n))) _
  have hcop := coprime_card_of_isAddCyclic_prod (ZMod (Nat.fib n))
    (ZMod (n * Nat.fib n / Nat.gcd n (Nat.fib n)))
  simp only [Nat.card_zmod] at hcop
  have hdvd : Nat.fib n ∣ n * Nat.fib n / Nat.gcd n (Nat.fib n) :=
    ⟨n / Nat.gcd n (Nat.fib n), by rw [Nat.mul_comm, Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]⟩
  have h1 : Nat.fib n = 1 := by rw [← Nat.gcd_eq_left hdvd]; exact hcop
  omega

/-- For every `n ≥ 5`, `(squareCycleGraph n).criticalGroup` is never cyclic. -/
theorem not_isAddCyclic_squareCycleCriticalGroup {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsAddCyclic (PaperLib.Combinatorics.ChipFiring.criticalGroup (squareCycleGraph n)) :=
      fun hcyc ↦
  not_isAddCyclic_squareCycleMultigraphCriticalGroup (by omega)
    ((intCriticalGroupEquivOfEq (lapMatrix_squareCycleGraph_eq hn)).isAddCyclic.mp hcyc)

end HouWooChen

/-! ### 5. Concrete Witnesses and Sharpness -/

section Witnesses

/-- `squareCycleGraph 5` is the complete graph `⊤ : SimpleGraph (Fin 5)`. -/
theorem squareCycleGraph_five_eq_top : squareCycleGraph 5 = ⊤ := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-- The critical group of `C_5^2 = K_5` is isomorphic to `ZMod 5 × ZMod 5 × ZMod 5`. -/
noncomputable def squareCycleCriticalGroupFiveEquiv :
    (PaperLib.Combinatorics.ChipFiring.criticalGroup
      (squareCycleGraph 5)) ≃+ ZMod 5 × ZMod 5 × ZMod 5 :=
  (squareCycleCriticalGroupEquiv (by decide : 5 ≤ 5)).trans
    (zmodProd3Equiv (by decide) (by decide) (by decide))

/-- `|(squareCycleGraph 5).criticalGroup| = 125`. -/
theorem
  natCard_squareCycleCriticalGroup_five : Nat.card (PaperLib.Combinatorics.ChipFiring.criticalGroup
  (squareCycleGraph 5)) =
    125 := by rw [natCard_squareCycleCriticalGroup (by decide)]; decide

/-- `(squareCycleGraph 5).criticalGroup` is not cyclic. -/
theorem not_isAddCyclic_squareCycleCriticalGroup_five :
    ¬ IsAddCyclic (PaperLib.Combinatorics.ChipFiring.criticalGroup (squareCycleGraph 5)) :=
  not_isAddCyclic_squareCycleCriticalGroup (by decide)

/-- `squareCycleGraph 4` is the complete graph `⊤ : SimpleGraph (Fin 4)`. -/
theorem squareCycleGraph_four_eq_top : squareCycleGraph 4 = ⊤ := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-- Sharpness at `n = 4`: `(squareCycleGraph 4).criticalGroup ≃+ ZMod 4 × ZMod 4`, whereas the
`4`-regular multigraph formula would give `ZMod 1 × ZMod 3 × ZMod 12`. -/
noncomputable def squareCycleCriticalGroupFourEquiv :
    (PaperLib.Combinatorics.ChipFiring.criticalGroup (squareCycleGraph 4)) ≃+ ZMod 4 × ZMod 4 := by
  let L := (squareCycleGraph 4).lapMatrix ℤ
  have hsymm : L.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hker : L *ᵥ (1 : Fin 4 → ℤ) = 0 := by
    ext i; simp only [Pi.zero_apply]; fin_cases i <;> decide
  let K : Matrix (Fin 3) (Fin 3) ℤ := !![3, -1, -1; -1, 3, -1; -1, -1, 3]
  let e3 : Fin 3 ≃ {x : Fin 4 // x ≠ 3} :=
    ⟨fun i ↦ ⟨⟨i.val, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩,
     fun ⟨x, hx⟩ ↦ ⟨x.val, by have : x.val ≠ 3 := fun h ↦ hx (Fin.ext h); omega⟩,
     fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
  let ι4 : {x : Fin 4 // x ≠ 3} → Fin 4 := Subtype.val; let S4 := L.submatrix ι4 ι4
  have hK_eq : S4.submatrix ⇑e3 ⇑e3 = K := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hsub_det : S4.det ≠ 0 := by rw [← Matrix.det_submatrix_equiv_self e3, hK_eq]; decide
  let U : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; 1, 2, 1; 1, 1, 2]
  let V : Matrix (Fin 3) (Fin 3) ℤ := !![1, -1, -1; 0, 1, 0; 0, 0, 1]
  have hU : IsUnit U.det := by rw [show U.det = 1 by decide]; exact isUnit_one
  have hV : IsUnit V.det := by rw [show V.det = 1 by decide]; exact isUnit_one
  have hsnf : U * K * V = Matrix.diagonal ![1, 4, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  let e_unit : ZMod 1 × (ZMod 4 × ZMod 4) ≃+ ZMod 4 × ZMod 4 :=
    ⟨⟨Prod.snd, fun p ↦ (0, p), fun ⟨a, p⟩ ↦ Prod.ext (Subsingleton.elim 0 a) rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩
  exact ((Matrix.intCriticalGroupEquivIntCokernelSubmatrixNe hsymm hker
      (rfl : |(1 : Fin 4 → ℤ) 3|.natAbs = 1) hsub_det).trans
      ((Matrix.intCokernelEquivSubmatrix e3 _).symm.trans
        (QuotientAddGroup.quotientAddEquivOfEq (by rw [hK_eq])))).trans
    (((Matrix.intCokernelEquivOfUnitMul (M := K) hU hV).symm.trans (by rw [hsnf])).trans
      ((intCokernelDiagonalEquiv3 ![1, 4, 4] (fun i ↦ by fin_cases i <;> decide)).trans e_unit))

/-- Sharpness at `n = 4`: `|(squareCycleGraph 4).criticalGroup| = 16 ≠ 36`. -/
theorem natCard_squareCycleCriticalGroup_four :
    Nat.card (PaperLib.Combinatorics.ChipFiring.criticalGroup (squareCycleGraph 4)) = 16 := by
  rw [Nat.card_congr squareCycleCriticalGroupFourEquiv.toEquiv, Nat.card_prod]; simp

/-- The `4`-regular multigraph critical group at `n = 4` is `ZMod 1 × ZMod 3 × ZMod 12`. -/
noncomputable def squareCycleMultigraphCriticalGroupFourEquiv :
    (squareCycleLapMatrix 4).intCriticalGroup ≃+ ZMod 1 × ZMod 3 × ZMod 12 :=
  (squareCycleMultigraphCriticalGroupEquiv (by decide : 3 ≤ 4)).trans
    (zmodProd3Equiv (by decide) (by decide) (by decide))

/-- The `4`-regular multigraph critical group at `n = 4` has cardinality `36`. -/
theorem natCard_squareCycleMultigraphCriticalGroup_four :
    Nat.card (squareCycleLapMatrix 4).intCriticalGroup = 36 := by
  rw [natCard_squareCycleMultigraphCriticalGroup (by decide)]; decide

/-- The `4`-regular multigraph critical group at `n = 3` is `ZMod 1 × ZMod 2 × ZMod 6`. -/
noncomputable def squareCycleMultigraphCriticalGroupThreeEquiv :
    (squareCycleLapMatrix 3).intCriticalGroup ≃+ ZMod 1 × ZMod 2 × ZMod 6 :=
  (squareCycleMultigraphCriticalGroupEquiv (by decide : 3 ≤ 3)).trans
    (zmodProd3Equiv (by decide) (by decide) (by decide))

/-- The `4`-regular multigraph critical group at `n = 3` has cardinality `12`. -/
theorem natCard_squareCycleMultigraphCriticalGroup_three :
    Nat.card (squareCycleLapMatrix 3).intCriticalGroup = 12 := by
  rw [natCard_squareCycleMultigraphCriticalGroup (by decide)]; decide

/-- The `4`-regular multigraph critical group at `n = 3` is not cyclic. -/
theorem not_isAddCyclic_squareCycleMultigraphCriticalGroup_three :
    ¬ IsAddCyclic (squareCycleLapMatrix 3).intCriticalGroup :=
  not_isAddCyclic_squareCycleMultigraphCriticalGroup (by decide)

/-- Sharpness at `n = 2`: `(squareCycleLapMatrix 2).intCriticalGroup ≃+ ZMod 2` (cyclic of order
`2`), showing `3 ≤ n` is sharp for non-cyclicity. -/
noncomputable def squareCycleMultigraphCriticalGroupTwoEquiv :
    (squareCycleLapMatrix 2).intCriticalGroup ≃+ ZMod 2 := by
  have hsymm := isSymm_squareCycleLapMatrix 2; have hker := squareCycleLapMatrix_mulVec_one 2
  let e1 : Fin 1 ≃ {x : Fin 2 // x ≠ 1} := ⟨fun _ ↦ ⟨0, by decide⟩, fun _ ↦ 0,
    fun i ↦ by fin_cases i; rfl, fun ⟨x, hx⟩ ↦ by fin_cases x <;> [rfl; exact absurd rfl hx]⟩
  let D2 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.diagonal ![2]
  let ι2 : {x : Fin 2 // x ≠ 1} → Fin 2 := Subtype.val
  let S2 := (squareCycleLapMatrix 2).submatrix ι2 ι2
  have hD_eq : S2.submatrix ⇑e1 ⇑e1 = D2 := by ext i j; fin_cases i; fin_cases j; decide
  have hsub_det : S2.det ≠ 0 := by rw [← Matrix.det_submatrix_equiv_self e1, hD_eq]; decide
  let φ : (Fin 1 → ℤ) →+ ZMod 2 :=
    { toFun := fun v ↦ (v 0 : ZMod 2), map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  have hsurj : Function.Surjective φ := fun z ↦
    let ⟨a, ha⟩ := ZMod.intCast_surjective z; ⟨fun _ ↦ a, by simpa [φ] using ha⟩
  have hker_φ : φ.ker = (LinearMap.range D2.mulVecLin).toAddSubgroup := by
    ext v; simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
      Matrix.mulVecLin_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, funext fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simpa [D2, Matrix.mulVec_diagonal, mul_comm] using ha.symm⟩,
      fun ⟨w, hw⟩ ↦ ⟨w 0, by
        have h0 := congrFun hw 0
        simp only [D2, Matrix.mulVec_diagonal, Matrix.cons_val_zero] at h0; norm_num; linarith⟩⟩
  exact (Matrix.intCriticalGroupEquivIntCokernelSubmatrixNe hsymm hker
    (rfl : |(1 : Fin 2 → ℤ) 1|.natAbs = 1) hsub_det).trans
    ((Matrix.intCokernelEquivSubmatrix e1 _).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq (by rw [hD_eq])).trans
        ((QuotientAddGroup.quotientAddEquivOfEq hker_φ.symm).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj))))

/-- The `4`-regular multigraph critical group at `n = 2` has cardinality `2`. -/
theorem natCard_squareCycleMultigraphCriticalGroup_two :
    Nat.card (squareCycleLapMatrix 2).intCriticalGroup = 2 := by
  rw [Nat.card_congr squareCycleMultigraphCriticalGroupTwoEquiv.toEquiv, Nat.card_zmod]

/-- The `4`-regular multigraph critical group at `n = 2` is cyclic. -/
theorem isAddCyclic_squareCycleMultigraphCriticalGroup_two :
    IsAddCyclic (squareCycleLapMatrix 2).intCriticalGroup :=
  squareCycleMultigraphCriticalGroupTwoEquiv.symm.isAddCyclic.mp inferInstance

end Witnesses

end SimpleGraph
