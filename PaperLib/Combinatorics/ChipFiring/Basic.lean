/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisors, Chip-Firing, Dollar-Game Duality, and Graph Divisor Distance

This module develops foundational combinatorial divisor and chip-firing theory on finite simple
graphs `G : SimpleGraph V`, built directly on Mathlib's `SimpleGraph.lapMatrix`:

1. **Chip-firing operator and conservation**: `SimpleGraph.chipFire C v := C - G.lapMatrix ℤ *ᵥ v`,
   single-vertex lending (`Pi.single i 1`) and borrowing (`-Pi.single i 1`) moves, total-degree
   conservation (`SimpleGraph.sum_chipFire`), and equivalence under kernel shifts.
2. **Integral Laplacian kernel on connected graphs**: characterization of `G.lapMatrix ℤ *ᵥ w = 0`
   via reachability and via constant functions when `G.Connected`.
3. **Effective divisors, stable divisors, and dollar-game duality**:
   `SimpleGraph.IsEffectiveDivisor`, `SimpleGraph.canonicalStableDivisor` ($K(i) = d_i - 1$),
   `SimpleGraph.IsStableDivisor`, and the canonical involution $C \mapsto K - C$ exchanging
   effective and stable divisors and exchanging borrowing with lending.
4. **$L^1$ firing norm, move sequences, and divisor distance**: `SimpleGraph.firingNorm`,
   `SimpleGraph.DivisorEquiv`, `SimpleGraph.IsShortestPath`, `SimpleGraph.divisorDist`,
   realization via signed single-vertex move sequences (`SimpleGraph.moveSeqVec`),
   `SimpleGraph.IsClosestStableDivisor`, `SimpleGraph.IsClosestEffectiveDivisor`,
   `SimpleGraph.minStableDist`, and `SimpleGraph.minEffectiveDist`.
5. **Non-vacuity and sharpness witnesses**: lending stabilization on `completeGraph (Fin 3)` and
   non-constant Laplacian kernel on disconnected `⊥ : SimpleGraph (Fin 2)`.

## Main declarations

* `SimpleGraph.chipFire`, `SimpleGraph.chipFire_def`, `SimpleGraph.chipFire_apply`,
  `SimpleGraph.chipFire_single_apply`, `SimpleGraph.chipFire_neg_single_apply`,
  `SimpleGraph.sum_chipFire`.
* `SimpleGraph.lapMatrix_mulVec_const_eq_zero`,
  `SimpleGraph.lapMatrix_int_mulVec_eq_zero_iff_forall_reachable`,
  `SimpleGraph.Connected.lapMatrix_mulVec_eq_zero_iff`,
  `SimpleGraph.Connected.chipFire_eq_iff`.
* `SimpleGraph.IsEffectiveDivisor`, `SimpleGraph.canonicalStableDivisor`,
  `SimpleGraph.IsStableDivisor`, `SimpleGraph.isStableDivisor_iff_lt_degree`,
  `SimpleGraph.isStableDivisor_canonicalStableDivisor_sub_iff`,
  `SimpleGraph.chipFire_canonicalStableDivisor_sub`.
* `SimpleGraph.firingNorm`, `SimpleGraph.DivisorEquiv`, `SimpleGraph.IsShortestPath`,
  `SimpleGraph.divisorDist`, `SimpleGraph.moveVec`, `SimpleGraph.moveSeqVec`,
  `SimpleGraph.DivisorEquiv.divisorDist_eq_min_moveSeq_length`,
  `SimpleGraph.IsClosestStableDivisor`, `SimpleGraph.IsClosestEffectiveDivisor`,
  `SimpleGraph.minStableDist`, `SimpleGraph.minEffectiveDist`.

## References

* Marine Cases-Thomas, *On a question of Matt Baker regarding the dollar game*, arXiv:2308.12787
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Finset Matrix

/-! ### 1. Chip-Firing Operator and Degree Conservation -/

section ChipFire

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Applying an integer firing vector `v : V → ℤ` to a divisor `C : V → ℤ` on `G`, producing
`C - G.lapMatrix ℤ *ᵥ v`. Positive coordinates correspond to lending and negative coordinates
correspond to borrowing. -/
def chipFire (C v : V → ℤ) : V → ℤ :=
  C - G.lapMatrix ℤ *ᵥ v

/-- Definitional equation for `SimpleGraph.chipFire`. -/
theorem chipFire_def (C v : V → ℤ) : G.chipFire C v = C - G.lapMatrix ℤ *ᵥ v := rfl

/-- Zero firing vector leaves every divisor unchanged. -/
@[simp, grind =]
theorem chipFire_zero (C : V → ℤ) : G.chipFire C 0 = C := by
  simp [chipFire_def]

/-- Sequential firing adds firing vectors. -/
@[simp, grind =]
theorem chipFire_chipFire (C v w : V → ℤ) :
    G.chipFire (G.chipFire C v) w = G.chipFire C (v + w) := by
  simp only [chipFire_def, Matrix.mulVec_add]
  abel

/-- Firing the sum `v + w` equals firing `v` followed by `w`. -/
theorem chipFire_add (C v w : V → ℤ) :
    G.chipFire C (v + w) = G.chipFire (G.chipFire C v) w :=
  (G.chipFire_chipFire C v w).symm

/-- Firing the difference `v - w` equals firing `v` followed by `-w`. -/
theorem chipFire_sub (C v w : V → ℤ) :
    G.chipFire C (v - w) = G.chipFire (G.chipFire C v) (-w) := by
  rw [sub_eq_add_neg, G.chipFire_add]

/-- Coordinatewise formula for `SimpleGraph.chipFire`. -/
theorem chipFire_apply (C v : V → ℤ) (i : V) :
    G.chipFire C v i =
      C i - (G.degree i : ℤ) * v i + ∑ j ∈ G.neighborFinset i, v j := by
  rw [chipFire_def, Pi.sub_apply, G.lapMatrix_mulVec_apply]
  ring

/-- Lending move at a single vertex `i`: vertex `i` sends one chip to each neighbor. -/
theorem chipFire_single_apply (C : V → ℤ) (i j : V) :
    G.chipFire C (Pi.single i 1) j =
      if j = i then C i - (G.degree i : ℤ) else if G.Adj i j then C j + 1 else C j := by
  rw [G.chipFire_apply]
  have hsum : ∑ k ∈ G.neighborFinset j, (Pi.single i (1 : ℤ) : V → ℤ) k =
      if G.Adj i j then 1 else 0 := by
    simp only [Pi.single_apply, Finset.sum_ite_eq', mem_neighborFinset, adj_comm]
  rw [hsum]
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp only [hji, ↓reduceIte, Pi.single_eq_of_ne hji, mul_zero, sub_zero]
    split_ifs <;> ring

/-- Borrowing move at a single vertex `i`: vertex `i` receives one chip from each neighbor. -/
theorem chipFire_neg_single_apply (C : V → ℤ) (i j : V) :
    G.chipFire C (-Pi.single i 1) j =
      if j = i then C i + (G.degree i : ℤ) else if G.Adj i j then C j - 1 else C j := by
  rw [G.chipFire_apply]
  have hsum : ∑ k ∈ G.neighborFinset j, (-Pi.single i (1 : ℤ) : V → ℤ) k =
      if G.Adj i j then -1 else 0 := by
    simp only [Pi.neg_apply, Pi.single_apply, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      mem_neighborFinset, adj_comm]
    split_ifs <;> simp
  rw [hsum]
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp only [hji, ↓reduceIte, Pi.neg_apply, Pi.single_eq_of_ne hji, neg_zero, mul_zero,
      sub_zero]
    split_ifs <;> ring

/-- Every column of `G.lapMatrix ℤ` sums to zero, so `∑ i, (G.lapMatrix ℤ *ᵥ v) i = 0`. -/
theorem sum_lapMatrix_mulVec_eq_zero (v : V → ℤ) : ∑ i : V, (G.lapMatrix ℤ *ᵥ v) i = 0 := by
  have hdot : (1 : V → ℤ) ⬝ᵥ (G.lapMatrix ℤ *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.isSymm_lapMatrix ℤ,
      G.lapMatrix_mulVec_one_eq_zero ℤ, zero_dotProduct]
  simpa [dotProduct] using hdot

/-- Chip firing preserves the total number of chips on the graph. -/
@[simp, grind =]
theorem sum_chipFire (C v : V → ℤ) : ∑ i : V, G.chipFire C v i = ∑ i : V, C i := by
  simp [chipFire_def, G.sum_lapMatrix_mulVec_eq_zero v]

/-- Two firing vectors produce the same divisor iff their difference lies in `ker (G.lapMatrix ℤ)`.
-/
theorem chipFire_eq_iff_lapMatrix_mulVec_sub_eq_zero (C v w : V → ℤ) :
    G.chipFire C v = G.chipFire C w ↔ G.lapMatrix ℤ *ᵥ (v - w) = 0 := by
  rw [chipFire_def, chipFire_def, Matrix.mulVec_sub]
  constructor
  · intro h
    have h1 := congrArg (C - ·) h
    have h2 : G.lapMatrix ℤ *ᵥ v = G.lapMatrix ℤ *ᵥ w := by
      simpa [sub_sub_cancel] using h1
    exact sub_eq_zero.mpr h2
  · intro h
    rw [sub_eq_zero.mp h]

end ChipFire

/-! ### 2. Integral Laplacian Kernel on Connected Graphs -/

section Kernel

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Constant vectors lie in the integer Laplacian kernel of every graph. -/
theorem lapMatrix_mulVec_const_eq_zero (c : ℤ) : G.lapMatrix ℤ *ᵥ (fun _ ↦ c) = 0 := by
  have hconst : (fun _ : V ↦ c) = c • (1 : V → ℤ) := by ext i; simp
  rw [hconst, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℤ, smul_zero]

/-- Shifting a firing vector by a global constant leaves `G.chipFire C` unchanged. -/
theorem chipFire_add_const (C v : V → ℤ) (c : ℤ) :
    G.chipFire C (v + fun _ ↦ c) = G.chipFire C v := by
  rw [← G.chipFire_chipFire, G.chipFire_def _ (fun _ ↦ c), G.lapMatrix_mulVec_const_eq_zero,
    sub_zero]

/-- An integer vector `w` lies in `ker (G.lapMatrix ℤ)` iff it is constant on each connected
component of `G`. -/
theorem lapMatrix_int_mulVec_eq_zero_iff_forall_reachable (w : V → ℤ) :
    G.lapMatrix ℤ *ᵥ w = 0 ↔ ∀ i j : V, G.Reachable i j → w i = w j := by
  have hcast : G.lapMatrix ℝ *ᵥ (fun i ↦ (w i : ℝ)) = 0 ↔ G.lapMatrix ℤ *ᵥ w = 0 := by
    have hmul : ∀ i : V, (G.lapMatrix ℝ *ᵥ (fun j ↦ (w j : ℝ))) i =
        ((G.lapMatrix ℤ *ᵥ w) i : ℝ) := fun i ↦ by
      simp only [G.lapMatrix_mulVec_apply']
      push_cast
      rfl
    constructor
    · intro h
      ext i
      have hi : ((G.lapMatrix ℤ *ᵥ w) i : ℝ) = 0 := (hmul i).symm.trans (congrFun h i)
      exact_mod_cast hi
    · intro h
      ext i
      rw [hmul i, congrFun h i, Pi.zero_apply, Int.cast_zero, Pi.zero_apply]
  rw [← hcast, G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦ Int.cast_inj

/-- On a connected graph `G`, `ker (G.lapMatrix ℤ)` consists precisely of the constant functions. -/
theorem Connected.lapMatrix_mulVec_eq_zero_iff (hG : G.Connected) {w : V → ℤ} :
    G.lapMatrix ℤ *ᵥ w = 0 ↔ ∃ c : ℤ, w = fun _ ↦ c := by
  rw [G.lapMatrix_int_mulVec_eq_zero_iff_forall_reachable]
  constructor
  · intro h
    have ⟨v₀⟩ := hG.nonempty
    exact ⟨w v₀, funext fun i ↦ h i v₀ (hG.preconnected i v₀)⟩
  · rintro ⟨c, rfl⟩ i j _
    rfl

/-- On a connected graph `G`, two firing vectors give the same divisor iff they differ by a
global integer constant. -/
theorem Connected.chipFire_eq_iff (hG : G.Connected) {C v w : V → ℤ} :
    G.chipFire C v = G.chipFire C w ↔ ∃ c : ℤ, v = w + fun _ ↦ c := by
  rw [G.chipFire_eq_iff_lapMatrix_mulVec_sub_eq_zero, hG.lapMatrix_mulVec_eq_zero_iff]
  exact exists_congr fun c ↦ sub_eq_iff_eq_add'

end Kernel

/-! ### 3. Effective Divisors, Stable Divisors, and Dollar-Game Duality -/

section EffectiveDivisor

variable {V : Type*}

/-- A divisor `C : V → ℤ` is effective if every vertex carries at least `0` chips. -/
def IsEffectiveDivisor (C : V → ℤ) : Prop :=
  ∀ i : V, 0 ≤ C i

/-- Definitional equation for `SimpleGraph.IsEffectiveDivisor`. -/
theorem isEffectiveDivisor_def (C : V → ℤ) :
    IsEffectiveDivisor C = ∀ i : V, 0 ≤ C i := rfl

/-- Characterization of `IsEffectiveDivisor`. -/
@[simp, grind =]
theorem isEffectiveDivisor_iff (C : V → ℤ) :
    IsEffectiveDivisor C ↔ ∀ i : V, 0 ≤ C i := Iff.rfl

/-- Order-theoretic characterization `0 ≤ C` of `IsEffectiveDivisor`. -/
theorem isEffectiveDivisor_iff_le (C : V → ℤ) :
    IsEffectiveDivisor C ↔ 0 ≤ C := Iff.rfl

end EffectiveDivisor

section DivisorsAndDuality

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The maximal stable divisor $K_G(i) = \deg_G(i) - 1$ of a finite simple graph `G`. -/
def canonicalStableDivisor (i : V) : ℤ :=
  (G.degree i : ℤ) - 1

/-- Definitional equation for `SimpleGraph.canonicalStableDivisor`. -/
theorem canonicalStableDivisor_def :
    G.canonicalStableDivisor = fun i ↦ (G.degree i : ℤ) - 1 := rfl

/-- Pointwise evaluation of `SimpleGraph.canonicalStableDivisor`. -/
@[simp, grind =]
theorem canonicalStableDivisor_apply (i : V) :
    G.canonicalStableDivisor i = (G.degree i : ℤ) - 1 := rfl

/-- A divisor `C : V → ℤ` is stable on `G` if `C i ≤ G.degree i - 1` at every vertex `i`. -/
def IsStableDivisor (C : V → ℤ) : Prop :=
  ∀ i : V, C i ≤ G.canonicalStableDivisor i

/-- Definitional equation for `SimpleGraph.IsStableDivisor`. -/
theorem isStableDivisor_def (C : V → ℤ) :
    G.IsStableDivisor C = ∀ i : V, C i ≤ G.canonicalStableDivisor i := rfl

/-- Coordinatewise characterization of `SimpleGraph.IsStableDivisor`. -/
@[simp, grind =]
theorem isStableDivisor_iff (C : V → ℤ) :
    G.IsStableDivisor C ↔ ∀ i : V, C i ≤ (G.degree i : ℤ) - 1 := Iff.rfl

/-- Strict degree-bound characterization `∀ i, C i < G.degree i` of `IsStableDivisor`. -/
theorem isStableDivisor_iff_lt_degree (C : V → ℤ) :
    G.IsStableDivisor C ↔ ∀ i : V, C i < (G.degree i : ℤ) := by
  simp only [isStableDivisor_iff]
  exact forall_congr' fun i ↦ Int.le_sub_one_iff

/-- Order-theoretic characterization `C ≤ G.canonicalStableDivisor` of `IsStableDivisor`. -/
theorem isStableDivisor_iff_le_canonical (C : V → ℤ) :
    G.IsStableDivisor C ↔ C ≤ G.canonicalStableDivisor := Iff.rfl

/-- The canonical divisor `K_G` is itself stable. -/
theorem isStableDivisor_canonicalStableDivisor : G.IsStableDivisor G.canonicalStableDivisor :=
  fun _ ↦ le_rfl

/-- A divisor `C` is stable iff lending at any vertex `i` leaves `i` with strictly fewer than `0`
chips. -/
theorem isStableDivisor_iff_lending_apply_neg [DecidableEq V] (C : V → ℤ) :
    G.IsStableDivisor C ↔ ∀ i : V, G.chipFire C (Pi.single i 1) i < 0 := by
  rw [G.isStableDivisor_iff_lt_degree]
  refine forall_congr' fun i ↦ ?_
  rw [G.chipFire_single_apply]
  simp

/-- Under the involution `C ↦ K_G - C`, stability corresponds to effectivity. -/
theorem isStableDivisor_canonicalStableDivisor_sub_iff (C : V → ℤ) :
    G.IsStableDivisor (G.canonicalStableDivisor - C) ↔ IsEffectiveDivisor C := by
  simp only [isStableDivisor_iff, isEffectiveDivisor_iff, Pi.sub_apply,
    canonicalStableDivisor_apply]
  exact forall_congr' fun i ↦ by omega

/-- Under the involution `C ↦ K_G - C`, effectivity corresponds to stability. -/
theorem isEffectiveDivisor_canonicalStableDivisor_sub_iff (C : V → ℤ) :
    IsEffectiveDivisor (G.canonicalStableDivisor - C) ↔ G.IsStableDivisor C := by
  simp only [isEffectiveDivisor_iff, isStableDivisor_iff, Pi.sub_apply,
    canonicalStableDivisor_apply]
  exact forall_congr' fun i ↦ by omega

/-- The involution `C ↦ K_G - C` intertwines borrowing moves (`-v`) with lending moves (`v`). -/
theorem chipFire_canonicalStableDivisor_sub [DecidableEq V] (C v : V → ℤ) :
    G.chipFire (G.canonicalStableDivisor - C) v =
      G.canonicalStableDivisor - G.chipFire C (-v) := by
  rw [chipFire_def, chipFire_def, Matrix.mulVec_neg]
  abel

/-- Equivalent form of `SimpleGraph.chipFire_canonicalStableDivisor_sub`. -/
theorem canonicalStableDivisor_sub_chipFire [DecidableEq V] (C v : V → ℤ) :
    G.canonicalStableDivisor - G.chipFire C (-v) =
      G.chipFire (G.canonicalStableDivisor - C) v :=
  (G.chipFire_canonicalStableDivisor_sub C v).symm

end DivisorsAndDuality

/-! ### 4. $L^1$ Firing Norm, Reachability, Distance, and Closest Stable Divisors -/

section FiringNorm

variable {V : Type*} [Fintype V]

/-- The $L^1$ move count $\lvert v \rvert_1 = \sum_{i \in V} \lvert v_i \rvert$ of an integer
firing vector `v : V → ℤ`. -/
def firingNorm (v : V → ℤ) : ℕ :=
  ∑ i : V, (v i).natAbs

/-- Definitional equation for `SimpleGraph.firingNorm`. -/
theorem firingNorm_def (v : V → ℤ) : firingNorm v = ∑ i : V, (v i).natAbs := rfl

/-- The zero firing vector has $L^1$ norm `0`. -/
@[simp, grind =]
theorem firingNorm_zero : firingNorm (0 : V → ℤ) = 0 := by
  simp [firingNorm_def]

/-- Negating a firing vector preserves its $L^1$ norm. -/
@[simp, grind =]
theorem firingNorm_neg (v : V → ℤ) : firingNorm (-v) = firingNorm v := by
  simp [firingNorm_def]

/-- Any single lending or borrowing move `Pi.single i 1` has $L^1$ norm `1`. -/
@[simp, grind =]
theorem firingNorm_single [DecidableEq V] (i : V) :
    firingNorm (Pi.single i (1 : ℤ)) = 1 := by
  simp only [firingNorm_def]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun hi ↦ False.elim (hi (mem_univ i)))]
  simp

/-- Cast of `firingNorm v` to `ℤ` equals the sum of integer absolute values. -/
theorem firingNorm_coe_int (v : V → ℤ) :
    (firingNorm v : ℤ) = ∑ i : V, |v i| := by
  simp [firingNorm_def]

/-- For a non-negative firing vector `v`, `(firingNorm v : ℤ) = ∑ i, v i`. -/
theorem firingNorm_eq_sum_of_nonneg {v : V → ℤ} (hv : ∀ i : V, 0 ≤ v i) :
    (firingNorm v : ℤ) = ∑ i : V, v i := by
  rw [firingNorm_coe_int]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hv i)

/-- Monotonicity of `firingNorm` for coordinatewise ordered non-negative vectors. -/
theorem firingNorm_le_of_nonneg_of_le {v₀ v₁ : V → ℤ} (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hle : ∀ i, v₀ i ≤ v₁ i) : firingNorm v₀ ≤ firingNorm v₁ := by
  have hv₁ : ∀ i, 0 ≤ v₁ i := fun i ↦ (hv₀ i).trans (hle i)
  zify
  rw [firingNorm_eq_sum_of_nonneg hv₀, firingNorm_eq_sum_of_nonneg hv₁]
  exact Finset.sum_le_sum fun i _ ↦ hle i

/-- `firingNorm v = 0` iff `v = 0`. -/
@[simp, grind =]
theorem firingNorm_eq_zero_iff (v : V → ℤ) : firingNorm v = 0 ↔ v = 0 := by
  simp only [firingNorm_def, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    Int.natAbs_eq_zero, funext_iff, Pi.zero_apply]

/-- Triangle inequality for `firingNorm`. -/
theorem firingNorm_add_le (v w : V → ℤ) : firingNorm (v + w) ≤ firingNorm v + firingNorm w := by
  simp only [firingNorm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (v i) (w i)

/-- Scaling a firing vector by `c : ℤ` multiplies its `L¹` firing norm by `c.natAbs`. -/
@[simp]
theorem firingNorm_const_mul (c : ℤ) (v : V → ℤ) :
    firingNorm (fun i ↦ c * v i) = c.natAbs * firingNorm v := by
  simp only [firingNorm_def, Int.natAbs_mul, ← Finset.mul_sum]

/-- Scaling a firing vector via `c • v` multiplies its `L¹` firing norm by `c.natAbs`. -/
theorem firingNorm_smul (c : ℤ) (v : V → ℤ) : firingNorm (c • v) = c.natAbs * firingNorm v :=
  firingNorm_const_mul c v

end FiringNorm

section MoveSeq

variable {V : Type*} [DecidableEq V]

/-- Firing vector corresponding to a single signed move `(i, b)` (`true` = lend, `false` = borrow).
-/
def moveVec (m : V × Bool) : V → ℤ :=
  if m.2 then Pi.single m.1 1 else -Pi.single m.1 1

/-- Definitional equation for `SimpleGraph.moveVec`. -/
theorem moveVec_def (m : V × Bool) :
    moveVec m = if m.2 then Pi.single m.1 1 else -Pi.single m.1 1 := rfl

/-- The firing norm of any single signed move is `1`. -/
@[simp, grind =]
theorem firingNorm_moveVec [Fintype V] (m : V × Bool) : firingNorm (moveVec m) = 1 := by
  cases hb : m.2 <;> simp [moveVec_def, hb]

/-- Net firing vector of a sequence of signed lending/borrowing moves. -/
def moveSeqVec (ms : List (V × Bool)) : V → ℤ :=
  (ms.map moveVec).sum

/-- Definitional equation for `SimpleGraph.moveSeqVec`. -/
theorem moveSeqVec_def (ms : List (V × Bool)) : moveSeqVec ms = (ms.map moveVec).sum := rfl

/-- The empty move sequence has net firing vector `0`. -/
@[simp, grind =]
theorem moveSeqVec_nil : moveSeqVec ([] : List (V × Bool)) = 0 := rfl

/-- Prepending a signed move adds its move vector. -/
@[simp, grind =]
theorem moveSeqVec_cons (m : V × Bool) (ms : List (V × Bool)) :
    moveSeqVec (m :: ms) = moveVec m + moveSeqVec ms := rfl

/-- Appending move sequences adds their net firing vectors. -/
@[simp, grind =]
theorem moveSeqVec_append (ms₁ ms₂ : List (V × Bool)) :
    moveSeqVec (ms₁ ++ ms₂) = moveSeqVec ms₁ + moveSeqVec ms₂ := by
  simp [moveSeqVec_def]

/-- The $L^1$ norm of `moveSeqVec ms` is at most the number of moves `ms.length`. -/
theorem firingNorm_moveSeqVec_le [Fintype V] (ms : List (V × Bool)) :
    firingNorm (moveSeqVec ms) ≤ ms.length := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    calc
      firingNorm (moveSeqVec (m :: ms))
          = firingNorm (moveVec m + moveSeqVec ms) := rfl
      _ ≤ firingNorm (moveVec m) + firingNorm (moveSeqVec ms) := firingNorm_add_le _ _
      _ = 1 + firingNorm (moveSeqVec ms) := by rw [firingNorm_moveVec]
      _ ≤ 1 + ms.length := Nat.add_le_add_left ih 1
      _ = (m :: ms).length := by simp [Nat.add_comm]

private lemma moveSeqVec_replicate_true (i : V) (n : ℕ) :
    moveSeqVec (List.replicate n (i, true)) = (n : ℤ) • Pi.single i 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, moveSeqVec_cons, ih]
    ext j
    by_cases hj : j = i <;> simp [moveVec_def, hj]; ring

private lemma moveSeqVec_replicate_false (i : V) (n : ℕ) :
    moveSeqVec (List.replicate n (i, false)) = (-(n : ℤ)) • Pi.single i 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, moveSeqVec_cons, ih]
    ext j
    by_cases hj : j = i <;> simp [moveVec_def, hj]

private lemma exists_moveSeq_single (i : V) (a : ℤ) :
    ∃ ms : List (V × Bool), moveSeqVec ms = a • Pi.single i 1 ∧ ms.length = a.natAbs := by
  by_cases ha : 0 ≤ a
  · refine ⟨List.replicate a.natAbs (i, true), ?_, by simp⟩
    rw [moveSeqVec_replicate_true, Int.natAbs_of_nonneg ha]
  · refine ⟨List.replicate a.natAbs (i, false), ?_, by simp⟩
    rw [moveSeqVec_replicate_false, Int.ofNat_natAbs_of_nonpos (le_of_not_ge ha), neg_neg]

/-- Every firing vector `v : V → ℤ` is realized by a sequence of single-vertex lending/borrowing
moves of exact length `firingNorm v`. -/
theorem exists_moveSeq_of_vector [Fintype V] (v : V → ℤ) :
    ∃ ms : List (V × Bool), moveSeqVec ms = v ∧ ms.length = firingNorm v := by
  have hsum : ∑ i ∈ (Finset.univ : Finset V), v i • Pi.single i (1 : ℤ) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  suffices h : ∀ s : Finset V, ∃ ms : List (V × Bool),
      moveSeqVec ms = ∑ i ∈ s, v i • Pi.single i (1 : ℤ) ∧
        ms.length = ∑ i ∈ s, (v i).natAbs by
    obtain ⟨ms, hms, hlen⟩ := h Finset.univ
    exact ⟨ms, hms.trans hsum, hlen⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ms₁, hms₁, hlen₁⟩ := exists_moveSeq_single i (v i)
    obtain ⟨ms₂, hms₂, hlen₂⟩ := ih
    refine ⟨ms₁ ++ ms₂, ?_, ?_⟩
    · rw [moveSeqVec_append, hms₁, hms₂, Finset.sum_insert hi]
    · rw [List.length_append, hlen₁, hlen₂, Finset.sum_insert hi]

end MoveSeq

section Distance

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Linear equivalence (reachability) of divisors under chip firing: `C₂` is reachable from `C₁`
by some sequence of lending and borrowing moves. -/
def DivisorEquiv (C₁ C₂ : V → ℤ) : Prop :=
  ∃ v : V → ℤ, G.chipFire C₁ v = C₂

/-- Definitional equation for `SimpleGraph.DivisorEquiv`. -/
theorem divisorEquiv_def (C₁ C₂ : V → ℤ) :
    G.DivisorEquiv C₁ C₂ = ∃ v : V → ℤ, G.chipFire C₁ v = C₂ := rfl

/-- Characterization of `SimpleGraph.DivisorEquiv`. -/
theorem divisorEquiv_iff (C₁ C₂ : V → ℤ) :
    G.DivisorEquiv C₁ C₂ ↔ ∃ v : V → ℤ, G.chipFire C₁ v = C₂ := Iff.rfl

/-- Reflexivity of `SimpleGraph.DivisorEquiv`. -/
@[refl]
theorem divisorEquiv_refl (C : V → ℤ) : G.DivisorEquiv C C :=
  ⟨0, G.chipFire_zero C⟩

end Distance

section DivisorEquivDot

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Symmetry of `SimpleGraph.DivisorEquiv`. -/
@[symm]
theorem DivisorEquiv.symm {C₁ C₂ : V → ℤ} (h : G.DivisorEquiv C₁ C₂) :
    G.DivisorEquiv C₂ C₁ := by
  rcases h with ⟨v, rfl⟩
  exact ⟨-v, by simp⟩

/-- Transitivity of `SimpleGraph.DivisorEquiv`. -/
@[trans]
theorem DivisorEquiv.trans {C₁ C₂ C₃ : V → ℤ} (h₁ : G.DivisorEquiv C₁ C₂)
    (h₂ : G.DivisorEquiv C₂ C₃) : G.DivisorEquiv C₁ C₃ := by
  rcases h₁ with ⟨v, rfl⟩
  rcases h₂ with ⟨w, rfl⟩
  exact ⟨v + w, by simp⟩

end DivisorEquivDot

section DistanceCont

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `SimpleGraph.DivisorEquiv` is an equivalence relation on `V → ℤ`. -/
theorem equivalence_divisorEquiv : Equivalence G.DivisorEquiv :=
  ⟨G.divisorEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The involution `C ↦ K_G - C` preserves and reflects `SimpleGraph.DivisorEquiv`. -/
@[simp, grind =]
theorem divisorEquiv_canonicalStableDivisor_sub_iff (C₁ C₂ : V → ℤ) :
    G.DivisorEquiv (G.canonicalStableDivisor - C₁) (G.canonicalStableDivisor - C₂) ↔
      G.DivisorEquiv C₁ C₂ := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨-v, ?_⟩
    rw [G.chipFire_canonicalStableDivisor_sub] at hv
    exact sub_right_inj.mp hv
  · rintro ⟨v, hv⟩
    exact ⟨-v, by rw [G.chipFire_canonicalStableDivisor_sub, neg_neg, hv]⟩

/-- A firing vector `v` is a shortest path from `C₁` to `C₂` if `G.chipFire C₁ v = C₂` and
no firing vector `w` from `C₁` to `C₂` has smaller `firingNorm`. -/
def IsShortestPath (C₁ C₂ v : V → ℤ) : Prop :=
  G.chipFire C₁ v = C₂ ∧ ∀ w : V → ℤ, G.chipFire C₁ w = C₂ → firingNorm v ≤ firingNorm w

/-- Definitional equation for `SimpleGraph.IsShortestPath`. -/
theorem isShortestPath_def (C₁ C₂ v : V → ℤ) :
    G.IsShortestPath C₁ C₂ v =
      (G.chipFire C₁ v = C₂ ∧ ∀ w : V → ℤ, G.chipFire C₁ w = C₂ → firingNorm v ≤ firingNorm w) :=
  rfl

/-- Characterization of `SimpleGraph.IsShortestPath`. -/
theorem isShortestPath_iff (C₁ C₂ v : V → ℤ) :
    G.IsShortestPath C₁ C₂ v ↔
      G.chipFire C₁ v = C₂ ∧ ∀ w : V → ℤ, G.chipFire C₁ w = C₂ → firingNorm v ≤ firingNorm w :=
  Iff.rfl

/-- The graph chip-firing distance between two divisors: the minimum $L^1$ norm of a firing
vector transforming `C₁` into `C₂` (totalized to `0` when not linearly equivalent; guard with
`G.DivisorEquiv C₁ C₂`). -/
noncomputable def divisorDist (C₁ C₂ : V → ℤ) : ℕ :=
  sInf {m : ℕ | ∃ v : V → ℤ, G.chipFire C₁ v = C₂ ∧ firingNorm v = m}

/-- Definitional equation for `SimpleGraph.divisorDist`. -/
theorem divisorDist_def (C₁ C₂ : V → ℤ) :
    G.divisorDist C₁ C₂ = sInf {m : ℕ | ∃ v : V → ℤ, G.chipFire C₁ v = C₂ ∧ firingNorm v = m} :=
  rfl

/-- Every firing vector from `C₁` to `C₂` upper-bounds `G.divisorDist C₁ C₂`. -/
theorem divisorDist_le_firingNorm {C₁ C₂ v : V → ℤ} (h : G.chipFire C₁ v = C₂) :
    G.divisorDist C₁ C₂ ≤ firingNorm v :=
  Nat.sInf_le ⟨v, h, rfl⟩

/-- `SimpleGraph.divisorDist` is symmetric. -/
theorem divisorDist_symm (C₁ C₂ : V → ℤ) : G.divisorDist C₁ C₂ = G.divisorDist C₂ C₁ := by
  have hset : {m : ℕ | ∃ v : V → ℤ, G.chipFire C₁ v = C₂ ∧ firingNorm v = m} =
      {m : ℕ | ∃ v : V → ℤ, G.chipFire C₂ v = C₁ ∧ firingNorm v = m} := by
    ext m
    constructor <;> rintro ⟨v, hv, hnorm⟩ <;> refine ⟨-v, ?_, by simpa using hnorm⟩
    · rw [← hv, G.chipFire_chipFire, add_neg_cancel, G.chipFire_zero]
    · rw [← hv, G.chipFire_chipFire, add_neg_cancel, G.chipFire_zero]
  simp only [divisorDist_def, hset]

/-- The involution `C ↦ K_G - C` preserves `SimpleGraph.divisorDist`. -/
@[simp, grind =]
theorem divisorDist_canonicalStableDivisor_sub (C₁ C₂ : V → ℤ) :
    G.divisorDist (G.canonicalStableDivisor - C₁) (G.canonicalStableDivisor - C₂) =
      G.divisorDist C₁ C₂ := by
  have hset : {m : ℕ | ∃ v : V → ℤ,
      G.chipFire (G.canonicalStableDivisor - C₁) v = G.canonicalStableDivisor - C₂ ∧
        firingNorm v = m} =
      {m : ℕ | ∃ v : V → ℤ, G.chipFire C₁ v = C₂ ∧ firingNorm v = m} := by
    ext m
    constructor
    · rintro ⟨v, hv, hnorm⟩
      rw [G.chipFire_canonicalStableDivisor_sub] at hv
      exact ⟨-v, sub_right_inj.mp hv, by simpa using hnorm⟩
    · rintro ⟨v, hv, hnorm⟩
      refine ⟨-v, ?_, by simpa using hnorm⟩
      rw [G.chipFire_canonicalStableDivisor_sub, neg_neg, hv]
  simp only [divisorDist_def, hset]

end DistanceCont

section DistanceDot

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any two linearly equivalent divisors admit a shortest path between them. -/
theorem DivisorEquiv.exists_isShortestPath {C₁ C₂ : V → ℤ} (h : G.DivisorEquiv C₁ C₂) :
    ∃ v : V → ℤ, G.IsShortestPath C₁ C₂ v := by
  classical
  have hex : ∃ m : ℕ, ∃ v : V → ℤ, G.chipFire C₁ v = C₂ ∧ firingNorm v = m := by
    rcases h with ⟨v, hv⟩
    exact ⟨firingNorm v, v, hv, rfl⟩
  obtain ⟨v, hv, hnorm⟩ := Nat.find_spec hex
  refine ⟨v, hv, fun w hw ↦ ?_⟩
  rw [hnorm]
  exact Nat.find_min' hex ⟨w, hw, rfl⟩

/-- Linearly equivalent divisors attain `G.divisorDist C₁ C₂` at some firing vector. -/
theorem DivisorEquiv.exists_chipFire_eq_and_firingNorm_eq_divisorDist {C₁ C₂ : V → ℤ}
    (h : G.DivisorEquiv C₁ C₂) :
    ∃ v : V → ℤ, G.chipFire C₁ v = C₂ ∧ firingNorm v = G.divisorDist C₁ C₂ := by
  rcases h with ⟨v₀, hv₀⟩
  have hne : {m : ℕ | ∃ v : V → ℤ, G.chipFire C₁ v = C₂ ∧ firingNorm v = m}.Nonempty :=
    ⟨firingNorm v₀, v₀, hv₀, rfl⟩
  exact Nat.sInf_mem hne

/-- A shortest path has norm equal to `G.divisorDist C₁ C₂`. -/
theorem IsShortestPath.firingNorm_eq_divisorDist {C₁ C₂ v : V → ℤ}
    (h : G.IsShortestPath C₁ C₂ v) : firingNorm v = G.divisorDist C₁ C₂ := by
  apply le_antisymm
  · have hde : G.DivisorEquiv C₁ C₂ := ⟨v, h.1⟩
    obtain ⟨w, hw, hwnorm⟩ := hde.exists_chipFire_eq_and_firingNorm_eq_divisorDist
    exact hwnorm ▸ h.2 w hw
  · exact G.divisorDist_le_firingNorm h.1

/-- Lower-bound characterization of `G.divisorDist C₁ C₂` for linearly equivalent divisors. -/
theorem DivisorEquiv.le_divisorDist_iff {C₁ C₂ : V → ℤ} (h : G.DivisorEquiv C₁ C₂) {m : ℕ} :
    m ≤ G.divisorDist C₁ C₂ ↔ ∀ v : V → ℤ, G.chipFire C₁ v = C₂ → m ≤ firingNorm v := by
  constructor
  · intro hm v hv
    exact hm.trans (G.divisorDist_le_firingNorm hv)
  · intro hm
    obtain ⟨v, hv, hnorm⟩ := h.exists_chipFire_eq_and_firingNorm_eq_divisorDist
    exact hnorm ▸ hm v hv

/-- The divisor distance `G.divisorDist C₁ C₂` equals the minimum number of single-vertex
lending/borrowing moves needed to transform `C₁` into `C₂`. -/
theorem DivisorEquiv.divisorDist_eq_min_moveSeq_length {C₁ C₂ : V → ℤ}
    (h : G.DivisorEquiv C₁ C₂) :
    G.divisorDist C₁ C₂ =
      sInf {k : ℕ | ∃ ms : List (V × Bool),
        G.chipFire C₁ (moveSeqVec ms) = C₂ ∧ ms.length = k} := by
  apply le_antisymm
  · apply le_csInf
    · obtain ⟨v, hv, _⟩ := h.exists_chipFire_eq_and_firingNorm_eq_divisorDist
      obtain ⟨ms, hms, _⟩ := exists_moveSeq_of_vector v
      exact ⟨ms.length, ms, hms.symm ▸ hv, rfl⟩
    · rintro k ⟨ms, hms, rfl⟩
      exact (G.divisorDist_le_firingNorm hms).trans (firingNorm_moveSeqVec_le ms)
  · obtain ⟨v, hv, hnorm⟩ := h.exists_chipFire_eq_and_firingNorm_eq_divisorDist
    obtain ⟨ms, hms, hlen⟩ := exists_moveSeq_of_vector v
    rw [← hnorm, ← hlen]
    exact Nat.sInf_le ⟨ms, hms.symm ▸ hv, rfl⟩

end DistanceDot

section ClosestDivisors

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A stable divisor `C_star` is a closest stable divisor to `C` if it is reachable from `C`
and minimizes `G.divisorDist C X` among all stable divisors `X` reachable from `C`. -/
def IsClosestStableDivisor (C C_star : V → ℤ) : Prop :=
  G.DivisorEquiv C C_star ∧ G.IsStableDivisor C_star ∧
    ∀ X : V → ℤ, G.DivisorEquiv C X → G.IsStableDivisor X →
      G.divisorDist C C_star ≤ G.divisorDist C X

/-- Definitional equation for `SimpleGraph.IsClosestStableDivisor`. -/
theorem isClosestStableDivisor_def (C C_star : V → ℤ) :
    G.IsClosestStableDivisor C C_star =
      (G.DivisorEquiv C C_star ∧ G.IsStableDivisor C_star ∧
        ∀ X : V → ℤ, G.DivisorEquiv C X → G.IsStableDivisor X →
          G.divisorDist C C_star ≤ G.divisorDist C X) := rfl

/-- Characterization of `SimpleGraph.IsClosestStableDivisor`. -/
theorem isClosestStableDivisor_iff (C C_star : V → ℤ) :
    G.IsClosestStableDivisor C C_star ↔
      G.DivisorEquiv C C_star ∧ G.IsStableDivisor C_star ∧
        ∀ X : V → ℤ, G.DivisorEquiv C X → G.IsStableDivisor X →
          G.divisorDist C C_star ≤ G.divisorDist C X := Iff.rfl

/-- An effective divisor `E_star` is a closest effective divisor to `C` if it is reachable from `C`
and minimizes `G.divisorDist C E` among all effective divisors `E` reachable from `C`. -/
def IsClosestEffectiveDivisor (C E_star : V → ℤ) : Prop :=
  G.DivisorEquiv C E_star ∧ IsEffectiveDivisor E_star ∧
    ∀ E : V → ℤ, G.DivisorEquiv C E → IsEffectiveDivisor E →
      G.divisorDist C E_star ≤ G.divisorDist C E

/-- Definitional equation for `SimpleGraph.IsClosestEffectiveDivisor`. -/
theorem isClosestEffectiveDivisor_def (C E_star : V → ℤ) :
    G.IsClosestEffectiveDivisor C E_star =
      (G.DivisorEquiv C E_star ∧ IsEffectiveDivisor E_star ∧
        ∀ E : V → ℤ, G.DivisorEquiv C E → IsEffectiveDivisor E →
          G.divisorDist C E_star ≤ G.divisorDist C E) := rfl

/-- Characterization of `SimpleGraph.IsClosestEffectiveDivisor`. -/
theorem isClosestEffectiveDivisor_iff (C E_star : V → ℤ) :
    G.IsClosestEffectiveDivisor C E_star ↔
      G.DivisorEquiv C E_star ∧ IsEffectiveDivisor E_star ∧
        ∀ E : V → ℤ, G.DivisorEquiv C E → IsEffectiveDivisor E →
          G.divisorDist C E_star ≤ G.divisorDist C E := Iff.rfl

/-- Under `C ↦ K_G - C`, closest effective divisors correspond to closest stable divisors. -/
@[simp, grind =]
theorem isClosestStableDivisor_canonicalStableDivisor_sub_iff (C E_star : V → ℤ) :
    G.IsClosestStableDivisor
        (G.canonicalStableDivisor - C) (G.canonicalStableDivisor - E_star) ↔
      G.IsClosestEffectiveDivisor C E_star := by
  simp only [isClosestStableDivisor_iff, isClosestEffectiveDivisor_iff,
    divisorEquiv_canonicalStableDivisor_sub_iff,
    isStableDivisor_canonicalStableDivisor_sub_iff, divisorDist_canonicalStableDivisor_sub]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h E hE1 hE2 ↦ ?_, fun h X hX1 hX2 ↦ ?_⟩
  · have h' := h (G.canonicalStableDivisor - E)
      ((G.divisorEquiv_canonicalStableDivisor_sub_iff C E).mpr hE1)
      ((G.isStableDivisor_canonicalStableDivisor_sub_iff E).mpr hE2)
    simpa [divisorDist_canonicalStableDivisor_sub] using h'
  · have h' := h (G.canonicalStableDivisor - X)
      (by simpa [sub_sub_cancel] using (G.divisorEquiv_canonicalStableDivisor_sub_iff
        C (G.canonicalStableDivisor - X)).mp (by simpa [sub_sub_cancel] using hX1))
      ((G.isEffectiveDivisor_canonicalStableDivisor_sub_iff X).mpr hX2)
    have hd : G.divisorDist (G.canonicalStableDivisor - C) X =
        G.divisorDist C (G.canonicalStableDivisor - X) := by
      simpa [sub_sub_cancel] using
        G.divisorDist_canonicalStableDivisor_sub C (G.canonicalStableDivisor - X)
    rwa [hd]

/-- Minimum distance from `C` to the set of reachable stable divisors (totalized to `0` if none
exist; guard with `∃ X, G.DivisorEquiv C X ∧ G.IsStableDivisor X`). -/
noncomputable def minStableDist (C : V → ℤ) : ℕ :=
  sInf {m : ℕ | ∃ X : V → ℤ, G.DivisorEquiv C X ∧ G.IsStableDivisor X ∧ G.divisorDist C X = m}

/-- Definitional equation for `SimpleGraph.minStableDist`. -/
theorem minStableDist_def (C : V → ℤ) :
    G.minStableDist C =
      sInf {m : ℕ | ∃ X : V → ℤ,
        G.DivisorEquiv C X ∧ G.IsStableDivisor X ∧ G.divisorDist C X = m} :=
  rfl

/-- Minimum distance from `C` to the set of reachable effective divisors (totalized to `0` if none
exist; guard with `∃ E, G.DivisorEquiv C E ∧ IsEffectiveDivisor E`). -/
noncomputable def minEffectiveDist (C : V → ℤ) : ℕ :=
  sInf {m : ℕ | ∃ E : V → ℤ, G.DivisorEquiv C E ∧ IsEffectiveDivisor E ∧ G.divisorDist C E = m}

/-- Definitional equation for `SimpleGraph.minEffectiveDist`. -/
theorem minEffectiveDist_def (C : V → ℤ) :
    G.minEffectiveDist C =
      sInf {m : ℕ | ∃ E : V → ℤ,
        G.DivisorEquiv C E ∧ IsEffectiveDivisor E ∧ G.divisorDist C E = m} :=
  rfl

/-- Under `C ↦ K_G - C`, `minStableDist` equals `minEffectiveDist`. -/
@[simp, grind =]
theorem minStableDist_canonicalStableDivisor_sub (C : V → ℤ) :
    G.minStableDist (G.canonicalStableDivisor - C) = G.minEffectiveDist C := by
  have hset : {m : ℕ | ∃ X : V → ℤ,
      G.DivisorEquiv (G.canonicalStableDivisor - C) X ∧ G.IsStableDivisor X ∧
        G.divisorDist (G.canonicalStableDivisor - C) X = m} =
      {m : ℕ | ∃ E : V → ℤ, G.DivisorEquiv C E ∧ IsEffectiveDivisor E ∧
        G.divisorDist C E = m} := by
    ext m
    constructor
    · rintro ⟨X, hCX, hX, hm⟩
      refine ⟨G.canonicalStableDivisor - X, ?_,
        (G.isEffectiveDivisor_canonicalStableDivisor_sub_iff X).mpr hX, ?_⟩
      · simpa [sub_sub_cancel] using
          (G.divisorEquiv_canonicalStableDivisor_sub_iff C (G.canonicalStableDivisor - X)).mp
            (by simpa [sub_sub_cancel] using hCX)
      · rw [← hm]
        simpa [sub_sub_cancel] using
          (G.divisorDist_canonicalStableDivisor_sub C (G.canonicalStableDivisor - X)).symm
    · rintro ⟨E, hCE, hE, hm⟩
      exact ⟨G.canonicalStableDivisor - E,
        (G.divisorEquiv_canonicalStableDivisor_sub_iff C E).mpr hCE,
        (G.isStableDivisor_canonicalStableDivisor_sub_iff E).mpr hE,
        by simpa [divisorDist_canonicalStableDivisor_sub] using hm⟩
  simp only [minStableDist_def, minEffectiveDist_def, hset]

/-- Whenever at least one stable divisor is reachable from `C`, a closest stable divisor exists. -/
theorem exists_isClosestStableDivisor_of_exists {C : V → ℤ}
    (h : ∃ X : V → ℤ, G.DivisorEquiv C X ∧ G.IsStableDivisor X) :
    ∃ C_star : V → ℤ, G.IsClosestStableDivisor C C_star := by
  obtain ⟨X₀, hCX₀, hX₀⟩ := h
  have hmem := Nat.sInf_mem (s := {m : ℕ | ∃ X : V → ℤ,
    G.DivisorEquiv C X ∧ G.IsStableDivisor X ∧ G.divisorDist C X = m})
    ⟨G.divisorDist C X₀, X₀, hCX₀, hX₀, rfl⟩
  obtain ⟨C_star, hC1, hC2, hC3⟩ := hmem
  refine ⟨C_star, hC1, hC2, fun X hCX hX ↦ ?_⟩
  rw [hC3]
  exact Nat.sInf_le ⟨X, hCX, hX, rfl⟩

/-- Whenever at least one effective divisor is reachable from `C`, a closest effective divisor
exists. -/
theorem exists_isClosestEffectiveDivisor_of_exists {C : V → ℤ}
    (h : ∃ E : V → ℤ, G.DivisorEquiv C E ∧ IsEffectiveDivisor E) :
    ∃ E_star : V → ℤ, G.IsClosestEffectiveDivisor C E_star := by
  have hst : ∃ X : V → ℤ,
      G.DivisorEquiv (G.canonicalStableDivisor - C) X ∧ G.IsStableDivisor X := by
    rcases h with ⟨E, hCE, hE⟩
    exact ⟨G.canonicalStableDivisor - E,
      (G.divisorEquiv_canonicalStableDivisor_sub_iff C E).mpr hCE,
      (G.isStableDivisor_canonicalStableDivisor_sub_iff E).mpr hE⟩
  obtain ⟨X_star, hX_star⟩ := G.exists_isClosestStableDivisor_of_exists hst
  refine ⟨G.canonicalStableDivisor - X_star, ?_⟩
  rw [← G.isClosestStableDivisor_canonicalStableDivisor_sub_iff
      C (G.canonicalStableDivisor - X_star), sub_sub_cancel]
  exact hX_star

end ClosestDivisors

section ClosestDivisorsDot

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any closest stable divisor attains `G.minStableDist C`. -/
theorem IsClosestStableDivisor.divisorDist_eq_minStableDist {C C_star : V → ℤ}
    (h : G.IsClosestStableDivisor C C_star) :
    G.divisorDist C C_star = G.minStableDist C := by
  apply le_antisymm
  · have hne : {m : ℕ | ∃ X : V → ℤ,
        G.DivisorEquiv C X ∧ G.IsStableDivisor X ∧ G.divisorDist C X = m}.Nonempty :=
      ⟨G.divisorDist C C_star, C_star, h.1, h.2.1, rfl⟩
    refine le_csInf hne ?_
    rintro m ⟨X, hCX, hX, rfl⟩
    exact h.2.2 X hCX hX
  · exact Nat.sInf_le ⟨C_star, h.1, h.2.1, rfl⟩

/-- Any closest effective divisor attains `G.minEffectiveDist C`. -/
theorem IsClosestEffectiveDivisor.divisorDist_eq_minEffectiveDist {C E_star : V → ℤ}
    (h : G.IsClosestEffectiveDivisor C E_star) :
    G.divisorDist C E_star = G.minEffectiveDist C := by
  have hst := (G.isClosestStableDivisor_canonicalStableDivisor_sub_iff C E_star).mpr h
  rw [← G.divisorDist_canonicalStableDivisor_sub C E_star, hst.divisorDist_eq_minStableDist,
    G.minStableDist_canonicalStableDivisor_sub]

end ClosestDivisorsDot

section MinDistBounds

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Lower bound for `G.minStableDist C` whenever at least one stable divisor is reachable. -/
theorem le_minStableDist_of_exists {C : V → ℤ}
    (h : ∃ X : V → ℤ, G.DivisorEquiv C X ∧ G.IsStableDivisor X) {m : ℕ}
    (hm : ∀ X : V → ℤ, G.DivisorEquiv C X → G.IsStableDivisor X → m ≤ G.divisorDist C X) :
    m ≤ G.minStableDist C := by
  obtain ⟨C_star, hC⟩ := G.exists_isClosestStableDivisor_of_exists h
  rw [← hC.divisorDist_eq_minStableDist]
  exact hm C_star hC.1 hC.2.1

/-- Lower bound for `G.minEffectiveDist C` whenever at least one effective divisor is reachable. -/
theorem le_minEffectiveDist_of_exists {C : V → ℤ}
    (h : ∃ E : V → ℤ, G.DivisorEquiv C E ∧ IsEffectiveDivisor E) {m : ℕ}
    (hm : ∀ E : V → ℤ, G.DivisorEquiv C E → IsEffectiveDivisor E → m ≤ G.divisorDist C E) :
    m ≤ G.minEffectiveDist C := by
  obtain ⟨E_star, hE⟩ := G.exists_isClosestEffectiveDivisor_of_exists h
  rw [← hE.divisorDist_eq_minEffectiveDist]
  exact hm E_star hE.1 hE.2.1

end MinDistBounds

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `K₃`: firing vertex `0` once on `![3, 0, 0]` yields the canonical stable
divisor `![1, 1, 1]` at distance `1`. -/
theorem chipFire_completeThree_witness :
    let G := completeGraph (Fin 3)
    let C : Fin 3 → ℤ := ![3, 0, 0]
    G.chipFire C (Pi.single 0 1) = ![1, 1, 1] ∧
      G.IsStableDivisor ![1, 1, 1] ∧
      ¬ G.IsStableDivisor C ∧
      G.minStableDist C = 1 := by
  intro G C
  have hdeg : ∀ i : Fin 3, G.degree i = 2 := fun i ↦ by
    fin_cases i <;> decide
  have hcf : G.chipFire C (Pi.single 0 1) = ![1, 1, 1] := by
    ext i
    rw [G.chipFire_single_apply]
    fin_cases i <;> simp [C, G, hdeg]
  have hst : G.IsStableDivisor ![1, 1, 1] := by
    intro i
    fin_cases i <;> simp [canonicalStableDivisor_apply, hdeg]
  have hnst : ¬ G.IsStableDivisor C := by
    intro h
    have h0 := h 0
    simp [C, canonicalStableDivisor_apply, hdeg] at h0
  refine ⟨hcf, hst, hnst, ?_⟩
  apply le_antisymm
  · have hmem : G.divisorDist C ![1, 1, 1] ∈ {m : ℕ | ∃ X : Fin 3 → ℤ,
        G.DivisorEquiv C X ∧ G.IsStableDivisor X ∧ G.divisorDist C X = m} :=
      ⟨![1, 1, 1], ⟨Pi.single 0 1, hcf⟩, hst, rfl⟩
    exact (Nat.sInf_le hmem).trans ((G.divisorDist_le_firingNorm hcf).trans (by simp))
  · apply G.le_minStableDist_of_exists ⟨![1, 1, 1], ⟨Pi.single 0 1, hcf⟩, hst⟩
    intro X ⟨v, hv⟩ hX
    refine ((G.divisorEquiv_iff C X).mpr ⟨v, hv⟩).le_divisorDist_iff.mpr ?_
    intro w hw
    by_contra! hlt
    have hw0 : firingNorm w = 0 := by omega
    rw [firingNorm_eq_zero_iff] at hw0
    subst hw0
    rw [G.chipFire_zero] at hw
    exact hnst (hw ▸ hX)

/-- Sharpness witness for connectedness in `Connected.lapMatrix_mulVec_eq_zero_iff`: on the
disconnected graph `⊥ : SimpleGraph (Fin 2)`, the non-constant vector `![1, 0]` lies in
`ker (G.lapMatrix ℤ)`. -/
theorem lapMatrix_mulVec_eq_zero_bot_fin_two_witness :
    let G : SimpleGraph (Fin 2) := ⊥
    G.lapMatrix ℤ *ᵥ ![1, 0] = 0 ∧ ¬ ∃ c : ℤ, (![1, 0] : Fin 2 → ℤ) = fun _ ↦ c := by
  refine ⟨by simp, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp at h0 h1
  omega

end Witnesses

end SimpleGraph
