module

public import PaperLib.Algebra.ClusterAlgebra.Seed
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-One Periodicity, the $A_2$ Pentagon Lyness Cycle, and Markov Cluster Dynamics

This module develops the concrete finite-type and Diophantine cluster phenomena contrasting rank
$1$ ($A_1$), rank $2$ ($A_2$, the $5$-periodic Lyness pentagon recurrence), and rank $3$ (the
Markov cyclic quiver and Vieta-jumping rational invariant) on top of
`TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation`.

1. **Rank-one ($A_1$) exchange matrix and $2$-periodic cluster dynamics**: every skew-symmetrizable
   matrix on `Fin 1` is `0` (`TauCeti.eq_zero_of_isSkewSymmetrizer_fin_one`); the coefficient-free
   rank-one exchange step `TauCeti.rankOneClusterStep x = 2 / x` satisfies `x * (2 / x) = 2`, is an
   involution on nonzero elements when `(2 : F) ≠ 0`, and lands in the Laurent subalgebra
   `Algebra.adjoin R {x, x⁻¹}` over any commutative ring `R`.
2. **Rank-two $A_2$ exchange matrix and $5$-periodic Lyness pentagon recurrence**: the rank-two
   exchange matrix `TauCeti.a2ExchangeMatrix` on `Fin 2` is skew-symmetric and mutates to its
   negation in every direction (`TauCeti.matrixMutation_a2ExchangeMatrix`). The five cluster
   variables `TauCeti.lynessVar₁` through `TauCeti.lynessVar₅` (and cyclic family
   `TauCeti.lynessCycle : Fin 5 → F`) satisfy the $5$-periodic Lyness exchange recurrence
   `z_{i + 1} * z_{i - 1} = z_i + 1`, realize the $5$-step alternating pentagon seed transitions
   (transposing the initial pair after $5$ steps and restoring the labeled pair after $10$ steps),
   and belong to the Laurent subalgebra `Algebra.adjoin R {a, b, a⁻¹, b⁻¹}` over any commutative
   ring `R`.
3. **Rank-three Markov exchange matrix, rational invariant, and infinite orbit**: the cyclic Markov
   exchange matrix `TauCeti.markovExchangeMatrix` on `Fin 3` is skew-symmetric and mutates to its
   negation in every direction (`TauCeti.matrixMutation_markovExchangeMatrix`). Cluster mutations
   `TauCeti.markovMutate₀`, `TauCeti.markovMutate₁`, and `TauCeti.markovMutate₂` preserve the
   Markov rational invariant `TauCeti.markovInvariant (x₁, x₂, x₃) = (x₁² + x₂² + x₃²) / (x₁ x₂ x₃)`
   and the Markov Diophantine predicate `TauCeti.IsMarkovTriple`, satisfy the Vieta-jumping linear
   relation `x'_k + x_k = 3 x_i x_j`, and generate a strictly increasing unbounded infinite orbit
   `TauCeti.markovBranchOrbit` (`(1, 1, 1)`, `(2, 1, 1)`, `(2, 5, 1)`, `(13, 5, 1)`, `(13, 34, 1)`,
   alongside the direction-`2` branch `(2, 5, 29)`) over any strict ordered field.

## Main declarations

- `TauCeti.eq_zero_of_isSkewSymmetrizer_fin_one`, `TauCeti.rankOneClusterStep`,
  `TauCeti.rankOneClusterStep_def`, `TauCeti.mul_rankOneClusterStep`,
  `TauCeti.rankOneClusterStep_mul`, `TauCeti.rankOneClusterStep_ne_zero`,
  `TauCeti.rankOneClusterStep_rankOneClusterStep`, `TauCeti.rankOneClusterStep_mem_adjoin_laurent`,
  `TauCeti.self_mem_adjoin_rankOneClusterStep_laurent`
- `TauCeti.transpose_a2ExchangeMatrix`, `TauCeti.matrixMutation_a2ExchangeMatrix`,
  `TauCeti.matrixMutation_neg_a2ExchangeMatrix` (extending `TauCeti.a2ExchangeMatrix` from
  `PaperLib.Algebra.ClusterAlgebra.Seed`)
- `TauCeti.lynessVar₁`, `TauCeti.lynessVar₂`, `TauCeti.lynessVar₃`, `TauCeti.lynessVar₄`,
  `TauCeti.lynessVar₅`, `TauCeti.lynessVar₁_apply`, `TauCeti.lynessVar₂_apply`,
  `TauCeti.lynessVar₃_def`, `TauCeti.lynessVar₄_def`, `TauCeti.lynessVar₅_def`,
  `TauCeti.lynessCycle`, `TauCeti.lynessCycle_def`, `TauCeti.lynessVar₃_ne_zero`,
  `TauCeti.lynessVar₄_ne_zero`, `TauCeti.lynessVar₅_ne_zero`, `TauCeti.lynessCycle_ne_zero`,
  `TauCeti.lynessVar₁_mul_lynessVar₃`, `TauCeti.lynessVar₂_mul_lynessVar₄`,
  `TauCeti.lynessVar₃_mul_lynessVar₅`, `TauCeti.lynessVar₄_mul_lynessVar₁`,
  `TauCeti.lynessVar₅_mul_lynessVar₂`, `TauCeti.lynessCycle_add_one_mul_sub_one`,
  `TauCeti.lynessVar₂_add_one_div_lynessVar₁`, `TauCeti.lynessVar₃_add_one_div_lynessVar₂`,
  `TauCeti.lynessVar₄_add_one_div_lynessVar₃`, `TauCeti.lynessVar₅_add_one_div_lynessVar₄`,
  `TauCeti.lynessVar₁_add_one_div_lynessVar₅`, `TauCeti.lynessPentagonStep`,
  `TauCeti.lynessPentagonStep_def`, `TauCeti.lynessPentagonStep_iterate_five`,
  `TauCeti.lynessPentagonStep_iterate_ten`, `TauCeti.lynessVar_mem_adjoin_laurent`
- `TauCeti.markovExchangeMatrix`, `TauCeti.markovExchangeMatrix_def`,
  `TauCeti.isSkewSymmetrizer_markovExchangeMatrix`, `TauCeti.matrixMutation_markovExchangeMatrix`
- `TauCeti.markovMutate₀`, `TauCeti.markovMutate₁`, `TauCeti.markovMutate₂`,
  `TauCeti.markovMutate₀_def`, `TauCeti.markovMutate₁_def`, `TauCeti.markovMutate₂_def`,
  `TauCeti.mul_markovMutate₀`, `TauCeti.mul_markovMutate₁`, `TauCeti.mul_markovMutate₂`,
  `TauCeti.markovInvariant`, `TauCeti.markovInvariant_def`, `TauCeti.IsMarkovTriple`,
  `TauCeti.isMarkovTriple_iff`, `TauCeti.markovInvariant_markovMutate₀`,
  `TauCeti.markovInvariant_markovMutate₁`, `TauCeti.markovInvariant_markovMutate₂`,
  `TauCeti.isMarkovTriple_markovMutate₀_iff`, `TauCeti.isMarkovTriple_markovMutate₁_iff`,
  `TauCeti.isMarkovTriple_markovMutate₂_iff`, `TauCeti.markovMutate₀_add_self`,
  `TauCeti.markovMutate₁_add_self`, `TauCeti.markovMutate₂_add_self`
- `TauCeti.markovBranchStep`, `TauCeti.markovBranchStep_def`, `TauCeti.markovBranchOrbit`,
  `TauCeti.markovBranchOrbit_def`, `TauCeti.strictMono_markovBranchOrbit_snd`,
  `TauCeti.natCast_lt_markovBranchOrbit_snd`, `TauCeti.infinite_range_markovBranchOrbit_snd`,
  `TauCeti.isMarkovTriple_one_one_one`, `TauCeti.isMarkovTriple_two_one_one`,
  `TauCeti.isMarkovTriple_two_five_one`, `TauCeti.isMarkovTriple_thirteen_five_one`,
  `TauCeti.isMarkovTriple_thirteen_thirtyFour_one`, `TauCeti.isMarkovTriple_two_five_twentyNine`,
  `TauCeti.not_isMarkovTriple_thirteen_twentyNine_one`,
  `TauCeti.not_isMarkovTriple_one_one_three`

## Source correspondence

- `subsec:ca-pentagon-markov`: `TauCeti.rankOneClusterStep`, `TauCeti.a2ExchangeMatrix`,
  `TauCeti.lynessCycle`, `TauCeti.markovExchangeMatrix`, `TauCeti.markovInvariant`,
  `TauCeti.IsMarkovTriple`.
- `thm:ca-pentagon-and-markov`: `TauCeti.eq_zero_of_isSkewSymmetrizer_fin_one`,
  `TauCeti.mul_rankOneClusterStep`, `TauCeti.rankOneClusterStep_ne_zero`,
  `TauCeti.rankOneClusterStep_rankOneClusterStep`, `TauCeti.rankOneClusterStep_mem_adjoin_laurent`,
  `TauCeti.self_mem_adjoin_rankOneClusterStep_laurent`,
  `TauCeti.isSkewSymmetrizer_a2ExchangeMatrix`, `TauCeti.matrixMutation_a2ExchangeMatrix`,
  `TauCeti.lynessVar₃_ne_zero`, `TauCeti.lynessVar₄_ne_zero`, `TauCeti.lynessVar₅_ne_zero`,
  `TauCeti.lynessCycle_ne_zero`, `TauCeti.lynessVar₁_mul_lynessVar₃`,
  `TauCeti.lynessVar₂_mul_lynessVar₄`, `TauCeti.lynessVar₃_mul_lynessVar₅`,
  `TauCeti.lynessVar₄_mul_lynessVar₁`, `TauCeti.lynessVar₅_mul_lynessVar₂`,
  `TauCeti.lynessCycle_add_one_mul_sub_one`, `TauCeti.lynessVar₂_add_one_div_lynessVar₁`,
  `TauCeti.lynessVar₃_add_one_div_lynessVar₂`, `TauCeti.lynessVar₄_add_one_div_lynessVar₃`,
  `TauCeti.lynessVar₅_add_one_div_lynessVar₄`, `TauCeti.lynessVar₁_add_one_div_lynessVar₅`,
  `TauCeti.lynessPentagonStep_iterate_five`, `TauCeti.lynessPentagonStep_iterate_ten`,
  `TauCeti.lynessVar_mem_adjoin_laurent`, `TauCeti.isSkewSymmetrizer_markovExchangeMatrix`,
  `TauCeti.matrixMutation_markovExchangeMatrix`, `TauCeti.markovInvariant_markovMutate₀`,
  `TauCeti.markovInvariant_markovMutate₁`, `TauCeti.markovInvariant_markovMutate₂`,
  `TauCeti.isMarkovTriple_markovMutate₀_iff`, `TauCeti.isMarkovTriple_markovMutate₁_iff`,
  `TauCeti.isMarkovTriple_markovMutate₂_iff`, `TauCeti.markovMutate₀_add_self`.
- `rem:ca-tropical-and-markov-infinity`: `TauCeti.lt_markovMutate₀_of_le`,
  `TauCeti.markovBranchStep`, `TauCeti.markovBranchOrbit`,
  `TauCeti.isMarkovTriple_markovBranchOrbit`, `TauCeti.strictMono_markovBranchOrbit_snd`,
  `TauCeti.natCast_lt_markovBranchOrbit_snd`, `TauCeti.infinite_range_markovBranchOrbit_snd`,
  `TauCeti.isMarkovTriple_one_one_one`, `TauCeti.isMarkovTriple_two_one_one`,
  `TauCeti.isMarkovTriple_two_five_one`, `TauCeti.isMarkovTriple_thirteen_five_one`,
  `TauCeti.isMarkovTriple_thirteen_thirtyFour_one`, `TauCeti.isMarkovTriple_two_five_twentyNine`,
  `TauCeti.not_isMarkovTriple_thirteen_twentyNine_one`,
  `TauCeti.not_isMarkovTriple_one_one_three`.

## References

* Agustín Moreno Cañadas, Isaías David Marín Gaviria, Gabriel Bravo Rios, Pedro Fernando
  Fernández Espinosa, *Coxeter's Frieze Patterns Arising from Dyck Paths*, arXiv:2102.09647
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace TauCeti

/-! ### 1. Rank-One ($A_1$) Exchange Matrix and $2$-Periodic Cluster Dynamics -/

section RankOneMatrix

/-- Every skew-symmetrizable integer matrix on `Fin 1` is the zero matrix. -/
theorem eq_zero_of_isSkewSymmetrizer_fin_one {B : Matrix (Fin 1) (Fin 1) ℤ} {s : Fin 1 → ℤ}
    (h : B.IsSkewSymmetrizer s) : B = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  exact h.apply_self 0

/-- Mutating the zero rank-one exchange matrix in direction `0` leaves it equal to `0`. -/
@[simp, grind =]
theorem matrixMutation_zero_fin_one (k : Fin 1) :
    matrixMutation (Function.Embedding.refl (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℤ) k = 0 := by
  ext i j
  rw [matrixMutation_apply]
  fin_cases k
  fin_cases i
  fin_cases j
  decide

end RankOneMatrix

section RankOneField

variable {F : Type*} [Field F]

/-- The coefficient-free rank-one ($A_1$) cluster exchange step `x ↦ 2 / x` associated to the zero
exchange matrix `0 : Matrix (Fin 1) (Fin 1) ℤ`, whose positive and negative cluster monomials both
evaluate to `x ^ 0 = 1`. -/
def rankOneClusterStep (x : F) : F := 2 / x

/-- Definitional unfolding of `rankOneClusterStep`. -/
theorem rankOneClusterStep_def (x : F) : rankOneClusterStep x = 2 / x := rfl

/-- Evaluating `rankOneClusterStep` at `0` gives `0` (via division by zero in `F`). -/
@[simp, grind =]
theorem rankOneClusterStep_zero : rankOneClusterStep (0 : F) = 0 := by
  simp [rankOneClusterStep_def]

/-- Evaluating `rankOneClusterStep` at `1` gives `2`. -/
@[simp, grind =]
theorem rankOneClusterStep_one : rankOneClusterStep (1 : F) = 2 := by
  simp [rankOneClusterStep_def]

/-- Evaluating `rankOneClusterStep` at `2` gives `1` whenever `(2 : F) ≠ 0`. -/
@[simp, grind =]
theorem rankOneClusterStep_two (h2 : (2 : F) ≠ 0) : rankOneClusterStep (2 : F) = 1 := by
  rw [rankOneClusterStep_def, div_self h2]

/-- The rank-one cluster exchange relation `x * x' = 2` for any nonzero `x : F`. -/
theorem mul_rankOneClusterStep {x : F} (hx : x ≠ 0) :
    x * rankOneClusterStep x = 2 := by
  rw [rankOneClusterStep_def, mul_div_cancel₀ _ hx]

/-- Commuted form `(2 / x) * x = 2` of the rank-one cluster exchange relation for `x ≠ 0`. -/
theorem rankOneClusterStep_mul {x : F} (hx : x ≠ 0) :
    rankOneClusterStep x * x = 2 := by
  rw [mul_comm, mul_rankOneClusterStep hx]

/-- When `(2 : F) ≠ 0` and `x ≠ 0`, the rank-one mutated cluster variable `rankOneClusterStep x` is
nonzero. -/
theorem rankOneClusterStep_ne_zero {x : F} (h2 : (2 : F) ≠ 0) (hx : x ≠ 0) :
    rankOneClusterStep x ≠ 0 := by
  rw [rankOneClusterStep_def]
  exact div_ne_zero h2 hx

/-- $2$-periodicity (involutivity) of the rank-one cluster exchange map `x ↦ 2 / x` on nonzero
elements of a field in which `(2 : F) ≠ 0`. -/
theorem rankOneClusterStep_rankOneClusterStep {x : F} (h2 : (2 : F) ≠ 0) (hx : x ≠ 0) :
    rankOneClusterStep (rankOneClusterStep x) = x := by
  rw [rankOneClusterStep_def, rankOneClusterStep_def, div_eq_iff (div_ne_zero h2 hx),
    mul_div_cancel₀ _ hx]

/-- Over any commutative ring `R`, the rank-one mutated variable `rankOneClusterStep x = 2 / x`
belongs to the Laurent polynomial subalgebra `Algebra.adjoin R {x, x⁻¹}`. -/
theorem rankOneClusterStep_mem_adjoin_laurent {R : Type*} [CommRing R] [Algebra R F] (x : F) :
    rankOneClusterStep x ∈ Algebra.adjoin R ({x, x⁻¹} : Set F) := by
  rw [rankOneClusterStep_def, div_eq_mul_inv]
  refine mul_mem (ofNat_mem (Algebra.adjoin R ({x, x⁻¹} : Set F)) 2) ?_
  exact Algebra.subset_adjoin (by simp)

/-- Mutual Laurent subalgebra membership in rank $1$: over any commutative ring `R`,
`x = 2 * (rankOneClusterStep x)⁻¹` belongs to
`Algebra.adjoin R {rankOneClusterStep x, (rankOneClusterStep x)⁻¹}` whenever `(2 : F) ≠ 0` and
`x ≠ 0`, establishing the strong Laurent phenomenon in rank $1$. -/
theorem self_mem_adjoin_rankOneClusterStep_laurent {R : Type*} [CommRing R] [Algebra R F] {x : F}
    (h2 : (2 : F) ≠ 0) (hx : x ≠ 0) :
    x ∈ Algebra.adjoin R ({rankOneClusterStep x, (rankOneClusterStep x)⁻¹} : Set F) := by
  simpa only [rankOneClusterStep_rankOneClusterStep h2 hx] using
    rankOneClusterStep_mem_adjoin_laurent (R := R) (rankOneClusterStep x)

end RankOneField

/-! ### 2. Rank-Two $A_2$ Exchange Matrix and $5$-Periodic Lyness Pentagon Recurrence -/

section A2ExchangeMatrix

/-- `a2ExchangeMatrix` is skew-symmetric (`Bᵀ = -B`). -/
@[simp, grind =]
theorem transpose_a2ExchangeMatrix : a2ExchangeMatrixᵀ = -a2ExchangeMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a2ExchangeMatrix_apply]

/-- Mutating `a2ExchangeMatrix` in either direction `k : Fin 2` negates `a2ExchangeMatrix`. -/
@[simp, grind =]
theorem matrixMutation_a2ExchangeMatrix (k : Fin 2) :
    matrixMutation (Function.Embedding.refl (Fin 2)) a2ExchangeMatrix k = -a2ExchangeMatrix := by
  ext i j
  rw [matrixMutation_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [a2ExchangeMatrix_apply]

/-- Mutating `-a2ExchangeMatrix` in either direction `k : Fin 2` recovers `a2ExchangeMatrix`. -/
theorem matrixMutation_neg_a2ExchangeMatrix (k : Fin 2) :
    matrixMutation (Function.Embedding.refl (Fin 2)) (-a2ExchangeMatrix) k = a2ExchangeMatrix := by
  rw [matrixMutation_neg, matrixMutation_a2ExchangeMatrix, neg_neg]

end A2ExchangeMatrix

section LynessCarrierDefs

variable {α : Type*}

/-- First initial cluster variable `z₁(a, b) = a` of the $A_2$ pentagon cycle. -/
def lynessVar₁ (a : α) : α → α := Function.const α a

/-- Second initial cluster variable `z₂(a, b) = b` of the $A_2$ pentagon cycle. -/
def lynessVar₂ : α → α → α := Function.const α id

/-- Evaluation formula for `lynessVar₁`: `lynessVar₁ a b = a`. -/
@[simp, grind =]
theorem lynessVar₁_apply (a b : α) : lynessVar₁ a b = a := rfl

/-- Evaluation formula for `lynessVar₂`: `lynessVar₂ a b = b`. -/
@[simp, grind =]
theorem lynessVar₂_apply (a b : α) : lynessVar₂ a b = b := rfl

end LynessCarrierDefs

section LynessPentagon

variable {F : Type*} [Field F]

/-- Third cluster variable `z₃(a, b) = (b + 1) / a` of the $A_2$ pentagon Lyness cycle. -/
def lynessVar₃ (a b : F) : F := (b + 1) / a

/-- Fourth cluster variable `z₄(a, b) = (a + b + 1) / (a * b)` of the $A_2$ pentagon Lyness
cycle. -/
def lynessVar₄ (a b : F) : F := (a + b + 1) / (a * b)

/-- Fifth cluster variable `z₅(a, b) = (a + 1) / b` of the $A_2$ pentagon Lyness cycle. -/
def lynessVar₅ (a b : F) : F := (a + 1) / b

/-- Definitional unfolding of `lynessVar₃`. -/
theorem lynessVar₃_def (a b : F) : lynessVar₃ a b = (b + 1) / a := rfl

/-- Definitional unfolding of `lynessVar₄`. -/
theorem lynessVar₄_def (a b : F) : lynessVar₄ a b = (a + b + 1) / (a * b) := rfl

/-- Definitional unfolding of `lynessVar₅`. -/
theorem lynessVar₅_def (a b : F) : lynessVar₅ a b = (a + 1) / b := rfl

/-- Cyclic `Fin 5`-indexed family `i ↦ z_{i + 1}(a, b)` of the five $A_2$ pentagon cluster
variables `(z₁, z₂, z₃, z₄, z₅)`. -/
def lynessCycle (a b : F) : Fin 5 → F
  | 0 => lynessVar₁ a b
  | 1 => lynessVar₂ a b
  | 2 => lynessVar₃ a b
  | 3 => lynessVar₄ a b
  | 4 => lynessVar₅ a b

/-- Definitional unfolding of `lynessCycle`. -/
theorem lynessCycle_def (a b : F) (i : Fin 5) :
    lynessCycle a b i =
      match i with
      | 0 => lynessVar₁ a b
      | 1 => lynessVar₂ a b
      | 2 => lynessVar₃ a b
      | 3 => lynessVar₄ a b
      | 4 => lynessVar₅ a b := rfl

/-- At index `0`, `lynessCycle a b 0` equals `lynessVar₁ a b`. -/
@[simp, grind =]
theorem lynessCycle_zero (a b : F) : lynessCycle a b 0 = lynessVar₁ a b := rfl

/-- At index `1`, `lynessCycle a b 1` equals `lynessVar₂ a b`. -/
@[simp, grind =]
theorem lynessCycle_one (a b : F) : lynessCycle a b 1 = lynessVar₂ a b := rfl

/-- At index `2`, `lynessCycle a b 2` equals `lynessVar₃ a b`. -/
@[simp, grind =]
theorem lynessCycle_two (a b : F) : lynessCycle a b 2 = lynessVar₃ a b := rfl

/-- At index `3`, `lynessCycle a b 3` equals `lynessVar₄ a b`. -/
@[simp, grind =]
theorem lynessCycle_three (a b : F) : lynessCycle a b 3 = lynessVar₄ a b := rfl

/-- At index `4`, `lynessCycle a b 4` equals `lynessVar₅ a b`. -/
@[simp, grind =]
theorem lynessCycle_four (a b : F) : lynessCycle a b 4 = lynessVar₅ a b := rfl

/-- Nonvanishing of `lynessVar₃ a b = (b + 1) / a` when `a ≠ 0` and `b + 1 ≠ 0`. -/
theorem lynessVar₃_ne_zero {a b : F} (ha : a ≠ 0) (hb1 : b + 1 ≠ 0) :
    lynessVar₃ a b ≠ 0 :=
  div_ne_zero hb1 ha

/-- Nonvanishing of `lynessVar₄ a b = (a + b + 1) / (a * b)` when `a ≠ 0`, `b ≠ 0`, and
`a + b + 1 ≠ 0`. -/
theorem lynessVar₄_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab1 : a + b + 1 ≠ 0) :
    lynessVar₄ a b ≠ 0 :=
  div_ne_zero hab1 (mul_ne_zero ha hb)

/-- Nonvanishing of `lynessVar₅ a b = (a + 1) / b` when `b ≠ 0` and `a + 1 ≠ 0`. -/
theorem lynessVar₅_ne_zero {a b : F} (hb : b ≠ 0) (ha1 : a + 1 ≠ 0) :
    lynessVar₅ a b ≠ 0 :=
  div_ne_zero ha1 hb

/-- Under `a ≠ 0`, `b ≠ 0`, `a + 1 ≠ 0`, `b + 1 ≠ 0`, and `a + b + 1 ≠ 0`, all five cluster
variables in `lynessCycle a b` are nonzero. -/
theorem lynessCycle_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : a + 1 ≠ 0)
    (hb1 : b + 1 ≠ 0) (hab1 : a + b + 1 ≠ 0) (i : Fin 5) :
    lynessCycle a b i ≠ 0 := by
  fin_cases i
  · exact ha
  · exact hb
  · exact lynessVar₃_ne_zero ha hb1
  · exact lynessVar₄_ne_zero ha hb hab1
  · exact lynessVar₅_ne_zero hb ha1

/-- First Lyness pentagon exchange relation: `z₁ * z₃ = z₂ + 1` whenever `a ≠ 0`. -/
theorem lynessVar₁_mul_lynessVar₃ {a : F} (b : F) (ha : a ≠ 0) :
    lynessVar₁ a b * lynessVar₃ a b = lynessVar₂ a b + 1 := by
  rw [lynessVar₁_apply, lynessVar₃_def, lynessVar₂_apply, mul_div_cancel₀ _ ha]

/-- Second Lyness pentagon exchange relation: `z₂ * z₄ = z₃ + 1` whenever `a ≠ 0` and `b ≠ 0`. -/
theorem lynessVar₂_mul_lynessVar₄ {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    lynessVar₂ a b * lynessVar₄ a b = lynessVar₃ a b + 1 := by
  rw [lynessVar₂_apply, lynessVar₄_def, lynessVar₃_def]
  field_simp
  ring

/-- Third Lyness pentagon exchange relation: `z₃ * z₅ = z₄ + 1` whenever `a ≠ 0` and `b ≠ 0`. -/
theorem lynessVar₃_mul_lynessVar₅ {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    lynessVar₃ a b * lynessVar₅ a b = lynessVar₄ a b + 1 := by
  rw [lynessVar₃_def, lynessVar₅_def, lynessVar₄_def]
  field_simp
  ring

/-- Fourth Lyness pentagon exchange relation: `z₄ * z₁ = z₅ + 1` whenever `a ≠ 0` and `b ≠ 0`. -/
theorem lynessVar₄_mul_lynessVar₁ {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    lynessVar₄ a b * lynessVar₁ a b = lynessVar₅ a b + 1 := by
  rw [lynessVar₄_def, lynessVar₁_apply, lynessVar₅_def]
  field_simp
  ring

/-- Fifth Lyness pentagon exchange relation: `z₅ * z₂ = z₁ + 1` whenever `b ≠ 0`. -/
theorem lynessVar₅_mul_lynessVar₂ (a : F) {b : F} (hb : b ≠ 0) :
    lynessVar₅ a b * lynessVar₂ a b = lynessVar₁ a b + 1 := by
  rw [lynessVar₅_def, lynessVar₂_apply, lynessVar₁_apply, div_mul_cancel₀ _ hb]

/-- Cyclic $5$-periodic Lyness exchange recurrence on `Fin 5`: for all `i : Fin 5`,
`lynessCycle a b (i + 1) * lynessCycle a b (i - 1) = lynessCycle a b i + 1` whenever `a ≠ 0` and
`b ≠ 0`. -/
theorem lynessCycle_add_one_mul_sub_one {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (i : Fin 5) :
    lynessCycle a b (i + 1) * lynessCycle a b (i - 1) = lynessCycle a b i + 1 := by
  fin_cases i
  · change lynessCycle a b 1 * lynessCycle a b 4 = lynessCycle a b 0 + 1
    rw [lynessCycle_one, lynessCycle_four, lynessCycle_zero, mul_comm,
      lynessVar₅_mul_lynessVar₂ a hb]
  · change lynessCycle a b 2 * lynessCycle a b 0 = lynessCycle a b 1 + 1
    rw [lynessCycle_two, lynessCycle_zero, lynessCycle_one, mul_comm,
      lynessVar₁_mul_lynessVar₃ b ha]
  · change lynessCycle a b 3 * lynessCycle a b 1 = lynessCycle a b 2 + 1
    rw [lynessCycle_three, lynessCycle_one, lynessCycle_two, mul_comm,
      lynessVar₂_mul_lynessVar₄ ha hb]
  · change lynessCycle a b 4 * lynessCycle a b 2 = lynessCycle a b 3 + 1
    rw [lynessCycle_four, lynessCycle_two, lynessCycle_three, mul_comm,
      lynessVar₃_mul_lynessVar₅ ha hb]
  · change lynessCycle a b 0 * lynessCycle a b 3 = lynessCycle a b 4 + 1
    rw [lynessCycle_zero, lynessCycle_three, lynessCycle_four, mul_comm,
      lynessVar₄_mul_lynessVar₁ ha hb]

/-- Step $1$ of the $A_2$ pentagon seed transition (`s₀ → s₁` in direction `0`):
`(z₂ + 1) / z₁ = z₃`. -/
theorem lynessVar₂_add_one_div_lynessVar₁ (a b : F) :
    (lynessVar₂ a b + 1) / lynessVar₁ a b = lynessVar₃ a b := rfl

/-- Step $2$ of the $A_2$ pentagon seed transition (`s₁ → s₂` in direction `1`):
`(z₃ + 1) / z₂ = z₄` whenever `a ≠ 0` and `b ≠ 0`. -/
theorem lynessVar₃_add_one_div_lynessVar₂ {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (lynessVar₃ a b + 1) / lynessVar₂ a b = lynessVar₄ a b := by
  have hb' : lynessVar₂ a b ≠ 0 := hb
  rw [← lynessVar₂_mul_lynessVar₄ ha hb, mul_div_cancel_left₀ _ hb']

/-- Step $3$ of the $A_2$ pentagon seed transition (`s₂ → s₃` in direction `0`):
`(z₄ + 1) / z₃ = z₅` whenever `a ≠ 0`, `b ≠ 0`, and `b + 1 ≠ 0`. -/
theorem lynessVar₄_add_one_div_lynessVar₃ {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hb1 : b + 1 ≠ 0) :
    (lynessVar₄ a b + 1) / lynessVar₃ a b = lynessVar₅ a b := by
  rw [← lynessVar₃_mul_lynessVar₅ ha hb, mul_div_cancel_left₀ _ (lynessVar₃_ne_zero ha hb1)]

/-- Step $4$ of the $A_2$ pentagon seed transition (`s₃ → s₄` in direction `1`):
`(z₅ + 1) / z₄ = z₁` whenever `a ≠ 0`, `b ≠ 0`, and `a + b + 1 ≠ 0`. -/
theorem lynessVar₅_add_one_div_lynessVar₄ {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab1 : a + b + 1 ≠ 0) :
    (lynessVar₅ a b + 1) / lynessVar₄ a b = lynessVar₁ a b := by
  rw [← lynessVar₄_mul_lynessVar₁ ha hb,
    mul_div_cancel_left₀ _ (lynessVar₄_ne_zero ha hb hab1)]

/-- Step $5$ of the $A_2$ pentagon seed transition (`s₄ → s₅` in direction `0`):
`(z₁ + 1) / z₅ = z₂` whenever `b ≠ 0` and `a + 1 ≠ 0`. -/
theorem lynessVar₁_add_one_div_lynessVar₅ {a b : F} (hb : b ≠ 0) (ha1 : a + 1 ≠ 0) :
    (lynessVar₁ a b + 1) / lynessVar₅ a b = lynessVar₂ a b := by
  rw [← lynessVar₅_mul_lynessVar₂ a hb, mul_div_cancel_left₀ _ (lynessVar₅_ne_zero hb ha1)]

/-- Single cyclic Lyness transition map `(u, v) ↦ (v, (v + 1) / u)` encoding one step of the
$A_2$ pentagon recurrence. -/
def lynessPentagonStep (p : F × F) : F × F :=
  (p.2, (p.2 + 1) / p.1)

/-- Definitional unfolding of `lynessPentagonStep`. -/
theorem lynessPentagonStep_def (p : F × F) :
    lynessPentagonStep p = (p.2, (p.2 + 1) / p.1) := rfl

/-- The first coordinate of `lynessPentagonStep p` is `p.2`. -/
@[simp, grind =]
theorem lynessPentagonStep_fst (p : F × F) : (lynessPentagonStep p).1 = p.2 := rfl

/-- The second coordinate of `lynessPentagonStep p` is `(p.2 + 1) / p.1`. -/
@[simp, grind =]
theorem lynessPentagonStep_snd (p : F × F) :
    (lynessPentagonStep p).2 = (p.2 + 1) / p.1 := rfl

/-- Five iterations of the Lyness transition `(u, v) ↦ (v, (v + 1) / u)` return `(a, b)` to `(a, b)`
around the pentagon `(z₁, z₂) → (z₂, z₃) → (z₃, z₄) → (z₄, z₅) → (z₅, z₁) → (z₁, z₂)`; in terms of
alternating mutations `[0, 1, 0, 1, 0]` without relabeling, this corresponds to restoring the
unordered cluster `{a, b}` with transposed coordinates `(b, a)`. -/
theorem lynessPentagonStep_iterate_five {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : a + 1 ≠ 0)
    (hb1 : b + 1 ≠ 0) (hab1 : a + b + 1 ≠ 0) :
    lynessPentagonStep^[5] (a, b) = (a, b) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have h1 : lynessPentagonStep (a, b) = (lynessVar₂ a b, lynessVar₃ a b) := rfl
  have h2 : lynessPentagonStep (lynessVar₂ a b, lynessVar₃ a b) =
      (lynessVar₃ a b, lynessVar₄ a b) := by
    ext <;> [rfl; exact lynessVar₃_add_one_div_lynessVar₂ ha hb]
  have h3 : lynessPentagonStep (lynessVar₃ a b, lynessVar₄ a b) =
      (lynessVar₄ a b, lynessVar₅ a b) := by
    ext <;> [rfl; exact lynessVar₄_add_one_div_lynessVar₃ ha hb hb1]
  have h4 : lynessPentagonStep (lynessVar₄ a b, lynessVar₅ a b) =
      (lynessVar₅ a b, lynessVar₁ a b) := by
    ext <;> [rfl; exact lynessVar₅_add_one_div_lynessVar₄ ha hb hab1]
  have h5 : lynessPentagonStep (lynessVar₅ a b, lynessVar₁ a b) = (a, b) := by
    ext <;> [rfl; exact lynessVar₁_add_one_div_lynessVar₅ hb ha1]
  rw [h1, h2, h3, h4, h5]

/-- Ten iterations of the Lyness transition restore `(a, b)` identically, matching the $10$-step
labeled seed periodicity along `[0, 1, 0, 1, 0, 1, 0, 1, 0, 1]`. -/
theorem lynessPentagonStep_iterate_ten {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : a + 1 ≠ 0)
    (hb1 : b + 1 ≠ 0) (hab1 : a + b + 1 ≠ 0) :
    lynessPentagonStep^[10] (a, b) = (a, b) := by
  have hsplit : (10 : ℕ) = 5 + 5 := rfl
  rw [hsplit, Function.iterate_add_apply,
    lynessPentagonStep_iterate_five ha hb ha1 hb1 hab1,
    lynessPentagonStep_iterate_five ha hb ha1 hb1 hab1]

/-- Laurent phenomenon for the rank-two $A_2$ cluster algebra: over any commutative ring `R`, all
five cluster variables `lynessCycle a b i` belong to the Laurent polynomial subalgebra
`Algebra.adjoin R {a, b, a⁻¹, b⁻¹}`. -/
theorem lynessVar_mem_adjoin_laurent {R : Type*} [CommRing R] [Algebra R F] (a b : F)
    (i : Fin 5) :
    lynessCycle a b i ∈ Algebra.adjoin R ({a, b, a⁻¹, b⁻¹} : Set F) := by
  set L := Algebra.adjoin R ({a, b, a⁻¹, b⁻¹} : Set F)
  have haL : a ∈ L := Algebra.subset_adjoin (by simp)
  have hbL : b ∈ L := Algebra.subset_adjoin (by simp)
  have haInvL : a⁻¹ ∈ L := Algebra.subset_adjoin (by simp)
  have hbInvL : b⁻¹ ∈ L := Algebra.subset_adjoin (by simp)
  fin_cases i
  · exact haL
  · exact hbL
  · change (b + 1) / a ∈ L
    rw [div_eq_mul_inv]
    exact mul_mem (add_mem hbL (one_mem L)) haInvL
  · change (a + b + 1) / (a * b) ∈ L
    rw [div_eq_mul_inv, mul_inv]
    exact mul_mem (add_mem (add_mem haL hbL) (one_mem L)) (mul_mem haInvL hbInvL)
  · change (a + 1) / b ∈ L
    rw [div_eq_mul_inv]
    exact mul_mem (add_mem haL (one_mem L)) hbInvL

end LynessPentagon

/-! ### 3. Rank-Three Markov Exchange Matrix, Rational Invariant, and Infinite Orbit -/

section MarkovExchangeMatrix

/-- The rank-three cyclic Markov skew-symmetric integer exchange matrix on `Fin 3`, with entries
`2` along the directed $3$-cycle `0 → 1 → 2 → 0`, `-2` on the opposite cycle, and `0` on the
diagonal. -/
def markovExchangeMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
    else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then -2
    else 0

/-- Definitional unfolding of `markovExchangeMatrix`. -/
theorem markovExchangeMatrix_def :
    markovExchangeMatrix =
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
        else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then -2
        else 0 := rfl

/-- Entrywise formula for `markovExchangeMatrix`. -/
@[simp, grind =]
theorem markovExchangeMatrix_apply (i j : Fin 3) :
    markovExchangeMatrix i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
      else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then -2
      else 0 := rfl

/-- `markovExchangeMatrix` is skew-symmetric (`Bᵀ = -B`). -/
@[simp, grind =]
theorem transpose_markovExchangeMatrix : markovExchangeMatrixᵀ = -markovExchangeMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The constant positive tuple `fun _ ↦ 1` is a skew-symmetrizer of `markovExchangeMatrix`. -/
theorem isSkewSymmetrizer_markovExchangeMatrix :
    markovExchangeMatrix.IsSkewSymmetrizer (fun _ ↦ 1) where
  pos := by decide
  mul_apply := by decide

/-- Mutating `markovExchangeMatrix` in any direction `k : Fin 3` negates `markovExchangeMatrix`,
because row `k` and column `k` negate while the opposite off-diagonal entry `±2` receives `∓4`. -/
@[simp, grind =]
theorem matrixMutation_markovExchangeMatrix (k : Fin 3) :
    matrixMutation (Function.Embedding.refl (Fin 3)) markovExchangeMatrix k =
      -markovExchangeMatrix := by
  ext i j
  rw [matrixMutation_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

/-- Mutating `-markovExchangeMatrix` in any direction `k : Fin 3` recovers
`markovExchangeMatrix`. -/
theorem matrixMutation_neg_markovExchangeMatrix (k : Fin 3) :
    matrixMutation (Function.Embedding.refl (Fin 3)) (-markovExchangeMatrix) k =
      markovExchangeMatrix := by
  rw [matrixMutation_neg, matrixMutation_markovExchangeMatrix, neg_neg]

end MarkovExchangeMatrix

section MarkovDiophantineRing

variable {R : Type*} [CommRing R]

/-- The Markov Diophantine predicate `x₁² + x₂² + x₃² = 3 x₁ x₂ x₃` over a commutative ring `R`. -/
def IsMarkovTriple (x₁ x₂ x₃ : R) : Prop :=
  x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * x₁ * x₂ * x₃

/-- Unfolding `IsMarkovTriple x₁ x₂ x₃` as the Markov equation
`x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * x₁ * x₂ * x₃`. -/
@[simp, grind =]
theorem isMarkovTriple_iff {x₁ x₂ x₃ : R} :
    IsMarkovTriple x₁ x₂ x₃ ↔ x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * x₁ * x₂ * x₃ := Iff.rfl

/-- Symmetry of `IsMarkovTriple` in its first two arguments. -/
theorem IsMarkovTriple.swap₁₂ {x₁ x₂ x₃ : R} (h : IsMarkovTriple x₁ x₂ x₃) :
    IsMarkovTriple x₂ x₁ x₃ := by
  rw [isMarkovTriple_iff] at h ⊢
  linear_combination h

/-- Symmetry of `IsMarkovTriple` in its last two arguments. -/
theorem IsMarkovTriple.swap₂₃ {x₁ x₂ x₃ : R} (h : IsMarkovTriple x₁ x₂ x₃) :
    IsMarkovTriple x₁ x₃ x₂ := by
  rw [isMarkovTriple_iff] at h ⊢
  linear_combination h

/-- Cyclic permutation invariance of `IsMarkovTriple`. -/
theorem IsMarkovTriple.rotate {x₁ x₂ x₃ : R} (h : IsMarkovTriple x₁ x₂ x₃) :
    IsMarkovTriple x₂ x₃ x₁ := by
  rw [isMarkovTriple_iff] at h ⊢
  linear_combination h

/-- `(1, 1, 1)` is a Markov triple over any commutative ring `R`. -/
theorem isMarkovTriple_one_one_one : IsMarkovTriple (1 : R) 1 1 := by
  rw [isMarkovTriple_iff]
  ring

/-- `(2, 1, 1)` is a Markov triple over any commutative ring `R`. -/
theorem isMarkovTriple_two_one_one : IsMarkovTriple (2 : R) 1 1 := by
  rw [isMarkovTriple_iff]
  ring

/-- `(2, 5, 1)` is a Markov triple over any commutative ring `R`. -/
theorem isMarkovTriple_two_five_one : IsMarkovTriple (2 : R) 5 1 := by
  rw [isMarkovTriple_iff]
  ring

/-- `(13, 5, 1)` is a Markov triple over any commutative ring `R`. -/
theorem isMarkovTriple_thirteen_five_one : IsMarkovTriple (13 : R) 5 1 := by
  rw [isMarkovTriple_iff]
  ring

/-- `(13, 34, 1)` is the next Markov triple along the `x₃ = 1` branch (`(13² + 1²) / 5 = 34`) over
any commutative ring `R`. -/
theorem isMarkovTriple_thirteen_thirtyFour_one : IsMarkovTriple (13 : R) 34 1 := by
  rw [isMarkovTriple_iff]
  ring

/-- `(2, 5, 29)` is the Markov triple obtained from `(2, 5, 1)` by mutating in direction `2`
(`(2² + 5²) / 1 = 29`) over any commutative ring `R`. -/
theorem isMarkovTriple_two_five_twentyNine : IsMarkovTriple (2 : R) 5 29 := by
  rw [isMarkovTriple_iff]
  ring

/-- On `[CharZero R]`, `(13, 29, 1)` is not a Markov triple (`169 + 841 + 1 = 1011 ≠ 1131`),
documenting the branch conflation in the narrative list of
`rem:ca-tropical-and-markov-infinity`(b). -/
theorem not_isMarkovTriple_thirteen_twentyNine_one [CharZero R] :
    ¬ IsMarkovTriple (13 : R) 29 1 := by
  rw [isMarkovTriple_iff]
  norm_num

/-- Negative witness on `[CharZero R]`: `(1, 1, 3)` is not a Markov triple
(`1 + 1 + 9 = 11 ≠ 9`). -/
theorem not_isMarkovTriple_one_one_three [CharZero R] : ¬ IsMarkovTriple (1 : R) 1 3 := by
  rw [isMarkovTriple_iff]
  norm_num

/-- Non-vacuity and non-tautology witness on any characteristic-zero commutative ring `R` (such as
`ℤ` or `ℚ`): `IsMarkovTriple` admits both positive solutions with distinct entries $> 1$ and
non-solutions with positive integer entries. -/
theorem exists_isMarkovTriple_and_exists_not [CharZero R] :
    (∃ x₁ x₂ x₃ : R, IsMarkovTriple x₁ x₂ x₃) ∧
    (∃ x₁ x₂ x₃ : R, ¬ IsMarkovTriple x₁ x₂ x₃) :=
  ⟨⟨2, 5, 29, isMarkovTriple_two_five_twentyNine⟩,
    ⟨1, 1, 3, not_isMarkovTriple_one_one_three⟩⟩

end MarkovDiophantineRing

section MarkovField

variable {F : Type*} [Field F]

/-- Coefficient-free Markov cluster mutation in direction `0`: `x'₁ = (x₂² + x₃²) / x₁`. -/
def markovMutate₀ (x₁ x₂ x₃ : F) : F := (x₂ ^ 2 + x₃ ^ 2) / x₁

/-- Coefficient-free Markov cluster mutation in direction `1`: `x'₂ = (x₁² + x₃²) / x₂`. -/
def markovMutate₁ (x₁ x₂ x₃ : F) : F := (x₁ ^ 2 + x₃ ^ 2) / x₂

/-- Coefficient-free Markov cluster mutation in direction `2`: `x'₃ = (x₁² + x₂²) / x₃`. -/
def markovMutate₂ (x₁ x₂ x₃ : F) : F := (x₁ ^ 2 + x₂ ^ 2) / x₃

/-- The Markov rational invariant `(x₁² + x₂² + x₃²) / (x₁ * x₂ * x₃)` of a triple in a field
`F`. -/
def markovInvariant (x₁ x₂ x₃ : F) : F :=
  (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / (x₁ * x₂ * x₃)

/-- Definitional unfolding of `markovMutate₀`. -/
theorem markovMutate₀_def (x₁ x₂ x₃ : F) : markovMutate₀ x₁ x₂ x₃ = (x₂ ^ 2 + x₃ ^ 2) / x₁ := rfl

/-- Definitional unfolding of `markovMutate₁`. -/
theorem markovMutate₁_def (x₁ x₂ x₃ : F) : markovMutate₁ x₁ x₂ x₃ = (x₁ ^ 2 + x₃ ^ 2) / x₂ := rfl

/-- Definitional unfolding of `markovMutate₂`. -/
theorem markovMutate₂_def (x₁ x₂ x₃ : F) : markovMutate₂ x₁ x₂ x₃ = (x₁ ^ 2 + x₂ ^ 2) / x₃ := rfl

/-- Definitional unfolding of `markovInvariant`. -/
theorem markovInvariant_def (x₁ x₂ x₃ : F) :
    markovInvariant x₁ x₂ x₃ = (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / (x₁ * x₂ * x₃) := rfl

/-- Exchange relation for `markovMutate₀`: `x₁ * markovMutate₀ x₁ x₂ x₃ = x₂² + x₃²` when
`x₁ ≠ 0`. -/
theorem mul_markovMutate₀ {x₁ : F} (x₂ x₃ : F) (hx₁ : x₁ ≠ 0) :
    x₁ * markovMutate₀ x₁ x₂ x₃ = x₂ ^ 2 + x₃ ^ 2 := by
  rw [markovMutate₀_def, mul_div_cancel₀ _ hx₁]

/-- Exchange relation for `markovMutate₁`: `x₂ * markovMutate₁ x₁ x₂ x₃ = x₁² + x₃²` when
`x₂ ≠ 0`. -/
theorem mul_markovMutate₁ (x₁ : F) {x₂ : F} (x₃ : F) (hx₂ : x₂ ≠ 0) :
    x₂ * markovMutate₁ x₁ x₂ x₃ = x₁ ^ 2 + x₃ ^ 2 := by
  rw [markovMutate₁_def, mul_div_cancel₀ _ hx₂]

/-- Exchange relation for `markovMutate₂`: `x₃ * markovMutate₂ x₁ x₂ x₃ = x₁² + x₂²` when
`x₃ ≠ 0`. -/
theorem mul_markovMutate₂ (x₁ x₂ : F) {x₃ : F} (hx₃ : x₃ ≠ 0) :
    x₃ * markovMutate₂ x₁ x₂ x₃ = x₁ ^ 2 + x₂ ^ 2 := by
  rw [markovMutate₂_def, mul_div_cancel₀ _ hx₃]

/-- Involutivity of `markovMutate₀` in the first coordinate when `x₁ ≠ 0` and `x₂² + x₃² ≠ 0`. -/
theorem markovMutate₀_markovMutate₀ {x₁ x₂ x₃ : F} (hx₁ : x₁ ≠ 0) (h₂₃ : x₂ ^ 2 + x₃ ^ 2 ≠ 0) :
    markovMutate₀ (markovMutate₀ x₁ x₂ x₃) x₂ x₃ = x₁ := by
  rw [markovMutate₀_def, markovMutate₀_def, div_eq_iff (div_ne_zero h₂₃ hx₁),
    mul_div_cancel₀ _ hx₁]

/-- Invariance of the Markov rational invariant `markovInvariant` under cluster mutation in
direction `0` (`x₁ ↦ (x₂² + x₃²) / x₁`). -/
theorem markovInvariant_markovMutate₀ {x₁ x₂ x₃ : F} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hx₃ : x₃ ≠ 0) (h₂₃ : x₂ ^ 2 + x₃ ^ 2 ≠ 0) :
    markovInvariant (markovMutate₀ x₁ x₂ x₃) x₂ x₃ = markovInvariant x₁ x₂ x₃ := by
  rw [markovInvariant_def, markovInvariant_def, markovMutate₀_def]
  field_simp
  ring

/-- Invariance of the Markov rational invariant `markovInvariant` under cluster mutation in
direction `1` (`x₂ ↦ (x₁² + x₃²) / x₂`). -/
theorem markovInvariant_markovMutate₁ {x₁ x₂ x₃ : F} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hx₃ : x₃ ≠ 0) (h₁₃ : x₁ ^ 2 + x₃ ^ 2 ≠ 0) :
    markovInvariant x₁ (markovMutate₁ x₁ x₂ x₃) x₃ = markovInvariant x₁ x₂ x₃ := by
  rw [markovInvariant_def, markovInvariant_def, markovMutate₁_def]
  field_simp
  ring

/-- Invariance of the Markov rational invariant `markovInvariant` under cluster mutation in
direction `2` (`x₃ ↦ (x₁² + x₂²) / x₃`). -/
theorem markovInvariant_markovMutate₂ {x₁ x₂ x₃ : F} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hx₃ : x₃ ≠ 0) (h₁₂ : x₁ ^ 2 + x₂ ^ 2 ≠ 0) :
    markovInvariant x₁ x₂ (markovMutate₂ x₁ x₂ x₃) = markovInvariant x₁ x₂ x₃ := by
  rw [markovInvariant_def, markovInvariant_def, markovMutate₂_def]
  field_simp
  ring

/-- On triples of nonzero field elements, `IsMarkovTriple x₁ x₂ x₃` holds if and only if
`markovInvariant x₁ x₂ x₃ = 3`. -/
theorem isMarkovTriple_iff_markovInvariant_eq_three {x₁ x₂ x₃ : F} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hx₃ : x₃ ≠ 0) :
    IsMarkovTriple x₁ x₂ x₃ ↔ markovInvariant x₁ x₂ x₃ = 3 := by
  rw [isMarkovTriple_iff, markovInvariant_def, div_eq_iff (mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃)]
  constructor <;> intro h <;> linear_combination h

/-- Private algebraic cancellation helper for preservation of `IsMarkovTriple` under quadratic
cluster mutation. -/
private lemma isMarkovTriple_div_sq_add_sq_iff {u v w : F} (hu : u ≠ 0) (hvw : v ^ 2 + w ^ 2 ≠ 0) :
    IsMarkovTriple ((v ^ 2 + w ^ 2) / u) v w ↔ IsMarkovTriple u v w := by
  rw [isMarkovTriple_iff, isMarkovTriple_iff]
  constructor
  · intro h
    have h1 : (v ^ 2 + w ^ 2) ^ 2 + u ^ 2 * (v ^ 2 + w ^ 2) =
        3 * u * v * w * (v ^ 2 + w ^ 2) := by
      field_simp at h
      linear_combination h
    have hfac : (v ^ 2 + w ^ 2) * (u ^ 2 + v ^ 2 + w ^ 2 - 3 * u * v * w) = 0 := by
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hvw)
  · intro h
    field_simp
    linear_combination (v ^ 2 + w ^ 2) * h

/-- Preservation of `IsMarkovTriple` under Markov cluster mutation in direction `0`. -/
theorem isMarkovTriple_markovMutate₀_iff {x₁ x₂ x₃ : F} (hx₁ : x₁ ≠ 0)
    (h₂₃ : x₂ ^ 2 + x₃ ^ 2 ≠ 0) :
    IsMarkovTriple (markovMutate₀ x₁ x₂ x₃) x₂ x₃ ↔ IsMarkovTriple x₁ x₂ x₃ :=
  isMarkovTriple_div_sq_add_sq_iff hx₁ h₂₃

/-- Preservation of `IsMarkovTriple` under Markov cluster mutation in direction `1`. -/
theorem isMarkovTriple_markovMutate₁_iff {x₁ x₂ x₃ : F} (hx₂ : x₂ ≠ 0)
    (h₁₃ : x₁ ^ 2 + x₃ ^ 2 ≠ 0) :
    IsMarkovTriple x₁ (markovMutate₁ x₁ x₂ x₃) x₃ ↔ IsMarkovTriple x₁ x₂ x₃ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ((isMarkovTriple_div_sq_add_sq_iff hx₂ h₁₃).mp h.swap₁₂).swap₁₂
  · exact ((isMarkovTriple_div_sq_add_sq_iff hx₂ h₁₃).mpr h.swap₁₂).swap₁₂

/-- Preservation of `IsMarkovTriple` under Markov cluster mutation in direction `2`. -/
theorem isMarkovTriple_markovMutate₂_iff {x₁ x₂ x₃ : F} (hx₃ : x₃ ≠ 0)
    (h₁₂ : x₁ ^ 2 + x₂ ^ 2 ≠ 0) :
    IsMarkovTriple x₁ x₂ (markovMutate₂ x₁ x₂ x₃) ↔ IsMarkovTriple x₁ x₂ x₃ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (((isMarkovTriple_div_sq_add_sq_iff hx₃ h₁₂).mp h.rotate.rotate).rotate)
  · exact (((isMarkovTriple_div_sq_add_sq_iff hx₃ h₁₂).mpr h.rotate.rotate).rotate)

/-- Vieta-jumping linear identity in direction `0`: for any Markov triple `(x₁, x₂, x₃)` with
`x₁ ≠ 0`, cluster mutation `(x₂² + x₃²) / x₁` agrees with Vieta's root reflection
`3 * x₂ * x₃ - x₁`, i.e., `markovMutate₀ x₁ x₂ x₃ + x₁ = 3 * x₂ * x₃`. -/
theorem markovMutate₀_add_self {x₁ x₂ x₃ : F} (hx₁ : x₁ ≠ 0) (h : IsMarkovTriple x₁ x₂ x₃) :
    markovMutate₀ x₁ x₂ x₃ + x₁ = 3 * x₂ * x₃ := by
  rw [markovMutate₀_def]
  rw [isMarkovTriple_iff] at h
  field_simp
  linear_combination h

/-- Vieta-jumping linear identity in direction `1`: `markovMutate₁ x₁ x₂ x₃ + x₂ = 3 * x₁ * x₃` for
any Markov triple with `x₂ ≠ 0`. -/
theorem markovMutate₁_add_self {x₁ x₂ x₃ : F} (hx₂ : x₂ ≠ 0) (h : IsMarkovTriple x₁ x₂ x₃) :
    markovMutate₁ x₁ x₂ x₃ + x₂ = 3 * x₁ * x₃ := by
  simpa [markovMutate₁_def, markovMutate₀_def] using markovMutate₀_add_self hx₂ h.swap₁₂

/-- Vieta-jumping linear identity in direction `2`: `markovMutate₂ x₁ x₂ x₃ + x₃ = 3 * x₁ * x₂` for
any Markov triple with `x₃ ≠ 0`. -/
theorem markovMutate₂_add_self {x₁ x₂ x₃ : F} (hx₃ : x₃ ≠ 0) (h : IsMarkovTriple x₁ x₂ x₃) :
    markovMutate₂ x₁ x₂ x₃ + x₃ = 3 * x₁ * x₂ := by
  simpa [markovMutate₂_def, markovMutate₀_def] using markovMutate₀_add_self hx₃ h.rotate.rotate

/-- Single step `(x₁, x₂) ↦ (x₂, markovMutate₀ x₁ x₂ 1)` along the `x₃ = 1` branch of the Markov
cluster tree (`(1, 1, 1) → (1, 2, 1) → (2, 5, 1) → (5, 13, 1) → (13, 34, 1) → ⋯`). -/
def markovBranchStep (p : F × F) : F × F :=
  (p.2, markovMutate₀ p.1 p.2 1)

/-- Definitional unfolding of `markovBranchStep`. -/
theorem markovBranchStep_def (p : F × F) :
    markovBranchStep p = (p.2, markovMutate₀ p.1 p.2 1) := rfl

/-- The first coordinate of `markovBranchStep p` is `p.2`. -/
@[simp, grind =]
theorem markovBranchStep_fst (p : F × F) : (markovBranchStep p).1 = p.2 := rfl

/-- The second coordinate of `markovBranchStep p` is `markovMutate₀ p.1 p.2 1`. -/
@[simp, grind =]
theorem markovBranchStep_snd (p : F × F) :
    (markovBranchStep p).2 = markovMutate₀ p.1 p.2 1 := rfl

end MarkovField

section MarkovOrbitDefs

variable (F : Type*) [Field F]

/-- Iterated Markov cluster orbit `(x_n, x_{n+1})` starting from `(1, 1)` along the `x₃ = 1` branch
of the Markov mutation tree. -/
def markovBranchOrbit : ℕ → F × F
  | 0 => (1, 1)
  | n + 1 => markovBranchStep (markovBranchOrbit n)

/-- Expressing `markovBranchOrbit F n` as the `n`-fold iterate of `markovBranchStep` on `(1, 1)`. -/
theorem markovBranchOrbit_def (n : ℕ) :
    markovBranchOrbit F n = Nat.iterate markovBranchStep n (1, 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- Initial state of `markovBranchOrbit`: `markovBranchOrbit F 0 = (1, 1)`. -/
@[simp, grind =]
theorem markovBranchOrbit_zero : markovBranchOrbit F 0 = (1, 1) := rfl

/-- Recurrence step of `markovBranchOrbit`:
`markovBranchOrbit F (n + 1) = markovBranchStep (markovBranchOrbit F n)`. -/
@[simp, grind =]
theorem markovBranchOrbit_succ (n : ℕ) :
    markovBranchOrbit F (n + 1) = markovBranchStep (markovBranchOrbit F n) := rfl

end MarkovOrbitDefs

section OrderedMarkovOrbit

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Positivity of `markovMutate₀ x₁ x₂ x₃` for positive `x₁, x₂, x₃`. -/
theorem markovMutate₀_pos {x₁ x₂ x₃ : F} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃) :
    0 < markovMutate₀ x₁ x₂ x₃ := by
  rw [markovMutate₀_def]
  positivity

/-- Strict growth of Markov mutation: whenever `0 < x₁ ≤ x₂` and `0 < x₃`, mutating the smaller
coordinate `x₁` produces `markovMutate₀ x₁ x₂ x₃ > x₂`. -/
theorem lt_markovMutate₀_of_le {x₁ x₂ x₃ : F} (hx₁ : 0 < x₁) (hx₃ : 0 < x₃) (h₁₂ : x₁ ≤ x₂) :
    x₂ < markovMutate₀ x₁ x₂ x₃ := by
  rw [markovMutate₀_def, lt_div_iff₀ hx₁]
  have hsq : x₂ * x₁ ≤ x₂ ^ 2 := by nlinarith
  have hpos : 0 < x₃ ^ 2 := sq_pos_of_pos hx₃
  linarith

/-- Explicit values of `markovBranchOrbit` for steps `1, 2, 3, 4`: `(1, 2)`, `(2, 5)`, `(5, 13)`,
and `(13, 34)`, together with `markovMutate₂ 2 5 1 = 29` along the complementary direction-`2`
branch. -/
theorem markovBranchOrbit_small_values :
    markovBranchOrbit F 1 = (1, 2) ∧
    markovBranchOrbit F 2 = (2, 5) ∧
    markovBranchOrbit F 3 = (5, 13) ∧
    markovBranchOrbit F 4 = (13, 34) ∧
    markovMutate₂ (2 : F) 5 1 = 29 := by
  simp only [markovBranchOrbit_succ, markovBranchOrbit_zero, markovBranchStep_def,
    markovMutate₀_def, markovMutate₂_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext <;> norm_num
  · ext <;> norm_num
  · ext <;> norm_num
  · ext <;> norm_num
  · norm_num

/-- Joint inductive invariant along `markovBranchOrbit F n`: both coordinates are strictly positive,
ordered by `(markovBranchOrbit F n).1 ≤ (markovBranchOrbit F n).2`, and form a Markov triple with
`1`. -/
theorem markovBranchOrbit_pos_le_isMarkovTriple (n : ℕ) :
    0 < (markovBranchOrbit F n).1 ∧
    (markovBranchOrbit F n).1 ≤ (markovBranchOrbit F n).2 ∧
    IsMarkovTriple (markovBranchOrbit F n).1 (markovBranchOrbit F n).2 1 := by
  induction n with
  | zero => exact ⟨zero_lt_one, le_rfl, isMarkovTriple_one_one_one⟩
  | succ n ih =>
    rcases ih with ⟨hpos1, hle, hmark⟩
    have hpos2 : 0 < (markovBranchOrbit F n).2 := lt_of_lt_of_le hpos1 hle
    have hlt : (markovBranchOrbit F n).2 <
        markovMutate₀ (markovBranchOrbit F n).1 (markovBranchOrbit F n).2 1 :=
      lt_markovMutate₀_of_le hpos1 zero_lt_one hle
    have hsum_pos : 0 < (markovBranchOrbit F n).2 ^ 2 + (1 : F) ^ 2 := by positivity
    rw [markovBranchOrbit_succ, markovBranchStep_fst, markovBranchStep_snd]
    refine ⟨hpos2, hlt.le, ?_⟩
    exact ((isMarkovTriple_markovMutate₀_iff hpos1.ne' hsum_pos.ne').mpr hmark).swap₁₂

/-- Every point `(x_n, x_{n + 1})` on `markovBranchOrbit F` gives a Markov triple
`IsMarkovTriple x_n x_{n + 1} 1` with Markov rational invariant `3`. -/
theorem isMarkovTriple_markovBranchOrbit (n : ℕ) :
    IsMarkovTriple (markovBranchOrbit F n).1 (markovBranchOrbit F n).2 1 ∧
    markovInvariant (markovBranchOrbit F n).1 (markovBranchOrbit F n).2 1 = 3 := by
  obtain ⟨hpos1, hle, hmark⟩ := markovBranchOrbit_pos_le_isMarkovTriple (F := F) n
  have hpos2 : 0 < (markovBranchOrbit F n).2 := lt_of_lt_of_le hpos1 hle
  exact ⟨hmark,
    (isMarkovTriple_iff_markovInvariant_eq_three hpos1.ne' hpos2.ne' one_ne_zero).mp hmark⟩

/-- Linear Vieta recurrence `(markovBranchOrbit F (n + 1)).2 = 3 * x_{n+1} - x_n` along the Markov
cluster orbit. -/
theorem markovBranchOrbit_succ_snd_eq (n : ℕ) :
    (markovBranchOrbit F (n + 1)).2 =
      3 * (markovBranchOrbit F n).2 - (markovBranchOrbit F n).1 := by
  obtain ⟨hpos1, _, hmark⟩ := markovBranchOrbit_pos_le_isMarkovTriple (F := F) n
  rw [markovBranchOrbit_succ, markovBranchStep_snd]
  have hv := markovMutate₀_add_self hpos1.ne' hmark
  linarith

/-- The sequence `n ↦ (markovBranchOrbit F n).2` of mutated Markov cluster variables is strictly
increasing (`StrictMono`). -/
theorem strictMono_markovBranchOrbit_snd :
    StrictMono (fun n : ℕ ↦ (markovBranchOrbit F n).2) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  obtain ⟨hpos1, hle, _⟩ := markovBranchOrbit_pos_le_isMarkovTriple (F := F) n
  rw [markovBranchOrbit_succ, markovBranchStep_snd]
  exact lt_markovMutate₀_of_le hpos1 zero_lt_one hle

/-- Explicit lower bound `(n : F) < (markovBranchOrbit F n).2` for every `n : ℕ`, showing the
mutated Markov cluster variables grow beyond every natural number. -/
theorem natCast_lt_markovBranchOrbit_snd (n : ℕ) :
    (n : F) < (markovBranchOrbit F n).2 := by
  suffices h : (n : F) + 1 ≤ (markovBranchOrbit F n).2 by linarith
  induction n with
  | zero =>
    rw [markovBranchOrbit_zero]
    norm_num
  | succ n ih =>
    obtain ⟨_, hle, _⟩ := markovBranchOrbit_pos_le_isMarkovTriple (F := F) n
    rw [markovBranchOrbit_succ_snd_eq]
    have hn0 : (0 : F) ≤ (n : F) := Nat.cast_nonneg n
    push_cast
    linarith

/-- Non-finiteness of the Markov cluster orbit: over any strict ordered field `F`, the set of
cluster variables `Set.range (fun n : ℕ ↦ (markovBranchOrbit F n).2)` generated by iterated Markov
mutations from `(1, 1, 1)` is infinite. -/
theorem infinite_range_markovBranchOrbit_snd :
    (Set.range fun n : ℕ ↦ (markovBranchOrbit F n).2).Infinite :=
  Set.infinite_range_of_injective strictMono_markovBranchOrbit_snd.injective

end OrderedMarkovOrbit

end TauCeti
