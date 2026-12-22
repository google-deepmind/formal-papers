module

public import Mathlib.Data.Nat.ModEq
public import PaperLib.Combinatorics.Enumerative.DesignatedPartition.Basic

/-!
# Herden et al. Modulo-4 Conjecture for 2-Regular Designated Partitions

Canonical `Prop` statement of the open modulo-4 congruence conjecture of Herden, Sepanski,
Stanfill, Hammon, Henningsen, Ickes, and Ruiz (*Partitions with Designated Summands Not Divisible
by $2^\ell$, $2$, and $3^\ell$ Modulo $2$, $4$, and $3$*, *INTEGERS* **23** (2023), Article A43)
for the counting function `PD_2(n)` of `2`-regular partitions with designated summands
(`Nat.Partition.regularDesignatedPartitionCount 2 n`), together with its reformulation in terms of
odd-part designated partitions `PDO(n)` (`Nat.Partition.oddDesignatedPartitionCount n`).

All proofs in this module use only standard Lean axioms.

## Main definitions

- `PaperLib.Nat.Partition.HerdenConjecture`: the conjunction of the five conjectured modulo-4
  congruence families for `Nat.Partition.regularDesignatedPartitionCount 2`.

## Main results

- `PaperLib.Nat.Partition.herdenConjecture_def`: definitional unfolding equivalence for
  `PaperLib.Nat.Partition.HerdenConjecture`.
- `PaperLib.Nat.Partition.herdenConjecture_iff_odd`: equivalence rewriting
  `PaperLib.Nat.Partition.HerdenConjecture` in terms of `Nat.Partition.oddDesignatedPartitionCount`.
- `PaperLib.Nat.Partition.herdenConjecture_mod25`: projection to the `25 * n + 5` modulo-4
  congruence.
- `PaperLib.Nat.Partition.herdenConjecture_of_parts`: constructor assembling
  `PaperLib.Nat.Partition.HerdenConjecture` from its five congruence families.

## References

- D. Herden, M. R. Sepanski, J. Stanfill, C. C. Hammon, J. Henningsen, H. Ickes, and I. Ruiz,
  *Partitions with designated summands not divisible by $2^\ell$, $2$, and $3^\ell$ modulo $2$,
  $4$, and $3$*, *INTEGERS* **23** (2023), Article A43, `zbMATH:1553.11097`.
- G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
* James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2--Regular
  Partitions with Designated Summands*, arXiv:2306.15130 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Nat.Partition

open _root_.Nat.Partition

/-- The open conjecture of Herden, Sepanski, Stanfill, Hammon, Henningsen, Ickes, and Ruiz stating
that `PD_2(n)` (`Nat.Partition.regularDesignatedPartitionCount 2 n`) is divisible by `4` along the
five arithmetic progressions `16 * n + 12`, `24 * n + 20`, `25 * n + 5`, `32 * n + 24`, and
`48 * n + 26`. -/
@[expose] def HerdenConjecture : Prop :=
  (∀ n : ℕ, regularDesignatedPartitionCount 2 (16 * n + 12) ≡ 0 [MOD 4]) ∧
  (∀ n : ℕ, regularDesignatedPartitionCount 2 (24 * n + 20) ≡ 0 [MOD 4]) ∧
  (∀ n : ℕ, regularDesignatedPartitionCount 2 (25 * n + 5) ≡ 0 [MOD 4]) ∧
  (∀ n : ℕ, regularDesignatedPartitionCount 2 (32 * n + 24) ≡ 0 [MOD 4]) ∧
  (∀ n : ℕ, regularDesignatedPartitionCount 2 (48 * n + 26) ≡ 0 [MOD 4])

/-- Definitional unfolding of `PaperLib.Nat.Partition.HerdenConjecture`. -/
theorem herdenConjecture_def :
    HerdenConjecture ↔
      (∀ n : ℕ, regularDesignatedPartitionCount 2 (16 * n + 12) ≡ 0 [MOD 4]) ∧
      (∀ n : ℕ, regularDesignatedPartitionCount 2 (24 * n + 20) ≡ 0 [MOD 4]) ∧
      (∀ n : ℕ, regularDesignatedPartitionCount 2 (25 * n + 5) ≡ 0 [MOD 4]) ∧
      (∀ n : ℕ, regularDesignatedPartitionCount 2 (32 * n + 24) ≡ 0 [MOD 4]) ∧
      (∀ n : ℕ, regularDesignatedPartitionCount 2 (48 * n + 26) ≡ 0 [MOD 4]) :=
  Iff.rfl

/-- Reformulation of `PaperLib.Nat.Partition.HerdenConjecture` in terms of
`Nat.Partition.oddDesignatedPartitionCount`, using `PD_2(n) = PDO(n)`. -/
theorem herdenConjecture_iff_odd :
    HerdenConjecture ↔
      (∀ n : ℕ, oddDesignatedPartitionCount (16 * n + 12) ≡ 0 [MOD 4]) ∧
      (∀ n : ℕ, oddDesignatedPartitionCount (24 * n + 20) ≡ 0 [MOD 4]) ∧
      (∀ n : ℕ, oddDesignatedPartitionCount (25 * n + 5) ≡ 0 [MOD 4]) ∧
      (∀ n : ℕ, oddDesignatedPartitionCount (32 * n + 24) ≡ 0 [MOD 4]) ∧
      (∀ n : ℕ, oddDesignatedPartitionCount (48 * n + 26) ≡ 0 [MOD 4]) := by
  simp only [herdenConjecture_def, regularDesignatedPartitionCount_two]

/-- Projection from `PaperLib.Nat.Partition.HerdenConjecture` to the `25 * n + 5` modulo-4
congruence. -/
theorem herdenConjecture_mod25 (h : HerdenConjecture) (n : ℕ) :
    regularDesignatedPartitionCount 2 (25 * n + 5) ≡ 0 [MOD 4] :=
  h.2.2.1 n

/-- Assembling `PaperLib.Nat.Partition.HerdenConjecture` from its five constituent modulo-4
congruence families. -/
theorem herdenConjecture_of_parts
    (h16 : ∀ n : ℕ, regularDesignatedPartitionCount 2 (16 * n + 12) ≡ 0 [MOD 4])
    (h24 : ∀ n : ℕ, regularDesignatedPartitionCount 2 (24 * n + 20) ≡ 0 [MOD 4])
    (h25 : ∀ n : ℕ, regularDesignatedPartitionCount 2 (25 * n + 5) ≡ 0 [MOD 4])
    (h32 : ∀ n : ℕ, regularDesignatedPartitionCount 2 (32 * n + 24) ≡ 0 [MOD 4])
    (h48 : ∀ n : ℕ, regularDesignatedPartitionCount 2 (48 * n + 26) ≡ 0 [MOD 4]) :
    HerdenConjecture :=
  ⟨h16, h24, h25, h32, h48⟩

end PaperLib.Nat.Partition
