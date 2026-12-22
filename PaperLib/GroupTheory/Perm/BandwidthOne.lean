module

public import Mathlib.Data.Nat.Fib.Basic
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Bandwidth-One Permutations and Non-Adjacent Adjacent-Transposition Products

This module develops the theory of bandwidth-one permutations on `Fin m` — permutations
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,m)$ satisfying $|\sigma(i) - i| \le 1$ for every
$i \in \mathrm{Fin}\,m$ — together with their bijection to non-adjacent subsets of adjacent
transposition indices `Fin (m - 1)` and exact Fibonacci enumerations:

1. **Bandwidth-one permutations**: `Equiv.Perm.IsBandwidthOne` with decidability, closure under
   identity and inversion, and automatic involutivity `Equiv.Perm.IsBandwidthOne.involutive`
   (whence $\sigma^2 = 1$ and $\sigma^{-1} = \sigma$).
2. **Non-adjacent index sets and commuting adjacent transpositions**:
   `Equiv.Perm.IsNonAdjacentSubset`, disjointness and commutation of
   `TauCeti.BraidGroup.transposition` and `Equiv.swap i.castSucc i.succ` whenever $|i - j| > 1$,
   the commuting product `Equiv.Perm.adjTranspositionProd`, its full pointwise evaluation API,
   sign and Coxeter length formulas, and injectivity.
3. **Complete characterization and equivalence**: extracting the swapped adjacent pairs
   `Equiv.Perm.bandwidthOneSupport`, proving
   `Equiv.Perm.isBandwidthOne_iff_exists_nonAdjacentSubset`, and constructing the explicit
   canonical bijection `Equiv.Perm.isBandwidthOneEquiv` between bandwidth-one permutations on
   `Fin m` and non-adjacent subsets of `Fin (m - 1)`.
4. **Fibonacci enumeration and pinned endpoints**: `Equiv.Perm.card_filter_isNonAdjacentSubset`
   counting non-adjacent subsets of `Fin k` by $F_{k+2}$, `Equiv.Perm.card_filter_isBandwidthOne`
   counting bandwidth-one permutations on `Fin m` by $F_{m+1}$, and the pinned-endpoint bijection
   and count $F_{m-3}$ for $m \ge 4$ (`Equiv.Perm.isBandwidthOnePinnedEquiv`,
   `Equiv.Perm.pinnedNonAdjacentEquiv`, `Equiv.Perm.card_filter_isBandwidthOne_pinned`).
5. **Concrete witnesses**: positive and negative witnesses on `Fin 3`, `Fin 4`, `Fin 5`, and
   `Fin 6`.

## Main declarations

- `Equiv.Perm.IsBandwidthOne`, `Equiv.Perm.isBandwidthOne_def`, `Equiv.Perm.isBandwidthOne_iff`,
  `Equiv.Perm.instDecidablePredIsBandwidthOne`, `Equiv.Perm.IsBandwidthOne.one`,
  `Equiv.Perm.IsBandwidthOne.inv`, `Equiv.Perm.isBandwidthOne_inv_iff`,
  `Equiv.Perm.IsBandwidthOne.involutive`, `Equiv.Perm.IsBandwidthOne.mul_self`,
  `Equiv.Perm.IsBandwidthOne.inv_eq_self`.
- `Equiv.Perm.IsNonAdjacentSubset`, `Equiv.Perm.isNonAdjacentSubset_def`,
  `Equiv.Perm.isNonAdjacentSubset_iff`, `Equiv.Perm.instDecidablePredIsNonAdjacentSubset`,
  `Equiv.Perm.isNonAdjacentSubset_empty`, `Equiv.Perm.isNonAdjacentSubset_singleton`,
  `Equiv.Perm.IsNonAdjacentSubset.mono`, `Equiv.Perm.IsNonAdjacentSubset.erase`.
- `Equiv.Perm.disjoint_transposition`, `Equiv.Perm.commute_transposition`,
  `Equiv.Perm.disjoint_swap_castSucc_succ`, `Equiv.Perm.commute_swap_castSucc_succ`.
- `Equiv.Perm.adjTranspositionProd`, `Equiv.Perm.adjTranspositionProd_def`,
  `Equiv.Perm.adjTranspositionProd_succ_eq_noncommProd_swap`,
  `Equiv.Perm.adjTranspositionProd_empty`, `Equiv.Perm.adjTranspositionProd_singleton`,
  `Equiv.Perm.adjTranspositionProd_apply_strand_of_mem`,
  `Equiv.Perm.adjTranspositionProd_apply_strandSucc_of_mem`,
  `Equiv.Perm.adjTranspositionProd_apply_of_notMem`,
  `Equiv.Perm.mem_iff_adjTranspositionProd_apply_strand_eq_strandSucc`,
  `Equiv.Perm.adjTranspositionProd_apply_castSucc_of_mem`,
  `Equiv.Perm.adjTranspositionProd_apply_succ_of_mem`,
  `Equiv.Perm.adjTranspositionProd_succ_apply_of_notMem`,
  `Equiv.Perm.mem_iff_adjTranspositionProd_apply_castSucc_eq_succ`,
  `Equiv.Perm.isBandwidthOne_adjTranspositionProd`,
  `Equiv.Perm.adjTranspositionProd_injective`,
  `Equiv.Perm.sign_adjTranspositionProd`,
  `Equiv.Perm.permCoxeterSystem_length_adjTranspositionProd`.
- `Equiv.Perm.bandwidthOneSupport`, `Equiv.Perm.isBandwidthOne_iff_exists_nonAdjacentSubset`,
  `Equiv.Perm.isBandwidthOneEquiv`, `Equiv.Perm.isBandwidthOneEquiv_apply`,
  `Equiv.Perm.isBandwidthOneEquiv_symm_apply`.
- `Equiv.Perm.card_filter_isNonAdjacentSubset`, `Equiv.Perm.card_filter_isBandwidthOne`,
  `Equiv.Perm.card_filter_isBandwidthOne_zero`, `Equiv.Perm.isBandwidthOnePinnedEquiv`,
  `Equiv.Perm.pinnedNonAdjacentEquiv`, `Equiv.Perm.mem_pinnedNonAdjacentEquiv_apply`,
  `Equiv.Perm.mem_pinnedNonAdjacentEquiv_symm_apply`,
  `Equiv.Perm.card_filter_isBandwidthOne_pinned`.
- Concrete witnesses: `Equiv.Perm.isBandwidthOne_swap_zero_one_fin_three`,
  `Equiv.Perm.not_isBandwidthOne_swap_zero_two_fin_three`,
  `Equiv.Perm.not_isBandwidthOne_finRotate_three`,
  `Equiv.Perm.isNonAdjacentSubset_singleton_fin_two`,
  `Equiv.Perm.not_isNonAdjacentSubset_pair_fin_two`,
  `Equiv.Perm.isBandwidthOne_witness_fin_four`,
  `Equiv.Perm.not_isBandwidthOne_swap_zero_two_fin_four`,
  `Equiv.Perm.card_filter_isBandwidthOne_fin_five`,
  `Equiv.Perm.card_filter_isBandwidthOne_pinned_fin_five`,
  `Equiv.Perm.card_filter_isBandwidthOne_fin_six`,
  `Equiv.Perm.card_filter_isBandwidthOne_pinned_fin_six`,
  `Equiv.Perm.exists_two_pinned_isBandwidthOne_fin_six`.

## References

* Nsibiet E. Udo, Victor A. Owai, Moses O. Francis, *Cross work induced by transformations on
  the symmetric group and related transformation semigroups*, arXiv:2610.34902 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open TauCeti TauCeti.BraidGroup

namespace Equiv.Perm

/-! ### Section 1: Bandwidth-One Permutations -/

section IsBandwidthOne

variable {m : ℕ}

/-- A permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,m)$ has *bandwidth one* if it displaces
every index by at most $1$, i.e. $|\sigma(i) - i| \le 1$ for all $i \in \mathrm{Fin}\,m$. -/
def IsBandwidthOne (σ : Perm (Fin m)) : Prop :=
  ∀ i : Fin m, Int.natAbs ((σ i : ℤ) - (i : ℤ)) ≤ 1

theorem isBandwidthOne_def (σ : Perm (Fin m)) :
    σ.IsBandwidthOne ↔ ∀ i : Fin m, Int.natAbs ((σ i : ℤ) - (i : ℤ)) ≤ 1 :=
  Iff.rfl

/-- Natural-number form of the bandwidth-one condition: for every $i$, $\sigma(i) \le i + 1$ and
$i \le \sigma(i) + 1$. -/
theorem isBandwidthOne_iff (σ : Perm (Fin m)) :
    σ.IsBandwidthOne ↔ ∀ i : Fin m, (σ i : ℕ) ≤ (i : ℕ) + 1 ∧ (i : ℕ) ≤ (σ i : ℕ) + 1 := by
  constructor
  · intro hσ i
    have hi := hσ i
    omega
  · intro hσ i
    have hi := hσ i
    omega

/-- Decidability of `Equiv.Perm.IsBandwidthOne`. -/
instance instDecidablePredIsBandwidthOne : DecidablePred (IsBandwidthOne (m := m)) :=
  fun σ ↦ Fintype.decidableForallFintype (α := Fin m)
    (p := fun i ↦ Int.natAbs ((σ i : ℤ) - (i : ℤ)) ≤ 1)

/-- A bandwidth-one permutation moves every index by at most $1$ in absolute value. -/
theorem IsBandwidthOne.natAbs_le {σ : Perm (Fin m)} (hσ : σ.IsBandwidthOne) (i : Fin m) :
    Int.natAbs ((σ i : ℤ) - (i : ℤ)) ≤ 1 :=
  hσ i

/-- Upper bound `(σ i : ℕ) ≤ i + 1` for a bandwidth-one permutation. -/
theorem IsBandwidthOne.val_le_succ {σ : Perm (Fin m)} (hσ : σ.IsBandwidthOne) (i : Fin m) :
    (σ i : ℕ) ≤ (i : ℕ) + 1 :=
  ((isBandwidthOne_iff σ).mp hσ i).1

/-- Lower-shift bound `(i : ℕ) ≤ σ i + 1` for a bandwidth-one permutation. -/
theorem IsBandwidthOne.le_val_succ {σ : Perm (Fin m)} (hσ : σ.IsBandwidthOne) (i : Fin m) :
    (i : ℕ) ≤ (σ i : ℕ) + 1 :=
  ((isBandwidthOne_iff σ).mp hσ i).2

/-- The identity permutation has bandwidth one. -/
@[simp]
theorem IsBandwidthOne.one : (1 : Perm (Fin m)).IsBandwidthOne := by
  intro i
  simp

/-- The inverse of a bandwidth-one permutation has bandwidth one. -/
theorem IsBandwidthOne.inv {σ : Perm (Fin m)} (hσ : σ.IsBandwidthOne) :
    σ⁻¹.IsBandwidthOne := by
  rw [isBandwidthOne_iff] at hσ ⊢
  intro i
  have h := hσ (σ⁻¹ i)
  have hcancel : σ (σ⁻¹ i) = i := by simp
  rw [hcancel] at h
  exact ⟨h.2, h.1⟩

@[simp]
theorem isBandwidthOne_inv_iff (σ : Perm (Fin m)) :
    σ⁻¹.IsBandwidthOne ↔ σ.IsBandwidthOne :=
  ⟨fun h ↦ by simpa using h.inv, IsBandwidthOne.inv⟩

/-- Every bandwidth-one permutation on `Fin m` is an involution: $\sigma(\sigma(i)) = i$ for all
$i \in \mathrm{Fin}\,m$. -/
theorem IsBandwidthOne.involutive {σ : Perm (Fin m)} (hσ : σ.IsBandwidthOne) :
    Function.Involutive σ := by
  suffices h : ∀ n : ℕ, ∀ i : Fin m, (i : ℕ) = n → σ (σ i) = i from
    fun i ↦ h i.val i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hin
    have hi₁ : (σ i : ℕ) ≤ (i : ℕ) + 1 := hσ.val_le_succ i
    have hi₂ : (i : ℕ) ≤ (σ i : ℕ) + 1 := hσ.le_val_succ i
    by_cases hfix : (σ i : ℕ) = (i : ℕ)
    · have hsi : σ i = i := Fin.ext hfix
      rw [hsi, hsi]
    · by_cases hdown : (σ i : ℕ) + 1 = (i : ℕ)
      · have hlt : (σ i : ℕ) < n := by omega
        have hstep : σ (σ (σ i)) = σ i := ih (σ i : ℕ) hlt (σ i) rfl
        exact σ.injective hstep
      · have hup : (σ i : ℕ) = (i : ℕ) + 1 := by omega
        set k : Fin m := σ⁻¹ i
        have hsk : σ k = i := by simp [k]
        have hk₁ : (i : ℕ) ≤ (k : ℕ) + 1 := by
          have := hσ.val_le_succ k
          rwa [hsk] at this
        have hk₂ : (k : ℕ) ≤ (i : ℕ) + 1 := by
          have := hσ.le_val_succ k
          rwa [hsk] at this
        have hkeq : (k : ℕ) = (i : ℕ) + 1 := by
          by_contra hne
          by_cases hk0 : (k : ℕ) = (i : ℕ)
          · have : k = i := Fin.ext hk0
            have hsi : σ i = i := by rwa [this] at hsk
            have : (σ i : ℕ) = (i : ℕ) := congrArg Fin.val hsi
            omega
          · have hklt : (k : ℕ) < n := by omega
            have hkk : σ (σ k) = k := ih (k : ℕ) hklt k rfl
            rw [hsk] at hkk
            have : (σ i : ℕ) = (k : ℕ) := congrArg Fin.val hkk
            omega
        have hk_eq_si : k = σ i := Fin.ext (by omega)
        rw [← hk_eq_si, hsk]

/-- A bandwidth-one permutation squares to the identity. -/
theorem IsBandwidthOne.mul_self {σ : Perm (Fin m)} (hσ : σ.IsBandwidthOne) :
    σ * σ = 1 :=
  Equiv.ext fun i ↦ hσ.involutive i

/-- A bandwidth-one permutation equals its own inverse. -/
theorem IsBandwidthOne.inv_eq_self {σ : Perm (Fin m)} (hσ : σ.IsBandwidthOne) :
    σ⁻¹ = σ :=
  inv_eq_of_mul_eq_one_right hσ.mul_self

end IsBandwidthOne

/-! ### Section 2: Non-Adjacent Index Sets and Adjacent-Transposition Products -/

section NonAdjacentSubsets

variable {k m : ℕ}

/-- A finite subset $I \subseteq \mathrm{Fin}\,k$ is *non-adjacent* if any two distinct elements
of $I$ are separated by at least $2$, i.e. $|i - j| > 1$ for all distinct $i, j \in I$. -/
def IsNonAdjacentSubset (I : Finset (Fin k)) : Prop :=
  ∀ ⦃i j : Fin k⦄, i ∈ I → j ∈ I → i ≠ j → 1 < Int.natAbs ((i : ℤ) - (j : ℤ))

theorem isNonAdjacentSubset_def (I : Finset (Fin k)) :
    IsNonAdjacentSubset I ↔
      ∀ ⦃i j : Fin k⦄, i ∈ I → j ∈ I → i ≠ j → 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) :=
  Iff.rfl

/-- Natural-number separation form of `IsNonAdjacentSubset`: distinct elements $i, j \in I$ satisfy
$i + 2 \le j$ or $j + 2 \le i$. -/
theorem isNonAdjacentSubset_iff (I : Finset (Fin k)) :
    IsNonAdjacentSubset I ↔
      ∀ ⦃i j : Fin k⦄, i ∈ I → j ∈ I → i ≠ j → (i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ) := by
  constructor
  · intro hI i j hi hj hij
    have h := hI hi hj hij
    omega
  · intro hI i j hi hj hij
    have h := hI hi hj hij
    omega

/-- Decidability of `Equiv.Perm.IsNonAdjacentSubset`. -/
instance instDecidablePredIsNonAdjacentSubset : DecidablePred (IsNonAdjacentSubset (k := k)) :=
  fun I ↦
    decidable_of_iff
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 < Int.natAbs ((i : ℤ) - (j : ℤ)))
      ⟨fun h _ _ hi hj hij ↦ h _ hi _ hj hij, fun h _ hi _ hj hij ↦ h hi hj hij⟩

@[simp]
theorem isNonAdjacentSubset_empty : IsNonAdjacentSubset (∅ : Finset (Fin k)) := by
  intro _ _ hi
  exact (Finset.notMem_empty _ hi).elim

@[simp]
theorem isNonAdjacentSubset_singleton (i : Fin k) :
    IsNonAdjacentSubset ({i} : Finset (Fin k)) := by
  intro a b ha hb hab
  rw [Finset.mem_singleton] at ha hb
  exact (hab (ha.trans hb.symm)).elim

/-- Every subset of a non-adjacent index set is non-adjacent. -/
theorem IsNonAdjacentSubset.mono {I J : Finset (Fin k)} (hJ : IsNonAdjacentSubset J)
    (hIJ : I ⊆ J) : IsNonAdjacentSubset I :=
  fun _ _ hi hj hij ↦ hJ (hIJ hi) (hIJ hj) hij

/-- Removing an element from a non-adjacent index set preserves non-adjacency. -/
theorem IsNonAdjacentSubset.erase {I : Finset (Fin k)} (hI : IsNonAdjacentSubset I) (i : Fin k) :
    IsNonAdjacentSubset (I.erase i) :=
  hI.mono (Finset.erase_subset i I)

/-- Adjacent transpositions at indices separated by at least $2$ are disjoint permutations. -/
theorem disjoint_transposition {i j : Fin (m - 1)}
    (h : 1 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    Perm.Disjoint (transposition (n := m) i) (transposition (n := m) j) := by
  have hsep : (i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ) := by omega
  rw [transposition_eq_swap, transposition_eq_swap]
  exact Perm.disjoint_swap_swap (nodup_strand_strandSucc_strand_strandSucc hsep)

/-- Adjacent transpositions at indices separated by at least $2$ commute. -/
theorem commute_transposition {i j : Fin (m - 1)}
    (h : 1 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    Commute (transposition (n := m) i) (transposition (n := m) j) :=
  (disjoint_transposition h).commute

/-- Adjacent swaps `Equiv.swap i.castSucc i.succ` and `Equiv.swap j.castSucc j.succ` are disjoint
whenever $|i - j| > 1$. -/
theorem disjoint_swap_castSucc_succ {i j : Fin k}
    (h : 1 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    Perm.Disjoint (Equiv.swap i.castSucc i.succ) (Equiv.swap j.castSucc j.succ) := by
  simpa only [transposition_eq_swap_castSucc_succ] using
    disjoint_transposition (m := k + 1) h

/-- Adjacent swaps `Equiv.swap i.castSucc i.succ` and `Equiv.swap j.castSucc j.succ` commute
whenever $|i - j| > 1$. -/
theorem commute_swap_castSucc_succ {i j : Fin k}
    (h : 1 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    Commute (Equiv.swap i.castSucc i.succ) (Equiv.swap j.castSucc j.succ) :=
  (disjoint_swap_castSucc_succ h).commute

/-- The commuting product of adjacent transpositions indexed by a non-adjacent subset
$I \subseteq \mathrm{Fin}\,(m - 1)$, defined as
$\prod_{i \in I} s_i \in \mathrm{Perm}(\mathrm{Fin}\,m)$ via `Finset.noncommProd` and
`TauCeti.BraidGroup.transposition`. -/
def adjTranspositionProd (I : Finset (Fin (m - 1))) (hI : IsNonAdjacentSubset I) :
    Perm (Fin m) :=
  I.noncommProd (transposition (n := m)) fun _ hi _ hj hij ↦
    commute_transposition (hI hi hj hij)

theorem adjTranspositionProd_def (I : Finset (Fin (m - 1))) (hI : IsNonAdjacentSubset I) :
    adjTranspositionProd I hI =
      I.noncommProd (transposition (n := m)) fun _ hi _ hj hij ↦
        commute_transposition (hI hi hj hij) :=
  rfl

/-- On `Fin (k + 1)`, `adjTranspositionProd` coincides with the `Finset.noncommProd` of Mathlib's
adjacent swaps `Equiv.swap i.castSucc i.succ`. -/
theorem adjTranspositionProd_succ_eq_noncommProd_swap (I : Finset (Fin k))
    (hI : IsNonAdjacentSubset I) :
    adjTranspositionProd (m := k + 1) I hI =
      I.noncommProd (fun i : Fin k ↦ Equiv.swap i.castSucc i.succ)
        fun _ hi _ hj hij ↦ commute_swap_castSucc_succ (hI hi hj hij) := by
  rw [adjTranspositionProd_def]
  exact Finset.noncommProd_congr rfl (fun i _ ↦ transposition_eq_swap_castSucc_succ i) _

@[simp]
theorem adjTranspositionProd_empty (h : IsNonAdjacentSubset (∅ : Finset (Fin (m - 1)))) :
    adjTranspositionProd (∅ : Finset (Fin (m - 1))) h = 1 :=
  Finset.noncommProd_empty _ _

@[simp]
theorem adjTranspositionProd_singleton (i : Fin (m - 1))
    (h : IsNonAdjacentSubset ({i} : Finset (Fin (m - 1)))) :
    adjTranspositionProd ({i} : Finset (Fin (m - 1))) h = transposition (n := m) i :=
  Finset.noncommProd_singleton i _

private theorem adjTranspositionProd_eq_mul_erase {I : Finset (Fin (m - 1))}
    (hI : IsNonAdjacentSubset I) {i : Fin (m - 1)} (hi : i ∈ I) :
    adjTranspositionProd I hI =
      transposition (n := m) i * adjTranspositionProd (I.erase i) (hI.erase i) :=
  (Finset.mul_noncommProd_erase I hi (transposition (n := m)) _).symm

/-- Every index $x \in \mathrm{Fin}\,m$ not belonging to any adjacent pair $\{i, i + 1\}$ with
$i \in I$ is fixed by `adjTranspositionProd I hI`. -/
@[simp]
theorem adjTranspositionProd_apply_of_notMem {I : Finset (Fin (m - 1))}
    (hI : IsNonAdjacentSubset I) {x : Fin m}
    (hx : ∀ i ∈ I, x ≠ strand i ∧ x ≠ strandSucc i) :
    adjTranspositionProd I hI x = x := by
  rw [adjTranspositionProd_def]
  refine Finset.noncommProd_induction I (transposition (n := m)) _ (fun σ ↦ σ x = x)
    (fun σ τ hσ hτ ↦ by simp [hσ, hτ]) rfl fun i hi ↦ ?_
  rw [transposition_eq_swap]
  exact Equiv.swap_apply_of_ne_of_ne (hx i hi).1 (hx i hi).2

/-- For $i \in I$, `adjTranspositionProd I hI` sends the lower strand `strand i` to
`strandSucc i`. -/
@[simp]
theorem adjTranspositionProd_apply_strand_of_mem {I : Finset (Fin (m - 1))}
    (hI : IsNonAdjacentSubset I) {i : Fin (m - 1)} (hi : i ∈ I) :
    adjTranspositionProd I hI (strand i) = strandSucc i := by
  rw [adjTranspositionProd_eq_mul_erase hI hi, Perm.mul_apply]
  have hfix : adjTranspositionProd (I.erase i) (hI.erase i) (strand i) = strand i := by
    apply adjTranspositionProd_apply_of_notMem
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjI : j ∈ I := (Finset.mem_erase.mp hj).2
    have hsep := (isNonAdjacentSubset_iff I).mp hI hi hjI hne.symm
    constructor <;> intro heq <;>
      have hval := congrArg Fin.val heq <;>
      simp only [val_strand, val_strandSucc] at hval <;> omega
  rw [hfix, transposition_apply_strand]

/-- For $i \in I$, `adjTranspositionProd I hI` sends the upper strand `strandSucc i` to
`strand i`. -/
@[simp]
theorem adjTranspositionProd_apply_strandSucc_of_mem {I : Finset (Fin (m - 1))}
    (hI : IsNonAdjacentSubset I) {i : Fin (m - 1)} (hi : i ∈ I) :
    adjTranspositionProd I hI (strandSucc i) = strand i := by
  rw [adjTranspositionProd_eq_mul_erase hI hi, Perm.mul_apply]
  have hfix : adjTranspositionProd (I.erase i) (hI.erase i) (strandSucc i) = strandSucc i := by
    apply adjTranspositionProd_apply_of_notMem
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjI : j ∈ I := (Finset.mem_erase.mp hj).2
    have hsep := (isNonAdjacentSubset_iff I).mp hI hi hjI hne.symm
    constructor <;> intro heq <;>
      have hval := congrArg Fin.val heq <;>
      simp only [val_strand, val_strandSucc] at hval <;> omega
  rw [hfix, transposition_apply_strandSucc]

/-- An index $i \in \mathrm{Fin}\,(m - 1)$ belongs to a non-adjacent subset $I$ if and only if
`adjTranspositionProd I hI` sends `strand i` to `strandSucc i`. -/
theorem mem_iff_adjTranspositionProd_apply_strand_eq_strandSucc {I : Finset (Fin (m - 1))}
    (hI : IsNonAdjacentSubset I) (i : Fin (m - 1)) :
    i ∈ I ↔ adjTranspositionProd I hI (strand i) = strandSucc i := by
  constructor
  · exact adjTranspositionProd_apply_strand_of_mem hI
  · intro heq
    by_contra hi
    by_cases hex : ∃ j ∈ I, strand i = strandSucc j
    · obtain ⟨j, hj, hstrand⟩ := hex
      rw [hstrand, adjTranspositionProd_apply_strandSucc_of_mem hI hj] at heq
      have h1 := congrArg Fin.val hstrand
      have h2 := congrArg Fin.val heq
      simp only [val_strand, val_strandSucc] at h1 h2
      omega
    · have hnot : ∀ j ∈ I, strand i ≠ strand j ∧ strand i ≠ strandSucc j := by
        intro j hj
        refine ⟨fun h ↦ hi ?_, fun h ↦ hex ⟨j, hj, h⟩⟩
        have hval := congrArg Fin.val h
        simp only [val_strand] at hval
        exact (Fin.ext hval : i = j) ▸ hj
      rw [adjTranspositionProd_apply_of_notMem hI hnot] at heq
      exact strand_ne_strandSucc i heq

private theorem strand_succ_eq_castSucc (i : Fin k) :
    strand (n := k + 1) i = i.castSucc :=
  Fin.ext (by simp)

private theorem strandSucc_succ_eq_succ (i : Fin k) :
    strandSucc (n := k + 1) i = i.succ :=
  Fin.ext (by simp)

/-- On `Fin (k + 1)`, `adjTranspositionProd I hI` maps `i.castSucc` to `i.succ` for every
$i \in I$. -/
@[simp]
theorem adjTranspositionProd_apply_castSucc_of_mem {I : Finset (Fin k)}
    (hI : IsNonAdjacentSubset I) {i : Fin k} (hi : i ∈ I) :
    adjTranspositionProd (m := k + 1) I hI i.castSucc = i.succ := by
  rw [← strand_succ_eq_castSucc, ← strandSucc_succ_eq_succ]
  exact adjTranspositionProd_apply_strand_of_mem (m := k + 1) hI hi

/-- On `Fin (k + 1)`, `adjTranspositionProd I hI` maps `i.succ` to `i.castSucc` for every
$i \in I$. -/
@[simp]
theorem adjTranspositionProd_apply_succ_of_mem {I : Finset (Fin k)}
    (hI : IsNonAdjacentSubset I) {i : Fin k} (hi : i ∈ I) :
    adjTranspositionProd (m := k + 1) I hI i.succ = i.castSucc := by
  rw [← strand_succ_eq_castSucc, ← strandSucc_succ_eq_succ]
  exact adjTranspositionProd_apply_strandSucc_of_mem (m := k + 1) hI hi

/-- On `Fin (k + 1)`, `adjTranspositionProd I hI` fixes every index $x$ outside
$\{i.\mathrm{castSucc}, i.\mathrm{succ} \mid i \in I\}$. -/
@[simp]
theorem adjTranspositionProd_succ_apply_of_notMem {I : Finset (Fin k)}
    (hI : IsNonAdjacentSubset I) {x : Fin (k + 1)}
    (hx : ∀ i ∈ I, x ≠ i.castSucc ∧ x ≠ i.succ) :
    adjTranspositionProd (m := k + 1) I hI x = x := by
  apply adjTranspositionProd_apply_of_notMem (m := k + 1) hI
  intro i hi
  rw [strand_succ_eq_castSucc, strandSucc_succ_eq_succ]
  exact hx i hi

/-- On `Fin (k + 1)`, $i \in I$ if and only if `adjTranspositionProd I hI i.castSucc = i.succ`. -/
theorem mem_iff_adjTranspositionProd_apply_castSucc_eq_succ {I : Finset (Fin k)}
    (hI : IsNonAdjacentSubset I) (i : Fin k) :
    i ∈ I ↔ adjTranspositionProd (m := k + 1) I hI i.castSucc = i.succ := by
  rw [← strand_succ_eq_castSucc, ← strandSucc_succ_eq_succ]
  exact mem_iff_adjTranspositionProd_apply_strand_eq_strandSucc (m := k + 1) hI i

/-- Every product of non-adjacent adjacent transpositions is a bandwidth-one permutation. -/
@[simp]
theorem isBandwidthOne_adjTranspositionProd (I : Finset (Fin (m - 1)))
    (hI : IsNonAdjacentSubset I) :
    (adjTranspositionProd I hI).IsBandwidthOne := by
  rw [isBandwidthOne_iff]
  intro x
  by_cases h1 : ∃ i ∈ I, x = strand i
  · obtain ⟨i, hi, rfl⟩ := h1
    rw [adjTranspositionProd_apply_strand_of_mem hI hi]
    simp only [val_strand, val_strandSucc]
    omega
  · by_cases h2 : ∃ i ∈ I, x = strandSucc i
    · obtain ⟨i, hi, rfl⟩ := h2
      rw [adjTranspositionProd_apply_strandSucc_of_mem hI hi]
      simp only [val_strand, val_strandSucc]
      omega
    · have hnot : ∀ i ∈ I, x ≠ strand i ∧ x ≠ strandSucc i :=
        fun i hi ↦ ⟨fun h ↦ h1 ⟨i, hi, h⟩, fun h ↦ h2 ⟨i, hi, h⟩⟩
      rw [adjTranspositionProd_apply_of_notMem hI hnot]
      omega

/-- The map $I \mapsto \prod_{i \in I} s_i$ is injective on non-adjacent subsets of
`Fin (m - 1)`. -/
theorem adjTranspositionProd_injective {I₁ I₂ : Finset (Fin (m - 1))}
    (h₁ : IsNonAdjacentSubset I₁) (h₂ : IsNonAdjacentSubset I₂)
    (heq : adjTranspositionProd I₁ h₁ = adjTranspositionProd I₂ h₂) :
    I₁ = I₂ := by
  ext i
  rw [mem_iff_adjTranspositionProd_apply_strand_eq_strandSucc h₁,
    mem_iff_adjTranspositionProd_apply_strand_eq_strandSucc h₂, heq]

/-- The sign of a non-adjacent adjacent-transposition product is $(-1)^{|I|}$. -/
@[simp]
theorem sign_adjTranspositionProd (I : Finset (Fin (m - 1))) (hI : IsNonAdjacentSubset I) :
    Perm.sign (adjTranspositionProd I hI) = (-1 : ℤˣ) ^ I.card := by
  rw [adjTranspositionProd_def]
  have hmap := Finset.map_noncommProd I (transposition (n := m))
    (fun _ hi _ hj hij ↦ commute_transposition (hI hi hj hij)) (Perm.sign (α := Fin m))
  rw [hmap]
  refine Finset.noncommProd_eq_pow_card I _ _ (-1 : ℤˣ) fun i _ ↦ ?_
  rw [transposition_eq_swap, Perm.sign_swap (strand_ne_strandSucc i)]

/-- The type-$A_{m-1}$ Coxeter length of `adjTranspositionProd I hI` equals $|I|$. -/
@[simp]
theorem permCoxeterSystem_length_adjTranspositionProd (I : Finset (Fin (m - 1)))
    (hI : IsNonAdjacentSubset I) :
    (permCoxeterSystem m).length (adjTranspositionProd I hI) = I.card := by
  rw [permCoxeterSystem_length_eq_card_inversion]
  set σ := adjTranspositionProd I hI
  have hσ : σ.IsBandwidthOne := isBandwidthOne_adjTranspositionProd I hI
  let f : Fin (m - 1) ↪ Fin m × Fin m :=
    ⟨fun i ↦ (strand i, strandSucc i), fun i j hij ↦ by
      have hval := congrArg (fun p : Fin m × Fin m ↦ (p.1 : ℕ)) hij
      simp only [val_strand] at hval
      exact Fin.ext hval⟩
  have hset : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) =
      I.map f := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hxy, hσyx⟩
      have h1 : (σ x : ℕ) ≤ (x : ℕ) + 1 := hσ.val_le_succ x
      have h2 : (y : ℕ) ≤ (σ y : ℕ) + 1 := hσ.le_val_succ y
      have hxy' : (x : ℕ) < (y : ℕ) := hxy
      have hσyx' : (σ y : ℕ) < (σ x : ℕ) := hσyx
      have hy_eq : (y : ℕ) = (x : ℕ) + 1 := by omega
      have hσx_eq : (σ x : ℕ) = (x : ℕ) + 1 := by omega
      refine ⟨⟨x.val, by omega⟩, ?_, ?_⟩
      · rw [mem_iff_adjTranspositionProd_apply_strand_eq_strandSucc hI]
        have hst : strand (n := m) ⟨x.val, by omega⟩ = x := Fin.ext (by simp)
        exact Fin.ext (by simpa [σ, hst] using hσx_eq)
      · change (strand (n := m) ⟨x.val, by omega⟩, strandSucc (n := m) ⟨x.val, by omega⟩) = (x, y)
        exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp [hy_eq]))
    · rintro ⟨i, hi, hfi⟩
      have hx : strand i = x := congrArg Prod.fst hfi
      have hy : strandSucc i = y := congrArg Prod.snd hfi
      subst hx; subst hy
      refine ⟨Fin.lt_def.mpr (by simp), ?_⟩
      simp only [σ, adjTranspositionProd_apply_strand_of_mem hI hi,
        adjTranspositionProd_apply_strandSucc_of_mem hI hi, Fin.lt_def, val_strand, val_strandSucc]
      omega
  rw [hset, Finset.card_map]

end NonAdjacentSubsets

/-! ### Section 3: Complete Characterization and Canonical Bijection -/

section Characterization

variable {m : ℕ}

/-- The set of adjacent-transposition indices $i \in \mathrm{Fin}\,(m - 1)$ at which a permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,m)$ sends $i$ to $i + 1$. -/
def bandwidthOneSupport (σ : Perm (Fin m)) : Finset (Fin (m - 1)) :=
  Finset.univ.filter fun i : Fin (m - 1) ↦ σ (strand i) = strandSucc i

theorem bandwidthOneSupport_def (σ : Perm (Fin m)) :
    bandwidthOneSupport σ =
      Finset.univ.filter fun i : Fin (m - 1) ↦ σ (strand i) = strandSucc i :=
  rfl

@[simp]
theorem mem_bandwidthOneSupport {σ : Perm (Fin m)} {i : Fin (m - 1)} :
    i ∈ bandwidthOneSupport σ ↔ σ (strand i) = strandSucc i := by
  simp [bandwidthOneSupport]

/-- For a bandwidth-one permutation $\sigma$, the index set `bandwidthOneSupport σ` is
non-adjacent. -/
theorem isNonAdjacentSubset_bandwidthOneSupport {σ : Perm (Fin m)} (hσ : σ.IsBandwidthOne) :
    IsNonAdjacentSubset (bandwidthOneSupport σ) := by
  rw [isNonAdjacentSubset_iff]
  intro i j hi hj hij
  rw [mem_bandwidthOneSupport] at hi hj
  by_contra hnot
  have hval_ne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  rcases (by omega : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) with h | h
  · have hst : strand j = strandSucc i := strand_eq_strandSucc_of_succ h
    have hinv : σ (strand j) = strand i := by
      rw [hst, ← hi, hσ.involutive]
    have hcontr := hinv.symm.trans hj
    have hval := congrArg Fin.val hcontr
    simp only [val_strand, val_strandSucc] at hval
    omega
  · have hst : strand i = strandSucc j := strand_eq_strandSucc_of_succ h
    have hinv : σ (strand i) = strand j := by
      rw [hst, ← hj, hσ.involutive]
    have hcontr := hinv.symm.trans hi
    have hval := congrArg Fin.val hcontr
    simp only [val_strand, val_strandSucc] at hval
    omega

/-- Reconstructing a bandwidth-one permutation $\sigma$ from `bandwidthOneSupport σ` recovers
$\sigma$. -/
theorem adjTranspositionProd_bandwidthOneSupport {σ : Perm (Fin m)} (hσ : σ.IsBandwidthOne) :
    adjTranspositionProd (bandwidthOneSupport σ) (isNonAdjacentSubset_bandwidthOneSupport hσ) =
      σ := by
  refine Equiv.ext fun x ↦ ?_
  have h1 : (σ x : ℕ) ≤ (x : ℕ) + 1 := hσ.val_le_succ x
  have h2 : (x : ℕ) ≤ (σ x : ℕ) + 1 := hσ.le_val_succ x
  by_cases hup : (σ x : ℕ) = (x : ℕ) + 1
  · let i : Fin (m - 1) := ⟨x.val, by omega⟩
    have hxi : strand i = x := Fin.ext (by simp [i])
    have hσxi : strandSucc i = σ x := Fin.ext (by simp [i, hup])
    have hi : i ∈ bandwidthOneSupport σ := by
      rw [mem_bandwidthOneSupport, hxi, hσxi]
    rw [← hxi, adjTranspositionProd_apply_strand_of_mem _ hi, hσxi, hxi]
  · by_cases hdown : (σ x : ℕ) + 1 = (x : ℕ)
    · let i : Fin (m - 1) := ⟨(σ x).val, by omega⟩
      have hσxi : strand i = σ x := Fin.ext (by simp [i])
      have hxi : strandSucc i = x := Fin.ext (by simp [i, hdown])
      have hi : i ∈ bandwidthOneSupport σ := by
        rw [mem_bandwidthOneSupport, hσxi, hσ.involutive, hxi]
      rw [← hxi, adjTranspositionProd_apply_strandSucc_of_mem _ hi, hσxi, hxi]
    · have hfix : σ x = x := Fin.ext (by omega)
      have hnot : ∀ i ∈ bandwidthOneSupport σ, x ≠ strand i ∧ x ≠ strandSucc i := by
        intro i hi
        rw [mem_bandwidthOneSupport] at hi
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · rw [hx] at hfix
          exact strand_ne_strandSucc i (hfix.symm.trans hi)
        · have hinv : σ (strandSucc i) = strand i := by
            rw [← hi, hσ.involutive]
          rw [hx] at hfix
          exact (strand_ne_strandSucc i).symm (hfix.symm.trans hinv)
      rw [adjTranspositionProd_apply_of_notMem _ hnot, hfix]

@[simp]
theorem bandwidthOneSupport_adjTranspositionProd (I : Finset (Fin (m - 1)))
    (hI : IsNonAdjacentSubset I) :
    bandwidthOneSupport (adjTranspositionProd I hI) = I := by
  ext i
  rw [mem_bandwidthOneSupport, ← mem_iff_adjTranspositionProd_apply_strand_eq_strandSucc hI]

/-- **Characterization of bandwidth-one permutations**: a permutation on `Fin m` has bandwidth one
if and only if it is the product of adjacent transpositions over a non-adjacent subset of
`Fin (m - 1)`. -/
theorem isBandwidthOne_iff_exists_nonAdjacentSubset (σ : Perm (Fin m)) :
    σ.IsBandwidthOne ↔
      ∃ (I : Finset (Fin (m - 1))) (hI : IsNonAdjacentSubset I),
        σ = adjTranspositionProd I hI := by
  constructor
  · intro hσ
    exact ⟨bandwidthOneSupport σ, isNonAdjacentSubset_bandwidthOneSupport hσ,
      (adjTranspositionProd_bandwidthOneSupport hσ).symm⟩
  · rintro ⟨I, hI, rfl⟩
    exact isBandwidthOne_adjTranspositionProd I hI

/-- The canonical bijection between bandwidth-one permutations on `Fin m` and non-adjacent
subsets of `Fin (m - 1)`. -/
def isBandwidthOneEquiv (m : ℕ) :
    {σ : Perm (Fin m) // σ.IsBandwidthOne} ≃
      {I : Finset (Fin (m - 1)) // IsNonAdjacentSubset I} where
  toFun σ := ⟨bandwidthOneSupport σ.val, isNonAdjacentSubset_bandwidthOneSupport σ.property⟩
  invFun I := ⟨adjTranspositionProd I.val I.property,
    isBandwidthOne_adjTranspositionProd I.val I.property⟩
  left_inv σ := Subtype.ext (adjTranspositionProd_bandwidthOneSupport σ.property)
  right_inv I := Subtype.ext (bandwidthOneSupport_adjTranspositionProd I.val I.property)

@[simp]
theorem isBandwidthOneEquiv_apply (σ : {σ : Perm (Fin m) // σ.IsBandwidthOne}) :
    (isBandwidthOneEquiv m σ).val = bandwidthOneSupport σ.val :=
  rfl

@[simp]
theorem isBandwidthOneEquiv_symm_apply
    (I : {I : Finset (Fin (m - 1)) // IsNonAdjacentSubset I}) :
    ((isBandwidthOneEquiv m).symm I).val = adjTranspositionProd I.val I.property :=
  rfl

end Characterization

/-! ### Section 4: Fibonacci Enumeration and Pinned Endpoints -/

section FibonacciEnumeration

private def nonAdjFinset (k : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter (IsNonAdjacentSubset (k := k))

private theorem mem_nonAdjFinset {k : ℕ} {I : Finset (Fin k)} :
    I ∈ nonAdjFinset k ↔ IsNonAdjacentSubset I := by
  simp [nonAdjFinset]

private theorem card_nonAdjFinset_step (k : ℕ) :
    (nonAdjFinset (k + 2)).card = (nonAdjFinset (k + 1)).card + (nonAdjFinset k).card := by
  let S := nonAdjFinset (k + 2)
  let top : Fin (k + 2) := Fin.last (k + 1)
  have hsplit : S.card = (S.filter (fun I ↦ top ∉ I)).card + (S.filter (fun I ↦ top ∈ I)).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun I ↦ top ∈ I)).symm.trans
      (add_comm _ _)
  -- Bijection between `S.filter (top ∉ ·)` and `nonAdjFinset (k + 1)`
  have hcard0 : (S.filter (fun I ↦ top ∉ I)).card = (nonAdjFinset (k + 1)).card := by
    refine Finset.card_bij
      (fun I _ ↦ I.preimage Fin.castSucc (Fin.castSucc_injective (k + 1)).injOn) ?_ ?_ ?_
    · intro I hI
      rw [Finset.mem_filter, mem_nonAdjFinset] at hI
      rw [mem_nonAdjFinset]
      intro a b ha hb hab
      rw [Finset.mem_preimage] at ha hb
      have hne : a.castSucc ≠ b.castSucc := fun h ↦ hab (Fin.castSucc_injective _ h)
      simpa using hI.1 ha hb hne
    · intro I₁ hI₁ I₂ hI₂ heq
      rw [Finset.mem_filter] at hI₁ hI₂
      ext x
      refine Fin.lastCases ?_ (fun y ↦ ?_) x
      · exact iff_of_false hI₁.2 hI₂.2
      · have h := Finset.ext_iff.mp heq y
        simpa only [Finset.mem_preimage] using h
    · intro J hJ
      rw [mem_nonAdjFinset] at hJ
      refine ⟨J.map Fin.castSuccEmb, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_nonAdjFinset]
        refine ⟨fun a b ha hb hab ↦ ?_, ?_⟩
        · rw [Finset.mem_map] at ha hb
          obtain ⟨a', ha', rfl⟩ := ha
          obtain ⟨b', hb', rfl⟩ := hb
          have hne : a' ≠ b' := fun h ↦ hab (congrArg Fin.castSuccEmb h)
          simpa using hJ ha' hb' hne
        · simp only [Finset.mem_map, Fin.castSuccEmb_apply, top, not_exists, not_and]
          intro a _
          exact Fin.castSucc_ne_last a
      · ext y
        simp only [Finset.mem_preimage, Finset.mem_map, Fin.castSuccEmb_apply,
          Fin.castSucc_inj, exists_eq_right]
  -- Bijection between `S.filter (top ∈ ·)` and `nonAdjFinset k`
  let emb : Fin k ↪ Fin (k + 2) := Fin.castSuccEmb.trans Fin.castSuccEmb
  have hcard1 : (S.filter (fun I ↦ top ∈ I)).card = (nonAdjFinset k).card := by
    refine Finset.card_bij (fun I _ ↦ I.preimage emb emb.injective.injOn) ?_ ?_ ?_
    · intro I hI
      rw [Finset.mem_filter, mem_nonAdjFinset] at hI
      rw [mem_nonAdjFinset]
      intro a b ha hb hab
      rw [Finset.mem_preimage] at ha hb
      have hne : emb a ≠ emb b := fun h ↦ hab (emb.injective h)
      simpa [emb] using hI.1 ha hb hne
    · intro I₁ hI₁ I₂ hI₂ heq
      rw [Finset.mem_filter, mem_nonAdjFinset] at hI₁ hI₂
      ext x
      by_cases hx_top : x = top
      · subst hx_top
        exact iff_of_true hI₁.2 hI₂.2
      · by_cases hx_pen : (x : ℕ) = k
        · have hnot₁ : x ∉ I₁ := fun hx ↦ by
            have h := hI₁.1 hx hI₁.2 hx_top
            simp only [top, Fin.val_last] at h
            omega
          have hnot₂ : x ∉ I₂ := fun hx ↦ by
            have h := hI₂.1 hx hI₂.2 hx_top
            simp only [top, Fin.val_last] at h
            omega
          exact iff_of_false hnot₁ hnot₂
        · have hx_lt : (x : ℕ) < k := by
            have hne_val : (x : ℕ) ≠ k + 1 := fun h ↦ hx_top (Fin.ext (by simpa [top] using h))
            omega
          let y : Fin k := ⟨x.val, hx_lt⟩
          have hy : emb y = x := Fin.ext (by simp [emb, y])
          have h := Finset.ext_iff.mp heq y
          simpa only [Finset.mem_preimage, hy] using h
    · intro J hJ
      rw [mem_nonAdjFinset] at hJ
      refine ⟨insert top (J.map emb), ?_, ?_⟩
      · rw [Finset.mem_filter, mem_nonAdjFinset]
        refine ⟨?_, Finset.mem_insert_self _ _⟩
        intro a b ha hb hab
        rw [Finset.mem_insert, Finset.mem_map] at ha hb
        rcases ha with rfl | ⟨a', ha', rfl⟩ <;> rcases hb with rfl | ⟨b', hb', rfl⟩
        · exact (hab rfl).elim
        · simp only [top, Fin.val_last, emb, Function.Embedding.trans_apply,
            Fin.castSuccEmb_apply, Fin.val_castSucc]
          omega
        · simp only [top, Fin.val_last, emb, Function.Embedding.trans_apply,
            Fin.castSuccEmb_apply, Fin.val_castSucc]
          omega
        · have hne : a' ≠ b' := fun h ↦ hab (congrArg emb h)
          simpa [emb] using hJ ha' hb' hne
      · ext y
        simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map, emb.injective.eq_iff,
          exists_eq_right]
        have hne : emb y ≠ top := by
          intro h
          have hv := congrArg Fin.val h
          simp only [emb, Function.Embedding.trans_apply, Fin.castSuccEmb_apply,
            Fin.val_castSucc, top, Fin.val_last] at hv
          omega
        exact or_iff_right hne
  rw [hsplit, hcard0, hcard1]

/-- The number of non-adjacent subsets of `Fin k` is the Fibonacci number `Nat.fib (k + 2)`. -/
theorem card_filter_isNonAdjacentSubset (k : ℕ) :
    (Finset.univ.filter (IsNonAdjacentSubset (k := k))).card = Nat.fib (k + 2) := by
  change (nonAdjFinset k).card = Nat.fib (k + 2)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      have : nonAdjFinset 0 = {∅} := by decide
      rw [this]
      rfl
    | 1 =>
      have : nonAdjFinset 1 = {∅, {0}} := by decide
      rw [this]
      rfl
    | k + 2 =>
      rw [card_nonAdjFinset_step, ih (k + 1) (by omega), ih k (by omega),
        add_comm, ← Nat.fib_add_two]

/-- On `Fin 0`, there is a unique bandwidth-one permutation (the empty permutation). -/
theorem card_filter_isBandwidthOne_zero :
    (Finset.univ.filter (IsBandwidthOne (m := 0))).card = 1 := by
  decide

/-- The number of bandwidth-one permutations on `Fin m` is the Fibonacci number
`Nat.fib (m + 1)`. -/
theorem card_filter_isBandwidthOne (m : ℕ) :
    (Finset.univ.filter (IsBandwidthOne (m := m))).card = Nat.fib (m + 1) := by
  cases m with
  | zero =>
    rw [card_filter_isBandwidthOne_zero]
    rfl
  | succ k =>
    have hcard :
        (Finset.univ.filter (IsBandwidthOne (m := k + 1))).card =
          (Finset.univ.filter (IsNonAdjacentSubset (k := k))).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (isBandwidthOneEquiv (k + 1))
    rw [hcard, card_filter_isNonAdjacentSubset]

/-- Pinned-endpoint characterization: for $m \ge 2$, a bandwidth-one permutation $\sigma$ on
`Fin m` satisfies $\sigma(0) = 1$ and $\sigma(m - 1) = m - 2$ if and only if its support
`bandwidthOneSupport σ` contains both $0$ and $m - 2$. -/
def isBandwidthOnePinnedEquiv {m : ℕ} (hm : 2 ≤ m) :
    {σ : Perm (Fin m) // σ.IsBandwidthOne ∧
        σ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
        σ ⟨m - 1, by omega⟩ = ⟨m - 2, by omega⟩} ≃
      {I : Finset (Fin (m - 1)) // IsNonAdjacentSubset I ∧
        ⟨0, by omega⟩ ∈ I ∧ ⟨m - 2, by omega⟩ ∈ I} where
  toFun σ :=
    ⟨bandwidthOneSupport σ.val, isNonAdjacentSubset_bandwidthOneSupport σ.property.1,
      by
        rw [mem_bandwidthOneSupport]
        have hst : strand (n := m) ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp)
        have hst' : strandSucc (n := m) ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp)
        rw [hst, hst']
        exact σ.property.2.1,
      by
        rw [mem_bandwidthOneSupport]
        have hst : strand (n := m) ⟨m - 2, by omega⟩ = ⟨m - 2, by omega⟩ := Fin.ext (by simp)
        have hst' : strandSucc (n := m) ⟨m - 2, by omega⟩ = ⟨m - 1, by omega⟩ :=
          Fin.ext (by simp only [val_strandSucc]; omega)
        rw [hst, hst']
        calc σ.val ⟨m - 2, by omega⟩ = σ.val (σ.val ⟨m - 1, by omega⟩) :=
              congrArg σ.val σ.property.2.2.symm
          _ = ⟨m - 1, by omega⟩ := σ.property.1.involutive _⟩
  invFun I :=
    ⟨adjTranspositionProd I.val I.property.1,
      isBandwidthOne_adjTranspositionProd I.val I.property.1,
      by
        have hst : (⟨0, by omega⟩ : Fin m) = strand ⟨0, by omega⟩ := Fin.ext (by simp)
        have hst' : (⟨1, by omega⟩ : Fin m) = strandSucc ⟨0, by omega⟩ := Fin.ext (by simp)
        rw [hst, hst']
        exact adjTranspositionProd_apply_strand_of_mem I.property.1 I.property.2.1,
      by
        have hst : (⟨m - 2, by omega⟩ : Fin m) = strand ⟨m - 2, by omega⟩ := Fin.ext (by simp)
        have hst' : (⟨m - 1, by omega⟩ : Fin m) = strandSucc ⟨m - 2, by omega⟩ :=
          Fin.ext (by simp only [val_strandSucc]; omega)
        rw [hst, hst']
        exact adjTranspositionProd_apply_strandSucc_of_mem I.property.1 I.property.2.2⟩
  left_inv σ :=
    Subtype.ext (by dsimp only; exact adjTranspositionProd_bandwidthOneSupport σ.property.1)
  right_inv I := Subtype.ext (by
    dsimp only
    exact bandwidthOneSupport_adjTranspositionProd I.val I.property.1)

@[simp]
theorem isBandwidthOnePinnedEquiv_apply {m : ℕ} (hm : 2 ≤ m)
    (σ : {σ : Perm (Fin m) // σ.IsBandwidthOne ∧
      σ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
      σ ⟨m - 1, by omega⟩ = ⟨m - 2, by omega⟩}) :
    (isBandwidthOnePinnedEquiv hm σ).val = bandwidthOneSupport σ.val :=
  rfl

@[simp]
theorem isBandwidthOnePinnedEquiv_symm_apply {m : ℕ} (hm : 2 ≤ m)
    (I : {I : Finset (Fin (m - 1)) // IsNonAdjacentSubset I ∧
      ⟨0, by omega⟩ ∈ I ∧ ⟨m - 2, by omega⟩ ∈ I}) :
    ((isBandwidthOnePinnedEquiv hm).symm I).val = adjTranspositionProd I.val I.property.1 :=
  rfl

/-- For $m \ge 4$, non-adjacent subsets of `Fin (m - 1)` containing both $0$ and $m - 2$ biject
with arbitrary non-adjacent subsets of `Fin (m - 5)` by shifting interior indices by $+2$. -/
def pinnedNonAdjacentEquiv {m : ℕ} (hm : 4 ≤ m) :
    {I : Finset (Fin (m - 1)) // IsNonAdjacentSubset I ∧
        ⟨0, by omega⟩ ∈ I ∧ ⟨m - 2, by omega⟩ ∈ I} ≃
      {J : Finset (Fin (m - 5)) // IsNonAdjacentSubset J} :=
  let emb : Fin (m - 5) ↪ Fin (m - 1) :=
    ⟨fun j ↦ ⟨j.val + 2, by omega⟩, fun a b h ↦ Fin.ext (by
      have hv : a.val + 2 = b.val + 2 := congrArg Fin.val h
      omega)⟩
  { toFun := fun I ↦
      ⟨Finset.univ.filter fun j : Fin (m - 5) ↦ emb j ∈ I.val, by
        intro a b ha hb hab
        rw [Finset.mem_filter] at ha hb
        have hne : emb a ≠ emb b := fun h ↦ hab (emb.injective h)
        have h := I.property.1 ha.2 hb.2 hne
        have hval : ∀ j : Fin (m - 5), (emb j : ℕ) = j.val + 2 := fun _ ↦ rfl
        rw [hval, hval] at h
        omega⟩
    invFun := fun J ↦
      ⟨insert ⟨0, by omega⟩ (insert ⟨m - 2, by omega⟩ (J.val.map emb)), by
        have hval : ∀ j : Fin (m - 5), (emb j : ℕ) = j.val + 2 := fun _ ↦ rfl
        intro a b ha hb hab
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_map] at ha hb
        rcases ha with rfl | rfl | ⟨a', ha', rfl⟩ <;>
          rcases hb with rfl | rfl | ⟨b', hb', rfl⟩
        · exact (hab rfl).elim
        · dsimp only; omega
        · rw [hval]; dsimp only; omega
        · dsimp only; omega
        · exact (hab rfl).elim
        · rw [hval]; dsimp only; omega
        · rw [hval]; dsimp only; omega
        · rw [hval]; dsimp only; omega
        · have hne : a' ≠ b' := fun h ↦ hab (congrArg emb h)
          have h := J.property ha' hb' hne
          rw [hval, hval]
          omega,
        Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    left_inv := fun I ↦ by
      have hval : ∀ j : Fin (m - 5), (emb j : ℕ) = j.val + 2 := fun _ ↦ rfl
      apply Subtype.ext
      ext x
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
        · exact I.property.2.1
        · exact I.property.2.2
        · exact hj
      · intro hx
        by_cases hx0 : x = ⟨0, by omega⟩
        · exact .inl hx0
        · by_cases hxm : x = ⟨m - 2, by omega⟩
          · exact .inr (.inl hxm)
          · right; right
            have h1 := I.property.1 hx I.property.2.1 hx0
            have h2 := I.property.1 hx I.property.2.2 hxm
            dsimp only at h1 h2
            have hlt : (x : ℕ) - 2 < m - 5 := by omega
            have heq : emb ⟨(x : ℕ) - 2, hlt⟩ = x :=
              Fin.ext (by rw [hval]; dsimp only; omega)
            exact ⟨⟨(x : ℕ) - 2, hlt⟩, by rwa [heq], heq⟩
    right_inv := fun J ↦ by
      have hval : ∀ j : Fin (m - 5), (emb j : ℕ) = j.val + 2 := fun _ ↦ rfl
      apply Subtype.ext
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        emb.injective.eq_iff, exists_eq_right]
      have hne0 : emb j ≠ ⟨0, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        rw [hval] at hv
        dsimp only at hv
        omega
      have hnem : emb j ≠ ⟨m - 2, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        rw [hval] at hv
        dsimp only at hv
        omega
      exact (or_iff_right hne0).trans (or_iff_right hnem) }

@[simp]
theorem mem_pinnedNonAdjacentEquiv_apply {m : ℕ} (hm : 4 ≤ m)
    (I : {I : Finset (Fin (m - 1)) // IsNonAdjacentSubset I ∧
      ⟨0, by omega⟩ ∈ I ∧ ⟨m - 2, by omega⟩ ∈ I}) (j : Fin (m - 5)) :
    j ∈ (pinnedNonAdjacentEquiv hm I).val ↔ ⟨j.val + 2, by omega⟩ ∈ I.val := by
  simp only [pinnedNonAdjacentEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

@[simp]
theorem mem_pinnedNonAdjacentEquiv_symm_apply {m : ℕ} (hm : 4 ≤ m)
    (J : {J : Finset (Fin (m - 5)) // IsNonAdjacentSubset J}) (x : Fin (m - 1)) :
    x ∈ ((pinnedNonAdjacentEquiv hm).symm J).val ↔
      x = ⟨0, by omega⟩ ∨ x = ⟨m - 2, by omega⟩ ∨
        ∃ j ∈ J.val, (⟨j.val + 2, by omega⟩ : Fin (m - 1)) = x := by
  simp only [pinnedNonAdjacentEquiv, Equiv.coe_fn_symm_mk, Finset.mem_insert, Finset.mem_map]
  rfl

/-- For $m \ge 4$, the number of bandwidth-one permutations on `Fin m` satisfying
$\sigma(0) = 1$ and $\sigma(m - 1) = m - 2$ is `Nat.fib (m - 3)`. -/
theorem card_filter_isBandwidthOne_pinned {m : ℕ} (hm : 4 ≤ m) :
    (Finset.univ.filter fun σ : Perm (Fin m) ↦
      σ.IsBandwidthOne ∧
      σ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
      σ ⟨m - 1, by omega⟩ = ⟨m - 2, by omega⟩).card = Nat.fib (m - 3) := by
  have hcard :
      (Finset.univ.filter fun σ : Perm (Fin m) ↦
        σ.IsBandwidthOne ∧
        σ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
        σ ⟨m - 1, by omega⟩ = ⟨m - 2, by omega⟩).card =
        (Finset.univ.filter (IsNonAdjacentSubset (k := m - 5))).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr
      ((isBandwidthOnePinnedEquiv (by omega)).trans (pinnedNonAdjacentEquiv hm))
  rw [hcard, card_filter_isNonAdjacentSubset]
  by_cases hm4 : m = 4
  · subst hm4; rfl
  · congr 1
    omega

end FibonacciEnumeration

/-! ### Section 5: Concrete Witnesses on `Fin 3`, `Fin 4`, `Fin 5`, and `Fin 6` -/

section Witnesses

/-- On `Fin 3`, the adjacent swap `(0 1)` has bandwidth one. -/
theorem isBandwidthOne_swap_zero_one_fin_three :
    (Equiv.swap (0 : Fin 3) 1).IsBandwidthOne := by
  decide

/-- On `Fin 3`, the non-adjacent swap `(0 2)` does not have bandwidth one. -/
theorem not_isBandwidthOne_swap_zero_two_fin_three :
    ¬ (Equiv.swap (0 : Fin 3) 2).IsBandwidthOne := by
  decide

/-- On `Fin 3`, the $3$-cycle `finRotate 3` does not have bandwidth one. -/
theorem not_isBandwidthOne_finRotate_three :
    ¬ (finRotate 3).IsBandwidthOne := by
  decide

/-- On `Fin 2`, the singleton `{0}` is non-adjacent. -/
theorem isNonAdjacentSubset_singleton_fin_two :
    IsNonAdjacentSubset ({0} : Finset (Fin 2)) :=
  isNonAdjacentSubset_singleton 0

/-- On `Fin 2`, the adjacent pair `{0, 1}` is not a non-adjacent subset. -/
theorem not_isNonAdjacentSubset_pair_fin_two :
    ¬ IsNonAdjacentSubset ({0, 1} : Finset (Fin 2)) := by
  decide

/-- On `Fin 4`, `(0 1)(2 3)` is a pinned bandwidth-one permutation. -/
theorem isBandwidthOne_witness_fin_four :
    (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3).IsBandwidthOne ∧
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) ⟨3, by omega⟩ = ⟨2, by omega⟩ := by
  decide

/-- On `Fin 4`, `(0 2)` does not have bandwidth one. -/
theorem not_isBandwidthOne_swap_zero_two_fin_four :
    ¬ (Equiv.swap (0 : Fin 4) 2).IsBandwidthOne := by
  decide

/-- On `Fin 5`, there are exactly $F_6 = 8$ bandwidth-one permutations. -/
theorem card_filter_isBandwidthOne_fin_five :
    (Finset.univ.filter (IsBandwidthOne (m := 5))).card = 8 := by
  rw [card_filter_isBandwidthOne]
  rfl

/-- On `Fin 5`, there is a unique pinned bandwidth-one permutation ($F_2 = 1$). -/
theorem card_filter_isBandwidthOne_pinned_fin_five :
    (Finset.univ.filter fun σ : Perm (Fin 5) ↦
      σ.IsBandwidthOne ∧
      σ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
      σ ⟨4, by omega⟩ = ⟨3, by omega⟩).card = 1 := by
  rw [card_filter_isBandwidthOne_pinned (m := 5) (by omega)]
  rfl

/-- On `Fin 6`, there are exactly $F_7 = 13$ bandwidth-one permutations. -/
theorem card_filter_isBandwidthOne_fin_six :
    (Finset.univ.filter (IsBandwidthOne (m := 6))).card = 13 := by
  rw [card_filter_isBandwidthOne]
  rfl

/-- On `Fin 6`, there are exactly $F_3 = 2$ pinned bandwidth-one permutations. -/
theorem card_filter_isBandwidthOne_pinned_fin_six :
    (Finset.univ.filter fun σ : Perm (Fin 6) ↦
      σ.IsBandwidthOne ∧
      σ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
      σ ⟨5, by omega⟩ = ⟨4, by omega⟩).card = 2 := by
  rw [card_filter_isBandwidthOne_pinned (m := 6) (by omega)]
  rfl

/-- On `Fin 6`, `(0 1)(4 5)` and `(0 1)(2 3)(4 5)` are two distinct pinned bandwidth-one
permutations. -/
theorem exists_two_pinned_isBandwidthOne_fin_six :
    ∃ σ₁ σ₂ : Perm (Fin 6), σ₁ ≠ σ₂ ∧
      σ₁.IsBandwidthOne ∧ σ₁ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ σ₁ ⟨5, by omega⟩ = ⟨4, by omega⟩ ∧
      σ₂.IsBandwidthOne ∧ σ₂ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ σ₂ ⟨5, by omega⟩ = ⟨4, by omega⟩ :=
  ⟨Equiv.swap (0 : Fin 6) 1 * Equiv.swap 4 5,
   Equiv.swap (0 : Fin 6) 1 * Equiv.swap 2 3 * Equiv.swap 4 5,
   by decide⟩

end Witnesses

end Equiv.Perm
