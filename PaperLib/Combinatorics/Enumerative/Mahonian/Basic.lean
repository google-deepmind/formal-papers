module

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import TauCeti.GroupTheory.Perm.Poincare
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import TauCeti.GroupTheory.Perm.Inversion
import Mathlib.Algebra.BigOperators.Fin

/-!
# Inversion Count, Carlitz Insertion, MacMahon's Equidistribution, and Mahonian Numbers

This module develops the inversion count `PaperLib.Equiv.Perm.invCount` on the finite symmetric
group `Equiv.Perm (Fin n)`, establishes MacMahon's equidistribution theorem equating the major
index `Equiv.Perm.majorIndex` and `PaperLib.Equiv.Perm.invCount` via Carlitz's maximum-value
insertion bijection, and develops the theory of the classical Mahonian numbers
`PaperLib.Nat.mahonian` and the total permutation inversion count
`PaperLib.Nat.totalPermInversions`.

## Main declarations

* `PaperLib.Equiv.Perm.invCount`, `PaperLib.Equiv.Perm.invCount_def`,
  `PaperLib.Equiv.Perm.invCount_eq_card_filter`, `PaperLib.Equiv.Perm.invCount_zero`,
  `PaperLib.Equiv.Perm.invCount_fin_one`, `PaperLib.Equiv.Perm.invCount_one`,
  `PaperLib.Equiv.Perm.invCount_eq_permCoxeterSystem_length`,
  `PaperLib.Equiv.Perm.invCount_eq_zero_iff`, `PaperLib.Equiv.Perm.invCount_le_choose_two`,
  `PaperLib.Equiv.Perm.invCount_inv`, `PaperLib.Equiv.Perm.invCount_revPerm_mul_add`,
  `PaperLib.Equiv.Perm.invCount_revPerm_mul`, `PaperLib.Equiv.Perm.invCount_mul_revPerm_add`,
  `PaperLib.Equiv.Perm.invCount_mul_revPerm`, `PaperLib.Equiv.Perm.invCount_revPerm`,
  `PaperLib.Equiv.Perm.invCount_decomposeFin'Symm`: inversion count of a permutation on `Fin n`,
  equality with Coxeter length in `TauCeti.permCoxeterSystem`, triangular bound $\binom{n}{2}$,
  reversal dualities under `Fin.revPerm`, and the `Equiv.Perm.decomposeFin'Symm` insertion
  formula.
* `PaperLib.Equiv.Perm.insertLastPerm`, `PaperLib.Equiv.Perm.insertLastPermEquiv`,
  `PaperLib.Equiv.Perm.carlitzDelta`, `PaperLib.Equiv.Perm.majorIndex_insertLastPerm`,
  `PaperLib.Equiv.Perm.carlitzDelta_lt`, `PaperLib.Equiv.Perm.carlitzDelta_injective`,
  `PaperLib.Equiv.Perm.carlitzDelta_bijective`: Carlitz maximum-value insertion via
  `Fin.insertNth` and proof that `carlitzDelta τ` bijects `Fin (n + 1)` onto `{0, ..., n}`.
* `PaperLib.Equiv.Perm.sum_pow_majorIndex`, `PaperLib.Equiv.Perm.sum_pow_invCount`,
  `PaperLib.Equiv.Perm.sum_pow_majorIndex_eq_qFactorial`,
  `PaperLib.Equiv.Perm.sum_pow_invCount_eq_qFactorial`,
  `PaperLib.Equiv.Perm.sum_pow_majorIndex_eq_sum_pow_invCount`,
  `PaperLib.Equiv.Perm.card_filter_majorIndex_eq_card_filter_invCount`: generating-polynomial
  evaluations over any commutative semiring `R` (matching `QAnalogue.qFactorial`) and MacMahon's
  equidistribution theorem.
* `PaperLib.Nat.mahonian`, `PaperLib.Nat.mahonian_def`,
  `PaperLib.Nat.mahonian_eq_card_filter_majorIndex`, `PaperLib.Nat.mahonian_zero_zero`,
  `PaperLib.Nat.mahonian_zero_succ`, `PaperLib.Nat.mahonian_zero_right`,
  `PaperLib.Nat.mahonian_eq_zero_of_lt`, `PaperLib.Nat.mahonian_sub`,
  `PaperLib.Nat.mahonian_choose_two`, `PaperLib.Nat.mahonian_succ_rec`,
  `PaperLib.Nat.mahonian_Icc_rec`, `PaperLib.Nat.mahonian_Icc_rec_int`,
  `PaperLib.Nat.sum_mahonian_eq_factorial`, `PaperLib.Nat.sum_mahonian_mul_pow_eq_prod`,
  `PaperLib.Nat.sum_mahonian_mul_pow_eq_qFactorial`: classical Mahonian numbers $i(n, k)$,
  boundary and vanishing evaluations, palindromic symmetry, step and longitudinal recurrences,
  row sum $n!$, and $q$-factorial generating polynomial.
* `PaperLib.Nat.totalPermInversions`, `PaperLib.Nat.totalPermInversions_def`,
  `PaperLib.Nat.totalPermInversions_zero`, `PaperLib.Nat.totalPermInversions_one`,
  `PaperLib.Nat.two_mul_totalPermInversions`,
  `PaperLib.Nat.totalPermInversions_eq_factorial_mul_choose_div`,
  `PaperLib.Nat.totalPermInversions_eq_factorial_div_mul_choose`,
  `PaperLib.Nat.totalPermInversions_succ`, `PaperLib.Nat.totalPermInversions_eq_sum_mahonian`:
  total permutation inversion count $\mathcal{A}_n$, closed formulas, inductive recurrence, and
  moment sum.

## References

* P. A. MacMahon, *The Indices of Permutations and the Derivation Therefrom of Functions of a
  Single Variable Associated with the Permutations of any Assemblage of Objects*,
  American Journal of Mathematics **35** (1913), 281–322, `doi:10.2307/2370312`.
* L. Carlitz, *A Combinatorial Property of $q$-Eulerian Numbers*,
  The American Mathematical Monthly **82** (1975), 51–54,
  `doi:10.1080/00029890.1975.11993769`.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
* Hasan Arslan, *A combinatorial interpretation of Mahonian numbers of type B*, arXiv:2404.05099
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm

/-! ### Inversion counts on `Equiv.Perm (Fin n)` -/

section InvCount

variable {n : ℕ}

/-- The inversion count $\mathrm{inv}(\sigma) = \lvert\{(i, j) \in \mathrm{Fin}\ n \times
\mathrm{Fin}\ n \mid i < j \text{ and } \sigma(j) < \sigma(i)\}\rvert$ of a permutation
$\sigma \in \mathfrak{S}_n$. -/
def invCount (σ : Perm (Fin n)) : ℕ :=
  (Finset.univ.inversions σ).card

/-- Definitional expansion of `invCount`. -/
theorem invCount_def (σ : Perm (Fin n)) :
    invCount σ = (Finset.univ.inversions σ).card := by rfl

/-- Filter-cardinality expression for `invCount`. -/
theorem invCount_eq_card_filter (σ : Perm (Fin n)) :
    invCount σ =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rw [invCount_def, Finset.inversions_univ]

/-- Every permutation on `Fin 0` has `0` inversions. -/
@[simp, grind =]
theorem invCount_zero (σ : Perm (Fin 0)) : invCount σ = 0 := by
  simp [invCount_def]

variable (n) in
/-- The identity permutation on `Fin n` has `0` inversions. -/
@[simp, grind =]
theorem invCount_one : invCount (1 : Perm (Fin n)) = 0 := by
  rw [invCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ - ⟨h₁, h₂⟩
  exact lt_asymm h₁ h₂

/-- Every permutation on `Fin 1` has `0` inversions. -/
@[simp, grind =]
theorem invCount_fin_one (σ : Perm (Fin 1)) : invCount σ = 0 := by
  rw [Subsingleton.elim σ 1, invCount_one]

/-- The inversion count of `σ : Perm (Fin n)` coincides with its Coxeter length in
`TauCeti.permCoxeterSystem n`. -/
theorem invCount_eq_permCoxeterSystem_length (σ : Perm (Fin n)) :
    invCount σ = (TauCeti.permCoxeterSystem n).length σ := by
  rw [invCount_eq_card_filter, TauCeti.permCoxeterSystem_length_eq_card_inversion]

/-- A permutation on `Fin n` has `0` inversions if and only if it is the identity. -/
@[simp, grind =]
theorem invCount_eq_zero_iff {σ : Perm (Fin n)} : invCount σ = 0 ↔ σ = 1 := by
  rw [invCount_eq_permCoxeterSystem_length, (TauCeti.permCoxeterSystem n).length_eq_zero_iff]

/-- Sharp upper bound on the inversion count: `invCount σ ≤ n.choose 2`. -/
theorem invCount_le_choose_two (σ : Perm (Fin n)) : invCount σ ≤ n.choose 2 := by
  rw [invCount_eq_card_filter]
  have hsub : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) ⊆
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  calc (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card
      ≤ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card :=
        Finset.card_le_card hsub
    _ = n.choose 2 := by rw [Fintype.card_product_filter_lt, Fintype.card_fin]

/-- Group inversion preserves the inversion count: `invCount σ⁻¹ = invCount σ`. -/
@[simp, grind =]
theorem invCount_inv (σ : Perm (Fin n)) : invCount σ⁻¹ = invCount σ := by
  rw [invCount_eq_card_filter, invCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (σ⁻¹ p.2, σ⁻¹ p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (σ⁻¹.injective (Prod.ext_iff.mp h).2) (σ⁻¹.injective (Prod.ext_iff.mp h).1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨(σ q.2, σ q.1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2, by simpa using hq.1⟩, by simp⟩

/-- Value-reversal complementation sum: `invCount (Fin.revPerm * σ) + invCount σ = n.choose 2`. -/
theorem invCount_revPerm_mul_add (σ : Perm (Fin n)) :
    invCount (Fin.revPerm * σ) + invCount σ = n.choose 2 := by
  rw [invCount_eq_card_filter, invCount_eq_card_filter]
  set U : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let revσ : Perm (Fin n) := Fin.revPerm * σ
  have hU : U.card = n.choose 2 := by
    rw [show U = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 from rfl,
      Fintype.card_product_filter_lt, Fintype.card_fin]
  have hpart := Finset.card_filter_add_card_filter_not (s := U)
    (fun p : Fin n × Fin n ↦ revσ p.2 < revσ p.1)
  have h1 : (U.filter fun p : Fin n × Fin n ↦ revσ p.2 < revσ p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ revσ p.2 < revσ p.1 := by
    ext p
    simp [U]
  have h2 : (U.filter fun p : Fin n × Fin n ↦ ¬ revσ p.2 < revσ p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1 := by
    ext ⟨i, j⟩
    simp only [U, revσ, Finset.mem_filter, Finset.mem_univ, true_and, _root_.Equiv.Perm.mul_apply,
      Fin.revPerm_apply, Fin.rev_lt_rev, not_lt]
    refine and_congr_right fun hij ↦ ?_
    exact ⟨fun hle ↦ lt_of_le_of_ne hle (σ.injective.ne hij.ne.symm), fun hlt ↦ hlt.le⟩
  have hsum : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ revσ p.2 < revσ p.1).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card =
      n.choose 2 := by
    rw [← h1, ← h2, hpart, hU]
  exact hsum

/-- Value-reversal inversion count: `invCount (Fin.revPerm * σ) = n.choose 2 - invCount σ`. -/
theorem invCount_revPerm_mul (σ : Perm (Fin n)) :
    invCount (Fin.revPerm * σ) = n.choose 2 - invCount σ := by
  have h := invCount_revPerm_mul_add σ
  omega

/-- Position-reversal complementation sum:
`invCount (σ * Fin.revPerm) + invCount σ = n.choose 2`. -/
theorem invCount_mul_revPerm_add (σ : Perm (Fin n)) :
    invCount (σ * Fin.revPerm) + invCount σ = n.choose 2 := by
  have hinv : (σ * Fin.revPerm)⁻¹ = Fin.revPerm * σ⁻¹ := by
    ext i
    simp [_root_.Equiv.Perm.mul_apply]
  rw [← invCount_inv (σ * Fin.revPerm), hinv, ← invCount_inv σ, invCount_revPerm_mul_add]

/-- Position-reversal inversion count: `invCount (σ * Fin.revPerm) = n.choose 2 - invCount σ`. -/
theorem invCount_mul_revPerm (σ : Perm (Fin n)) :
    invCount (σ * Fin.revPerm) = n.choose 2 - invCount σ := by
  have h := invCount_mul_revPerm_add σ
  omega

variable (n) in
/-- The order-reversing involution `Fin.revPerm : Perm (Fin n)` has `n.choose 2` inversions. -/
@[simp, grind =]
theorem invCount_revPerm : invCount (Fin.revPerm : Perm (Fin n)) = n.choose 2 := by
  have h := invCount_revPerm_mul (1 : Perm (Fin n))
  simpa using h

/-- Prepending `i : Fin (n + 2)` at position `0` via `Equiv.Perm.decomposeFin'Symm` adds `(i : ℕ)`
inversions: `invCount (decomposeFin'Symm i σ) = (i : ℕ) + invCount σ`. -/
@[simp, grind =]
theorem invCount_decomposeFin'Symm (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    invCount (decomposeFin'Symm i σ) = (i : ℕ) + invCount σ := by
  rw [invCount_eq_card_filter, invCount_eq_card_filter]
  exact card_inversion_decomposeFin'Symm σ i

end InvCount

/-! ### Carlitz maximum-value insertion and MacMahon's equidistribution theorem -/

section CarlitzInsertion

/-- Inserting the maximum value `Fin.last n` at position `p : Fin (n + 1)` into a permutation
`τ : Perm (Fin n)`, yielding a permutation in `Perm (Fin (n + 1))`. -/
noncomputable def insertLastPerm {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n)) :
    Perm (Fin (n + 1)) :=
  _root_.Equiv.ofBijective
    (p.insertNth (α := fun _ ↦ Fin (n + 1)) (Fin.last n) (Fin.castSucc ∘ τ)) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun i j h ↦ ?_, rfl⟩
    induction i using Fin.succAboveCases p with
    | x =>
      induction j using Fin.succAboveCases p with
      | x => rfl
      | p j =>
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Function.comp_apply] at h
        exact absurd h.symm (Fin.castSucc_lt_last (τ j)).ne
    | p i =>
      induction j using Fin.succAboveCases p with
      | x =>
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Function.comp_apply] at h
        exact absurd h (Fin.castSucc_lt_last (τ i)).ne
      | p j =>
        simp only [Fin.insertNth_apply_succAbove, Function.comp_apply, Fin.castSucc_inj,
          EmbeddingLike.apply_eq_iff_eq] at h
        rw [h]

/-- Definitional pointwise action of `insertLastPerm`. -/
theorem insertLastPerm_def {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n)) (i : Fin (n + 1)) :
    insertLastPerm p τ i =
      p.insertNth (α := fun _ ↦ Fin (n + 1)) (Fin.last n) (Fin.castSucc ∘ τ) i := by rfl

/-- `insertLastPerm p τ` sends the insertion index `p` to `Fin.last n`. -/
@[simp, grind =]
theorem insertLastPerm_apply_self {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n)) :
    insertLastPerm p τ p = Fin.last n := by
  simp [insertLastPerm_def]

/-- On `p.succAbove j`, `insertLastPerm p τ` acts by `(τ j).castSucc`. -/
@[simp, grind =]
theorem insertLastPerm_apply_succAbove {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n))
    (j : Fin n) :
    insertLastPerm p τ (p.succAbove j) = (τ j).castSucc := by
  simp [insertLastPerm_def]

/-- Canonical bijection `Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1))` induced by
maximum-value insertion `insertLastPerm`. -/
noncomputable def insertLastPermEquiv (n : ℕ) :
    Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  _root_.Equiv.ofBijective (Function.uncurry insertLastPerm) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun ⟨p, τ⟩ ⟨p', τ'⟩ h ↦ ?_, ?_⟩
    · have hp : p = p' := by
        have h1 := congr($h p)
        simp only [Function.uncurry_apply_pair, insertLastPerm_apply_self] at h1
        by_contra hne
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
        rw [← hj, insertLastPerm_apply_succAbove] at h1
        exact (Fin.castSucc_lt_last (τ' j)).ne h1.symm
      subst hp
      refine Prod.ext rfl (_root_.Equiv.ext fun j ↦ ?_)
      have hj := congr($h (p.succAbove j))
      simpa only [Function.uncurry_apply_pair, insertLastPerm_apply_succAbove,
        Fin.castSucc_inj] using hj
    · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ n]

/-- Evaluation of `insertLastPermEquiv` on `(p, τ)`. -/
@[simp, grind =]
theorem insertLastPermEquiv_apply (n : ℕ) (p : Fin (n + 1)) (τ : Perm (Fin n)) :
    insertLastPermEquiv n (p, τ) = insertLastPerm p τ := by rfl

/-- Left inverse cancellation for `insertLastPermEquiv`. -/
@[simp]
theorem insertLastPermEquiv_symm_insertLastPerm {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n)) :
    (insertLastPermEquiv n).symm (insertLastPerm p τ) = (p, τ) :=
  (insertLastPermEquiv n).symm_apply_apply (p, τ)

/-- The Carlitz major-index increment $\Delta(\tau, p)$ when inserting the maximum value `n` at
position `p : Fin (n + 1)` into `τ : Perm (Fin n)`. -/
def carlitzDelta {n : ℕ} (τ : Perm (Fin n)) (p : Fin (n + 1)) : ℕ :=
  if hlast : p = Fin.last n then 0
  else if 0 < (p : ℕ) ∧ (⟨(p : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_le_of_ne (Fin.is_le p) (Fin.val_ne_of_ne hlast))⟩ : Fin n) ∈ τ.descentSet then
    (τ.descentSet.filter fun i : Fin n ↦ (p : ℕ) - 1 ≤ (i : ℕ)).card
  else
    (p : ℕ) + 1 + (τ.descentSet.filter fun i : Fin n ↦ (p : ℕ) ≤ (i : ℕ)).card

/-- Definitional expansion of `carlitzDelta`. -/
theorem carlitzDelta_def {n : ℕ} (τ : Perm (Fin n)) (p : Fin (n + 1)) :
    carlitzDelta τ p =
      if hlast : p = Fin.last n then 0
      else if 0 < (p : ℕ) ∧ (⟨(p : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (lt_of_le_of_ne (Fin.is_le p) (Fin.val_ne_of_ne hlast))⟩ : Fin n) ∈ τ.descentSet then
        (τ.descentSet.filter fun i : Fin n ↦ (p : ℕ) - 1 ≤ (i : ℕ)).card
      else
        (p : ℕ) + 1 + (τ.descentSet.filter fun i : Fin n ↦ (p : ℕ) ≤ (i : ℕ)).card := by rfl

/-- Appending the maximum value at `Fin.last n` gives Carlitz increment `0`. -/
@[simp, grind =]
theorem carlitzDelta_last {n : ℕ} (τ : Perm (Fin n)) :
    carlitzDelta τ (Fin.last n) = 0 := by
  simp [carlitzDelta_def]

private lemma carlitzDelta_zero {m : ℕ} (τ : Perm (Fin (m + 1))) :
    carlitzDelta τ 0 = τ.descentCount + 1 := by
  have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
  rw [carlitzDelta_def, dite_eq_right hne, ite_eq_right (by simp)]
  have hfilt : (τ.descentSet.filter fun i : Fin (m + 1) ↦ ((0 : Fin (m + 2)) : ℕ) ≤ (i : ℕ)) =
      τ.descentSet := by
    ext i
    simp
  rw [hfilt, Fin.val_zero, zero_add, add_comm, descentCount_def]

private lemma carlitzDelta_succ_castSucc_of_mem {m : ℕ} {τ : Perm (Fin (m + 1))} {k : Fin m}
    (hk : k.castSucc ∈ τ.descentSet) :
    carlitzDelta τ k.succ.castSucc =
      (τ.descentSet.filter fun i : Fin (m + 1) ↦ (k : ℕ) ≤ (i : ℕ)).card := by
  have hne : k.succ.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last k.succ
  have hpos : 0 < (k.succ.castSucc : ℕ) := by simp
  have hidx : (⟨(k.succ.castSucc : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_le_of_ne (Fin.is_le _) (Fin.val_ne_of_ne hne))⟩ : Fin (m + 1)) = k.castSucc := by
    ext
    simp
  have hmem : (⟨(k.succ.castSucc : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_le_of_ne (Fin.is_le _) (Fin.val_ne_of_ne hne))⟩ : Fin (m + 1)) ∈ τ.descentSet := by
    rw [hidx]
    exact hk
  rw [carlitzDelta_def, dite_eq_right hne, ite_eq_left ⟨hpos, hmem⟩]
  simp

private lemma carlitzDelta_succ_castSucc_of_notMem {m : ℕ} {τ : Perm (Fin (m + 1))} {k : Fin m}
    (hk : k.castSucc ∉ τ.descentSet) :
    carlitzDelta τ k.succ.castSucc =
      (k : ℕ) + 2 + (τ.descentSet.filter fun i : Fin (m + 1) ↦ (k : ℕ) + 1 ≤ (i : ℕ)).card := by
  have hne : k.succ.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last k.succ
  have hidx : (⟨(k.succ.castSucc : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_le_of_ne (Fin.is_le _) (Fin.val_ne_of_ne hne))⟩ : Fin (m + 1)) = k.castSucc := by
    ext
    simp
  have hnot : ¬ (0 < (k.succ.castSucc : ℕ) ∧
      (⟨(k.succ.castSucc : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        (lt_of_le_of_ne (Fin.is_le _) (Fin.val_ne_of_ne hne))⟩ : Fin (m + 1)) ∈
          τ.descentSet) := by
    rintro ⟨_, hmem⟩
    exact hk (hidx ▸ hmem)
  rw [carlitzDelta_def, dite_eq_right hne, ite_eq_right hnot]
  simp

private lemma filter_insertLastPerm_last {m : ℕ} (τ : Perm (Fin (m + 1))) :
    (Finset.univ.filter fun j : Fin (m + 1) ↦
      insertLastPerm (Fin.last (m + 1)) τ j.succ <
        insertLastPerm (Fin.last (m + 1)) τ j.castSucc) =
      (Finset.univ.filter fun i : Fin m ↦ τ i.succ < τ i.castSucc).map Fin.castSuccEmb := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [insertLastPerm_def, Fin.succ_last, not_lt_of_ge (Fin.le_last _)]
  · simp [insertLastPerm_def, Fin.snoc_castSucc, ← Fin.castSucc_succ]

private lemma filter_insertLastPerm_zero {m : ℕ} (τ : Perm (Fin (m + 1))) :
    (Finset.univ.filter fun j : Fin (m + 1) ↦
      insertLastPerm 0 τ j.succ < insertLastPerm 0 τ j.castSucc) =
      insert 0 ((Finset.univ.filter fun i : Fin m ↦ τ i.succ < τ i.castSucc).map
        (Fin.succEmb m)) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [insertLastPerm_def, Fin.castSucc_lt_last]
  · simp [insertLastPerm_def]

private lemma filter_insertLastPerm_succ_castSucc {m : ℕ} (k : Fin m)
    (τ : Perm (Fin (m + 1))) :
    (Finset.univ.filter fun j : Fin (m + 1) ↦
      insertLastPerm k.succ.castSucc τ j.succ <
        insertLastPerm k.succ.castSucc τ j.castSucc) =
      insert k.succ
        (((Finset.univ.filter fun i : Fin m ↦ τ i.succ < τ i.castSucc).erase k).map
          k.succ.succAboveEmb) := by
  ext j
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j), insertLastPerm_def,
    insertLastPerm_def]
  induction j using Fin.succAboveCases k.succ with
  | x =>
    simp only [Finset.mem_insert, true_or, iff_true, Fin.insertNth_apply_same]
    have hsa : k.succ.castSucc.succAbove k.succ = k.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ le_rfl
    rw [← hsa, Fin.insertNth_apply_succAbove, Function.comp_apply]
    exact Fin.castSucc_lt_last _
  | p i =>
    simp only [Finset.mem_insert, Fin.succAbove_ne, false_or, Finset.mem_map,
      Finset.mem_erase, Fin.coe_succAboveEmb, Fin.succAbove_right_inj, exists_eq_right,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Fin.castSucc_succAbove_castSucc, Fin.insertNth_apply_succAbove, Function.comp_apply]
    rcases lt_trichotomy i k with hik | heq | hki
    · have hsa_i : k.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt k.succ i (Fin.castSucc_lt_succ_iff.mpr hik.le)
      have hsa_next : k.succ.castSucc.succAbove i.succ = (k.succ.succAbove i).succ := by
        rw [hsa_i, Fin.succAbove_of_castSucc_lt k.succ.castSucc i.succ
          (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hik))]
        rfl
      rw [← hsa_next, Fin.insertNth_apply_succAbove, Function.comp_apply,
        Fin.castSucc_lt_castSucc_iff]
      exact ⟨fun h ↦ ⟨hik.ne, h⟩, fun h ↦ h.2⟩
    · subst heq
      rw [Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ, Fin.succ_castSucc,
        Fin.insertNth_apply_same]
      simp [not_lt_of_ge (Fin.le_last _)]
    · have hsa_i : k.succ.succAbove i = i.succ :=
        Fin.succAbove_of_le_castSucc k.succ i (Fin.succ_le_castSucc_iff.mpr hki)
      have hsa_next : k.succ.castSucc.succAbove i.succ = (k.succ.succAbove i).succ := by
        rw [hsa_i, Fin.succAbove_of_le_castSucc k.succ.castSucc i.succ
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hki.le))]
      rw [← hsa_next, Fin.insertNth_apply_succAbove, Function.comp_apply,
        Fin.castSucc_lt_castSucc_iff]
      exact ⟨fun h ↦ ⟨hki.ne', h⟩, fun h ↦ h.2⟩

private lemma card_descentSet_filter_ge {m : ℕ} (τ : Perm (Fin (m + 1))) (r : ℕ) :
    (τ.descentSet.filter fun i : Fin (m + 1) ↦ r ≤ (i : ℕ)).card =
      ((Finset.univ.filter fun j : Fin m ↦ τ j.succ < τ j.castSucc).filter
        fun j : Fin m ↦ r ≤ (j : ℕ)).card := by
  rw [descentSet_succ_eq_map, Finset.filter_map, Finset.card_map]
  rfl

/-- Carlitz's major-index insertion identity: inserting the new maximum value `n` at index
`p : Fin (n + 1)` into `τ : Perm (Fin n)` shifts the major index by `carlitzDelta τ p`. -/
theorem majorIndex_insertLastPerm {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n)) :
    (insertLastPerm p τ).majorIndex = τ.majorIndex + carlitzDelta τ p := by
  rcases n with _ | m
  · have hp : p = Fin.last 0 := Fin.ext (by omega)
    have h0 : insertLastPerm p τ = 1 := _root_.Equiv.ext fun i ↦ Fin.ext (by omega)
    rw [h0, majorIndex_perm_one, majorIndex_zero, hp, carlitzDelta_last]
  · refine Fin.lastCases ?_ (fun q ↦ ?_) p
    · rw [majorIndex_succ_eq_sum_filter, filter_insertLastPerm_last, Finset.sum_map]
      simp only [Fin.coe_castSuccEmb, Fin.val_castSucc]
      rw [← majorIndex_succ_eq_sum_filter, carlitzDelta_last, add_zero]
    · refine Fin.cases ?_ (fun k ↦ ?_) q
      · rw [Fin.castSucc_zero, majorIndex_succ_eq_sum_filter, filter_insertLastPerm_zero,
          Finset.sum_insert (by simp), Finset.sum_map, carlitzDelta_zero]
        let D : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ τ i.succ < τ i.castSucc
        have hsum : (∑ i ∈ D, (((Fin.succEmb m i : Fin (m + 1)) : ℕ) + 1)) =
            τ.majorIndex + τ.descentCount := by
          have hadd : ∑ i ∈ D, (((Fin.succEmb m i : Fin (m + 1)) : ℕ) + 1) =
              (∑ i ∈ D, ((i : ℕ) + 1)) + ∑ _i ∈ D, 1 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Fin.coe_succEmb, Fin.val_succ]
          rw [hadd, ← majorIndex_succ_eq_sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
            descentCount_succ_eq_card_filter]
        rw [Fin.val_zero, zero_add, hsum]
        omega
      · let D : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ τ i.succ < τ i.castSucc
        rw [majorIndex_succ_eq_sum_filter, filter_insertLastPerm_succ_castSucc,
          Finset.sum_insert (by simp), Finset.sum_map]
        have hsuccAbove : ∀ i ∈ D.erase k,
            (((k.succ.succAboveEmb i : Fin (m + 1)) : ℕ) + 1) =
              ((i : ℕ) + 1) + if k < i then 1 else 0 := by
          intro i hi
          have hne : i ≠ k := (Finset.mem_erase.mp hi).1
          simp only [Fin.coe_succAboveEmb]
          rcases lt_or_gt_of_ne hne with hik | hki
          · have hsa : k.succ.succAbove i = i.castSucc :=
              Fin.succAbove_of_castSucc_lt k.succ i (Fin.castSucc_lt_succ_iff.mpr hik.le)
            rw [hsa, Fin.val_castSucc, ite_eq_right (not_lt_of_gt hik), add_zero]
          · have hsa : k.succ.succAbove i = i.succ :=
              Fin.succAbove_of_le_castSucc k.succ i (Fin.succ_le_castSucc_iff.mpr hki)
            rw [hsa, Fin.val_succ, ite_eq_left hki]
        have hsum_erase : (∑ i ∈ D.erase k, (((k.succ.succAboveEmb i : Fin (m + 1)) : ℕ) + 1)) =
            (∑ i ∈ D.erase k, ((i : ℕ) + 1)) + (D.filter fun i : Fin m ↦ k < i).card := by
          rw [Finset.sum_congr rfl hsuccAbove, Finset.sum_add_distrib]
          congr 1
          have hferase : (D.erase k).filter (fun i : Fin m ↦ k < i) =
              D.filter (fun i : Fin m ↦ k < i) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h2.ne', h1⟩, h2⟩⟩
          rw [← hferase, Finset.card_filter]
        rw [hsum_erase]
        by_cases hk : k ∈ D
        · have hkset : k.castSucc ∈ τ.descentSet := by
            rw [castSucc_mem_descentSet_iff]
            exact (Finset.mem_filter.mp hk).2
          rw [carlitzDelta_succ_castSucc_of_mem hkset, card_descentSet_filter_ge]
          have hsplit : (D.filter fun i : Fin m ↦ (k : ℕ) ≤ (i : ℕ)) =
              insert k (D.filter fun i : Fin m ↦ k < i) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def]
            constructor
            · rintro ⟨hi, hki⟩
              rcases eq_or_lt_of_le hki with h | h
              · exact Or.inl (Fin.ext h.symm)
              · exact Or.inr ⟨hi, h⟩
            · rintro (rfl | ⟨hi, hki⟩)
              · exact ⟨hk, le_rfl⟩
              · exact ⟨hi, hki.le⟩
          have hnotmem : k ∉ D.filter (fun i : Fin m ↦ k < i) := by simp
          rw [hsplit, Finset.card_insert_of_notMem hnotmem]
          have hadd : (∑ i ∈ D.erase k, ((i : ℕ) + 1)) + ((k : ℕ) + 1) = τ.majorIndex := by
            rw [majorIndex_succ_eq_sum_filter]
            exact Finset.sum_erase_add D (fun i ↦ ((i : ℕ) + 1)) hk
          simp only [Fin.val_succ]
          omega
        · have hkset : k.castSucc ∉ τ.descentSet := by
            rw [castSucc_mem_descentSet_iff]
            intro hlt
            exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
          rw [carlitzDelta_succ_castSucc_of_notMem hkset, card_descentSet_filter_ge,
            Finset.erase_eq_of_notMem hk, ← majorIndex_succ_eq_sum_filter]
          have hfilt_eq : (D.filter fun i : Fin m ↦ (k : ℕ) + 1 ≤ (i : ℕ)) =
              D.filter fun i : Fin m ↦ k < i := by
            ext i
            simp only [Finset.mem_filter]
            exact and_congr_right fun _ ↦ by
              rw [Fin.lt_def]
              omega
          rw [hfilt_eq]
          simp only [Fin.val_succ]
          omega

/-- Strict upper bound on Carlitz's increment: `carlitzDelta τ p < n + 1`. -/
theorem carlitzDelta_lt {n : ℕ} (τ : Perm (Fin n)) (p : Fin (n + 1)) :
    carlitzDelta τ p < n + 1 := by
  by_cases hlast : p = Fin.last n
  · rw [hlast, carlitzDelta_last]
    exact Nat.succ_pos n
  · have hlt : (p : ℕ) < n := by
      have hp := Fin.isLt p
      have hne : (p : ℕ) ≠ n := fun heq ↦ hlast (Fin.ext heq)
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [carlitzDelta_def, dite_eq_right hlast]
    split_ifs with hpos
    · have hle : (τ.descentSet.filter fun i : Fin (m + 1) ↦ (p : ℕ) - 1 ≤ (i : ℕ)).card ≤
          τ.descentCount := by
        rw [descentCount_def]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      have hpred := τ.descentCount_le_pred
      omega
    · have hsub : (τ.descentSet.filter fun i : Fin (m + 1) ↦ (p : ℕ) ≤ (i : ℕ)).image
          (fun i : Fin (m + 1) ↦ (i : ℕ)) ⊆ Finset.Ico (p : ℕ) m := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        rw [Finset.mem_filter, mem_descentSet_iff, isDescentAt_iff] at hi
        exact Finset.mem_Ico.mpr ⟨hi.2, by have := hi.1.1; omega⟩
      have hcard : (τ.descentSet.filter fun i : Fin (m + 1) ↦ (p : ℕ) ≤ (i : ℕ)).card ≤
          m - (p : ℕ) := by
        calc (τ.descentSet.filter fun i : Fin (m + 1) ↦ (p : ℕ) ≤ (i : ℕ)).card
            = ((τ.descentSet.filter fun i : Fin (m + 1) ↦ (p : ℕ) ≤ (i : ℕ)).image
                (fun i : Fin (m + 1) ↦ (i : ℕ))).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Ico (p : ℕ) m).card := Finset.card_le_card hsub
          _ = m - (p : ℕ) := Nat.card_Ico (p : ℕ) m
      omega

private lemma carlitzDelta_notMem_eq_add_ascent {n : ℕ} (τ : Perm (Fin n)) {p : Fin (n + 1)}
    (hlast : p ≠ Fin.last n)
    (hnot : ¬ (0 < (p : ℕ) ∧ (⟨(p : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_le_of_ne (Fin.is_le p) (Fin.val_ne_of_ne hlast))⟩ : Fin n) ∈ τ.descentSet)) :
    carlitzDelta τ p = τ.descentCount + 1 +
      (Finset.univ.filter fun i : Fin n ↦ i ∉ τ.descentSet ∧ (i : ℕ) < (p : ℕ)).card := by
  have hlt : (p : ℕ) < n := by
    have hp := Fin.isLt p
    have hne : (p : ℕ) ≠ n := fun heq ↦ hlast (Fin.ext heq)
    omega
  rw [carlitzDelta_def, dite_eq_right hlast, ite_eq_right hnot]
  have hp_card : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (p : ℕ)).card = (p : ℕ) := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right hlt.le]
  have hsplit_p := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (p : ℕ)) (fun i : Fin n ↦ i ∈ τ.descentSet)
  have hsplit_d := Finset.card_filter_add_card_filter_not
    (s := τ.descentSet) (fun i : Fin n ↦ (p : ℕ) ≤ (i : ℕ))
  have h1 : ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (p : ℕ)).filter
      fun i : Fin n ↦ i ∈ τ.descentSet) =
      τ.descentSet.filter (fun i : Fin n ↦ ¬ (p : ℕ) ≤ (i : ℕ)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact and_comm
  have h2 : ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (p : ℕ)).filter
      fun i : Fin n ↦ i ∉ τ.descentSet) =
      Finset.univ.filter fun i : Fin n ↦ i ∉ τ.descentSet ∧ (i : ℕ) < (p : ℕ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [hp_card, h1] at hsplit_p
  rw [h2] at hsplit_p
  rw [← descentCount_def] at hsplit_d
  omega

private lemma carlitzDelta_lt_of_mem_lt {m : ℕ} {τ : Perm (Fin (m + 1))} {p₁ p₂ : Fin (m + 2)}
    (h1 : p₁ ≠ Fin.last (m + 1)) (h2 : p₂ ≠ Fin.last (m + 1))
    (hp1 : 0 < (p₁ : ℕ) ∧ (⟨(p₁ : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_le_of_ne (Fin.is_le p₁) (Fin.val_ne_of_ne h1))⟩ : Fin (m + 1)) ∈ τ.descentSet)
    (hp2 : 0 < (p₂ : ℕ) ∧ (⟨(p₂ : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_le_of_ne (Fin.is_le p₂) (Fin.val_ne_of_ne h2))⟩ : Fin (m + 1)) ∈ τ.descentSet)
    (hlt : p₁ < p₂) : carlitzDelta τ p₂ < carlitzDelta τ p₁ := by
  rw [carlitzDelta_def, dite_eq_right h2, ite_eq_left hp2,
    carlitzDelta_def, dite_eq_right h1, ite_eq_left hp1]
  have _hp_lt : (p₁ : ℕ) < (p₂ : ℕ) := Fin.lt_def.mp hlt
  let k₁ : Fin (m + 1) := ⟨(p₁ : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (lt_of_le_of_ne (Fin.is_le p₁) (Fin.val_ne_of_ne h1))⟩
  have hsub : (τ.descentSet.filter fun i : Fin (m + 1) ↦ (p₂ : ℕ) - 1 ≤ (i : ℕ)) ⊂
      τ.descentSet.filter fun i : Fin (m + 1) ↦ (p₁ : ℕ) - 1 ≤ (i : ℕ) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨k₁, Finset.mem_filter.mpr ⟨hp1.2, le_rfl⟩, ?_⟩
      rw [Finset.mem_filter]
      intro ⟨_, hle⟩
      dsimp [k₁] at hle
      omega
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by omega⟩
  exact Finset.card_lt_card hsub

private lemma carlitzDelta_lt_of_notMem_lt {m : ℕ} {τ : Perm (Fin (m + 1))} {p₁ p₂ : Fin (m + 2)}
    (h1 : p₁ ≠ Fin.last (m + 1)) (h2 : p₂ ≠ Fin.last (m + 1))
    (hp1 : ¬ (0 < (p₁ : ℕ) ∧ (⟨(p₁ : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_le_of_ne (Fin.is_le p₁) (Fin.val_ne_of_ne h1))⟩ : Fin (m + 1)) ∈ τ.descentSet))
    (hp2 : ¬ (0 < (p₂ : ℕ) ∧ (⟨(p₂ : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_le_of_ne (Fin.is_le p₂) (Fin.val_ne_of_ne h2))⟩ : Fin (m + 1)) ∈ τ.descentSet))
    (hlt : p₁ < p₂) : carlitzDelta τ p₁ < carlitzDelta τ p₂ := by
  rw [carlitzDelta_notMem_eq_add_ascent τ h1 hp1, carlitzDelta_notMem_eq_add_ascent τ h2 hp2]
  have hp_lt : (p₁ : ℕ) < (p₂ : ℕ) := Fin.lt_def.mp hlt
  have hp2_pos : 0 < (p₂ : ℕ) := by omega
  let k₂ : Fin (m + 1) := ⟨(p₂ : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (lt_of_le_of_ne (Fin.is_le p₂) (Fin.val_ne_of_ne h2))⟩
  have hk2_not : k₂ ∉ τ.descentSet := fun hmem ↦ hp2 ⟨hp2_pos, hmem⟩
  have hsub : (Finset.univ.filter fun i : Fin (m + 1) ↦
        i ∉ τ.descentSet ∧ (i : ℕ) < (p₁ : ℕ)) ⊂
      Finset.univ.filter fun i : Fin (m + 1) ↦
        i ∉ τ.descentSet ∧ (i : ℕ) < (p₂ : ℕ) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2_not, by dsimp [k₂]; omega⟩, ?_⟩
      rw [Finset.mem_filter]
      intro ⟨_, _, hlt1⟩
      dsimp [k₂] at hlt1
      omega
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2.1, hi.2.2.trans hp_lt⟩
  have hcard := Finset.card_lt_card hsub
  omega

private lemma carlitzDelta_pos_of_ne_last {n : ℕ} (τ : Perm (Fin n)) {p : Fin (n + 1)}
    (hp : p ≠ Fin.last n) : 0 < carlitzDelta τ p := by
  rw [carlitzDelta_def, dite_eq_right hp]
  split_ifs with h
  · exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨h.2, by simp⟩⟩
  · omega

private lemma carlitzDelta_lt_of_mem_of_notMem {m : ℕ} {τ : Perm (Fin (m + 1))}
    {p₁ p₂ : Fin (m + 2)} (h1 : p₁ ≠ Fin.last (m + 1)) (h2 : p₂ ≠ Fin.last (m + 1))
    (hp1 : 0 < (p₁ : ℕ) ∧ (⟨(p₁ : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_le_of_ne (Fin.is_le p₁) (Fin.val_ne_of_ne h1))⟩ : Fin (m + 1)) ∈ τ.descentSet)
    (hp2 : ¬ (0 < (p₂ : ℕ) ∧ (⟨(p₂ : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_le_of_ne (Fin.is_le p₂) (Fin.val_ne_of_ne h2))⟩ : Fin (m + 1)) ∈ τ.descentSet)) :
    carlitzDelta τ p₁ < carlitzDelta τ p₂ := by
  have hc1_le : carlitzDelta τ p₁ ≤ τ.descentCount := by
    rw [carlitzDelta_def, dite_eq_right h1, ite_eq_left hp1, descentCount_def]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hc2_ge : τ.descentCount + 1 ≤ carlitzDelta τ p₂ := by
    rw [carlitzDelta_notMem_eq_add_ascent τ h2 hp2]
    omega
  omega

/-- Injectivity of `carlitzDelta τ : Fin (n + 1) → ℕ` for every `τ : Perm (Fin n)`. -/
theorem carlitzDelta_injective {n : ℕ} (τ : Perm (Fin n)) :
    Function.Injective (carlitzDelta τ) := by
  intro p₁ p₂ heq
  rcases n with _ | m
  · exact Fin.ext (by omega)
  · by_cases h1 : p₁ = Fin.last (m + 1) <;> by_cases h2 : p₂ = Fin.last (m + 1)
    · rw [h1, h2]
    · have hc1 : carlitzDelta τ p₁ = 0 := h1 ▸ carlitzDelta_last τ
      have hc2 := carlitzDelta_pos_of_ne_last τ h2
      omega
    · have hc2 : carlitzDelta τ p₂ = 0 := h2 ▸ carlitzDelta_last τ
      have hc1 := carlitzDelta_pos_of_ne_last τ h1
      omega
    · by_cases hp1 : 0 < (p₁ : ℕ) ∧ (⟨(p₁ : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (lt_of_le_of_ne (Fin.is_le p₁) (Fin.val_ne_of_ne h1))⟩ : Fin (m + 1)) ∈ τ.descentSet <;>
          by_cases hp2 : 0 < (p₂ : ℕ) ∧ (⟨(p₂ : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            (lt_of_le_of_ne (Fin.is_le p₂) (Fin.val_ne_of_ne h2))⟩ : Fin (m + 1)) ∈ τ.descentSet
      · rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
        · exact absurd heq (carlitzDelta_lt_of_mem_lt h1 h2 hp1 hp2 hlt).ne'
        · rfl
        · exact absurd heq (carlitzDelta_lt_of_mem_lt h2 h1 hp2 hp1 hgt).ne
      · exact absurd heq (carlitzDelta_lt_of_mem_of_notMem h1 h2 hp1 hp2).ne
      · exact absurd heq (carlitzDelta_lt_of_mem_of_notMem h2 h1 hp2 hp1).ne'
      · rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
        · exact absurd heq (carlitzDelta_lt_of_notMem_lt h1 h2 hp1 hp2 hlt).ne
        · rfl
        · exact absurd heq (carlitzDelta_lt_of_notMem_lt h2 h1 hp2 hp1 hgt).ne'

/-- Bijectivity of Carlitz's increment `p ↦ ⟨carlitzDelta τ p, carlitzDelta_lt τ p⟩` on
`Fin (n + 1)` for every `τ : Perm (Fin n)`. -/
theorem carlitzDelta_bijective {n : ℕ} (τ : Perm (Fin n)) :
    Function.Bijective
      (fun p : Fin (n + 1) ↦ (⟨carlitzDelta τ p, carlitzDelta_lt τ p⟩ : Fin (n + 1))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun _ _ h ↦ carlitzDelta_injective τ (congrArg Fin.val h), rfl⟩

/-- Major-index generating function over `Equiv.Perm (Fin n)`:
$\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{maj}(\sigma)} =
\prod_{d = 1}^n \sum_{j = 0}^{d - 1} q^j$ in any commutative semiring `R`. -/
theorem sum_pow_majorIndex {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ σ.majorIndex) =
      ∏ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range d, q ^ j := by
  induction n with
  | zero => simp [Finset.univ_unique]
  | succ n ih =>
    rw [← (insertLastPermEquiv n).sum_comp, Fintype.sum_prod_type_right]
    have hstep : ∀ τ : Perm (Fin n),
        (∑ p : Fin (n + 1), q ^ (insertLastPermEquiv n (p, τ)).majorIndex) =
          q ^ τ.majorIndex * ∑ j ∈ Finset.range (n + 1), q ^ j := by
      intro τ
      simp_rw [insertLastPermEquiv_apply, majorIndex_insertLastPerm, pow_add, ← Finset.mul_sum]
      congr 1
      let e : Fin (n + 1) ≃ Fin (n + 1) :=
        _root_.Equiv.ofBijective
          (fun p : Fin (n + 1) ↦ (⟨carlitzDelta τ p, carlitzDelta_lt τ p⟩ : Fin (n + 1)))
          (carlitzDelta_bijective τ)
      calc (∑ p : Fin (n + 1), q ^ carlitzDelta τ p)
          = ∑ p : Fin (n + 1), q ^ (e p : ℕ) := rfl
        _ = ∑ j : Fin (n + 1), q ^ (j : ℕ) := e.sum_comp (fun j : Fin (n + 1) ↦ q ^ (j : ℕ))
        _ = ∑ j ∈ Finset.range (n + 1), q ^ j := Fin.sum_univ_eq_sum_range _ (n + 1)
    simp_rw [hstep, ← Finset.sum_mul, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

/-- Inversion-count generating function over `Equiv.Perm (Fin n)`:
$\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{inv}(\sigma)} =
\prod_{d = 1}^n \sum_{j = 0}^{d - 1} q^j$ in any commutative semiring `R`. -/
theorem sum_pow_invCount {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ invCount σ) =
      ∏ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range d, q ^ j := by
  simp_rw [invCount_eq_permCoxeterSystem_length]
  exact TauCeti.sum_pow_permCoxeterSystem_length q n

/-- Major-index generating function expressed as `QAnalogue.qFactorial q n` over any commutative
semiring `R`. -/
theorem sum_pow_majorIndex_eq_qFactorial {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ σ.majorIndex) = QAnalogue.qFactorial q n := by
  rw [sum_pow_majorIndex, QAnalogue.qFactorial_eq_prod_Icc]
  simp_rw [QAnalogue.qInt_def]

/-- Inversion-count generating function expressed as `QAnalogue.qFactorial q n` over any
commutative semiring `R`. -/
theorem sum_pow_invCount_eq_qFactorial {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ invCount σ) = QAnalogue.qFactorial q n := by
  rw [sum_pow_invCount, QAnalogue.qFactorial_eq_prod_Icc]
  simp_rw [QAnalogue.qInt_def]

/-- Generating-polynomial form of MacMahon's equidistribution theorem:
$\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{maj}(\sigma)} =
\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{inv}(\sigma)}$ over any commutative semiring `R`. -/
theorem sum_pow_majorIndex_eq_sum_pow_invCount {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ σ.majorIndex) = ∑ σ : Perm (Fin n), q ^ invCount σ := by
  rw [sum_pow_majorIndex, sum_pow_invCount]

/-- **MacMahon's equidistribution theorem** (fiberwise cardinality form): for all `n, k : ℕ`, the
number of permutations in `Perm (Fin n)` with `majorIndex = k` equals the number with
`invCount = k`. -/
theorem card_filter_majorIndex_eq_card_filter_invCount (n k : ℕ) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.majorIndex = k).card =
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ invCount σ = k).card := by
  have hpoly := congrArg (fun p : Polynomial ℕ ↦ p.coeff k)
    (sum_pow_majorIndex_eq_sum_pow_invCount (Polynomial.X : Polynomial ℕ) n)
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.sum_boole, eq_comm]
    using hpoly

end CarlitzInsertion

end PaperLib.Equiv.Perm

/-! ### Classical Mahonian numbers and total permutation inversions -/

namespace PaperLib.Nat

open _root_.Equiv (Perm)

section Mahonian

/-- The classical Mahonian number $i(n, k)$, counting permutations $\sigma \in \mathfrak{S}_n$
with `PaperLib.Equiv.Perm.invCount σ = k`. -/
def mahonian (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Perm (Fin n) ↦ PaperLib.Equiv.Perm.invCount σ = k).card

/-- Definitional expansion of `PaperLib.Nat.mahonian`. -/
theorem mahonian_def (n k : ℕ) :
    mahonian n k =
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ PaperLib.Equiv.Perm.invCount σ = k).card := by
  rfl

/-- Characterization of `PaperLib.Nat.mahonian` in terms of `Equiv.Perm.majorIndex`. -/
theorem mahonian_eq_card_filter_majorIndex (n k : ℕ) :
    mahonian n k =
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.majorIndex = k).card := by
  rw [mahonian_def, PaperLib.Equiv.Perm.card_filter_majorIndex_eq_card_filter_invCount]

/-- Base evaluation `mahonian 0 0 = 1`. -/
@[simp, grind =]
theorem mahonian_zero_zero : mahonian 0 0 = 1 := by
  simp [mahonian_def, Finset.univ_unique]

/-- Boundary vanishing `mahonian 0 (k + 1) = 0`. -/
@[simp, grind =]
theorem mahonian_zero_succ (k : ℕ) : mahonian 0 (k + 1) = 0 := by
  rw [mahonian_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _
  simp

/-- For every `n : ℕ`, `mahonian n 0 = 1` (attained uniquely at the identity permutation). -/
theorem mahonian_zero_right (n : ℕ) : mahonian n 0 = 1 := by
  have heq :
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ PaperLib.Equiv.Perm.invCount σ = 0) = {1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      PaperLib.Equiv.Perm.invCount_eq_zero_iff]
  rw [mahonian_def, heq, Finset.card_singleton]

/-- Vanishing of `mahonian n k` whenever `n.choose 2 < k`. -/
theorem mahonian_eq_zero_of_lt {n k : ℕ} (hk : n.choose 2 < k) : mahonian n k = 0 := by
  rw [mahonian_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hσ
  have hle := PaperLib.Equiv.Perm.invCount_le_choose_two σ
  omega

/-- Palindromic symmetry of Mahonian numbers: for $k \le \binom{n}{2}$,
$i(n, \binom{n}{2} - k) = i(n, k)$. -/
theorem mahonian_sub {n k : ℕ} (hk : k ≤ n.choose 2) :
    mahonian n (n.choose 2 - k) = mahonian n k := by
  rw [mahonian_def, mahonian_def]
  refine Finset.card_bij (fun σ _ ↦ (Fin.revPerm : Perm (Fin n)) * σ) ?_ ?_ ?_
  · intro σ hσ
    have hinv := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [PaperLib.Equiv.Perm.invCount_revPerm_mul]
    omega
  · intro _ _ _ _ h
    exact mul_left_cancel h
  · intro τ hτ
    have hinv := (Finset.mem_filter.mp hτ).2
    refine ⟨(Fin.revPerm : Perm (Fin n)) * τ,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [PaperLib.Equiv.Perm.invCount_revPerm_mul]
      omega
    · ext i
      simp [_root_.Equiv.Perm.mul_apply]

/-- For every `n : ℕ`, `mahonian n (n.choose 2) = 1` (attained uniquely at `Fin.revPerm`). -/
theorem mahonian_choose_two (n : ℕ) : mahonian n (n.choose 2) = 1 := by
  have h := mahonian_sub (n := n) (k := 0) (_root_.Nat.zero_le _)
  rw [_root_.Nat.sub_zero, mahonian_zero_right] at h
  exact h

/-- Generating polynomial of Mahonian numbers: over any commutative semiring `R`,
$\sum_{k = 0}^{\binom{n}{2}} i(n, k) q^k = \prod_{d = 1}^n \sum_{j = 0}^{d - 1} q^j$. -/
theorem sum_mahonian_mul_pow_eq_prod {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n.choose 2 + 1), (mahonian n k : R) * q ^ k) =
      ∏ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range d, q ^ j := by
  rw [← PaperLib.Equiv.Perm.sum_pow_invCount q n]
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Perm (Fin n))),
      PaperLib.Equiv.Perm.invCount σ ∈ Finset.range (n.choose 2 + 1) := by
    intro σ _
    exact Finset.mem_range.mpr
      (_root_.Nat.lt_succ_of_le (PaperLib.Equiv.Perm.invCount_le_choose_two σ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∀ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ PaperLib.Equiv.Perm.invCount σ = k),
      q ^ PaperLib.Equiv.Perm.invCount σ = q ^ k := fun _ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mahonian_def]

/-- Generating polynomial of Mahonian numbers expressed as `QAnalogue.qFactorial q n`. -/
theorem sum_mahonian_mul_pow_eq_qFactorial {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n.choose 2 + 1), (mahonian n k : R) * q ^ k) =
      QAnalogue.qFactorial q n := by
  rw [sum_mahonian_mul_pow_eq_prod, QAnalogue.qFactorial_eq_prod_Icc]
  simp_rw [QAnalogue.qInt_def]

/-- Row-sum identity for Mahonian numbers:
$\sum_{k = 0}^{\binom{n}{2}} i(n, k) = n!$. -/
theorem sum_mahonian_eq_factorial (n : ℕ) :
    ∑ k ∈ Finset.range (n.choose 2 + 1), mahonian n k = n.factorial := by
  simpa using sum_mahonian_mul_pow_eq_qFactorial (1 : ℕ) n

private lemma coeff_sum_pow_invCount_eq_mahonian (n k : ℕ) :
    (∑ σ : Perm (Fin n), (Polynomial.X : Polynomial ℕ) ^ PaperLib.Equiv.Perm.invCount σ).coeff k =
      mahonian n k := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [mahonian_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs with h1 h2 h2 <;> try rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1

/-- Step recurrence for Mahonian numbers:
$i(n + 1, k) = \sum_{\substack{0 \le j \le n \\ j \le k}} i(n, k - j)$. -/
theorem mahonian_succ_rec (n k : ℕ) :
    mahonian (n + 1) k = ∑ j ∈ Finset.range (n + 1) with j ≤ k, mahonian n (k - j) := by
  have hprod :
      (∑ σ : Perm (Fin (n + 1)),
        (Polynomial.X : Polynomial ℕ) ^ PaperLib.Equiv.Perm.invCount σ) =
      (∑ τ : Perm (Fin n), (Polynomial.X : Polynomial ℕ) ^ PaperLib.Equiv.Perm.invCount τ) *
        ∑ j ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℕ) ^ j := by
    rw [PaperLib.Equiv.Perm.sum_pow_invCount, PaperLib.Equiv.Perm.sum_pow_invCount,
      Finset.prod_Icc_succ_top (_root_.Nat.succ_pos n)]
  have hcoeff := congrArg (fun p : Polynomial ℕ ↦ p.coeff k) hprod
  rw [coeff_sum_pow_invCount_eq_mahonian, Finset.mul_sum, Polynomial.finsetSum_coeff] at hcoeff
  have hinner : ∀ j ∈ Finset.range (n + 1),
      ((∑ τ : Perm (Fin n), (Polynomial.X : Polynomial ℕ) ^ PaperLib.Equiv.Perm.invCount τ) *
        (Polynomial.X : Polynomial ℕ) ^ j).coeff k =
        if j ≤ k then mahonian n (k - j) else 0 := by
    intro j _
    rw [Polynomial.coeff_mul_X_pow', coeff_sum_pow_invCount_eq_mahonian]
  rw [hcoeff, Finset.sum_congr rfl hinner, Finset.sum_filter]

/-- Longitudinal interval recurrence for Mahonian numbers: for $1 \le n$ and $k \le \binom{n}{2}$,
$i(n, k) = \sum_{j = k + 1 - n}^{\min(k, \binom{n - 1}{2})} i(n - 1, j)$. -/
theorem mahonian_Icc_rec {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n.choose 2) :
    mahonian n k =
      ∑ j ∈ Finset.Icc (k + 1 - n) (min k ((n - 1).choose 2)), mahonian (n - 1) j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [_root_.Nat.add_sub_cancel, mahonian_succ_rec]
  have hbij : (∑ j ∈ Finset.range (m + 1) with j ≤ k, mahonian m (k - j)) =
      ∑ j ∈ Finset.Icc (k + 1 - (m + 1)) k, mahonian m j := by
    refine Finset.sum_bij (fun r _ ↦ k - r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      rw [Finset.mem_filter] at hr₁ hr₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨k - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  have hsub : Finset.Icc (k + 1 - (m + 1)) (min k (m.choose 2)) ⊆
      Finset.Icc (k + 1 - (m + 1)) k := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, hj.2.trans (min_le_left _ _)⟩
  have hzero : ∀ j ∈ Finset.Icc (k + 1 - (m + 1)) k,
      j ∉ Finset.Icc (k + 1 - (m + 1)) (min k (m.choose 2)) → mahonian m j = 0 := by
    intro j hj hnot
    rw [Finset.mem_Icc] at hj hnot
    apply mahonian_eq_zero_of_lt
    by_contra hle
    exact hnot ⟨hj.1, le_min hj.2 (not_lt.mp hle)⟩
  have _hk_le : k + 1 - (m + 1) ≤ m.choose 2 := by
    have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
      simpa [_root_.Nat.choose_one_right, add_comm] using _root_.Nat.choose_succ_succ m 1
    omega
  rw [hbij, Finset.sum_subset hsub hzero]

/-- Integer-cutoff form of the longitudinal Mahonian recurrence: for $1 \le n$ and
$k \le \binom{n}{2}$,
$i(n, k) = \sum_{j = \max(0, k - n + 1)}^{\min(k, \binom{n - 1}{2})} i(n - 1, j)$. -/
theorem mahonian_Icc_rec_int {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n.choose 2) :
    mahonian n k =
      ∑ j ∈ Finset.Icc (Int.toNat (max 0 ((k : ℤ) - n + 1))) (min k ((n - 1).choose 2)),
        mahonian (n - 1) j := by
  have heq : Int.toNat (max 0 ((k : ℤ) - n + 1)) = k + 1 - n := by omega
  rw [heq]
  exact mahonian_Icc_rec hn hk

end Mahonian

/-! ### Total permutation inversions -/

section TotalInversions

/-- The total number of inversions $\mathcal{A}_n = \sum_{\sigma \in \mathfrak{S}_n}
\mathrm{inv}(\sigma)$ across all permutations in `Equiv.Perm (Fin n)`. -/
def totalPermInversions (n : ℕ) : ℕ :=
  ∑ σ : Perm (Fin n), PaperLib.Equiv.Perm.invCount σ

/-- Definitional expansion of `PaperLib.Nat.totalPermInversions`. -/
theorem totalPermInversions_def (n : ℕ) :
    totalPermInversions n = ∑ σ : Perm (Fin n), PaperLib.Equiv.Perm.invCount σ := by rfl

/-- Total permutation inversions at `n = 0`: `totalPermInversions 0 = 0`. -/
@[simp, grind =]
theorem totalPermInversions_zero : totalPermInversions 0 = 0 := by
  simp [totalPermInversions_def, Finset.univ_unique]

/-- Total permutation inversions at `n = 1`: `totalPermInversions 1 = 0`. -/
@[simp, grind =]
theorem totalPermInversions_one : totalPermInversions 1 = 0 := by
  simp [totalPermInversions_def, Finset.univ_unique]

/-- Double-sum evaluation of `PaperLib.Nat.totalPermInversions`:
$2 \mathcal{A}_n = n! \binom{n}{2}$. -/
theorem two_mul_totalPermInversions (n : ℕ) :
    2 * totalPermInversions n = n.factorial * n.choose 2 := by
  have hrev : totalPermInversions n =
      ∑ σ : Perm (Fin n), PaperLib.Equiv.Perm.invCount ((Fin.revPerm : Perm (Fin n)) * σ) :=
    (Fintype.sum_equiv (_root_.Equiv.mulLeft (Fin.revPerm : Perm (Fin n))) _ _ fun _ ↦ rfl).symm
  calc 2 * totalPermInversions n
      = (∑ σ : Perm (Fin n), PaperLib.Equiv.Perm.invCount ((Fin.revPerm : Perm (Fin n)) * σ)) +
          (∑ σ : Perm (Fin n), PaperLib.Equiv.Perm.invCount σ) := by
          rw [two_mul]
          nth_rw 1 [hrev]
          rw [totalPermInversions_def]
    _ = ∑ σ : Perm (Fin n),
          (PaperLib.Equiv.Perm.invCount ((Fin.revPerm : Perm (Fin n)) * σ) +
            PaperLib.Equiv.Perm.invCount σ) :=
          Finset.sum_add_distrib.symm
    _ = ∑ _σ : Perm (Fin n), n.choose 2 :=
          Finset.sum_congr rfl fun σ _ ↦ PaperLib.Equiv.Perm.invCount_revPerm_mul_add σ
    _ = n.factorial * n.choose 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- Closed-form formula $\mathcal{A}_n = n! \binom{n}{2} / 2$ for all `n : ℕ`. -/
theorem totalPermInversions_eq_factorial_mul_choose_div (n : ℕ) :
    totalPermInversions n = n.factorial * n.choose 2 / 2 := by
  rw [← two_mul_totalPermInversions n, _root_.Nat.mul_div_right _ (by decide)]

/-- Closed-form formula $\mathcal{A}_n = (n! / 2) \binom{n}{2}$ for $2 \le n$. -/
theorem totalPermInversions_eq_factorial_div_mul_choose {n : ℕ} (hn : 2 ≤ n) :
    totalPermInversions n = (n.factorial / 2) * n.choose 2 := by
  have hdvd : 2 ∣ n.factorial := _root_.Nat.dvd_factorial (by decide) hn
  rw [totalPermInversions_eq_factorial_mul_choose_div, _root_.Nat.div_mul_right_comm hdvd]

/-- Step recurrence $\mathcal{A}_{n + 1} = (n + 1)! \, n / 2 + (n + 1) \mathcal{A}_n$
for $1 \le n$. -/
theorem totalPermInversions_succ {n : ℕ} (hn : 1 ≤ n) :
    totalPermInversions (n + 1) = (n + 1).factorial * n / 2 + (n + 1) * totalPermInversions n := by
  have hdvd : 2 ∣ (n + 1).factorial * n :=
    dvd_mul_of_dvd_left (_root_.Nat.dvd_factorial (by decide) (by omega)) n
  have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
    simpa [_root_.Nat.choose_one_right, add_comm] using _root_.Nat.choose_succ_succ n 1
  have htwo : 2 * totalPermInversions (n + 1) =
      2 * ((n + 1).factorial * n / 2 + (n + 1) * totalPermInversions n) := by
    calc 2 * totalPermInversions (n + 1)
        = (n + 1).factorial * (n + 1).choose 2 := two_mul_totalPermInversions (n + 1)
      _ = (n + 1).factorial * (n.choose 2 + n) := by rw [hchoose]
      _ = (n + 1).factorial * n + (n + 1) * (n.factorial * n.choose 2) := by
          rw [_root_.Nat.factorial_succ]
          ring
      _ = 2 * ((n + 1).factorial * n / 2) + (n + 1) * (2 * totalPermInversions n) := by
          rw [_root_.Nat.mul_div_cancel' hdvd, two_mul_totalPermInversions n]
      _ = 2 * ((n + 1).factorial * n / 2 + (n + 1) * totalPermInversions n) := by ring
  omega

/-- Moment expansion of `PaperLib.Nat.totalPermInversions` in terms of `PaperLib.Nat.mahonian`:
$\mathcal{A}_n = \sum_{k = 0}^{\binom{n}{2}} k \cdot i(n, k)$. -/
theorem totalPermInversions_eq_sum_mahonian (n : ℕ) :
    totalPermInversions n = ∑ k ∈ Finset.range (n.choose 2 + 1), k * mahonian n k := by
  rw [totalPermInversions_def]
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Perm (Fin n))),
      PaperLib.Equiv.Perm.invCount σ ∈ Finset.range (n.choose 2 + 1) := by
    intro σ _
    exact Finset.mem_range.mpr
      (_root_.Nat.lt_succ_of_le (PaperLib.Equiv.Perm.invCount_le_choose_two σ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∀ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ PaperLib.Equiv.Perm.invCount σ = k),
      PaperLib.Equiv.Perm.invCount σ = k := fun _ hσ ↦ (Finset.mem_filter.mp hσ).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm, mahonian_def]

end TotalInversions

/-! ### Concrete witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

-- Concrete Mahonian witnesses on `Fin 3`: `mahonian 3 2 = 2` and `mahonian 3 4 = 0`.
example : mahonian 3 2 = 2 ∧ mahonian 3 4 = 0 := by
  refine ⟨?_, mahonian_eq_zero_of_lt (by decide : _root_.Nat.choose 3 2 < 4)⟩
  have hm2_0 : mahonian 2 0 = 1 := mahonian_zero_right 2
  have hm2_1 : mahonian 2 1 = 1 := mahonian_choose_two 2
  have hm2_2 : mahonian 2 2 = 0 :=
    mahonian_eq_zero_of_lt (by decide : _root_.Nat.choose 2 2 < 2)
  rw [mahonian_succ_rec]
  have hset : (Finset.range 3).filter (· ≤ 2) = {0, 1, 2} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hm2_2, hm2_1, hm2_0]
  decide

-- Concrete Mahonian and total-inversion witnesses on `Fin 4`:
-- `mahonian 4 3 = 6` and `totalPermInversions 4 = 72`.
example : mahonian 4 3 = 6 ∧ totalPermInversions 4 = 72 := by
  refine ⟨?_, ?_⟩
  · have hm3_0 : mahonian 3 0 = 1 := mahonian_zero_right 3
    have hm3_2 : mahonian 3 2 = 2 := by
      have hm2_0 : mahonian 2 0 = 1 := mahonian_zero_right 2
      have hm2_1 : mahonian 2 1 = 1 := mahonian_choose_two 2
      have hm2_2 : mahonian 2 2 = 0 :=
        mahonian_eq_zero_of_lt (by decide : _root_.Nat.choose 2 2 < 2)
      rw [mahonian_succ_rec]
      have hset : (Finset.range 3).filter (· ≤ 2) = {0, 1, 2} := by decide
      rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hm2_2, hm2_1, hm2_0]
      decide
    have hm3_1 : mahonian 3 1 = 2 := by
      have h := mahonian_sub (n := 3) (k := 1) (by decide)
      rw [show _root_.Nat.choose 3 2 - 1 = 2 by decide, hm3_2] at h
      exact h.symm
    have hm3_3 : mahonian 3 3 = 1 := mahonian_choose_two 3
    rw [mahonian_succ_rec]
    have hset : (Finset.range 4).filter (· ≤ 3) = {0, 1, 2, 3} := by decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hm3_0, hm3_1, hm3_2, hm3_3]
    decide
  · rw [totalPermInversions_eq_factorial_mul_choose_div]
    decide

end Witnesses

end PaperLib.Nat

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)

-- Concrete `invCount` witnesses on `Fin 3` and `Fin 4`.
example :
    invCount (_root_.Equiv.swap (0 : Fin 3) 1 * _root_.Equiv.swap 1 2) = 2 ∧
      invCount (Fin.revPerm : Perm (Fin 3)) = 3 ∧
      invCount (_root_.Equiv.swap (0 : Fin 4) 2) = 3 := by
  refine ⟨?_, by simp, ?_⟩ <;> rw [invCount_eq_card_filter] <;> decide

end PaperLib.Equiv.Perm
