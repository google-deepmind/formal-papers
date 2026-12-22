module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Eulerian Numbers and Permutation Ascents

This module defines the Eulerian numbers $\left\langle \begin{matrix} n \\ k \end{matrix}
\right\rangle$ via their Pascal-type triangular recurrence, establishes their boundary values,
diagonal evaluation, positivity, row symmetry, and factorial row sums, and proves their classical
combinatorial characterization as the number of permutations in $S_n$ with exactly $k$ ascents
(Graham--Knuth--Patashnik, *Concrete Mathematics*, §6.2).

## Main declarations

- `Nat.eulerian`: the Eulerian number $\left\langle \begin{matrix} n \\ k \end{matrix}
  \right\rangle$ defined by the triangular recurrence
  $\left\langle \begin{matrix} n + 1 \\ k + 1 \end{matrix} \right\rangle =
  (k + 2) \left\langle \begin{matrix} n \\ k + 1 \end{matrix} \right\rangle +
  (n - k) \left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle$.
- `Nat.eulerian_zero_zero`, `Nat.eulerian_zero_succ`, `Nat.eulerian_succ_zero`,
  `Nat.eulerian_succ_succ`, `Nat.eulerian_one_zero`: base values and triangular recurrence.
- `Nat.eulerian_eq_zero_of_ge`, `Nat.eulerian_eq_zero_of_lt`, `Nat.eulerian_diag`,
  `Nat.eulerian_pos`, `Nat.eulerian_symm`: upper-triangular vanishing, diagonal value $1$,
  strict positivity for $k < n$, and reflection symmetry
  $\left\langle \begin{matrix} n \\ n - 1 - k \end{matrix} \right\rangle =
  \left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle$.
- `Nat.sum_eulerian_range_succ`, `Nat.sum_eulerian_eq_factorial`: row sum identity
  $\sum_{k < n} \left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle = n!$ for $n > 0$.
- `Nat.permAscents`, `Nat.eulerian_eq_card_permAscents`: the ascent count of a permutation in
  $S_n$ and the combinatorial identity
  $\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle =
  \#\{\sigma \in S_n : \mathrm{asc}(\sigma) = k\}$ for $n > 0$.

## References

* Grzegorz Rządkowski, *Normalized logistic wavelets: Applications to COVID-19 data in Italy*,
  arXiv:2305.05620 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Nat

/-! ### Eulerian numbers and triangular identities -/

/-- The Eulerian number $\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle$, counting
permutations of $\{0, \dots, n - 1\}$ with $k$ ascents (for $n \ge 1$), defined recursively by
$\left\langle \begin{matrix} 0 \\ 0 \end{matrix} \right\rangle = 1$,
$\left\langle \begin{matrix} 0 \\ k + 1 \end{matrix} \right\rangle = 0$,
$\left\langle \begin{matrix} n + 1 \\ 0 \end{matrix} \right\rangle = 1$, and
$\left\langle \begin{matrix} n + 1 \\ k + 1 \end{matrix} \right\rangle =
(k + 2)\left\langle \begin{matrix} n \\ k + 1 \end{matrix} \right\rangle +
(n - k)\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle$. -/
@[expose] def eulerian : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k

/-- Base value $\left\langle \begin{matrix} 0 \\ 0 \end{matrix} \right\rangle = 1$. -/
@[simp, grind =]
theorem eulerian_zero_zero : eulerian 0 0 = 1 :=
  rfl

/-- Top-row vanishing $\left\langle \begin{matrix} 0 \\ k + 1 \end{matrix} \right\rangle = 0$. -/
@[simp, grind =]
theorem eulerian_zero_succ (k : ℕ) : eulerian 0 (k + 1) = 0 :=
  rfl

/-- Left-edge evaluation $\left\langle \begin{matrix} n + 1 \\ 0 \end{matrix} \right\rangle = 1$. -/
@[simp, grind =]
theorem eulerian_succ_zero (n : ℕ) : eulerian (n + 1) 0 = 1 :=
  rfl

/-- Triangular Pascal-type recurrence
$\left\langle \begin{matrix} n + 1 \\ k + 1 \end{matrix} \right\rangle =
(k + 2)\left\langle \begin{matrix} n \\ k + 1 \end{matrix} \right\rangle +
(n - k)\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle$. -/
@[simp, grind =]
theorem eulerian_succ_succ (n k : ℕ) :
    eulerian (n + 1) (k + 1) = (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k :=
  rfl

/-- Evaluation $\left\langle \begin{matrix} 1 \\ 0 \end{matrix} \right\rangle = 1$. -/
theorem eulerian_one_zero : eulerian 1 0 = 1 :=
  rfl

private theorem eulerian_self_zero (n : ℕ) : eulerian n 0 = 1 := by
  cases n <;> rfl

/-- For $n > 0$ and $n \le k$, the Eulerian number
$\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle$ vanishes. -/
theorem eulerian_eq_zero_of_ge {n k : ℕ} (hn : 0 < n) (hk : n ≤ k) : eulerian n k = 0 := by
  induction n generalizing k with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hmj : m ≤ j := Nat.le_of_succ_le_succ hk
    rw [eulerian_succ_succ, Nat.sub_eq_zero_of_le hmj, zero_mul, add_zero]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [ih hm (Nat.le_succ_of_le hmj), mul_zero]

/-- For $n < k$, the Eulerian number
$\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle$ vanishes
for all $n \in \mathbb{N}$. -/
theorem eulerian_eq_zero_of_lt {n k : ℕ} (hk : n < k) : eulerian n k = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact eulerian_zero_succ j
  · exact eulerian_eq_zero_of_ge hn (Nat.le_of_lt hk)

private theorem eulerian_succ_self (m : ℕ) : eulerian (m + 1) m = 1 := by
  induction m with
  | zero => rfl
  | succ j ih =>
    rw [eulerian_succ_succ, eulerian_eq_zero_of_ge (Nat.succ_pos j) le_rfl]
    simp [ih]

/-- Right-diagonal evaluation
$\left\langle \begin{matrix} n \\ n - 1 \end{matrix} \right\rangle = 1$ for $n > 0$. -/
theorem eulerian_diag {n : ℕ} (hn : 0 < n) : eulerian n (n - 1) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact eulerian_succ_self m

/-- Strict positivity $\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle > 0$
whenever $k < n$. -/
theorem eulerian_pos {n k : ℕ} (hk : k < n) : 0 < eulerian n k := by
  induction n generalizing k with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hjm : j < m := Nat.lt_of_succ_lt_succ hk
      rw [eulerian_succ_succ]
      exact Nat.add_pos_right _ (Nat.mul_pos (Nat.sub_pos_of_lt hjm) (ih hjm))

private theorem eulerian_succ_sub_self (m k : ℕ) (hk : k ≤ m) :
    eulerian (m + 1) (m - k) = eulerian (m + 1) k := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    rfl
  | succ j ih =>
    cases k with
    | zero =>
      simp [eulerian_succ_self, eulerian_eq_zero_of_lt (Nat.lt_succ_self j)]
    | succ r =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hrj
      · simp [eulerian_succ_self, eulerian_eq_zero_of_lt (Nat.lt_succ_self r)]
      · set s := j - r - 1
        have hs0 : j - (r + 1) = s := by omega
        have hs1 : s + 1 = j - r := by omega
        have hs2 : j + 1 - (r + 1) = s + 1 := by omega
        have hsr : j + 1 - s = r + 2 := by omega
        have hsr2 : s + 2 = j + 1 - r := by omega
        rw [hs2, eulerian_succ_succ, hsr2, hsr, hs1, ← hs0,
          ih (r + 1) (Nat.succ_le_of_lt hrj), ih r (Nat.le_of_lt hrj),
          eulerian_succ_succ (j + 1) r]
        ring

/-- Reflection symmetry
$\left\langle \begin{matrix} n \\ n - 1 - k \end{matrix} \right\rangle =
\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle$ for all $k < n$. -/
theorem eulerian_symm {n k : ℕ} (hk : k < n) : eulerian n (n - 1 - k) = eulerian n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact eulerian_succ_sub_self m k (Nat.lt_succ_iff.mp hk)

/-- Row sum identity
$\sum_{k = 0}^{n} \left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle = n!$
valid for all $n \in \mathbb{N}$ (including $n = 0$). -/
theorem sum_eulerian_range_succ (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), eulerian n k = n ! := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ k ∈ Finset.range (m + 2), eulerian (m + 1) k =
        1 + ∑ k ∈ Finset.range (m + 1),
          ((k + 2) * eulerian m (k + 1) + (m - k) * eulerian m k) := by
      rw [Finset.sum_range_succ', eulerian_succ_zero, add_comm]
      simp [eulerian_succ_succ]
    have h1 : ∑ k ∈ Finset.range (m + 1), (k + 2) * eulerian m (k + 1) =
        ∑ k ∈ Finset.range (m + 1), (k + 1) * eulerian m k - 1 := by
      have hshift : ∑ k ∈ Finset.range (m + 1), (k + 1) * eulerian m k =
          1 + ∑ k ∈ Finset.range m, (k + 2) * eulerian m (k + 1) := by
        rw [Finset.sum_range_succ', zero_add, one_mul, eulerian_self_zero, add_comm]
      have htop : ∑ k ∈ Finset.range (m + 1), (k + 2) * eulerian m (k + 1) =
          ∑ k ∈ Finset.range m, (k + 2) * eulerian m (k + 1) := by
        rw [Finset.sum_range_succ, eulerian_eq_zero_of_lt (Nat.lt_succ_self m), mul_zero, add_zero]
      omega
    have hpos : 1 ≤ ∑ k ∈ Finset.range (m + 1), (k + 1) * eulerian m k := by
      rw [Finset.sum_range_succ', eulerian_self_zero]
      omega
    have hcombine : ∑ k ∈ Finset.range (m + 1),
        ((k + 1) * eulerian m k + (m - k) * eulerian m k) =
        (m + 1) * ∑ k ∈ Finset.range (m + 1), eulerian m k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcoeff : (k + 1) + (m - k) = m + 1 := by omega
      calc (k + 1) * eulerian m k + (m - k) * eulerian m k
          = ((k + 1) + (m - k)) * eulerian m k := (Nat.add_mul _ _ _).symm
        _ = (m + 1) * eulerian m k := by rw [hcoeff]
    calc ∑ k ∈ Finset.range (m + 2), eulerian (m + 1) k
        = (1 + ∑ k ∈ Finset.range (m + 1), (k + 2) * eulerian m (k + 1)) +
            ∑ k ∈ Finset.range (m + 1), (m - k) * eulerian m k := by
          rw [hsplit, Finset.sum_add_distrib, add_assoc]
      _ = ∑ k ∈ Finset.range (m + 1), (k + 1) * eulerian m k +
            ∑ k ∈ Finset.range (m + 1), (m - k) * eulerian m k := by
          rw [h1, Nat.add_sub_of_le hpos]
      _ = ∑ k ∈ Finset.range (m + 1),
            ((k + 1) * eulerian m k + (m - k) * eulerian m k) :=
          Finset.sum_add_distrib.symm
      _ = (m + 1) * ∑ k ∈ Finset.range (m + 1), eulerian m k := hcombine
      _ = (m + 1) * m ! := by rw [ih]
      _ = (m + 1)! := (Nat.factorial_succ m).symm

/-- Classical row sum identity
$\sum_{k < n} \left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle = n!$
for every positive integer $n > 0$. -/
theorem sum_eulerian_eq_factorial {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.range n, eulerian n k = n ! := by
  rcases n with _ | m
  · exact absurd hn (Nat.lt_irrefl 0)
  · rw [← sum_eulerian_range_succ (m + 1), Finset.sum_range_succ (n := m + 1),
      eulerian_eq_zero_of_ge (Nat.succ_pos m) le_rfl, add_zero]

/-! ### Permutation ascents and combinatorial interpretation -/

/-- The number of ascents of a permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, n)$, defined
as the number of indices $i \in \{0, \dots, n - 2\}$ with $\sigma(i) < \sigma(i + 1)$. -/
@[expose] def permAscents {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin (n - 1) =>
    σ ⟨i.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt)⟩ <
      σ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩).card

/-- Definitional unfolding of `Nat.permAscents`. -/
theorem permAscents_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permAscents σ =
      (Finset.univ.filter fun i : Fin (n - 1) =>
        σ ⟨i.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt)⟩ <
          σ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩).card :=
  rfl

/-- Every permutation of `Fin 0` has `0` ascents. -/
@[simp, grind =]
theorem permAscents_zero (σ : Equiv.Perm (Fin 0)) : permAscents σ = 0 := by
  simp [permAscents_def]

/-- For a permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}(n + 1))$, `permAscents σ` counts
indices $i \in \mathrm{Fin}\, n$ with $\sigma(i.\mathrm{castSucc}) < \sigma(i.\mathrm{succ})$. -/
theorem permAscents_succ_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    permAscents σ = (Finset.univ.filter fun i : Fin n => σ i.castSucc < σ i.succ).card :=
  rfl

/-- Every permutation of `Fin n` with $n > 0$ has strictly fewer than $n$ ascents. -/
theorem permAscents_lt {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : permAscents σ < n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [permAscents_succ_eq]
  exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))

private def placeLast {n : ℕ} (p : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (finRotate (n + 1)).trans p.cycleRange.symm

private theorem placeLast_last {n : ℕ} (p : Fin (n + 1)) :
    placeLast p (Fin.last n) = p := by
  simp [placeLast]

private theorem placeLast_castSucc {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    placeLast p j.castSucc = p.succAbove j := by
  simp [placeLast]

private theorem placeLast_symm_self {n : ℕ} (p : Fin (n + 1)) :
    (placeLast p).symm p = Fin.last n :=
  (placeLast p).symm_apply_eq.mpr (placeLast_last p).symm

private theorem placeLast_symm_succAbove {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    (placeLast p).symm (p.succAbove j) = j.castSucc :=
  (placeLast p).symm_apply_eq.mpr (placeLast_castSucc p j).symm

private def insertLast {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (placeLast p).symm.trans (Equiv.permCongr finSuccEquivLast.symm τ.optionCongr)

private theorem insertLast_apply_self {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    insertLast p τ p = Fin.last n := by
  simp [insertLast, placeLast_symm_self]

private theorem insertLast_apply_succAbove {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (j : Fin n) :
    insertLast p τ (p.succAbove j) = (τ j).castSucc := by
  simp [insertLast, placeLast_symm_succAbove]

private def insertLastEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun x := insertLast x.1 x.2
  invFun σ :=
    (σ.symm (Fin.last n),
      Equiv.removeNone (Equiv.permCongr finSuccEquivLast
        ((placeLast (σ.symm (Fin.last n))).trans σ)))
  left_inv := by
    rintro ⟨p, τ⟩
    have hp : (insertLast p τ).symm (Fin.last n) = p :=
      (insertLast p τ).symm_apply_eq.mpr (insertLast_apply_self p τ).symm
    refine Prod.ext hp (Equiv.ext fun j => ?_)
    simp only [hp]
    have hconj : Equiv.permCongr finSuccEquivLast ((placeLast p).trans (insertLast p τ)) =
        τ.optionCongr := by
      refine Equiv.ext fun x => ?_
      cases x with
      | none => simp [insertLast]
      | some i => simp [insertLast]
    rw [hconj, Equiv.removeNone_optionCongr]
  right_inv σ := by
    set p := σ.symm (Fin.last n)
    set ρ := Equiv.permCongr finSuccEquivLast ((placeLast p).trans σ)
    have hρnone : ρ none = none := by
      simp [ρ, p, placeLast_last]
    have hrem : (Equiv.removeNone ρ).optionCongr = ρ := by
      rw [map_equiv_removeNone ρ, hρnone, Equiv.swap_self]
      rfl
    refine Equiv.ext fun x => ?_
    simp only [insertLast, Equiv.trans_apply]
    rw [hrem]
    simp [ρ, p]

private theorem permAscents_insertLast_zero {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) :
    permAscents (insertLast (0 : Fin (m + 2)) τ) = permAscents τ := by
  rw [permAscents_succ_eq, permAscents_succ_eq]
  refine Finset.card_bij (fun i hi => i.pred (by
      intro h0
      subst h0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have h1 : (insertLast (0 : Fin (m + 2)) τ) (0 : Fin (m + 1)).castSucc = Fin.last (m + 1) :=
        insertLast_apply_self (0 : Fin (m + 2)) τ
      have h2 : (insertLast (0 : Fin (m + 2)) τ) (0 : Fin (m + 1)).succ = (τ 0).castSucc := by
        simpa using insertLast_apply_succAbove (0 : Fin (m + 2)) τ 0
      rw [h1, h2] at hi
      exact not_lt_of_ge (Fin.le_last _) hi)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      have h1 : (insertLast (0 : Fin (m + 2)) τ) (0 : Fin (m + 1)).castSucc = Fin.last (m + 1) :=
        insertLast_apply_self (0 : Fin (m + 2)) τ
      have h2 : (insertLast (0 : Fin (m + 2)) τ) (0 : Fin (m + 1)).succ = (τ 0).castSucc := by
        simpa using insertLast_apply_succAbove (0 : Fin (m + 2)) τ 0
      rw [h1, h2] at hi
      exact not_lt_of_ge (Fin.le_last _) hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    have hc : j.succ.castSucc = (0 : Fin (m + 2)).succAbove j.castSucc := by
      ext; simp
    have hs : j.succ.succ = (0 : Fin (m + 2)).succAbove j.succ := by
      ext; simp
    rw [hc, hs, insertLast_apply_succAbove, insertLast_apply_succAbove] at hi
    simpa using hi
  · intro i₁ _ i₂ _ h
    exact Fin.pred_inj.mp h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.succ, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.pred_succ j⟩⟩
    have hc : j.succ.castSucc = (0 : Fin (m + 2)).succAbove j.castSucc := by
      ext; simp
    have hs : j.succ.succ = (0 : Fin (m + 2)).succAbove j.succ := by
      ext; simp
    rw [hc, hs, insertLast_apply_succAbove, insertLast_apply_succAbove]
    simpa using hj

private theorem permAscents_insertLast_last {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) :
    permAscents (insertLast (Fin.last (m + 1)) τ) = permAscents τ + 1 := by
  rw [permAscents_succ_eq, permAscents_succ_eq]
  set S := Finset.univ.filter fun i : Fin (m + 1) =>
    insertLast (Fin.last (m + 1)) τ i.castSucc < insertLast (Fin.last (m + 1)) τ i.succ
  have hlastMem : Fin.last m ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hc : (Fin.last m).castSucc = (Fin.last (m + 1)).succAbove (Fin.last m) := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]
    have hs : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    rw [hc, hs, insertLast_apply_succAbove, insertLast_apply_self]
    exact Fin.castSucc_lt_last _
  rw [← Finset.card_erase_add_one hlastMem]
  congr 1
  refine Finset.card_bij (fun i hi =>
      i.castPred (fun hlast => (Finset.mem_erase.mp hi).1 hlast)) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, hmem⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    have hc : j.castSucc.castSucc = (Fin.last (m + 1)).succAbove j.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]
    have hs : j.castSucc.succ = (Fin.last (m + 1)).succAbove j.succ := by
      rw [← Fin.castSucc_succ, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]
    rw [hc, hs, insertLast_apply_succAbove, insertLast_apply_succAbove] at hmem
    simpa using hmem
  · intro i₁ _ i₂ _ h
    exact Fin.castPred_inj.mp h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.castSucc, ⟨Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Fin.castPred_castSucc (i := j)⟩⟩
    have hc : j.castSucc.castSucc = (Fin.last (m + 1)).succAbove j.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]
    have hs : j.castSucc.succ = (Fin.last (m + 1)).succAbove j.succ := by
      rw [← Fin.castSucc_succ, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]
    rw [hc, hs, insertLast_apply_succAbove, insertLast_apply_succAbove]
    simpa using hj

private theorem permAscents_insertLast_succ_castSucc {m : ℕ} (τ : Equiv.Perm (Fin (m + 1)))
    (r : Fin m) :
    permAscents (insertLast r.castSucc.succ τ) =
      permAscents τ + if τ r.castSucc < τ r.succ then 0 else 1 := by
  rw [permAscents_succ_eq, permAscents_succ_eq]
  set p := r.castSucc.succ
  set σ := insertLast p τ
  set S := Finset.univ.filter fun i : Fin (m + 1) => σ i.castSucc < σ i.succ
  set T := Finset.univ.filter fun j : Fin m => τ j.castSucc < τ j.succ
  have hrcMem : r.castSucc ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hc : r.castSucc.castSucc = p.succAbove r.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt p r.castSucc (Fin.lt_def.mpr (Nat.lt_succ_self r.val))]
    have hs : r.castSucc.succ = p := rfl
    rw [hc, hs, insertLast_apply_succAbove, insertLast_apply_self]
    exact Fin.castSucc_lt_last _
  have hrsNotMem : r.succ ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hc : r.succ.castSucc = p := by
      ext; simp [p]
    have hs : r.succ.succ = p.succAbove r.succ := by
      rw [Fin.succAbove_of_le_castSucc p r.succ (Fin.le_iff_val_le_val.mpr (le_refl _))]
    rw [hc, hs, insertLast_apply_self, insertLast_apply_succAbove]
    exact not_lt_of_ge (Fin.le_last _)
  have hS_eq : S.card = (S.erase r.castSucc).card + 1 := by
    rw [← Finset.card_erase_add_one hrcMem]
  have hT_eq : T.card = (T.erase r).card + if τ r.castSucc < τ r.succ then 1 else 0 := by
    split_ifs with hr
    · have hrMem : r ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      rw [← Finset.card_erase_add_one hrMem]
    · have hrNot : r ∉ T := by simp [T, hr]
      rw [Finset.erase_eq_of_notMem hrNot, add_zero]
  have hbij : (S.erase r.castSucc).card = (T.erase r).card := by
    refine Finset.card_bij (fun i hi =>
        if hlt : i.val < r.val then ⟨i.val, Nat.lt_trans hlt r.isLt⟩
        else ⟨i.val - 1, by
          have hne1 : i ≠ r.castSucc := (Finset.mem_erase.mp hi).1
          have hne2 : i ≠ r.succ := fun h => hrsNotMem (h ▸ (Finset.mem_erase.mp hi).2)
          have hneVal1 : i.val ≠ r.val := fun h => hne1 (Fin.ext h)
          have hneVal2 : i.val ≠ r.val + 1 := fun h => hne2 (Fin.ext h)
          omega⟩) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hne1, hmem⟩
      have hne2 : i ≠ r.succ := fun h => hrsNotMem (h ▸ hmem)
      have hneVal1 : i.val ≠ r.val := fun h => hne1 (Fin.ext h)
      have hneVal2 : i.val ≠ r.val + 1 := fun h => hne2 (Fin.ext h)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      split_ifs with hlt
      · set j : Fin m := ⟨i.val, Nat.lt_trans hlt r.isLt⟩
        have hc : i.castSucc = p.succAbove j.castSucc := by
          rw [Fin.succAbove_of_castSucc_lt p j.castSucc (Fin.lt_def.mpr (by dsimp [p, j]; omega))]
          ext; rfl
        have hs : i.succ = p.succAbove j.succ := by
          rw [Fin.succAbove_of_castSucc_lt p j.succ (Fin.lt_def.mpr (by dsimp [p, j]; omega))]
          ext; rfl
        rw [hc, hs, insertLast_apply_succAbove, insertLast_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff] at hmem
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
        intro hjr
        exact Nat.ne_of_lt hlt (congrArg Fin.val hjr)
      · set j : Fin m := ⟨i.val - 1, by omega⟩
        have hc : i.castSucc = p.succAbove j.castSucc := by
          rw [Fin.succAbove_of_le_castSucc p j.castSucc
            (Fin.le_iff_val_le_val.mpr (by dsimp [p, j]; omega))]
          ext; dsimp [j]; omega
        have hs : i.succ = p.succAbove j.succ := by
          rw [Fin.succAbove_of_le_castSucc p j.succ
            (Fin.le_iff_val_le_val.mpr (by dsimp [p, j]; omega))]
          ext; dsimp [j]; omega
        rw [hc, hs, insertLast_apply_succAbove, insertLast_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff] at hmem
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
        intro hjr
        have : i.val - 1 = r.val := congrArg Fin.val hjr
        omega
    · intro i₁ hi₁ i₂ hi₂ h
      have hne1 : i₁ ≠ r.castSucc := (Finset.mem_erase.mp hi₁).1
      have hne2 : i₁ ≠ r.succ := fun h0 => hrsNotMem (h0 ▸ (Finset.mem_erase.mp hi₁).2)
      have hne1' : i₂ ≠ r.castSucc := (Finset.mem_erase.mp hi₂).1
      have hne2' : i₂ ≠ r.succ := fun h0 => hrsNotMem (h0 ▸ (Finset.mem_erase.mp hi₂).2)
      have hv1 : i₁.val ≠ r.val := fun h0 => hne1 (Fin.ext h0)
      have hv2 : i₁.val ≠ r.val + 1 := fun h0 => hne2 (Fin.ext h0)
      have hv1' : i₂.val ≠ r.val := fun h0 => hne1' (Fin.ext h0)
      have hv2' : i₂.val ≠ r.val + 1 := fun h0 => hne2' (Fin.ext h0)
      split_ifs at h with h1 h2 h2
      · have hv := congrArg Fin.val h
        dsimp at hv
        exact Fin.ext hv
      · have hv := congrArg Fin.val h
        dsimp at hv
        omega
      · have hv := congrArg Fin.val h
        dsimp at hv
        omega
      · have hv := congrArg Fin.val h
        dsimp at hv
        exact Fin.ext (by omega)
    · intro j hj
      rcases Finset.mem_erase.mp hj with ⟨hjr, hmem⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hjrVal : j.val ≠ r.val := fun h => hjr (Fin.ext h)
      by_cases hlt : j.val < r.val
      · refine ⟨j.castSucc, ⟨Finset.mem_erase.mpr
          ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩⟩
        · intro h0
          exact hjr (Fin.castSucc_inj.mp h0)
        · have hc : j.castSucc.castSucc = p.succAbove j.castSucc := by
            rw [Fin.succAbove_of_castSucc_lt p j.castSucc (Fin.lt_def.mpr (by dsimp [p]; omega))]
          have hs : j.castSucc.succ = p.succAbove j.succ := by
            rw [← Fin.castSucc_succ,
              Fin.succAbove_of_castSucc_lt p j.succ (Fin.lt_def.mpr (by dsimp [p]; omega))]
          rw [hc, hs, insertLast_apply_succAbove, insertLast_apply_succAbove,
            Fin.castSucc_lt_castSucc_iff]
          exact hmem
        · simp [hlt]
      · refine ⟨j.succ, ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
          ?_⟩⟩
        · intro h0
          have : j.val + 1 = r.val := congrArg Fin.val h0
          omega
        · have hc : j.succ.castSucc = p.succAbove j.castSucc := by
            rw [Fin.castSucc_succ, Fin.succAbove_of_le_castSucc p j.castSucc
              (Fin.le_iff_val_le_val.mpr (by dsimp [p]; omega))]
          have hs : j.succ.succ = p.succAbove j.succ := by
            rw [Fin.succAbove_of_le_castSucc p j.succ
              (Fin.le_iff_val_le_val.mpr (by dsimp [p]; omega))]
          rw [hc, hs, insertLast_apply_succAbove, insertLast_apply_succAbove,
            Fin.castSucc_lt_castSucc_iff]
          exact hmem
        · have hnot : ¬ j.val + 1 < r.val := by omega
          simp [hnot]
  rw [hS_eq, hT_eq, hbij]
  split_ifs <;> omega

private theorem card_positions_preserve_ascents {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) :
    (Finset.univ.filter fun p : Fin (m + 2) =>
      permAscents (insertLast p τ) = permAscents τ).card = permAscents τ + 1 := by
  set P := Finset.univ.filter fun p : Fin (m + 2) =>
    permAscents (insertLast p τ) = permAscents τ
  have h0Mem : (0 : Fin (m + 2)) ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, permAscents_insertLast_zero τ⟩
  rw [← Finset.card_erase_add_one h0Mem]
  congr 1
  rw [permAscents_succ_eq]
  refine Finset.card_bij (fun p hp =>
      (p.pred (Finset.mem_erase.mp hp).1).castPred (fun hlast => by
        rcases Finset.mem_erase.mp hp with ⟨hp0, hpmem⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hpmem
        have hpeq : p = Fin.last (m + 1) := by
          rw [← Fin.succ_pred p hp0, hlast, Fin.succ_last]
        rw [hpeq, permAscents_insertLast_last] at hpmem
        omega)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hp0, hpmem⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hpmem
    obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hp0
    have hqNotLast : q ≠ Fin.last m := by
      intro hq
      subst hq
      rw [Fin.succ_last, permAscents_insertLast_last] at hpmem
      omega
    obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hqNotLast
    rw [permAscents_insertLast_succ_castSucc] at hpmem
    split_ifs at hpmem with hr
    · simpa [Finset.mem_filter] using hr
    · omega
  · intro p₁ hp₁ p₂ hp₂ h
    have hp1_0 : p₁ ≠ 0 := (Finset.mem_erase.mp hp₁).1
    have hp2_0 : p₂ ≠ 0 := (Finset.mem_erase.mp hp₂).1
    exact Fin.pred_inj.mp (Fin.castPred_inj.mp h)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨r.castSucc.succ, ⟨Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩⟩
    · simp [permAscents_insertLast_succ_castSucc, hr]
    · simp

private theorem card_positions_inc_ascents {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) :
    (Finset.univ.filter fun p : Fin (m + 2) =>
      permAscents (insertLast p τ) = permAscents τ + 1).card =
      (m + 1) - permAscents τ := by
  have hpart : ∀ p : Fin (m + 2),
      permAscents (insertLast p τ) = permAscents τ ∨
        permAscents (insertLast p τ) = permAscents τ + 1 := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp0
    · exact Or.inl (permAscents_insertLast_zero τ)
    · obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hp0
      rcases eq_or_ne q (Fin.last m) with rfl | hqlast
      · exact Or.inr (by simpa using permAscents_insertLast_last τ)
      · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hqlast
        rw [permAscents_insertLast_succ_castSucc]
        split_ifs <;> simp
  have hdisj : Disjoint
      (Finset.univ.filter fun p : Fin (m + 2) => permAscents (insertLast p τ) = permAscents τ)
      (Finset.univ.filter fun p : Fin (m + 2) =>
        permAscents (insertLast p τ) = permAscents τ + 1) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  have hunion :
      (Finset.univ.filter fun p : Fin (m + 2) => permAscents (insertLast p τ) = permAscents τ) ∪
      (Finset.univ.filter fun p : Fin (m + 2) =>
        permAscents (insertLast p τ) = permAscents τ + 1) = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hpart p
  have hcard :
      (Finset.univ.filter fun p : Fin (m + 2) =>
        permAscents (insertLast p τ) = permAscents τ).card +
      (Finset.univ.filter fun p : Fin (m + 2) =>
        permAscents (insertLast p τ) = permAscents τ + 1).card = m + 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpres := card_positions_preserve_ascents τ
  have hlt := permAscents_lt (Nat.succ_pos m) τ
  omega

private theorem card_permAscents_succ_succ (m k : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) => permAscents σ = k + 1).card =
      (k + 2) * (Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) =>
        permAscents τ = k + 1).card +
      (m + 1 - k) * (Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) =>
        permAscents τ = k).card := by
  have hequiv :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) => permAscents σ = k + 1).card =
      (Finset.univ.filter fun x : Fin (m + 2) × Equiv.Perm (Fin (m + 1)) =>
        permAscents (insertLast x.1 x.2) = k + 1).card := by
    refine Finset.card_bij (fun σ _ => (insertLastEquiv (m + 1)).symm σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have happ : insertLast ((insertLastEquiv (m + 1)).symm σ).1
          ((insertLastEquiv (m + 1)).symm σ).2 = σ :=
        (insertLastEquiv (m + 1)).apply_symm_apply σ
      rw [happ]
      exact hσ
    · intro σ₁ _ σ₂ _ h
      exact (insertLastEquiv (m + 1)).symm.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨insertLast x.1 x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
        (insertLastEquiv (m + 1)).symm_apply_apply x⟩
  rw [hequiv, Finset.card_filter, Fintype.sum_prod_type_right]
  have hinner : ∀ τ : Equiv.Perm (Fin (m + 1)),
      ∑ p : Fin (m + 2), (if permAscents (insertLast p τ) = k + 1 then 1 else 0) =
      (if permAscents τ = k + 1 then k + 2 else 0) +
        (if permAscents τ = k then m + 1 - k else 0) := by
    intro τ
    rw [← Finset.card_filter]
    by_cases h1 : permAscents τ = k + 1
    · have h2 : permAscents τ ≠ k := by omega
      split_ifs
      rw [add_zero, ← h1, card_positions_preserve_ascents τ, h1]
    · by_cases h2 : permAscents τ = k
      · split_ifs
        rw [zero_add, ← h2, card_positions_inc_ascents τ, h2]
      · split_ifs
        rw [add_zero, Finset.card_eq_zero]
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hp
        rcases eq_or_ne p 0 with rfl | hp0
        · rw [permAscents_insertLast_zero] at hp; exact h1 hp
        · obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hp0
          rcases eq_or_ne q (Fin.last m) with rfl | hqlast
          · rw [Fin.succ_last, permAscents_insertLast_last] at hp
            exact h2 (by omega)
          · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hqlast
            rw [permAscents_insertLast_succ_castSucc] at hp
            split_ifs at hp <;> omega
  simp_rw [hinner, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem card_permAscents_succ_zero (m : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => permAscents σ = 0).card = 1 := by
  induction m with
  | zero =>
    have huniv : (Finset.univ.filter fun σ : Equiv.Perm (Fin 1) => permAscents σ = 0) =
        Finset.univ := by
      ext σ
      simp [permAscents_def]
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rfl
  | succ j ih =>
    have hequiv :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (j + 2)) => permAscents σ = 0).card =
        (Finset.univ.filter fun x : Fin (j + 2) × Equiv.Perm (Fin (j + 1)) =>
          permAscents (insertLast x.1 x.2) = 0).card := by
      refine Finset.card_bij (fun σ _ => (insertLastEquiv (j + 1)).symm σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        have happ : insertLast ((insertLastEquiv (j + 1)).symm σ).1
            ((insertLastEquiv (j + 1)).symm σ).2 = σ :=
          (insertLastEquiv (j + 1)).apply_symm_apply σ
        rw [happ]
        exact hσ
      · intro σ₁ _ σ₂ _ h
        exact (insertLastEquiv (j + 1)).symm.injective h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨insertLast x.1 x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
          (insertLastEquiv (j + 1)).symm_apply_apply x⟩
    rw [hequiv, Finset.card_filter, Fintype.sum_prod_type_right]
    have hinner : ∀ τ : Equiv.Perm (Fin (j + 1)),
        ∑ p : Fin (j + 2), (if permAscents (insertLast p τ) = 0 then 1 else 0) =
        if permAscents τ = 0 then 1 else 0 := by
      intro τ
      rw [← Finset.card_filter]
      by_cases h0 : permAscents τ = 0
      · split_ifs
        rw [← h0, card_positions_preserve_ascents τ, h0]
      · split_ifs
        rw [Finset.card_eq_zero]
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hp
        rcases eq_or_ne p 0 with rfl | hp0
        · rw [permAscents_insertLast_zero] at hp; exact h0 hp
        · obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hp0
          rcases eq_or_ne q (Fin.last j) with rfl | hqlast
          · rw [Fin.succ_last, permAscents_insertLast_last] at hp
            omega
          · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hqlast
            rw [permAscents_insertLast_succ_castSucc] at hp
            split_ifs at hp; omega
    simp_rw [hinner]
    rw [← Finset.card_filter]
    exact ih

/-- Combinatorial interpretation of the Eulerian numbers: for every positive integer $n > 0$ and
every $k \in \mathbb{N}$, $\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle$ equals
the number of permutations $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, n)$ with exactly $k$ ascents. -/
theorem eulerian_eq_card_permAscents {n k : ℕ} (hn : 0 < n) :
    eulerian n k =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permAscents σ = k)).card := by
  rcases n with _ | m
  · exact absurd hn (Nat.lt_irrefl 0)
  · induction m generalizing k with
    | zero =>
      cases k with
      | zero =>
        simpa [eulerian_one_zero] using (card_permAscents_succ_zero 0).symm
      | succ j =>
        rw [eulerian_eq_zero_of_ge (Nat.succ_pos 0) (Nat.succ_le_succ (Nat.zero_le j))]
        symm
        rw [Finset.card_eq_zero]
        ext σ
        simp [permAscents_def]
    | succ j ih =>
      cases k with
      | zero =>
        rw [eulerian_succ_zero]
        exact (card_permAscents_succ_zero (j + 1)).symm
      | succ r =>
        rw [eulerian_succ_succ, @ih (r + 1) (Nat.succ_pos j), @ih r (Nat.succ_pos j),
          card_permAscents_succ_succ]

end Nat

end
