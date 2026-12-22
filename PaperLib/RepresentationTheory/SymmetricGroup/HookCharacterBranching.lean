module

public import PaperLib.RepresentationTheory.Symmetric.HookCharacter
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama

/-!
# Hook Characters and 1-Box / 2-Box Murnaghan–Nakayama Branching

This module defines the normalized integer hook character $\tilde{\chi}_{n, k}$ on
$\mathfrak{S}_n$ and proves its symmetry properties, boundary evaluations, and 1-box and 2-box
Murnaghan–Nakayama branching identities under fixing one element or swapping a disjoint pair.

## Main declarations

* `Nat.Partition.rowLen_ofPartition_hookPartition_eq`: closed formula for the row lengths of a
  hook Young diagram.
* `Nat.Partition.hookChar`, `Nat.Partition.hookChar_def`: normalized integer hook character
  $\tilde{\chi}_{n, k}$ on $\mathfrak{S}_n$ (equal to $\chi^{(k, 1^{n - k})}$ for $1 \le k \le n$,
  $1$ for $n = k = 0$, and $0$ otherwise).
* `Nat.Partition.hookChar_zero`, `Nat.Partition.hookChar_of_pos`,
  `Nat.Partition.hookChar_zero_arg`, `Nat.Partition.hookChar_of_lt`,
  `Nat.Partition.hookChar_inv`, `Nat.Partition.hookChar_conj`,
  `Nat.Partition.hookChar_eq_of_parts_partition_eq`, `Nat.Partition.hookChar_one_arg`,
  `Nat.Partition.hookChar_self`, `Nat.Partition.hookChar_one`.
* `Nat.Partition.hookChar_one_rimHook`: 1-box Murnaghan–Nakayama branching for permutations
  fixing a point.
* `Nat.Partition.hookChar_two_rimHook`: 2-box Murnaghan–Nakayama branching for permutations
  exchanging a pair of distinct points.
* `Nat.Partition.hookChar_three_two_one`, `Nat.Partition.hookChar_three_two_swap`,
  `Nat.Partition.hookChar_four_two_swap`: concrete non-vacuity and branching witnesses on
  $\mathfrak{S}_3$ and $\mathfrak{S}_4$.

## References

* Tingzeng Wu, Wenwei Zhang, Hong-Jian Lai, *On the edge reconstruction of the second immanantal
  polynomials of undirected graph and digraph*, arXiv:2507.14607 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Equiv Finset YoungDiagram
open PaperLib.Nat.Partition PaperLib.RepresentationTheory.Symmetric
open scoped BigOperators

namespace Nat.Partition

/-- Closed-form row length of the Young diagram of a hook partition `(n - k, 1^k)` for `k < n`. -/
theorem rowLen_ofPartition_hookPartition_eq {n k : ℕ} (hk : k < n) (i : ℕ) :
    (ofPartition (hookPartition n k)).rowLen i =
      if i = 0 then n - k else if i ≤ k then 1 else 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [rowLen_ofPartition_hookPartition_zero hk]
  · simp [hi.ne', rowLen_ofPartition_hookPartition_of_pos hk hi]

/-- Normalized integer hook character $\tilde{\chi}_{n, k}$ on $\mathfrak{S}_n$, equal to
$\chi^{(k, 1^{n - k})}$ when $1 \le k \le n$, to $1$ when $n = k = 0$, and to $0$ otherwise. -/
noncomputable def hookChar (n k : ℕ) (σ : Equiv.Perm (Fin n)) : ℤ :=
  if n = 0 then if k = 0 then 1 else 0
  else if 1 ≤ k ∧ k ≤ n then TauCeti.spechtChar (hookPartition n (n - k)) σ else 0

/-- Defining equation for `Nat.Partition.hookChar`. -/
theorem hookChar_def (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    hookChar n k σ =
      if n = 0 then if k = 0 then 1 else 0
      else if 1 ≤ k ∧ k ≤ n then TauCeti.spechtChar (hookPartition n (n - k)) σ else 0 := (rfl)

/-- Value of `Nat.Partition.hookChar` on the empty symmetric group $S_0$. -/
@[simp]
theorem hookChar_zero (k : ℕ) (σ : Equiv.Perm (Fin 0)) :
    hookChar 0 k σ = if k = 0 then 1 else 0 := by simp [hookChar_def]

/-- When $1 \le k \le n$, `Nat.Partition.hookChar n k σ` evaluates the Specht character of the
hook partition $(k, 1^{n - k})$. -/
theorem hookChar_of_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    hookChar n k σ = TauCeti.spechtChar (hookPartition n (n - k)) σ := by
  rw [hookChar_def, ite_eq_right (by omega : n ≠ 0), ite_eq_left ⟨hk1, hkn⟩]

/-- For $n \ge 1$, `Nat.Partition.hookChar n 0 σ` vanishes. -/
@[simp]
theorem hookChar_zero_arg {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    hookChar n 0 σ = 0 := by
  rw [hookChar_def, ite_eq_right hn.ne', ite_eq_right (by omega)]

/-- For $k > n$, `Nat.Partition.hookChar n k σ` vanishes. -/
theorem hookChar_of_lt {n k : ℕ} (hk : n < k) (σ : Equiv.Perm (Fin n)) :
    hookChar n k σ = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hookChar_zero, ite_eq_right (by omega)]
  · rw [hookChar_def, ite_eq_right hn.ne', ite_eq_right (by omega)]

/-- Inversion invariance of `Nat.Partition.hookChar`. -/
@[simp, grind =]
theorem hookChar_inv (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    hookChar n k σ⁻¹ = hookChar n k σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hookChar_zero]
  · by_cases hk : 1 ≤ k ∧ k ≤ n
    · rw [hookChar_of_pos hk.1 hk.2, hookChar_of_pos hk.1 hk.2, TauCeti.spechtChar_inv]
    · simp [hookChar_def, hn.ne', hk]

/-- Conjugation invariance of `Nat.Partition.hookChar`. -/
@[simp, grind =]
theorem hookChar_conj (n k : ℕ) (τ σ : Equiv.Perm (Fin n)) :
    hookChar n k (τ * σ * τ⁻¹) = hookChar n k σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hookChar_zero]
  · by_cases hk : 1 ≤ k ∧ k ≤ n
    · rw [hookChar_of_pos hk.1 hk.2, hookChar_of_pos hk.1 hk.2, TauCeti.spechtChar_conj]
    · simp [hookChar_def, hn.ne', hk]

/-- `Nat.Partition.hookChar` depends only on the cycle-type partition of `σ`. -/
theorem hookChar_eq_of_parts_partition_eq {n : ℕ} (k : ℕ) {σ τ : Equiv.Perm (Fin n)}
    (h : σ.partition.parts = τ.partition.parts) :
    hookChar n k σ = hookChar n k τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · by_cases hk : 1 ≤ k ∧ k ≤ n
    · rw [hookChar_of_pos hk.1 hk.2, hookChar_of_pos hk.1 hk.2]
      exact TauCeti.spechtChar_eq_of_partition_eq _ (Nat.Partition.ext h)
    · simp [hookChar_def, hn.ne', hk]

/-- At $k = 1$ ($n \ge 1$), `Nat.Partition.hookChar n 1 σ` equals the sign of `σ`. -/
@[simp]
theorem hookChar_one_arg {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    hookChar n 1 σ = (Equiv.Perm.sign σ : ℤ) := by
  rw [hookChar_of_pos le_rfl hn, hookPartition_sub_one hn, TauCeti.spechtChar_ones]

/-- At $k = n$, `Nat.Partition.hookChar n n σ` equals $1$. -/
@[simp]
theorem hookChar_self (n : ℕ) (σ : Equiv.Perm (Fin n)) : hookChar n n σ = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [hookChar_of_pos hn le_rfl, Nat.sub_self, hookPartition_zero hn,
      TauCeti.spechtChar_indiscrete]

/-- At the identity permutation, `Nat.Partition.hookChar n k 1` equals $\binom{n - 1}{k - 1}$ for
$1 \le k \le n$. -/
@[simp]
theorem hookChar_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    hookChar n k (1 : Equiv.Perm (Fin n)) = (Nat.choose (n - 1) (k - 1) : ℤ) := by
  rw [hookChar_of_pos hk1 hkn, TauCeti.spechtChar_one,
    finrank_spechtModule_hookPartition (by omega),
    show n - k = (n - 1) - (k - 1) by omega, Nat.choose_symm (by omega)]

private lemma parts_partition_of_fix {n : ℕ} {i : Fin (n + 1)} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : σ i = i) (e : Fin n ≃ {x : Fin (n + 1) // x ≠ i}) {σ' : Equiv.Perm (Fin n)}
    (hσ' : ∀ j : Fin n, (e (σ' j) : Fin (n + 1)) = σ (e j)) :
    σ.partition.parts = 1 ::ₘ σ'.partition.parts := by
  let f : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := Fin.lastCases i (fun j ↦ (e j : Fin (n + 1)))
      invFun := fun x ↦ if hx : x = i then Fin.last n else (e.symm ⟨x, hx⟩).castSucc
      left_inv := Fin.lastCases (by simp) fun j ↦ by simp [Fin.lastCases_castSucc, (e j).property]
      right_inv := fun x ↦ by by_cases hx : x = i <;> simp [hx] }
  have hconj : σ = f.permCongr (Equiv.Perm.finCastSuccHom n σ') := by
    ext x
    by_cases hx : x = i
    · subst hx
      have hf : f.symm x = Fin.last n := f.symm_apply_eq.mpr (by simp [f])
      rw [Equiv.permCongr_apply, hf, Equiv.Perm.finCastSuccHom_apply_last, hσ]; simp [f]
    · obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
      have hxj : (e j : Fin (n + 1)) = x := congrArg Subtype.val hj
      have hf : f.symm x = j.castSucc :=
        f.symm_apply_eq.mpr (by simp [f, Fin.lastCases_castSucc, hxj])
      rw [Equiv.permCongr_apply, hf, Equiv.Perm.finCastSuccHom_apply_castSucc]
      simp [f, Fin.lastCases_castSucc, hσ', hxj]
  rw [hconj, Equiv.Perm.parts_partition_permCongr, Equiv.Perm.parts_partition_finCastSuccHom]

private lemma le_ofPartition_hookPartition_one_iff {n s : ℕ} (hn : 1 ≤ n) (hs : s < n + 1)
    (τ : n.Partition) :
    ofPartition τ ≤ ofPartition (hookPartition (n + 1) s) ↔
      (s < n ∧ τ = hookPartition n s) ∨ (0 < s ∧ τ = hookPartition n (s - 1)) := by
  constructor
  · intro hle
    have hhook : τ.IsHook := (isHook_iff_rowLen_one_le_one hn τ).mpr <|
      (rowLen_le_of_le hle 1).trans
        (IsHook.rowLen_of_pos_le_one (isHook_hookPartition hs) le_rfl)
    obtain ⟨l, hl, rfl⟩ := (isHook_iff τ).mp hhook
    have h0 := rowLen_le_of_le hle 0
    have hc := colLen_le_of_le hle 0
    rw [rowLen_ofPartition_hookPartition_zero hl, rowLen_ofPartition_hookPartition_zero hs] at h0
    rw [colLen_zero_ofPartition_hookPartition hl, colLen_zero_ofPartition_hookPartition hs] at hc
    rcases (by omega : (s < n ∧ l = s) ∨ (0 < s ∧ l = s - 1)) with ⟨hsn, rfl⟩ | ⟨hs0, rfl⟩
    · exact Or.inl ⟨hsn, rfl⟩
    · exact Or.inr ⟨hs0, rfl⟩
  · rintro (⟨hsn, rfl⟩ | ⟨hs0, rfl⟩)
    · rw [le_iff_forall_rowLen_le]; intro i
      simp only [rowLen_ofPartition_hookPartition_eq hsn, rowLen_ofPartition_hookPartition_eq hs]
      split_ifs <;> omega
    · rw [le_iff_forall_rowLen_le]; intro i
      simp only [rowLen_ofPartition_hookPartition_eq (by omega : s - 1 < n),
        rowLen_ofPartition_hookPartition_eq hs]
      split_ifs <;> omega

/-- **1-box Murnaghan–Nakayama hook character branching**: if $\sigma \in S_{n+1}$ fixes $i$ and
$\sigma' \in S_n$ is its restriction along $e : \mathrm{Fin}\, n \simeq \{x \neq i\}$, then
$\tilde{\chi}_{n+1, k}(\sigma) = \tilde{\chi}_{n, k}(\sigma') + \tilde{\chi}_{n, k-1}(\sigma')$
for all $k \ge 1$. -/
theorem hookChar_one_rimHook {n k : ℕ} (hk : 1 ≤ k) {i : Fin (n + 1)}
    {σ : Equiv.Perm (Fin (n + 1))} (hσ : σ i = i)
    (e : Fin n ≃ {x : Fin (n + 1) // x ≠ i})
    {σ' : Equiv.Perm (Fin n)} (hσ' : ∀ j : Fin n, (e (σ' j) : Fin (n + 1)) = σ (e j)) :
    hookChar (n + 1) k σ = hookChar n k σ' + hookChar n (k - 1) σ' := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · simp [hookChar_self]
    · rw [hookChar_of_lt hk2, hookChar_zero, hookChar_zero, ite_eq_right (by omega),
        ite_eq_right (by omega), add_zero]
  · by_cases hkn : k ≤ n + 1
    · have hparts := parts_partition_of_fix hσ e hσ'
      set s := n + 1 - k
      have hs : s < n + 1 := by omega
      rw [hookChar_of_pos hk hkn, TauCeti.spechtChar_eq_sum_rimHook _ σ σ' hparts,
        Finset.sum_filter]
      have hcard : ∀ τ : n.Partition,
          (ofPartition (hookPartition (n + 1) s)).card = (ofPartition τ).card + 1 := fun τ ↦ by
        rw [card_ofPartition, card_ofPartition]
      have hterm : ∀ τ : n.Partition,
          (if (ofPartition (hookPartition (n + 1) s)).IsRimHook (ofPartition τ)
           then (-1 : ℤ) ^
             (ofPartition (hookPartition (n + 1) s)).rimHookHeight (ofPartition τ) *
               TauCeti.spechtChar τ σ'
           else 0) =
          (if s < n ∧ τ = hookPartition n s then TauCeti.spechtChar τ σ' else 0) +
          (if 0 < s ∧ τ = hookPartition n (s - 1) then TauCeti.spechtChar τ σ' else 0) :=
        fun τ ↦ by
          rw [isRimHook_iff_le_of_card_eq_succ (hcard τ)]
          by_cases hle : ofPartition τ ≤ ofPartition (hookPartition (n + 1) s)
          · rw [ite_eq_left hle, rimHookHeight_eq_zero_of_card_eq_succ (hcard τ) hle, pow_zero,
              one_mul]
            rcases (le_ofPartition_hookPartition_one_iff hn hs τ).mp hle with h1 | h2
            · have h2 : ¬ (0 < s ∧ τ = hookPartition n (s - 1)) := fun ⟨_, hEq⟩ ↦ by
                have := hookPartition_injective h1.1 (by omega : s - 1 < n) (h1.2.symm.trans hEq)
                omega
              rw [ite_eq_left h1, ite_eq_right h2, add_zero]
            · have h1 : ¬ (s < n ∧ τ = hookPartition n s) := fun ⟨hsn, hEq⟩ ↦ by
                have := hookPartition_injective hsn (by omega : s - 1 < n) (hEq.symm.trans h2.2)
                omega
              rw [ite_eq_right h1, ite_eq_left h2, zero_add]
          · have hnot := mt (le_ofPartition_hookPartition_one_iff hn hs τ).mpr hle
            rw [ite_eq_right hle, ite_eq_right (fun h ↦ hnot (Or.inl h)),
              ite_eq_right (fun h ↦ hnot (Or.inr h)), add_zero]
      rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_add_distrib, add_comm]
      congr 1
      · by_cases hs0 : 0 < s
        · simp [hs0, Finset.sum_ite_eq', hookChar_of_pos hk (by omega : k ≤ n),
            show n - k = s - 1 by omega]
        · simp [hs0, hookChar_of_lt (by omega : n < k)]
      · by_cases hsn : s < n
        · simp [hsn, Finset.sum_ite_eq', hookChar_of_pos (by omega : 1 ≤ k - 1)
            (by omega : k - 1 ≤ n), show n - (k - 1) = s by omega]
        · simp [hsn, show k = 1 by omega, hookChar_zero_arg hn]
    · have hkgt : n + 1 < k := by omega
      rw [hookChar_of_lt hkgt, hookChar_of_lt (by omega : n < k),
        hookChar_of_lt (by omega : n < k - 1), add_zero]

private lemma parts_partition_of_swap {n : ℕ} {u v : Fin (n + 2)} (huv : u ≠ v)
    {σ : Equiv.Perm (Fin (n + 2))} (hσu : σ u = v) (hσv : σ v = u)
    (e : Fin n ≃ {x : Fin (n + 2) // x ≠ u ∧ x ≠ v}) {σ' : Equiv.Perm (Fin n)}
    (hσ' : ∀ j : Fin n, (e (σ' j) : Fin (n + 2)) = σ (e j)) :
    σ.partition.parts = 2 ::ₘ σ'.partition.parts := by
  let g : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
    { toFun := Sum.elim (fun b ↦ if b = 0 then u else v) (fun j ↦ (e j : Fin (n + 2)))
      invFun := fun x ↦ if hx : x = u then Sum.inl 0
        else if hx' : x = v then Sum.inl 1 else Sum.inr (e.symm ⟨x, hx, hx'⟩)
      left_inv := by
        rintro (b | j)
        · fin_cases b <;> simp [huv.symm]
        · simp [(e j).property.1, (e j).property.2]
      right_inv := fun x ↦ by
        by_cases hxu : x = u
        · simp [hxu]
        · by_cases hxv : x = v <;> simp [hxu, hxv, huv.symm] }
  let f : Fin (2 + n) ≃ Fin (n + 2) := (finSumFinEquiv (m := 2) (n := n)).symm.trans g
  have hf0 : f (Fin.castAdd n 0) = u := by
    rw [Equiv.trans_apply, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; rfl
  have hf1 : f (Fin.castAdd n 1) = v := by
    rw [Equiv.trans_apply, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; simp [g]
  have hfj : ∀ j : Fin n, f (Fin.natAdd 2 j) = (e j : Fin (n + 2)) := fun j ↦ by
    rw [Equiv.trans_apply, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; rfl
  have hconj : σ = f.permCongr (Equiv.Perm.finSumPerm (Equiv.swap 0 1) σ') := by
    ext x
    by_cases hxu : x = u
    · subst hxu
      rw [Equiv.permCongr_apply, f.symm_apply_eq.mpr hf0.symm,
        Equiv.Perm.finSumPerm_apply_castAdd, Equiv.swap_apply_left, hf1, hσu]
    · by_cases hxv : x = v
      · subst hxv
        rw [Equiv.permCongr_apply, f.symm_apply_eq.mpr hf1.symm,
          Equiv.Perm.finSumPerm_apply_castAdd, Equiv.swap_apply_right, hf0, hσv]
      · obtain ⟨j, hj⟩ := e.surjective ⟨x, hxu, hxv⟩
        have hxj : (e j : Fin (n + 2)) = x := congrArg Subtype.val hj
        rw [Equiv.permCongr_apply, f.symm_apply_eq.mpr ((hfj j).trans hxj).symm,
          Equiv.Perm.finSumPerm_apply_natAdd, hfj, hσ', hxj]
  have hsw : (Equiv.swap (0 : Fin 2) 1).partition.parts = {2} := by
    rw [Equiv.Perm.parts_partition_swap (by decide : (0 : Fin 2) ≠ 1), Fintype.card_fin,
      Nat.sub_self, Multiset.replicate_zero]; rfl
  rw [hconj, Equiv.Perm.parts_partition_permCongr, Equiv.Perm.parts_partition_finSumPerm, hsw,
    Multiset.singleton_add]

private lemma isRimHook_two_ofPartition_hookPartition_iff {n s : ℕ} (hn : 1 ≤ n) (hs : s < n + 2)
    (τ : n.Partition) :
    (ofPartition (hookPartition (n + 2) s)).IsRimHook (ofPartition τ) ↔
      (s < n ∧ τ = hookPartition n s) ∨ (2 ≤ s ∧ τ = hookPartition n (s - 2)) := by
  set μ := hookPartition (n + 2) s
  constructor
  · intro hrim
    have hle := hrim.le
    have hhook : τ.IsHook := (isHook_iff_rowLen_one_le_one hn τ).mpr <|
      (rowLen_le_of_le hle 1).trans (IsHook.rowLen_of_pos_le_one (isHook_hookPartition hs) le_rfl)
    obtain ⟨t, ht, rfl⟩ := (isHook_iff τ).mp hhook
    have hnot_both : ¬ ((ofPartition (hookPartition n t)).rowLen 0 < (ofPartition μ).rowLen 0 ∧
        (ofPartition (hookPartition n t)).rowLen 1 < (ofPartition μ).rowLen 1) := by
      rintro ⟨h0, h1⟩
      have hsucc := hrim.rowLen_succ 0 h0 h1
      simp only [Nat.zero_add] at hsucc
      have hτ0 : 1 ≤ (ofPartition (hookPartition n t)).rowLen 0 := by
        rw [rowLen_ofPartition_hookPartition_zero ht]; omega
      have hμ1 : (ofPartition μ).rowLen 1 ≤ 1 :=
        IsHook.rowLen_of_pos_le_one (isHook_hookPartition hs) le_rfl
      omega
    rcases lt_or_eq_of_le (rowLen_le_of_le hle 0) with h0lt | h0eq
    · have h1eq : (ofPartition (hookPartition n t)).rowLen 1 = (ofPartition μ).rowLen 1 :=
        le_antisymm (rowLen_le_of_le hle 1) (Nat.not_lt.mp fun h1 ↦ hnot_both ⟨h0lt, h1⟩)
      have hrow_eq : ∀ i ≥ 1,
          (ofPartition (hookPartition n t)).rowLen i = (ofPartition μ).rowLen i := fun i hi ↦
        le_antisymm (rowLen_le_of_le hle i) (Nat.not_lt.mp fun hilt ↦
          absurd (hrim.ordConnected.out' h0lt hilt ⟨Nat.zero_le 1, hi⟩) h1eq.not_lt)
      have hcardμ : (ofPartition μ).card = ∑ i ∈ Finset.range (n + 2), (ofPartition μ).rowLen i :=
        card_eq_sum_range_rowLen _ (by rw [colLen_zero_ofPartition_hookPartition hs]; omega)
      have hcardτ : (ofPartition (hookPartition n t)).card =
          ∑ i ∈ Finset.range (n + 2), (ofPartition (hookPartition n t)).rowLen i :=
        card_eq_sum_range_rowLen _ (by rw [colLen_zero_ofPartition_hookPartition ht]; omega)
      rw [card_ofPartition, Finset.sum_range_succ'] at hcardμ hcardτ
      have htail : ∑ i ∈ Finset.range (n + 1), (ofPartition (hookPartition n t)).rowLen (i + 1) =
          ∑ i ∈ Finset.range (n + 1), (ofPartition μ).rowLen (i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ hrow_eq (i + 1) (Nat.succ_pos i)
      rw [← htail, rowLen_ofPartition_hookPartition_zero hs] at hcardμ
      rw [rowLen_ofPartition_hookPartition_zero ht] at hcardτ
      have hts : t = s := by omega
      subst hts; exact Or.inl ⟨ht, rfl⟩
    · rw [rowLen_ofPartition_hookPartition_zero ht,
        rowLen_ofPartition_hookPartition_zero hs] at h0eq
      have hs2 : 2 ≤ s := by omega
      have hts : t = s - 2 := by omega
      subst hts; exact Or.inr ⟨hs2, rfl⟩
  · rintro (⟨hsn, rfl⟩ | ⟨hs2, rfl⟩)
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [le_iff_forall_rowLen_le]; intro i
        simp only [μ, rowLen_ofPartition_hookPartition_eq hsn,
          rowLen_ofPartition_hookPartition_eq hs]
        split_ifs <;> omega
      · intro h; have hc := congrArg YoungDiagram.card h
        rw [card_ofPartition, card_ofPartition] at hc; omega
      · have hset : {i | (ofPartition (hookPartition n s)).rowLen i <
            (ofPartition μ).rowLen i} = {0} := by
          ext i; simp only [μ, Set.mem_ofPred_eq, Set.mem_singleton_iff,
            rowLen_ofPartition_hookPartition_eq hsn, rowLen_ofPartition_hookPartition_eq hs]
          split_ifs <;> constructor <;> intro <;> omega
        rw [hset]; exact Set.ordConnected_singleton
      · intro i _ hi'
        simp only [μ, rowLen_ofPartition_hookPartition_eq hsn,
          rowLen_ofPartition_hookPartition_eq hs, Nat.succ_ne_zero, ↓reduceIte] at hi'
        exact absurd hi' (lt_irrefl _)
    · have hs2' : s - 2 < n := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [le_iff_forall_rowLen_le]; intro i
        simp only [μ, rowLen_ofPartition_hookPartition_eq hs2',
          rowLen_ofPartition_hookPartition_eq hs]
        split_ifs <;> omega
      · intro h; have hc := congrArg YoungDiagram.card h
        rw [card_ofPartition, card_ofPartition] at hc; omega
      · have hset : {i | (ofPartition (hookPartition n (s - 2))).rowLen i <
            (ofPartition μ).rowLen i} = Set.Icc (s - 1) s := by
          ext i; simp only [μ, Set.mem_ofPred_eq, Set.mem_Icc,
            rowLen_ofPartition_hookPartition_eq hs2', rowLen_ofPartition_hookPartition_eq hs]
          split_ifs <;> constructor <;> intro <;> omega
        rw [hset]; exact Set.ordConnected_Icc
      · intro i hi hi'
        simp only [μ, rowLen_ofPartition_hookPartition_eq hs2',
          rowLen_ofPartition_hookPartition_eq hs] at hi hi' ⊢
        split_ifs at hi hi' ⊢ <;> omega

private lemma rimHookHeight_hookPartition_two_horiz {n s : ℕ} (hsn : s < n) (hs : s < n + 2) :
    (ofPartition (hookPartition (n + 2) s)).rimHookHeight
      (ofPartition (hookPartition n s)) = 0 := by
  have hrows : (ofPartition (hookPartition (n + 2) s)).rimHookRows
      (ofPartition (hookPartition n s)) = Finset.Icc 0 0 := by
    ext i; rw [mem_rimHookRows, Finset.mem_Icc,
      rowLen_ofPartition_hookPartition_eq hsn, rowLen_ofPartition_hookPartition_eq hs]
    split_ifs <;> constructor <;> intro <;> omega
  rw [rimHookHeight_eq_sub hrows, Nat.sub_zero]

private lemma rimHookHeight_hookPartition_two_vert {n s : ℕ} (hs2 : 2 ≤ s) (hs : s < n + 2) :
    (ofPartition (hookPartition (n + 2) s)).rimHookHeight
      (ofPartition (hookPartition n (s - 2))) = 1 := by
  have hrows : (ofPartition (hookPartition (n + 2) s)).rimHookRows
      (ofPartition (hookPartition n (s - 2))) = Finset.Icc (s - 1) s := by
    ext i; rw [mem_rimHookRows, Finset.mem_Icc,
      rowLen_ofPartition_hookPartition_eq (by omega : s - 2 < n),
      rowLen_ofPartition_hookPartition_eq hs]
    split_ifs <;> constructor <;> intro <;> omega
  rw [rimHookHeight_eq_sub hrows]; omega

/-- **2-box Murnaghan–Nakayama hook character branching**: if $\sigma \in S_{n+2}$ swaps distinct
elements $u \ne v$ and $\sigma' \in S_n$ is its restriction to $\{x \ne u, v\}$, then for all
$k \ge 1$,
$$\tilde{\chi}_{n+2, k}(\sigma) = \mathbf{1}_{2 \le k} \tilde{\chi}_{n, k-2}(\sigma')
- (\text{if } n = 0 \land k = 1 \text{ then } 1 \text{ else } \tilde{\chi}_{n, k}(\sigma')).$$ -/
theorem hookChar_two_rimHook {n k : ℕ} (hk : 1 ≤ k) {u v : Fin (n + 2)} (huv : u ≠ v)
    {σ : Equiv.Perm (Fin (n + 2))} (hσu : σ u = v) (hσv : σ v = u)
    (e : Fin n ≃ {x : Fin (n + 2) // x ≠ u ∧ x ≠ v})
    {σ' : Equiv.Perm (Fin n)} (hσ' : ∀ j : Fin n, (e (σ' j) : Fin (n + 2)) = σ (e j)) :
    hookChar (n + 2) k σ =
      (if 2 ≤ k then hookChar n (k - 2) σ' else 0) -
        (if n = 0 ∧ k = 1 then 1 else hookChar n k σ') := by
  classical
  have hparts := parts_partition_of_swap huv hσu hσv e hσ'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · have hσeq : σ = Equiv.swap u v := by
        ext x
        have hfin : x = u ∨ x = v := by fin_cases x <;> fin_cases u <;> fin_cases v <;> simp_all
        rcases hfin with rfl | rfl <;> simp [hσu, hσv]
      rw [hookChar_one_arg (by decide), hσeq, Equiv.Perm.sign_swap huv]; simp
    · rcases Nat.eq_or_lt_of_le hk2 with rfl | hk3
      · simp [hookChar_self, hookChar_zero]
      · rw [hookChar_of_lt hk3, hookChar_zero, hookChar_zero, ite_eq_left (by omega : 2 ≤ k),
          ite_eq_right (by omega : k - 2 ≠ 0), ite_eq_right (by omega : ¬ (0 = 0 ∧ k = 1)),
          ite_eq_right (by omega : k ≠ 0), sub_zero]
  · by_cases hkn : k ≤ n + 2
    · set s := n + 2 - k
      have hs : s < n + 2 := by omega
      rw [hookChar_of_pos hk hkn, TauCeti.spechtChar_eq_sum_rimHook _ σ σ' hparts,
        Finset.sum_filter]
      have hterm : ∀ τ : n.Partition,
          (if (ofPartition (hookPartition (n + 2) s)).IsRimHook (ofPartition τ)
           then (-1 : ℤ) ^
             (ofPartition (hookPartition (n + 2) s)).rimHookHeight (ofPartition τ) *
               TauCeti.spechtChar τ σ'
           else 0) =
          (if s < n ∧ τ = hookPartition n s then TauCeti.spechtChar τ σ' else 0) +
          (if 2 ≤ s ∧ τ = hookPartition n (s - 2) then -TauCeti.spechtChar τ σ' else 0) :=
        fun τ ↦ by
          by_cases hrim : (ofPartition (hookPartition (n + 2) s)).IsRimHook (ofPartition τ)
          · rw [ite_eq_left hrim]
            rcases (isRimHook_two_ofPartition_hookPartition_iff hn hs τ).mp hrim with
                ⟨hsn, rfl⟩ | ⟨hs2, rfl⟩
            · have h2 : ¬ (2 ≤ s ∧ hookPartition n s = hookPartition n (s - 2)) := fun ⟨_, hEq⟩ ↦
                by have := hookPartition_injective hsn (by omega : s - 2 < n) hEq; omega
              rw [rimHookHeight_hookPartition_two_horiz hsn hs, pow_zero, one_mul,
                ite_eq_left ⟨hsn, rfl⟩, ite_eq_right h2, add_zero]
            · have h1 : ¬ (s < n ∧ hookPartition n (s - 2) = hookPartition n s) :=
                fun ⟨hsn, hEq⟩ ↦ by
                  have := hookPartition_injective (by omega : s - 2 < n) hsn hEq; omega
              rw [rimHookHeight_hookPartition_two_vert hs2 hs, pow_one, neg_one_mul,
                ite_eq_right h1, ite_eq_left ⟨hs2, rfl⟩, zero_add]
          · have hnot := mt (isRimHook_two_ofPartition_hookPartition_iff hn hs τ).mpr hrim
            rw [ite_eq_right hrim, ite_eq_right (fun h ↦ hnot (Or.inl h)),
              ite_eq_right (fun h ↦ hnot (Or.inr h)), add_zero]
      rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_add_distrib, sub_eq_add_neg]
      congr 1
      · by_cases hk2 : 2 ≤ k
        · by_cases hsn : s < n
          · simp [hsn, hk2, Finset.sum_ite_eq',
              hookChar_of_pos (by omega : 1 ≤ k - 2) (by omega : k - 2 ≤ n),
              show n - (k - 2) = s by omega]
          · simp [hsn, show k = 2 by omega, hookChar_zero_arg hn]
        · simp [hk2, show ¬ s < n by omega]
      · rw [ite_eq_right (fun h : n = 0 ∧ k = 1 ↦ hn.ne' h.1)]
        by_cases hs2 : 2 ≤ s
        · simp [hs2, Finset.sum_ite_eq', hookChar_of_pos hk (by omega : k ≤ n),
            show n - k = s - 2 by omega]
        · simp [hs2, hookChar_of_lt (by omega : n < k)]
    · have hkgt : n + 2 < k := by omega
      rw [hookChar_of_lt hkgt, ite_eq_right (fun h : n = 0 ∧ k = 1 ↦ hn.ne' h.1),
        hookChar_of_lt (by omega : n < k), sub_zero]
      by_cases hk2 : 2 ≤ k
      · rw [ite_eq_left hk2, hookChar_of_lt (by omega : n < k - 2)]
      · rw [ite_eq_right hk2]

/-! ### Non-Vacuity and Branching Witnesses -/

/-- Concrete $S_3$ hook-character witness at the identity: $\tilde{\chi}_{3, 2}(1) = 2$. -/
theorem hookChar_three_two_one : hookChar 3 2 (1 : Equiv.Perm (Fin 3)) = 2 := by
  rw [hookChar_one (by decide) (by decide)]; decide

/-- Concrete $S_3$ 2-box Murnaghan–Nakayama witness: $\tilde{\chi}_{3, 2}((0\,1)) = 0$. -/
theorem hookChar_three_two_swap : hookChar 3 2 (Equiv.swap (0 : Fin 3) 1) = 0 := by
  let e : Fin 1 ≃ {x : Fin 3 // x ≠ 0 ∧ x ≠ 1} :=
    { toFun := fun _ ↦ ⟨2, by decide⟩
      invFun := fun _ ↦ 0
      left_inv := fun j ↦ by fin_cases j; rfl
      right_inv := fun ⟨x, h1, h2⟩ ↦ Subtype.ext <| by
        fin_cases x
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rfl }
  have h := hookChar_two_rimHook (n := 1) (k := 2) (by decide) (by decide : (0 : Fin 3) ≠ 1)
    (Equiv.swap_apply_left 0 1) (Equiv.swap_apply_right 0 1) e (σ' := 1) (fun j ↦ by
      fin_cases j
      change (2 : Fin 3) = Equiv.swap (0 : Fin 3) 1 2
      simp [Equiv.swap_apply_of_ne_of_ne])
  simpa [hookChar_of_lt (by decide : 1 < 2)] using h

/-- Concrete $S_4$ 2-box Murnaghan–Nakayama witness: $\tilde{\chi}_{4, 2}((0\,1)) = -1$. -/
theorem hookChar_four_two_swap : hookChar 4 2 (Equiv.swap (0 : Fin 4) 1) = -1 := by
  let e : Fin 2 ≃ {x : Fin 4 // x ≠ 0 ∧ x ≠ 1} :=
    { toFun := fun j ↦ ⟨⟨j.val + 2, by omega⟩,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      invFun := fun ⟨x, h1, h2⟩ ↦ ⟨x.val - 2, by
        have h1' : x.val ≠ 0 := fun h ↦ h1 (Fin.ext h)
        have h2' : x.val ≠ 1 := fun h ↦ h2 (Fin.ext h)
        omega⟩
      left_inv := fun j ↦ Fin.ext (by simp)
      right_inv := fun ⟨x, h1, h2⟩ ↦ Subtype.ext (Fin.ext (by
        have h1' : x.val ≠ 0 := fun h ↦ h1 (Fin.ext h)
        have h2' : x.val ≠ 1 := fun h ↦ h2 (Fin.ext h)
        dsimp only; omega)) }
  have h := hookChar_two_rimHook (n := 2) (k := 2) (by decide) (by decide : (0 : Fin 4) ≠ 1)
    (Equiv.swap_apply_left 0 1) (Equiv.swap_apply_right 0 1) e (σ' := 1) (fun j ↦ by
      fin_cases j <;> simp [e, Equiv.swap_apply_of_ne_of_ne])
  simpa [hookChar_self, hookChar_zero_arg (by decide : 0 < 2)] using h

end Nat.Partition
