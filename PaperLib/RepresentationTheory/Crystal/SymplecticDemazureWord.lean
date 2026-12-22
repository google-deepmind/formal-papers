module

public import PaperLib.Combinatorics.LatticePolytope.SymplecticDyckPath
public import PaperLib.RepresentationTheory.Crystal.StringConeSimilarity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symplectic Demazure Word and FFLV Coordinate Correspondence

Combinatorial definition and coordinate identification for the Cleusters--Fourier--Lerner Demazure
word `w_n = τ_{2n-1} ⋯ τ_{n+1} σ_n ⋯ σ_1` in 0-based Bourbaki indices `Fin (2 * n - 1)`:

1. **Block decomposition (`DemazureString.cflTauWord`, `DemazureString.cflSigmaWord`,
   `DemazureString.cflDemazureWord`)**: upper block `τ` of length `(n - 1) * n / 2`, lower block
   `σ` of length `n * (n + 1) / 2`, and total length `n ^ 2` (`length_cflDemazureWord`).
2. **FFLV-to-string coordinate matching (`DemazureString.cflDemazureWord_getElem_fflvCoordEquiv`,
   `DemazureString.bcSimilarityFactor_cflDemazureWord_eq_one_iff`)**: under the column-descending,
   row-ascending bijection `LatticePolytope.fflvCoordEquiv n`, the `k`-th letter of
   `cflDemazureWord n` is simple reflection `row + col`, and its `B/C` similarity factor equals
   `1` precisely on the short diagonal `c.isShortDiag`.
3. **Coordinate and vector-space equivalences (`DemazureString.cflWordIdxEquiv`,
   `DemazureString.cflWordSpaceEquiv`)**: linear identification between `FFLVIdx n → ℝ` and
   `Fin (cflDemazureWord n).length → ℝ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `DemazureString.cflTauWord`, `DemazureString.cflSigmaWord`, `DemazureString.cflDemazureWord`,
  `DemazureString.cflDemazureWord_def`: the Bourbaki-indexed Demazure word `w_n` and its two
  blocks.
* `DemazureString.length_cflTauWord`, `DemazureString.length_cflSigmaWord`,
  `DemazureString.length_cflDemazureWord`: exact length identities.
* `DemazureString.cflDemazureWord_getElem_fflvCoordEquiv`,
  `DemazureString.bcSimilarityFactor_cflDemazureWord_eq_one_iff`: letter identification and short
  diagonal similarity criterion.
* `DemazureString.cflWordIdxEquiv`, `DemazureString.cflWordIdxEquiv_apply`,
  `DemazureString.cflWordIdxEquiv_symm_fflvCoordEquiv`, `DemazureString.cflWordSpaceEquiv`,
  `DemazureString.cflWordSpaceEquiv_apply`, `DemazureString.cflWordSpaceEquiv_symm_apply`:
  coordinate equivalences.

## References

* Ghislain Fourier, *Makhlin polytopes are Demazure string polytopes*, arXiv:2608.23431 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open LatticePolytope

namespace DemazureString

section DemazureWord

/-- Upper block `τ_{2n-1} τ_{2n-2} ⋯ τ_{n+1}` of the Cleusters--Fourier--Lerner Demazure word in
0-based Bourbaki indices `Fin (2 * n - 1)`. -/
@[expose] def cflTauWord (n : ℕ) : List (Fin (2 * n - 1)) :=
  ((List.finRange (n - 1)).reverse).flatMap fun r : Fin (n - 1) ↦
    (List.finRange (n - 1 - r.val)).map fun a : Fin (n - 1 - r.val) ↦
      ⟨n + r.val + a.val, by have := r.isLt; have := a.isLt; omega⟩

/-- Lower block `σ_n σ_{n-1} ⋯ σ_1` of the Cleusters--Fourier--Lerner Demazure word in
0-based Bourbaki indices `Fin (2 * n - 1)`. -/
@[expose] def cflSigmaWord (n : ℕ) : List (Fin (2 * n - 1)) :=
  ((List.finRange n).reverse).flatMap fun c : Fin n ↦
    (List.finRange (c.val + 1)).map fun a : Fin (c.val + 1) ↦
      ⟨c.val + a.val, by have := c.isLt; have := a.isLt; omega⟩

/-- Common Demazure word `w_n = τ_{2n-1} ⋯ τ_{n+1} σ_n ⋯ σ_1` in 0-based Bourbaki indices
`Fin (2 * n - 1)`. -/
def cflDemazureWord (n : ℕ) : List (Fin (2 * n - 1)) :=
  cflTauWord n ++ cflSigmaWord n

/-- Definitional split of `DemazureString.cflDemazureWord`. -/
theorem cflDemazureWord_def (n : ℕ) :
    cflDemazureWord n = cflTauWord n ++ cflSigmaWord n := (rfl)

private lemma length_flatMap_finRange_reverse {α : Type*} (K : ℕ) (f : Fin K → List α)
    (L : ℕ → ℕ) (hf : ∀ i : Fin K, (f i).length = L i) :
    (((List.finRange K).reverse).flatMap f).length = ∑ r ∈ Finset.range K, L r := by
  rw [List.length_flatMap, List.map_reverse, List.sum_reverse]
  have hlen :
      List.map (fun a ↦ (f a).length) (List.finRange K) = List.ofFn (fun i : Fin K ↦ L i.val) := by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn]
    exact hf ⟨j, by simpa using hj₁⟩
  rw [hlen, List.sum_ofFn, Fin.sum_univ_eq_sum_range]

private lemma two_mul_sum_range_add_one (K : ℕ) :
    2 * (∑ r ∈ Finset.range K, (r + 1)) = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Length of `DemazureString.cflTauWord n`. -/
@[simp, grind =] theorem length_cflTauWord (n : ℕ) :
    (cflTauWord n).length = (n - 1) * n / 2 := by
  rw [cflTauWord, length_flatMap_finRange_reverse (n - 1) _ (fun r ↦ n - 1 - r)
    (fun r ↦ by simp)]
  have hsum : ∑ r ∈ Finset.range (n - 1), (n - 1 - r) = ∑ r ∈ Finset.range (n - 1), (r + 1) := by
    conv_lhs =>
      rw [show (∑ r ∈ Finset.range (n - 1), (n - 1 - r)) =
          ∑ r ∈ Finset.range (n - 1), ((n - 1 - 1 - r) + 1) from
        Finset.sum_congr rfl fun r hr ↦ by have := Finset.mem_range.mp hr; omega]
    exact Finset.sum_range_reflect (fun r ↦ r + 1) (n - 1)
  rw [hsum]
  have h2 := two_mul_sum_range_add_one (n - 1)
  have hmul : (n - 1) * (n - 1 + 1) = (n - 1) * n := by
    cases n with
    | zero => simp
    | succ m => rfl
  rw [hmul] at h2
  omega

/-- Length of `DemazureString.cflSigmaWord n`. -/
@[simp, grind =] theorem length_cflSigmaWord (n : ℕ) :
    (cflSigmaWord n).length = n * (n + 1) / 2 := by
  rw [cflSigmaWord, length_flatMap_finRange_reverse n _ (fun r ↦ r + 1) (fun _ ↦ by simp)]
  have h2 := two_mul_sum_range_add_one n
  omega

/-- Length of `DemazureString.cflDemazureWord n` equals `n ^ 2`. -/
@[simp, grind =] theorem length_cflDemazureWord (n : ℕ) :
    (cflDemazureWord n).length = n ^ 2 := by
  rw [cflDemazureWord_def, List.length_append, length_cflTauWord, length_cflSigmaWord]
  have hev1 : 2 ∣ (n - 1) * n := by
    cases n with
    | zero => simp
    | succ m =>
      simpa [Nat.succ_sub_succ_eq_sub, mul_comm] using (Nat.even_mul_succ_self m).two_dvd
  have hev2 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  have h1 := Nat.mul_div_cancel' hev1
  have h2 := Nat.mul_div_cancel' hev2
  have hsq : (n - 1) * n + n * (n + 1) = 2 * n ^ 2 := by
    cases n with
    | zero => simp
    | succ m => simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; ring
  omega

private lemma getElem_flatMap_aux {α β : Type*} (xs : List α) (f : α → List β)
    (k m : ℕ) (hk : k < (xs.flatMap f).length)
    (l1 : List α) (x : α) (l2 : List α) (hxs : xs = l1 ++ x :: l2)
    (hm : (l1.flatMap f).length = m) (hge : m ≤ k)
    (hlt : k < m + (f x).length) :
    (xs.flatMap f)[k]'hk = (f x)[k - m]'(by omega) := by
  subst hxs hm
  have hopt : ((l1 ++ x :: l2).flatMap f)[k]? =
      (f x)[k - (l1.flatMap f).length]? := by
    rw [List.flatMap_append, List.getElem?_append_right hge, List.flatMap_cons,
      List.getElem?_append_left (by omega)]
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega)] at hopt
  exact Option.some.inj hopt

private lemma list_finRange_reverse_split (K : ℕ) (i : ℕ) (hi : i < K) :
    (List.finRange K).reverse =
      ((List.finRange (K - 1 - i)).map fun t : Fin (K - 1 - i) ↦
        (⟨i + 1 + t.val, by have := t.isLt; omega⟩ : Fin K)).reverse ++
      ⟨i, hi⟩ :: ((List.finRange i).reverse.map fun t : Fin i ↦
        (⟨t.val, by have := t.isLt; omega⟩ : Fin K)) := by
  have hfin : List.finRange K =
      (List.finRange i).map (fun t : Fin i ↦ (⟨t.val, by have := t.isLt; omega⟩ : Fin K)) ++
      ⟨i, hi⟩ :: (List.finRange (K - 1 - i)).map fun t : Fin (K - 1 - i) ↦
        (⟨i + 1 + t.val, by have := t.isLt; omega⟩ : Fin K) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      simp only [List.length_finRange] at hk1
      by_cases hki : k < i
      · rw [List.getElem_append_left (by simpa)]
        simp [List.getElem_finRange]
      · have hik_le : i ≤ k := Nat.le_of_not_lt hki
        rw [List.getElem_append_right (by simpa)]
        simp only [List.length_map, List.length_finRange]
        rcases eq_or_lt_of_le hik_le with rfl | hik
        · simp [List.getElem_finRange]
        · have hkpos : 0 < k - i := by omega
          have hget : (((⟨i, hi⟩ : Fin K) :: (List.finRange (K - 1 - i)).map fun t ↦
              (⟨i + 1 + t.val, by have := t.isLt; omega⟩ : Fin K))[k - i]'(by simp; omega)) =
              ((List.finRange (K - 1 - i)).map fun t ↦
                (⟨i + 1 + t.val, by have := t.isLt; omega⟩ : Fin K))[k - i - 1]'(by
                simp; omega) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
            simp [hm]
          rw [hget]
          simp [List.getElem_finRange]
          omega
  rw [hfin, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
    List.map_reverse]

/-- Correspondence between `FFLVIdx n` coordinates under `fflvCoordEquiv n` and the Bourbaki
simple-reflection letters of `DemazureString.cflDemazureWord n`. -/
theorem cflDemazureWord_getElem_fflvCoordEquiv (n : ℕ) (c : FFLVIdx n) :
    (cflDemazureWord n)[(fflvCoordEquiv n c : ℕ)]'(by
        rw [length_cflDemazureWord]; exact (fflvCoordEquiv n c).isLt) =
      ⟨c.row.val + c.col.val, by have := c.sum_le; have := c.rank_pos; omega⟩ := by
  have hpos := c.rank_pos
  have hrow_le := c.row_le_col
  have hsum := c.sum_le
  have hcol_le := c.col_le
  let r := 2 * n - 2 - c.col.val
  by_cases hr : r < n - 1
  · have hcol_ge : n ≤ c.col.val := by omega
    let idx := c.col.val - n
    have hidx : idx < n - 1 := by omega
    have hval : (fflvCoordEquiv n c : ℕ) = r * (r + 1) / 2 + c.row.val := by
      simp [fflvCoordEquiv_apply, fflvCoordPos_def, r, hr]
    have htau_lt : r * (r + 1) / 2 + c.row.val < (cflTauWord n).length := by
      rw [length_cflTauWord]
      have hev : 2 ∣ (n - 1) * n := by
        cases n with
        | zero => simp
        | succ m =>
          simpa [Nat.succ_sub_succ_eq_sub, mul_comm] using (Nat.even_mul_succ_self m).two_dvd
      have hev2 : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
      have h1 := Nat.mul_div_cancel' hev
      have h2 := Nat.mul_div_cancel' hev2
      have hmul : (r + 1) * (r + 2) ≤ (n - 1) * n :=
        Nat.mul_le_mul hr (by omega)
      have hrr : r * (r + 1) + 2 * (r + 1) = (r + 1) * (r + 2) := by ring
      omega
    have hpref : (cflDemazureWord n)[(fflvCoordEquiv n c : ℕ)]'(by
          rw [length_cflDemazureWord]; exact (fflvCoordEquiv n c).isLt) =
        (cflTauWord n)[r * (r + 1) / 2 + c.row.val]'htau_lt := by
      simp only [hval, cflDemazureWord_def]
      exact List.getElem_append_left htau_lt
    rw [hpref]
    dsimp only [cflTauWord]
    have hsplit := list_finRange_reverse_split (n - 1) idx hidx
    let l1 : List (Fin (n - 1)) :=
      ((List.finRange (n - 1 - 1 - idx)).map fun t : Fin (n - 1 - 1 - idx) ↦
        (⟨idx + 1 + t.val, by have := t.isLt; omega⟩ : Fin (n - 1))).reverse
    let f : Fin (n - 1) → List (Fin (2 * n - 1)) := fun r' ↦
      (List.finRange (n - 1 - r'.val)).map fun a : Fin (n - 1 - r'.val) ↦
        ⟨n + r'.val + a.val, by have := r'.isLt; have := a.isLt; omega⟩
    have hl1_len : (l1.flatMap f).length = r * (r + 1) / 2 := by
      dsimp only [l1]
      rw [List.length_flatMap, List.map_reverse, List.sum_reverse, List.map_map]
      have hlen1 :
          (List.map (Function.comp List.length f ∘ fun t : Fin (n - 1 - 1 - idx) ↦
            (⟨idx + 1 + t.val, by have := t.isLt; omega⟩ : Fin (n - 1)))
            (List.finRange (n - 1 - 1 - idx))).sum =
          ∑ t ∈ Finset.range (n - 1 - 1 - idx), (n - 1 - (idx + 1 + t)) := by
        rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
        simp [f]
      have hr_eq : n - 1 - 1 - idx = r := by omega
      have hs : ∑ t ∈ Finset.range (n - 1 - 1 - idx), (n - 1 - (idx + 1 + t)) =
          ∑ k ∈ Finset.range r, (k + 1) := by
        rw [hr_eq]
        conv_lhs =>
          rw [show (∑ t ∈ Finset.range r, (n - 1 - (idx + 1 + t))) =
              ∑ t ∈ Finset.range r, ((r - 1 - t) + 1) from
            Finset.sum_congr rfl fun t ht ↦ by have := Finset.mem_range.mp ht; omega]
        exact Finset.sum_range_reflect (fun k ↦ k + 1) r
      have h2 := two_mul_sum_range_add_one r
      have hev : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
      have hdiv := Nat.mul_div_cancel' hev
      dsimp only [Function.comp_def] at hlen1 ⊢
      rw [hlen1, hs]
      omega
    have hget := getElem_flatMap_aux (List.finRange (n - 1)).reverse f
      (r * (r + 1) / 2 + c.row.val) (r * (r + 1) / 2) htau_lt l1 ⟨idx, hidx⟩
      ((List.finRange idx).reverse.map fun t : Fin idx ↦ (⟨t.val, by have := t.isLt; omega⟩))
      hsplit hl1_len (by omega) (by simp [f]; omega)
    change (((List.finRange (n - 1)).reverse).flatMap f)[r * (r + 1) / 2 + c.row.val]'htau_lt = _
    rw [hget]
    simp only [f, add_tsub_cancel_left, List.getElem_map, List.getElem_finRange]
    exact Fin.ext (by dsimp; omega)
  · have hcol_le' : c.col.val ≤ n - 1 := by omega
    have hcol_lt' : c.col.val < n := by omega
    let kSig := n * (n + 1) / 2 - (c.col.val + 1) * (c.col.val + 2) / 2 + c.row.val
    have hval : (fflvCoordEquiv n c : ℕ) = (n - 1) * n / 2 + kSig := by
      simp only [fflvCoordEquiv_apply, fflvCoordPos_def, r, hr, ite_false]
      have h21 : 2 ∣ (n - 1) * n := by
        cases n with
        | zero => simp
        | succ m =>
          simpa [Nat.succ_sub_succ_eq_sub, mul_comm] using (Nat.even_mul_succ_self m).two_dvd
      have h22 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
      have h23 : 2 ∣ (c.col.val + 1) * (c.col.val + 2) :=
          (Nat.even_mul_succ_self (c.col.val + 1)).two_dvd
      have hd1 := Nat.mul_div_cancel' h21
      have hd2 := Nat.mul_div_cancel' h22
      have hd3 := Nat.mul_div_cancel' h23
      have hnn : (n - 1) * n + n * (n + 1) = 2 * n ^ 2 := by
        cases n with
        | zero => simp
        | succ m => simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; ring
      have hle1 : (c.col.val + 1) * (c.col.val + 2) ≤ n * (n + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hkSig_lt : kSig < (cflSigmaWord n).length := by
      rw [length_cflSigmaWord]
      have h23 : 2 ∣ (c.col.val + 1) * (c.col.val + 2) :=
          (Nat.even_mul_succ_self (c.col.val + 1)).two_dvd
      have hd3 := Nat.mul_div_cancel' h23
      have h2c : 2 ∣ c.col.val * (c.col.val + 1) := (Nat.even_mul_succ_self c.col.val).two_dvd
      have hdc := Nat.mul_div_cancel' h2c
      have h2n : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
      have hdn := Nat.mul_div_cancel' h2n
      have hle1 : (c.col.val + 1) * (c.col.val + 2) ≤ n * (n + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hmulc : c.col.val * (c.col.val + 1) + 2 * (c.col.val + 1) =
          (c.col.val + 1) * (c.col.val + 2) := by ring
      omega
    have hlt_tau : (cflTauWord n).length ≤ (fflvCoordEquiv n c : ℕ) := by
      rw [length_cflTauWord]; omega
    have hsuf : (cflDemazureWord n)[(fflvCoordEquiv n c : ℕ)]'(by
          rw [length_cflDemazureWord]; exact (fflvCoordEquiv n c).isLt) =
        (cflSigmaWord n)[kSig]'hkSig_lt := by
      have h1 : (cflDemazureWord n)[(fflvCoordEquiv n c : ℕ)]'(by
            rw [length_cflDemazureWord]; exact (fflvCoordEquiv n c).isLt) =
          (cflSigmaWord n)[(fflvCoordEquiv n c : ℕ) - (cflTauWord n).length]'(by
            rw [length_cflTauWord]; omega) := by
        simp only [cflDemazureWord_def]
        exact List.getElem_append_right hlt_tau
      rw [h1]
      congr 1
      rw [length_cflTauWord]
      omega
    rw [hsuf]
    dsimp only [cflSigmaWord]
    have hsplit := list_finRange_reverse_split n c.col.val hcol_lt'
    let l1 : List (Fin n) :=
      ((List.finRange (n - 1 - c.col.val)).map fun t : Fin (n - 1 - c.col.val) ↦
        (⟨c.col.val + 1 + t.val, by have := t.isLt; omega⟩ : Fin n)).reverse
    let f : Fin n → List (Fin (2 * n - 1)) := fun c' ↦
      (List.finRange (c'.val + 1)).map fun a : Fin (c'.val + 1) ↦
        ⟨c'.val + a.val, by have := c'.isLt; have := a.isLt; omega⟩
    have hl1_len : (l1.flatMap f).length =
        n * (n + 1) / 2 - (c.col.val + 1) * (c.col.val + 2) / 2 := by
      dsimp only [l1]
      rw [List.length_flatMap, List.map_reverse, List.sum_reverse, List.map_map]
      have hlen1 :
          (List.map (Function.comp List.length f ∘ fun t : Fin (n - 1 - c.col.val) ↦
            (⟨c.col.val + 1 + t.val, by have := t.isLt; omega⟩ : Fin n))
            (List.finRange (n - 1 - c.col.val))).sum =
          ∑ t ∈ Finset.range (n - 1 - c.col.val), (c.col.val + 1 + t + 1) := by
        rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
        simp [f]
      have hs :
          ∑ t ∈ Finset.range (n - 1 - c.col.val), (c.col.val + 1 + t + 1) +
            ∑ k ∈ Finset.range (c.col.val + 1), (k + 1) =
          ∑ k ∈ Finset.range n, (k + 1) := by
        have hsum_add := Finset.sum_range_add (fun k ↦ k + 1) (c.col.val + 1) (n - 1 - c.col.val)
        rw [show c.col.val + 1 + (n - 1 - c.col.val) = n by omega] at hsum_add
        rw [hsum_add]
        linarith
      have h2n := two_mul_sum_range_add_one n
      have h2c := two_mul_sum_range_add_one (c.col.val + 1)
      have hevn : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
      have hevc : 2 ∣ (c.col.val + 1) * (c.col.val + 2) :=
        (Nat.even_mul_succ_self (c.col.val + 1)).two_dvd
      have hdn := Nat.mul_div_cancel' hevn
      have hdc := Nat.mul_div_cancel' hevc
      dsimp only [Function.comp_def] at hlen1 ⊢
      rw [hlen1]
      rw [← hdn] at h2n
      rw [← hdc] at h2c
      have hSn : ∑ k ∈ Finset.range n, (k + 1) = n * (n + 1) / 2 := by linarith
      have hSc : ∑ k ∈ Finset.range (c.col.val + 1), (k + 1) =
          (c.col.val + 1) * (c.col.val + 2) / 2 := by linarith
      have hle : (c.col.val + 1) * (c.col.val + 2) / 2 ≤ n * (n + 1) / 2 := by
        rw [← hSn, ← hSc]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
    have hget := getElem_flatMap_aux (List.finRange n).reverse f kSig
      (n * (n + 1) / 2 - (c.col.val + 1) * (c.col.val + 2) / 2) hkSig_lt
      l1 ⟨c.col.val, hcol_lt'⟩
      ((List.finRange c.col.val).reverse.map fun t : Fin c.col.val ↦
        (⟨t.val, by have := t.isLt; omega⟩))
      hsplit hl1_len (Nat.le_add_right _ _)
      (by simp only [f, List.length_map, List.length_finRange]; dsimp [kSig]; omega)
    change (((List.finRange n).reverse).flatMap f)[kSig]'hkSig_lt = _
    rw [hget]
    simp only [f, kSig, add_tsub_cancel_left, List.getElem_map, List.getElem_finRange]
    exact Fin.ext (by dsimp; omega)

/-- A position `fflvCoordEquiv n c` in `DemazureString.cflDemazureWord n` carries similarity factor
`1` (equivalently, node `2 * n - 2`) if and only if `c.isShortDiag`. -/
theorem bcSimilarityFactor_cflDemazureWord_eq_one_iff (n : ℕ) (c : FFLVIdx n) :
    bcSimilarityFactor (2 * n - 1)
        ((cflDemazureWord n)[(fflvCoordEquiv n c : ℕ)]'(by
          rw [length_cflDemazureWord]; exact (fflvCoordEquiv n c).isLt)) = 1 ↔
      c.isShortDiag := by
  have hpos := c.rank_pos
  have hsum := c.sum_le
  rw [cflDemazureWord_getElem_fflvCoordEquiv, bcSimilarityFactor_def, FFLVIdx.isShortDiag_iff]
  dsimp only
  split_ifs <;> omega

/-- Coordinate index equivalence between `LatticePolytope.FFLVIdx n` and
`Fin (cflDemazureWord n).length`. -/
noncomputable def cflWordIdxEquiv (n : ℕ) :
    FFLVIdx n ≃ Fin (cflDemazureWord n).length :=
  (fflvCoordEquiv n).trans (finCongr (length_cflDemazureWord n).symm)

@[simp, grind =] theorem cflWordIdxEquiv_apply (n : ℕ) (c : FFLVIdx n) :
    (cflWordIdxEquiv n c : ℕ) = (fflvCoordEquiv n c : ℕ) := by
  simp [cflWordIdxEquiv]

@[simp, grind =] theorem cflWordIdxEquiv_symm_fflvCoordEquiv (n : ℕ)
    (k : Fin (cflDemazureWord n).length) :
    fflvCoordEquiv n ((cflWordIdxEquiv n).symm k) =
      k.cast (length_cflDemazureWord n) := by
  simp [cflWordIdxEquiv]

/-- Linear coordinate transport between `FFLVIdx n → ℝ` and
`Fin (cflDemazureWord n).length → ℝ`. -/
noncomputable def cflWordSpaceEquiv (n : ℕ) :
    (FFLVIdx n → ℝ) ≃ₗ[ℝ] (Fin (cflDemazureWord n).length → ℝ) where
  toFun x k := x ((cflWordIdxEquiv n).symm k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y c := y (cflWordIdxEquiv n c)
  left_inv x := by ext c; simp
  right_inv y := by ext k; simp

@[simp, grind =] theorem cflWordSpaceEquiv_apply (n : ℕ) (x : FFLVIdx n → ℝ)
    (k : Fin (cflDemazureWord n).length) :
    cflWordSpaceEquiv n x k = x ((cflWordIdxEquiv n).symm k) := (rfl)

@[simp, grind =] theorem cflWordSpaceEquiv_symm_apply (n : ℕ)
    (y : Fin (cflDemazureWord n).length → ℝ) (c : FFLVIdx n) :
    (cflWordSpaceEquiv n).symm y c = y (cflWordIdxEquiv n c) := (rfl)

end DemazureWord

end DemazureString
