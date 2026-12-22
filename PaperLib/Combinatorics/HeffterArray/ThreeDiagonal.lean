module

public import PaperLib.Combinatorics.HeffterArray.Defs

/-!
# Three-Diagonal Relative Heffter Arrays

Explicit integer constructions of three-diagonal relative Heffter arrays `H_3(n; 3)` over
`ZMod (6 * n + 3)` on diagonals `D_1` (`c - r = 0`), `D_2` (`c - r = 1`), and `D_n`
(`c - r = -1`):
- `heffter3Mod0` for `4 ∣ n` and `4 ≤ n` (with explicit diagonal, lower subdiagonal, and upper
  superdiagonal evaluations, separated diagonal/outer support theorems, and full
  `IsIntRelativeHeffterArrayInt n 3 3` verification).
- `heffter3Mod3` for `n % 4 = 3` and `3 ≤ n` (with diagonal membership and full
  `IsIntRelativeHeffterArrayInt n 3 3` verification).

## Main declarations

- `HeffterArray.heffter3Mod0`, `HeffterArray.heffter3Mod0_def`,
  `HeffterArray.heffter3Mod0_mem_diags`, `HeffterArray.heffter3Mod0_diag_apply`,
  `HeffterArray.heffter3Mod0_sub_apply`, `HeffterArray.heffter3Mod0_sup_apply`,
  `HeffterArray.heffter3Mod0_apply_of_ne`,
  `HeffterArray.supportFinset_heffter3Mod0_diag`,
  `HeffterArray.supportFinset_heffter3Mod0_outer`,
  `HeffterArray.isIntRelativeHeffterArrayInt_heffter3Mod0`.
- `HeffterArray.heffter3Mod3`, `HeffterArray.heffter3Mod3_def`,
  `HeffterArray.heffter3Mod3_mem_diags`, `HeffterArray.heffter3Mod3_diag_apply`,
  `HeffterArray.heffter3Mod3_sub_apply`, `HeffterArray.heffter3Mod3_sup_apply`,
  `HeffterArray.heffter3Mod3_apply_of_ne`,
  `HeffterArray.supportFinset_heffter3Mod3_diag`,
  `HeffterArray.supportFinset_heffter3Mod3_outer`,
  `HeffterArray.isIntRelativeHeffterArrayInt_heffter3Mod3`.

## References

* Lorenzo Mella, *Completing the Existence Problem for Integer Relative Heffter Arrays
  $\mathrm{H}_k(n;k)$*, arXiv:2609.24399 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace HeffterArray
open scoped Finset

/-! ### Shared helpers for three-diagonal arrays -/

section Helpers

private lemma fin_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_three_diags_distinct {n : ℕ} [NeZero n] (hn : 3 ≤ n) (r : Fin n) :
    r ≠ r + 1 ∧ r ≠ r - 1 ∧ r + 1 ≠ r - 1 := by
  have hv1 : (1 : Fin n).val = 1 := fin_one_val (by omega)
  have h1 : (1 : Fin n) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [hv1, Fin.val_zero] at hv; omega
  have h2 : (1 : Fin n) + 1 ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [Fin.val_add, hv1, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega
  refine ⟨fun h ↦ h1 ?_, fun h ↦ h1 ?_, fun h ↦ h2 ?_⟩
  · simpa using (congrArg (· - r) h).symm
  · simpa using congrArg (r - ·) h
  · have hsub := congrArg (· - (r - 1)) h
    rw [sub_self, sub_eq_add_neg, neg_sub, add_comm (r + 1) (1 - r), ← add_assoc,
      sub_add_cancel] at hsub
    exact hsub

private lemma fin_sub_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c : Fin n) :
    (c - 1).val = if c.val = 0 then n - 1 else c.val - 1 := by
  rw [Fin.val_sub, fin_one_val hn]
  by_cases hc : c.val = 0
  · simp [hc, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
  · have hsum : n - 1 + c.val = n + (c.val - 1) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (show c.val - 1 < n by omega)]; simp [hc]

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c : Fin n) :
    (c + 1).val = if c.val + 1 = n then 0 else c.val + 1 := by
  rw [Fin.val_add, fin_one_val hn]
  by_cases hc : c.val + 1 = n
  · simp [hc]
  · simp [hc, Nat.mod_eq_of_lt (show c.val + 1 < n by omega)]

private lemma threeDiag_mem_diags {n : ℕ} [NeZero n] (A : Fin n → Fin n → Option ℤ)
    (d s p : Fin n → ℤ)
    (hA : ∀ r c, A r c = if c = r then some (d r) else if c = r + 1 then some (p r)
      else if c = r - 1 then some (s r) else none)
    {r c : Fin n} (hc : (A r c).isSome) :
    c - r ∈ ({0, 1, -1} : Finset (Fin n)) := by
  rw [hA r c] at hc
  split_ifs at hc with h0 h1 h2
  · simp [h0]
  · simp [h1]
  · simp [h2]
  · simp at hc

private lemma threeDiag_rowCount {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Fin n → Fin n → Option ℤ)
    (d s p : Fin n → ℤ)
    (hA : ∀ r c, A r c = if c = r then some (d r) else if c = r + 1 then some (p r)
      else if c = r - 1 then some (s r) else none)
    (r : Fin n) : rowCount A r = 3 := by
  rw [rowCount_def]
  have hflt : (Finset.univ.filter fun c ↦ (A r c).isSome) = {r, r + 1, r - 1} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hA r c]
    split_ifs with h0 h1 h2
    · exact iff_of_true (by simp) (Or.inl h0)
    · exact iff_of_true (by simp) (Or.inr (Or.inl h1))
    · exact iff_of_true (by simp) (Or.inr (Or.inr h2))
    · simp [h0, h1, h2]
  obtain ⟨h01, h02, h12⟩ := fin_three_diags_distinct hn r
  rw [hflt, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

private lemma threeDiag_colCount {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Fin n → Fin n → Option ℤ)
    (d s p : Fin n → ℤ)
    (hA : ∀ r c, A r c = if c = r then some (d r) else if c = r + 1 then some (p r)
      else if c = r - 1 then some (s r) else none)
    (c : Fin n) : colCount A c = 3 := by
  rw [colCount_def]
  have hflt : (Finset.univ.filter fun r ↦ (A r c).isSome) = {c, c - 1, c + 1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hA r c]
    have e0 : c = r ↔ r = c := eq_comm
    have e1 : c = r + 1 ↔ r = c - 1 :=
      ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
    have e2 : c = r - 1 ↔ r = c + 1 :=
      ⟨fun h ↦ by rw [h, sub_add_cancel], fun h ↦ by rw [h, add_sub_cancel_right]⟩
    split_ifs with h0 h1 h2
    · exact iff_of_true (by simp) (Or.inl (e0.mp h0))
    · exact iff_of_true (by simp) (Or.inr (Or.inl (e1.mp h1)))
    · exact iff_of_true (by simp) (Or.inr (Or.inr (e2.mp h2)))
    · simp [e0.symm, e1.symm, e2.symm, h0, h1, h2]
  obtain ⟨h01, h02, h12⟩ := fin_three_diags_distinct hn c
  rw [hflt, Finset.card_insert_of_notMem (by simp [h02, h01]),
    Finset.card_insert_of_notMem (by simp [h12.symm]), Finset.card_singleton]

private lemma threeDiag_rowSum {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Fin n → Fin n → Option ℤ)
    (d s p : Fin n → ℤ)
    (hA : ∀ r c, A r c = if c = r then some (d r) else if c = r + 1 then some (p r)
      else if c = r - 1 then some (s r) else none)
    (r : Fin n) : rowSum A r = d r + p r + s r := by
  rw [rowSum_def]
  obtain ⟨h01, h02, h12⟩ := fin_three_diags_distinct hn r
  rw [← Finset.sum_subset (Finset.subset_univ ({r, r + 1, r - 1} : Finset (Fin n)))]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp only [hA, ↓reduceIte, h01.symm, h02.symm, h12.symm, Option.getD_some]; rw [add_assoc]
  · intro c _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rw [hA r c]; simp [hc.1, hc.2.1, hc.2.2]

private lemma threeDiag_colSum {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Fin n → Fin n → Option ℤ)
    (d s p : Fin n → ℤ)
    (hA : ∀ r c, A r c = if c = r then some (d r) else if c = r + 1 then some (p r)
      else if c = r - 1 then some (s r) else none)
    (c : Fin n) : colSum A c = d c + p (c - 1) + s (c + 1) := by
  rw [colSum_def]
  obtain ⟨h01, h02, h12⟩ := fin_three_diags_distinct hn c
  rw [← Finset.sum_subset (Finset.subset_univ ({c, c - 1, c + 1} : Finset (Fin n)))]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12.symm]),
      Finset.sum_singleton]
    have hcm1p : c ≠ (c + 1) + 1 := fun h ↦ h12 (eq_sub_of_add_eq h.symm)
    simp only [hA, ↓reduceIte, sub_add_cancel, add_sub_cancel_right, h02, h01, hcm1p,
      Option.getD_some]; rw [add_assoc]
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have h0 : c ≠ r := Ne.symm hr.1
    have h1 : c ≠ r + 1 := fun h ↦ hr.2.1 (eq_sub_of_add_eq h.symm)
    have h2 : c ≠ r - 1 := fun h ↦ hr.2.2 (eq_add_of_sub_eq h.symm)
    rw [hA r c]; simp [h0, h1, h2]

private lemma threeDiag_supportFinset_diag {n : ℕ} [NeZero n] (A : Fin n → Fin n → Option ℤ)
    (d s p : Fin n → ℤ)
    (hA : ∀ r c, A r c = if c = r then some (d r) else if c = r + 1 then some (p r)
      else if c = r - 1 then some (s r) else none) :
    supportFinset (fun r c ↦ if c = r then A r c else none) =
      Finset.univ.image fun r ↦ (d r).natAbs := by
  ext k
  simp only [mem_supportFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, c, z, hz, rfl⟩
    by_cases hcr : c = r
    · simp only [hcr, ↓reduceIte, hA] at hz; exact ⟨r, congrArg Int.natAbs (Option.some.inj hz)⟩
    · simp [hcr] at hz
  · rintro ⟨r, rfl⟩; exact ⟨r, r, d r, by simp [hA], rfl⟩

private lemma threeDiag_supportFinset_outer {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (A : Fin n → Fin n → Option ℤ) (d s p : Fin n → ℤ)
    (hA : ∀ r c, A r c = if c = r then some (d r) else if c = r + 1 then some (p r)
      else if c = r - 1 then some (s r) else none) :
    supportFinset (fun r c ↦ if c ≠ r then A r c else none) =
      (Finset.univ.image fun r ↦ (s r).natAbs) ∪ (Finset.univ.image fun r ↦ (p r).natAbs) := by
  ext k
  simp only [mem_supportFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, c, z, hz, rfl⟩
    by_cases h0 : c = r
    · simp [h0] at hz
    · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte, hA r c] at hz
      by_cases h1 : c = r + 1
      · simp only [h1, ↓reduceIte] at hz
        exact Or.inr ⟨r, congrArg Int.natAbs (Option.some.inj hz)⟩
      · simp only [h1, ↓reduceIte] at hz
        by_cases h2 : c = r - 1
        · simp only [h2, ↓reduceIte] at hz
          exact Or.inl ⟨r, congrArg Int.natAbs (Option.some.inj hz)⟩
        · simp [h2] at hz
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · obtain ⟨_, h02, h12⟩ := fin_three_diags_distinct hn r
      exact ⟨r, r - 1, s r, by simp [hA, h02.symm, h12.symm], rfl⟩
    · obtain ⟨h01, _, _⟩ := fin_three_diags_distinct hn r
      exact ⟨r, r + 1, p r, by simp [hA, h01.symm], rfl⟩

private lemma allowedSupport_three_three {n : ℕ} :
    allowedSupport n 3 3 =
      Finset.Icc 1 n ∪ (Finset.Icc (n + 1) (3 * n + 1)).erase (2 * n + 1) := by
  ext k
  simp only [mem_allowedSupport, Finset.mem_union, Finset.mem_erase, Finset.mem_Icc]
  have hstep : relativeStep n 3 3 = 2 * n + 1 := by
    rw [relativeStep_def, show 2 * n * 3 + 3 = 3 * (2 * n + 1) by omega,
      Nat.mul_div_right _ (by omega)]
  have hhalf : (2 * n * 3 + 3) / 2 = 3 * n + 1 := by omega
  rw [hstep, hhalf]
  constructor
  · rintro ⟨hk1, hk2, hndvd⟩
    by_cases hle : k ≤ n
    · exact Or.inl ⟨hk1, hle⟩
    · refine Or.inr ⟨?_, by omega, hk2⟩
      intro heq; apply hndvd; rw [heq]
  · rintro (⟨hk1, hk2⟩ | ⟨hne, hk1, hk2⟩)
    · refine ⟨hk1, by omega, ?_⟩
      rintro ⟨q, hq⟩
      rcases q with _ | q
      · omega
      · have hm : 2 * n + 1 ≤ (2 * n + 1) * (q + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
    · refine ⟨by omega, hk2, ?_⟩
      rintro ⟨q, hq⟩
      rcases q with _ | _ | q
      · omega
      · omega
      · have hq : 2 ≤ q + 1 + 1 := by omega
        have hm : (2 * n + 1) * 2 ≤ (2 * n + 1) * (q + 1 + 1) := Nat.mul_le_mul_left _ hq
        omega

private lemma threeDiag_isIntRelativeHeffterArrayInt {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (A : Fin n → Fin n → Option ℤ) (d s p : Fin n → ℤ)
    (hA : ∀ r c, A r c = if c = r then some (d r) else if c = r + 1 then some (p r)
      else if c = r - 1 then some (s r) else none)
    (hdiag : supportFinset (fun r c ↦ if c = r then A r c else none) = Finset.Icc 1 n)
    (houter : supportFinset (fun r c ↦ if c ≠ r then A r c else none) =
      (Finset.Icc (n + 1) (3 * n + 1)).erase (2 * n + 1))
    (hrow : ∀ r, d r + p r + s r = 0)
    (hcol : ∀ c, d c + p (c - 1) + s (c + 1) = 0) :
    IsIntRelativeHeffterArrayInt n 3 3 A := by
  have hsupp : supportFinset A = allowedSupport n 3 3 := by
    let D : Fin n → Fin n → Option ℤ := fun r c ↦ if c = r then A r c else none
    let O : Fin n → Fin n → Option ℤ := fun r c ↦ if c ≠ r then A r c else none
    have hdisj : DisjointCells D O := by
      intro r c
      by_cases h : c = r <;> [exact Or.inr (by simp [O, h]); exact Or.inl (by simp [D, h])]
    have hov : overlayArray D O = A := by
      ext r c
      by_cases h : c = r <;> simp [overlayArray_apply, D, O, h]
    rw [← hov, supportFinset_overlayArray hdisj, hdiag, houter, allowedSupport_three_three]
  refine ⟨by omega, ⟨2 * n, by omega⟩,
    threeDiag_rowCount hn A d s p hA, threeDiag_colCount hn A d s p hA, ?_, hsupp,
    fun r ↦ by rw [threeDiag_rowSum hn A d s p hA r, hrow r],
    fun c ↦ by rw [threeDiag_colSum hn A d s p hA c, hcol c]⟩
  intro r c z hz
  have hm := mem_allowedSupport.mp (hsupp ▸ mem_supportFinset.mpr ⟨r, c, z, hz, rfl⟩)
  exact Int.natAbs_pos.mp hm.1

end Helpers

/-! ### Construction for `4 ∣ n`, `4 ≤ n` -/

section Mod0

/-- Three-diagonal `Option ℤ` array for `4 ∣ n` and `4 ≤ n` on diagonals `D_1`, `D_2`, and
`D_n`. -/
def heffter3Mod0 (n : ℕ) : Fin n → Fin n → Option ℤ := fun r c ↦
  have _hv : NeZero n := ⟨r.pos.ne'⟩
  let m := n / 4
  if c = r then
    some (if r.val = 0 then -(2 * (m : ℤ) - 1)
      else if r.val ≤ 2 * m - 2 then (r.val : ℤ)
      else if r.val = 2 * m - 1 then (4 * (m : ℤ))
      else if r.val = 2 * m then (2 * (m : ℤ) + 1)
      else if r.val = 2 * m + 1 then -(2 * (m : ℤ))
      else -(r.val : ℤ))
  else if c = r + 1 then
    some (if r.val < 2 * m - 1 then
        if r.val % 2 = 0 then (6 * (m : ℤ)) - ((r.val / 2 : ℕ) : ℤ)
        else (10 * (m : ℤ) + 1) - (((r.val - 1) / 2 : ℕ) : ℤ)
      else if r.val = 2 * m - 1 then (7 * (m : ℤ) + 1)
      else if r.val = 2 * m then (7 * (m : ℤ))
      else if r.val % 2 = 1 then (11 * (m : ℤ) + 2) + (((r.val - (2 * m + 1)) / 2 : ℕ) : ℤ)
      else (7 * (m : ℤ) + 2) + (((r.val - (2 * m + 2)) / 2 : ℕ) : ℤ))
  else if c = r - 1 then
    some (if r.val = 0 then -(4 * (m : ℤ) + 1)
      else if r.val < 2 * m then
        if r.val % 2 = 1 then -(10 * (m : ℤ) + 2 + (((r.val - 1) / 2 : ℕ) : ℤ))
        else -(6 * (m : ℤ) + 1 + (((r.val - 2) / 2 : ℕ) : ℤ))
      else if r.val = 2 * m then -(9 * (m : ℤ) + 1)
      else if r.val = 2 * m + 1 then -(9 * (m : ℤ) + 2)
      else if r.val % 2 = 0 then -(5 * (m : ℤ)) + (((r.val - (2 * m + 2)) / 2 : ℕ) : ℤ)
      else -(9 * (m : ℤ)) + (((r.val - (2 * m + 3)) / 2 : ℕ) : ℤ))
  else none

lemma heffter3Mod0_def (n : ℕ) :
    heffter3Mod0 n = fun r c ↦
      have _hv : NeZero n := ⟨r.pos.ne'⟩
      let m := n / 4
      if c = r then
        some (if r.val = 0 then -(2 * (m : ℤ) - 1)
          else if r.val ≤ 2 * m - 2 then (r.val : ℤ)
          else if r.val = 2 * m - 1 then (4 * (m : ℤ))
          else if r.val = 2 * m then (2 * (m : ℤ) + 1)
          else if r.val = 2 * m + 1 then -(2 * (m : ℤ))
          else -(r.val : ℤ))
      else if c = r + 1 then
        some (if r.val < 2 * m - 1 then
            if r.val % 2 = 0 then (6 * (m : ℤ)) - ((r.val / 2 : ℕ) : ℤ)
            else (10 * (m : ℤ) + 1) - (((r.val - 1) / 2 : ℕ) : ℤ)
          else if r.val = 2 * m - 1 then (7 * (m : ℤ) + 1)
          else if r.val = 2 * m then (7 * (m : ℤ))
          else if r.val % 2 = 1 then (11 * (m : ℤ) + 2) + (((r.val - (2 * m + 1)) / 2 : ℕ) : ℤ)
          else (7 * (m : ℤ) + 2) + (((r.val - (2 * m + 2)) / 2 : ℕ) : ℤ))
      else if c = r - 1 then
        some (if r.val = 0 then -(4 * (m : ℤ) + 1)
          else if r.val < 2 * m then
            if r.val % 2 = 1 then -(10 * (m : ℤ) + 2 + (((r.val - 1) / 2 : ℕ) : ℤ))
            else -(6 * (m : ℤ) + 1 + (((r.val - 2) / 2 : ℕ) : ℤ))
          else if r.val = 2 * m then -(9 * (m : ℤ) + 1)
          else if r.val = 2 * m + 1 then -(9 * (m : ℤ) + 2)
          else if r.val % 2 = 0 then -(5 * (m : ℤ)) + (((r.val - (2 * m + 2)) / 2 : ℕ) : ℤ)
          else -(9 * (m : ℤ)) + (((r.val - (2 * m + 3)) / 2 : ℕ) : ℤ))
      else none := rfl

private lemma heffter3Mod0_eq_threeDiag {n : ℕ} [NeZero n] (r c : Fin n) :
    heffter3Mod0 n r c =
      (if c = r then
        some (if r.val = 0 then -(2 * ((n / 4 : ℕ) : ℤ) - 1)
          else if r.val ≤ 2 * (n / 4) - 2 then (r.val : ℤ)
          else if r.val = 2 * (n / 4) - 1 then (4 * ((n / 4 : ℕ) : ℤ))
          else if r.val = 2 * (n / 4) then (2 * ((n / 4 : ℕ) : ℤ) + 1)
          else if r.val = 2 * (n / 4) + 1 then -(2 * ((n / 4 : ℕ) : ℤ))
          else -(r.val : ℤ))
      else if c = r + 1 then
        some (if r.val < 2 * (n / 4) - 1 then
            if r.val % 2 = 0 then (6 * ((n / 4 : ℕ) : ℤ)) - ((r.val / 2 : ℕ) : ℤ)
            else (10 * ((n / 4 : ℕ) : ℤ) + 1) - (((r.val - 1) / 2 : ℕ) : ℤ)
          else if r.val = 2 * (n / 4) - 1 then (7 * ((n / 4 : ℕ) : ℤ) + 1)
          else if r.val = 2 * (n / 4) then (7 * ((n / 4 : ℕ) : ℤ))
          else if r.val % 2 = 1 then
            (11 * ((n / 4 : ℕ) : ℤ) + 2) + (((r.val - (2 * (n / 4) + 1)) / 2 : ℕ) : ℤ)
          else (7 * ((n / 4 : ℕ) : ℤ) + 2) + (((r.val - (2 * (n / 4) + 2)) / 2 : ℕ) : ℤ))
      else if c = r - 1 then
        some (if r.val = 0 then -(4 * ((n / 4 : ℕ) : ℤ) + 1)
          else if r.val < 2 * (n / 4) then
            if r.val % 2 = 1 then -(10 * ((n / 4 : ℕ) : ℤ) + 2 + (((r.val - 1) / 2 : ℕ) : ℤ))
            else -(6 * ((n / 4 : ℕ) : ℤ) + 1 + (((r.val - 2) / 2 : ℕ) : ℤ))
          else if r.val = 2 * (n / 4) then -(9 * ((n / 4 : ℕ) : ℤ) + 1)
          else if r.val = 2 * (n / 4) + 1 then -(9 * ((n / 4 : ℕ) : ℤ) + 2)
          else if r.val % 2 = 0 then
            -(5 * ((n / 4 : ℕ) : ℤ)) + (((r.val - (2 * (n / 4) + 2)) / 2 : ℕ) : ℤ)
          else -(9 * ((n / 4 : ℕ) : ℤ)) + (((r.val - (2 * (n / 4) + 3)) / 2 : ℕ) : ℤ))
      else none) := by
  rw [heffter3Mod0_def]

/-- Every filled cell of `heffter3Mod0 n` lies on diagonal `0`, `1`, or `-1`. -/
theorem heffter3Mod0_mem_diags {n : ℕ} [NeZero n] {r c : Fin n}
    (hc : (heffter3Mod0 n r c).isSome) :
    c - r ∈ ({0, 1, -1} : Finset (Fin n)) :=
  threeDiag_mem_diags (heffter3Mod0 n) _ _ _ heffter3Mod0_eq_threeDiag hc

@[simp] theorem heffter3Mod0_diag_apply (n : ℕ) (r : Fin n) :
    heffter3Mod0 n r r =
      some (if r.val = 0 then -(2 * ((n / 4 : ℕ) : ℤ) - 1)
        else if r.val ≤ 2 * (n / 4) - 2 then (r.val : ℤ)
        else if r.val = 2 * (n / 4) - 1 then (4 * ((n / 4 : ℕ) : ℤ))
        else if r.val = 2 * (n / 4) then (2 * ((n / 4 : ℕ) : ℤ) + 1)
        else if r.val = 2 * (n / 4) + 1 then -(2 * ((n / 4 : ℕ) : ℤ))
        else -(r.val : ℤ)) := by
  have hv : NeZero n := ⟨r.pos.ne'⟩
  rw [heffter3Mod0_eq_threeDiag]
  simp

@[simp] theorem heffter3Mod0_sup_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) (r : Fin n) :
    heffter3Mod0 n r (r + 1) =
      some (if r.val < 2 * (n / 4) - 1 then
          if r.val % 2 = 0 then (6 * ((n / 4 : ℕ) : ℤ)) - ((r.val / 2 : ℕ) : ℤ)
          else (10 * ((n / 4 : ℕ) : ℤ) + 1) - (((r.val - 1) / 2 : ℕ) : ℤ)
        else if r.val = 2 * (n / 4) - 1 then (7 * ((n / 4 : ℕ) : ℤ) + 1)
        else if r.val = 2 * (n / 4) then (7 * ((n / 4 : ℕ) : ℤ))
        else if r.val % 2 = 1 then
          (11 * ((n / 4 : ℕ) : ℤ) + 2) + (((r.val - (2 * (n / 4) + 1)) / 2 : ℕ) : ℤ)
        else (7 * ((n / 4 : ℕ) : ℤ) + 2) + (((r.val - (2 * (n / 4) + 2)) / 2 : ℕ) : ℤ)) := by
  obtain ⟨h01, _, _⟩ := fin_three_diags_distinct hn r
  rw [heffter3Mod0_eq_threeDiag]
  simp [h01.symm]

@[simp] theorem heffter3Mod0_sub_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) (r : Fin n) :
    heffter3Mod0 n r (r - 1) =
      some (if r.val = 0 then -(4 * ((n / 4 : ℕ) : ℤ) + 1)
        else if r.val < 2 * (n / 4) then
          if r.val % 2 = 1 then -(10 * ((n / 4 : ℕ) : ℤ) + 2 + (((r.val - 1) / 2 : ℕ) : ℤ))
          else -(6 * ((n / 4 : ℕ) : ℤ) + 1 + (((r.val - 2) / 2 : ℕ) : ℤ))
        else if r.val = 2 * (n / 4) then -(9 * ((n / 4 : ℕ) : ℤ) + 1)
        else if r.val = 2 * (n / 4) + 1 then -(9 * ((n / 4 : ℕ) : ℤ) + 2)
        else if r.val % 2 = 0 then
          -(5 * ((n / 4 : ℕ) : ℤ)) + (((r.val - (2 * (n / 4) + 2)) / 2 : ℕ) : ℤ)
        else -(9 * ((n / 4 : ℕ) : ℤ)) + (((r.val - (2 * (n / 4) + 3)) / 2 : ℕ) : ℤ)) := by
  obtain ⟨_, h02, h12⟩ := fin_three_diags_distinct hn r
  rw [heffter3Mod0_eq_threeDiag]
  simp [h02.symm, h12.symm]

@[simp] theorem heffter3Mod0_apply_of_ne {n : ℕ} [NeZero n] {r c : Fin n}
    (h0 : c ≠ r) (h1 : c ≠ r + 1) (h2 : c ≠ r - 1) :
    heffter3Mod0 n r c = none := by
  rw [heffter3Mod0_eq_threeDiag]
  simp [h0, h1, h2]

private lemma mod0_row_zero {m r : ℕ} (hm : 1 ≤ m) (hr : r < 4 * m) :
    (if r = 0 then -(2 * (m : ℤ) - 1)
      else if r ≤ 2 * m - 2 then (r : ℤ)
      else if r = 2 * m - 1 then (4 * (m : ℤ))
      else if r = 2 * m then (2 * (m : ℤ) + 1)
      else if r = 2 * m + 1 then -(2 * (m : ℤ))
      else -(r : ℤ)) +
    (if r < 2 * m - 1 then
        if r % 2 = 0 then (6 * (m : ℤ)) - ((r / 2 : ℕ) : ℤ)
        else (10 * (m : ℤ) + 1) - (((r - 1) / 2 : ℕ) : ℤ)
      else if r = 2 * m - 1 then (7 * (m : ℤ) + 1)
      else if r = 2 * m then (7 * (m : ℤ))
      else if r % 2 = 1 then (11 * (m : ℤ) + 2) + (((r - (2 * m + 1)) / 2 : ℕ) : ℤ)
      else (7 * (m : ℤ) + 2) + (((r - (2 * m + 2)) / 2 : ℕ) : ℤ)) +
    (if r = 0 then -(4 * (m : ℤ) + 1)
      else if r < 2 * m then
        if r % 2 = 1 then -(10 * (m : ℤ) + 2 + (((r - 1) / 2 : ℕ) : ℤ))
        else -(6 * (m : ℤ) + 1 + (((r - 2) / 2 : ℕ) : ℤ))
      else if r = 2 * m then -(9 * (m : ℤ) + 1)
      else if r = 2 * m + 1 then -(9 * (m : ℤ) + 2)
      else if r % 2 = 0 then -(5 * (m : ℤ)) + (((r - (2 * m + 2)) / 2 : ℕ) : ℤ)
      else -(9 * (m : ℤ)) + (((r - (2 * m + 3)) / 2 : ℕ) : ℤ)) = 0 := by
  by_cases h0 : r = 0
  · subst h0; simp only [↓reduceIte, show 0 < 2 * m - 1 by omega]; omega
  · by_cases hlt1 : r < 2 * m - 1
    · rcases Nat.mod_two_eq_zero_or_one r with hev | hod
      · simp only [h0, hlt1, hev, ↓reduceIte, show r ≤ 2 * m - 2 by omega,
          show r < 2 * m by omega]; omega
      · simp only [h0, hlt1, hod, ↓reduceIte, show r ≤ 2 * m - 2 by omega,
          show r < 2 * m by omega]; omega
    · by_cases h1 : r = 2 * m - 1
      · simp only [h1, show 2 * m - 1 ≠ 0 by omega, show ¬ 2 * m - 1 ≤ 2 * m - 2 by omega,
          show ¬ 2 * m - 1 < 2 * m - 1 by omega, show 2 * m - 1 < 2 * m by omega,
          show (2 * m - 1) % 2 = 1 by omega, ↓reduceIte]; omega
      · by_cases h2 : r = 2 * m
        · simp only [h2, show 2 * m ≠ 0 by omega, show ¬ 2 * m ≤ 2 * m - 2 by omega,
            show 2 * m ≠ 2 * m - 1 by omega, show ¬ 2 * m < 2 * m - 1 by omega,
            show ¬ 2 * m < 2 * m by omega, ↓reduceIte]; omega
        · by_cases h3 : r = 2 * m + 1
          · simp only [h3, show 2 * m + 1 ≠ 0 by omega, show ¬ 2 * m + 1 ≤ 2 * m - 2 by omega,
              show 2 * m + 1 ≠ 2 * m - 1 by omega, show 2 * m + 1 ≠ 2 * m by omega,
              show ¬ 2 * m + 1 < 2 * m - 1 by omega, show ¬ 2 * m + 1 < 2 * m by omega,
              show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte]; omega
          · rcases Nat.mod_two_eq_zero_or_one r with hev | hod
            · simp only [h0, hlt1, h1, h2, h3, hev, ↓reduceIte,
                show ¬ r ≤ 2 * m - 2 by omega, show ¬ r < 2 * m by omega]; omega
            · simp only [h0, hlt1, h1, h2, h3, hod, ↓reduceIte,
                show ¬ r ≤ 2 * m - 2 by omega, show ¬ r < 2 * m by omega]; omega

private lemma mod0_col_zero {n m : ℕ} [NeZero n] (hn : n = 4 * m) (hm : 1 ≤ m) (c : Fin n) :
    (if c.val = 0 then -(2 * (m : ℤ) - 1)
      else if c.val ≤ 2 * m - 2 then (c.val : ℤ)
      else if c.val = 2 * m - 1 then (4 * (m : ℤ))
      else if c.val = 2 * m then (2 * (m : ℤ) + 1)
      else if c.val = 2 * m + 1 then -(2 * (m : ℤ))
      else -(c.val : ℤ)) +
    (if (c - 1).val < 2 * m - 1 then
        if (c - 1).val % 2 = 0 then (6 * (m : ℤ)) - (((c - 1).val / 2 : ℕ) : ℤ)
        else (10 * (m : ℤ) + 1) - ((((c - 1).val - 1) / 2 : ℕ) : ℤ)
      else if (c - 1).val = 2 * m - 1 then (7 * (m : ℤ) + 1)
      else if (c - 1).val = 2 * m then (7 * (m : ℤ))
      else if (c - 1).val % 2 = 1 then
        (11 * (m : ℤ) + 2) + ((((c - 1).val - (2 * m + 1)) / 2 : ℕ) : ℤ)
      else (7 * (m : ℤ) + 2) + ((((c - 1).val - (2 * m + 2)) / 2 : ℕ) : ℤ)) +
    (if (c + 1).val = 0 then -(4 * (m : ℤ) + 1)
      else if (c + 1).val < 2 * m then
        if (c + 1).val % 2 = 1 then -(10 * (m : ℤ) + 2 + ((((c + 1).val - 1) / 2 : ℕ) : ℤ))
        else -(6 * (m : ℤ) + 1 + ((((c + 1).val - 2) / 2 : ℕ) : ℤ))
      else if (c + 1).val = 2 * m then -(9 * (m : ℤ) + 1)
      else if (c + 1).val = 2 * m + 1 then -(9 * (m : ℤ) + 2)
      else if (c + 1).val % 2 = 0 then
        -(5 * (m : ℤ)) + ((((c + 1).val - (2 * m + 2)) / 2 : ℕ) : ℤ)
      else -(9 * (m : ℤ)) + ((((c + 1).val - (2 * m + 3)) / 2 : ℕ) : ℤ)) = 0 := by
  have hc_lt : c.val < 4 * m := hn ▸ c.isLt
  have hsub : (c - 1).val = if c.val = 0 then 4 * m - 1 else c.val - 1 := by
    rw [fin_sub_one_val (by omega : 2 ≤ n) c, show n - 1 = 4 * m - 1 by omega]
  have hadd : (c + 1).val = if c.val + 1 = 4 * m then 0 else c.val + 1 := by
    rw [fin_add_one_val (by omega : 2 ≤ n) c]; simp only [hn]
  rw [hsub, hadd]
  by_cases h0 : c.val = 0
  · simp only [h0, ↓reduceIte, show ¬ 4 * m - 1 < 2 * m - 1 by omega,
      show 4 * m - 1 ≠ 2 * m - 1 by omega, show 4 * m - 1 ≠ 2 * m by omega,
      show (4 * m - 1) % 2 = 1 by omega, show 0 + 1 ≠ 4 * m by omega,
      show 0 + 1 ≠ 0 by omega, show 0 + 1 < 2 * m by omega,
      show (0 + 1) % 2 = 1 by omega]; omega
  · by_cases hle : c.val ≤ 2 * m - 2
    · rcases Nat.mod_two_eq_zero_or_one c.val with hev | hod
      · simp only [h0, hle, ↓reduceIte, show c.val - 1 < 2 * m - 1 by omega,
          show (c.val - 1) % 2 = 1 by omega, show c.val + 1 ≠ 4 * m by omega,
          show c.val + 1 ≠ 0 by omega, show c.val + 1 < 2 * m by omega,
          show (c.val + 1) % 2 = 1 by omega]; omega
      · simp only [h0, hle, ↓reduceIte, show c.val - 1 < 2 * m - 1 by omega,
          show (c.val - 1) % 2 = 0 by omega, show c.val + 1 ≠ 4 * m by omega,
          show c.val + 1 ≠ 0 by omega, show c.val + 1 < 2 * m by omega,
          show (c.val + 1) % 2 = 0 by omega]; omega
    · by_cases h1 : c.val = 2 * m - 1
      · simp only [h1, show 2 * m - 1 ≠ 0 by omega, show ¬ 2 * m - 1 ≤ 2 * m - 2 by omega,
          show 2 * m - 1 - 1 < 2 * m - 1 by omega, show (2 * m - 1 - 1) % 2 = 0 by omega,
          show 2 * m - 1 + 1 = 2 * m by omega, show 2 * m ≠ 4 * m by omega,
          show 2 * m ≠ 0 by omega, show ¬ 2 * m < 2 * m by omega, ↓reduceIte]; omega
      · by_cases h2 : c.val = 2 * m
        · simp only [h2, show 2 * m ≠ 0 by omega, show ¬ 2 * m ≤ 2 * m - 2 by omega,
            show 2 * m ≠ 2 * m - 1 by omega,
            show ¬ 2 * m - 1 < 2 * m - 1 by omega, show 2 * m + 1 ≠ 4 * m by omega,
            show 2 * m + 1 ≠ 0 by omega, show ¬ 2 * m + 1 < 2 * m by omega,
            show 2 * m + 1 ≠ 2 * m by omega, ↓reduceIte]; omega
        · by_cases h3 : c.val = 2 * m + 1
          · by_cases hm1 : m = 1
            · subst hm1; have hc3 : c.val = 3 := by omega
              simp only [hc3]; decide
            · simp only [h3, show 2 * m + 1 ≠ 0 by omega, show ¬ 2 * m + 1 ≤ 2 * m - 2 by omega,
                show 2 * m + 1 ≠ 2 * m - 1 by omega, show 2 * m + 1 ≠ 2 * m by omega,
                show 2 * m + 1 - 1 = 2 * m by omega, show ¬ 2 * m < 2 * m - 1 by omega,
                show 2 * m ≠ 2 * m - 1 by omega, show 2 * m + 1 + 1 ≠ 4 * m by omega,
                show 2 * m + 1 + 1 ≠ 0 by omega, show ¬ 2 * m + 1 + 1 < 2 * m by omega,
                show 2 * m + 1 + 1 ≠ 2 * m by omega, show 2 * m + 1 + 1 ≠ 2 * m + 1 by omega,
                show (2 * m + 1 + 1) % 2 = 0 by omega, ↓reduceIte]; omega
          · by_cases htop : c.val = 4 * m - 1
            · simp only [htop, show 4 * m - 1 ≠ 0 by omega,
                show ¬ 4 * m - 1 ≤ 2 * m - 2 by omega, show 4 * m - 1 ≠ 2 * m - 1 by omega,
                show 4 * m - 1 ≠ 2 * m by omega, show 4 * m - 1 ≠ 2 * m + 1 by omega,
                show ¬ 4 * m - 1 - 1 < 2 * m - 1 by omega,
                show 4 * m - 1 - 1 ≠ 2 * m - 1 by omega,
                show 4 * m - 1 - 1 ≠ 2 * m by omega,
                show (4 * m - 1 - 1) % 2 = 0 by omega,
                show 4 * m - 1 + 1 = 4 * m by omega, ↓reduceIte]; omega
            · rcases Nat.mod_two_eq_zero_or_one c.val with hev | hod
              · simp only [h0, hle, h1, h2, h3, ↓reduceIte,
                  show ¬ c.val - 1 < 2 * m - 1 by omega, show c.val - 1 ≠ 2 * m - 1 by omega,
                  show c.val - 1 ≠ 2 * m by omega, show (c.val - 1) % 2 = 1 by omega,
                  show c.val + 1 ≠ 4 * m by omega, show c.val + 1 ≠ 0 by omega,
                  show ¬ c.val + 1 < 2 * m by omega, show c.val + 1 ≠ 2 * m by omega,
                  show c.val + 1 ≠ 2 * m + 1 by omega, show (c.val + 1) % 2 = 1 by omega]; omega
              · simp only [h0, hle, h1, h2, h3, ↓reduceIte,
                  show ¬ c.val - 1 < 2 * m - 1 by omega, show c.val - 1 ≠ 2 * m - 1 by omega,
                  show c.val - 1 ≠ 2 * m by omega, show (c.val - 1) % 2 = 0 by omega,
                  show c.val + 1 ≠ 4 * m by omega, show c.val + 1 ≠ 0 by omega,
                  show ¬ c.val + 1 < 2 * m by omega, show c.val + 1 ≠ 2 * m by omega,
                  show c.val + 1 ≠ 2 * m + 1 by omega, show (c.val + 1) % 2 = 0 by omega]; omega

/-- The support of the main diagonal `D_1` of `heffter3Mod0 n` is `[1, n]` for `4 ∣ n`, `4 ≤ n`. -/
theorem supportFinset_heffter3Mod0_diag {n : ℕ} (hdvd : 4 ∣ n) (hle : 4 ≤ n) :
    supportFinset (fun r c ↦ if c = r then heffter3Mod0 n r c else none) = Finset.Icc 1 n := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 1 ≤ m := by omega
  have hv : NeZero (4 * m) := ⟨by omega⟩
  rw [threeDiag_supportFinset_diag (heffter3Mod0 (4 * m)) _ _ _ heffter3Mod0_eq_threeDiag]
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc,
    show 4 * m / 4 = m by omega]
  constructor
  · rintro ⟨r, rfl⟩; have hr : r.val < 4 * m := r.isLt; split_ifs <;> omega
  · rintro ⟨hk1, hk2⟩
    by_cases hk_le : k ≤ 2 * m - 2
    · exact ⟨⟨k, by omega⟩, by dsimp only; split_ifs <;> omega⟩
    · by_cases hk_1 : k = 2 * m - 1
      · exact ⟨⟨0, by omega⟩, by dsimp only; split_ifs <;> omega⟩
      · by_cases hk_2 : k = 2 * m
        · refine ⟨⟨2 * m + 1, by omega⟩, ?_⟩
          simp only [show 2 * m + 1 ≠ 0 by omega, show ¬ 2 * m + 1 ≤ 2 * m - 2 by omega,
            show 2 * m + 1 ≠ 2 * m - 1 by omega, show 2 * m + 1 ≠ 2 * m by omega, ↓reduceIte]
          omega
        · by_cases hk_3 : k = 2 * m + 1
          · exact ⟨⟨2 * m, by omega⟩, by dsimp only; split_ifs <;> omega⟩
          · by_cases hk_4 : k = 4 * m
            · exact ⟨⟨2 * m - 1, by omega⟩, by dsimp only; split_ifs <;> omega⟩
            · exact ⟨⟨k, by omega⟩, by dsimp only; split_ifs <;> omega⟩

/-- The support of the outer diagonals `D_n ∪ D_2` of `heffter3Mod0 n` is
`[n + 1, 3 * n + 1] \ {2 * n + 1}` for `4 ∣ n`, `4 ≤ n`. -/
theorem supportFinset_heffter3Mod0_outer {n : ℕ} (hdvd : 4 ∣ n) (hle : 4 ≤ n) :
    supportFinset (fun r c ↦ if c ≠ r then heffter3Mod0 n r c else none) =
      (Finset.Icc (n + 1) (3 * n + 1)).erase (2 * n + 1) := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 1 ≤ m := by omega
  have hv : NeZero (4 * m) := ⟨by omega⟩
  rw [threeDiag_supportFinset_outer (by omega) (heffter3Mod0 (4 * m)) _ _ _
    heffter3Mod0_eq_threeDiag]
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_erase, Finset.mem_Icc, show 4 * m / 4 = m by omega]
  constructor
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · have hr : r.val < 4 * m := r.isLt; split_ifs <;> omega
    · have hr : r.val < 4 * m := r.isLt; split_ifs <;> omega
  · rintro ⟨hk_ne, hk_lo, hk_hi⟩
    by_cases c1 : k = 4 * m + 1
    · exact Or.inl ⟨⟨0, by omega⟩, by dsimp only; split_ifs <;> omega⟩
    · by_cases c2 : k ≤ 5 * m
      · exact Or.inl ⟨⟨12 * m + 2 - 2 * k, by omega⟩, by dsimp only; split_ifs <;> omega⟩
      · by_cases c3 : k ≤ 6 * m
        · exact Or.inr ⟨⟨12 * m - 2 * k, by omega⟩, by dsimp only; split_ifs <;> omega⟩
        · by_cases c4 : k ≤ 7 * m - 1
          · exact Or.inl ⟨⟨2 * k - 12 * m, by omega⟩, by dsimp only; split_ifs <;> omega⟩
          · by_cases c5 : k = 7 * m
            · exact Or.inr ⟨⟨2 * m, by omega⟩, by dsimp only; split_ifs <;> omega⟩
            · by_cases c6 : k = 7 * m + 1
              · exact Or.inr ⟨⟨2 * m - 1, by omega⟩, by dsimp only; split_ifs <;> omega⟩
              · by_cases c7 : k ≤ 8 * m
                · exact Or.inr ⟨⟨2 * k - 12 * m - 2, by omega⟩, by dsimp only; split_ifs <;> omega⟩
                · by_cases c8 : k ≤ 9 * m
                  · exact Or.inl ⟨⟨20 * m + 3 - 2 * k, by omega⟩,
                      by dsimp only; split_ifs <;> omega⟩
                  · by_cases c9 : k = 9 * m + 1
                    · exact Or.inl ⟨⟨2 * m, by omega⟩, by dsimp only; split_ifs <;> omega⟩
                    · by_cases c10 : k = 9 * m + 2
                      · refine Or.inl ⟨⟨2 * m + 1, by omega⟩, ?_⟩
                        simp only [show 2 * m + 1 ≠ 0 by omega,
                          show ¬ 2 * m + 1 < 2 * m by omega, show 2 * m + 1 ≠ 2 * m by omega,
                          ↓reduceIte]; omega
                      · by_cases c11 : k ≤ 10 * m + 1
                        · exact Or.inr ⟨⟨20 * m + 3 - 2 * k, by omega⟩,
                            by dsimp only; split_ifs <;> omega⟩
                        · by_cases c12 : k ≤ 11 * m + 1
                          · exact Or.inl ⟨⟨2 * k - 20 * m - 3, by omega⟩,
                              by dsimp only; split_ifs <;> omega⟩
                          · exact Or.inr ⟨⟨2 * k - 20 * m - 3, by omega⟩,
                              by dsimp only; split_ifs <;> omega⟩

/-- For every `n` with `4 ∣ n` and `4 ≤ n`, `heffter3Mod0 n` is an integer relative Heffter
array `H_3(n; 3)`. -/
theorem isIntRelativeHeffterArrayInt_heffter3Mod0 {n : ℕ} (hdvd : 4 ∣ n) (hle : 4 ≤ n) :
    IsIntRelativeHeffterArrayInt n 3 3 (heffter3Mod0 n) := by
  have hv : NeZero n := ⟨by omega⟩
  set m := n / 4
  have hm : 1 ≤ m := by omega
  have hn : n = 4 * m := by omega
  exact threeDiag_isIntRelativeHeffterArrayInt (by omega) (heffter3Mod0 n) _ _ _
    heffter3Mod0_eq_threeDiag (supportFinset_heffter3Mod0_diag hdvd hle)
    (supportFinset_heffter3Mod0_outer hdvd hle)
    (fun r ↦ mod0_row_zero hm (hn ▸ r.isLt)) (fun c ↦ mod0_col_zero hn hm c)

end Mod0

/-! ### Construction for `n % 4 = 3`, `3 ≤ n` -/

section Mod3

/-- Three-diagonal `Option ℤ` array for `n % 4 = 3` and `3 ≤ n` on diagonals `D_0`, `D_1`, and
`D_{-1}`. -/
def heffter3Mod3 (n : ℕ) : Fin n → Fin n → Option ℤ := fun r c ↦
  have _hv : NeZero n := ⟨r.pos.ne'⟩
  let m := (n - 3) / 4
  if c = r then
    some (if r.val = 0 then -(2 * (m : ℤ) + 1)
      else if r.val ≤ 2 * m then (r.val : ℤ)
      else if r.val = 2 * m + 1 then (4 * (m : ℤ) + 3)
      else -(r.val : ℤ))
  else if c = r + 1 then
    some (if r.val = 0 then (6 * (m : ℤ) + 5)
      else if r.val ≤ 2 * m then
        if r.val % 2 = 1 then (10 * (m : ℤ) + 8) - (((r.val - 1) / 2 : ℕ) : ℤ)
        else (6 * (m : ℤ) + 4) - (((r.val - 2) / 2 : ℕ) : ℤ)
      else if r.val % 2 = 1 then (7 * (m : ℤ) + 6) + (((r.val - (2 * m + 1)) / 2 : ℕ) : ℤ)
      else (11 * (m : ℤ) + 10) + (((r.val - (2 * m + 2)) / 2 : ℕ) : ℤ))
  else if c = r - 1 then
    some (if r.val = 0 then -(4 * (m : ℤ) + 4)
      else if r.val ≤ 2 * m + 1 then
        if r.val % 2 = 1 then -(10 * (m : ℤ) + 9 + (((r.val - 1) / 2 : ℕ) : ℤ))
        else -(6 * (m : ℤ) + 6 + (((r.val - 2) / 2 : ℕ) : ℤ))
      else if r.val % 2 = 0 then -(9 * (m : ℤ) + 8 - (((r.val - (2 * m + 2)) / 2 : ℕ) : ℤ))
      else -(5 * (m : ℤ) + 4 - (((r.val - (2 * m + 3)) / 2 : ℕ) : ℤ)))
  else none

lemma heffter3Mod3_def (n : ℕ) :
    heffter3Mod3 n = fun r c ↦
      have _hv : NeZero n := ⟨r.pos.ne'⟩
      let m := (n - 3) / 4
      if c = r then
        some (if r.val = 0 then -(2 * (m : ℤ) + 1)
          else if r.val ≤ 2 * m then (r.val : ℤ)
          else if r.val = 2 * m + 1 then (4 * (m : ℤ) + 3)
          else -(r.val : ℤ))
      else if c = r + 1 then
        some (if r.val = 0 then (6 * (m : ℤ) + 5)
          else if r.val ≤ 2 * m then
            if r.val % 2 = 1 then (10 * (m : ℤ) + 8) - (((r.val - 1) / 2 : ℕ) : ℤ)
            else (6 * (m : ℤ) + 4) - (((r.val - 2) / 2 : ℕ) : ℤ)
          else if r.val % 2 = 1 then (7 * (m : ℤ) + 6) + (((r.val - (2 * m + 1)) / 2 : ℕ) : ℤ)
          else (11 * (m : ℤ) + 10) + (((r.val - (2 * m + 2)) / 2 : ℕ) : ℤ))
      else if c = r - 1 then
        some (if r.val = 0 then -(4 * (m : ℤ) + 4)
          else if r.val ≤ 2 * m + 1 then
            if r.val % 2 = 1 then -(10 * (m : ℤ) + 9 + (((r.val - 1) / 2 : ℕ) : ℤ))
            else -(6 * (m : ℤ) + 6 + (((r.val - 2) / 2 : ℕ) : ℤ))
          else if r.val % 2 = 0 then -(9 * (m : ℤ) + 8 - (((r.val - (2 * m + 2)) / 2 : ℕ) : ℤ))
          else -(5 * (m : ℤ) + 4 - (((r.val - (2 * m + 3)) / 2 : ℕ) : ℤ)))
      else none := rfl

private lemma heffter3Mod3_eq_threeDiag {n : ℕ} [NeZero n] (r c : Fin n) :
    heffter3Mod3 n r c =
      (if c = r then
        some (if r.val = 0 then -(2 * (((n - 3) / 4 : ℕ) : ℤ) + 1)
          else if r.val ≤ 2 * ((n - 3) / 4) then (r.val : ℤ)
          else if r.val = 2 * ((n - 3) / 4) + 1 then (4 * (((n - 3) / 4 : ℕ) : ℤ) + 3)
          else -(r.val : ℤ))
      else if c = r + 1 then
        some (if r.val = 0 then (6 * (((n - 3) / 4 : ℕ) : ℤ) + 5)
          else if r.val ≤ 2 * ((n - 3) / 4) then
            if r.val % 2 = 1 then
              (10 * (((n - 3) / 4 : ℕ) : ℤ) + 8) - (((r.val - 1) / 2 : ℕ) : ℤ)
            else (6 * (((n - 3) / 4 : ℕ) : ℤ) + 4) - (((r.val - 2) / 2 : ℕ) : ℤ)
          else if r.val % 2 = 1 then
            (7 * (((n - 3) / 4 : ℕ) : ℤ) + 6) +
              (((r.val - (2 * ((n - 3) / 4) + 1)) / 2 : ℕ) : ℤ)
          else (11 * (((n - 3) / 4 : ℕ) : ℤ) + 10) +
            (((r.val - (2 * ((n - 3) / 4) + 2)) / 2 : ℕ) : ℤ))
      else if c = r - 1 then
        some (if r.val = 0 then -(4 * (((n - 3) / 4 : ℕ) : ℤ) + 4)
          else if r.val ≤ 2 * ((n - 3) / 4) + 1 then
            if r.val % 2 = 1 then
              -(10 * (((n - 3) / 4 : ℕ) : ℤ) + 9 + (((r.val - 1) / 2 : ℕ) : ℤ))
            else -(6 * (((n - 3) / 4 : ℕ) : ℤ) + 6 + (((r.val - 2) / 2 : ℕ) : ℤ))
          else if r.val % 2 = 0 then
            -(9 * (((n - 3) / 4 : ℕ) : ℤ) + 8 -
              (((r.val - (2 * ((n - 3) / 4) + 2)) / 2 : ℕ) : ℤ))
          else -(5 * (((n - 3) / 4 : ℕ) : ℤ) + 4 -
            (((r.val - (2 * ((n - 3) / 4) + 3)) / 2 : ℕ) : ℤ)))
      else none) := by
  rw [heffter3Mod3_def]

/-- Every filled cell of `heffter3Mod3 n` lies on diagonal `0`, `1`, or `-1`. -/
theorem heffter3Mod3_mem_diags {n : ℕ} [NeZero n] {r c : Fin n}
    (hc : (heffter3Mod3 n r c).isSome) :
    c - r ∈ ({0, 1, -1} : Finset (Fin n)) :=
  threeDiag_mem_diags (heffter3Mod3 n) _ _ _ heffter3Mod3_eq_threeDiag hc

@[simp] theorem heffter3Mod3_diag_apply (n : ℕ) (r : Fin n) :
    heffter3Mod3 n r r =
      some (if r.val = 0 then -(2 * (((n - 3) / 4 : ℕ) : ℤ) + 1)
        else if r.val ≤ 2 * ((n - 3) / 4) then (r.val : ℤ)
        else if r.val = 2 * ((n - 3) / 4) + 1 then (4 * (((n - 3) / 4 : ℕ) : ℤ) + 3)
        else -(r.val : ℤ)) := by
  have hv : NeZero n := ⟨r.pos.ne'⟩
  rw [heffter3Mod3_eq_threeDiag]
  simp

@[simp] theorem heffter3Mod3_sup_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) (r : Fin n) :
    heffter3Mod3 n r (r + 1) =
      some (if r.val = 0 then (6 * (((n - 3) / 4 : ℕ) : ℤ) + 5)
        else if r.val ≤ 2 * ((n - 3) / 4) then
          if r.val % 2 = 1 then
            (10 * (((n - 3) / 4 : ℕ) : ℤ) + 8) - (((r.val - 1) / 2 : ℕ) : ℤ)
          else (6 * (((n - 3) / 4 : ℕ) : ℤ) + 4) - (((r.val - 2) / 2 : ℕ) : ℤ)
        else if r.val % 2 = 1 then
          (7 * (((n - 3) / 4 : ℕ) : ℤ) + 6) +
            (((r.val - (2 * ((n - 3) / 4) + 1)) / 2 : ℕ) : ℤ)
        else (11 * (((n - 3) / 4 : ℕ) : ℤ) + 10) +
          (((r.val - (2 * ((n - 3) / 4) + 2)) / 2 : ℕ) : ℤ)) := by
  obtain ⟨h01, _, _⟩ := fin_three_diags_distinct hn r
  rw [heffter3Mod3_eq_threeDiag]
  simp [h01.symm]

@[simp] theorem heffter3Mod3_sub_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) (r : Fin n) :
    heffter3Mod3 n r (r - 1) =
      some (if r.val = 0 then -(4 * (((n - 3) / 4 : ℕ) : ℤ) + 4)
        else if r.val ≤ 2 * ((n - 3) / 4) + 1 then
          if r.val % 2 = 1 then
            -(10 * (((n - 3) / 4 : ℕ) : ℤ) + 9 + (((r.val - 1) / 2 : ℕ) : ℤ))
          else -(6 * (((n - 3) / 4 : ℕ) : ℤ) + 6 + (((r.val - 2) / 2 : ℕ) : ℤ))
        else if r.val % 2 = 0 then
          -(9 * (((n - 3) / 4 : ℕ) : ℤ) + 8 -
            (((r.val - (2 * ((n - 3) / 4) + 2)) / 2 : ℕ) : ℤ))
        else -(5 * (((n - 3) / 4 : ℕ) : ℤ) + 4 -
          (((r.val - (2 * ((n - 3) / 4) + 3)) / 2 : ℕ) : ℤ))) := by
  obtain ⟨_, h02, h12⟩ := fin_three_diags_distinct hn r
  rw [heffter3Mod3_eq_threeDiag]
  simp [h02.symm, h12.symm]

@[simp] theorem heffter3Mod3_apply_of_ne {n : ℕ} [NeZero n] {r c : Fin n}
    (h0 : c ≠ r) (h1 : c ≠ r + 1) (h2 : c ≠ r - 1) :
    heffter3Mod3 n r c = none := by
  rw [heffter3Mod3_eq_threeDiag]
  simp [h0, h1, h2]

private lemma mod3_row_zero {m r : ℕ} (hr : r < 4 * m + 3) :
    (if r = 0 then -(2 * (m : ℤ) + 1)
      else if r ≤ 2 * m then (r : ℤ)
      else if r = 2 * m + 1 then (4 * (m : ℤ) + 3)
      else -(r : ℤ)) +
    (if r = 0 then (6 * (m : ℤ) + 5)
      else if r ≤ 2 * m then
        if r % 2 = 1 then (10 * (m : ℤ) + 8) - (((r - 1) / 2 : ℕ) : ℤ)
        else (6 * (m : ℤ) + 4) - (((r - 2) / 2 : ℕ) : ℤ)
      else if r % 2 = 1 then (7 * (m : ℤ) + 6) + (((r - (2 * m + 1)) / 2 : ℕ) : ℤ)
      else (11 * (m : ℤ) + 10) + (((r - (2 * m + 2)) / 2 : ℕ) : ℤ)) +
    (if r = 0 then -(4 * (m : ℤ) + 4)
      else if r ≤ 2 * m + 1 then
        if r % 2 = 1 then -(10 * (m : ℤ) + 9 + (((r - 1) / 2 : ℕ) : ℤ))
        else -(6 * (m : ℤ) + 6 + (((r - 2) / 2 : ℕ) : ℤ))
      else if r % 2 = 0 then -(9 * (m : ℤ) + 8 - (((r - (2 * m + 2)) / 2 : ℕ) : ℤ))
      else -(5 * (m : ℤ) + 4 - (((r - (2 * m + 3)) / 2 : ℕ) : ℤ))) = 0 := by
  by_cases h0 : r = 0
  · subst h0; simp only [↓reduceIte]; omega
  · by_cases hle : r ≤ 2 * m
    · rcases Nat.mod_two_eq_zero_or_one r with hev | hod
      · simp only [h0, hle, hev, ↓reduceIte, show r ≤ 2 * m + 1 by omega]; omega
      · simp only [h0, hle, hod, ↓reduceIte, show r ≤ 2 * m + 1 by omega]; omega
    · by_cases h1 : r = 2 * m + 1
      · simp only [h1, show 2 * m + 1 ≠ 0 by omega, show ¬ 2 * m + 1 ≤ 2 * m by omega,
          show 2 * m + 1 ≤ 2 * m + 1 by omega, show (2 * m + 1) % 2 = 1 by omega,
          ↓reduceIte]; omega
      · rcases Nat.mod_two_eq_zero_or_one r with hev | hod
        · simp only [h0, hle, h1, hev, ↓reduceIte, show ¬ r ≤ 2 * m + 1 by omega]; omega
        · simp only [h0, hle, h1, hod, ↓reduceIte, show ¬ r ≤ 2 * m + 1 by omega]; omega

private lemma mod3_col_zero {n m : ℕ} [NeZero n] (hn : n = 4 * m + 3) (c : Fin n) :
    (if c.val = 0 then -(2 * (m : ℤ) + 1)
      else if c.val ≤ 2 * m then (c.val : ℤ)
      else if c.val = 2 * m + 1 then (4 * (m : ℤ) + 3)
      else -(c.val : ℤ)) +
    (if (c - 1).val = 0 then (6 * (m : ℤ) + 5)
      else if (c - 1).val ≤ 2 * m then
        if (c - 1).val % 2 = 1 then (10 * (m : ℤ) + 8) - ((((c - 1).val - 1) / 2 : ℕ) : ℤ)
        else (6 * (m : ℤ) + 4) - ((((c - 1).val - 2) / 2 : ℕ) : ℤ)
      else if (c - 1).val % 2 = 1 then
        (7 * (m : ℤ) + 6) + ((((c - 1).val - (2 * m + 1)) / 2 : ℕ) : ℤ)
      else (11 * (m : ℤ) + 10) + ((((c - 1).val - (2 * m + 2)) / 2 : ℕ) : ℤ)) +
    (if (c + 1).val = 0 then -(4 * (m : ℤ) + 4)
      else if (c + 1).val ≤ 2 * m + 1 then
        if (c + 1).val % 2 = 1 then -(10 * (m : ℤ) + 9 + ((((c + 1).val - 1) / 2 : ℕ) : ℤ))
        else -(6 * (m : ℤ) + 6 + ((((c + 1).val - 2) / 2 : ℕ) : ℤ))
      else if (c + 1).val % 2 = 0 then
        -(9 * (m : ℤ) + 8 - ((((c + 1).val - (2 * m + 2)) / 2 : ℕ) : ℤ))
      else -(5 * (m : ℤ) + 4 - ((((c + 1).val - (2 * m + 3)) / 2 : ℕ) : ℤ))) = 0 := by
  have hc_lt : c.val < 4 * m + 3 := hn ▸ c.isLt
  have hsub : (c - 1).val = if c.val = 0 then 4 * m + 3 - 1 else c.val - 1 := by
    rw [fin_sub_one_val (by omega : 2 ≤ n) c, show n - 1 = 4 * m + 3 - 1 by omega]
  have hadd : (c + 1).val = if c.val + 1 = 4 * m + 3 then 0 else c.val + 1 := by
    rw [fin_add_one_val (by omega : 2 ≤ n) c]; simp only [hn]
  rw [hsub, hadd]
  by_cases h0 : c.val = 0
  · simp only [h0, ↓reduceIte, show 4 * m + 3 - 1 ≠ 0 by omega,
      show ¬ 4 * m + 3 - 1 ≤ 2 * m by omega, show (4 * m + 3 - 1) % 2 = 0 by omega,
      show 0 + 1 ≠ 4 * m + 3 by omega, show 0 + 1 ≠ 0 by omega,
      show 0 + 1 ≤ 2 * m + 1 by omega, show (0 + 1) % 2 = 1 by omega]; omega
  · by_cases hle : c.val ≤ 2 * m
    · by_cases h1 : c.val = 1
      · simp only [h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show 1 ≤ 2 * m by omega,
          show 1 - 1 = 0 by omega, show 1 + 1 ≠ 4 * m + 3 by omega, show 1 + 1 ≠ 0 by omega,
          show 1 + 1 ≤ 2 * m + 1 by omega, show (1 + 1) % 2 = 0 by omega]; omega
      · rcases Nat.mod_two_eq_zero_or_one c.val with hev | hod
        · simp only [h0, hle, ↓reduceIte, show c.val - 1 ≠ 0 by omega,
            show c.val - 1 ≤ 2 * m by omega, show (c.val - 1) % 2 = 1 by omega,
            show c.val + 1 ≠ 4 * m + 3 by omega, show c.val + 1 ≠ 0 by omega,
            show c.val + 1 ≤ 2 * m + 1 by omega, show (c.val + 1) % 2 = 1 by omega]; omega
        · simp only [h0, hle, ↓reduceIte, show c.val - 1 ≠ 0 by omega,
            show c.val - 1 ≤ 2 * m by omega, show (c.val - 1) % 2 = 0 by omega,
            show c.val + 1 ≠ 4 * m + 3 by omega, show c.val + 1 ≠ 0 by omega,
            show c.val + 1 ≤ 2 * m + 1 by omega, show (c.val + 1) % 2 = 0 by omega]; omega
    · by_cases hmid : c.val = 2 * m + 1
      · by_cases hm0 : m = 0
        · subst hm0
          have hc1 : c.val = 1 := by omega
          simp only [hc1]; split_ifs <;> omega
        · simp only [hmid, show 2 * m + 1 ≠ 0 by omega, show ¬ 2 * m + 1 ≤ 2 * m by omega,
            show 2 * m + 1 - 1 ≠ 0 by omega, show 2 * m + 1 - 1 ≤ 2 * m by omega,
            show (2 * m + 1 - 1) % 2 = 0 by omega, show 2 * m + 1 + 1 ≠ 4 * m + 3 by omega,
            show 2 * m + 1 + 1 ≠ 0 by omega, show ¬ 2 * m + 1 + 1 ≤ 2 * m + 1 by omega,
            show (2 * m + 1 + 1) % 2 = 0 by omega, ↓reduceIte]; omega
      · by_cases htop : c.val = 4 * m + 2
        · simp only [htop, show 4 * m + 2 ≠ 0 by omega, show ¬ 4 * m + 2 ≤ 2 * m by omega,
            show 4 * m + 2 ≠ 2 * m + 1 by omega, show 4 * m + 2 - 1 ≠ 0 by omega,
            show ¬ 4 * m + 2 - 1 ≤ 2 * m by omega, show (4 * m + 2 - 1) % 2 = 1 by omega,
            show 4 * m + 2 + 1 = 4 * m + 3 by omega, ↓reduceIte]; omega
        · rcases Nat.mod_two_eq_zero_or_one c.val with hev | hod
          · simp only [h0, hle, hmid, ↓reduceIte, show c.val - 1 ≠ 0 by omega,
              show ¬ c.val - 1 ≤ 2 * m by omega, show (c.val - 1) % 2 = 1 by omega,
              show c.val + 1 ≠ 4 * m + 3 by omega, show c.val + 1 ≠ 0 by omega,
              show ¬ c.val + 1 ≤ 2 * m + 1 by omega, show (c.val + 1) % 2 = 1 by omega]; omega
          · simp only [h0, hle, hmid, ↓reduceIte, show c.val - 1 ≠ 0 by omega,
              show ¬ c.val - 1 ≤ 2 * m by omega, show (c.val - 1) % 2 = 0 by omega,
              show c.val + 1 ≠ 4 * m + 3 by omega, show c.val + 1 ≠ 0 by omega,
              show ¬ c.val + 1 ≤ 2 * m + 1 by omega, show (c.val + 1) % 2 = 0 by omega]; omega

/-- The support of the main diagonal `D_0` of `heffter3Mod3 n` is `[1, n]` for `n % 4 = 3`,
`3 ≤ n`. -/
theorem supportFinset_heffter3Mod3_diag {n : ℕ} (hmod : n % 4 = 3) (hle : 3 ≤ n) :
    supportFinset (fun r c ↦ if c = r then heffter3Mod3 n r c else none) = Finset.Icc 1 n := by
  have hpos : 0 < n := lt_of_lt_of_le (by omega) hle
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 3 := ⟨(n - 3) / 4, by omega⟩
  have hv : NeZero (4 * m + 3) := ⟨by omega⟩
  rw [threeDiag_supportFinset_diag (heffter3Mod3 (4 * m + 3)) _ _ _ heffter3Mod3_eq_threeDiag]
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc,
    show (4 * m + 3 - 3) / 4 = m by omega]
  constructor
  · rintro ⟨r, rfl⟩; have hr : r.val < 4 * m + 3 := r.isLt; split_ifs <;> omega
  · rintro ⟨hk1, hk2⟩
    by_cases hk_le : k ≤ 2 * m
    · exact ⟨⟨k, by omega⟩, by dsimp only; split_ifs <;> omega⟩
    · by_cases hk_1 : k = 2 * m + 1
      · exact ⟨⟨0, by omega⟩, by dsimp only; split_ifs <;> omega⟩
      · by_cases hk_2 : k = 4 * m + 3
        · refine ⟨⟨2 * m + 1, by omega⟩, ?_⟩
          simp only [show 2 * m + 1 ≠ 0 by omega, show ¬ 2 * m + 1 ≤ 2 * m by omega, ↓reduceIte]
          omega
        · exact ⟨⟨k, by omega⟩, by dsimp only; split_ifs <;> omega⟩

/-- The support of the outer diagonals `D_{-1} ∪ D_1` of `heffter3Mod3 n` is
`[n + 1, 3 * n + 1] \ {2 * n + 1}` for `n % 4 = 3`, `3 ≤ n`. -/
theorem supportFinset_heffter3Mod3_outer {n : ℕ} (hmod : n % 4 = 3) (hle : 3 ≤ n) :
    supportFinset (fun r c ↦ if c ≠ r then heffter3Mod3 n r c else none) =
      (Finset.Icc (n + 1) (3 * n + 1)).erase (2 * n + 1) := by
  have hpos : 0 < n := lt_of_lt_of_le (by omega) hle
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 3 := ⟨(n - 3) / 4, by omega⟩
  have hv : NeZero (4 * m + 3) := ⟨by omega⟩
  rw [threeDiag_supportFinset_outer hle (heffter3Mod3 (4 * m + 3)) _ _ _ heffter3Mod3_eq_threeDiag]
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_erase, Finset.mem_Icc, show (4 * m + 3 - 3) / 4 = m by omega]
  constructor
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · have hr : r.val < 4 * m + 3 := r.isLt; split_ifs <;> omega
    · have hr : r.val < 4 * m + 3 := r.isLt; split_ifs <;> omega
  · rintro ⟨hk_ne, hk_lo, hk_hi⟩
    by_cases c1 : k = 4 * m + 4
    · exact Or.inl ⟨⟨0, by omega⟩, by dsimp only; split_ifs <;> omega⟩
    · by_cases c2 : k ≤ 5 * m + 4
      · exact Or.inl ⟨⟨12 * m + 11 - 2 * k, by omega⟩, by dsimp only; split_ifs <;> omega⟩
      · by_cases c3 : k ≤ 6 * m + 4
        · exact Or.inr ⟨⟨12 * m + 10 - 2 * k, by omega⟩, by dsimp only; split_ifs <;> omega⟩
        · by_cases c4 : k = 6 * m + 5
          · exact Or.inr ⟨⟨0, by omega⟩, by dsimp only; split_ifs <;> omega⟩
          · by_cases c5 : k ≤ 7 * m + 5
            · exact Or.inl ⟨⟨2 * k - 12 * m - 10, by omega⟩, by dsimp only; split_ifs <;> omega⟩
            · by_cases c6 : k ≤ 8 * m + 6
              · exact Or.inr ⟨⟨2 * k - 12 * m - 11, by omega⟩,
                  by dsimp only; split_ifs <;> omega⟩
              · by_cases c7 : k ≤ 9 * m + 8
                · exact Or.inl ⟨⟨20 * m + 18 - 2 * k, by omega⟩,
                    by dsimp only; split_ifs <;> omega⟩
                · by_cases c8 : k ≤ 10 * m + 8
                  · exact Or.inr ⟨⟨20 * m + 17 - 2 * k, by omega⟩,
                      by dsimp only; split_ifs <;> omega⟩
                  · by_cases c9 : k ≤ 11 * m + 9
                    · exact Or.inl ⟨⟨2 * k - 20 * m - 17, by omega⟩,
                        by dsimp only; split_ifs <;> omega⟩
                    · exact Or.inr ⟨⟨2 * k - 20 * m - 18, by omega⟩,
                        by dsimp only; split_ifs <;> omega⟩

/-- For every `n` with `n % 4 = 3` and `3 ≤ n`, `heffter3Mod3 n` is an integer relative Heffter
array `H_3(n; 3)`. -/
theorem isIntRelativeHeffterArrayInt_heffter3Mod3 {n : ℕ} (hmod : n % 4 = 3) (hle : 3 ≤ n) :
    IsIntRelativeHeffterArrayInt n 3 3 (heffter3Mod3 n) := by
  have hv : NeZero n := ⟨by omega⟩
  set m := (n - 3) / 4
  have hn : n = 4 * m + 3 := by omega
  exact threeDiag_isIntRelativeHeffterArrayInt hle (heffter3Mod3 n) _ _ _
    heffter3Mod3_eq_threeDiag (supportFinset_heffter3Mod3_diag hmod hle)
    (supportFinset_heffter3Mod3_outer hmod hle)
    (fun r ↦ mod3_row_zero (hn ▸ r.isLt)) (fun c ↦ mod3_col_zero hn c)

end Mod3

end HeffterArray
